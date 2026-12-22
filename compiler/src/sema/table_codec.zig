//! Compiler-private semantic tables. The store binds the native representation
//! to this compiler. Only logical entries, never container headers, go on disk.
const std = @import("std");
const image = @import("../store/jit_image.zig");
const Allocator = std.mem.Allocator;
const Reader = std.Io.Reader;
const Writer = std.Io.Writer;

// Every bit must belong to a field and every bit pattern must be valid. In
// particular, hasUniqueRepresentation alone also accepts pointers and enums
// with invalid tags. A bool occupies one bit only inside a packed struct.
fn bulk(comptime T: type, packed_field: bool) bool {
    return switch (@typeInfo(T)) {
        .int, .float => packed_field or @bitSizeOf(T) == 8 * @sizeOf(T),
        .bool => packed_field,
        .@"enum" => |e| e.mode == .nonexhaustive and bulk(e.tag_type, packed_field),
        .array => |arr| arr.sentinel_ptr == null and bulk(arr.child, false),
        .@"struct" => |s| blk: {
            const is_packed = s.layout == .@"packed";
            var bytes: usize = 0;
            for (s.field_types, s.field_attrs) |F, attr| {
                if (attr.@"comptime" or !bulk(F, is_packed)) break :blk false;
                bytes += @sizeOf(F);
            }
            break :blk if (is_packed) packed_field or @bitSizeOf(T) == 8 * @sizeOf(T) else bytes == @sizeOf(T);
        },
        else => false,
    };
}

const Kind = enum { bytes, nothing, boolean, integer, float, tag, optional, array, slice, record, list, columns, map };

fn kind(comptime T: type) Kind {
    if (bulk(T, false)) return .bytes;
    return switch (@typeInfo(T)) {
        .void => .nothing,
        .bool => .boolean,
        .int => .integer,
        .float => .float,
        .@"enum" => .tag,
        .optional => .optional,
        .array => .array,
        .pointer => |p| if (p.size == .slice) .slice else @compileError("semantic table contains a process pointer: " ++ @typeName(T)),
        .@"struct" => blk: {
            if (@hasDecl(T, "KV") and @hasDecl(T, "getOrPutAssumeCapacity")) break :blk .map;
            if (@hasDecl(T, "Field") and @hasDecl(T, "capacityInBytes")) break :blk .columns;
            if (@hasField(T, "items") and @hasDecl(T, "fromOwnedSlice")) break :blk .list;
            break :blk .record;
        },
        else => @compileError("unsupported semantic table type: " ++ @typeName(T)),
    };
}

// The lower bound includes every fixed field but no optional payload or
// variable-length data. Check it against the fixed reader before allocation.
fn minimum(comptime T: type) usize {
    return switch (kind(T)) {
        .nothing => 0,
        .bytes, .integer, .float, .tag => @sizeOf(T),
        .boolean, .optional => 1,
        .array => @typeInfo(T).array.len * minimum(std.meta.Child(T)),
        .slice, .list, .map, .columns => 4,
        .record => blk: {
            var size: usize = 0;
            for (@typeInfo(T).@"struct".field_types) |F| size += minimum(F);
            break :blk size;
        },
    };
}

fn count(r: *Reader, comptime Element: type) !u32 {
    if (r.bufferedLen() < 4) return error.Corrupt;
    const n = image.get(r) catch return error.Corrupt;
    const stride = comptime minimum(Element);
    if (stride != 0 and n > r.bufferedLen() / stride) return error.Corrupt;
    return n;
}

fn take(r: *Reader, n: usize) ![]const u8 {
    if (n > r.bufferedLen()) return error.Corrupt;
    const bytes = r.buffered()[0..n];
    r.toss(n);
    return bytes;
}

// The large resolver and type-tag columns are dense but not necessarily in
// numeric declaration order. Check the byte range before creating enum values.
fn denseByteTags(comptime T: type) bool {
    if (@typeInfo(T) != .@"enum") return false;
    const e = @typeInfo(T).@"enum";
    if (e.mode != .exhaustive or e.tag_type != u8) return false;
    for (e.field_values) |tag| if (tag >= e.field_names.len) return false;
    return true;
}

fn writeItems(w: *Writer, items: anytype) !void {
    const T = std.meta.Child(@TypeOf(items));
    if (@sizeOf(T) == 0) return;
    if (comptime kind(T) == .bytes or denseByteTags(T)) return w.writeAll(std.mem.sliceAsBytes(items));
    for (items) |item| try write(w, item);
}

pub fn write(w: *Writer, value: anytype) !void {
    const T = @TypeOf(value);
    switch (comptime kind(T)) {
        .nothing => {},
        .bytes => try w.writeAll(std.mem.asBytes(&value)),
        .boolean => try w.writeByte(@intFromBool(value)),
        .integer => try write(w, @as(@Int(@typeInfo(T).int.signedness, @sizeOf(T) * 8), value)),
        .float => try write(w, @as(@Int(.unsigned, @bitSizeOf(T)), @bitCast(value))),
        .tag => try write(w, @backingInt(value)),
        .optional => {
            try write(w, value != null);
            if (value) |payload| try write(w, payload);
        },
        .array => for (value) |item| try write(w, item),
        .slice => {
            try image.put(w, value.len);
            try writeItems(w, value);
        },
        .record => inline for (@typeInfo(T).@"struct".field_names) |name| try write(w, @field(value, name)),
        .list => try write(w, value.items),
        .columns => {
            try image.put(w, value.len);
            const columns = value.slice();
            inline for (std.enums.values(T.Field)) |field| try writeItems(w, columns.items(field));
        },
        .map => {
            try image.put(w, value.count());
            var it = value.iterator();
            while (it.next()) |entry| {
                try write(w, entry.key_ptr.*);
                try write(w, entry.value_ptr.*);
            }
        },
    }
}

fn readItems(a: Allocator, r: *Reader, items: anytype) !void {
    const T = std.meta.Child(@TypeOf(items));
    if (@sizeOf(T) == 0) return;
    if (comptime kind(T) == .bytes or denseByteTags(T)) {
        const bytes = std.mem.sliceAsBytes(items);
        const source = try take(r, bytes.len);
        if (comptime denseByteTags(T)) {
            for (source) |tag| if (tag >= @typeInfo(T).@"enum".field_names.len) return error.Corrupt;
        }
        @memcpy(bytes, source);
    } else {
        for (items) |*item| try read(a, r, item);
    }
}

/// Read from a fixed snapshot into fresh storage. On error discard the arena;
/// a partially decoded container can still have uninitialized entries.
pub fn read(a: Allocator, r: *Reader, dest: anytype) !void {
    const T = @TypeOf(dest.*);
    switch (comptime kind(T)) {
        .nothing => {},
        .bytes => @memcpy(std.mem.asBytes(dest), try take(r, @sizeOf(T))),
        .boolean => dest.* = switch ((try take(r, 1))[0]) {
            0 => false,
            1 => true,
            else => return error.Corrupt,
        },
        .integer => {
            var wide: @Int(@typeInfo(T).int.signedness, @sizeOf(T) * 8) = undefined;
            try read(a, r, &wide);
            dest.* = std.math.cast(T, wide) orelse return error.Corrupt;
        },
        .float => {
            var bits: @Int(.unsigned, @bitSizeOf(T)) = undefined;
            try read(a, r, &bits);
            dest.* = @bitCast(bits);
        },
        .tag => {
            var tag: std.meta.BackingInt(T) = undefined;
            try read(a, r, &tag);
            dest.* = std.enums.fromInt(T, tag) orelse return error.Corrupt;
        },
        .optional => {
            var present: bool = undefined;
            try read(a, r, &present);
            if (present) {
                var payload: std.meta.Child(T) = undefined;
                try read(a, r, &payload);
                dest.* = payload;
            } else dest.* = null;
        },
        .array => {
            for (dest) |*item| try read(a, r, item);
            if (@typeInfo(T).array.sentinel()) |s| dest.*[dest.len] = s;
        },
        .slice => {
            const p = @typeInfo(T).pointer;
            const n = try count(r, p.child);
            const items = try a.allocWithOptions(p.child, n, .fromByteUnits(std.meta.alignment(T)), p.sentinel());
            try readItems(a, r, items);
            dest.* = items;
        },
        .record => inline for (@typeInfo(T).@"struct".field_names) |name| {
            if (@typeInfo(T).@"struct".layout == .@"packed") {
                var field: @FieldType(T, name) = undefined;
                try read(a, r, &field);
                @field(dest.*, name) = field;
            } else try read(a, r, &@field(dest.*, name));
        },
        .list => {
            var items: T.Slice = undefined;
            try read(a, r, &items);
            dest.* = .fromOwnedSlice(items);
        },
        .columns => {
            const Row = @TypeOf(dest.get(0));
            const n = try count(r, Row);
            dest.* = try T.initCapacity(a, n);
            dest.len = n;
            const columns = dest.slice();
            inline for (std.enums.values(T.Field)) |field| try readItems(a, r, columns.items(field));
        },
        .map => {
            const n = try count(r, T.KV);
            dest.* = .empty;
            // All semantic maps use the default load factor. Their power-of-two
            // capacity must fit in std.HashMapUnmanaged's u32 index space.
            if (n > (1 << 31) * std.hash_map.default_max_load_percentage / 100) return error.Corrupt;
            if (@sizeOf(@FieldType(T.KV, "key")) == 0 and n > 1) return error.Corrupt;
            try dest.ensureTotalCapacity(a, n);
            for (0..n) |_| {
                var key: @FieldType(T.KV, "key") = undefined;
                try read(a, r, &key);
                const entry = dest.getOrPutAssumeCapacity(key);
                if (entry.found_existing) return error.Corrupt;
                try read(a, r, entry.value_ptr);
            }
        },
    }
}
