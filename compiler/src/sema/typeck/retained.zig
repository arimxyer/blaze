//! Type columns that outlive one TypeContext view. Successive views share the
//! published rows in place instead of copying them for every wave or edit.
const std = @import("std");
const Allocator = std.mem.Allocator;
const types_mod = @import("types.zig");
const TypeId = types_mod.TypeId;
const SymId = types_mod.SymId;
const StructRow = types_mod.StructRow;
const FieldRow = types_mod.FieldRow;
const EnumRow = types_mod.EnumRow;
const TypeContext = @import("context.zig").TypeContext;

/// The tables a view can append to, named after their TypeContext fields.
pub const Table = enum {
    types,
    extra_types,
    structs,
    fields,
    enums,
    enum_variants,
    enum_payload_tys,
    enum_payload_field_names,
};
pub const tables = std.enums.values(Table);

/// One view at a time can use these buffers, until the next view starts. Only
/// `allocator` can resize them, so a view must grow through TypeContext.reserve.
/// It must be an arena. Lowering holds payload slices while it interns, so a
/// replaced buffer has to stay readable. Geometric growth bounds the excess.
pub const Retained = struct {
    allocator: Allocator,
    types: std.MultiArrayList(types_mod.TypeRow) = .empty,
    extra_types: std.ArrayList(TypeId) = .empty,
    structs: std.MultiArrayList(StructRow) = .empty,
    fields: std.MultiArrayList(FieldRow) = .empty,
    enums: std.MultiArrayList(EnumRow) = .empty,
    enum_variants: std.MultiArrayList(types_mod.EnumVariantRow) = .empty,
    enum_payload_tys: std.ArrayList(TypeId) = .empty,
    enum_payload_field_names: std.ArrayList(SymId) = .empty,
    /// Rows below these counts are published. The rest belong to one view.
    published: std.EnumArray(Table, usize) = .initFill(0),

    fn rewind(self: *Retained) void {
        inline for (tables) |table| {
            const rows = &@field(self, @tagName(table));
            const count = self.published.get(table);
            if (comptime isList(@TypeOf(rows.*))) rows.items.len = count else rows.len = count;
        }
    }

    /// Follow a source that only appends between views. A view can memoize
    /// layouts in published rows, so those columns are always copied again.
    pub fn refresh(self: *Retained, source: *const TypeContext) Allocator.Error!void {
        self.rewind();
        inline for (tables) |table| {
            const rows = &@field(self, @tagName(table));
            const from = &@field(source, @tagName(table));
            const start = self.published.get(table);
            const count = rowCount(from.*);
            try rows.resize(self.allocator, count);
            if (comptime isList(@TypeOf(rows.*))) {
                @memcpy(rows.items[start..], from.items[start..]);
            } else inline for (std.enums.values(@TypeOf(rows.*).Field)) |column| {
                const first = if (comptime isLayout(@tagName(column))) 0 else start;
                @memcpy(rows.items(column)[first..], from.items(column)[first..]);
            }
            self.published.set(table, count);
        }
    }

    pub fn install(self: *Retained, view: *TypeContext) void {
        inline for (tables) |table| @field(view, @tagName(table)) = @field(self, @tagName(table));
        view.retained = self;
    }
};

fn isList(comptime Rows: type) bool {
    return @hasField(Rows, "items");
}

fn rowCount(rows: anytype) usize {
    return if (comptime isList(@TypeOf(rows))) rows.items.len else rows.len;
}

// The columns layoutOf writes after a row is published.
fn isLayout(comptime column: []const u8) bool {
    for ([_][]const u8{ "offset", "size", "align", "layout_state", "has_payload" }) |name| {
        if (std.mem.eql(u8, column, name)) return true;
    }
    return false;
}

fn Saved(comptime Row: type) type {
    return struct { id: usize, row: Row };
}

/// The columns of a checked context, lent to one invocation after another.
/// layoutOf never writes a finished row. Restoring the unfinished ones and
/// dropping the appended ones recovers the exact published state.
pub const Checkpoint = struct {
    store: Retained,
    structs: []const Saved(StructRow),
    fields: []const Saved(FieldRow),
    enums: []const Saved(EnumRow),

    /// Moves the columns out of `owner`, which keeps its interning indexes.
    /// `a` must be an arena that lives as long as the checkpoint.
    pub fn init(a: Allocator, owner: *TypeContext) Allocator.Error!Checkpoint {
        var structs: std.ArrayList(Saved(StructRow)) = .empty;
        var fields: std.ArrayList(Saved(FieldRow)) = .empty;
        var enums: std.ArrayList(Saved(EnumRow)) = .empty;
        for (owner.structs.items(.layout_state), 0..) |state, id| {
            if (state == .done) continue;
            const row = owner.structs.get(id);
            try structs.append(a, .{ .id = id, .row = row });
            for (row.field_start..row.field_start + row.field_len) |field|
                try fields.append(a, .{ .id = field, .row = owner.fields.get(field) });
        }
        for (owner.enums.items(.layout_state), 0..) |state, id| {
            if (state != .done) try enums.append(a, .{ .id = id, .row = owner.enums.get(id) });
        }
        var store = Retained{ .allocator = a };
        inline for (tables) |table| {
            const rows = &@field(owner, @tagName(table));
            store.published.set(table, rowCount(rows.*));
            @field(store, @tagName(table)) = rows.*;
            rows.* = .empty;
        }
        return .{ .store = store, .structs = structs.items, .fields = fields.items, .enums = enums.items };
    }

    /// Ends the previous view. Allocate everything private to this one in `gpa`.
    pub fn view(self: *Checkpoint, owner: *const TypeContext, gpa: Allocator) Allocator.Error!TypeContext {
        var local = try owner.overlay(gpa);
        self.store.rewind();
        for (self.structs) |saved| self.store.structs.set(saved.id, saved.row);
        for (self.fields) |saved| self.store.fields.set(saved.id, saved.row);
        for (self.enums) |saved| self.store.enums.set(saved.id, saved.row);
        self.store.install(&local);
        local.first_local = @intCast(local.types.len);
        return local;
    }
};
