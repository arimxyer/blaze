//! The owner after signature publication, before bodies or lowering. The caller
//! binds the snapshot to the compiler, declarations and workspace symbol IDs.
const std = @import("std");
const Allocator = std.mem.Allocator;
const Reader = std.Io.Reader;
const Writer = std.Io.Writer;
const codec = @import("../table_codec.zig");
const types = @import("types.zig");
const TypeContext = @import("context.zig").TypeContext;
const intern = @import("intern.zig");

const Field = std.meta.FieldEnum(TypeContext);

fn direct(field: Field) bool {
    return switch (field) {
        // Rebuilt indexes and allocation ownership, not independent data.
        .slots, .owned_input_generics, .diag_strings => false,
        // Temporary state of a resolution pass or a view.
        .inherited, .first_local, .retained, .frozen, .alias_depth, .signature_name, .provisional_layout, .collecting_inputs, .signature_names => false,
        // Compact keys and substitutions, and separately owned diagnostic text.
        .structs, .enums, .generic_type_cache, .diagnostics => false,
        else => true,
    };
}

pub fn write(w: *Writer, ctx: *const TypeContext) !void {
    if (ctx.inherited != null or ctx.alias_depth != 0 or
        ctx.collecting_inputs != null or ctx.signature_names.len != 0 or ctx.signature_name != .empty)
        return error.Uncacheable;
    inline for (std.enums.values(Field)) |field| {
        if (comptime direct(field)) try codec.write(w, @field(ctx, @tagName(field)));
    }
    try writeNominals(w, ctx.structs);
    try writeNominals(w, ctx.enums);
    try writeGenerics(w, ctx);
    try codec.write(w, @as(u32, @intCast(ctx.diagnostics.items.len)));
    for (ctx.diagnostics.items) |diag| try codec.write(w, diag);
}

/// Decode into the compilation arena. Discard that arena on failure. On success
/// the context owns its tables exactly as it does after checking from source.
pub fn read(a: Allocator, r: *Reader, items: usize) !TypeContext {
    var ctx = TypeContext{};
    inline for (std.enums.values(Field)) |field| {
        if (comptime direct(field)) try codec.read(a, r, &@field(ctx, @tagName(field)));
    }
    if (ctx.fn_sigs.rows.len != items or ctx.item_to_type.rows.len != items or
        ctx.types.len <= types.TY_ATOMIC_ORDERING or ctx.uf_parent.items.len != ctx.uf_bound.items.len or
        ctx.enum_payload_tys.items.len != ctx.enum_payload_field_names.items.len) return error.Corrupt;

    for (ctx.fn_sigs.rows, 0..) |row, id| {
        const sig = row orelse continue;
        if (sig.item_id != id or @as(usize, sig.param_start) + sig.param_len > ctx.fn_params.items.len or
            sig.inputs.len > types.TypeSubst.max_type_params or sig.ret_ty >= ctx.types.len or
            sig.owner_type_id >= ctx.types.len) return error.Corrupt;
        // The codec allocates even const slices from a. Adopt the allocation
        // instead of duplicating every input list through saveInputGenerics.
        if (sig.inputs.len != 0) try ctx.owned_input_generics.append(a, @constCast(sig.inputs));
    }
    try readNominals(a, r, &ctx.structs, ctx.types.len);
    try readNominals(a, r, &ctx.enums, ctx.types.len);
    try readGenerics(a, r, &ctx);
    try readDiagnostics(a, r, &ctx);
    try intern.rehash(&ctx, a, ctx.types.len * 2);
    return ctx;
}

// Keep the nominal tables columnar. Only substitutions have a pointer and
// fixed scratch arrays; their active prefixes are the complete bindings.
fn writeNominals(w: *Writer, table: anytype) !void {
    try codec.write(w, @as(u32, @intCast(table.len)));
    inline for (std.enums.values(@TypeOf(table).Field)) |field| {
        for (table.items(field)) |*value| {
            if (field == .subst) try writeSubst(w, value) else try codec.write(w, value.*);
        }
    }
}

fn readNominals(a: Allocator, r: *Reader, table: anytype, type_count: usize) !void {
    var count: u32 = undefined;
    try codec.read(a, r, &count);
    if (count > type_count) return error.Corrupt;
    try table.resize(a, count);
    inline for (std.enums.values(@TypeOf(table.*).Field)) |field| {
        for (table.items(field)) |*value| {
            if (field == .subst) try readSubst(a, r, value) else try codec.read(a, r, value);
        }
    }
}

const subst_header = .{ "scope", "block", "self_ty", "self_owner_sym", "impl_item", "len", "const_len" };

fn writeSubst(w: *Writer, s: *const types.TypeSubst) !void {
    // setItemScope clears block-local aliases. The declaration key fixes the
    // declaring block node in files that contain nested items.
    if (s.aliases != null) return error.Uncacheable;
    inline for (subst_header) |name| try codec.write(w, @field(s, name));
    for (s.params[0..s.len], s.args[0..s.len]) |param, arg| {
        try codec.write(w, param);
        try codec.write(w, arg);
    }
    for (s.const_params[0..s.const_len], s.const_args[0..s.const_len]) |param, arg| {
        try codec.write(w, param);
        try codec.write(w, arg);
    }
}

fn readSubst(a: Allocator, r: *Reader, s: *types.TypeSubst) !void {
    s.* = .{};
    inline for (subst_header) |name| try codec.read(a, r, &@field(s, name));
    if (s.len > s.params.len or s.const_len > s.const_params.len) return error.Corrupt;
    for (s.params[0..s.len], s.args[0..s.len]) |*param, *arg| {
        try codec.read(a, r, param);
        try codec.read(a, r, arg);
    }
    for (s.const_params[0..s.const_len], s.const_args[0..s.const_len]) |*param, *arg| {
        try codec.read(a, r, param);
        try codec.read(a, r, arg);
    }
}

// GenericTypeKey also indexes builtins with no source declaration. Preserve
// the actual key, trimming only suffixes equal to its default initialization.
fn writeGenerics(w: *Writer, ctx: *const TypeContext) !void {
    try codec.write(w, ctx.generic_type_cache.count());
    var it = ctx.generic_type_cache.iterator();
    while (it.next()) |entry| {
        const key = entry.key_ptr;
        var n: u8 = types.GenericTypeKey.max_type_args;
        while (n > 0 and key.getTypeArg(n - 1) == types.TY_ERROR) n -= 1;
        var m: u8 = types.GenericTypeKey.max_const_args;
        while (m > 0 and key.const_args[m - 1] == 0) m -= 1;
        try codec.write(w, key.item_id);
        try codec.write(w, n);
        try codec.write(w, m);
        for (0..n) |i| try codec.write(w, key.getTypeArg(i));
        for (key.const_args[0..m]) |arg| try codec.write(w, arg);
        try codec.write(w, entry.value_ptr.*);
    }
}

fn readGenerics(a: Allocator, r: *Reader, ctx: *TypeContext) !void {
    var count: u32 = undefined;
    try codec.read(a, r, &count);
    if (count > ctx.types.len) return error.Corrupt;
    try ctx.generic_type_cache.ensureTotalCapacity(a, count);
    for (0..count) |_| {
        var key = types.GenericTypeKey{ .item_id = undefined };
        var n: u8 = undefined;
        var m: u8 = undefined;
        try codec.read(a, r, &key.item_id);
        try codec.read(a, r, &n);
        try codec.read(a, r, &m);
        if (n > types.GenericTypeKey.max_type_args or m > key.const_args.len or
            (key.item_id != types.NONE and key.item_id >= ctx.item_to_type.rows.len)) return error.Corrupt;
        for (0..n) |i| {
            var ty: types.TypeId = undefined;
            try codec.read(a, r, &ty);
            if (ty >= ctx.types.len) return error.Corrupt;
            key.setTypeArg(i, ty);
        }
        for (key.const_args[0..m]) |*arg| try codec.read(a, r, arg);
        const slot = ctx.generic_type_cache.getOrPutAssumeCapacity(key);
        if (slot.found_existing) return error.Corrupt;
        try codec.read(a, r, slot.value_ptr);
        if (slot.value_ptr.* >= ctx.types.len) return error.Corrupt;
    }
}

fn readDiagnostics(a: Allocator, r: *Reader, ctx: *TypeContext) !void {
    var count: u32 = undefined;
    try codec.read(a, r, &count);
    if (count > r.bufferedLen()) return error.Corrupt;
    try ctx.diagnostics.resize(a, count);
    var strings = ctx.diag_strings.promote(a);
    defer ctx.diag_strings = strings.state;
    for (ctx.diagnostics.items) |*diag| try codec.read(strings.allocator(), r, diag);
}
