//! Resolver tables after signature collection, before lowering appends local impls.
const std = @import("std");
const parser = @import("../../front/parser/mod.zig");
const codec = @import("../table_codec.zig");
const workspace = @import("../workspace/mod.zig");
const scopes = @import("scopes.zig");
const ResolveResult = scopes.ResolveResult;
const Field = std.meta.FieldEnum(ResolveResult);
const index_fields = .{ "tables", "masks", "blankets", "supers" };
const item_indexes = [_]Field{ .item_by_node, .block_types };

fn direct(field: Field) bool {
    return switch (field) {
        .trait_index, .impl_methods, .item_by_node, .block_types, .block_parents => false,
        else => true,
    };
}

pub fn write(w: *std.Io.Writer, res: *const ResolveResult) !void {
    inline for (std.enums.values(Field)) |field| {
        if (comptime direct(field)) try codec.write(w, @field(res, @tagName(field)));
    }
    inline for (index_fields) |name| try codec.write(w, @field(res.trait_index, name));

    // Keep the winning item for each key. Its row and declaring block supply
    // the entire key, including the node number in the new parse.
    inline for (item_indexes) |field| {
        const map = &@field(res, @tagName(field));
        try codec.write(w, map.count());
        var items = map.valueIterator();
        while (items.next()) |item| try codec.write(w, item.*);
    }
    try codec.write(w, res.block_parents.count());
    var parents = res.block_parents.iterator();
    while (parents.next()) |entry| {
        try codec.write(w, entry.key_ptr.*);
        try codec.write(w, entry.value_ptr.*);
    }
}

/// Allocate in the snapshot arena. Discard the arena if decoding fails.
pub fn read(a: std.mem.Allocator, r: *std.Io.Reader, ws: *const workspace.Workspace, changes: anytype) !ResolveResult {
    var res: ResolveResult = .{};
    inline for (std.enums.values(Field)) |field| {
        if (comptime direct(field)) try codec.read(a, r, &@field(res, @tagName(field)));
    }
    const index = &res.trait_index;
    inline for (index_fields) |name| try codec.read(a, r, &@field(index, name));
    if (res.file_scopes.items.len != ws.files.len or res.indexed_impls != res.trait_impls.items.len or
        index.supers.len > index.supers.rows.len or index.masks.items.len != index.blankets.items.len)
        return error.Corrupt;
    for (index.blankets.items) |id| if (id >= res.indexed_impls) return error.Corrupt;
    for (res.test_items.items) |test_item| if (test_item.item_id >= res.items.len) return error.Corrupt;

    const files = res.items.items(.file_id);
    const nodes = res.items.items(.ast_node);
    for (files, nodes, res.items.items(.impl_node)) |file, *node, *impl| {
        node.* = try rebase(ws, changes, file, node.*);
        if (impl.* != parser.null_node) impl.* = try rebase(ws, changes, file, impl.*);
    }
    for (res.trait_impls.items) |*row| {
        row.impl_node = try rebase(ws, changes, row.file_id, row.impl_node);
    }
    for (res.from_methods.items) |*method| {
        if (method.item >= files.len) return error.Corrupt;
        method.target = try rebase(ws, changes, files[method.item], method.target);
    }
    var blocks = res.declaring_block.iterator();
    while (blocks.next()) |entry| {
        const item = entry.key_ptr.*;
        if (item >= files.len) return error.Corrupt;
        entry.value_ptr.* = try rebase(ws, changes, files[item], entry.value_ptr.*);
    }

    // Insert only rebased keys. Never build a hash table in old node space.
    inline for (item_indexes) |field| {
        const map = &@field(res, @tagName(field));
        var count: u32 = undefined;
        try codec.read(a, r, &count);
        if (count > files.len) return error.Corrupt;
        try map.ensureTotalCapacity(a, count);
        for (0..count) |_| {
            var item: scopes.ItemId = undefined;
            try codec.read(a, r, &item);
            if (item >= files.len) return error.Corrupt;
            if (field == .item_by_node) {
                map.putAssumeCapacity(.{ .file = files[item], .node = nodes[item] }, item);
            } else {
                const block = res.declaring_block.get(item) orelse return error.Corrupt;
                map.putAssumeCapacity(.{ .block = .{ .file = files[item], .node = block }, .name = res.items.items(.name)[item] }, item);
            }
        }
        if (map.count() != count) return error.Corrupt;
    }
    var count: u32 = undefined;
    try codec.read(a, r, &count);
    if (count > res.declaring_block.count()) return error.Corrupt;
    try res.block_parents.ensureTotalCapacity(a, count);
    for (0..count) |_| {
        var child: scopes.BlockNode = undefined;
        var parent: scopes.NodeIndex = undefined;
        try codec.read(a, r, &child);
        try codec.read(a, r, &parent);
        child.node = try rebase(ws, changes, child.file, child.node);
        parent = try rebase(ws, changes, child.file, parent);
        res.block_parents.putAssumeCapacity(child, parent);
    }
    if (res.block_parents.count() != count) return error.Corrupt;

    // finish owns the aligned lookup slots; impl_methods borrows them and
    // the builtin rows, so it must be attached only after finalization.
    try index.finish(a);
    res.impl_methods = index.builtinMethods();
    return res;
}

fn rebase(ws: *const workspace.Workspace, changes: anytype, file: scopes.FileId, old: scopes.NodeIndex) !scopes.NodeIndex {
    if (file >= ws.files.len) return error.Corrupt;
    const node = if (changes.shifted(file)) try changes.node(file, old) else old;
    if (node >= ws.files.items(.ast)[file].nodes.len) return error.Corrupt;
    return node;
}
