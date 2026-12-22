//! What body checking needs from a declaration table, without a scan of every
//! item. It holds item IDs only, so it stays valid when edits move AST nodes.
const std = @import("std");
const Allocator = std.mem.Allocator;
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const keys = @import("../function_keys.zig");
const Cache = @import("../function_cache.zig").Cache;
const Issue = @import("../borrowck.zig").Issue;
const FnSig = @import("types.zig").FnSig;

pub const BodyIndex = struct {
    /// Nominal types and aliases.
    declarations: usize,
    signatures: usize,
    getter_bytes: usize,
    /// Bodies with a function cache row that can be reused.
    cached: []const u32,
    /// The other bodies, mostly functions inside a block. The declaration
    /// digest binds their complete text, so one successful check settles each
    /// of them for as long as the caller restores the same declarations.
    pending: []u32,
    settled: usize = 0,

    pub fn init(a: Allocator, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, signatures: []const ?FnSig) !BodyIndex {
        var cached: std.ArrayList(u32) = .empty;
        var pending: std.ArrayList(u32) = .empty;
        var declarations: usize = 0;
        var count: usize = 0;
        for (res.items.items(.kind), signatures, 0..) |kind, signature, i| {
            switch (kind) {
                .struct_def, .union_def, .enum_def, .type_alias => declarations += 1,
                else => {},
            }
            if (signature == null) continue;
            count += 1;
            const id: u32 = @intCast(i);
            if (keys.reusable(ws, res, id)) {
                try cached.append(a, id);
                continue;
            }
            const ast = &ws.files.items(.ast)[res.items.items(.file_id)[id]];
            if (ast.fnInfo(res.items.items(.ast_node)[id]).body != parser.null_node) try pending.append(a, id);
        }
        return .{
            .declarations = declarations,
            .signatures = count,
            .getter_bytes = getterBytes(res),
            .cached = cached.items,
            .pending = pending.items,
        };
    }

    /// Append the bodies that this invocation must check to an empty list.
    pub fn collect(self: *const BodyIndex, gpa: Allocator, cache: *Cache, ids: *std.ArrayList(u32)) !void {
        for (self.cached) |id| {
            if (!cache.rows[id].clean) try ids.append(gpa, id);
        }
        cache.check_hits += self.cached.len - ids.items.len + self.settled;
        try ids.appendSlice(gpa, self.pending);
        cache.checked += ids.items.len;
        cache.signature_hits += self.signatures;
    }

    /// Call after every collected body was checked. A body with an issue stays
    /// pending, so the next invocation reports the issue again.
    pub fn settle(self: *BodyIndex, gpa: Allocator, issues: []const Issue) !void {
        if (self.pending.len == 0) return;
        var failed: std.AutoHashMapUnmanaged(u32, void) = .empty;
        defer failed.deinit(gpa);
        for (issues) |issue| try failed.put(gpa, issue.item, {});
        var kept: usize = 0;
        for (self.pending) |id| {
            if (!failed.contains(id)) continue;
            self.pending[kept] = id;
            kept += 1;
        }
        self.settled += self.pending.len - kept;
        self.pending.len = kept;
    }
};

/// Upper bound on the generated names of static and constant getters.
pub fn getterBytes(res: *const resolve.ResolveResult) usize {
    var bytes: usize = 0;
    for (res.items.items(.kind)) |kind| if (kind == .static_def or kind == .const_def) {
        bytes += "__blaze_static_4294967295".len;
    };
    return bytes;
}
