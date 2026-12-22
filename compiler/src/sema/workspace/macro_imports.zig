//! Resolve path imports before the regular item resolver runs. Only select
//! dependency exports for names that actually occur in macro invocations.
const std = @import("std");
const cas = @import("../../cas.zig");
const addField = @import("../../store/inventory.zig").addField;
const lexer = @import("../../front/lexer.zig");
const macro = @import("../../front/macro/mod.zig");
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("mod.zig");
const FileId = workspace.FileId;
const Allocator = std.mem.Allocator;

pub const Call = struct {
    alias: []const u8,
    name: []const u8,
    local: ?[]const u8 = null,
    glob: bool = false,
};

/// The dependency plan does not cover member sources or `super` imports.
/// Rebind on the current graph, then reuse the pure expansion only when its
/// entire ordered environment matches. No token pointers survive a reload.
pub const Cache = struct {
    const a = std.heap.smp_allocator;
    entries: std.ArrayList(Entry) = .empty,

    pub const Entry = struct {
        key: ?cas.ContentId = null,
        arena: std.heap.ArenaAllocator = .init(a),
        result: ?*workspace.SourceFileRow = null,

        pub fn matches(self: *const Entry, key: cas.ContentId) bool {
            return cas.idEql(self.key orelse return false, key);
        }

        pub fn replace(self: *Entry, key: cas.ContentId, row: workspace.SourceFileRow, src: ?[]const u8, cfg: macro.CfgEnv) !void {
            self.arena.deinit();
            self.* = .{};
            if (src) |text| {
                const alloc = self.arena.allocator();
                const result = try alloc.create(workspace.SourceFileRow);
                result.* = try @import("expansion.zig").parseExpanded(alloc, row, try alloc.dupe(u8, text), cfg, true);
                self.result = result;
            }
            // A completed pass with no substitution is also reusable.
            self.key = key;
        }

        pub fn borrow(self: *const Entry, alloc: Allocator, row: workspace.SourceFileRow) !?workspace.SourceFileRow {
            const saved = self.result orelse return null;
            return try saved.borrowForDiscovery(alloc, row.path, row.crate_id);
        }
    };

    pub fn prepare(self: *Cache, count: usize) !void {
        const old = self.entries.items.len;
        if (count < old) for (self.entries.items[count..]) |*entry| entry.arena.deinit();
        try self.entries.resize(a, count);
        if (count > old) @memset(self.entries.items[old..], .{});
    }

    pub fn deinit(self: *Cache) void {
        for (self.entries.items) |*entry| entry.arena.deinit();
        self.entries.deinit(a);
        self.* = .{};
    }

    pub fn fileKey(scope: cas.ContentId, row: workspace.SourceFileRow, path: []const u8, bindings: []const Call) cas.ContentId {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(&scope);
        addField(&h, path);
        h.update(if (cas.idEql(row.content_id, cas.zero_id)) &cas.hashDomain("blaze.src.v1", row.src) else &row.content_id);
        // This key stays in memory. Frame the ordered bindings directly in
        // one stream instead of finalizing two digests per invocation.
        for (bindings) |call| {
            const offset = @intFromPtr(call.local.?.ptr) - @intFromPtr(row.src.ptr);
            h.update(&std.mem.toBytes(offset));
            addField(&h, call.alias);
            addField(&h, call.name);
            h.update(&.{@intFromBool(call.glob)});
        }
        var key: cas.ContentId = undefined;
        h.final(&key);
        return key;
    }
};

test "watch macro fingerprints frame binding names and preserve order, location and glob precedence" {
    const t = std.testing;
    var ws = try workspace.Workspace.loadFromSource(t.allocator, "app", "fn a() {} fn b() {}");
    defer ws.deinit(t.allocator);
    const row = ws.files.get(0);
    const first = Call{ .alias = "ab", .name = "c", .local = row.src[3..4] };
    const second = Call{ .alias = "a", .name = "bc", .local = first.local };
    const key = Cache.fileKey(cas.zero_id, row, "lib.rs", &.{ first, second });
    var moved = second;
    moved.local = row.src[13..14];
    var glob = second;
    glob.glob = true;
    for ([_][2]Call{ .{ second, first }, .{ first, moved }, .{ first, glob } }) |bindings| {
        try t.expect(!cas.idEql(key, Cache.fileKey(cas.zero_id, row, "lib.rs", &bindings)));
    }
}

const Use = struct {
    alias: []const u8,
    name: []const u8,
    local: ?[]const u8,
    glob: bool,
};

const Scope = struct {
    uses: std.ArrayList(Use) = .empty,
    children: std.ArrayList(struct { start: usize, end: usize, scope: *Scope }) = .empty,

    fn at(self: *const Scope, pos: usize) *const Scope {
        for (self.children.items) |child| {
            if (pos >= child.start and pos < child.end) return child.scope.at(pos);
        }
        return self;
    }
};

pub const Index = struct {
    ws: *const workspace.Workspace,
    tmp: Allocator,
    parents: []FileId,
    roots: []?*Scope,

    pub fn init(ws: *const workspace.Workspace, tmp: Allocator) !Index {
        const parents = try tmp.alloc(FileId, ws.files.len);
        @memset(parents, workspace.NONE);
        var links = ws.mod_files.iterator();
        while (links.next()) |entry| parents[entry.value_ptr.*] = @intCast(entry.key_ptr.* >> 32);
        const roots = try tmp.alloc(?*Scope, ws.files.len);
        @memset(roots, null);
        return .{ .ws = ws, .tmp = tmp, .parents = parents, .roots = roots };
    }

    pub fn collect(self: Index, id: FileId, calls: *std.ArrayList(Call)) !void {
        const row = self.ws.files.get(id);
        const tags = row.lexed.tokens.items(.tag);
        var pos: usize = 1;
        while (std.mem.findScalarPos(u8, std.mem.sliceAsBytes(tags), pos, @backingInt(lexer.TokenTag.bang))) |j| {
            pos = j + 1;
            if (pos >= tags.len or !tags[j - 1].isIdentLike() or !macro.isOpenDelim(tags[pos])) continue;
            const name = row.lexed.slice(row.src, j - 1);
            if (j >= 2 and tags[j - 2] == .colon_colon) {
                if (j < 3 or !tags[j - 3].isIdentLike()) continue;
                // Accept ::alias::name! but exclude suffixes of longer paths.
                if (j >= 5 and tags[j - 4] == .colon_colon) {
                    const prev = tags[j - 5];
                    if (prev.isIdentLike() or prev == .kw_crate or prev == .kw_self or prev == .kw_super or prev == .colon_colon) continue;
                }
                try calls.append(self.tmp, .{ .alias = row.lexed.slice(row.src, j - 3), .name = name });
                continue;
            }
            const scope = (try self.root(id)).at(j);
            for (scope.uses.items) |use| {
                if (use.local) |local| if (!std.mem.eql(u8, local, name)) continue;
                try calls.append(self.tmp, .{ .alias = use.alias, .name = if (use.local == null) name else use.name, .local = name, .glob = use.glob });
            }
        }
    }

    fn root(self: Index, id: FileId) Allocator.Error!*Scope {
        if (self.roots[id]) |scope| return scope;
        const scope = try self.tmp.create(Scope);
        scope.* = .{};
        self.roots[id] = scope;
        const row = self.ws.files.get(id);
        if (!row.ast.cfg_disabled_nodes.contains(0)) try self.indexItems(id, scope, null, row.ast.rootItems());
        return scope;
    }

    fn indexItems(self: Index, id: FileId, scope: *Scope, parent: ?*Scope, items: []const parser.NodeIndex) Allocator.Error!void {
        const row = self.ws.files.get(id);
        const ast = &row.ast;
        for (items) |node| {
            if (ast.nodes.items(.tag)[node] != .item_use or ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
            try self.bind(id, scope, parent, ast.nodes.items(.lhs)[node], ast.nodes.items(.rhs)[node], null, 0);
        }
        // Inline modules have separate import scopes, independent of declaration order.
        for (items) |node| {
            if (ast.nodes.items(.tag)[node] != .item_mod or ast.nodes.items(.rhs)[node] == parser.null_node) continue;
            const start = ast.nodes.items(.main_tok)[node] + 2;
            const tags = row.lexed.tokens.items(.tag);
            if (start >= tags.len or tags[start] != .l_brace) continue;
            var end = start + 1;
            var level: usize = 1;
            while (end < tags.len and level != 0) : (end += 1) {
                if (tags[end] == .l_brace) level += 1;
                if (tags[end] == .r_brace) level -= 1;
            }
            const child = try self.tmp.create(Scope);
            child.* = .{};
            try scope.children.append(self.tmp, .{ .start = start, .end = end, .scope = child });
            if (ast.cfg_disabled_nodes.contains(node) or (!self.ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
            try self.indexItems(id, child, scope, ast.extra_data.items[ast.nodes.items(.lhs)[node]..ast.nodes.items(.rhs)[node]]);
        }
    }

    fn bind(self: Index, id: FileId, scope: *Scope, parent: ?*Scope, start: u32, end: u32, prefix: ?u32, depth: usize) Allocator.Error!void {
        if (start >= end or depth >= 128) return;
        const row = self.ws.files.get(id);
        const tags = row.lexed.tokens.items(.tag);
        var i = start;
        if (tags[i] == .colon_colon) i += 1;
        var base = prefix;
        if (i + 1 < end and tags[i + 1] == .colon_colon) {
            if (base != null) return; // Exported macros live at the crate root.
            base = i;
            i += 2;
        }
        if (i >= end) return;
        if (tags[i] == .l_brace) {
            var level: usize = 0;
            var first = i + 1;
            for (first..end) |j| {
                if (level == 0 and (tags[j] == .comma or tags[j] == .r_brace)) {
                    try self.bind(id, scope, parent, first, @intCast(j), base, depth + 1);
                    if (tags[j] == .r_brace) break;
                    first = @intCast(j + 1);
                } else if (tags[j] == .l_brace) level += 1 else if (tags[j] == .r_brace) level -= 1;
            }
            return;
        }
        const root_tok = base orelse return;
        if (i + 1 < end and tags[i + 1] == .colon_colon) return;
        const name = row.lexed.slice(row.src, i);
        const local = if (i + 2 < end and tags[i + 1] == .kw_as) row.lexed.slice(row.src, i + 2) else name;
        const glob = tags[i] == .star;
        if (tags[root_tok] == .kw_super) {
            const outer = parent orelse if (self.parents[id] != workspace.NONE) try self.root(self.parents[id]) else return;
            for (outer.uses.items) |use| {
                if (glob) {
                    try scope.uses.append(self.tmp, .{ .alias = use.alias, .name = use.name, .local = use.local, .glob = true });
                } else if (use.local == null or std.mem.eql(u8, use.local.?, name)) {
                    try scope.uses.append(self.tmp, .{ .alias = use.alias, .name = if (use.local == null) name else use.name, .local = local, .glob = false });
                }
            }
        } else if (tags[root_tok].isIdentLike()) {
            try scope.uses.append(self.tmp, .{ .alias = row.lexed.slice(row.src, root_tok), .name = name, .local = if (glob) null else local, .glob = glob });
        }
    }
};
