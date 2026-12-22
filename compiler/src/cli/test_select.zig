//! Chooses the tests that one invocation lowers and runs.
const std = @import("std");
const Allocator = std.mem.Allocator;
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const Bytes = []const u8;

pub const Mode = enum { normal, ignored, all };

/// A trailing `$` anchors a filter to the end of the name.
const Pattern = struct {
    kind: enum { whole, suffix, substring },
    text: Bytes,
    /// Horspool shifts. std.mem.find rebuilds its table for every name.
    skip: [256]u8 = undefined,

    fn init(text: Bytes, exact: bool) Pattern {
        if (exact) return .{ .kind = .whole, .text = text };
        if (std.mem.endsWith(u8, text, "$")) return .{ .kind = .suffix, .text = text[0 .. text.len - 1] };
        var self: Pattern = .{ .kind = .substring, .text = text };
        if (text.len == 0) return self;
        // A shift shorter than the ideal one is still correct.
        @memset(&self.skip, @as(u8, @intCast(@min(text.len, 255))));
        for (text[0 .. text.len - 1], 1..) |byte, used| self.skip[byte] = @intCast(@min(text.len - used, 255));
        return self;
    }

    fn matches(self: *const Pattern, name: Bytes) bool {
        const text = self.text;
        switch (self.kind) {
            .whole => return std.mem.eql(u8, name, text),
            .suffix => return std.mem.endsWith(u8, name, text),
            .substring => {},
        }
        if (text.len == 0) return true;
        const head = text[0 .. text.len - 1];
        var end = text.len;
        while (end <= name.len) {
            const last = name[end - 1];
            if (last == text[head.len] and std.mem.eql(u8, name[end - text.len ..][0..head.len], head)) return true;
            end += self.skip[last];
        }
        return false;
    }
};

pub const Selector = struct {
    filters: []const Bytes,
    exact: bool,
    mode: Mode,
    /// Stored packages have no indexed member crates. Their dependencies are
    /// recognized by the absolute path of the crate root.
    stored: bool,

    /// Returns ascending rows of the complete test list, owned by `a`.
    pub fn rows(self: Selector, a: Allocator, ws: *const workspace.Workspace, res: *const resolve.ResolveResult) ![]u32 {
        const patterns = try a.alloc(Pattern, self.filters.len);
        defer a.free(patterns);
        for (self.filters, patterns) |text, *pattern| pattern.* = .init(text, self.exact);

        var kept: std.ArrayList(u32) = .empty;
        errdefer kept.deinit(a);
        const item_files = res.items.items(.file_id);
        const owners = ws.files.items(.crate_id);
        for (res.test_items.items, 0..) |entry, row| {
            // Test the names last. Most of them can belong to dependencies.
            if (self.mode == .ignored and !entry.ignored) continue;
            if (self.dependency(ws, owners[item_files[entry.item_id]])) continue;
            for (patterns) |*pattern| {
                if (pattern.matches(entry.qualified_name)) break;
            } else if (patterns.len != 0) continue;
            try kept.append(a, @intCast(row));
        }
        return kept.toOwnedSlice(a);
    }

    fn dependency(self: Selector, ws: *const workspace.Workspace, owner: u32) bool {
        if (owner == 0) return false;
        if (!self.stored) return owner >= ws.indexed_crates;
        const root = ws.crates.items(.root_file)[owner];
        return root != workspace.NONE and std.fs.path.isAbsolute(ws.interner.get(ws.files.items(.path)[root]));
    }

    /// Narrows this invocation's list to `selected`. Pass the allocator of the
    /// names unless a session retains them.
    pub fn keep(self: Selector, tests: *std.ArrayListUnmanaged(resolve.TestEntry), selected: []const u32, names: ?Allocator) void {
        if (names) |a| {
            var next: usize = 0;
            for (tests.items, 0..) |entry, row| {
                if (next < selected.len and selected[next] == row) next += 1 else a.free(entry.qualified_name);
            }
        }
        // Rows ascend, so a move never overwrites an entry that is still needed.
        for (selected, 0..) |row, at| {
            tests.items[at] = tests.items[row];
            if (self.mode != .normal) tests.items[at].ignored = false;
        }
        tests.items.len = selected.len;
    }
};

test "test filters agree with a plain search at every length and alignment" {
    const t = std.testing;
    // Two letters give many partial matches. The long filters exceed the
    // range of one shift byte.
    var name: [700]u8 = undefined;
    var random = std.Random.DefaultPrng.init(7);
    for (&name) |*byte| byte.* = if (random.random().boolean()) 'a' else 'b';
    for ([_]usize{ 0, 1, 2, 3, 7, 52, 255, 256, 257, 400 }) |len| {
        for ([_]usize{ 0, 1, 130, 300 }) |at| {
            const pattern = Pattern.init(name[at..][0..len], false);
            for ([_]usize{ 0, 1, 51, 256, 430, 699, 700 }) |end| {
                const expected = std.mem.find(u8, name[0..end], pattern.text) != null;
                try t.expectEqual(expected, pattern.matches(name[0..end]));
            }
        }
    }
    try t.expect(Pattern.init("tests::one$", false).matches("module::tests::one"));
    try t.expect(!Pattern.init("tests::one$", false).matches("tests::one_more"));
    try t.expect(!Pattern.init("one", true).matches("tests::one"));
    try t.expect(Pattern.init("one$", true).matches("one$"));
}
