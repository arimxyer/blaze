//! Reuse only the ordering and hashing of a verified input inventory. The
//! caller still discovers the paths and reads every file on every probe.
const std = @import("std");
const cas = @import("../cas.zig");
const workspace = @import("../sema/workspace/mod.zig");
const Hash = std.crypto.hash.Blake3;
const Id = cas.ContentId;
const Bytes = []const u8;

pub const Name = struct {
    path: Bytes,
    explicit: bool = false,

    fn less(_: void, x: Name, y: Name) bool {
        return std.mem.lessThan(u8, x.path, y.path);
    }
};

fn canonical(names: []Name) []const Name {
    std.mem.sortUnstable(Name, names, {}, Name.less);
    var n: usize = 0;
    for (names) |name| {
        if (n != 0 and std.mem.eql(u8, names[n - 1].path, name.path)) {
            // An include under a workspace root is still a dependency.
            if (name.explicit) names[n - 1].explicit = true;
        } else {
            names[n] = name;
            n += 1;
        }
    }
    return names[0..n];
}

pub const Plan = struct {
    arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator),
    discovered: []const Name = &.{},
    sorted: []const Name = &.{},
    ids: []Id = &.{},
    checkpoints: []Pair = &.{},
    prefix: ?Id = null,
    with_deps: bool = false,

    const stride = 128;

    pub fn deinit(self: *Plan) void {
        self.arena.deinit();
        self.* = .{};
    }

    fn matches(self: *const Plan, names: []const Name) bool {
        if (names.len != self.discovered.len) return false;
        for (names, self.discovered) |name, old| {
            if (name.explicit != old.explicit or !std.mem.eql(u8, name.path, old.path)) return false;
        }
        return true;
    }

    pub fn order(cache: ?*Plan, names: []Name) ![]const Name {
        const self = cache orelse return canonical(names);
        if (self.matches(names)) return self.sorted;
        self.deinit();
        errdefer self.deinit();
        const a = self.arena.allocator();
        const owned = try a.dupe(Name, names);
        for (owned) |*name| name.path = try a.dupe(u8, name.path);
        self.discovered = owned;
        self.sorted = canonical(try a.dupe(Name, owned));
        self.ids = try a.alloc(Id, self.sorted.len);
        self.checkpoints = try a.alloc(Pair, self.sorted.len / stride);
        return self.sorted;
    }

    /// A checkpoint covers both keys, including the observed roots, symlinks,
    /// and negative probes hashed before the sorted paths. Do not modify a
    /// checkpoint until all reads and publication guards have succeeded.
    pub fn fold(cache: ?*Plan, base: Hash, names: []const Name, sums: []const Id, with_deps: bool) Pair {
        var pair = Pair{ .image = base, .dependencies = base };
        var start: usize = 0;
        if (cache) |self| {
            var prefix: Id = undefined;
            base.final(&prefix);
            if (self.prefix != null and self.with_deps == with_deps and cas.idEql(self.prefix.?, prefix)) {
                for (self.checkpoints, 0..) |_, i| {
                    const end = (i + 1) * stride;
                    if (!std.mem.eql(u8, std.mem.sliceAsBytes(sums[start..end]), std.mem.sliceAsBytes(self.ids[start..end]))) break;
                    start = end;
                }
                if (start != 0) pair = self.checkpoints[start / stride - 1];
            }
            self.prefix = prefix;
            self.with_deps = with_deps;
            @memcpy(self.ids[start..], sums[start..]);
        }
        for (names[start..], sums[start..], start + 1..) |name, *id, end| {
            addField(&pair.image, name.path);
            pair.image.update(id);
            if (with_deps) {
                addField(&pair.dependencies, name.path);
                if (!name.explicit and workspace.isSource(name.path)) {
                    pair.dependencies.update(&.{0});
                } else {
                    pair.dependencies.update(&.{1});
                    pair.dependencies.update(id);
                }
            }
            if (cache) |self| if (end % stride == 0) {
                self.checkpoints[end / stride - 1] = pair;
            };
        }
        return pair;
    }
};

const Pair = struct { image: Hash, dependencies: Hash };

pub fn addField(h: *Hash, bytes: Bytes) void {
    var size: [8]u8 = undefined;
    std.mem.writeInt(u64, &size, bytes.len, .little);
    h.update(&size);
    h.update(bytes);
}

test "watch inventory checkpoints preserve explicit reads, changed prefixes and late edits" {
    const t = std.testing;
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    var plan: Plan = .{};
    defer plan.deinit();
    var names: [2 * Plan.stride + 2]Name = undefined;
    for (names[0 .. names.len - 1], 0..) |*name, i| name.* = .{ .path = try std.fmt.allocPrint(arena.allocator(), "lib/{d}.rs", .{i}) };
    names[names.len - 1] = .{ .path = names[0].path, .explicit = true };
    var sums: [names.len - 1]Id = @splat(cas.zero_id);
    var base = Hash.init(.{});
    for (0..6) |step| {
        switch (step) {
            1 => sums[2 * Plan.stride][0] = 1,
            2 => sums[Plan.stride][0] = 2,
            3 => sums[0][0] = 3,
            4 => base.update("?new"),
            5 => names[names.len - 1].explicit = false,
            else => {},
        }
        const sorted = try Plan.order(&plan, &names);
        try t.expectEqual(step != 5, sorted[0].explicit);
        var one_shot = names;
        const expected = Plan.fold(null, base, try Plan.order(null, &one_shot), &sums, true);
        const actual = Plan.fold(&plan, base, sorted, &sums, true);
        inline for (.{ "image", "dependencies" }) |field| {
            var a: Id = undefined;
            var b: Id = undefined;
            @field(expected, field).final(&a);
            @field(actual, field).final(&b);
            try t.expectEqual(a, b);
        }
    }
}
