//! Retain the loader's output before imported macros or patches replace rows.
//! A watch session releases each borrowing workspace before the next load.
const std = @import("std");
const Allocator = std.mem.Allocator;
const cas = @import("../../cas.zig");
const loader = @import("../parallel_loader.zig");
const api = @import("mod.zig");

pub const Resident = struct {
    entry: ?Generation = null,

    pub const Generation = struct {
        key: cas.ContentId,
        deps: api.Workspace,
        committed: bool = false,
        // An imported macro can declare modules after the parallel loader
        // has finished. Retain their local parses, not the subsequent imports.
        late_arena: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
        late: std.AutoHashMapUnmanaged(cas.ContentId, struct {
            input: []const u8,
            row: api.SourceFileRow,
        }) = .empty,
    };

    pub fn deinit(self: *Resident, gpa: Allocator) void {
        if (self.entry) |*entry| {
            entry.late_arena.deinit();
            entry.deps.deinit(gpa);
        }
        self.entry = null;
    }

    /// The caller proved the inventory was stable through publication.
    pub fn commit(self: *Resident) void {
        if (self.entry) |*entry| entry.committed = true;
    }

    pub fn load(self: *Resident, gpa: Allocator, front: Allocator, io: std.Io, ws: *api.Workspace, opts: api.LoadOptions, specs: []const loader.CrateLoadSpec) !void {
        const key = opts.resident_key.?;
        if (self.entry) |*entry| {
            if (entry.committed and cas.idEql(entry.key, key)) {
                try attach(front, ws, &entry.deps);
                ws.resident_hits = entry.deps.files.len;
                return;
            }
        }

        self.deinit(gpa);
        var deps = try api.Workspace.initEmpty(gpa, ws.include_tests);
        errdefer deps.deinit(gpa);
        // These rows outlive the invocation. Keep verified registry source
        // IDs and compute mutable ones once, before the first overlay.
        deps.compute_content_hashes = true;
        deps.observations = ws.observations;
        // Reserve member IDs without retaining any member rows or symbols.
        // The loader and registry address external crates by their plan IDs.
        try deps.crates.ensureTotalCapacity(gpa, ws.crates.len + specs.len);
        deps.crates.len = ws.crates.len;
        try loader.loadCratesParallel(gpa, io, &deps, opts, specs);
        deps.observations = null;
        try attach(front, ws, &deps);
        ws.dep_probe_ns = deps.dep_probe_ns;
        ws.parse_expand_ns = deps.parse_expand_ns;
        ws.global_registry_hits = deps.global_registry_hits;
        ws.dep_pack_hits = deps.dep_pack_hits;
        ws.dep_pack_misses = deps.dep_pack_misses;
        self.entry = .{ .key = key, .deps = deps };
    }
};

test "late dependency parses isolate reachability and recheck source, cfg and include inputs" {
    const t = std.testing;
    const parseDisk = @import("batch.zig").parseDisk;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    const source = "#[cfg(feature = \"active\")] pub fn one() {}";
    const changed = "#[cfg(feature = \"active\")] pub fn two() {}";
    try dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = source });
    try dir.writeFile(t.io, .{ .sub_path = "external.rs", .data = "const TEXT: &str = include_str!(\"value\");" });
    const child = try dir.realPathFileAlloc(t.io, "child.rs", t.allocator);
    defer t.allocator.free(child);
    const external = try dir.realPathFileAlloc(t.io, "external.rs", t.allocator);
    defer t.allocator.free(external);
    var resident = Resident{ .entry = .{ .key = cas.hashRaw("deps"), .deps = try api.Workspace.initEmpty(t.allocator, false) } };
    defer resident.deinit(t.allocator);
    for ([_][]const u8{ "first", "other", "third", "last" }, 0..) |text, step| {
        try dir.writeFile(t.io, .{ .sub_path = "value", .data = text });
        if (step == 3) try dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = changed });
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        var ws = try api.Workspace.initEmpty(a, false);
        defer ws.deinit(a);
        var reads = @import("../../front/macro/mod.zig").Observations{ .arena = a };
        ws.observations = &reads;
        ws.late_dependencies = &resident.entry.?;
        var row = try parseDisk(a, null, t.io, &ws, 1, child, &.{ .features = if (step == 2) &.{"active"} else &.{} }, null);
        try t.expectEqualStrings(if (step == 3) changed else source, row.src);
        try t.expectEqual(step != 2, row.ast.cfg_disabled_nodes.contains(row.ast.rootItems()[0]));
        try t.expect(!row.ast.cfg_disabled_nodes.contains(0));
        try row.ast.cfg_disabled_nodes.put(a, 0, {});
        const included = try parseDisk(a, null, t.io, &ws, 1, external, &.{}, null);
        try t.expect(std.mem.find(u8, included.src, text) != null);
        const path = try dir.realPathFileAlloc(t.io, "value", a);
        try t.expectEqual(cas.hashRaw(text), reads.files.get(path).?.?);
        if (step == 0) resident.commit();
    }
}

fn attach(front: Allocator, ws: *api.Workspace, deps: *const api.Workspace) !void {
    const base: api.FileId = @intCast(ws.files.len);
    try ws.crates.ensureTotalCapacity(front, deps.crates.len);
    try ws.files.ensureUnusedCapacity(front, deps.files.len);
    try ws.mod_files.ensureUnusedCapacity(front, deps.mod_files.count());
    // Reproduce publication order in the current interner. Only the row
    // headers are private: the source, tokens and AST storage stay frozen.
    for (ws.crates.len..deps.crates.len) |id| {
        var crate = deps.crates.get(id);
        crate.name = try ws.interner.intern(front, deps.interner.get(crate.name));
        crate.edition = try ws.interner.intern(front, deps.interner.get(crate.edition));
        for (0..crate.file_len) |offset| {
            var row = deps.files.get(crate.file_start + offset);
            row.path = try ws.interner.intern(front, deps.interner.get(row.path));
            row.batch_owned = true;
            row.owns_src = false;
            ws.files.appendAssumeCapacity(row);
        }
        crate.file_start += base;
        if (crate.root_file != api.NONE) crate.root_file += base;
        ws.crates.appendAssumeCapacity(crate);
        ws.recordSysrootTier(crate.sysroot_tier);
    }
    var edges = deps.mod_files.iterator();
    while (edges.next()) |edge| {
        ws.mod_files.putAssumeCapacity(edge.key_ptr.* + (@as(u64, base) << 32), base + edge.value_ptr.*);
    }

    // Member heaps already belong to this load. Only external crates have packs.
    std.debug.assert(ws.dep_packs.capacity() == 0);
    const start = ws.dep_heaps.items.len;
    try ws.dep_heaps.appendSlice(front, deps.dep_heaps.items);
    ws.borrowed_heap_start = start;
    ws.dep_packs = deps.dep_packs;
}

test "an uncommitted dependency read cannot poison the next verified load" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "pub mod leaf;" });
    const root = try tmp.dir.realPathFileAlloc(t.io, "lib.rs", t.allocator);
    defer t.allocator.free(root);
    var resident: Resident = .{};
    defer resident.deinit(t.allocator);

    const stable = "pub fn answer() -> i32 { 1 }";
    const changed = "pub fn answer() -> i32 { 2 }";
    for ([_][]const u8{ changed, stable, stable, changed }, 0..) |text, i| {
        // The first read races an edit after verification. The original
        // bytes return before the next load, so it sees the same key.
        if (i != 2) try tmp.dir.writeFile(t.io, .{ .sub_path = "leaf.rs", .data = text });
        var arena = std.heap.ArenaAllocator.init(t.allocator);
        defer arena.deinit();
        const front = arena.allocator();
        var ws = try api.Workspace.loadFromSource(front, "app", "fn main() {}");
        defer ws.deinit(front);
        ws.compute_content_hashes = false;
        try resident.load(t.allocator, front, t.io, &ws, .{
            .resident_key = cas.hashRaw(if (i == 3) changed else stable),
            .jobs = 1,
            .heap_policy = .disabled,
        }, &.{.{ .crate_id = 1, .name = "dep", .root_path = root, .cfg = .{} }});
        const parent = ws.crates.items(.root_file)[1];
        const child = ws.lookupModFile(parent, ws.files.items(.ast)[parent].rootItems()[0]) orelse return error.MissingChild;
        try t.expectEqualStrings(text, ws.files.items(.src)[child]);
        try t.expectEqual(cas.hashDomain("blaze.src.v1", text), ws.files.items(.content_id)[child]);
        try t.expectEqual(@as(usize, if (i == 2) 2 else 0), ws.resident_hits);
        if (i != 0) resident.commit();
    }
}
