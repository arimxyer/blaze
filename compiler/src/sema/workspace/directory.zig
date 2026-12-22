const std = @import("std");
const Allocator = std.mem.Allocator;
const registry = @import("../../store/registry_store.zig");
const cas = @import("../../cas.zig");
const pool_api = @import("../../fast/work_pool.zig");
const manifest = @import("../../front/manifest.zig");
const FileId = @import("mod.zig").FileId;
const NONE = @import("mod.zig").NONE;
const DepSpec = @import("mod.zig").DepSpec;
const LoadOptions = @import("mod.zig").LoadOptions;
const LexBatch = @import("mod.zig").LexBatch;
const lexMode = @import("mod.zig").lexMode;
const Workspace = @import("mod.zig").Workspace;
const detectSysrootTier = @import("mod.zig").detectSysrootTier;
const normalizeCrateName = @import("mod.zig").normalizeCrateName;
const lookupEnv = @import("mod.zig").lookupEnv;
const MemberMeta = @import("discovery.zig").MemberMeta;
const linkBatchChildren = @import("discovery.zig").linkBatchChildren;
const source_extensions = @import("discovery.zig").source_extensions;
const sourceStem = @import("discovery.zig").sourceStem;
const isRootName = @import("discovery.zig").isRootName;
const openDirAnyPath = @import("discovery.zig").openDirAnyPath;
const CargoGraph = @import("graph.zig").CargoGraph;
const canonical = @import("packages.zig").canonical;
const expandModuleTree = @import("expansion.zig").expandModuleTree;
const Batch = @import("batch.zig").Batch;
const hit = @import("cache.zig").hit;
const persist = @import("cache.zig").persist;

pub fn loadWorkspaceDir(gpa: Allocator, io: std.Io, dir_path: []const u8, opts: LoadOptions) !Workspace {
    var ws = Workspace{ .compute_content_hashes = opts.compute_content_hashes, .interner = try cas.StringInterner.initCapacity(gpa, 4096, 65536), .include_tests = opts.include_tests, .observations = opts.observations };
    errdefer ws.deinit(gpa);
    var dir = try openDirAnyPath(io, dir_path, .{ .iterate = true });
    defer dir.close(io);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const tmp = arena.allocator();
    var graph = CargoGraph{ .tmp = tmp, .io = io, .observations = opts.observations };
    var members: std.ArrayListUnmanaged(MemberMeta) = .empty;
    const base = try canonical(&graph, dir_path);
    graph.root_dir = base;
    var batch = Batch{ .dir = dir, .io = io, .base_dir = base, .members = undefined, .graph = &graph, .compute_content_hashes = opts.compute_content_hashes, .shards = undefined };
    const mode = lexMode(opts);
    var scope: ?registry.Registry = null;
    if (opts.heap_policy == .all and opts.heapsEnabled() and mode == .auto and !opts.auto_lex_telemetry) {
        if (lookupEnv(opts.environ, "HOME")) |home_path| {
            const home = try std.Io.Dir.openDirAbsolute(io, home_path, .{});
            defer home.close(io);
            scope = try registry.Registry.open(tmp, io, home);
            batch.scope = &scope.?;
        }
    }
    defer if (scope) |*store| store.close();
    {
        const lease = try pool_api.acquirePool(io, opts.jobs);
        defer lease.release();
        const pool = lease.pool;
        try @import("../parallel_loader.zig").ensureShards(gpa, &ws, pool.threadCount());
        batch.shards = ws.shards;
        try batch.collect(tmp, pool);
        try graph.prepareRoot(opts);
        const root = batch.root;
        try members.ensureTotalCapacity(tmp, graph.packages.items.len);
        try ws.crates.ensureTotalCapacity(gpa, graph.packages.items.len);
        for (graph.packages.items, 0..) |*pkg, i| {
            try graph.configureBuild(pkg, opts, i != 0);
            // Every indexed directory member is a test target, unlike external dependencies.
            pkg.cfg.is_test = opts.include_tests;
            const m = pkg.m;
            const name = m.lib_name orelse if (m.package.name.len > 0) m.package.name else std.fs.path.basename(pkg.dir);
            const edition = if (m.package.edition.len > 0) m.package.edition else root.workspace_edition orelse "2024";
            const prefix = if (pkg.dir.len > base.len) pkg.dir[base.len + 1 ..] else "";
            try ws.crates.append(gpa, .{ .name = try ws.interner.intern(gpa, try normalizeCrateName(tmp, name)), .edition = try ws.interner.intern(gpa, edition), .sysroot_tier = .std, .root_file = NONE, .file_start = 0, .file_len = 0, .dep_start = 0, .dep_len = 0 });
            const cfg = pkg.cfg;
            try members.append(tmp, .{ .cfg = cfg, .prefix = prefix, .crate_id = @intCast(i), .lib_path = if (m.lib_path) |p| try std.fs.path.resolveAlloc(tmp, &.{ prefix, p }) else null });
        }
        batch.members = members.items;
        if (mode != .auto or opts.auto_lex_telemetry) {
            const sources = try tmp.alloc([]const u8, batch.files.len);
            for (batch.files, sources) |file, *src| src.* = file.data;
            if (try ws.needsBatch(io, sources, mode)) {
                var prelex = try LexBatch.init(tmp, sources);
                defer prelex.deinit();
                ws.lex_telemetry = try prelex.runWithPool(io, mode, pool);
            }
        }
        try batch.parseAll(tmp, pool, gpa, &ws, opts);
    }
    const results = batch.results;
    try ws.files.ensureTotalCapacity(gpa, batch.files.len);
    const by_sym = try tmp.alloc(FileId, ws.interner.count() + batch.files.len);
    @memset(by_sym, NONE);
    const roots = ws.crates.items(.root_file);
    for (batch.files, results) |input, *slot| {
        const rel = input.path;
        if (slot.failure) |err| return err;
        var row = slot.row.?;
        const crate_id = row.crate_id;
        if (row.ast.summary.macro_def_count != 0) members.items[crate_id].has_macros = true;
        const file_id: FileId = @intCast(ws.files.len);
        row.path = try ws.interner.intern(gpa, rel);
        by_sym[row.path.index()] = file_id;
        const is_root_file = if (members.items[crate_id].lib_path) |lib| std.mem.eql(u8, lib, rel) else isRootName(std.fs.path.basename(rel));

        if (is_root_file and roots[crate_id] == NONE) roots[crate_id] = file_id;
        if (ws.crates.items(.file_len)[crate_id] == 0) ws.crates.items(.file_start)[crate_id] = file_id;
        ws.crates.items(.file_len)[crate_id] += 1;
        ws.files.appendAssumeCapacity(row);
        slot.row = null;
    }

    // A nested package's lib can sort before the package's own src/lib.
    // Prefer conventional targets in the directory index, preserving an
    // explicit [lib].path and the loose-source fallback.
    for (members.items, roots, ws.crates.items(.sysroot_tier)) |member, *root, *tier| {
        if (member.lib_path == null) {
            targets: for ([_][]const u8{ "src/lib", "src/main" }) |stem| {
                for (source_extensions) |ext| {
                    const path = try std.mem.concat(tmp, u8, &.{ member.prefix, if (member.prefix.len == 0) "" else "/", stem, ext });
                    const sym = ws.interner.lookup(path) orelse continue;
                    const id = by_sym[sym.index()];
                    if (id == NONE or ws.files.items(.crate_id)[id] != member.crate_id) continue;
                    root.* = id;
                    break :targets;
                }
            }
        }
        if (root.* == NONE and member.lib_path == null) {
            for (graph.packages.items[member.crate_id].m.bins.items) |target| {
                const path = target.path orelse continue;
                const resolved = try std.fs.path.resolveAlloc(tmp, &.{ member.prefix, path });
                const sym = ws.interner.lookup(resolved) orelse continue;
                const id = by_sym[sym.index()];
                if (id == NONE or ws.files.items(.crate_id)[id] != member.crate_id) continue;
                root.* = id;
                break;
            }
        }
        if (root.* != NONE) tier.* = detectSysrootTier(&ws.files.items(.ast)[root.*].summary);
    }
    graph.batch_paths = by_sym;
    try ws.mod_files.ensureTotalCapacity(gpa, @intCast(batch.files.len));
    for (0..batch.files.len) |i| try linkBatchChildren(&ws, gpa, tmp, @intCast(i), by_sym);

    // Observed snapshots contain local rows only. Never publish inherited
    // expansions as if they depended on just the caller's source.
    var write: registry.SnapshotWrite = .{};
    errdefer write.finish(io) catch |err| std.log.warn("workspace snapshot publication failed: {s}", .{@errorName(err)});
    if (opts.observations != null) try persist(&batch, io, opts.jobs, &write);
    for (roots, members.items) |root, member| {
        if (root != NONE and member.has_macros and !hit(&batch, member.crate_id)) try expandModuleTree(&ws, gpa, .{ .batch = .{ .paths = by_sym, .io = io, .jobs = opts.jobs } }, root, member.cfg);
    }

    if (opts.observations == null) try persist(&batch, io, opts.jobs, &write);

    // Compute minimal transitive sysroot closure across all active crates.
    const tiers = ws.crates.items(.sysroot_tier);
    const file_lens = ws.crates.items(.file_len);
    for (0..ws.crates.len) |ci| {
        if (file_lens[ci] > 0) {
            ws.recordSysrootTier(tiers[ci]);
        }
    }

    ws.indexed_crates = ws.crates.len;
    try graph.resolve(&ws, gpa, opts, null);
    // Keep the complete directory index. Only resolve modules reachable
    // from targets after local and imported macros have introduced links.
    const active = try tmp.alloc(bool, ws.files.len);
    @memset(active, true);
    const failures = try tmp.alloc(bool, ws.files.len);
    @memset(failures, false);
    var work: std.ArrayListUnmanaged(FileId) = .empty;
    for (batch.files, results) |input, slot| {
        const id = by_sym[ws.interner.lookup(input.path).?.index()];
        const cid = ws.files.items(.crate_id)[id];
        const member = members.items[cid];
        const pkg = graph.packages.items[cid].m;
        const local = if (member.prefix.len != 0 and input.path.len > member.prefix.len and input.path[member.prefix.len] == '/' and std.mem.startsWith(u8, input.path, member.prefix)) input.path[member.prefix.len + 1 ..] else input.path;
        const parent_dir = std.fs.path.dirname(local) orelse "";
        const managed = std.mem.startsWith(u8, local, "src/") or std.mem.startsWith(u8, local, "tests/");
        const root = ws.crates.items(.root_file)[cid];
        active[id] = root == NONE or root == id or pkg.package.name.len == 0 or !managed or
            std.mem.eql(u8, parent_dir, "tests") or std.mem.eql(u8, parent_dir, "src/bin") or std.mem.eql(u8, sourceStem(local), "src/main") or
            ((std.mem.startsWith(u8, parent_dir, "tests/") or std.mem.startsWith(u8, parent_dir, "src/bin/")) and std.mem.eql(u8, sourceStem(std.fs.path.basename(local)), "main"));
        for ([_][]const manifest.TargetEntry{ pkg.bins.items, pkg.tests.items }) |targets| {
            for (targets) |target| if (target.path) |path| {
                if (std.mem.eql(u8, path, local)) active[id] = true;
            };
        }
        failures[id] = slot.compile_error;
        if (active[id]) try work.append(tmp, id);
    }
    while (work.pop()) |id| {
        const ast = &ws.files.items(.ast)[id];
        if (ast.cfg_disabled_nodes.contains(0)) continue;
        if (failures[id]) return error.CompileError;
        for (ast.rootItems()) |node| {
            if (ast.nodes.items(.tag)[node] != .item_mod) continue;
            const child = ws.lookupModFile(id, node) orelse continue;
            if (active[child]) continue;
            active[child] = true;
            try work.append(tmp, child);
        }
    }

    // Directory indexing retains every declaration. A test build only
    // resolves active targets. Use the persisted root cfg bit so the
    // same selection survives a workspace cache round trip.
    if (opts.include_tests) {
        for (active, ws.files.items(.ast)) |reachable, *ast| {
            if (!reachable) try ast.cfg_disabled_nodes.put(ws.shards[0].allocator(), 0, {});
        }
    }
    try write.finish(io);
    return ws;
}

test "observed workspace preserves a multi-block snapshot across edits and path changes" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const a = t.allocator;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    const root = try dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(root);
    const home = try std.fmt.allocPrintSentinel(a, "HOME={s}", .{root}, 0);
    defer a.free(home);
    const vars = [_:null]?[*:0]const u8{ home.ptr, "BLAZE_NO_DEP_HEAP=0" };

    // Keep full leaves on both sides of lib.rs, with nonuniform bytes
    // inside the last leaf so a shifted suffix cannot verify by accident.
    const pad = try a.alloc(u8, 2 * registry.block_size + 4096);
    defer a.free(pad);
    @memset(pad, ' ');
    const tail = "fn tail() {}";
    @memcpy(pad[pad.len - tail.len ..], tail);
    try dir.writeFile(t.io, .{ .sub_path = "a.rs", .data = pad });
    try dir.writeFile(t.io, .{ .sub_path = "z.rs", .data = pad });
    const Case = struct { src: []const u8, hits: usize = 0, extra: bool = false, disk_full: bool = false };
    var extra = false;
    for ([_]Case{
        .{ .src = "fn one() {}", .hits = 0 },
        .{ .src = "fn two() {}", .hits = 2 },
        // A failed asynchronous sync must leave the previous heap readable.
        .{ .src = "fn failed() {}", .disk_full = true },
        .{ .src = "fn two() {}", .hits = 3 },
        .{ .src = "fn longer_name() {}", .hits = 2 },
        .{ .src = "fn x() {}", .hits = 2 },
        .{ .src = "fn x() {}", .hits = 3, .extra = true },
        .{ .src = "fn x() {}", .hits = 3 },
        .{ .src = "fn x() {}", .hits = 3 },
    }) |case| {
        if (case.extra and !extra) try dir.writeFile(t.io, .{ .sub_path = "b.rs", .data = "fn added() {}" });
        if (!case.extra and extra) try dir.deleteFile(t.io, "b.rs");
        extra = case.extra;
        try dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = case.src });
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        var observations = @import("../../front/macro/mod.zig").Observations{ .arena = arena.allocator() };
        const options: LoadOptions = .{
            .heap_policy = .all,
            .jobs = 3,
            .observations = &observations,
            .environ = .{ .block = .{ .slice = &vars } },
        };
        if (case.disk_full) {
            var vtable = t.io.vtable.*;
            vtable.fileSync = struct {
                fn sync(_: ?*anyopaque, _: std.Io.File) std.Io.File.SyncError!void {
                    return error.NoSpaceLeft;
                }
            }.sync;
            const io = std.Io{ .userdata = t.io.userdata, .vtable = &vtable };
            try t.expectError(error.NoSpaceLeft, Workspace.loadFromPathWithOptions(a, io, root, options));
            continue;
        }
        var ws = try Workspace.loadFromPathWithOptions(a, t.io, root, options);
        defer ws.deinit(a);
        try t.expectEqual(case.hits, ws.member_hits);
        try t.expectEqual(if (extra) @as(usize, 4) else 3, ws.files.len);
        try t.expectEqualStrings(case.src, ws.files.items(.src)[ws.crates.items(.root_file)[0]]);
        try t.expectEqualStrings(pad, ws.files.items(.src)[ws.files.len - 1]);
    }
}

test "single source root with modules and dependency loads identically across job counts" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "main.rs", .data = "mod a; mod b; fn main() { a::run(); b::run(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "a.rs", .data = "pub fn run() { dep::call(); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "b.rs", .data = "pub fn run() { let _ = stringify!(b); }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "dep.rs", .data = "pub fn call() {}" });
    const root = try tmp.dir.realPathFileAlloc(io, "main.rs", gpa);
    defer gpa.free(root);
    const dep = try tmp.dir.realPathFileAlloc(io, "dep.rs", gpa);
    defer gpa.free(dep);
    const deps = [_]DepSpec{.{ .name = "dep", .path = dep }};
    var serial = try Workspace.loadFromPathWithOptions(gpa, io, root, .{ .jobs = 1, .deps = &deps });
    defer serial.deinit(gpa);
    var parallel = try Workspace.loadFromPathWithOptions(gpa, io, root, .{ .jobs = 0, .deps = &deps });
    defer parallel.deinit(gpa);

    try std.testing.expectEqual(4, serial.files.len);
    try std.testing.expectEqual(serial.files.len, parallel.files.len);
    for (0..serial.files.len) |i| {
        const want = serial.files.get(i);
        const got = parallel.files.get(i);
        try std.testing.expectEqual(want.crate_id, got.crate_id);
        try std.testing.expectEqualStrings(serial.interner.get(want.path), parallel.interner.get(got.path));
        try std.testing.expectEqualStrings(want.src, got.src);
        try std.testing.expectEqual(want.ast.summary.item_count, got.ast.summary.item_count);
        try std.testing.expectEqual(want.ast.summary.fn_count, got.ast.summary.fn_count);
        try std.testing.expectEqual(want.content_id, got.content_id);
    }
}

test "dependency macro imports keep their defining crate and module scope" {
    const t = std.testing;
    const a = t.allocator;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "dep.rs", .data =
        \\#[macro_export] macro_rules! make { ($($t:tt)+) => { $crate::build!($($t)+) } }
        \\#[macro_export] macro_rules! build {
        \\    (<$name:ident $(: $bound:path)?> {$($key:ident: $value:expr),*}) => {
        \\        $crate::Record { $($key: $value),* }
        \\    }
        \\}
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "main.rs", .data =
        \\use dep::{make as record};
        \\mod child;
        \\mod unrelated { fn f() { record!(); } }
    });
    try tmp.dir.writeFile(t.io, .{ .sub_path = "child.rs", .data =
        \\use super::*;
        \\#[cfg(any())] fn disabled() { record!(); }
        \\fn f() { record!(<T: Display> {a: true, b: 42}); }
    });
    const path = try tmp.dir.realPathFileAlloc(t.io, "main.rs", a);
    defer a.free(path);
    const dep = try tmp.dir.realPathFileAlloc(t.io, "dep.rs", a);
    defer a.free(dep);
    var ws = try Workspace.loadFromPathWithOptions(a, t.io, path, .{ .deps = &.{.{ .name = "dep", .path = dep }} });
    defer ws.deinit(a);
    const root = ws.crates.items(.root_file)[0];
    try t.expect(std.mem.find(u8, ws.files.items(.src)[root], "record!()") != null);
    const child = ws.lookupModFile(root, ws.files.items(.ast)[root].rootItems()[1]) orelse return error.MissingChild;
    try t.expect(std.mem.find(u8, ws.files.items(.src)[child], "dep::Record { a : true, b : 42 }") != null);
}

test "manifest library root controls reachability of nested test modules" {
    const io = std.testing.io;
    const a = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    try dir.createDirPath(io, "bl");
    try dir.createDirPath(io, "src/block");
    try dir.writeFile(io, .{ .sub_path = "bl/lib.bl", .data = "pub fn other() {}" });
    try dir.writeFile(io, .{ .sub_path = "src/lib.rs", .data = "mod block;" });
    try dir.writeFile(io, .{ .sub_path = "src/block.rs", .data = "#[cfg(test)] mod storage_tests;" });
    try dir.writeFile(io, .{ .sub_path = "src/block/storage_tests.rs", .data = "#[test] fn storage() {}" });
    const root = try dir.realPathFileAlloc(io, ".", a);
    defer a.free(root);
    inline for (.{ "", "path = \"bl/lib.bl\"" }) |override| {
        try dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n[lib]\nname = \"demo\"\n" ++ override });
        var ws = try Workspace.loadFromPathWithOptions(a, io, root, .{ .include_tests = true });
        defer ws.deinit(a);
        const lib = ws.crates.items(.root_file)[0];
        try std.testing.expectEqualStrings(if (override.len == 0) "src/lib.rs" else "bl/lib.bl", ws.interner.get(ws.files.items(.path)[lib]));
        var count: usize = 0;
        for (ws.files.items(.path), ws.files.items(.ast)) |path, ast| {
            if (!std.mem.startsWith(u8, ws.interner.get(path), "src/block")) continue;
            try std.testing.expectEqual(override.len != 0, ast.cfg_disabled_nodes.contains(0));
            count += 1;
        }
        try std.testing.expectEqual(2, count);
    }
}

test "BZDH workspace reuses unchanged rows across a same-size syntax edit" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const a = t.allocator;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(root);
    const home = try std.fmt.allocPrintSentinel(a, "HOME={s}", .{root}, 0);
    defer a.free(home);
    const vars = [_:null]?[*:0]const u8{ home.ptr, "BLAZE_NO_DEP_HEAP=0" };
    const opts = LoadOptions{ .heap_policy = .all, .jobs = 3, .environ = .{ .block = .{ .slice = &vars } } };
    try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "mod child;" });
    const path = try tmp.dir.realPathFileAlloc(t.io, "lib.rs", a);
    defer a.free(path);
    const Case = struct { input: []const u8, tests: bool = false };
    for ([_]Case{ .{ .input = root }, .{ .input = root, .tests = true }, .{ .input = path } }) |case| {
        var options = opts;
        options.include_tests = case.tests;
        try tmp.dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = "pub fn good() {}" });
        for (0..4) |i| {
            if (i == 2) try tmp.dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = "pub fn good() {(" });
            var ws = try Workspace.loadFromPathWithOptions(a, t.io, case.input, options);
            defer ws.deinit(a);
            const indexed = std.mem.eql(u8, case.input, root);
            const borrowed = i % 2 != 0 or (indexed and i == 2);
            try t.expectEqual(@intFromBool(borrowed), ws.dep_heaps.items.len);
            if (indexed and i == 2) {
                const lib = ws.crates.items(.root_file)[0];
                const child = ws.lookupModFile(lib, ws.files.items(.ast)[lib].rootItems()[0]) orelse return error.MissingChild;
                try t.expect(!ws.files.items(.owns_src)[lib]);
                try t.expect(ws.files.items(.owns_src)[child]);
                try t.expectEqualStrings("mod child;", ws.files.items(.src)[lib]);
                try t.expectEqualStrings("pub fn good() {(", ws.files.items(.src)[child]);
            }
            try t.expectEqual(i >= 2, ws.totalParseErrors() != 0);
        }
    }

    // An untouched caller must not keep the previous expansion.
    try tmp.dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = "declare!();" });
    inline for (.{ "first", "other" }) |name| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "macro_rules! declare { () => { pub fn " ++ name ++ "() {} } } mod child;" });
        var ws = try Workspace.loadFromPathWithOptions(a, t.io, root, opts);
        defer ws.deinit(a);
        const lib = ws.crates.items(.root_file)[0];
        const child = ws.lookupModFile(lib, ws.files.items(.ast)[lib].rootItems()[1]) orelse return error.MissingChild;
        try t.expect(std.mem.find(u8, ws.files.items(.src)[child], name) != null);
    }
}

test "observed workspace reuses only local renders and replays external reads" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const t = std.testing;
    const a = t.allocator;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    const root = try dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(root);
    const home = try std.fmt.allocPrintSentinel(a, "HOME={s}", .{root}, 0);
    defer a.free(home);
    const vars = [_:null]?[*:0]const u8{ home.ptr, "BLAZE_NO_DEP_HEAP=0" };
    try dir.writeFile(t.io, .{ .sub_path = "child.rs", .data = "declare!();" });
    try dir.writeFile(t.io, .{ .sub_path = "local.rs", .data = "fn local() { let _ = stringify!(ok); }" });
    try dir.writeFile(t.io, .{ .sub_path = "external.rs", .data = "const TEXT: &str = include_str!(\"text.txt\");" });
    inline for (.{ "first", "first", "other" }, .{ 0, 3, 2 }) |name, hits| {
        try dir.writeFile(t.io, .{ .sub_path = "lib.rs", .data = "macro_rules! declare { () => { pub fn " ++ name ++ "() {} } } mod child; mod local; mod external;" });
        try dir.writeFile(t.io, .{ .sub_path = "text.txt", .data = name });
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        var observations = @import("../../front/macro/mod.zig").Observations{ .arena = arena.allocator() };
        var ws = try Workspace.loadFromPathWithOptions(a, t.io, root, .{
            .heap_policy = .all,
            .jobs = 3,
            .include_tests = true,
            .observations = &observations,
            .environ = .{ .block = .{ .slice = &vars } },
        });
        defer ws.deinit(a);
        try t.expectEqual(@as(usize, hits), ws.member_hits);
        const lib = ws.crates.items(.root_file)[0];
        const items = ws.files.items(.ast)[lib].rootItems();
        const child = ws.lookupModFile(lib, items[1]) orelse return error.MissingChild;
        const external = ws.lookupModFile(lib, items[3]) orelse return error.MissingChild;
        try t.expect(std.mem.find(u8, ws.files.items(.src)[child], name) != null);
        try t.expect(std.mem.find(u8, ws.files.items(.src)[external], name) != null);
        const path = try std.fs.path.join(arena.allocator(), &.{ root, "text.txt" });
        try t.expectEqual(cas.hashRaw(name), observations.files.get(path).?.?);
    }
}

test "workspace resolves .bl modules and later sibling macro imports without leaking aliases" {
    const a = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const dir = tmp.dir;
    try dir.createDirPath(io, "src/helpers");
    try dir.writeFile(io, .{ .sub_path = "Cargo.toml", .data = "[package]\nname = \"demo\"\nversion = \"0.1.0\"\n" });
    try dir.writeFile(io, .{ .sub_path = "src/main.bl", .data = "mod consumer; mod unrelated; mod helpers; fn main() {}" });
    try dir.writeFile(io, .{ .sub_path = "src/consumer.rs", .data = "use crate::helpers::macros::{make as local}; local!(); crate::shared!();" });
    try dir.writeFile(io, .{ .sub_path = "src/unrelated.bl", .data = "local!();" });
    try dir.writeFile(io, .{ .sub_path = "src/helpers/mod.bl", .data = "#[path = \"defs.bl\"] mod macros;" });
    try dir.writeFile(io, .{ .sub_path = "src/helpers/defs.bl", .data = "macro_rules! make { () => { fn imported() {} } } pub(crate) use make; #[macro_export] macro_rules! shared { () => { fn exported() {} } }" });
    for ([_][]const u8{ ".", "src/main.bl" }) |target| {
        const path = try dir.realPathFileAlloc(io, target, a);
        defer a.free(path);
        var ws = try Workspace.loadFromPathWithOptions(a, io, path, .{ .jobs = 2 });
        defer ws.deinit(a);
        try std.testing.expectEqual(5, ws.files.len);
        for (ws.files.items(.path), ws.files.items(.src)) |sym, src| {
            const name = std.fs.path.basename(ws.interner.get(sym));
            if (std.mem.eql(u8, name, "consumer.rs")) {
                try std.testing.expect(std.mem.find(u8, src, "imported") != null);
                try std.testing.expect(std.mem.find(u8, src, "exported") != null);
            }
            if (std.mem.eql(u8, name, "unrelated.bl")) try std.testing.expectEqualStrings("local!();", src);
        }
    }
}
