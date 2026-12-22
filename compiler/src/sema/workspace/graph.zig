const std = @import("std");
const Allocator = std.mem.Allocator;
const pool_api = @import("../../fast/work_pool.zig");
const lexer = @import("../../front/lexer.zig");
const runner = @import("../../front/build_script_runner.zig");
const manifest = @import("../../front/manifest.zig");
const macro = @import("../../front/macro/mod.zig");
const SymId = @import("mod.zig").SymId;
const CrateId = @import("mod.zig").CrateId;
const FileId = @import("mod.zig").FileId;
const NONE = @import("mod.zig").NONE;
const SourceFileRow = @import("mod.zig").SourceFileRow;
const LoadOptions = @import("mod.zig").LoadOptions;
const Workspace = @import("mod.zig").Workspace;
const normalizeCrateName = @import("mod.zig").normalizeCrateName;
const implicitSource = @import("discovery.zig").implicitSource;
const readFileAnyPath = @import("discovery.zig").readFileAnyPath;
const DiskSource = @import("packages.zig").DiskSource;
const Package = @import("packages.zig").Package;
const discoverSources = @import("packages.zig").discoverSources;
const vendorDir = @import("packages.zig").vendorDir;
const readLock = @import("packages.zig").readLock;
const lockedDep = @import("packages.zig").lockedDep;
const registryDir = @import("packages.zig").registryDir;
const read = @import("packages.zig").read;
const canonical = @import("packages.zig").canonical;
const depDir = @import("packages.zig").depDir;
const parseExpanded = @import("expansion.zig").parseExpanded;
const commitExpanded = @import("expansion.zig").commitExpanded;
const ModuleSource = @import("expansion.zig").ModuleSource;
const ParsedFileSlot = @import("expansion.zig").ParsedFileSlot;
const appendMacroExports = @import("cache.zig").appendMacroExports;
const macro_imports = @import("macro_imports.zig");
const cas = @import("../../cas.zig");
const plans = @import("dependency_plan.zig");
const loader = @import("../parallel_loader.zig");

pub const CargoGraph = struct {
    batch_paths: []FileId = &.{},
    memory_root: bool = false,
    lock: ?manifest.CargoLock = null,
    root_dir: ?[]const u8 = null,
    patches: std.StringHashMapUnmanaged([]const u8) = .empty,
    vendor: ?[]const u8 = null,
    vendor_index: ?std.StringHashMapUnmanaged(std.ArrayListUnmanaged([]const u8)) = null,
    registry_dirs: std.ArrayListUnmanaged([]const u8) = .empty,
    tmp: Allocator,
    io: std.Io,
    observations: ?*macro.Observations = null,
    packages: std.ArrayListUnmanaged(Package) = .empty,
    dirs: std.StringHashMapUnmanaged(CrateId) = .empty,
    manifests: std.StringHashMapUnmanaged(?manifest.Manifest) = .empty,
    plan: ?plans.Plan = null,
    pub fn configureTarget(cfg: *macro.CfgEnv, opts: LoadOptions, dependency: bool) void {
        cfg.is_test = opts.include_tests and !dependency;
        var parts = std.mem.splitScalar(u8, opts.target, '-');
        cfg.target_arch = parts.next().?;
        const wasm = std.mem.eql(u8, cfg.target_arch, "wasm32");
        cfg.target_pointer_width = if (wasm or std.mem.eql(u8, cfg.target_arch, "i686")) "32" else "64";
        cfg.target_vendor = parts.next() orelse "unknown";
        const os = parts.next() orelse if (wasm) "wasi" else "unknown";
        cfg.target_os = if (std.mem.eql(u8, os, "darwin")) "macos" else os;
        cfg.target_env = parts.next() orelse "";
        cfg.target_family = if (wasm) "wasm" else if (std.mem.eql(u8, os, "windows")) "windows" else "unix";
        if (wasm and std.mem.startsWith(u8, cfg.target_vendor, "wasip")) {
            cfg.target_env = cfg.target_vendor[4..];
            cfg.target_vendor = "unknown";
        }
    }

    // Stable key/value pairs for AST retention and dependency pack hashing.
    fn pairs(tmp: Allocator, table: anytype) ![]const []const u8 {
        const keys = try tmp.alloc([]const u8, table.count());
        var it = table.keyIterator();
        for (keys) |*key| key.* = it.next().?.*;
        std.mem.sort([]const u8, keys, {}, struct {
            fn less(_: void, a: []const u8, b: []const u8) bool {
                return std.mem.lessThan(u8, a, b);
            }
        }.less);
        const result = try tmp.alloc([]const u8, keys.len * 2);
        for (keys, 0..) |key, i| {
            result[i * 2] = key;
            result[i * 2 + 1] = table.get(key).?;
        }
        return result;
    }

    pub fn configureBuild(self: *CargoGraph, pkg: *Package, opts: LoadOptions, dependency: bool) !void {
        const cfg = &pkg.cfg;
        configureTarget(cfg, opts, dependency);
        const info = pkg.m.package;
        if (dependency) {
            if (info.buildScriptCfgs(opts.target, opts.patch_policy)) |flags| {
                cfg.build_cfgs = flags;
                return;
            }
        }
        const scripts = opts.build_scripts orelse return;
        if (pkg.dir.len == 0 or info.name.len == 0) return;
        const path = if (info.build) |explicit| try std.fs.path.join(self.tmp, &.{ pkg.dir, explicit }) else (try implicitSource(self.tmp, self.io, pkg.dir, "build")) orelse return;
        const source = readFileAnyPath(self.tmp, self.io, path) catch |err| switch (err) {
            error.FileNotFound => if (info.build == null) return else return err,
            else => return err,
        };
        var vars: std.ArrayList(runner.Pair) = .empty;
        inline for (.{ "arch", "os", "env", "family", "vendor", "pointer_width", "endian", "abi" }) |field| {
            const key = try self.tmp.dupe(u8, "CARGO_CFG_TARGET_" ++ field);
            _ = std.ascii.upperString(key, key);
            try vars.append(self.tmp, .{ .key = key, .value = @field(cfg, "target_" ++ field) });
        }
        for (cfg.features) |feature| {
            const key = try std.fmt.allocPrint(self.tmp, "CARGO_FEATURE_{s}", .{feature});
            for (key) |*c| c.* = if (c.* == '-') '_' else std.ascii.toUpper(c.*);
            try vars.append(self.tmp, .{ .key = key, .value = "1" });
        }
        const result = try scripts.cache.run(scripts.allocator, source, .{
            .name = info.name,
            .version = info.version,
            .target = opts.target,
            .vars = vars.items,
            .files = scripts.files,
        });
        cfg.build_cfgs = result.env.cfgs.items;
        cfg.out_files = try pairs(self.tmp, &result.env.files);
        cfg.build_env = try pairs(self.tmp, &result.env.rustc_env);
    }

    pub fn prepareRoot(self: *CargoGraph, opts: LoadOptions) !void {
        if (self.packages.items.len != 0 and self.packages.items[0].dir.len != 0) {
            if (opts.dependency_plan) |bytes| {
                self.plan = try plans.Plan.open(self, bytes, opts);
                if (self.plan != null) return;
            }
            const start = self.root_dir orelse self.packages.items[0].dir;
            const origin = try discoverSources(self, start);
            if (opts.resolve_cargo_lock) try readLock(self, origin);
            // Apply explicit requests after pruning implicit defaults.
            try self.packages.items[0].configure(self.tmp, false, opts.features);
        }
    }

    fn discover(self: *CargoGraph, ws: *Workspace, gpa: Allocator, opts: LoadOptions, root_source: ?DiskSource) ![]loader.CrateLoadSpec {
        const paths = opts.cargoPaths();
        if (root_source) |source| self.packages.items[0].source = source;
        var overrides: std.AutoHashMapUnmanaged(SymId, CrateId) = .empty;
        for (opts.deps) |dep| {
            const name = try normalizeCrateName(self.tmp, dep.name);
            const sym = try ws.interner.intern(gpa, name);
            if (overrides.contains(sym)) continue;
            const id: CrateId = @intCast(self.packages.items.len);
            try overrides.put(self.tmp, sym, id);
            try self.packages.append(self.tmp, .{ .dir = "", .m = .{}, .source = .{ .name = name, .path = dep.path } });
            try ws.crate_dep_edges.append(gpa, .{ .from = 0, .to = id, .alias = sym });
        }
        // Feature requests can arrive through longer paths. Replay the affected
        // suffix until no previously visited package gains a feature.
        const explicit_edges = ws.crate_dep_edges.items.len;
        var restart: ?CrateId = 0;
        while (restart) |first| {
            restart = null;
            var i = first;
            ws.crate_dep_edges.shrinkRetainingCapacity(if (first == 0) explicit_edges else self.packages.items[first].edge_start);
            while (i < self.packages.items.len) : (i += 1) {
                // Only retain manifest slices across package appends.
                const groups = blk: {
                    const pkg = &self.packages.items[i];
                    configureTarget(&pkg.cfg, opts, i != 0 and i >= ws.crates.len);
                    pkg.edge_start = if (i == 0) 0 else @intCast(ws.crate_dep_edges.items.len);
                    break :blk [_][]const manifest.Dependency{
                        pkg.m.dependencies.items,
                        if (i == 0 and opts.include_tests) pkg.m.dev_dependencies.items else &.{},
                    };
                };
                for (groups, 0..) |deps, group| {
                    const is_dev = group == 1;
                    for (deps) |raw_dep| {
                        const pkg = &self.packages.items[i];
                        var dep = raw_dep;
                        if (dep.optional and !pkg.optionalEnabled(dep.name)) continue;
                        if (opts.resolve_cargo_lock) {
                            if (dep.target) |target| {
                                if (!std.mem.eql(u8, target, opts.target) and !try macro.evalCfg(self.tmp, &pkg.cfg, target)) continue;
                            }
                        }
                        const sym = try ws.interner.intern(gpa, try normalizeCrateName(self.tmp, dep.name));
                        if (i == 0 and overrides.contains(sym)) continue;
                        const id = overrides.get(sym) orelse blk: {
                            var locked: ?*const manifest.LockPackage = null;
                            var published = false;
                            const dir = try depDir(self, pkg, &dep) orelse registry: {
                                const name = dep.package orelse dep.name;
                                if (self.patches.get(name)) |path| {
                                    const m = try read(self, path) orelse return error.MissingDependencyManifest;
                                    if (!std.mem.eql(u8, m.package.name, name)) return error.PatchPackageMismatch;
                                    break :registry try canonical(self, path);
                                }
                                if (self.lock == null) {
                                    published = true;
                                    break :registry try vendorDir(self, dep, null) orelse continue;
                                }
                                const selected = try lockedDep(self, pkg, dep) orelse {
                                    if (is_dev) continue;
                                    return error.MissingLockedPackage;
                                };
                                if (selected.source) |source| published = std.mem.startsWith(u8, source, "registry+") or std.mem.startsWith(u8, source, "sparse+");
                                if (pkg.published and dep.path != null and !published) return error.InvalidLockedPackage;
                                if (try vendorDir(self, dep, selected)) |path| break :registry path;
                                // Only registry sources may reuse packs keyed by a registry checksum.
                                locked = selected;
                                break :registry registryDir(self, paths, selected) catch |err| {
                                    if (is_dev and (err == error.MissingRegistrySource or err == error.FileNotFound)) continue;
                                    return err;
                                };
                            };
                            const entry = try self.dirs.getOrPut(self.tmp, dir);
                            if (!entry.found_existing) {
                                const m = try read(self, dir) orelse return error.MissingDependencyManifest;
                                entry.value_ptr.* = @intCast(self.packages.items.len);
                                try self.packages.append(self.tmp, .{ .dir = dir, .m = m, .locked = locked, .published = published, .alias = dep.name });
                            }
                            const child = &self.packages.items[entry.value_ptr.*];
                            const before = child.enabled.items.len;
                            try child.configure(self.tmp, dep.default_features, dep.features.items);
                            try child.configureForwarded(self.tmp, dep.name, self.packages.items[i].enabled.items);
                            const child_id = entry.value_ptr.*;
                            if (child_id <= i and before != child.enabled.items.len)
                                restart = @min(restart orelse child_id, child_id);
                            break :blk child_id;
                        };
                        try ws.crate_dep_edges.append(gpa, .{ .from = i, .to = id, .alias = sym });
                    }
                }
            }
        }
        // Package indices reserve crate IDs even before any disk source is loaded.
        const first_unloaded = ws.crates.len;
        const specs = try self.tmp.alloc(loader.CrateLoadSpec, self.packages.items.len - first_unloaded);
        for (self.packages.items[first_unloaded..], specs, first_unloaded..) |*pkg, *spec, idx| {
            try self.configureBuild(pkg, opts, idx != 0);
            const source = pkg.source orelse blk: {
                const root = if (pkg.m.lib_path) |path|
                    try std.fs.path.join(self.tmp, &.{ pkg.dir, path })
                else
                    (try @import("discovery.zig").observedSource(self.tmp, self.io, pkg.dir, "src/lib", self.observations)) orelse return error.FileNotFound;
                const name = pkg.m.lib_name orelse if (pkg.locked != null) pkg.m.package.name else pkg.alias;
                break :blk DiskSource{ .name = try normalizeCrateName(self.tmp, name), .path = root };
            };
            spec.* = .{ .crate_id = @intCast(idx), .name = source.name, .root_path = source.path, .cfg = pkg.cfg, .locked = pkg.locked };
        }
        return specs;
    }

    pub fn resolve(self: *CargoGraph, ws: *Workspace, gpa: Allocator, opts: LoadOptions, root_source: ?DiskSource) !void {
        const root_cfg = if (self.packages.items.len == 0) macro.CfgEnv{} else self.packages.items[0].cfg;
        const first_symbol = ws.interner.count();
        const specs = if (self.plan) |*plan| try plan.restore(self, ws, gpa) else try self.discover(ws, gpa, opts, root_source);
        const symbol_end = ws.interner.count();
        const members = ws.files.len;
        if (self.plan != null and opts.resident != null and opts.resident_key != null) {
            try opts.resident.?.load(std.heap.smp_allocator, gpa, self.io, ws, opts, specs);
            ws.late_dependencies = &opts.resident.?.entry.?;
        } else {
            // A rejected plan must not promote a previous, uncommitted load.
            if (opts.resident) |resident| resident.deinit(std.heap.smp_allocator);
            if (specs.len != 0) try loader.loadCratesParallel(gpa, self.io, ws, opts, specs);
        }
        defer ws.late_dependencies = null;
        for (self.packages.items, 0..) |pkg, idx| {
            const i: CrateId = @intCast(idx);
            const end = if (idx + 1 < self.packages.items.len) self.packages.items[idx + 1].edge_start else ws.crate_dep_edges.items.len;
            ws.crates.items(.dep_start)[i] = pkg.edge_start;
            ws.crates.items(.dep_len)[i] = @intCast(end - pkg.edge_start);
            if (opts.include_tests) {
                if (pkg.m.package.links) |name| try ws.native_links.append(gpa, try ws.interner.intern(gpa, name));
            }
        }
        try ws.crate_dag_order.ensureTotalCapacity(gpa, ws.crates.len);
        const counts = try self.tmp.alloc(usize, ws.crates.len);
        @memset(counts, 0);
        const dependents = try self.tmp.alloc(std.ArrayListUnmanaged(CrateId), ws.crates.len);
        @memset(dependents, .empty);
        for (ws.crate_dep_edges.items) |edge| {
            counts[edge.from] += 1;
            try dependents[edge.to].append(self.tmp, edge.from);
        }
        for (counts, 0..) |count, id| {
            if (count == 0) try ws.crate_dag_order.append(gpa, @intCast(id));
        }
        var n: usize = 0;
        while (n < ws.crate_dag_order.items.len) : (n += 1) {
            for (dependents[ws.crate_dag_order.items[n]].items) |id| {
                counts[id] -= 1;
                if (counts[id] == 0) try ws.crate_dag_order.append(gpa, id);
            }
        }
        if (n != ws.crates.len) return error.CrateDependencyCycle;
        const initial_len = ws.files.len;
        if (opts.import_cache) |cache| try cache.prepare(members);
        // Keep unmodified dependencies visible to member macros until the
        // entire initial import wave is bound, just like a cold traversal.
        if (self.plan) |*plan| {
            try self.expandImports(ws, gpa, 0, members, opts.jobs, null, opts.import_cache);
            for (plan.header.expanded) |i| {
                if (i < members or i >= initial_len) return error.Corrupt;
                const cfg = self.packages.items[ws.files.items(.crate_id)[i]].cfg;
                const row = try plan.overlay.row(ws, i, cfg);
                try self.publishImport(ws, gpa, i, row, opts.jobs);
                ws.import_hits += 1;
            }
            try plan.overlay.finish();
        } else {
            const save = self.canCapture(ws, opts, specs.len);
            var expanded: std.ArrayList(u32) = .empty;
            try self.expandImports(ws, gpa, 0, initial_len, opts.jobs, if (save) &expanded else null, opts.import_cache);
            if (save) try plans.capture(self, ws, root_cfg, specs, first_symbol, symbol_end, expanded.items);
        }
        var first = initial_len;
        while (first < ws.files.len) {
            const end = ws.files.len;
            try self.expandImports(ws, gpa, first, end, opts.jobs, null, null);
            first = end;
        }
        // Preserve IDs until the append-only import frontier is exhausted.
        // Batch inputs are sorted by path, so nested members can interleave too.
        if (ws.files.len != initial_len or !std.sort.isSorted(CrateId, ws.files.items(.crate_id), {}, std.sort.asc(CrateId)))
            try self.groupFiles(ws, gpa);
    }

    pub fn groupFiles(self: *CargoGraph, ws: *Workspace, gpa: Allocator) !void {
        const next = try gpa.alloc(FileId, ws.crates.len);
        defer gpa.free(next);
        const remap = try gpa.alloc(FileId, ws.files.len);
        defer gpa.free(remap);
        var grouped: @TypeOf(ws.files) = .{};
        defer grouped.deinit(gpa);
        try grouped.resize(gpa, ws.files.len);
        var links: @TypeOf(ws.mod_files) = .empty;
        defer links.deinit(gpa);
        try links.ensureTotalCapacity(gpa, ws.mod_files.count());

        // All allocations succeeded. Scatter in discovery order, moving row
        // ownership without copying the underlying source, tokens or AST.
        const lengths = ws.crates.items(.file_len);
        @memset(lengths, 0);
        for (ws.files.items(.crate_id)) |owner| lengths[owner] += 1;
        var start: FileId = 0;
        for (ws.crates.items(.file_start), lengths, next) |*offset, len, *cursor| {
            offset.* = start;
            cursor.* = start;
            start += len;
        }
        for (ws.files.items(.crate_id), remap, 0..) |owner, *dest, old| {
            dest.* = next[owner];
            next[owner] += 1;
            grouped.set(dest.*, ws.files.get(old));
        }
        for (ws.crates.items(.root_file)) |*root| {
            if (root.* != NONE) root.* = remap[root.*];
        }
        for (self.batch_paths) |*id| {
            if (id.* != NONE) id.* = remap[id.*];
        }
        var it = ws.mod_files.iterator();
        while (it.next()) |entry| {
            const key = entry.key_ptr.*;
            const parent = remap[@as(FileId, @truncate(key >> 32))];
            links.putAssumeCapacity((@as(u64, parent) << 32) | (key & 0xffff_ffff), remap[entry.value_ptr.*]);
        }
        std.mem.swap(@TypeOf(ws.files), &ws.files, &grouped);
        std.mem.swap(@TypeOf(ws.mod_files), &ws.mod_files, &links);
    }

    fn canCapture(self: *CargoGraph, ws: *const Workspace, opts: LoadOptions, deps: usize) bool {
        if (self.observations == null or ws.indexed_crates == 0 or deps == 0 or !opts.heapsEnabled() or
            opts.build_scripts != null or self.vendor_index != null) return false;
        // An external crate importing a member's macros can depend on its source.
        for (ws.crate_dep_edges.items) |edge| if (edge.from >= ws.indexed_crates and edge.to < ws.indexed_crates) return false;
        return true;
    }

    fn expandImports(self: *CargoGraph, ws: *Workspace, gpa: Allocator, first: usize, limit: usize, jobs: u32, expanded: ?*std.ArrayList(u32), cache: ?*macro_imports.Cache) !void {
        if (ws.crate_dep_edges.items.len == 0) return;
        // Keep engine addresses stable until all workers have joined.
        var targets: std.AutoHashMapUnmanaged(CrateId, *Target) = .empty;
        defer {
            var cleanup = targets.valueIterator();
            while (cleanup.next()) |ptr| ptr.*.engine.deinit();
        }
        var imports: std.AutoHashMapUnmanaged(CrateId, ImportSet) = .empty;
        const index = try macro_imports.Index.init(ws, self.tmp);
        var calls: std.ArrayList(macro_imports.Call) = .empty;
        var files: std.ArrayList(ImportTasks.File) = .empty;
        for (ws.files.items(.crate_id)[first..limit], first..) |from, i| {
            const count = ws.crates.items(.dep_len)[from];
            if (count == 0) continue;
            const start = ws.crates.items(.dep_start)[from];
            const edges = ws.crate_dep_edges.items[start..][0..count];
            calls.clearRetainingCapacity();
            try index.collect(@intCast(i), &calls);
            var needed = false;
            var bindings: std.ArrayList(macro_imports.Call) = .empty;
            for (calls.items) |call| {
                const alias = call.alias;
                for (edges) |edge| {
                    if (!std.mem.eql(u8, ws.interner.get(edge.alias), alias)) continue;
                    const package_name = self.packages.items[edge.to].m.package.name;
                    if (macro.MacroImport.preserveCall(package_name, call.name)) continue;
                    if (call.local != null) try bindings.append(self.tmp, call);
                    needed = true;
                    const target = targets.get(edge.to) orelse blk: {
                        const fresh = try self.tmp.create(Target);
                        fresh.* = .{ .id = edge.to, .engine = macro.MacroEngine.init(gpa) };
                        try targets.put(self.tmp, edge.to, fresh);
                        break :blk fresh;
                    };
                    const entry = try imports.getOrPut(self.tmp, from);
                    if (!entry.found_existing) entry.value_ptr.* = .{};
                    const set = entry.value_ptr;
                    for (set.deps.items) |dep| {
                        if (dep.engine == &target.engine and std.mem.eql(u8, dep.alias, alias)) break;
                    } else {
                        try set.deps.append(self.tmp, .{
                            .alias = try self.tmp.dupe(u8, ws.interner.get(edge.alias)),
                            .package_name = package_name,
                            .engine = &target.engine,
                        });
                        if (cache != null and from < ws.indexed_crates)
                            try set.targets.append(self.tmp, target)
                        else
                            target.needed = true;
                    }
                }
            }
            if (needed) try files.append(self.tmp, .{ .id = i, .bindings = bindings.items });
        }
        if (files.items.len == 0) return;

        // Register all definitions before replacing any source files.
        for (ws.files.items(.crate_id), 0..) |id, i| {
            const target = targets.get(id) orelse continue;
            if (!ws.dep_packs.contains(id))
                try appendMacroExports(self.tmp, &target.source, ws.files.get(i), self.packages.items[id].cfg.is_test);
        }
        if (cache) |memo| {
            for (files.items) |*file| {
                const row = ws.files.get(file.id);
                if (row.crate_id >= ws.indexed_crates) continue;
                const set = imports.getPtr(row.crate_id).?;
                const scope = set.identity(ws, self.packages.items[row.crate_id].cfg);
                const key = macro_imports.Cache.fileKey(scope, row, ws.interner.get(row.path), file.bindings);
                const entry = &memo.entries.items[file.id];
                file.memo = .{ .entry = entry, .key = key };
                if (entry.matches(key)) {
                    ws.macro_hits += 1;
                } else {
                    for (set.targets.items) |target| target.needed = true;
                }
            }
        }
        var iter = targets.valueIterator();
        while (iter.next()) |ptr| {
            const target = ptr.*;
            if (!target.needed) continue;
            const src = target.exports(ws);
            if (src.len != 0) _ = try target.engine.registerFromSource(src);
        }
        // Workers only read the frozen engines and source tables. Module
        // discovery can grow both file and symbol tables, so it follows join.
        const slots = try self.tmp.alloc(ParsedFileSlot, files.items.len);
        @memset(slots, .{});
        var tasks = ImportTasks{ .graph = self, .ws = ws, .imports = imports, .files = files.items, .slots = slots };
        if (files.items.len == 1) {
            try loader.ensureShards(gpa, ws, 1);
            slots[0].row = try tasks.expand(0, ws.shards[0].allocator());
        } else {
            const lease = try pool_api.acquirePool(self.io, jobs);
            defer lease.release();
            try loader.ensureShards(gpa, ws, lease.pool.threadCount());
            lease.pool.parallelFor(files.items.len, &tasks, ImportTasks.work);
        }
        for (files.items, slots) |file, slot| {
            const i = file.id;
            if (slot.failure) |err| return err;
            const row = slot.row orelse continue;
            try self.publishImport(ws, gpa, i, row, jobs);
            if (expanded) |ids| if (row.crate_id >= ws.indexed_crates) {
                try ids.append(self.tmp, @intCast(i));
            };
        }
    }

    fn publishImport(self: *CargoGraph, ws: *Workspace, gpa: Allocator, i: usize, row: SourceFileRow, jobs: u32) !void {
        const cfg = self.packages.items[row.crate_id].cfg;
        try commitExpanded(ws, gpa, self.tmp, i, row);
        if (self.memory_root and row.crate_id == 0) return;
        const source: ModuleSource = if (row.path.index() < self.batch_paths.len and self.batch_paths[row.path.index()] == i)
            .{ .batch = .{ .paths = self.batch_paths, .io = self.io, .jobs = jobs } }
        else
            .{ .disk = self.io };
        try source.discover(ws, gpa, self.tmp, @intCast(i), ws.crates.items(.root_file)[row.crate_id] == i, 0, cfg);
    }
};

const Target = struct {
    id: CrateId,
    engine: macro.MacroEngine,
    source: std.ArrayListUnmanaged(u8) = .empty,
    digest: ?cas.ContentId = null,
    needed: bool = false,

    fn exports(self: *const Target, ws: *const Workspace) []const u8 {
        return if (ws.dep_packs.getPtr(self.id)) |pack| pack.macros else self.source.items;
    }
};

const ImportSet = struct {
    deps: std.ArrayList(macro.MacroImport) = .empty,
    targets: std.ArrayList(*Target) = .empty,
    key: ?cas.ContentId = null,

    // Expansion can recursively invoke any import in this crate. Include
    // defining crate identity too: two distinct glob providers can conflict
    // even when they export byte-identical definitions.
    fn identity(self: *ImportSet, ws: *const Workspace, cfg: macro.CfgEnv) cas.ContentId {
        if (self.key) |key| return key;
        var h = std.crypto.hash.Blake3.init(.{});
        h.update(&@import("cache.zig").depPackKey(&.{ .name = "", .version = "" }, "imports", cfg, ws.include_tests));
        for (self.deps.items, self.targets.items) |dep, target| {
            h.update(&std.mem.toBytes(target.id));
            h.update(&cas.hashRaw(dep.alias));
            h.update(&cas.hashRaw(dep.package_name));
            if (target.digest == null) target.digest = cas.hashRaw(target.exports(ws));
            h.update(&target.digest.?);
        }
        var key: cas.ContentId = undefined;
        h.final(&key);
        self.key = key;
        return key;
    }
};

const ImportTasks = struct {
    graph: *const CargoGraph,
    ws: *Workspace,
    imports: std.AutoHashMapUnmanaged(CrateId, ImportSet),
    files: []const File,
    slots: []ParsedFileSlot,
    const File = struct {
        id: usize,
        bindings: []const macro_imports.Call,
        memo: ?struct { entry: *macro_imports.Cache.Entry, key: cas.ContentId } = null,
    };

    fn work(self: *ImportTasks, job: usize, w: *pool_api.WorkerCtx) void {
        self.slots[job].row = self.expand(job, self.ws.shards[w.worker_id].allocator()) catch |err| {
            self.slots[job].failure = err;
            return;
        };
    }

    fn expand(self: *ImportTasks, job: usize, alloc: Allocator) !?SourceFileRow {
        const file = self.files[job];
        const row = self.ws.files.get(file.id);
        if (file.memo) |memo| if (memo.entry.matches(memo.key)) return memo.entry.borrow(alloc, row);
        const deps = self.imports.getPtr(row.crate_id).?.deps.items;
        const cfg = self.graph.packages.items[row.crate_id].cfg;
        const src = try self.substitute(alloc, file, row, deps, cfg);
        if (file.memo) |memo| {
            try memo.entry.replace(memo.key, row, src, cfg);
            return memo.entry.borrow(alloc, row);
        }
        return try parseExpanded(alloc, row, src orelse return null, cfg, self.ws.compute_content_hashes);
    }

    fn substitute(self: *ImportTasks, alloc: Allocator, file: File, row: SourceFileRow, deps: []const macro.MacroImport, cfg: macro.CfgEnv) !?[]u8 {
        for (deps) |dep| {
            if (dep.engine.defs.items.len != 0) break;
        } else return null;
        var bound: macro.MacroImport.Calls = .empty;
        defer bound.deinit(std.heap.smp_allocator);
        for (file.bindings) |call| {
            for (deps) |dep| {
                if (!std.mem.eql(u8, dep.alias, call.alias)) continue;
                const idx = dep.engine.findDefIndex(call.name) orelse continue;
                const entry = try bound.getOrPut(std.heap.smp_allocator, call.local.?.ptr);
                const def = &dep.engine.defs.items[idx];
                if (!entry.found_existing or (entry.value_ptr.glob and !call.glob)) {
                    entry.value_ptr.* = .{ .def = def, .qualifier = dep.alias, .glob = call.glob };
                } else if (entry.value_ptr.glob == call.glob and entry.value_ptr.def != def) {
                    // Report ambiguity only if this call survives cfg and outer macros.
                    entry.value_ptr.def = null;
                }
            }
        }
        return try macro.MacroEngine.expandLexed(alloc, row.src, &row.lexed.tokens, &cfg, .{
            .imports = deps,
            .imported_calls = bound,
            .file_path = self.ws.interner.get(row.path),
        });
    }
};
