const os_fast = @import("os_fast.zig");
const pool = @import("../fast/work_pool.zig");
const daemon = @import("daemon.zig");
const images = @import("exec.zig");
// Immutable parsed/lowered dependency bundles. Each committed tuple names
// one content digest. Compression and physical placement never enter the key.
const std = @import("std");
const extents = @import("extents.zig");
const journal = @import("journal.zig");
const ValId = @import("item_store.zig").Hash;
pub const VerifiedHeap = @import("registry_store.zig").VerifiedHeap;
const Watch = @import("linux_watch.zig").Watch;

pub const Key = struct {
    crate_name: []const u8,
    ver: []const u8,
    content_blake3: ValId,
    features_hash: ValId,

    pub fn valId(self: Key) ValId {
        var h = std.crypto.hash.Blake3.init(.{});
        h.update("blaze.dep-shard.v1");
        for ([_][]const u8{ self.crate_name, self.ver }) |field| {
            var len: [8]u8 = undefined;
            std.mem.writeInt(u64, &len, field.len, .little);
            h.update(&len);
            h.update(field);
        }
        h.update(&self.content_blake3);
        h.update(&self.features_hash);
        var result: ValId = undefined;
        h.final(&result);
        return result;
    }
};

pub const Hit = struct {
    extent: extents.Extent,
    /// Borrowed until deinit. Raw shards point directly into the mapping.
    bytes: []const u8,

    pub fn deinit(self: *Hit) void {
        self.extent.deinit();
        self.* = undefined;
    }
};

/// Borrow the directory so callers can share a store across sessions.
pub const ArtifactCache = struct {
    a: std.mem.Allocator,
    io: std.Io,
    dir: std.Io.Dir,

    /// Pass the user's home directory. Caller closes the returned handle.
    pub fn openDir(io: std.Io, home: std.Io.Dir) !std.Io.Dir {
        return home.createDirPathOpen(io, ".blaze/store/extents", .{});
    }

    pub fn read(self: ArtifactCache, id: ValId) !Hit {
        return self.readChecked(id, null);
    }

    fn readChecked(self: ArtifactCache, id: ValId, staged: ?*const extents.Staged) !Hit {
        const path = std.fmt.bytesToHex(id, .lower);
        var extent = try extents.openChecked(self.a, self.io, self.dir, &path, staged);
        errdefer extent.deinit();
        const bytes = extent.lookup(id) orelse return error.WrongShard;
        return .{ .extent = extent, .bytes = bytes };
    }

    /// Only an absent manifest entry is a miss. A broken published
    /// reference must surface even if the underlying error is FileNotFound.
    pub fn get(self: ArtifactCache, key: Key) !?Hit {
        const id = try journal.lookup(self.a, self.io, self.dir, key.valId()) orelse return null;
        return try self.read(id);
    }

    /// A crash before manifest publication can leave an unreferenced
    /// extent. Verify and reuse it (also deduplicates across crate keys).
    pub fn put(self: ArtifactCache, key: Key, bytes: []const u8, compress: bool) !void {
        try journal.insert(self.a, self.io, self.dir, .{ .key = key.valId(), .id = try self.stage(bytes, compress) });
    }
    pub fn putExecutable(self: ArtifactCache, key: Key, bytes: Bytes) !void {
        const id = try images.stage(self.io, self.dir, bytes);
        try journal.insert(self.a, self.io, self.dir, .{ .key = key.valId(), .id = id });
    }
    fn stage(self: ArtifactCache, bytes: Bytes, compress: bool) !ValId {
        return extents.stage(self.a, self.io, self.dir, .{ .bytes = bytes, .compress = compress }, null);
    }
};

const Hash = std.crypto.hash.Blake3;
const Io = std.Io;
const Bytes = []const u8;
const builtin = @import("builtin");

pub const Stats = struct {
    file_count: usize = 0,
    discovery_ns: i96 = 0,
    hash_ns: i96 = 0,
    daemon_ns: i96 = 0,
    daemon_hit: bool = false,
    preparse_hits: usize = 0,
    mapped: usize = 0,
    reused: usize = 0,
    dep_reused: usize = 0,
    delta_applied: bool = false,
    dirty_pages: usize = 0,
    materialize_ns: i96 = 0,
    hit_ns: ?i96 = null,
    raw: usize = 0,
    disk: usize = 0,
    artifact: ValId = undefined,
};

const inputs = @import("inventory.zig");
const addField = inputs.addField;

// Bind to the loaded image even if a concurrent installation replaced its path.
pub fn compilerId(io: Io) !ValId {
    if (builtin.os.tag == .macos) {
        const base = std.c._dyld_get_image_header_containing_address(@ptrCast(&compilerId)) orelse return error.MissingCompilerImage;
        const header: *const std.macho.mach_header_64 = @ptrCast(@alignCast(base));
        const commands: [*]const u8 = @as([*]const u8, @ptrCast(header)) + @sizeOf(std.macho.mach_header_64);
        var it = try std.macho.LoadCommandIterator.init(header, commands[0..header.sizeofcmds]);
        while (try it.next()) |lc| if (lc.hdr.cmd == .UUID) return extents.hash(&(lc.cast(std.macho.uuid_command) orelse return error.InvalidMachO).uuid);
        return error.MissingCompilerId;
    }
    if (builtin.os.tag == .linux) return @import("compiler_identity").digest;
    const file = try std.process.openExecutable(io, .{});
    defer file.close(io);
    const store = @import("item_store.zig");
    const mapping = try store.mapReadOnly(file, io, try file.length(io));
    defer store.releaseMapping(mapping);
    return extents.hash(mapping);
}

fn recover(cache: ArtifactCache, id: ValId) !?Hit {
    return cache.read(id) catch |err| {
        try recoverable(id, err);
        return null;
    };
}

fn recoverable(id: ValId, err: anyerror) !void {
    switch (err) {
        error.Corrupt, error.WrongShard, error.FileNotFound => {
            std.log.warn("extents/{s}: {s}, rebuilding", .{ std.fmt.bytesToHex(id, .lower), @errorName(err) });
        },
        else => return err,
    }
}

// One shard per dependency. Files can be interleaved by the parallel
// loader. Keep module order and group once, without scanning per crate.
pub fn cacheExports(cache: ArtifactCache, ws: *const ws_api.Workspace, compiler: ValId, mode: Bytes, stats: *Stats) !void {
    if (ws.crates.len <= 1) return;
    var scratch = std.heap.ArenaAllocator.init(cache.a);
    defer scratch.deinit();
    const tmp = scratch.allocator();
    const groups = try tmp.alloc(std.ArrayList(usize), ws.crates.len);
    @memset(groups, .empty);
    for (ws.files.items(.crate_id), 0..) |id, i| {
        if (id != 0) try groups[id].append(tmp, i);
    }
    const keys = try tmp.alloc(ValId, groups.len);
    const files = try tmp.alloc([]const usize, groups.len);
    var count: usize = 0;
    for (groups, 0..) |group, id| {
        if (group.items.len == 0) continue;
        const crate = ws.crates.get(id);
        var content = Hash.init(.{});
        var features = Hash.init(.{});
        features.update(&compiler);
        addField(&features, mode);
        addField(&features, ws.interner.get(crate.edition));
        features.update(&.{@intFromBool(ws.include_tests)});
        for (group.items) |i| {
            const file = ws.files.get(i);
            addField(&content, ws.interner.get(file.path));
            const digest = if (std.mem.eql(u8, &file.content_id, &@import("../cas.zig").zero_id))
                @import("../cas.zig").hashDomain("blaze.src.v1", file.src)
            else
                file.content_id;
            content.update(&digest);
            const cfg = &file.ast.cfg_env;
            inline for (.{ cfg.target_arch, cfg.target_os, cfg.target_family, cfg.target_env, cfg.target_pointer_width, cfg.target_endian, cfg.target_vendor, cfg.target_abi, cfg.panic_strategy }) |s| addField(&features, s);
            features.update(&.{ @intFromBool(cfg.is_test), @intFromBool(cfg.debug_assertions) });
            // Features and package_version borrow loader scratch. Hash their
            // actual export effects instead: expanded source above and cfg
            // exclusions on the roots that appendDepExports traverses.
            const roots = file.ast.rootItems();
            features.update(std.mem.asBytes(&roots.len));
            if (file.ast.cfg_disabled_nodes.count() != 0 or file.ast.cfg_test_nodes.count() != 0) {
                for (roots, 0..) |node, ordinal| {
                    if (file.ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and file.ast.cfg_test_nodes.contains(node)))
                        features.update(std.mem.asBytes(&ordinal));
                }
            }
            features.update(std.mem.asBytes(&roots.len));
        }
        var key = Key{ .crate_name = ws.interner.get(crate.name), .ver = "crate-exports-v3", .content_blake3 = undefined, .features_hash = undefined };
        content.final(&key.content_blake3);
        features.final(&key.features_hash);
        keys[count] = key.valId();
        files[count] = group.items;
        count += 1;
    }
    const results = try cache.a.alloc(?ValId, count);
    defer cache.a.free(results);
    if (count != 0) try journal.lookupMany(cache.a, cache.io, cache.dir, keys[0..count], results);
    var dirty: std.AutoHashMapUnmanaged(ValId, ValId) = .empty;
    defer dirty.deinit(cache.a);
    var changes: std.ArrayList(journal.Change) = .empty;
    defer changes.deinit(cache.a);
    for (keys[0..count], files[0..count], results) |key, members, result| {
        if (result) |value| {
            if (try recover(cache, value)) |existing| {
                var hit = existing;
                defer hit.deinit();
                if (hit.bytes.len != 0 and hit.bytes.ptr == hit.extent.mapping.ptr + hit.extent.rows[0].offset) stats.mapped += 1;
                stats.reused += members.len;
                stats.dep_reused += 1;
                continue;
            }
        }
        const slot = try dirty.getOrPut(cache.a, key);
        if (!slot.found_existing) {
            var arena = std.heap.ArenaAllocator.init(cache.a);
            defer arena.deinit();
            const a = arena.allocator();
            var entries: std.ArrayList(@import("item_store.zig").ExportEntry) = .empty;
            var names: std.StringHashMapUnmanaged(void) = .empty;
            for (members, 0..) |i, ordinal| try ws_api.appendDepExports(a, &entries, &names, ws, i, ordinal);
            var table: std.ArrayList(u8) = .empty;
            for (entries.items) |entry| {
                var name_len: [8]u8 = undefined;
                std.mem.writeInt(u64, &name_len, entry.item_name.len, .little);
                try table.appendSlice(a, &name_len);
                try table.appendSlice(a, entry.item_name);
                try table.appendSlice(a, &entry.sig_hash);
                var len: [8]u8 = undefined;
                std.mem.writeInt(u64, &len, entry.export_slice.len, .little);
                try table.appendSlice(a, &len);
                try table.appendSlice(a, entry.export_slice);
            }
            slot.value_ptr.* = try cache.stage(table.items, table.items.len >= 256);
            try changes.append(cache.a, .{ .key = key, .id = slot.value_ptr.* });
        }
    }
    if (changes.items.len != 0) try journal.insertMany(cache.a, cache.io, cache.dir, changes.items);
}

pub fn restore(cache: ArtifactCache, key: Key, path: Bytes, exec: bool, stats: *Stats) !bool {
    const start = Io.Clock.Timestamp.now(cache.io, .boot);
    const id = try journal.lookup(cache.a, cache.io, cache.dir, key.valId()) orelse return false;
    if (exec) {
        const before = Io.Clock.Timestamp.now(cache.io, .boot);
        // Keep cached images pinned to the verified descriptor through rename.
        const size = images.restore(cache.io, cache.dir, id, path) catch |err| switch (err) {
            error.FileNotFound, error.Corrupt => return false,
            else => return err,
        };
        stats.materialize_ns = before.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
        stats.raw = size;
        stats.disk = size;
        stats.artifact = id;
        stats.hit_ns = start.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
        return true;
    }
    var hit = try recover(cache, id) orelse return false;
    defer hit.deinit();
    stats.hit_ns = start.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
    stats.raw = hit.bytes.len;
    stats.disk = hit.extent.mapping.len;
    stats.artifact = id;
    const before = Io.Clock.Timestamp.now(cache.io, .boot);
    try emit(cache.io, path, hit.bytes, exec);
    stats.materialize_ns = before.durationTo(Io.Clock.Timestamp.now(cache.io, .boot)).raw.toNanoseconds();
    return true;
}

pub fn emit(io: Io, path: Bytes, bytes: Bytes, exec: bool) !void {
    var file = try Io.Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
    defer file.deinit(io);
    try file.file.writeStreamingAll(io, bytes);
    if (builtin.os.tag != .windows and exec) try file.file.setPermissions(io, .fromMode(0o755));
    try file.replace(io);
}

const ws_api = @import("../sema/workspace/mod.zig");
const Paths = std.StringHashMapUnmanaged(void);

/// The mutable index only tells us where to scan. Binary keys always
/// require a sorted inventory and every digest, or a still-clean watch.
pub const Probe = struct {
    c: ArtifactCache,
    a: std.mem.Allocator,
    index: Key,
    started: i96,
    socket: ?Bytes = null,
    timings: ?*Stats = null,
    observations: ?*@import("../front/macro/mod.zig").Observations = null,
    directory: ?Bytes = null,
    source_parent: ?Bytes = null,
    dependency_key: ?*?ValId = null,
    watch: ?*Watch = null,
    live: ?*Live = null,

    /// Keep owned byte witnesses, never an invocation's arena or mappings.
    pub const Live = struct {
        index: journal.Index = .{},
        roots: extents.Witness = .{},
        functions: extents.Staged = .{},
        order: inputs.Plan = .{},
        digests: Digests = .{},

        pub fn deinit(self: *Live) void {
            self.index.deinit();
            self.roots.deinit();
            self.functions.deinit();
            self.order.deinit();
            self.digests.deinit();
        }
    };

    pub fn init(c: ArtifactCache, a: std.mem.Allocator, path: Bytes, name: Bytes, mode: Bytes, o: ws_api.LoadOptions) !Probe {
        var h = Hash.init(.{});
        addField(&h, try Io.Dir.cwd().realPathFileAlloc(c.io, ".", a));
        addField(&h, path);
        const full = try Io.Dir.cwd().realPathFileAlloc(c.io, path, a);
        addField(&h, full);
        addField(&h, mode);
        h.update(&.{ @intFromBool(o.include_tests), @intFromBool(o.resolve_cargo_lock), @intFromBool(o.dep_interface_only), @intFromBool(o.compute_content_hashes) });
        h.update(std.mem.asBytes(&o.jobs));
        inline for (.{ "HOME", "CARGO_HOME", "BLAZE_SYSROOT" }) |env| addField(&h, ws_api.lookupEnv(o.environ, env) orelse "");
        h.update(std.mem.asBytes(&o.features.len));
        for (o.features) |f| addField(&h, f);
        for (o.deps) |d| {
            addField(&h, d.name);
            addField(&h, d.path);
            addField(&h, try Io.Dir.cwd().realPathFileAlloc(c.io, d.path, a));
        }
        var id: ValId = undefined;
        h.final(&id);
        return .{
            .c = c,
            .a = a,
            .started = Io.Timestamp.now(c.io, .real).nanoseconds,
            .index = .{ .crate_name = name, .ver = "roots-v1", .features_hash = try compilerId(c.io), .content_blake3 = id },
            .observations = o.observations,
            .directory = if (o.observations != null and !ws_api.isSource(path)) full else null,
            .source_parent = if (o.observations != null and ws_api.isSource(path)) std.fs.path.dirname(full) else null,
        };
    }
    fn lookupMany(self: Probe, keys: []const ValId, results: []?ValId) !void {
        if (self.live) |live| return live.index.lookupMany(self.c.a, self.c.io, self.c.dir, keys, results);
        return journal.lookupMany(self.c.a, self.c.io, self.c.dir, keys, results);
    }

    fn lookupId(self: Probe, key: Key) !?ValId {
        var result: [1]?ValId = undefined;
        try self.lookupMany(&.{key.valId()}, &result);
        return result[0];
    }

    pub fn fetch(self: Probe, key: Key) !?Hit {
        const id = try self.lookupId(key) orelse return null;
        return recover(self.c, id);
    }
    pub fn lookup(self: Probe) !?Key {
        if (self.live) |live| {
            const id = try self.lookupId(self.index) orelse return null;
            const roots = live.roots.read(self.c.io, self.c.dir, id) catch |err| {
                try recoverable(id, err);
                return null;
            };
            return self.scan(roots, null);
        }
        var hit = try self.fetch(self.index) orelse return null;
        defer hit.deinit();
        if (comptime builtin.os.tag == .macos) if (self.socket) |sock| {
            const query_start = Io.Clock.Timestamp.now(self.c.io, .boot);
            if (try daemon.Client.root(sock, self.index.valId(), hit.bytes)) |id| {
                var key = self.index;
                key.ver = "image-v1";
                key.content_blake3 = id;
                if (self.timings) |t| {
                    t.daemon_hit = true;
                    t.daemon_ns = query_start.durationTo(Io.Clock.Timestamp.now(self.c.io, .boot)).raw.toNanoseconds();
                }
                return key;
            }
        };
        return self.scan(hit.bytes, null);
    }
    pub fn record(self: Probe, ws: *const ws_api.Workspace) !?Key {
        const record_data = try self.prepareRecord(ws) orelse return null;
        const roots = journal.Change{ .key = self.index.valId(), .id = try self.stageRoots(record_data.roots) };
        _ = try journal.commit(self.c.a, self.c.io, self.c.dir, &.{roots});
        return record_data.key;
    }

    fn functionsKey(self: Probe) Key {
        var key = self.index;
        key.ver = "test-functions-v1";
        return key;
    }

    fn declarationsKey(self: Probe) Key {
        var key = self.index;
        key.ver = "test-declarations-v1";
        return key;
    }

    // Only exact images bypass parsing. A dependency plan can survive
    // member edits; the other layers validate their own inputs.
    pub const TestLookup = union(enum) { exact: Hit, compile: ?Hit };

    // Only the current generation is pinned. The journal, not a filesystem
    // event or the last command, decides which verified tables may be used.
    pub const Tables = struct {
        declarations: ?VerifiedHeap = null,
        dependencies: ?VerifiedHeap = null,

        pub fn deinit(self: *Tables) void {
            if (self.declarations) |heap| heap.deinit();
            if (self.dependencies) |heap| heap.deinit();
            self.* = .{};
        }
    };

    fn refresh(self: Probe, slot: *?VerifiedHeap, root: ?ValId) !void {
        if (slot.*) |old| {
            if (root) |id| if (std.mem.eql(u8, &id, &old.rootId())) return;
            old.deinit();
            slot.* = null;
        }
        const id = root orelse return;
        slot.* = VerifiedHeap.open(self.c, id) catch |err| switch (err) {
            error.Corrupt, error.FileNotFound => {
                std.log.warn("compiler heap {s}: {s}, rebuilding", .{ std.fmt.bytesToHex(id, .lower), @errorName(err) });
                return;
            },
            else => return err,
        };
    }

    pub fn lookupTests(self: Probe, tables: *Tables) !TestLookup {
        const current = try self.lookup();
        const dependencies = if (self.dependency_key) |slot| slot.* else null;
        const keys = [_]ValId{ if (current) |key| key.valId() else undefined, self.functionsKey().valId(), self.declarationsKey().valId(), dependencies orelse undefined };
        var ids: [4]?ValId = @splat(null);
        const start: usize = @intFromBool(current == null);
        const end: usize = if (dependencies != null) 4 else 3;
        try self.lookupMany(keys[start..end], ids[start..end]);
        if (ids[0]) |id| if (try recover(self.c, id)) |hit| return .{ .exact = hit };
        try self.refresh(&tables.declarations, ids[2]);
        try self.refresh(&tables.dependencies, ids[3]);
        const id = ids[1] orelse return .{ .compile = null };
        const staged = if (self.live) |live| &live.functions else null;
        const previous = self.c.readChecked(id, staged) catch |err| {
            try recoverable(id, err);
            return .{ .compile = null };
        };
        return .{ .compile = previous };
    }

    pub fn recordTests(self: Probe, ws: *const ws_api.Workspace, image: Bytes, functions: ?Bytes, declarations: ?Bytes) !bool {
        var writers: [2]extents.Pending = undefined;
        writers[0].start(self.c.io, self.c.dir, image, null);
        if (functions) |bytes| writers[1].start(self.c.io, self.c.dir, bytes, if (self.live) |live| &live.functions else null);
        const pending = writers[0 .. 1 + @as(usize, @intFromBool(functions != null))];
        const result = self.publishTests(ws, pending, declarations);
        // Await is idempotent. Rejections, no-op commits and early errors
        // also have to release every borrower and report write failures.
        try extents.Pending.finish(pending, self.c.io);
        return result;
    }

    fn publishTests(self: Probe, ws: *const ws_api.Workspace, pending: []extents.Pending, declarations: ?Bytes) !bool {
        const prior = if (self.dependency_key) |slot| slot.* else null;
        const record_data = try self.prepareRecord(ws) orelse return false;
        // A member edit may introduce a new include. Recheck the original
        // graph in that case, not the extended input set against the old key.
        if (self.dependency_key) |slot| if (ws.dependency_hits != 0 and !std.meta.eql(prior, slot.*)) {
            const current = slot.*;
            defer slot.* = current;
            _ = try self.lookup() orelse return false;
            if (!std.meta.eql(prior, slot.*)) return false;
        };
        var changes: [5]journal.Change = undefined;
        changes[0] = .{ .key = record_data.key.valId(), .id = pending[0].contentId(self.c.io) };
        changes[1] = .{ .key = self.index.valId(), .id = try self.stageRoots(record_data.roots) };
        var count: usize = 2;
        if (pending.len == 2) {
            changes[count] = .{ .key = self.functionsKey().valId(), .id = pending[1].contentId(self.c.io) };
            count += 1;
        }
        if (self.dependency_key) |slot| if (slot.*) |key| {
            if (ws.dependency_snapshot) |bytes| {
                changes[count] = .{ .key = key, .id = try VerifiedHeap.stage(self.c, bytes) };
                count += 1;
            }
        };
        if (pending.len == 2) if (declarations) |tables| {
            changes[count] = .{ .key = self.declarationsKey().valId(), .id = try VerifiedHeap.stage(self.c, tables) };
            count += 1;
        };
        const index = if (self.live) |live| &live.index else null;
        try journal.insertIndexed(index, self.c.a, self.c.io, self.c.dir, changes[0..count], pending);
        return true;
    }

    fn stageRoots(self: Probe, roots: Bytes) !ValId {
        if (self.live) |live| {
            if (try live.roots.existing(self.c.io, self.c.dir, roots)) |id| return id;
        }
        return self.c.stage(roots, true);
    }

    const Record = struct { key: Key, roots: Bytes };

    fn appendRoot(self: Probe, data: *std.ArrayList(u8), prefix: ?u8, path: Bytes) !void {
        try data.ensureUnusedCapacity(self.a, path.len + 1 + @intFromBool(prefix != null));
        if (prefix) |tag| data.appendAssumeCapacity(tag);
        data.appendSliceAssumeCapacity(path);
        data.appendAssumeCapacity(0);
    }

    fn prepareRecord(self: Probe, ws: *const ws_api.Workspace) !?Record {
        var roots: Paths = .empty;
        var expected: Paths = .empty;
        if (self.observations) |obs| if (obs.incomplete.load(.monotonic)) return null;
        if (self.directory) |dir| try roots.put(self.a, dir, {});
        var data: std.ArrayList(u8) = .empty;
        for (0..ws.files.len) |i| {
            const path = ws.interner.get(ws.files.items(.path)[i]);
            // Explicit disk dependencies can also have relative paths.
            const member = self.directory != null and ws.files.items(.crate_id)[i] < ws.indexed_crates;
            if (self.observations != null and !member) {
                // Disk crates resolve a module graph, not a recursive tree.
                // Discovery records absent candidates ahead of each chosen file.
                // Positive observations below already serialize and verify
                // these files. Do not build a second inventory of the same
                // disk modules; keep unmatched and negative reads explicit.
                if (self.observations.?.files.get(path)) |id| if (id != null) continue;
                // An explicit path is itself a required read. Only tree
                // discovery needs a second check for missing members.
                if (path.len == 0 or std.mem.indexOfScalar(u8, path, 0) != null) return null;
                try self.appendRoot(&data, '+', path);
                continue;
            }
            const source = if (member) try std.fs.path.join(self.a, &.{ self.directory.?, path }) else path;
            const full = Io.Dir.cwd().realPathFileAlloc(self.c.io, source, self.a) catch |err| switch (err) {
                error.FileNotFound => return null,
                else => return err,
            };
            const parent = std.fs.path.dirname(full) orelse return null;
            try expected.put(self.a, full, {});
            if (member) continue;
            var dir = parent;
            for (0..5) |_| {
                if (std.mem.eql(u8, std.fs.path.basename(dir), ".zig-cache")) {
                    dir = parent;
                    break;
                }
                if (try ws_api.pathExists(self.c.io, try std.fs.path.join(self.a, &.{ dir, "Cargo.toml" }))) break;
                dir = std.fs.path.dirname(dir) orelse {
                    dir = parent;
                    break;
                };
            } else dir = parent;
            try roots.put(self.a, dir, {});
        }
        var it = roots.keyIterator();
        while (it.next()) |r| {
            try self.appendRoot(&data, null, r.*);
        }
        if (self.source_parent) |parent| {
            try self.appendRoot(&data, '^', parent);
        }
        if (self.observations) |obs| {
            // Root names are absolute. Prefixes distinguish additional
            // observed reads, negative probes and path resolutions.
            // Observation order must survive a map round trip.
            const names = try self.a.alloc(Bytes, @max(obs.files.count(), obs.aliases.count()));
            inline for (.{ obs.files, obs.aliases }, 0..) |map, i| {
                const sorted = names[0..map.count()];
                var it_names = map.keyIterator();
                for (sorted) |*name| name.* = it_names.next().?.*;
                std.mem.sortUnstable(Bytes, sorted, {}, less);
                for (sorted) |name| {
                    try self.appendRoot(&data, if (i == 1) '@' else if (map.get(name).? == null) '?' else '+', name);
                }
            }
        }
        if (data.items.len == 0) return null;
        const key = try self.scan(data.items, &expected) orelse return null;
        return .{ .key = key, .roots = data.items };
    }
    fn scan(self: Probe, data: Bytes, expected: ?*Paths) !?Key {
        return self.inventory(data, expected, null) catch |err| switch (err) {
            error.FileNotFound, error.NotDir, error.UnstableInput, error.AccessDenied => null,
            else => return err,
        };
    }
    pub fn inventory(self: Probe, data: Bytes, expected: ?*Paths, watcher: ?*daemon.Watcher) !Key {
        const start = Io.Clock.Timestamp.now(self.c.io, .boot);
        const a = self.a;
        const io = self.c.io;
        var paths: std.ArrayList(inputs.Name) = .empty;
        var seen: Paths = .empty;
        if (self.dependency_key) |slot| slot.* = null;
        var h = Hash.init(.{});
        h.update(&(if (watcher) |w| w.index else self.index.valId()));
        var roots = std.mem.tokenizeScalar(u8, data, 0);
        var jobs: std.ArrayList(Tree) = .empty;
        defer for (jobs.items) |*job| job.arena.deinit();
        while (roots.next()) |root| {
            if (comptime builtin.os.tag == .linux) if (self.watch) |w| {
                switch (root[0]) {
                    '+', '?', '@' => try w.path(root[1..]),
                    else => {},
                }
            };
            if (self.observations) |obs| switch (root[0]) {
                '+' => {
                    try paths.append(a, .{ .path = root[1..], .explicit = true });
                    continue;
                },
                '?' => {
                    if (try ws_api.pathExists(io, root[1..])) return error.UnstableInput;
                    addField(&h, root);
                    continue;
                },
                '@' => {
                    const resolved = try Io.Dir.cwd().realPathFileAlloc(io, root[1..], a);
                    if (expected != null and !std.mem.eql(u8, resolved, obs.aliases.get(root[1..]).?)) return error.UnstableInput;
                    addField(&h, root);
                    addField(&h, resolved);
                    continue;
                },
                else => {},
            };
            const ancestors_only = self.observations != null and root[0] == '^';
            if (!ancestors_only) {
                if (watcher) |w| try w.watch(root);
                try jobs.append(a, .{ .io = io, .root = root, .indexed = self.directory != null });
            }
            var parent: ?Bytes = if (ancestors_only) root[1..] else root;
            while (parent) |p| : (parent = std.fs.path.dirname(p)) {
                if ((try seen.getOrPut(a, p)).found_existing) break;
                if (watcher) |w| {
                    if (!std.mem.eql(u8, p, root)) try w.watchAncestor(p);
                    const config = try std.fs.path.join(a, &.{ p, ".cargo" });
                    if (try ws_api.pathExists(io, config)) try w.watch(config);
                }
                for ([_]Bytes{ "Cargo.toml", "Cargo.lock", ".cargo/config", ".cargo/config.toml" }) |leaf| {
                    const path = try std.fs.path.join(a, &.{ p, leaf });
                    if (comptime builtin.os.tag == .linux) if (self.watch) |w| try w.path(path);
                    if (try ws_api.pathExists(io, path)) try paths.append(a, .{ .path = path });
                }
            }
        }
        if (watcher == null and jobs.items.len >= 4) {
            const lease = try pool.acquireSharedPool();
            defer lease.release();
            lease.pool.parallelForLpt(jobs.items.len, jobs.items, Tree.run);
        } else for (jobs.items) |*job| job.result = job.collect(watcher);
        for (jobs.items) |job| {
            try job.result;
            for (job.links.items) |link| {
                addField(&h, link.path);
                addField(&h, link.resolved);
            }
            for (job.files.items) |file| try paths.append(a, .{ .path = file });
        }
        const plan = if (self.live) |live| &live.order else null;
        const names = try inputs.Plan.order(plan, paths.items);
        if (watcher) |w| for (names) |name| try w.watch(name.path);
        const scan_end = Io.Clock.Timestamp.now(io, .boot);
        const sums = try a.alloc(ValId, names.len);
        const failures = try a.alloc(?anyerror, names.len);
        @memset(failures, null);
        const cache = if (self.live) |live| &live.digests else null;
        if (cache) |c| try c.prepare(names.len);
        const batch = Batch{ .io = io, .names = names, .sums = sums, .cache = cache, .failures = failures, .started = self.started };
        if (names.len < 8) {
            for (names, 0..) |_, i| sums[i] = try batch.read(i);
            if (expected != null) for (names, 0..) |_, i| try batch.stable(i);
        } else {
            const lease = try pool.acquireSharedPool();
            defer lease.release();
            lease.pool.parallelForLpt(names.len, batch, Batch.digest);
            // Check paths, not just open descriptors, after every read
            // completes. A rename during the scan must prevent publication.
            if (expected != null) lease.pool.parallelForLpt(names.len, batch, Batch.validate);
            for (failures) |failure| if (failure) |err| return err;
        }
        if (self.timings) |t| {
            t.file_count = names.len;
            t.discovery_ns = start.durationTo(scan_end).raw.toNanoseconds();
            t.hash_ns = scan_end.durationTo(Io.Clock.Timestamp.now(io, .boot)).raw.toNanoseconds();
        }
        // Share the scan and file digests with exact-image lookup. Includes
        // and disk dependencies are explicit reads even inside the tree.
        if (expected) |map| {
            for (names, sums) |name, *id| {
                const path = name.path;
                if (map.count() != 0) _ = map.remove(path);
                if (self.observations) |obs| if (obs.files.get(path)) |observed| {
                    if (!std.mem.eql(u8, id, &(observed orelse return error.UnstableInput))) return error.UnstableInput;
                };
            }
            if (map.count() != 0) return error.UnstableInput;
        }
        const pair = inputs.Plan.fold(plan, h, names, sums, self.dependency_key != null);
        var key = self.index;
        if (self.dependency_key) |slot| {
            key.ver = "test-dependencies-v1";
            pair.dependencies.final(&key.content_blake3);
            slot.* = key.valId();
        }
        key.ver = "image-v1";
        pair.image.final(&key.content_blake3);
        return key;
    }
    // Arm directories before scanning their children, including empty
    // directories, so an edit during a failed initial build still wakes us.
    pub fn watchTree(io: Io, root: Bytes, watch: *Watch) !void {
        var tree = Tree{ .io = io, .root = root, .indexed = true, .linux_watch = watch };
        defer tree.arena.deinit();
        try watch.tree(root);
        try tree.collect(null);
    }

    const Tree = struct {
        io: Io,
        root: Bytes,
        indexed: bool = false,
        linux_watch: ?*Watch = null,
        arena: std.heap.ArenaAllocator = .init(std.heap.smp_allocator),
        files: std.ArrayList(Bytes) = .empty,
        links: std.ArrayList(Link) = .empty,
        result: anyerror!void = undefined,

        const Link = struct {
            path: Bytes,
            resolved: Bytes,
            fn byPath(_: void, x: Link, y: Link) bool {
                return less({}, x.path, y.path);
            }
        };
        fn run(jobs: []Tree, i: usize, _: *pool.WorkerCtx) void {
            jobs[i].result = jobs[i].collect(null);
        }
        fn collect(job: *Tree, watcher: ?*daemon.Watcher) !void {
            const io = job.io;
            const root = job.root;
            const dir = try Io.Dir.openDirAbsolute(io, root, .{ .iterate = true });
            defer dir.close(io);
            var walk = Scan{ .job = job, .watcher = watcher, .dir = dir };
            _ = try os_fast.bulkScanDir(io, dir, &walk, Scan.visit);
            // Drain each directory before opening children so the bulk buffer
            // and descriptor count stay independent of tree depth.
            while (walk.pending.pop()) |path| {
                walk.prefix = path;
                const child = try dir.openDir(io, path, .{ .iterate = true, .follow_symlinks = false });
                defer child.close(io);
                _ = try os_fast.bulkScanDir(io, child, &walk, Scan.visit);
            }
            // Bind links to their targets independently of kernel enumeration order.
            std.mem.sortUnstable(Link, job.links.items, {}, Link.byPath);
        }
        const Scan = struct {
            job: *Tree,
            watcher: ?*daemon.Watcher,
            dir: Io.Dir,
            prefix: Bytes = "",
            pending: std.ArrayList(Bytes) = .empty,

            fn visit(walk: *Scan, e: os_fast.Entry) anyerror!void {
                const job = walk.job;
                const a = job.arena.allocator();
                if (e.kind == .directory) {
                    if (job.indexed) {
                        if (@import("../sema/workspace/discovery.zig").isIgnoredDir(e.name)) return;
                    } else for ([_]Bytes{ ".git", ".blaze", "target", ".zig-cache" }) |skip| {
                        if (std.mem.eql(u8, e.name, skip)) return;
                    }
                    const path = try std.fs.path.join(a, &.{ walk.prefix, e.name });
                    if (walk.watcher) |w| try w.watch(try std.fs.path.join(a, &.{ job.root, path }));
                    if (comptime builtin.os.tag == .linux) if (job.linux_watch) |w| try w.tree(try std.fs.path.join(a, &.{ job.root, path }));
                    try walk.pending.append(a, path);
                    return;
                }
                const source = ws_api.isSource(e.name);
                if (job.linux_watch) |w| {
                    // The parent was armed before this directory read. A
                    // replacement after the type check therefore dirties
                    // the queue, even if it installs a symlink.
                    if (e.kind == .file and (source or std.mem.eql(u8, e.name, "Cargo.toml") or std.mem.eql(u8, e.name, "Cargo.lock"))) {
                        try w.regularFile(try std.fs.path.join(a, &.{ job.root, walk.prefix, e.name }));
                    }
                    return;
                }
                if (job.indexed and e.kind == .sym_link and !std.mem.eql(u8, e.name, "Cargo.toml") and !std.mem.eql(u8, e.name, "Cargo.lock")) return;
                if (e.kind == .sym_link) {
                    if (walk.watcher != null and source) return error.UnstableInput;
                    const path = try std.fs.path.join(a, &.{ walk.prefix, e.name });
                    const resolved = try walk.dir.realPathFileAlloc(job.io, path, a);
                    const root = job.root;
                    if (!std.mem.startsWith(u8, resolved, root) or resolved.len <= root.len or resolved[root.len] != std.fs.path.sep) return error.UnstableInput;
                    try job.links.append(a, .{ .path = path, .resolved = resolved });
                    if (!source) return;
                }
                if (!source and !std.mem.eql(u8, e.name, "Cargo.toml") and !std.mem.eql(u8, e.name, "Cargo.lock")) return;
                try job.files.append(a, try std.fs.path.join(a, &.{ job.root, walk.prefix, e.name }));
            }
        };
    };
    fn less(_: void, x: Bytes, y: Bytes) bool {
        return std.mem.lessThan(u8, x, y);
    }
    // A watch is a wake-up, not a proof of content. Reuse a digest only
    // after comparing every byte, including EOF. Sorted position is just
    // a hint: names can move, and equal timestamps need not mean equal data.
    pub const Digests = struct {
        const Entry = struct { storage: []u8, len: usize, id: ValId };
        const budget = 64 * 1024 * 1024;
        entries: []?Entry = &.{},
        storage: std.heap.FixedBufferAllocator = .init(&.{}),

        pub fn deinit(self: *Digests) void {
            std.heap.page_allocator.free(self.entries);
            if (self.storage.buffer.len != 0) std.heap.PageAllocator.unmap(@alignCast(self.storage.buffer));
            self.* = .{};
        }

        fn prepare(self: *Digests, count: usize) !void {
            if (self.entries.len == count) return;
            self.deinit();
            if (count == 0) return;
            // Only inventory comparisons borrow this buffer. Map it directly
            // to avoid poisoning the entire unused budget in Debug builds.
            const storage = std.heap.PageAllocator.map(budget, .fromByteUnits(std.heap.pageSize())) orelse return error.OutOfMemory;
            self.storage = .init(storage[0..budget]);
            os_fast.adviseParentOnly(@alignCast(self.storage.buffer));
            self.entries = try std.heap.page_allocator.alloc(?Entry, count);
            @memset(self.entries, null);
        }

        fn prime(self: *Digests, i: usize, io: Io, file: Io.File) !?ValId {
            const size = try file.length(io);
            if (size >= budget) return null;
            const buf = self.storage.threadSafeAllocator().alloc(u8, @intCast(size + 1)) catch return null;
            if (try file.readPositionalAll(io, buf, 0) != size) return error.UnstableInput;
            const bytes = buf[0..@intCast(size)];
            const id = @import("../cas.zig").hashRaw(bytes);
            self.entries[i] = .{ .storage = buf, .len = bytes.len, .id = id };
            return id;
        }
    };

    const Batch = struct {
        io: Io,
        names: []const inputs.Name,
        sums: []ValId,
        failures: []?anyerror,
        started: i96,
        cache: ?*Digests,

        fn digest(b: Batch, i: usize, _: *pool.WorkerCtx) void {
            b.sums[i] = b.read(i) catch |err| {
                b.failures[i] = err;
                return;
            };
        }

        fn validate(b: Batch, i: usize, _: *pool.WorkerCtx) void {
            if (b.failures[i] == null) b.stable(i) catch |err| {
                b.failures[i] = err;
            };
        }

        fn stable(b: Batch, i: usize) !void {
            if ((try Io.Dir.cwd().statFile(b.io, b.names[i].path, .{})).ctime.nanoseconds >= b.started) return error.UnstableInput;
        }

        fn read(b: Batch, i: usize) !ValId {
            return hashFile(b.io, b.names[i].path, b.cache, i);
        }
    };

    fn hashFile(io: Io, path: Bytes, cache: ?*Digests, i: usize) !ValId {
        const file = try Io.Dir.cwd().openFile(io, path, .{});
        defer file.close(io);
        var candidate = if (cache) |c| c.entries[i] else null;
        if (cache) |c| if (candidate == null) {
            if (try c.prime(i, io, file)) |id| return id;
        };
        var replacement: ?[]u8 = null;
        var buf: [64 * 1024]u8 = undefined;
        var h = Hash.init(.{});
        var offset: usize = 0;
        while (true) {
            const n = try file.readPositional(io, &.{&buf}, offset);
            if (candidate) |entry| {
                if (n == 0 and offset == entry.len) return entry.id;
                if (n != 0 and n <= entry.len - offset and os_fast.sameBytes(buf[0..n], entry.storage[offset..][0..n])) {
                    offset += n;
                    continue;
                }
                h.update(entry.storage[0..offset]);
                // Keep the new witness for publication and later edits.
                // Revoke the old digest before overwriting any byte, even
                // if a subsequent read fails. Each worker owns one slot.
                cache.?.entries[i] = null;
                replacement = entry.storage;
                candidate = null;
            }
            if (n == 0) break;
            if (replacement) |storage| {
                if (n <= storage.len - offset) {
                    @memcpy(storage[offset..][0..n], buf[0..n]);
                } else replacement = null;
            }
            h.update(buf[0..n]);
            offset += n;
        }
        var id: ValId = undefined;
        h.final(&id);
        if (replacement) |storage| cache.?.entries[i] = .{ .storage = storage, .len = offset, .id = id };
        return id;
    }
};

/// Delta writers own a unique sibling and publish it only after re-signing.
pub const cloneOrCopyFile = os_fast.cloneOrCopyFile;

test "watch inventory verifies changed suffixes and EOF across read boundaries" {
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    const a = t.allocator;
    const root = try dir.dir.realPathFileAlloc(t.io, ".", a);
    defer a.free(root);
    const name = try std.fs.path.join(a, &.{ root, "input" });
    defer a.free(name);
    const data = try a.alloc(u8, 65538);
    defer a.free(data);
    @memset(data, 'a');
    var cache = Probe.Digests{};
    defer cache.deinit();
    try cache.prepare(1);
    for ([_]usize{ 65537, 65537, 65536, 65538, 65537, 0, 65538, 65537 }, 0..) |len, i| {
        if (i == 4) data[65536] = 'b';
        const bytes = data[0..len];
        try dir.dir.writeFile(t.io, .{ .sub_path = "input", .data = bytes });
        try t.expectEqual(@import("../cas.zig").hashRaw(bytes), try Probe.hashFile(t.io, name, &cache, 0));
        const entry = cache.entries[0] orelse return error.MissingWitness;
        try t.expectEqualSlices(u8, bytes, entry.storage[0..entry.len]);
    }
}

test "test artifact publication leaves all indexes unchanged on worker failure or conflict" {
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.createDir(t.io, "app", .default_dir);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "app/Cargo.toml", .data = "[package]\nname = \"app\"\n" });
    const path = try tmp.dir.realPathFileAlloc(t.io, "app", a);
    var ws = try ws_api.Workspace.initEmpty(t.allocator, true);
    defer ws.deinit(t.allocator);
    var obs = @import("../front/macro/mod.zig").Observations{ .arena = a };
    var live = Probe.Live{};
    defer live.deinit();
    var probe = try Probe.init(.{ .a = t.allocator, .io = t.io, .dir = tmp.dir }, a, path, "app", "test", .{ .observations = &obs });
    probe.live = &live;

    // The image writer can finish, but the function writer cannot open
    // its destination. Orphan bytes must not make an image live.
    const blocked = std.fmt.bytesToHex(extents.hash("records"), .lower);
    try tmp.dir.symLink(t.io, &blocked, &blocked, .{});
    try t.expectError(error.SymLinkLoop, probe.recordTests(&ws, "image", "records", null));
    try t.expectEqual(null, try probe.lookupId(probe.index));
    try t.expectEqual(null, try probe.lookupId(probe.functionsKey()));
    try tmp.dir.deleteFile(t.io, &blocked);
    try t.expect(try probe.recordTests(&ws, "image", "records", null));
    const key = try probe.lookup() orelse return error.MissingImage;
    try t.expectError(error.KeyConflict, probe.recordTests(&ws, "conflict", "other records", null));
    const caps = @import("fs_caps.zig");
    if (!caps.strategyFor(caps.probeHandle(tmp.dir.handle)).skip_fsync) {
        // Fail the function writeback while reusing the committed image.
        var vtable = t.io.vtable.*;
        vtable.fileSync = struct {
            fn fail(_: ?*anyopaque, file: Io.File) Io.File.SyncError!void {
                // Let the journal and temporary head reach disk first.
                const size = file.length(t.io) catch return error.InputOutput;
                if (size >= 4096) return error.NoSpaceLeft;
                try file.sync(t.io);
            }
        }.fail;
        var failing = probe;
        failing.c.io = .{ .userdata = t.io.userdata, .vtable = &vtable };
        try t.expectError(error.NoSpaceLeft, failing.recordTests(&ws, "image", "unsynced records", null));
        try t.expectEqual(extents.hash("records"), (try probe.lookupId(probe.functionsKey())).?);
        try t.expect(try probe.recordTests(&ws, "image", "replacement", null));
        try t.expectEqual(extents.hash("replacement"), (try probe.lookupId(probe.functionsKey())).?);
        try t.expect(try probe.recordTests(&ws, "image", "records", null));
    }
    try t.expectEqual(extents.hash("image"), (try probe.lookupId(key)).?);
    try t.expectEqual(extents.hash("records"), (try probe.lookupId(probe.functionsKey())).?);
}
