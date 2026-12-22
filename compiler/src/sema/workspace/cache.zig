const std = @import("std");
const Allocator = std.mem.Allocator;
const registry = @import("../../store/registry_store.zig");
const os_fast = @import("../../store/os_fast.zig");
const cas = @import("../../cas.zig");
const pool_api = @import("../../fast/work_pool.zig");
const parser = @import("../../front/parser/mod.zig");
const manifest = @import("../../front/manifest.zig");
const macro = @import("../../front/macro/mod.zig");
const dep_store = @import("../../store/item_store.zig");
const SourceFileRow = @import("mod.zig").SourceFileRow;
const LoadOptions = @import("mod.zig").LoadOptions;
const Workspace = @import("mod.zig").Workspace;
const matchOwningCrate = @import("discovery.zig").matchOwningCrate;
const Batch = @import("batch.zig").Batch;

pub const Snapshot = struct {
    ids: std.ArrayList(u32) = .empty,
    slot: cas.ContentId = undefined,
    digests: []cas.ContentId = &.{},
    heap: ?registry.Heap = null,
    pending: ?registry.Pending = null,
    previous: ?registry.PreviousSnapshot = null,
    hit: bool = false,
    failure: ?anyerror = null,

    // Both lists are in path order. Keep matches across insertions/deletions
    // and drop removed files from the heap retained for trait lookup.
    fn matchLocal(snap: *Snapshot, batch: *Batch, heap: registry.Heap) void {
        var next: usize = 0;
        var matched: usize = 0;
        for (snap.ids.items) |id| {
            const input = &batch.files[id];
            while (next < heap.files.len and std.mem.lessThan(u8, heap.files[next].path, input.path)) next += 1;
            if (next == heap.files.len) break;
            if (!std.mem.eql(u8, heap.files[next].path, input.path)) continue;
            if (matched != next) heap.files[matched] = heap.files[next];
            input.cached = &heap.files[matched].row;
            input.digest = heap.files[matched].digest;
            matched += 1;
            next += 1;
        }
        snap.hit = matched == heap.files.len and matched == snap.ids.items.len;
        snap.heap = heap;
        snap.heap.?.files = heap.files[0..matched];
    }

    // Keep the old mapping alive across atomic snapshot replacement, but
    // only if at least one result still borrows its source and AST columns.
    pub fn retainBorrowed(snap: *Snapshot, batch: *Batch, gpa: Allocator) !void {
        const heap = snap.heap orelse return;
        const observed = batch.ws.observations != null;
        // matchLocal compacts deleted rows. Only an exact path match still
        // describes every byte of the old payload, in the original order.
        const same_paths = observed and snap.hit;
        var next: usize = 0;
        for (snap.ids.items) |id| {
            const input = &batch.files[id];
            if (observed and input.cached == null) continue;
            const file = &heap.files[next];
            next += 1;
            if (batch.results[id].row) |*row| {
                if (observed) {
                    if (input.local_hit) batch.ws.member_hits += 1;
                    if (row.owns_src or !cas.idEql(file.digest, input.digest)) snap.hit = false;
                }
                if (row.owns_src) continue;
                if (snap.pending) |pending| {
                    try batch.ws.dep_heaps.append(gpa, heap);
                    if (same_paths) snap.previous = .{ .heap = heap, .leaves = pending.leaves };
                    snap.pending = null;
                }
                if (batch.compute_content_hashes or observed) {
                    file.row.content_id = if (cas.idEql(row.content_id, cas.zero_id)) cas.hashDomain("blaze.src.v1", row.src) else row.content_id;
                    row.content_id = file.row.content_id;
                }
            }
        }
    }
};
pub fn hit(self: *Batch, id: u32) bool {
    // Only stat snapshots contain the result of the module walk.
    return self.scope != null and self.ws.observations == null and self.snapshots[id].hit;
}

pub fn persist(self: *Batch, io: std.Io, jobs: u32, write: *registry.SnapshotWrite) !void {
    var dirty: ?usize = null;
    var multiple = false;
    for (self.snapshots, 0..) |snap, i| {
        if (snap.hit or snap.ids.items.len == 0) continue;
        if (dirty != null) {
            multiple = true;
            break;
        }
        dirty = i;
    }
    const first = dirty orelse return;
    const lease = try pool_api.acquirePool(io, jobs);
    defer lease.release();
    // Dispatch either members or blocks, never both on the same pool.
    if (multiple) {
        lease.pool.parallelForSteal(self.snapshots.len, self, persistWorker);
    } else {
        persistSnapshot(self, first, lease.pool, if (jobs == 1) null else write);
    }
    for (self.snapshots) |snap| if (snap.failure) |err| return err;
}

fn persistWorker(self: *Batch, i: usize, _: *pool_api.WorkerCtx) void {
    persistSnapshot(self, i, null, null);
}

fn persistSnapshot(self: *Batch, i: usize, workers: ?*pool_api.WorkPool, write: ?*registry.SnapshotWrite) void {
    const snap = &self.snapshots[i];
    if (snap.hit or snap.ids.items.len == 0) return;
    for (snap.ids.items) |id| if (self.results[id].compile_error) return;
    for (snap.ids.items, snap.digests) |id, *digest| digest.* = self.files[id].digest;
    self.scope.?.writeSnapshot(std.heap.smp_allocator, snap.slot, self.ws, @intCast(i), .{
        .ids = snap.ids.items,
        .previous = snap.previous,
        .workers = workers,
        .write = write,
    }, snap.digests) catch |err| {
        snap.failure = registry.SnapshotWrite.failure(err);
    };
}

const Block = struct {
    pending: registry.Pending,
    index: usize,
    fn verify(blocks: []Block, i: usize, _: *pool_api.WorkerCtx) void {
        blocks[i].pending.hashBlock(blocks[i].index);
    }
};

// Re-render external inputs even when their source stamp is unchanged.
fn fingerprint(self: *Batch, i: usize, w: *pool_api.WorkerCtx) void {
    const file = &self.files[i];
    if (file.cached == null or file.stamp_matches) return;
    self.results[i].row = self.parseFile(self.shards[w.worker_id].allocator(), i) catch |err| {
        self.results[i].failure = err;
        return;
    };
}

pub fn restore(self: *Batch, tmp: Allocator, pool: *pool_api.WorkPool, opts: LoadOptions) !void {
    const scope = self.scope.?;
    const observed = opts.observations != null;
    self.snapshots = try tmp.alloc(Snapshot, self.members.len);
    @memset(self.snapshots, .{});

    for (self.files, 0..) |*file, i| {
        const id = matchOwningCrate(file.path, self.members);
        file.owner = id;
        try self.snapshots[id].ids.append(tmp, @intCast(i));
    }
    var blocks: std.ArrayList(Block) = .empty;
    for (self.snapshots, self.members) |*snap, member| {
        if (snap.ids.items.len == 0) continue;
        snap.slot = opts.snapshotSlot(if (observed) "batch.local.v1" else "batch.stat.v1", self.base_dir, member.prefix, member.cfg);
        snap.digests = try tmp.alloc(cas.ContentId, snap.ids.items.len);
        const pending = scope.mapPending(tmp, snap.slot) catch |err| switch (err) {
            error.FileNotFound, error.Corrupt, error.AccessDenied => continue,
            else => return err,
        };
        os_fast.adviseMapping(pending.mapping);
        snap.pending = pending;
        for (0..pending.leaves.len) |i| try blocks.append(tmp, .{ .pending = pending, .index = i });
    }
    pool.parallelForSteal(blocks.items.len, blocks.items, Block.verify);
    for (self.snapshots, self.members) |*snap, member| {
        const pending = snap.pending orelse continue;
        const heap = pending.finish(self.shards[0].allocator(), member.crate_id, member.cfg, false) catch |err| switch (err) {
            error.Corrupt => continue,
            else => return err,
        };
        if (observed) {
            snap.matchLocal(self, heap);
            continue;
        }
        if (heap.files.len != snap.ids.items.len) continue;
        snap.heap = heap;
        for (heap.files, snap.ids.items) |*file, id| {
            const input = &self.files[id];
            if (!std.mem.eql(u8, file.path, input.path)) continue;
            input.stamp_matches = cas.idEql(input.digest, file.digest);
            input.cached = &file.row;
        }
    }
    if (observed) return;
    pool.parallelForSteal(self.files.len, self, fingerprint);
    for (self.snapshots) |*snap| {
        const heap = snap.heap orelse continue;
        var has_macros = false;
        snap.hit = true;
        for (heap.files, snap.ids.items) |*file, id| {
            const result = &self.results[id];
            if (result.failure) |err| return err;
            if (result.compile_error or self.files[id].cached == null or !cas.idEql(file.digest, self.files[id].digest)) snap.hit = false;
            if (file.row.ast.summary.macro_def_count != 0) has_macros = true;
        }
        // Only a complete hit can bypass module expansion. On a partial
        // hit, recheck the local rendering if the old tree defined macros.
        for (heap.files, snap.ids.items) |*file, id| {
            const result = &self.results[id];
            // A byte-matched row already borrows this AST and carries the
            // rendering digest. A fresh local parse may still lack macros.
            if (result.row) |row| if (!row.owns_src) continue;
            if (snap.hit or (!has_macros and result.row == null and self.files[id].cached != null)) result.row = file.row;
        }
    }
}

pub fn appendMacroExports(tmp: Allocator, out: *std.ArrayListUnmanaged(u8), row: SourceFileRow, tests: bool) !void {
    if (row.ast.summary.macro_def_count == 0) return;
    const starts = row.lexed.tokens.items(.start);
    for (row.ast.nodes.items(.tag), 0..) |kind, index| {
        if (kind != .item_macro_rules) continue;
        const node: parser.NodeIndex = @intCast(index);
        if (row.ast.cfg_disabled_nodes.contains(node) or (!tests and row.ast.cfg_test_nodes.contains(node))) continue;
        const kw = row.ast.nodes.items(.main_tok)[node];
        if (hasMacroAttr(row, kw, "macro_export")) {
            const end = row.ast.nodes.items(.rhs)[node];
            try out.appendSlice(tmp, row.src[starts[kw]..starts[end]]);
            try out.append(tmp, '\n');
        }
    }
}

pub fn hasMacroAttr(row: SourceFileRow, kw: u32, name: []const u8) bool {
    const tags = row.lexed.tokens.items(.tag);
    var pos = kw;
    while (pos > 0 and tags[pos - 1] == .r_bracket) {
        var depth: usize = 1;
        pos -= 1;
        while (pos > 0 and depth != 0) {
            pos -= 1;
            if (tags[pos] == .l_bracket) depth -= 1;
            if (tags[pos] == .r_bracket) depth += 1;
        }
        if (pos == 0 or tags[pos - 1] != .pound) break;
        if (std.mem.eql(u8, row.lexed.slice(row.src, pos + 1), name)) return true;
        pos -= 1;
    }
    return false;
}

pub fn depPackKey(pkg: *const manifest.LockPackage, checksum: []const u8, cfg: macro.CfgEnv, is_test: bool) cas.ContentId {
    var hash = std.crypto.hash.Blake3.init(.{});
    hash.update("blaze.dep.interface.v8");
    hash.update(&cas.hashRaw(pkg.name));
    hash.update(&cas.hashRaw(pkg.version));
    hash.update(&cas.hashRaw(checksum));
    hash.update(&.{@intFromBool(is_test)});
    // Conditional module selection can change the entire exported interface.
    inline for (@typeInfo(macro.CfgEnv).@"struct".field_names) |field| {
        const value = @field(cfg, field);
        switch (@TypeOf(value)) {
            bool => hash.update(&.{@intFromBool(value)}),
            []const u8 => hash.update(&cas.hashRaw(value)),
            ?[]const u8 => {
                hash.update(&.{@intFromBool(value != null)});
                if (value) |v| hash.update(&cas.hashRaw(v));
            },
            []const []const u8 => {
                hash.update(&std.mem.toBytes(std.mem.nativeToLittle(u64, value.len)));
                for (value) |feature| hash.update(&cas.hashRaw(feature));
            },
            else => @compileError("unhandled CfgEnv field"),
        }
    }
    var out: cas.ContentId = undefined;
    hash.final(&out);
    return out;
}

pub fn appendDepExports(tmp: Allocator, entries: *std.ArrayListUnmanaged(dep_store.ExportEntry), names: *std.StringHashMapUnmanaged(void), ws: *const Workspace, file: usize, ordinal: usize) !void {
    const ast = &ws.files.items(.ast)[file];
    const lexed = &ws.files.items(.lexed)[file];
    const src = ws.files.items(.src)[file];
    const tags = lexed.tokens.items(.tag);
    const starts = lexed.tokens.items(.start);
    const lens = lexed.tokens.items(.len);
    const kws = ast.nodes.items(.main_tok);
    const roots = ast.rootItems();
    for (roots, 0..) |node, index| {
        if (ast.cfg_disabled_nodes.contains(node) or (!ws.include_tests and ast.cfg_test_nodes.contains(node))) continue;
        const kind = ast.nodes.items(.tag)[node];
        switch (kind) {
            .item_fn, .item_mod, .item_struct, .item_enum, .item_union, .item_trait, .item_const, .item_static, .item_type_alias => {},
            else => continue,
        }
        const kw: usize = kws[node];
        var first = kw;
        while (first > 0) switch (tags[first - 1]) {
            .kw_const, .kw_async, .kw_unsafe, .kw_auto, .kw_default, .kw_extern, .str_lit, .raw_str_lit => first -= 1,
            else => break,
        };
        if (first == 0 or tags[first - 1] != .kw_pub) continue;
        var id = kw + 1;
        if (kind == .item_static and id < tags.len and tags[id] == .kw_mut) id += 1;
        if (id >= tags.len or !tags[id].isIdentLike()) continue;
        var end: usize = if (index + 1 < roots.len) kws[roots[index + 1]] else tags.len;
        while (end > id and tags[end - 1] != .semi and tags[end - 1] != .r_brace) end -= 1;
        if (end <= id) continue;
        const name = lexed.slice(src, id);
        // Pack keys share one namespace. Preserve homonyms across modules.
        const key = if ((try names.getOrPut(tmp, name)).found_existing)
            try std.fmt.allocPrint(tmp, "{d}:{d}::{s}", .{ ordinal, kw, name })
        else
            name;
        const decl = src[starts[first - 1] .. starts[end - 1] + lens[end - 1]];
        const signature = switch (kind) {
            .item_fn, .item_mod => decl[0 .. std.mem.findScalar(u8, decl, '{') orelse decl.len],
            .item_const, .item_static => sig: {
                for (id + 1..end) |tok| {
                    if (tags[tok] == .eq) break :sig src[starts[first - 1]..starts[tok]];
                }
                break :sig decl;
            },
            else => decl,
        };
        try entries.append(tmp, .{ .item_name = key, .sig_hash = cas.hashRaw(decl), .export_slice = signature });
    }
}
