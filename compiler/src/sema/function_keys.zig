//! Split expanded source at independently checked function bodies. The shared
//! digest binds each hole to its resolver item, never to a byte or AST offset.
const std = @import("std");
const cas = @import("../cas.zig");
const lexer = @import("../front/lexer.zig");
const parser = @import("../front/parser/mod.zig");
const pool = @import("../fast/work_pool.zig");
const os_fast = @import("../store/os_fast.zig");
const workspace = @import("workspace/mod.zig");
const resolve = @import("resolve/mod.zig");
const Row = @import("function_cache.zig").Row;
const ContentId = cas.ContentId;

const Hash = struct {
    state: std.crypto.hash.Blake3 = .init(.{}),
    pending: [256]u8 = undefined,
    used: usize = 0,

    // Batch short fields without copying source or macro payloads.
    fn raw(self: *Hash, value: []const u8) void {
        if (value.len > self.pending.len - self.used) self.flush();
        if (value.len >= self.pending.len) {
            self.state.update(value);
        } else {
            @memcpy(self.pending[self.used..][0..value.len], value);
            self.used += value.len;
        }
    }

    fn flush(self: *Hash) void {
        if (self.used == 0) return;
        self.state.update(self.pending[0..self.used]);
        self.used = 0;
    }

    fn word(self: *Hash, n: usize) void {
        self.raw(&std.mem.toBytes(std.mem.nativeToLittle(u32, @intCast(n))));
    }

    fn bytes(self: *Hash, value: []const u8) void {
        self.word(value.len);
        self.raw(value);
    }

    fn finish(self: *Hash) ContentId {
        self.flush();
        var digest: ContentId = undefined;
        self.state.final(&digest);
        return digest;
    }
};

// Session guards compare the same encoded fields exactly. Unchanged files
// need neither a cryptographic digest nor a temporary encoded buffer.
const Guard = struct {
    saved: []const u8 = &.{},
    offset: usize = 0,
    equal: bool = true,
    recording: bool = false,
    storage: std.ArrayList(u8) = .empty,

    fn raw(self: *Guard, value: []const u8) void {
        if (!self.equal) return;
        if (self.recording) {
            self.storage.appendSlice(std.heap.smp_allocator, value) catch {
                self.equal = false;
            };
        } else {
            if (value.len > self.saved.len - self.offset or
                !(if (value.len >= 64)
                    os_fast.sameBytes(value, self.saved[self.offset..][0..value.len])
                else
                    std.mem.eql(u8, value, self.saved[self.offset..][0..value.len])))
            {
                self.equal = false;
                return;
            }
            self.offset += value.len;
        }
    }

    fn word(self: *Guard, n: usize) void {
        self.raw(&std.mem.toBytes(std.mem.nativeToLittle(u32, @intCast(n))));
    }

    fn bytes(self: *Guard, value: []const u8) void {
        self.word(value.len);
        self.raw(value);
    }

    fn matches(self: *const Guard) bool {
        return self.equal and self.offset == self.saved.len;
    }

    fn take(self: *Guard) ![]u8 {
        if (!self.equal) return error.OutOfMemory;
        return self.storage.toOwnedSlice(std.heap.smp_allocator);
    }
};

// Keep the snapshot's original postorder coordinates across repeated edits.
pub const Cut = struct { file: u32, item: u32, first: u32, body: u32, caller_sensitive: bool };
const Shift = struct { after: u32, delta: i64 };

// The watch session resets this storage when the verified declaration table
// changes. File indices and cut ranges then name disjoint, stable slots. Only
// digests, exact guard bytes and numeric shifts survive their invocation.
pub const Memo = struct {
    const Entry = struct {
        identity: ?[]u8 = null,
        modules: []u32 = &.{},
        key: ContentId = undefined,
        shift_count: usize = 0,
    };

    files: []Entry = &.{},
    bodies: []ContentId = &.{},
    shifts: []Shift = &.{},
    workspace_identity: []u8 = &.{},
    input: ?ContentId = null,

    pub fn deinit(self: *Memo) void {
        const a = std.heap.smp_allocator;
        for (self.files) |entry| {
            if (entry.identity) |identity| a.free(identity);
            a.free(entry.modules);
        }
        a.free(self.workspace_identity);
        a.free(self.files);
        a.free(self.bodies);
        a.free(self.shifts);
        self.* = .{};
    }

    fn prepare(self: *Memo, file_count: usize, cut_count: usize) !void {
        if (self.files.len == file_count and self.bodies.len == cut_count) return;
        self.deinit();
        errdefer self.deinit();
        const a = std.heap.smp_allocator;
        self.files = try a.alloc(Entry, file_count);
        @memset(self.files, .{});
        self.bodies = try a.alloc(ContentId, cut_count);
        self.shifts = try a.alloc(Shift, cut_count);
    }

    fn restore(self: *const Memo, batch: *const Batch, i: usize) ?ContentId {
        const entry = &self.files[i];
        var guard = Guard{ .saved = entry.identity orelse return null };
        batch.identity(&guard, i, entry.modules);
        if (!guard.matches()) return null;
        const file = &batch.files[i];
        for (batch.prior[file.first..file.end], self.bodies[file.first..file.end]) |cut, *body| {
            batch.rows[cut.item].body = body.*;
        }
        file.shifts = file.shifts[0..entry.shift_count];
        @memcpy(file.shifts, self.shifts[file.first..][0..entry.shift_count]);
        file.changed = false;
        file.memo_hit = true;
        return entry.key;
    }

    fn save(self: *Memo, batch: *const Batch, i: usize, key: ContentId) !void {
        const a = std.heap.smp_allocator;
        // The tag witness guards these positions before reuse. Module targets
        // still come from the current workspace, never from this snapshot.
        var modules: std.ArrayList(u32) = .empty;
        defer modules.deinit(a);
        const tags = std.mem.sliceAsBytes(batch.ws.files.items(.ast)[i].nodes.items(.tag));
        var pos: usize = 0;
        while (std.mem.findScalarPos(u8, tags, pos, @backingInt(parser.NodeTag.item_mod))) |node| {
            try modules.append(a, @intCast(node));
            pos = node + 1;
        }
        const module_nodes = try modules.toOwnedSlice(a);
        errdefer a.free(module_nodes);
        var guard = Guard{ .recording = true };
        defer guard.storage.deinit(a);
        batch.identity(&guard, i, module_nodes);
        const identity = try guard.take();
        const file = &batch.files[i];
        const entry = &self.files[i];
        file.changed = entry.identity == null or !cas.idEql(entry.key, key);
        if (entry.identity) |old| a.free(old);
        a.free(entry.modules);
        for (batch.prior[file.first..file.end], self.bodies[file.first..file.end]) |cut, *body| {
            body.* = batch.rows[cut.item].body;
        }
        @memcpy(self.shifts[file.first..][0..file.shifts.len], file.shifts);
        self.files[i] = .{
            .identity = identity,
            .modules = module_nodes,
            .key = key,
            .shift_count = file.shifts.len,
        };
    }
};

pub const Plan = struct {
    input: ContentId = cas.zero_id,
    declarations: ContentId = cas.zero_id,
    cuts: []const Cut = &.{},
    files: []File = &.{},
    memo: ?*Memo = null,
    memo_hits: usize = 0,

    // Generic, trait and iterator lowering can inspect a callee's body.
    // Its edits invalidate dependent code but not names or type layouts.
    pub fn bodyEnvironment(self: Plan, rows: []const Row) ContentId {
        var h: Hash = .{};
        h.raw(&self.declarations);
        for (self.cuts) |cut| if (cut.caller_sensitive) {
            h.word(cut.item);
            h.raw(&rows[cut.item].body);
        };
        return h.finish();
    }

    pub fn shifted(self: Plan, fi: u32) bool {
        return self.files[fi].shifts.len != 0;
    }

    pub fn node(self: Plan, fi: u32, old: u32) !u32 {
        if (fi >= self.files.len) return error.Corrupt;
        if (old == parser.null_node or old == 0) return old;
        const shifts = self.files[fi].shifts;
        var low: usize = 0;
        var high = shifts.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (shifts[mid].after <= old) low = mid + 1 else high = mid;
        }
        if (low == 0) return old;
        return std.math.cast(u32, @as(i64, old) + shifts[low - 1].delta) orelse error.Corrupt;
    }
};

fn workspaceIdentity(h: anytype, ws: *const workspace.Workspace) void {
    h.bytes("blaze.function.environment.v1");
    h.word(@intFromBool(ws.include_tests));
    for (ws.sysroot_present) |present| h.word(@intFromBool(present));
    h.word(ws.crates.len);
    for (0..ws.crates.len) |i| {
        const c = ws.crates.get(i);
        h.bytes(ws.interner.get(c.name));
        h.bytes(ws.interner.get(c.edition));
        h.word(@backingInt(c.sysroot_tier));
        h.word(c.root_file);
        h.word(c.file_start);
        h.word(c.file_len);
        h.word(c.dep_len);
        for (ws.crate_dep_edges.items[c.dep_start..][0..c.dep_len]) |edge| {
            h.word(edge.from);
            h.word(edge.to);
            h.bytes(ws.interner.get(edge.alias));
        }
        const pack = ws.dep_packs.getPtr(@intCast(i));
        h.word(@intFromBool(pack != null));
        if (pack) |p| h.bytes(p.macros);
    }
    h.word(ws.crate_dag_order.items.len);
    for (ws.crate_dag_order.items) |id| h.word(id);
    h.word(ws.native_links.items.len);
    for (ws.native_links.items) |name| h.bytes(ws.interner.get(name));
    h.word(ws.indexed_crates);
    h.word(ws.files.len);
}

pub fn compute(a: std.mem.Allocator, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, rows: []Row, plan: *Plan) !ContentId {
    var h: Hash = .{};
    h.word(res.items.len);
    h.word(res.scope_count);

    // Resolution reserves the crate roots first, then merges declarations
    // in file order. Give each worker a disjoint range of cache rows.
    const files = try a.alloc(File, ws.files.len);
    defer a.free(files);
    @memset(files, .{});
    for (res.items.items(.file_id), res.items.items(.ast_node), 0..) |fi, node, id| {
        if (node == 0) {
            if (res.items.items(.kind)[id] != .module) return error.Uncacheable;
            itemIdentity(&h, ws, res, @intCast(id));
            continue;
        }
        const file = &files[fi];
        if (file.end == 0) file.first = id else if (file.end != id) return error.Uncacheable;
        file.end = id + 1;
    }
    const cuts = try a.alloc(Cut, rows.len);
    const batch = Batch{ .ws = ws, .res = res, .rows = rows, .files = files, .cuts = cuts };
    plan.input = try digestFiles(&batch, plan);
    var written: usize = 0;
    for (files) |file| {
        h.raw(&file.items_key);
        const src = cuts[file.first..][0..file.count];
        std.mem.copyForwards(Cut, cuts[written..][0..src.len], src);
        written += src.len;
    }
    plan.cuts = cuts[0..written];
    h.raw(&plan.input);
    plan.declarations = h.finish();
    return plan.bodyEnvironment(rows);
}

pub fn replay(a: std.mem.Allocator, ws: *const workspace.Workspace, rows: []Row, plan: *Plan) !bool {
    plan.memo_hits = 0;
    const files = try a.alloc(File, ws.files.len);
    @memset(files, .{});
    plan.files = files;
    const shifts = try a.alloc(Shift, plan.cuts.len);
    var next: usize = 0;
    for (files, 0..) |*file, i| {
        file.first = next;
        while (next < plan.cuts.len and plan.cuts[next].file == i) : (next += 1) {
            const cut = plan.cuts[next];
            if (cut.item >= rows.len or (next != 0 and cut.item <= plan.cuts[next - 1].item) or
                cut.body < cut.first or (next > file.first and cut.first <= plan.cuts[next - 1].body)) return error.Corrupt;
        }
        file.end = next;
        file.shifts = shifts[file.first..next];
    }
    if (next != plan.cuts.len) return false;
    if (plan.memo) |memo| try memo.prepare(files.len, plan.cuts.len);
    const batch = Batch{ .ws = ws, .res = null, .rows = rows, .files = files, .prior = plan.cuts, .memo = plan.memo };
    const digest = digestFiles(&batch, plan) catch |err| switch (err) {
        error.Uncacheable => return false,
        else => return err,
    };
    return cas.idEql(digest, plan.input);
}

fn digestFiles(batch: *const Batch, plan: *Plan) !ContentId {
    const files = batch.files;
    errdefer {
        // Workers can save individual files before a later file fails.
        // Those new keys must not authorize the previous aggregate digest.
        if (batch.memo) |memo| memo.input = null;
    }
    var h: Hash = .{};
    var same_workspace = false;
    const Work = struct {
        batch: *const Batch,
        workspace_hash: *Hash,
        same_workspace: *bool,

        fn workspacePrefix(self: *const @This()) void {
            if (self.batch.memo) |memo| {
                var guard = Guard{ .saved = memo.workspace_identity };
                workspaceIdentity(&guard, self.batch.ws);
                self.same_workspace.* = guard.matches();
            }
            if (!self.same_workspace.*) workspaceIdentity(self.workspace_hash, self.batch.ws);
        }

        fn run(self: *const @This(), i: usize, worker: *pool.WorkerCtx) void {
            if (i == 0) {
                self.workspacePrefix();
            } else self.batch.work(i - 1, worker);
        }
    };
    const work = Work{ .batch = batch, .workspace_hash = &h, .same_workspace = &same_workspace };
    if (files.len >= 8) {
        // One dispatch owns each file from its guard through any cache miss.
        // In particular, the main thread does not scan all unchanged trees.
        const lease = try pool.acquireSharedPool();
        defer lease.release();
        lease.pool.parallelForSteal(files.len + 1, &work, Work.run);
    } else {
        work.workspacePrefix();
        for (files, 0..) |*file, i| file.key = try batch.fileKey(i);
    }

    var changed = false;
    for (files) |*file| {
        if (file.key == null) return file.failure orelse error.Uncacheable;
        changed = changed or file.changed;
        plan.memo_hits += @intFromBool(file.memo_hit);
    }
    if (batch.memo) |memo| {
        if (same_workspace and !changed) if (memo.input) |input| return input;
    }
    if (same_workspace) workspaceIdentity(&h, batch.ws);
    for (files) |*file| h.raw(&file.key.?);
    const input = h.finish();
    if (batch.memo) |memo| {
        if (!same_workspace) {
            var guard = Guard{ .recording = true };
            defer guard.storage.deinit(std.heap.smp_allocator);
            workspaceIdentity(&guard, batch.ws);
            const identity = try guard.take();
            std.heap.smp_allocator.free(memo.workspace_identity);
            memo.workspace_identity = identity;
        }
        memo.input = input;
    }
    return input;
}

fn itemIdentity(h: *Hash, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, id: resolve.ItemId) void {
    const item = res.items.get(id);
    h.word(id);
    h.word(item.file_id);
    h.word(item.scope);
    h.raw(&.{ @backingInt(item.kind), @as(u8, @bitCast(item.flags)) });
    h.bytes(ws.interner.get(item.name));
    h.bytes(ws.interner.get(item.owner_type));
    h.bytes(ws.interner.get(item.trait_name));
    if (item.kind == .module) h.word(res.mod_scopes.get(id) orelse resolve.NONE);
}

const File = struct {
    first: usize = 0,
    end: usize = 0,
    items_key: ContentId = cas.zero_id,
    count: usize = 0,
    shifts: []Shift = &.{},
    key: ?ContentId = null,
    changed: bool = true,
    memo_hit: bool = false,
    source: ?ContentId = null,
    failure: ?anyerror = null,
};

const Batch = struct {
    ws: *const workspace.Workspace,
    res: ?*const resolve.ResolveResult,
    cuts: []Cut = &.{},
    prior: []const Cut = &.{},
    rows: []Row,
    files: []File,
    memo: ?*Memo = null,

    fn work(self: *const Batch, i: usize, _: *pool.WorkerCtx) void {
        self.files[i].key = self.fileKey(i) catch |err| {
            self.files[i].failure = err;
            return;
        };
    }

    fn identity(self: *const Batch, guard: *Guard, i: usize, modules: []const u32) void {
        const file = &self.files[i];
        if (file.source == null) file.source = sourceId(self.ws, i);
        const ast = &self.ws.files.items(.ast)[i];
        const forced_whole = self.ws.dep_packs.contains(self.ws.files.items(.crate_id)[i]) or
            ast.summary.error_count != 0 or self.ws.files.items(.lexed)[i].invalid_count != 0;
        memoIdentity(guard, file.source.?, file, ast, forced_whole);
        // Only an exact tag witness authorizes the saved module positions.
        if (guard.equal) filePrefix(guard, self.ws, i, modules);
    }

    fn fileKey(self: *const Batch, i: usize) !ContentId {
        const file = &self.files[i];
        if (self.memo) |memo| if (memo.restore(self, i)) |key| return key;
        const ws = self.ws;
        const ast = &ws.files.items(.ast)[i];
        const lex = &ws.files.items(.lexed)[i];
        const src = ws.files.items(.src)[i];
        const crate = ws.files.items(.crate_id)[i];
        var h: Hash = .{};
        filePrefix(&h, ws, i, null);

        // Keep registry sources, parser recovery and residual location
        // builtins whole. Only the latter depends solely on the source bytes.
        const forced_whole = ws.dep_packs.contains(crate) or ast.summary.error_count != 0 or lex.invalid_count != 0;
        if (self.memo != null and file.source == null) file.source = sourceId(ws, i);
        const source = file.source;
        const whole = forced_whole or hasLocationMacro(lex, src);
        h.word(@intFromBool(whole));
        var offset: usize = 0;
        var node_start: usize = 0;
        var identities: Hash = .{};
        if (self.res) |res| identities.word(res.file_scopes.items[i]);
        var delta: i64 = 0;
        var shift_count: usize = 0;
        for (file.first..file.end) |index| {
            const cold = self.res != null;
            const id: resolve.ItemId = if (cold) @intCast(index) else self.prior[index].item;
            const fn_node: u32 = if (self.res) |res| blk: {
                itemIdentity(&identities, ws, res, id);
                const item = res.items.get(id);
                if (!reusable(ws, res, id)) continue;
                self.rows[id].reusable = true;
                if (whole or isConst(item, ast, lex)) continue;
                break :blk item.ast_node;
            } else blk: {
                // The parser emits each item_fn immediately after its block.
                // Never trust old node numbers to index the new tree.
                if (whole) return error.Uncacheable;
                const from = std.math.cast(usize, self.prior[index].first + delta) orelse return error.Uncacheable;
                if (from >= ast.nodes.len) return error.Uncacheable;
                const tags = std.mem.sliceAsBytes(ast.nodes.items(.tag));
                const pos = std.mem.indexOfScalarPos(u8, tags, from, @backingInt(parser.NodeTag.item_fn)) orelse return error.Uncacheable;
                break :blk @intCast(pos);
            };
            const info = ast.fnInfo(fn_node);
            if (info.body == parser.null_node or info.body + 1 != fn_node) return error.Uncacheable;
            const row = &self.rows[id];
            const open = ast.nodes.items(.main_tok)[info.body];
            const close = try blockEnd(lex.tokens.items(.tag), open);
            const start = lex.tokens.items(.start)[open];
            const end = lex.tokens.items(.start)[close] + lex.tokens.items(.len)[close];
            if (start < offset or end > src.len or info.body < node_start) return error.Uncacheable;
            // parseBlock appends the block after all of its descendants. A
            // nested item can introduce declarations, including local impls.
            var first = info.body;
            while (first > node_start and ast.nodes.items(.main_tok)[first - 1] > open) first -= 1;
            for (ast.nodes.items(.tag)[first..info.body]) |tag| switch (tag) {
                .stmt_item, .inner_attr, .outer_attr => break,
                else => {},
            } else {
                if (cold) {
                    const item = self.res.?.items.get(id);
                    self.cuts[file.first + file.count] = .{
                        .file = @intCast(i),
                        .item = id,
                        .first = first,
                        .body = info.body,
                        .caller_sensitive = callerSensitive(ws, item, ast, lex, info),
                    };
                    file.count += 1;
                } else {
                    const cut = self.prior[index];
                    if (cut.first + delta != first) return error.Uncacheable;
                    const change = @as(i64, info.body) - cut.body;
                    if (change != delta) {
                        file.shifts[shift_count] = .{ .after = cut.body + 1, .delta = change };
                        shift_count += 1;
                        delta = change;
                    }
                }
                h.word(id);
                h.word(first - node_start);
                h.bytes(src[offset..start]);
                attributes(&h, ast, lex, src, node_start, first);
                var body: Hash = .{};
                body.bytes("blaze.function.body.v1");
                body.bytes(src[start..end]);
                attributes(&body, ast, lex, src, first, info.body + 1);
                row.body = body.finish();
                offset = end;
                node_start = info.body + 1;
                continue;
            }
            if (!cold) return error.Uncacheable;
        }
        if (self.res != null) file.items_key = identities.finish();
        file.shifts = file.shifts[0..shift_count];
        // Local type substitutions carry declaring-block coordinates.
        if (shift_count != 0 and std.mem.findScalar(u8, std.mem.sliceAsBytes(ast.nodes.items(.tag)), @backingInt(parser.NodeTag.stmt_item)) != null)
            return error.Uncacheable;
        h.word(parser.null_node);
        h.word(ast.nodes.len - node_start);
        if (whole or offset == 0) {
            h.raw(&(source orelse sourceId(ws, i)));
        } else {
            h.bytes(src[offset..]);
            // Anonymous impl Trait parameters use the token ordinal as
            // part of their synthetic symbol, even inside type paths.
            const tokens = lex.tokens.items(.tag);
            var pos: usize = 0;
            while (std.mem.findScalarPos(lexer.TokenTag, tokens, pos, .kw_impl)) |tok| {
                h.word(tok);
                pos = tok + 1;
            }
            h.word(parser.null_node);
        }
        attributes(&h, ast, lex, src, node_start, ast.nodes.len);
        const key = h.finish();
        if (self.memo) |memo| try memo.save(self, i, key);
        return key;
    }
};

fn filePrefix(h: anytype, ws: *const workspace.Workspace, i: usize, modules: ?[]const u32) void {
    const ast = &ws.files.items(.ast)[i];
    h.bytes(ws.interner.get(ws.files.items(.path)[i]));
    h.word(ws.files.items(.crate_id)[i]);
    // Paths alone cannot distinguish swapped out-of-line modules.
    if (ws.mod_files.count() != 0) {
        if (modules) |nodes| {
            for (nodes) |node| h.word(ws.lookupModFile(@intCast(i), node) orelse workspace.NONE);
        } else {
            const tags = std.mem.sliceAsBytes(ast.nodes.items(.tag));
            var pos: usize = 0;
            while (std.mem.findScalarPos(u8, tags, pos, @backingInt(parser.NodeTag.item_mod))) |n| {
                h.word(ws.lookupModFile(@intCast(i), @intCast(n)) orelse workspace.NONE);
                pos = n + 1;
            }
        }
    }
    h.word(parser.null_node);
    h.word(@intFromBool(ast.summary.has_no_std));
    h.word(@intFromBool(ast.summary.has_no_core));
    inline for (@typeInfo(@TypeOf(ast.cfg_env)).@"struct".field_names) |field| {
        const value = @field(ast.cfg_env, field);
        switch (@TypeOf(value)) {
            bool => h.word(@intFromBool(value)),
            []const u8 => h.bytes(value),
            ?[]const u8 => {
                h.word(@intFromBool(value != null));
                if (value) |v| h.bytes(v);
            },
            []const []const u8 => {
                h.word(value.len);
                for (value) |v| h.bytes(v);
            },
            else => @compileError("unhandled CfgEnv field"),
        }
    }
}

pub fn sourceId(ws: *const workspace.Workspace, i: usize) ContentId {
    const saved = ws.files.items(.content_id)[i];
    return if (cas.idEql(saved, cas.zero_id)) cas.hashDomain("blaze.src.v1", ws.files.items(.src)[i]) else saved;
}

pub fn reusable(ws: *const workspace.Workspace, res: *const resolve.ResolveResult, id: resolve.ItemId) bool {
    const kind = res.items.items(.kind)[id];
    if (kind != .fn_def and kind != .method_def) return false;
    if (res.items.items(.flags)[id].is_foreign or res.declaring_block.contains(id)) return false;
    const ast = &ws.files.items(.ast)[res.items.items(.file_id)[id]];
    return ast.fnInfo(res.items.items(.ast_node)[id]).body != parser.null_node;
}

// Constant evaluation can affect a declaration itself (e.g. an array bound).
fn isConst(item: resolve.ItemRow, ast: *const parser.Ast, lex: *const lexer.LexResult) bool {
    const tags = lex.tokens.items(.tag);
    const main = ast.nodes.items(.main_tok);
    var t = main[item.ast_node];
    while (t > 0) : (t -= 1) switch (tags[t - 1]) {
        .kw_const => return true,
        .kw_async, .kw_unsafe, .kw_extern, .str_lit, .raw_str_lit, .ident => {},
        else => break,
    };
    return false;
}

fn callerSensitive(ws: *const workspace.Workspace, item: resolve.ItemRow, ast: *const parser.Ast, lex: *const lexer.LexResult, info: parser.Ast.FnInfo) bool {
    const tags = lex.tokens.items(.tag);
    const main = ast.nodes.items(.main_tok);
    if (item.kind == .method_def) {
        if (item.trait_name != .empty or item.impl_node == parser.null_node or tags[main[item.impl_node] + 1] == .lt) return true;
        if (std.mem.eql(u8, ws.interner.get(item.name), "next")) return true;
    }
    const open = main[info.body];
    if (info.name_tok + 1 >= open or tags[info.name_tok + 1] != .l_paren) return true;
    return std.mem.indexOfScalar(lexer.TokenTag, tags[info.name_tok + 1 .. open], .kw_impl) != null;
}

// The AST stores the opening token, not the closing token. Lexing has already
// removed comments and made each literal one token. Reject crossed delimiters.
fn blockEnd(tags: []const lexer.TokenTag, open: usize) error{Uncacheable}!usize {
    if (open >= tags.len or tags[open] != .l_brace) return error.Uncacheable;
    var stack: [256]lexer.TokenTag = undefined;
    var depth: usize = 0;
    for (tags[open..], open..) |tag, i| switch (tag) {
        .l_brace, .l_bracket, .l_paren => {
            if (depth == stack.len) return error.Uncacheable;
            stack[depth] = switch (tag) {
                .l_brace => .r_brace,
                .l_bracket => .r_bracket,
                .l_paren => .r_paren,
                else => unreachable,
            };
            depth += 1;
        },
        .r_brace, .r_bracket, .r_paren => {
            depth -= 1;
            if (stack[depth] != tag) return error.Uncacheable;
            if (depth == 0) return i;
        },
        else => {},
    };
    return error.Uncacheable;
}

fn hasLocationMacro(lex: *const lexer.LexResult, src: []const u8) bool {
    // Expanded line!/column! values are already part of the source bytes.
    const tags = lex.tokens.items(.tag);
    for (tags, 0..) |tag, i| {
        if (tag != .bang or i == 0 or tags[i - 1] != .ident) continue;
        const name = lex.slice(src, i - 1);
        if (std.mem.eql(u8, name, "line") or std.mem.eql(u8, name, "column")) return true;
    }
    return false;
}

const attribute_fields = .{
    "cfg_disabled_nodes", "cfg_test_nodes", "ignore_nodes", "should_panic_nodes", "test_nodes",
    "default_nodes",      "derive_flags",   "reprs",        "link_names",         "module_paths",
};

fn hashRepr(h: anytype, repr: parser.Repr) void {
    h.word(@intFromBool(repr.is_c));
    h.word(repr.min_align);
    h.word(if (repr.integer) |integer| 1 + @as(usize, @backingInt(integer)) else 0);
}

// The guard covers path, module edges, crate and retained cfg. With
// identical source, cfg evaluation can still filter list elements or change
// attribute values. Bind the postorder layout and the sparse maps directly.
// Map order can cause a miss but never changes a persistent fingerprint.
fn memoIdentity(h: *Guard, source: ContentId, file: *const File, ast: *const parser.Ast, forced_whole: bool) void {
    h.raw(&source);
    h.word(file.first);
    h.word(file.end);
    h.word(@intFromBool(forced_whole));
    h.word(ast.summary.macro_call_count);
    h.bytes(std.mem.sliceAsBytes(ast.nodes.items(.tag)));
    if (!h.equal) return;
    inline for (attribute_fields) |field| {
        const map = &@field(ast, field);
        h.word(map.count());
        var it = map.iterator();
        while (it.next()) |kv| {
            h.word(kv.key_ptr.*);
            const value = kv.value_ptr.*;
            switch (@TypeOf(value)) {
                void => {},
                u32 => h.word(value), // link_name token in the same source
                []const u8 => h.bytes(value),
                parser.DeriveFlags => h.word(@as(u8, @bitCast(value))),
                parser.Repr => hashRepr(h, value),
                else => @compileError("unhandled AST attribute"),
            }
        }
    }
}

// Files without macro calls do not retain their parser CfgEnv. Bind the
// evaluated attributes instead. Use positions relative to each retained run
// so removing AST nodes in an earlier function does not change a later key.
fn attributes(h: *Hash, ast: *const parser.Ast, lex: *const lexer.LexResult, src: []const u8, start: usize, end: usize) void {
    if (ast.summary.macro_call_count != 0) {
        h.word(0); // Retained CfgEnv already determines all attributes.
        return;
    }
    var active: u32 = 0;
    inline for (attribute_fields, 0..) |field, bit| {
        if (@field(ast, field).count() != 0) active |= @as(u32, 1) << bit;
    }
    h.word(active + 1);
    if (active == 0) return;
    for (ast.nodes.items(.tag)[start..end], start..) |tag, i| {
        switch (tag) {
            .root,
            .item_use,
            .item_mod,
            .item_extern_crate,
            .item_foreign_mod,
            .item_fn,
            .item_struct,
            .item_union,
            .item_enum,
            .item_trait,
            .item_impl,
            .item_type_alias,
            .item_const,
            .item_static,
            .item_macro_rules,
            .item_builtin_macro,
            .item_macro_call,
            .field_decl,
            .enum_variant,
            .stmt_let,
            .stmt_expr,
            .stmt_expr_semi,
            .stmt_item,
            .expr_match_arm,
            => {},
            else => continue,
        }
        const node: parser.NodeIndex = @intCast(i);
        var flags: u32 = 0;
        inline for (attribute_fields, 0..) |field, bit| {
            const mask = @as(u32, 1) << bit;
            if (active & mask != 0 and @field(ast, field).contains(node)) flags |= mask;
        }
        if (flags == 0) continue;
        h.word(i - start);
        h.word(flags);
        if (ast.derive_flags.get(node)) |derive| h.word(@as(u8, @bitCast(derive)));
        if (ast.reprs.get(node)) |repr| hashRepr(h, repr);
        if (ast.link_names.get(node)) |tok| h.bytes(lex.slice(src, tok));
        if (ast.module_paths.get(node)) |path| h.bytes(path);
    }
    h.word(parser.null_node);
}

test "function key batching preserves the persistent byte stream at buffer boundaries" {
    const sizes = [_]usize{ 0, 1, 31, 63, 64, 255, 256, 257, 1024 };
    var payload: [1024]u8 = undefined;
    for (&payload, 0..) |*byte, i| byte.* = @truncate(i);
    var h: Hash = .{};
    var reference: std.crypto.hash.Blake3 = .init(.{});
    // Repeat after both short and long fields so pending bytes precede each
    // boundary case. Finalization must also include an incomplete buffer.
    for (0..2) |_| for (sizes) |len| {
        const word = std.mem.toBytes(std.mem.nativeToLittle(u32, @intCast(len)));
        h.word(len);
        reference.update(&word);
        h.bytes(payload[0..len]);
        reference.update(&word);
        reference.update(payload[0..len]);
        h.raw(payload[0..17]);
        reference.update(payload[0..17]);
    };
    var expected: ContentId = undefined;
    reference.final(&expected);
    try std.testing.expectEqual(expected, h.finish());
}

test "body keys ignore shifted declarations but retain nested and compile-time inputs" {
    const Keys = struct {
        env: ContentId,
        first: ContentId,
        second: ContentId,

        fn get(source: []const u8) !@This() {
            var scratch = std.heap.ArenaAllocator.init(std.testing.allocator);
            defer scratch.deinit();
            const a = scratch.allocator();
            var ws = try workspace.Workspace.loadFromSource(a, "example", source);
            const res = try resolve.resolveWorkspaceSerial(a, &ws);
            const rows = try a.alloc(Row, res.items.len);
            @memset(rows, .{});
            var plan: Plan = .{};
            const env = try compute(a, &ws, &res, rows, &plan);
            const first = res.fn_map.get(ws.interner.lookup("first").?).?;
            const second = res.fn_map.get(ws.interner.lookup("second").?).?;
            return .{ .env = env, .first = rows[first].body, .second = rows[second].body };
        }
    };
    const old = "fn first() -> i32 { 2 }";
    const changed = "fn first() -> i32 { let text = r#\"}\"#; /* } */ { 3 } }";
    const second = "#[test] fn second() { first(); }";
    const baseline = try Keys.get(old ++ second);
    const edited = try Keys.get(changed ++ second);
    try std.testing.expectEqual(baseline.env, edited.env);
    try std.testing.expect(!cas.idEql(baseline.first, edited.first));
    try std.testing.expect(!cas.idEql(baseline.second, cas.zero_id));
    try std.testing.expectEqual(baseline.second, edited.second);
    const before = try Keys.get("const " ++ old ++ second);
    const after = try Keys.get("const " ++ changed ++ second);
    try std.testing.expect(!cas.idEql(before.env, after.env));
    const nested = "fn first() { fn helper() -> i32 { ";
    const one = try Keys.get(nested ++ "1 } }" ++ second);
    const two = try Keys.get(nested ++ "2 } }" ++ second);
    try std.testing.expect(!cas.idEql(one.env, two.env));
}

test "replay memo restores shifted bodies but rejects a changed attribute on identical source" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const second = "fn second() -> i32 { first() }";
    var ws = try workspace.Workspace.loadFromSource(a, "example", "fn first() -> i32 { 1 }" ++ second);
    const res = try resolve.resolveWorkspaceSerial(a, &ws);
    const rows = try a.alloc(Row, res.items.len);
    @memset(rows, .{});
    var plan: Plan = .{};
    _ = try compute(a, &ws, &res, rows, &plan);
    const first_id = plan.cuts[0].item;
    const second_node = plan.cuts[1].body + 1;
    const original = rows[first_id].body;
    var memo: Memo = .{};
    defer memo.deinit();
    plan.memo = &memo;
    try std.testing.expect(try replay(a, &ws, rows, &plan));

    var edited = try workspace.Workspace.loadFromSource(a, "example", "fn first() -> i32 { let x = 2; x }" ++ second);
    try std.testing.expect(try replay(a, &edited, rows, &plan));
    const changed = rows[first_id].body;
    const shifted = try plan.node(0, second_node);
    try std.testing.expect(!cas.idEql(original, changed));
    try std.testing.expect(shifted > second_node);

    @memset(rows, .{});
    try std.testing.expect(try replay(a, &edited, rows, &plan));
    try std.testing.expectEqual(1, plan.memo_hits);
    try std.testing.expectEqual(changed, rows[first_id].body);
    try std.testing.expectEqual(shifted, try plan.node(0, second_node));

    try edited.files.items(.ast)[0].cfg_disabled_nodes.put(a, shifted, {});
    try std.testing.expect(!try replay(a, &edited, rows, &plan));
}

test "replay memo rejects changed workspace and file keys after a partial failure" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var ws = try workspace.Workspace.loadFromSource(a, "example", "fn first() -> i32 { 1 }");
    const original = ws.files.get(0);
    const res = try resolve.resolveWorkspaceSerial(a, &ws);
    const cold_rows = try a.alloc(Row, res.items.len);
    @memset(cold_rows, .{});
    var cold: Plan = .{};
    _ = try compute(a, &ws, &res, cold_rows, &cold);

    // Both functions have the same postorder layout. Give the replay two
    // disjoint row slots, without requiring a second declaration snapshot.
    const second = try workspace.Workspace.loadFromSource(a, "example", "fn second() -> i32 { 1 }");
    var row = second.files.get(0);
    row.path = try ws.interner.intern(a, "second.rs");
    try ws.files.append(a, row);
    ws.crates.items(.file_len)[0] = 2;
    var cuts = [_]Cut{ cold.cuts[0], cold.cuts[0] };
    cuts[0].item = 0;
    cuts[1].file = 1;
    cuts[1].item = 1;
    var rows: [2]Row = @splat(.{});
    var memo: Memo = .{};
    defer memo.deinit();
    var plan = Plan{ .cuts = &cuts, .memo = &memo };
    try std.testing.expect(!try replay(a, &ws, &rows, &plan));
    plan.input = memo.input.?;
    try std.testing.expect(try replay(a, &ws, &rows, &plan));

    ws.include_tests = true;
    try std.testing.expect(!try replay(a, &ws, &rows, &plan));
    ws.include_tests = false;
    try std.testing.expect(try replay(a, &ws, &rows, &plan));

    const edited = try workspace.Workspace.loadFromSource(a, "example", "fn renamed() -> i32 { 1 }");
    row = edited.files.get(0);
    row.path = original.path;
    ws.files.set(0, row);
    // The first file saves its changed declaration key before the second
    // rejects its body split. A later hit must not revive the old aggregate.
    ws.files.items(.ast)[1].summary.error_count = 1;
    try std.testing.expect(!try replay(a, &ws, &rows, &plan));
    ws.files.items(.ast)[1].summary.error_count = 0;
    try std.testing.expect(!try replay(a, &ws, &rows, &plan));
    try std.testing.expect(!try replay(a, &ws, &rows, &plan));

    ws.files.set(0, original);
    try std.testing.expect(try replay(a, &ws, &rows, &plan));
}
