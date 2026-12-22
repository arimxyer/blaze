//! Compiler-bound declaration generation. Verify the workspace and body split
//! before publishing a single symbol or restoring tables into this process.
const std = @import("std");
const builtin = @import("builtin");
const cas = @import("../cas.zig");
const wire = @import("../store/jit_image.zig");
const codec = @import("table_codec.zig");
const keys = @import("function_keys.zig");
const Row = @import("function_cache.zig").Row;
const Cache = @import("function_cache.zig").Cache;
const Workspace = @import("workspace/mod.zig").Workspace;
const ResolveResult = @import("resolve/mod.zig").ResolveResult;
const TypeContext = @import("typeck/context.zig").TypeContext;
const Checkpoint = @import("typeck/retained.zig").Checkpoint;
const BodyIndex = @import("typeck/body_index.zig").BodyIndex;
const MethodIndex = @import("lower/core/driver/mod.zig").MethodIndex;
const names = @import("resolve/snapshot.zig");
const types = @import("typeck/snapshot.zig");
const Bytes = []const u8;
const magic = "BZDECL01";

pub const Tables = struct { res: ResolveResult, ctx: TypeContext };

/// Fingerprints refer to one verified heap's cuts, not the most recent edit.
pub const Session = struct {
    // Rows only drive checking and lowering in the compiler. Dedicated
    // mappings let Linux omit them from isolated test children without
    // excluding allocator pages that also hold JIT data or symbol names.
    const private_rows = builtin.os.tag == .linux;
    const row_allocator = if (private_rows) std.heap.page_allocator else std.heap.smp_allocator;

    root: ?cas.ContentId = null,
    memo: keys.Memo = .{},
    frozen: ?Frozen = null,
    validated: std.ArrayList(cas.ContentId) = .empty,
    rows: std.ArrayList(Row) = .empty,
    /// Lent to the workspace of one invocation, which must end first.
    names: cas.ByteStorage = .{},
    /// Facts about the bound heap that no edit changes, unlike `frozen`,
    /// which also depends on where the current parse put each node.
    facts: std.heap.ArenaAllocator = .init(std.heap.page_allocator),
    cuts: ?struct { items: []const keys.Cut, encoded: usize } = null,
    bodies: ?BodyIndex = null,

    pub fn deinit(self: *Session) void {
        if (self.frozen) |*f| f.deinit();
        self.memo.deinit();
        self.facts.deinit();
        self.rows.deinit(row_allocator);
        self.names.deinit();
        self.validated.deinit(std.heap.smp_allocator);
        self.* = .{};
    }

    pub fn bind(self: *Session, root: cas.ContentId) void {
        if (self.root) |prior| if (cas.idEql(root, prior)) return;
        if (self.frozen) |*f| f.deinit();
        self.frozen = null;
        self.memo.deinit();
        self.cuts = null;
        self.bodies = null;
        _ = self.facts.reset(.free_all);
        self.root = root;
    }

    pub fn language(self: *Session, count: usize) ![]cas.ContentId {
        const old = self.validated.items.len;
        try self.validated.resize(std.heap.smp_allocator, count);
        if (old < count) @memset(self.validated.items[old..], cas.zero_id);
        return self.validated.items;
    }

    /// The heap fixes the encoded cuts, so decode them once.
    fn readCuts(self: *Session, r: *std.Io.Reader) ![]const keys.Cut {
        if (self.cuts) |cuts| {
            r.toss(cuts.encoded);
            return cuts.items;
        }
        const before = r.bufferedLen();
        var items: []const keys.Cut = undefined;
        try codec.read(self.facts.allocator(), r, &items);
        self.cuts = .{ .items = items, .encoded = before - r.bufferedLen() };
        return items;
    }

    /// Lends the row storage to one invocation at a time. The caller must
    /// initialize it, because the old rows borrow from earlier invocations.
    fn lendRows(self: *Session, count: usize) ![]Row {
        const capacity = self.rows.capacity;
        self.rows.clearRetainingCapacity();
        try self.rows.resize(row_allocator, count);
        if (private_rows and self.rows.capacity != capacity) {
            const bytes = std.mem.sliceAsBytes(self.rows.allocatedSlice());
            @import("../store/os_fast.zig").adviseParentOnly(@alignCast(bytes));
        }
        return self.rows.items;
    }

    /// The index of the table that `original` borrows. Null if the caller
    /// resolved its own table.
    pub fn bodyIndex(self: *Session, original: *const ResolveResult) ?*BodyIndex {
        const f = if (self.frozen) |*f| f else return null;
        return if (f.lends(original)) &self.bodies.? else null;
    }

    /// Only an unmodified symbol overlay can adopt the synthetic IDs. A cold
    /// resolve, or a caller with private symbols, builds its own index instead.
    pub fn methodIndex(self: *Session, ws: *Workspace, original: *const ResolveResult) !?*const MethodIndex {
        const f = if (self.frozen) |*f| f else return null;
        if (ws.interner.parent != &f.symbols or ws.interner.spans.len != 0 or !f.lends(original)) return null;

        if (f.lowering == null) {
            // Build lazily, after checking. A failed registration must not
            // publish partial tables or retain allocations on each retry.
            var arena = std.heap.ArenaAllocator.init(std.heap.page_allocator);
            errdefer arena.deinit();
            const a = arena.allocator();
            var view = ws.*;
            view.interner = f.symbols.overlay();
            const index = try MethodIndex.init(a, a, &view, &f.tables.res);
            f.lowering = .{ .arena = arena, .symbols = view.interner, .index = index };
        }
        const prepared = &f.lowering.?;
        if (prepared.symbols.spans.len != 0) {
            // Keep the invocation's reserved byte buffer for new body names.
            ws.interner.parent = &prepared.symbols;
            ws.interner.first_local = @intCast(prepared.symbols.count());
        }
        return &prepared.index;
    }
};

/// The cuts of one file.
const Span = struct { file: u32, first: usize, end: usize, shifted: bool };

const Frozen = struct {
    arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator),
    symbols: cas.StringInterner = .{},
    /// `ctx` keeps the interning indexes. `columns` holds its rows.
    tables: Tables,
    columns: Checkpoint,
    // Resolver coordinates move only at cut boundaries. Compare the
    // complete sequence, including shifts that cancel within a file.
    positions: []u32 = &.{},
    files: []const Span = &.{},
    lowering: ?struct {
        arena: std.heap.ArenaAllocator,
        symbols: cas.StringInterner,
        index: MethodIndex,
    } = null,

    fn deinit(self: *Frozen) void {
        if (self.lowering) |*l| l.arena.deinit();
        self.arena.deinit();
    }

    fn lends(self: *const Frozen, original: *const ResolveResult) bool {
        return original.items.items(.kind).ptr == self.tables.res.items.items(.kind).ptr;
    }

    fn place(self: *Frozen, plan: keys.Plan) !void {
        const a = self.arena.allocator();
        self.positions = try a.alloc(u32, plan.cuts.len);
        var files: std.ArrayList(Span) = .empty;
        for (plan.cuts, self.positions, 0..) |cut, *pos, i| {
            pos.* = try plan.node(cut.file, cut.body + 1);
            if (i == 0 or plan.cuts[i - 1].file != cut.file)
                try files.append(a, .{ .file = cut.file, .first = i, .end = i, .shifted = plan.shifted(cut.file) });
            files.items[files.items.len - 1].end = i + 1;
        }
        self.files = files.items;
    }

    fn matches(self: *const Frozen, plan: keys.Plan) !bool {
        for (self.files) |file| {
            // Without a shift, both sides have the snapshot's coordinates.
            if (!file.shifted and !plan.shifted(file.file)) continue;
            for (plan.cuts[file.first..file.end], self.positions[file.first..file.end]) |cut, pos| {
                if (try plan.node(cut.file, cut.body + 1) != pos) return false;
            }
        }
        return true;
    }

    /// Lends the type columns to one invocation at a time. The next borrow,
    /// or the end of the session, invalidates the previous context.
    fn borrow(self: *Frozen, a: std.mem.Allocator, ws: *Workspace) !Tables {
        // Selection mutates the list, not the names. Lowering already
        // isolates local impl registration from the resolver.
        var res = self.tables.res;
        res.test_items = try res.test_items.clone(a);
        const owner = &self.tables.ctx;
        // The arena moved into the session after the checkpoint was built.
        self.columns.store.allocator = self.arena.allocator();
        var ctx = try self.columns.view(owner, a);
        ctx.diagnostics = try owner.diagnostics.clone(a);
        ws.interner = self.symbols.overlay();
        return .{ .res = res, .ctx = ctx };
    }
};

// A diagnostic's line and column, unlike a declaration node, refer to the
// original source. Bind those files in full even if they have editable bodies.
fn writeGuards(a: std.mem.Allocator, w: *std.Io.Writer, ws: *const Workspace, ctx: *const TypeContext) !void {
    if (ctx.diagnostics.items.len != 0) {
        var paths: std.StringHashMapUnmanaged(void) = .empty;
        defer paths.deinit(a);
        for (ctx.diagnostics.items) |diag| try paths.put(a, diag.file, {});
        for (ws.files.items(.path), 0..) |path, i| {
            if (!paths.contains(ws.interner.get(path))) continue;
            try wire.put(w, i);
            try w.writeAll(&keys.sourceId(ws, i));
        }
    }
    try wire.put(w, std.math.maxInt(u32));
}

pub fn capture(cache: *const Cache, ws: *const Workspace, res: *const ResolveResult, ctx: *const TypeContext) !?Bytes {
    if (cache.environment == null) return null;
    if (cache.plan.cuts.len == 0 or ws.interner.parent != null or res.error_count != 0) return null;
    var buffer = std.Io.Writer.Allocating.init(cache.a);
    const w = &buffer.writer;
    try w.writeAll(magic);
    try w.writeAll(&cache.plan.input);
    try w.writeAll(&cache.plan.declarations);
    try wire.put(w, res.items.len);
    try codec.write(w, cache.plan.cuts);
    try writeGuards(cache.a, w, ws, ctx);
    // Symbols are dense. Record the complete declaration-time sequence,
    // including the loader prefix, but not capacity, pointers or hash slots.
    try wire.put(w, cache.loader_symbols);
    try codec.write(w, ws.interner.spans.items(.len));
    try codec.write(w, ws.interner.bytes.items);
    try names.write(w, res);
    types.write(w, ctx) catch |err| switch (err) {
        error.Uncacheable => return null,
        else => return err,
    };
    return buffer.written();
}

fn bindSymbols(a: std.mem.Allocator, r: *std.Io.Reader, symbols: *cas.StringInterner, owned: ?*cas.StringInterner) !bool {
    const prefix: usize = try wire.get(r);
    if (symbols.parent != null or prefix != symbols.count()) return false;
    const count: usize = try wire.get(r);
    if (count < prefix or count > r.bufferedLen() / 4) return error.Corrupt;
    const lengths = std.mem.bytesAsSlice(u32, try r.take(count * 4));
    const text = try r.take(try wire.get(r));
    if (!std.mem.startsWith(u8, text, symbols.bytes.items) or
        !std.mem.eql(u8, std.mem.sliceAsBytes(lengths[0..prefix]), std.mem.sliceAsBytes(symbols.spans.items(.len)))) return false;
    const target = owned orelse symbols;
    if (owned != null) {
        // The same verified heap already supplied the suffix. Only the
        // loader's current prefix needed to be checked again.
        if (target.count() != 0) return true;
        target.* = try cas.StringInterner.initCapacity(a, count, text.len);
    } else {
        try target.bytes.ensureTotalCapacity(a, text.len);
        try target.spans.ensureTotalCapacity(a, count);
    }
    var cursor = target.bytes.items.len;
    const start = target.count();
    for (lengths[start..], start..) |len, i| {
        if (len == 0 or len > text.len - cursor) return error.Corrupt;
        const id = try target.intern(a, text[cursor..][0..len]);
        if (id.index() != i) return error.Corrupt;
        cursor += len;
    }
    if (cursor != text.len) return error.Corrupt;
    return true;
}

fn decode(a: std.mem.Allocator, r: *std.Io.Reader, ws: *Workspace, plan: keys.Plan, items: usize, owned: ?*cas.StringInterner) !?Tables {
    if (!try bindSymbols(a, r, &ws.interner, owned)) return null;
    const res = try names.read(a, r, ws, &plan);
    if (res.items.len != items) return error.Corrupt;
    const ctx = try types.read(a, r, items);
    if (r.bufferedLen() != 0) return error.Corrupt;
    return .{ .res = res, .ctx = ctx };
}

pub fn restore(cache: *Cache, ws: *Workspace, bytes: Bytes) !?Tables {
    const a = cache.a;
    var r = std.Io.Reader.fixed(bytes);
    if (!std.mem.eql(u8, try r.take(magic.len), magic)) return error.Corrupt;
    var plan = keys.Plan{ .input = (try r.take(32))[0..32].* };
    plan.declarations = (try r.take(32))[0..32].*;
    if (cache.session) |s| plan.memo = &s.memo;
    const items = try wire.get(&r);
    if (items > r.bufferedLen() / 30) return error.Corrupt;
    if (cache.session) |s| {
        plan.cuts = try s.readCuts(&r);
    } else try codec.read(a, &r, &plan.cuts);
    while (true) {
        const fi = try wire.get(&r);
        if (fi == std.math.maxInt(u32)) break;
        if (fi >= ws.files.len or !std.mem.eql(u8, try r.take(32), &keys.sourceId(ws, fi))) return null;
    }
    const rows = if (cache.session) |s| try s.lendRows(items) else try a.alloc(Row, items);
    @memset(rows, .{});
    if (!try keys.replay(a, ws, rows, &plan)) return null;
    cache.fingerprint_hits = plan.memo_hits;
    const tables = if (cache.session) |s| blk: {
        if (s.frozen) |*f| {
            if (try f.matches(plan)) {
                if (!try bindSymbols(a, &r, &ws.interner, &f.symbols)) return null;
                cache.semantic_hit = true;
                break :blk try f.borrow(a, ws);
            }
        }
        var fresh = Frozen{ .tables = undefined, .columns = undefined };
        defer fresh.arena.deinit();
        const owner = fresh.arena.allocator();
        fresh.tables = try decode(owner, &r, ws, plan, items, &fresh.symbols) orelse return null;
        fresh.columns = try .init(owner, &fresh.tables.ctx);
        try fresh.place(plan);
        if (s.bodies == null) s.bodies = try BodyIndex.init(s.facts.allocator(), ws, &fresh.tables.res, fresh.tables.ctx.fn_sigs.rows);
        if (s.frozen) |*old| old.deinit();
        s.frozen = fresh;
        fresh.arena = .init(std.heap.page_allocator);
        break :blk try s.frozen.?.borrow(a, ws);
    } else try decode(a, &r, ws, plan, items, null) orelse return null;
    const bodies = if (cache.session) |s| s.bodies.? else try BodyIndex.init(a, ws, &tables.res, tables.ctx.fn_sigs.rows);
    for (bodies.cached) |id| rows[id].reusable = true;
    cache.declaration_hits = bodies.declarations;
    cache.environment = plan.bodyEnvironment(rows);
    cache.rows = rows;
    cache.resolution_hits = items;
    return tables;
}
