//! One verified, compiler-local generation of function results. All row slices
//! borrow the previous extent or the current compilation's scratch arena.
const std = @import("std");
const cas = @import("../cas.zig");
const wire = @import("../store/jit_image.zig");
const keys = @import("function_keys.zig");
const declarations = @import("declarations.zig");
const workspace = @import("workspace/mod.zig");
const resolve = @import("resolve/mod.zig");
const Bytes = []const u8;
const magic = "BZBODY01";

pub const Row = struct {
    body: cas.ContentId = cas.zero_id,
    reusable: bool = false,
    clean: bool = false,
    signature: Bytes = &.{},
    ir: Bytes = &.{},
};

pub const Cache = struct {
    a: std.mem.Allocator,
    previous: Bytes = &.{},
    environment: ?cas.ContentId = null,
    loader_symbols: usize = 0,
    session: ?*declarations.Session = null,
    semantic_hit: bool = false,
    fingerprint_hits: usize = 0,
    language_hits: usize = 0,
    plan: keys.Plan = .{},
    snapshot: ?Bytes = null,
    resolution_hits: usize = 0,
    declaration_hits: usize = 0,
    rows: []Row = &.{},
    checked: usize = 0,
    check_hits: usize = 0,
    signature_hits: usize = 0,
    lowered: usize = 0,
    lower_hits: usize = 0,

    pub fn captureDeclarations(self: *Cache, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *const @import("typeck/context.zig").TypeContext) !void {
        self.snapshot = try declarations.capture(self, ws, res, ctx);
    }

    pub fn restoreDeclarations(self: *Cache, ws: *workspace.Workspace, heap: @import("../store/registry_store.zig").VerifiedHeap) !?declarations.Tables {
        if (self.session) |s| s.bind(heap.rootId());
        const tables = try declarations.restore(self, ws, heap.bytes()) orelse return null;
        if (self.previous.len != 0) try self.restore();
        return tables;
    }

    // Run after all synthetic declarations have been registered. A generation
    // is only a hint: neither the item number nor the path proves a hit.
    pub fn prepare(self: *Cache, ws: *const workspace.Workspace, res: *const resolve.ResolveResult) !void {
        self.rows = try self.a.alloc(Row, res.items.len);
        @memset(self.rows, .{});
        self.environment = keys.compute(self.a, ws, res, self.rows, &self.plan) catch |err| switch (err) {
            error.Uncacheable => {
                @memset(self.rows, .{});
                return;
            },
            else => return err,
        };
        if (self.previous.len != 0) try self.restore();
    }

    fn restore(self: *Cache) !void {
        var r = std.Io.Reader.fixed(self.previous);
        if (!std.mem.eql(u8, try r.take(magic.len), magic)) return error.Corrupt;
        if (!std.mem.eql(u8, try r.take(32), &self.environment.?)) return;
        if (try wire.get(&r) != self.rows.len) return;
        const checks = try r.take((self.rows.len + 7) / 8);
        // Visit set bits only; most of a large item table has none to apply.
        for (checks, 0..) |byte, at| {
            var bits = byte;
            while (bits != 0) : (bits &= bits - 1) {
                const i = at * 8 + @ctz(bits);
                if (i >= self.rows.len) break;
                const row = &self.rows[i];
                row.clean = row.reusable and idWord(&row.body) == 0;
            }
        }
        var next: usize = 0;
        while (r.bufferedLen() != 0) {
            const item = try wire.get(&r);
            if (item < next or item >= self.rows.len) return error.Corrupt;
            next = item + 1;
            const body = try r.takeArray(32);
            const signature = try r.take(try wire.get(&r));
            const ir = try r.take(try wire.get(&r));
            const row = &self.rows[item];
            if (!row.reusable) continue;
            // Changing the body does not invalidate its declaration. The
            // converse is not true: declaration changes invalidate the context.
            row.signature = signature;
            if (idWord(body) != idWord(&row.body)) continue;
            row.clean = true;
            row.ir = ir;
        }
    }

    // Only successful checks reach publication. Keep the index sparse so
    // dependency-only declarations and non-functions have no on-disk rows.
    pub fn encode(self: *const Cache) !?Bytes {
        const environment = self.environment orelse return null;
        const header = magic.len + environment.len + 4 + (self.rows.len + 7) / 8;
        // Most edits change a handful of records. Use the last generation
        // as a capacity hint rather than walking the entire item table twice,
        // with slack so a slightly larger body does not copy the whole output.
        var out = try std.Io.Writer.Allocating.initCapacity(self.a, @max(header, self.previous.len) + 4096);
        const w = &out.writer;
        try w.writeAll(magic);
        try w.writeAll(&environment);
        try wire.put(w, self.rows.len);
        // Registry diagnostics can exclude individual files. Only include
        // the bodies actually checked, not every item sharing the digest.
        const bitmap = w.end;
        @memset(w.buffer[bitmap..header], 0);
        w.end = header;
        var any = false;
        for (self.rows, 0..) |*row, id| {
            if (!row.reusable) continue;
            any = true;
            if (idWord(&row.body) == 0) {
                w.buffer[bitmap + id / 8] |= @as(u8, 1) << @intCast(id % 8);
                if (row.signature.len == 0 and row.ir.len == 0) continue;
            }
            try putRecord(w, id, row);
        }
        return if (any) out.written() else null;
    }
};

/// Item ID, body ID, then the length-prefixed signature and IR, reserved as
/// one span. The caller has already bounded `id` by the encoded item count.
fn putRecord(w: *std.Io.Writer, id: usize, row: *const Row) !void {
    const signature_len = std.math.cast(u32, row.signature.len) orelse return error.ImageTooLarge;
    const ir_len = std.math.cast(u32, row.ir.len) orelse return error.ImageTooLarge;
    const out = try w.writableSlice(44 + row.signature.len + row.ir.len);
    std.mem.writeInt(u32, out[0..4], @intCast(id), .little);
    out[4..36].* = row.body;
    std.mem.writeInt(u32, out[36..40], signature_len, .little);
    @memcpy(out[40..][0..row.signature.len], row.signature);
    const tail = out[40 + row.signature.len ..];
    std.mem.writeInt(u32, tail[0..4], ir_len, .little);
    @memcpy(tail[4..], row.ir);
}

/// An ID as one integer. These comparisons run once per item, and `cas.idEql`
/// copies both operands into a length-generic byte scan.
inline fn idWord(id: *const cas.ContentId) u256 {
    return @bitCast(id.*);
}

test "function records keep their byte layout and restore only matching rows" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const env: cas.ContentId = @splat(0xee);
    const body: cas.ContentId = @splat(0xab);
    var rows: [10]Row = @splat(.{});
    rows[0] = .{ .body = body, .ir = "skipped" };
    rows[1] = .{ .reusable = true };
    rows[3] = .{ .body = body, .reusable = true, .signature = "sig", .ir = "ir" };
    rows[8] = .{ .reusable = true, .signature = "s" };
    var cache = Cache{ .a = arena.allocator(), .environment = env, .rows = &rows };
    const encoded = (try cache.encode()).?;
    const expected = magic ++ env ++ "\x0a\x00\x00\x00\x02\x01" ++
        "\x03\x00\x00\x00" ++ body ++ "\x03\x00\x00\x00sig\x02\x00\x00\x00ir" ++
        "\x08\x00\x00\x00" ++ cas.zero_id ++ "\x01\x00\x00\x00s\x00\x00\x00\x00";
    try std.testing.expectEqualSlices(u8, expected[0..], encoded);

    // Bitmap bits past the item table are padding.
    const previous = try arena.allocator().dupe(u8, encoded);
    previous[magic.len + env.len + 4 + 1] |= 0x80;
    rows = @splat(.{});
    rows[1] = .{ .reusable = true };
    rows[3] = .{ .body = @splat(0xcd), .reusable = true };
    rows[8] = .{ .reusable = true };
    cache.previous = previous;
    try cache.restore();
    try std.testing.expect(rows[1].clean);
    try std.testing.expect(!rows[3].clean);
    try std.testing.expectEqualStrings("sig", rows[3].signature);
    try std.testing.expectEqualStrings("", rows[3].ir);
    try std.testing.expect(rows[8].clean);
    try std.testing.expectEqualStrings("s", rows[8].signature);
}
