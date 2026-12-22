//! The log inode owns the lock. Publish only a synced prefix by atomic
//! replacement of its length and chain digest. Ignore unpublished bytes.
const std = @import("std");
const Io = std.Io;
const A = std.mem.Allocator;
const Id = [32]u8;
const Hash = std.crypto.hash.Blake3;
const Pending = @import("extents.zig").Pending;
pub const Change = extern struct { key: Id, id: Id };
const log = "manifest.journal";
const head = "manifest.head";
const magic = "BLPD0200";
const State = struct { torn: bool = false, end: u64 = 0, chain: Id = @splat(0) };

fn digest(x: []const u8, y: []const u8) Id {
    var hash = Hash.init(.{});
    hash.update(x);
    hash.update(y);
    var id: Id = undefined;
    hash.final(&id);
    return id;
}

/// One foreground session owns this index. Never retain a mapping or an
/// invocation's allocator: both can be gone by the next edit.
pub const Index = struct {
    // Each indexed binding costs at least 64 on-disk bytes, so this also
    // bounds the number of entries. Larger logs use ordinary mapped replay.
    const budget = 16 * 1024 * 1024;
    const allocator = std.heap.page_allocator;

    prefix: std.ArrayList(u8) = .empty,
    chain: Id = @splat(0),
    latest: std.AutoHashMapUnmanaged(Id, Id) = .empty,

    pub fn deinit(self: *Index) void {
        self.prefix.deinit(allocator);
        self.latest.deinit(allocator);
        self.* = .{};
    }

    pub fn lookupMany(self: *Index, a: A, io: Io, dir: Io.Dir, keys: []const Id, results: []?Id) !void {
        try readMany(self, a, io, dir, keys, results);
    }

    fn beginReplay(self: *Index, mapped: []const u8) !State {
        // A new head or even an unchanged inode and length cannot prove
        // that an earlier frame is intact. Compare every retained byte.
        const prefix = self.prefix.items;
        if (mapped.len < prefix.len or !@import("os_fast.zig").sameBytes(mapped[0..prefix.len], prefix)) self.deinit();
        const start = self.prefix.items.len;
        try self.prefix.appendSlice(allocator, mapped[start..]);
        return .{ .end = start, .chain = self.chain };
    }
};

fn replay(session: ?*Index, a: A, io: Io, dir: Io.Dir, file: Io.File, keys: []const Id, results: []?Id) !State {
    var h: [81]u8 = undefined;
    const data = dir.readFile(io, head, &h) catch |err| switch (err) {
        error.FileNotFound => return .{},
        else => return err,
    };
    if (data.len != 80 or !std.mem.eql(u8, h[0..8], magic) or !std.mem.eql(u8, h[48..80], &digest(h[0..48], ""))) return error.CorruptLog;
    const end = std.mem.readInt(u64, h[8..16], .little);
    const limit = @min(end, try file.length(io));
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    var routing: ?Routing = null;
    // The caller holds the inode lock through comparison and replay.
    const store = @import("item_store.zig");
    const mapping = if (limit != 0) try store.mapReadOnly(file, io, @intCast(limit)) else null;
    defer if (mapping) |m| store.releaseMapping(m);
    const mapped: []const u8 = if (mapping) |m| m else &.{};
    const index = if (limit <= Index.budget) session else null;
    if (limit > Index.budget) if (session) |old| old.deinit();
    // Verify the owned suffix itself. Discard partial updates on any error,
    // including a bad final chain or an allocation failure.
    errdefer if (index) |idx| idx.deinit();
    var s: State = if (index) |idx| try idx.beginReplay(mapped) else .{};
    const source = if (index) |idx| idx.prefix.items else mapped;
    while (limit - s.end >= 80) {
        const frame = source[@intCast(s.end)..];
        const f = frame[0..80];
        const n = std.mem.readInt(u32, f[8..12], .little);
        if (!std.mem.eql(u8, f[0..8], magic) or n == 0 or !std.mem.eql(u8, f[16..48], &s.chain)) return error.CorruptLog;
        const length = std.mem.readInt(u32, f[12..16], .little);
        const size = @as(u64, length) + 80;
        if (length < @as(u64, n) * 64 + 8) return error.CorruptLog;
        if (size > limit - s.end) break;
        const bytes = frame[80..][0..length];
        s.chain = digest(f[0..48], bytes);
        if (!std.mem.eql(u8, &s.chain, f[48..80])) return error.CorruptLog;
        const page = try Page.load(bytes, n);
        if (index) |idx| {
            for (page.rows) |row| try idx.latest.put(Index.allocator, row.key, row.id);
        } else if (keys.len > page.rows.len) {
            if (routing == null) routing = try Routing.build(arena.allocator(), keys);
            for (page.rows) |row| routing.?.route(row, keys, results);
        } else {
            for (keys, results) |key, *value| {
                if (page.get(key)) |id| value.* = id;
            }
        }
        s.end += size;
    }
    if (limit == end and (s.end != end or !std.mem.eql(u8, &s.chain, h[16..48]))) return error.CorruptLog;
    s.torn = limit < end;
    if (index) |idx| {
        idx.prefix.items.len = @intCast(s.end);
        idx.chain = s.chain;
        for (keys, results) |key, *value| value.* = idx.latest.get(key);
    }
    return s;
}

pub fn lookup(a: A, io: Io, dir: Io.Dir, key: Id) !?Id {
    var result: [1]?Id = undefined;
    try lookupMany(a, io, dir, &.{key}, &result);
    return result[0];
}

pub fn lookupMany(a: A, io: Io, dir: Io.Dir, keys: []const Id, results: []?Id) !void {
    try readMany(null, a, io, dir, keys, results);
}

fn readMany(index: ?*Index, a: A, io: Io, dir: Io.Dir, keys: []const Id, results: []?Id) !void {
    if (keys.len != results.len) return error.LengthMismatch;
    @memset(results, null);
    errdefer @memset(results, null);
    if (keys.len == 0) return;
    const file = dir.openFile(io, log, .{ .lock = .shared }) catch |err| switch (err) {
        error.FileNotFound => {
            const existing = dir.openFile(io, head, .{}) catch |e| switch (e) {
                error.FileNotFound => return,
                else => return e,
            };
            existing.close(io);
            return error.CorruptLog;
        },
        else => return err,
    };
    defer file.close(io);
    _ = try replay(index, a, io, dir, file, keys, results);
}

pub fn insert(a: A, io: Io, dir: Io.Dir, change: Change) !void {
    try insertMany(a, io, dir, &.{change});
}

pub fn insertMany(a: A, io: Io, dir: Io.Dir, changes: []const Change) !void {
    _ = try publish(null, a, io, dir, changes, changes.len, &.{});
}

pub fn commit(a: A, io: Io, dir: Io.Dir, changes: []const Change) !usize {
    return publish(null, a, io, dir, changes, 0, &.{});
}

/// Publish one immutable content binding and its mutable discovery indexes
/// in the same frame. A conflict must not advance either index.
pub fn insertIndexed(index: ?*Index, a: A, io: Io, dir: Io.Dir, changes: []const Change, writes: []Pending) !void {
    std.debug.assert(changes.len >= 2);
    _ = try publish(index, a, io, dir, changes, 1, writes);
}

fn publish(index: ?*Index, a: A, io: Io, dir: Io.Dir, changes: []const Change, immutable_prefix: usize, writes: []Pending) !usize {
    const file = try dir.createFile(io, log, .{ .read = true, .truncate = false, .lock = .exclusive });
    defer file.close(io);
    const keys = try a.alloc(Id, changes.len);
    defer a.free(keys);
    for (changes, keys) |row, *key| key.* = row.key;
    const results = try a.alloc(?Id, changes.len);
    defer a.free(results);
    @memset(results, null);
    const s = try replay(index, a, io, dir, file, keys, results);
    var seen: std.AutoHashMapUnmanaged(Id, void) = .empty;
    defer seen.deinit(a);
    var dirty: std.ArrayList(Change) = .empty;
    defer dirty.deinit(a);
    for (changes, results, 0..) |row, result, i| {
        if ((try seen.getOrPut(a, row.key)).found_existing) return error.DuplicateKey;
        if (result) |old| {
            if (std.mem.eql(u8, &old, &row.id)) continue;
            if (i < immutable_prefix) return error.KeyConflict;
        }
        try dirty.append(a, row);
    }
    if (dirty.items.len == 0) return 0;
    const n = std.math.cast(u32, dirty.items.len) orelse return error.TooManyChanges;
    const frame = try encodeFrame(a, dirty.items);
    defer a.free(frame);
    const f = frame[0..80];
    const bytes = frame[80..];
    f[0..8].* = magic.*;
    std.mem.writeInt(u32, f[8..12], n, .little);
    std.mem.writeInt(u32, f[12..16], std.math.cast(u32, bytes.len) orelse return error.TooManyChanges, .little);
    f[16..48].* = s.chain;
    f[48..80].* = digest(f[0..48], bytes);
    // Repair a stale head before reusing torn bytes, so a second crash
    // cannot accidentally publish a replacement frame.
    if (s.torn) try writeHead(io, dir, s.end, s.chain, null, &.{});
    if (try file.length(io) != s.end) try file.setLength(io, s.end);
    try file.writePositionalAll(io, frame, s.end);
    try writeHead(io, dir, s.end + frame.len, f[48..80].*, file, writes);
    return n;
}

fn writeHead(io: Io, dir: Io.Dir, end: u64, chain: Id, appended: ?Io.File, writes: []Pending) !void {
    var f: [80]u8 = undefined;
    f[0..8].* = magic.*;
    var temp = try dir.createFileAtomic(io, head, .{ .replace = true });
    defer temp.deinit(io);
    std.mem.writeInt(u64, f[8..16], end, .little);
    f[16..48].* = chain;
    f[48..80].* = digest(f[0..48], "");
    try temp.file.writePositionalAll(io, &f, 0);
    // The temporary head is invisible. Flush both files under the log
    // lock, and publish neither on failure. Repair has no new log bytes.
    var pending = if (appended) |file| io.async(Io.File.sync, .{ file, io }) else null;
    const head_sync = temp.file.sync(io);
    if (pending) |*flush| try flush.await(io);
    try head_sync;
    // Unpublished log bytes are safe to flush alongside the extents.
    // Their names must be in place before the head's atomic replacement.
    try Pending.finish(writes, io);
    try temp.replace(io);
    if (@import("builtin").os.tag != .windows) {
        // Linux lookup-only directory handles use O_PATH, which cannot be fsynced.
        const linux = @import("builtin").os.tag == .linux;
        const sync_dir = if (linux) try dir.openDir(io, ".", .{ .iterate = true }) else dir;
        defer if (linux) sync_dir.close(io);
        const parent: Io.File = .{ .handle = sync_dir.handle, .flags = .{ .nonblocking = false } };
        try parent.sync(io);
    }
}

const compact = @import("compact_index.zig");
const Filter = compact.RibbonFilter(u8);

/// Use the natural prefix unless two distinct keys share it. The seed
/// disambiguates those keys within a frame. Never trust a projection alone.
fn project(seed: u32, key: Id) u64 {
    if (seed == 0) return std.mem.readInt(u64, key[0..8], .little);
    return std.hash.Wyhash.hash(seed, &key);
}

const Page = struct {
    seed: u32,
    filter: Filter,
    ptr: compact.PtrHash,
    rows: []const Change,

    fn load(bytes: []const u8, n: usize) !Page {
        const start = bytes.len - n * @sizeOf(Change);
        const len = std.mem.readInt(u32, bytes[4..8], .little);
        if (len > start - 8) return error.CorruptLog;
        const ptr = compact.PtrHash.load(bytes[8 + len .. start]) catch return error.CorruptLog;
        if (ptr.n != n) return error.CorruptLog;
        return .{
            .seed = std.mem.readInt(u32, bytes[0..4], .little),
            .filter = Filter.load(bytes[8 .. 8 + len]) catch return error.CorruptLog,
            .ptr = ptr,
            .rows = std.mem.bytesAsSlice(Change, bytes[start..]),
        };
    }

    fn get(self: Page, key: Id) ?Id {
        const k = project(self.seed, key);
        if (!self.filter.contains(k)) return null;
        const row = self.rows[self.ptr.lookup(k)];
        return if (std.mem.eql(u8, &row.key, &key)) row.id else null;
    }
};

// Reserve the header in the same allocation so the append needs one write.
fn encodeFrame(a: A, rows: []const Change) ![]u8 {
    const keys = try a.alloc(u64, rows.len);
    defer a.free(keys);
    var seen: std.AutoHashMapUnmanaged(u64, void) = .empty;
    defer seen.deinit(a);
    retry: for (0..16) |attempt| {
        const seed: u32 = @intCast(attempt);
        seen.clearRetainingCapacity();
        for (rows, keys) |row, *k| {
            k.* = project(seed, row.key);
            if ((try seen.getOrPut(a, k.*)).found_existing) continue :retry;
        }
        const ribbon = Filter.build(a, keys) catch |err| switch (err) {
            error.Singular => continue :retry,
            else => return err,
        };
        defer a.free(ribbon);
        const pilots = compact.PtrHash.build(a, keys) catch |err| switch (err) {
            error.PlacementFailed => continue :retry,
            else => return err,
        };
        defer a.free(pilots);
        const ptr = try compact.PtrHash.load(pilots);
        const start = 8 + ribbon.len + pilots.len;
        const frame = try a.alloc(u8, 80 + start + rows.len * @sizeOf(Change));
        const bytes = frame[80..];
        std.mem.writeInt(u32, bytes[0..4], seed, .little);
        std.mem.writeInt(u32, bytes[4..8], @intCast(ribbon.len), .little);
        @memcpy(bytes[8..][0..ribbon.len], ribbon);
        @memcpy(bytes[8 + ribbon.len .. start], pilots);
        const out = std.mem.bytesAsSlice(Change, bytes[start..]);
        for (keys, rows) |k, row| out[ptr.lookup(k)] = row;
        return frame;
    }
    return error.PlacementFailed;
}

/// Built once per replay, only when scanning the frame is cheaper than
/// probing every request. Each prefix owns a run of original request slots.
const Routing = struct {
    order: []usize,
    starts: []usize,
    prefixes: []u64,
    model: compact.RePgm,

    fn less(keys: []const Id, i: usize, j: usize) bool {
        return project(0, keys[i]) < project(0, keys[j]);
    }
    fn build(arena: A, keys: []const Id) !Routing {
        const order = try arena.alloc(usize, keys.len);
        for (order, 0..) |*slot, i| slot.* = i;
        std.mem.sort(usize, order, keys, less);
        const starts = try arena.alloc(usize, keys.len + 1);
        const prefixes = try arena.alloc(u64, keys.len);
        var n: usize = 0;
        for (order, 0..) |slot, i| {
            const prefix = project(0, keys[slot]);
            if (n == 0 or prefixes[n - 1] != prefix) {
                starts[n] = i;
                prefixes[n] = prefix;
                n += 1;
            }
        }
        starts[n] = keys.len;
        const model = try compact.RePgm.load(try compact.RePgm.build(arena, prefixes[0..n], 8));
        return .{ .order = order, .starts = starts, .prefixes = prefixes[0..n], .model = model };
    }
    fn route(self: Routing, row: Change, keys: []const Id, results: []?Id) void {
        const i = self.model.lookup(self.prefixes, project(0, row.key)) orelse return;
        for (self.order[self.starts[i]..self.starts[i + 1]]) |slot| {
            if (std.mem.eql(u8, &row.key, &keys[slot])) results[slot] = row.id;
        }
    }
};

test "store journal keeps the old generation on either sync failure" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const old: Change = .{ .key = @splat(1), .id = @splat(2) };
    const next: Change = .{ .key = old.key, .id = @splat(3) };
    try insert(t.allocator, t.io, tmp.dir, old);
    inline for (.{ false, true }) |fail_head| {
        var vtable = t.io.vtable.*;
        vtable.fileSync = struct {
            fn sync(_: ?*anyopaque, file: Io.File) Io.File.SyncError!void {
                const size = file.length(t.io) catch return error.InputOutput;
                if ((size == 80) == fail_head) return error.NoSpaceLeft;
                try file.sync(t.io);
            }
        }.sync;
        const io = Io{ .userdata = t.io.userdata, .vtable = &vtable };
        try t.expectError(error.NoSpaceLeft, commit(t.allocator, io, tmp.dir, &.{next}));
        try t.expectEqual(old.id, (try lookup(t.allocator, t.io, tmp.dir, old.key)).?);
    }
    try t.expectEqual(1, try commit(t.allocator, t.io, tmp.dir, &.{next}));
    try t.expectEqual(next.id, (try lookup(t.allocator, t.io, tmp.dir, old.key)).?);
}

test "store journal batch routes duplicate and colliding prefixes" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const x: Id = @splat(1);
    var y = x;
    y[31] = 2;
    const z: Id = @splat(3);
    try insertMany(t.allocator, t.io, tmp.dir, &.{ .{ .key = x, .id = y }, .{ .key = y, .id = z } });
    var results: [4]?Id = undefined;
    try lookupMany(t.allocator, t.io, tmp.dir, &.{ y, x, z, y }, &results);
    try t.expectEqualDeep([4]?Id{ z, y, null, z }, results);
    try t.expectEqualDeep(@as(?Id, y), try lookup(t.allocator, t.io, tmp.dir, x));
    const update: Change = .{ .key = y, .id = x };
    try t.expectError(error.KeyConflict, insertIndexed(null, t.allocator, t.io, tmp.dir, &.{ .{ .key = x, .id = z }, update }, &.{}));
    try t.expectEqualDeep(@as(?Id, z), try lookup(t.allocator, t.io, tmp.dir, y));
    try insertIndexed(null, t.allocator, t.io, tmp.dir, &.{ .{ .key = x, .id = y }, update }, &.{});
    try t.expectEqualDeep(@as(?Id, x), try lookup(t.allocator, t.io, tmp.dir, y));
}

test "store journal session sees other writers, repairs torn frames and rejects in-place corruption" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var index: Index = .{};
    defer index.deinit();
    const a = t.allocator;
    const content: Change = .{ .key = @splat(1), .id = @splat(2) };
    const root: Change = .{ .key = @splat(3), .id = @splat(4) };
    const update: Change = .{ .key = root.key, .id = @splat(5) };
    const keys = [_]Id{ content.key, root.key };
    var results: [2]?Id = undefined;
    try insertMany(a, t.io, tmp.dir, &.{ content, root });
    try index.lookupMany(a, t.io, tmp.dir, &keys, &results);
    try t.expectEqualDeep([2]?Id{ content.id, root.id }, results);

    const file = try tmp.dir.openFile(t.io, log, .{ .mode = .read_write });
    defer file.close(t.io);
    const first_end = try file.length(t.io);
    try insertIndexed(null, a, t.io, tmp.dir, &.{ content, update }, &.{});
    try index.lookupMany(a, t.io, tmp.dir, &keys, &results);
    try t.expectEqualDeep([2]?Id{ content.id, update.id }, results);
    try t.expectError(error.KeyConflict, insertIndexed(&index, a, t.io, tmp.dir, &.{ .{ .key = content.key, .id = root.id }, root }, &.{}));

    try file.setLength(t.io, try file.length(t.io) - 1);
    try index.lookupMany(a, t.io, tmp.dir, &keys, &results);
    try t.expectEqualDeep([2]?Id{ content.id, root.id }, results);
    try insertIndexed(&index, a, t.io, tmp.dir, &.{ content, update }, &.{});
    try index.lookupMany(a, t.io, tmp.dir, &keys, &results);
    try t.expectEqualDeep([2]?Id{ content.id, update.id }, results);

    // Change a payload byte in the first frame without changing the head.
    try file.writePositionalAll(t.io, &.{0}, first_end - 1);
    try t.expectError(error.CorruptLog, index.lookupMany(a, t.io, tmp.dir, &keys, &results));
    try t.expectEqualDeep([2]?Id{ null, null }, results);
    try t.expectError(error.CorruptLog, insertIndexed(&index, a, t.io, tmp.dir, &.{ content, root }, &.{}));
}
