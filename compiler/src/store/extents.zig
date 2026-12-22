// Immutable Zig extents bundle. Publish by replacement only.
// Seal covers count, sorted directory, padding and blocks.
const std = @import("std");
const store = @import("item_store.zig");
const Io = std.Io;
const A = std.mem.Allocator;
const Id = store.Hash;
const B = []const u8;
const magic = "BZEX01Z1";
const fs_caps = @import("fs_caps.zig");
const sameBytes = @import("os_fast.zig").sameBytes;
// Bundles can move between mounts. Only the common alignment is a wire invariant.
const min_alignment = 4096;
const Flags = packed struct(u64) { compressed: bool, reserved: u63 = 0 };
const Row = extern struct {
    id: Id,
    offset: u64,
    stored: u64,
    size: u64,
    flags: u64,
    fn less(_: void, l: Row, r: Row) bool {
        return std.mem.lessThan(u8, &l.id, &r.id);
    }
};
pub const Entry = struct { bytes: B, compress: bool = false };
const Single = struct { id: Id, staged: ?*Staged };
pub fn hash(bytes: B) Id {
    var id: Id = undefined;
    std.crypto.hash.Blake3.hash(bytes, &id, .{});
    return id;
}

/// Content-addressed publication: compute the entry ID once, and derive both
/// the path and the directory row from it. Never accept a caller-supplied ID.
pub fn stage(a: A, io: Io, dir: Io.Dir, entry: Entry, staged: ?*Staged) !Id {
    const id = hash(entry.bytes);
    try ensure(a, io, dir, entry, .{ .id = id, .staged = staged });
    return id;
}

/// An ID is available before its bytes are durable. Only a successful
/// finish permits a journal head to expose the binding.
pub const Pending = struct {
    id: Id = undefined,
    ready: Io.Event = .unset,
    writer: Io.Future(@typeInfo(@TypeOf(prepare)).@"fn".return_type.?) = undefined,

    pub fn start(self: *Pending, io: Io, dir: Io.Dir, bytes: B, staged: ?*Staged) void {
        self.* = .{};
        // The caller may need the ID before joining. A deferred async task
        // cannot promise progress while the caller waits for the event.
        self.writer = io.concurrent(prepare, .{ self, io, dir, bytes, staged }) catch
            .{ .any_future = null, .result = self.prepare(io, dir, bytes, staged) };
    }

    fn prepare(self: *Pending, io: Io, dir: Io.Dir, bytes: B, staged: ?*Staged) !void {
        const id = hash(bytes);
        self.id = id;
        self.ready.set(io);
        try ensure(std.heap.smp_allocator, io, dir, .{ .bytes = bytes }, .{ .id = id, .staged = staged });
    }

    pub fn contentId(self: *Pending, io: Io) Id {
        self.ready.waitUncancelable(io);
        return self.id;
    }

    pub fn finish(writes: []Pending, io: Io) !void {
        var failure: ?anyerror = null;
        for (writes) |*write_op| write_op.writer.await(io) catch |err| {
            if (failure == null) failure = err;
        };
        if (failure) |err| return err;
    }
};

fn ensure(a: A, io: Io, dir: Io.Dir, entry: Entry, single: Single) !void {
    const id = single.id;
    const path = std.fmt.bytesToHex(id, .lower);
    if (openChecked(a, io, dir, &path, single.staged)) |existing| {
        var extent = existing;
        defer extent.deinit();
        if (extent.lookup(id) != null) return;
    } else |err| switch (err) {
        error.FileNotFound, error.Corrupt => {},
        else => return err,
    }
    try publish(a, io, dir, &path, &.{entry}, single);
}

pub fn write(a: A, io: Io, dir: Io.Dir, path: B, entries: []const Entry) !void {
    try publish(a, io, dir, path, entries, null);
}

fn publish(a: A, io: Io, dir: Io.Dir, path: B, entries: []const Entry, single: ?Single) !void {
    var tmp = try dir.createFileAtomic(io, path, .{ .replace = true });
    defer tmp.deinit(io);
    // Probe the actual destination inode so a mount change cannot suppress sync.
    const strategy = fs_caps.strategyFor(fs_caps.probeHandle(tmp.file.handle));
    try writeWithStrategy(a, io, &tmp, entries, strategy, single);
}

fn writeWithStrategy(a: A, io: Io, tmp: *Io.File.Atomic, entries: []const Entry, strategy: fs_caps.FsStrategy, single: ?Single) !void {
    const page: usize = strategy.preferred_io_align;
    const rows = try a.alloc(Row, entries.len);
    defer a.free(rows);
    var buf: std.ArrayList(u8) = .empty;
    defer buf.deinit(a);
    const index = std.mem.sliceAsBytes(rows);
    try buf.resize(a, 48 + index.len);
    @memcpy(buf.items[0..8], magic);
    std.mem.writeInt(u64, buf.items[40..48], entries.len, .little);
    // A final raw block can be sealed and streamed directly from its owner.
    var tail: B = &.{};
    for (entries, rows, 0..) |e, *row, i| {
        const size = e.bytes.len;
        const start = buf.items.len;
        var stored: usize = 0;
        if (e.compress and !strategy.skip_userspace_compression and size >= 8 and size <= std.math.maxInt(u32)) {
            stored = compress(e.bytes, try buf.addManyAsSlice(a, size - 1)) orelse 0;
            buf.shrinkRetainingCapacity(start + stored);
        }
        const compressed = stored != 0;
        if (!compressed) {
            @memset(try buf.addManyAsSlice(a, -%start & (page - 1)), 0);
            if (i + 1 == entries.len) tail = e.bytes else try buf.appendSlice(a, e.bytes);
            stored = size;
        }
        row.* = .{ .id = if (single) |s| s.id else hash(e.bytes), .offset = buf.items.len + tail.len - stored, .stored = stored, .size = size, .flags = @bitCast(Flags{ .compressed = compressed }) };
    }
    std.mem.sortUnstable(Row, rows, {}, Row.less);
    for (rows, 0..) |row, i| if (i != 0 and !Row.less({}, rows[i - 1], row)) return error.DuplicateId;
    @memcpy(buf.items[48..][0..index.len], index);
    var seal = std.crypto.hash.Blake3.init(.{});
    seal.update(buf.items[40..]);
    seal.update(tail);
    seal.final(buf.items[8..40]);
    // A positional write beyond EOF in a fresh POSIX file reads back as
    // zero padding. Keep the sealed layout without writing whole empty pages.
    const sparse = @import("builtin").os.tag != .windows and entries.len == 1 and tail.len != 0 and page > min_alignment;
    var prefix: B = buf.items;
    if (single) |s| if (s.staged) |pending| {
        if (tail.len != 0 and buf.items.len + tail.len <= Staged.limit) {
            try pending.capture(buf.items, tail);
            if (!sparse) {
                prefix = pending.encoded.items;
                tail = &.{};
            }
        }
    };
    if (sparse) {
        try tmp.file.writePositionalAll(io, prefix[0 .. 48 + index.len], 0);
        try tmp.file.writePositionalAll(io, tail, prefix.len);
    } else {
        try tmp.file.writeStreamingAll(io, prefix);
        if (tail.len != 0) try tmp.file.writeStreamingAll(io, tail);
    }
    if (!strategy.skip_fsync) try tmp.file.sync(io);
    try tmp.replace(io);
}
pub const Extent = struct {
    mapping: []align(std.heap.page_size_min) const u8,
    rows: []const Row,
    values: []B,
    arena: std.heap.ArenaAllocator,
    pub fn deinit(self: *Extent) void {
        store.releaseMapping(self.mapping);
        self.arena.deinit();
        self.* = undefined;
    }
    /// Borrowed until deinit. Verification is paid once at open.
    pub fn lookup(self: *const Extent, id: Id) ?B {
        return lookupRows(self.rows, self.values, id);
    }
};

fn lookupRows(rows: []const Row, values: []const B, id: Id) ?B {
    var lo: usize = 0;
    var hi = rows.len;
    while (lo < hi) {
        const mid = lo + (hi - lo) / 2;
        switch (std.mem.order(u8, &rows[mid].id, &id)) {
            .eq => return values[mid],
            .lt => lo = mid + 1,
            .gt => hi = mid,
        }
    }
    return null;
}

// One sealed, uncompressed function-record extent per session. A staged
// write is not a cache hit: the journal must select it and the entire
// current file (including header, padding and EOF) must still match.
pub const Staged = struct {
    const limit = 1024 * 1024;
    const allocator = std.heap.smp_allocator;
    encoded: std.ArrayList(u8) = .empty,
    offset: usize = 0,

    pub fn deinit(self: *Staged) void {
        self.encoded.deinit(allocator);
        self.* = .{};
    }

    fn capture(self: *Staged, header: B, tail: B) !void {
        try self.encoded.resize(allocator, header.len + tail.len);
        @memcpy(self.encoded.items[0..header.len], header);
        @memcpy(self.encoded.items[header.len..], tail);
        self.offset = header.len;
    }
};

pub fn open(a: A, io: Io, dir: Io.Dir, path: B) !Extent {
    return openChecked(a, io, dir, path, null);
}

pub fn openChecked(a: A, io: Io, dir: Io.Dir, path: B, staged: ?*const Staged) !Extent {
    const b = try map(io, dir, path);
    errdefer store.releaseMapping(b);
    var arena = std.heap.ArenaAllocator.init(a);
    errdefer arena.deinit();
    if (staged) |prior| {
        if (sameBytes(prior.encoded.items, b)) {
            // The mapping, not the mutable session buffer, owns the borrow.
            const rows = std.mem.bytesAsSlice(Row, b[48..][0..@sizeOf(Row)]);
            const values = try arena.allocator().alloc(B, 1);
            values[0] = b[prior.offset..];
            return .{ .mapping = b, .arena = arena, .rows = rows, .values = values };
        }
    }
    const view = try decode(arena.allocator(), b);
    return .{ .mapping = b, .arena = arena, .rows = view.rows, .values = view.values };
}

fn map(io: Io, dir: Io.Dir, path: B) ![]align(std.heap.page_size_min) const u8 {
    const file = try dir.openFile(io, path, .{});
    defer file.close(io);
    const len = try file.length(io);
    if (len < 48) {
        @branchHint(.unlikely);
        return error.Corrupt;
    }
    return store.mapReadOnly(file, io, len);
}

fn decode(a: A, b: []align(@alignOf(Row)) const u8) !struct { rows: []const Row, values: []B } {
    const len = b.len;
    if (!std.mem.eql(u8, b[0..8], magic) or !std.mem.eql(u8, b[8..40], &hash(b[40..]))) return error.Corrupt;
    const count = std.mem.readInt(u64, b[40..48], .little);
    if (count > (len - 48) / @sizeOf(Row)) return error.Corrupt;
    const end = 48 + count * @sizeOf(Row);
    const rows = std.mem.bytesAsSlice(Row, b[48..end]);
    const values = try a.alloc(B, count);
    for (rows, values, 0..) |row, *value, i| {
        const flags: Flags = @bitCast(row.flags);
        if (flags.reserved != 0 or (i > 0 and !Row.less({}, rows[i - 1], row)) or row.offset < end or row.offset > len or row.stored > len - row.offset) return error.Corrupt;
        const block = b[row.offset..][0..row.stored];
        if (flags.compressed) {
            if (row.size > std.math.maxInt(u32) or row.size <= row.stored or row.size / 256 > row.stored) return error.Corrupt;
            const out = try a.alloc(u8, row.size);
            try decompress(block, out);
            value.* = out;
        } else {
            if (row.offset % min_alignment != 0 or row.size != row.stored) return error.Corrupt;
            value.* = block;
        }
        if (!std.mem.eql(u8, &row.id, &hash(value.*))) return error.Corrupt;
    }
    return .{ .rows = rows, .values = values };
}

/// Keep one discovery extent per watch session. An mmap is not a byte
/// witness: an in-place edit could change both sides of a comparison.
pub const Witness = struct {
    arena: std.heap.ArenaAllocator = .init(std.heap.page_allocator),
    entry: ?struct { id: Id, encoded: B, bytes: B } = null,

    pub fn deinit(self: *Witness) void {
        self.arena.deinit();
        self.* = .{};
    }

    pub fn read(self: *Witness, io: Io, dir: Io.Dir, id: Id) !B {
        const b = try map(io, dir, &std.fmt.bytesToHex(id, .lower));
        defer store.releaseMapping(b);
        if (self.entry) |old| {
            if (std.mem.eql(u8, &old.id, &id) and sameBytes(old.encoded, b)) return old.bytes;
        }
        self.deinit();
        errdefer self.deinit();
        const a = self.arena.allocator();
        const copy = try a.alignedAlloc(u8, .of(Row), b.len);
        @memcpy(copy, b);
        const view = try decode(a, copy);
        const bytes = lookupRows(view.rows, view.values, id) orelse return error.WrongShard;
        self.entry = .{ .id = id, .encoded = copy, .bytes = bytes };
        return bytes;
    }

    /// A concurrent eviction or damaged extent still needs publication.
    pub fn existing(self: *const Witness, io: Io, dir: Io.Dir, bytes: B) !?Id {
        const old = self.entry orelse return null;
        if (!sameBytes(bytes, old.bytes)) return null;
        const b = map(io, dir, &std.fmt.bytesToHex(old.id, .lower)) catch |err| switch (err) {
            error.FileNotFound, error.Corrupt => return null,
            else => return err,
        };
        defer store.releaseMapping(b);
        return if (sameBytes(old.encoded, b)) old.id else null;
    }
};

test "store extents check every staged byte and keep earlier readers independent" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var staged = Staged{};
    defer staged.deinit();
    const first = Entry{ .bytes = "first generation" };
    const id = try stage(t.allocator, t.io, tmp.dir, first, &staged);
    const path = std.fmt.bytesToHex(id, .lower);
    {
        var old = try openChecked(t.allocator, t.io, tmp.dir, &path, &staged);
        defer old.deinit();
        _ = try stage(t.allocator, t.io, tmp.dir, .{ .bytes = "other generation" }, &staged);
        try t.expectEqualStrings(first.bytes, old.lookup(id).?);
    }
    try tmp.dir.deleteFile(t.io, &path);
    try t.expectError(error.FileNotFound, openChecked(t.allocator, t.io, tmp.dir, &path, &staged));
    _ = try stage(t.allocator, t.io, tmp.dir, first, &staged);
    const copy = try t.allocator.dupe(u8, staged.encoded.items);
    defer t.allocator.free(copy);
    for ([_]usize{ 8, 48, 200, copy.len - 1 }) |offset| {
        copy[offset] ^= 1;
        try tmp.dir.writeFile(t.io, .{ .sub_path = &path, .data = copy });
        try t.expectError(error.Corrupt, openChecked(t.allocator, t.io, tmp.dir, &path, &staged));
        copy[offset] ^= 1;
    }
    // A valid outer seal cannot authorize a payload with the old row ID.
    copy[copy.len - 1] ^= 1;
    copy[8..40].* = hash(copy[40..]);
    try tmp.dir.writeFile(t.io, .{ .sub_path = &path, .data = copy });
    try t.expectError(error.Corrupt, openChecked(t.allocator, t.io, tmp.dir, &path, &staged));
    _ = try stage(t.allocator, t.io, tmp.dir, first, &staged);
    var repaired = try open(t.allocator, t.io, tmp.dir, &path);
    defer repaired.deinit();
    try t.expectEqualStrings(first.bytes, repaired.lookup(id).?);
}

test "store extents witness rejects replaced, corrupted and evicted discovery data" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const data: [8192]u8 = @splat('x');
    const entry = Entry{ .bytes = &data, .compress = true };
    const id = try stage(t.allocator, t.io, tmp.dir, entry, null);
    const path = std.fmt.bytesToHex(id, .lower);
    var witness = Witness{};
    defer witness.deinit();
    try t.expectEqualSlices(u8, entry.bytes, try witness.read(t.io, tmp.dir, id));
    try t.expectEqual(id, (try witness.existing(t.io, tmp.dir, entry.bytes)).?);
    try t.expectEqual(null, try witness.existing(t.io, tmp.dir, "changed"));
    {
        const f = try tmp.dir.openFile(t.io, &path, .{ .mode = .read_write });
        defer f.close(t.io);
        try f.writePositionalAll(t.io, "!", 0);
    }
    try t.expectEqual(null, try witness.existing(t.io, tmp.dir, entry.bytes));
    try t.expectError(error.Corrupt, witness.read(t.io, tmp.dir, id));
    _ = try stage(t.allocator, t.io, tmp.dir, entry, null);
    _ = try witness.read(t.io, tmp.dir, id);
    try write(t.allocator, t.io, tmp.dir, &path, &.{.{ .bytes = "other" }});
    try t.expectError(error.WrongShard, witness.read(t.io, tmp.dir, id));
    _ = try stage(t.allocator, t.io, tmp.dir, entry, null);
    _ = try witness.read(t.io, tmp.dir, id);
    try tmp.dir.deleteFile(t.io, &path);
    try t.expectEqual(null, try witness.existing(t.io, tmp.dir, entry.bytes));
    try t.expectError(error.FileNotFound, witness.read(t.io, tmp.dir, id));
}

test "store extents retain mount alignment and tmpfs bypasses compression" {
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const body: [1200]u8 = @splat(42);
    for ([_]fs_caps.FsKind{ .ext4, .apfs, .refs, .btrfs, .zfs, .tmpfs }) |kind| {
        const strategy = fs_caps.strategyFor(kind);
        var file = try tmp.dir.createFileAtomic(t.io, "pack", .{ .replace = true });
        defer file.deinit(t.io);
        try writeWithStrategy(t.allocator, t.io, &file, &.{.{ .bytes = &body, .compress = kind == .tmpfs }}, strategy, null);
        var pack = try open(t.allocator, t.io, tmp.dir, "pack");
        defer pack.deinit();
        try t.expectEqual(@as(u64, strategy.preferred_io_align), pack.rows[0].offset);
        try t.expectEqual(0, pack.rows[0].flags);
        try t.expectEqualStrings(&body, pack.values[0]);
    }
}

// LZ4 token: literal count in high nibble, match count minus four in low.
// A saturated nibble is extended by a run of 255 bytes and one remainder.
fn putLength(dst: []u8, pos: *usize, len: usize) bool {
    if (len < 15) return true;
    const extra = len - 15;
    const n = extra / 255;
    if (dst.len - pos.* <= n) return false;
    @memset(dst[pos.*..][0..n], 255);
    dst[pos.* + n] = @intCast(extra % 255);
    pos.* += n + 1;
    return true;
}

fn emitLiterals(dst: []u8, pos: *usize, literals: []const u8, match: usize) bool {
    if (pos.* == dst.len) return false;
    dst[pos.*] = @intCast(@as(u8, @min(literals.len, 15)) * 16 + @min(match, 15));
    pos.* += 1;
    if (!putLength(dst, pos, literals.len) or literals.len > dst.len - pos.*) return false;
    @memcpy(dst[pos.*..][0..literals.len], literals);
    pos.* += literals.len;
    return true;
}

fn bucketAt(src: B, i: usize) usize {
    return (std.mem.readInt(u64, src[i..][0..8], .little) *% 889523592379 << 24) >> 50;
}
/// Independent block, no dictionary. Provide n + n/255 + 16 bytes for worst case.
pub fn compress(src: []const u8, dst: []u8) ?usize {
    var table: [16384]u16 = @splat(0);
    var anchor: usize = 0;
    var i: usize = 1;
    var pos: usize = 0;
    while (i <= src.len -| 12) {
        const word = std.mem.readInt(u32, src[i..][0..4], .little);
        const bucket = bucketAt(src, i);
        const distance = @as(u16, @truncate(i)) -% table[bucket];
        table[bucket] = @truncate(i);
        if (distance == 0 or std.mem.readInt(u32, src[i - distance ..][0..4], .little) != word) {
            i += 1 + ((i - anchor) >> 6);
            continue;
        }
        var start = i;
        while (start > anchor and start > distance and src[start - 1] == src[start - distance - 1]) start -= 1;
        i += 4;
        const end = src.len - 5;
        while (end - i >= 8) : (i += 8) {
            const diff = std.mem.readInt(u64, src[i..][0..8], .little) ^ std.mem.readInt(u64, src[i - distance ..][0..8], .little);
            if (diff != 0) {
                i += @ctz(diff) / 8;
                break;
            }
        }
        while (i < end and src[i] == src[i - distance]) i += 1;
        const match = i - start - 4;
        if (!emitLiterals(dst, &pos, src[anchor..start], match) or dst.len - pos < 2) return null;
        std.mem.writeInt(u16, dst[pos..][0..2], @intCast(distance), .little);
        pos += 2;
        if (!putLength(dst, &pos, match)) return null;
        anchor = i;
    }
    if (!emitLiterals(dst, &pos, src[anchor..], 0)) return null;
    return pos;
}

fn getLength(src: []const u8, pos: *usize, nibble: u8) !usize {
    var len: usize = nibble;
    if (len == 15) while (true) {
        if (pos.* == src.len) return error.Corrupt;
        const b = src[pos.*];
        pos.* += 1;
        len = std.math.add(usize, len, b) catch return error.Corrupt;
        if (b != 255) break;
    };
    return len;
}

pub fn decompress(src: []const u8, dst: []u8) !void {
    var pos: usize = 0;
    var out: usize = 0;
    while (pos < src.len) {
        const token = src[pos];
        pos += 1;
        const n = try getLength(src, &pos, token >> 4);
        if (n > src.len - pos or n > dst.len - out) return error.Corrupt;
        @memcpy(dst[out..][0..n], src[pos..][0..n]);
        pos += n;
        out += n;
        if (pos == src.len and out == dst.len and token & 15 == 0) return;
        if (src.len - pos < 2) return error.Corrupt;
        const offset = std.mem.readInt(u16, src[pos..][0..2], .little);
        pos += 2;
        if (offset == 0 or offset > out) return error.Corrupt;
        const extra = try getLength(src, &pos, token & 15);
        if (dst.len - out < 4 or extra > dst.len - out - 4) return error.Corrupt;
        // Double the initialized pattern each pass, keeping memcpy disjoint.
        const base = out - offset;
        const end = out + 4 + extra;
        while (out < end) {
            const chunk = @min(out - base, end - out);
            @memcpy(dst[out..][0..chunk], dst[base..][0..chunk]);
            out += chunk;
        }
    }
    return error.Corrupt;
}
