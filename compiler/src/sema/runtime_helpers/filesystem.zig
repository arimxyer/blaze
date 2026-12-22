const std = @import("common.zig").std;
const linux = std.os.linux;
const FileAbi = @import("io.zig").FileAbi;
const copyCPath = @import("io.zig").copyCPath;
const typeck = @import("common.zig").typeck;
const Allocator = @import("common.zig").Allocator;
const ssa = @import("common.zig").ssa;
const FnId = @import("common.zig").FnId;
const SsaBuilder = @import("common.zig").SsaBuilder;
const DARWIN_SYS_OPEN = @import("common.zig").DARWIN_SYS_OPEN;
const DARWIN_SYS_CLOSE = @import("common.zig").DARWIN_SYS_CLOSE;
const DARWIN_SYS_STAT64 = @import("common.zig").DARWIN_SYS_STAT64;
const DARWIN_SYS_FSTAT64 = @import("common.zig").DARWIN_SYS_FSTAT64;
const DARWIN_SYS_LSTAT64 = @import("common.zig").DARWIN_SYS_LSTAT64;
const DARWIN_SYS_FCNTL = @import("common.zig").DARWIN_SYS_FCNTL;
const DARWIN_SYS_GETDIRENTRIES64 = @import("common.zig").DARWIN_SYS_GETDIRENTRIES64;
const ValueId = @import("common.zig").ValueId;
const enter = @import("common.zig").enter;
const ioErr = @import("io.zig").ioErr;
const finishIo = @import("io.zig").finishIo;

/// Byte offsets within Metadata, after mode and size.
pub const MetadataTime = enum(u32) { accessed = 16, modified = 32, created = 48 };

const MetadataField = typeck.MetadataField;
pub const MetadataSource = enum { path, link, fd };

pub fn emitFsMetadata(gpa: Allocator, comptime source: MetadataSource, abi: FileAbi) !ssa.Function {
    var b = try switch (source) {
        .fd => SsaBuilder.init(gpa, "__blaze_file_metadata", &.{ .ptr, .u64 }, .void),
        .path, .link => SsaBuilder.init(gpa, if (source == .path) "__blaze_fs_metadata" else "__blaze_fs_symlink_metadata", &.{ .ptr, .ptr, .u64 }, .void),
    };
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const input = try b.param(1);
    const zero = try b.constU64(0);
    const arg = if (source == .fd) input else try copyCPath(&b, out, input, try b.param(2), abi);
    const stat = try b.stackAlloc(if (abi == .linux_x86_64) @sizeOf(linux.Statx) else 144, 8);
    const rc = switch (abi) {
        .linux_x86_64 => try statx(&b, source, arg, stat),
        .darwin => try b.syscall(switch (source) {
            .path => DARWIN_SYS_STAT64,
            .link => DARWIN_SYS_LSTAT64,
            .fd => DARWIN_SYS_FSTAT64,
        }, &.{ arg, stat }),
    };
    const fail = try b.createBlock();
    const ok = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, rc, zero), fail, ok);
    try enter(&b, fail);
    try ioErr(&b, out, try b.sub(zero, rc));
    try enter(&b, ok);
    try b.store64(out, zero, 0);
    switch (abi) {
        .linux_x86_64 => try storeStatx(&b, out, stat),
        .darwin => try storeDarwinStat(&b, out, stat),
    }
    try b.ret(null);
    return b.finish();
}

fn statx(b: *SsaBuilder, comptime source: MetadataSource, arg: ValueId, stat: ValueId) !ValueId {
    // AT_EMPTY_PATH uses the descriptor itself, including for an unlinked file.
    const dir = if (source == .fd) arg else try b.constU64(@bitCast(@as(i64, linux.AT.FDCWD)));
    const path = if (source == .fd) blk: {
        const empty = try b.stackAlloc(1, 1);
        try b.store8(empty, try b.constU64(0), 0);
        break :blk empty;
    } else arg;
    const flags = try b.constU64(switch (source) {
        .path => 0,
        .link => linux.AT.SYMLINK_NOFOLLOW,
        .fd => linux.AT.EMPTY_PATH,
    });
    var mask = linux.STATX.BASIC_STATS;
    mask.BTIME = true;
    return b.syscall(@backingInt(linux.syscalls.X64.statx), &.{ dir, path, flags, try b.constU64(@as(u32, @bitCast(mask))), stat });
}

fn storeStatx(b: *SsaBuilder, out: ValueId, stat: ValueId) !void {
    const mode = try b.bitAnd(try b.load32(stat, @offsetOf(linux.Statx, "mode")), try b.constU64(0xffff));
    try b.store64(out, mode, 8 + @backingInt(MetadataField.mode));
    inline for ([_]MetadataField{ .size, .ino, .blocks, .ctime }) |field|
        try b.store64(out, try b.load64(stat, @offsetOf(linux.Statx, @tagName(field))), 8 + @backingInt(field));
    inline for ([_]MetadataField{ .nlink, .uid, .gid, .blksize }) |field|
        try b.store64(out, try b.load32(stat, @offsetOf(linux.Statx, @tagName(field))), 8 + @backingInt(field));
    // Linux dev_t interleaves the 12-bit major and the low 8 bits of the minor.
    inline for ([_]MetadataField{ .dev, .rdev }) |field| {
        const major = try b.load32(stat, @offsetOf(linux.Statx, @tagName(field) ++ "_major"));
        const minor = try b.load32(stat, @offsetOf(linux.Statx, @tagName(field) ++ "_minor"));
        const lo = try b.bitAnd(minor, try b.constU64(0xff));
        const hi = try b.shl(try b.sub(minor, lo), try b.constU64(12));
        const dev = try b.bitOr(try b.shl(major, try b.constU64(8)), try b.bitOr(lo, hi));
        try b.store64(out, dev, 8 + @backingInt(field));
    }
    inline for (.{ MetadataTime.accessed, MetadataTime.modified, MetadataTime.created }, .{ "atime", "mtime", "btime" }) |field, name| {
        const src = @offsetOf(linux.Statx, name);
        const dst = 8 + @backingInt(field);
        const ns = try b.load32(stat, src + @offsetOf(linux.statx_timestamp, "nsec"));
        const nsec = if (field == .created) blk: {
            // Reserve -1 ns for filesystems without STATX_BTIME.
            const mask = try b.load32(stat, @offsetOf(linux.Statx, "mask"));
            const birth = try b.bitAnd(mask, try b.constU64(@as(u32, @bitCast(linux.STATX{ .BTIME = true }))));
            const missing = try b.cmp(.cmp_eq, birth, try b.constU64(0));
            break :blk try b.select(.u64, missing, try b.constU64(std.math.maxInt(u64)), ns);
        } else ns;
        try b.store64(out, try b.load64(stat, src), dst);
        try b.store64(out, nsec, dst + 8);
    }
}

fn storeDarwinStat(b: *SsaBuilder, out: ValueId, stat: ValueId) !void {
    const mode_links = try b.load32(stat, 4);
    const mode = try b.bitAnd(mode_links, try b.constU64(0xFFFF));
    const size = try b.load64(stat, 96);
    try b.store64(out, mode, 8);
    try b.store64(out, size, 16);
    // Darwin stat64 starts with signed dev_t, mode_t, nlink_t, then ino64_t.
    const shift = try b.constU64(32);
    const dev = try b.asr(try b.shl(try b.load32(stat, 0), shift), shift);
    try b.store64(out, dev, 8 + @backingInt(MetadataField.dev));
    try b.store64(out, try b.load64(stat, 8), 8 + @backingInt(MetadataField.ino));
    try b.store64(out, try b.lsr(mode_links, try b.constU64(16)), 8 + @backingInt(MetadataField.nlink));
    try b.store64(out, try b.load32(stat, 16), 8 + @backingInt(MetadataField.uid));
    try b.store64(out, try b.load32(stat, 20), 8 + @backingInt(MetadataField.gid));
    // Darwin dev_t and blksize_t are signed 32-bit values.
    inline for (.{ MetadataField.rdev, MetadataField.blksize }, .{ 24, 112 }) |field, src| {
        const value = try b.asr(try b.shl(try b.load32(stat, src), shift), shift);
        try b.store64(out, value, 8 + @backingInt(field));
    }
    try b.store64(out, try b.load64(stat, 64), 8 + @backingInt(MetadataField.ctime));
    try b.store64(out, try b.load64(stat, 104), 8 + @backingInt(MetadataField.blocks));
    // Darwin stat64: skip st_ctimespec (status change) before st_birthtimespec.
    inline for (.{ MetadataTime.accessed, MetadataTime.modified, MetadataTime.created }, .{ 32, 48, 80 }) |field, src| {
        const dst = 8 + @backingInt(field); // Result tag
        try b.store64(out, try b.load64(stat, src), dst);
        try b.store64(out, try b.load64(stat, src + 8), dst + 8);
    }
}

/// Resolve through the Darwin vnode, then copy its absolute path into an owned PathBuf.
pub fn emitFsCanonicalize(gpa: Allocator, extend: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fs_canonicalize", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const zero = try b.constU64(0);
    const cpath = try copyCPath(&b, out, try b.param(1), try b.param(2), .darwin);
    // O_EVTONLY avoids opening the object for data reads.
    const fd = try b.syscall(DARWIN_SYS_OPEN, &.{ cpath, try b.constU64(0x8000), zero });
    const failed = try b.createBlock();
    const opened = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, fd, zero), failed, opened);
    try enter(&b, failed);
    try ioErr(&b, out, try b.sub(zero, fd));
    try enter(&b, opened);
    // F_GETPATH writes a NUL-terminated path of at most MAXPATHLEN bytes.
    const rc = try b.syscall(DARWIN_SYS_FCNTL, &.{ fd, try b.constU64(50), cpath });
    const closed = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    const status = try b.select(.u64, try b.cmp(.cmp_lt, rc, zero), rc, closed);
    const err = try b.createBlock();
    const ok = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, status, zero), err, ok);
    try enter(&b, err);
    try ioErr(&b, out, try b.sub(zero, status));
    try enter(&b, ok);
    const limit = try b.constU64(1024);
    const len = try b.memchr(cpath, zero, limit);
    const copy = try b.createBlock();
    const truncated = try b.createBlock();
    try b.branch(try b.cmp(.cmp_ult, len, limit), copy, truncated);
    try enter(&b, truncated);
    try ioErr(&b, out, try b.constU64(63)); // ENAMETOOLONG
    try enter(&b, copy);
    const vec = try b.gep(out, try b.constU64(8), 1);
    inline for (.{ 0, 8, 16 }) |off| try b.store64(vec, zero, off);
    _ = try b.call(extend, .void, &.{ vec, cpath, len });
    try finishIo(&b, out, null);
    return b.finish();
}

/// `fn __blaze_fs_read_dir(sret: *mut Result<ReadDir, u64>, path_ptr: *const u8, path_len: usize)`
/// Opens directory via Darwin `SYS_open(O_RDONLY | O_DIRECTORY)`, reads all entries via
/// `SYS_getdirentries64` (344), skips `.` and `..`, builds `DirEntry` records (48 bytes each:
/// `{ path_ptr @ 0, path_len @ 8, path_cap @ 16, name_off @ 24, d_type @ 32, d_ino @ 40 }`), and closes `fd`.
pub fn emitFsReadDir(gpa: Allocator, vec_reserve_elem_fn: FnId, vec_reserve_fn: FnId) !ssa.Function {
    var b = try SsaBuilder.init(gpa, "__blaze_fs_read_dir", &.{ .ptr, .ptr, .u64 }, .void);
    defer b.deinit();
    try enter(&b, try b.createBlock());
    const out = try b.param(0);
    const dir_ptr = try b.param(1);
    const dir_len = try b.param(2);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const cpath = try copyCPath(&b, out, dir_ptr, dir_len, .darwin);

    // O_RDONLY | O_DIRECTORY = 0x100000 on Darwin.
    const fd = try b.syscall(DARWIN_SYS_OPEN, &.{ cpath, try b.constU64(0x100000), zero });
    const open_fail = try b.createBlock();
    const open_ok = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, fd, zero), open_fail, open_ok);
    try enter(&b, open_fail);
    try ioErr(&b, out, try b.sub(zero, fd));

    try enter(&b, open_ok);
    // ReadDir at `out + 8`: { ptr @ 0, len @ 8, cap @ 16, idx @ 24 }.
    const rd = try b.gep(out, try b.constU64(8), 1);
    inline for (.{ 0, 8, 16, 24 }) |off| try b.store64(rd, zero, off);

    // Strip trailing `/` from dir_len if len > 1 so joined paths never double-slash.
    const has_slash_blk = try b.createBlock();
    const no_slash_blk = try b.createBlock();
    const prep_loop = try b.createBlock();
    const gt1 = try b.cmp(.cmp_ult, one, dir_len);
    try b.branch(gt1, has_slash_blk, no_slash_blk);
    try enter(&b, has_slash_blk);
    const last_b = try b.load8(try b.gep(dir_ptr, try b.sub(dir_len, one), 1), 0);
    const trim_len = try b.select(.u64, try b.cmp(.cmp_eq, last_b, try b.constU64('/')), try b.sub(dir_len, one), dir_len);
    try b.writeVar(5, has_slash_blk, trim_len);
    try b.jump(prep_loop);
    try enter(&b, no_slash_blk);
    try b.writeVar(5, no_slash_blk, dir_len);
    try b.jump(prep_loop);

    try enter(&b, prep_loop);
    const clean_dir_len = try b.readVar(5, prep_loop);
    const buf = try b.stackAlloc(16384, 8);
    const basep = try b.stackAlloc(8, 8);
    try b.store64(basep, zero, 0);

    const read_hdr = try b.createBlock();
    const read_fail = try b.createBlock();
    const read_done = try b.createBlock();
    const parse_hdr = try b.createBlock();
    const parse_entry = try b.createBlock();
    const check_dot = try b.createBlock();
    const check_dotdot = try b.createBlock();
    const keep_entry = try b.createBlock();
    const copy_dir_hdr = try b.createBlock();
    const copy_dir_body = try b.createBlock();
    const write_sep = try b.createBlock();
    const copy_name_hdr = try b.createBlock();
    const copy_name_body = try b.createBlock();
    const commit_entry = try b.createBlock();
    const next_entry = try b.createBlock();

    try b.jump(read_hdr);
    b.switchToBlock(read_hdr);
    const nread = try b.syscall(DARWIN_SYS_GETDIRENTRIES64, &.{ fd, buf, try b.constU64(16384), basep });
    const neg = try b.cmp(.cmp_lt, nread, zero);
    const check_eof = try b.createBlock();
    try b.branch(neg, read_fail, check_eof);

    try enter(&b, read_fail);
    _ = try b.syscall(DARWIN_SYS_CLOSE, &.{fd});
    try ioErr(&b, out, try b.sub(zero, nread));

    try enter(&b, check_eof);
    try b.writeVar(1, check_eof, zero); // off = 0
    try b.branch(try b.cmp(.cmp_eq, nread, zero), read_done, parse_hdr);

    b.switchToBlock(parse_hdr);
    const off = try b.readVar(1, parse_hdr);
    try b.branch(try b.cmp(.cmp_ult, off, nread), parse_entry, read_hdr);

    try enter(&b, parse_entry);
    const ent = try b.gep(buf, off, 1);
    const reclen_lo = try b.load8(ent, 16);
    const reclen_hi = try b.load8(ent, 17);
    const reclen = try b.bitOr(reclen_lo, try b.shl(reclen_hi, try b.constU64(8)));
    const namlen_lo = try b.load8(ent, 18);
    const namlen_hi = try b.load8(ent, 19);
    const namlen = try b.bitOr(namlen_lo, try b.shl(namlen_hi, try b.constU64(8)));
    const dtype = try b.load8(ent, 20);
    const name_ptr = try b.gep(ent, try b.constU64(21), 1);
    // Stop on zero reclen to prevent infinite loop.
    try b.branch(try b.cmp(.cmp_eq, reclen, zero), read_hdr, check_dot);

    // Skip "." and ".."
    try enter(&b, check_dot);
    const b0 = try b.load8(name_ptr, 0);
    const is_dot = try b.bitAnd(try b.cmp(.cmp_eq, namlen, one), try b.cmp(.cmp_eq, b0, try b.constU64('.')));
    try b.branch(is_dot, next_entry, check_dotdot);

    try enter(&b, check_dotdot);
    const b1 = try b.load8(name_ptr, 1);
    const is_dotdot = try b.bitAnd(
        try b.cmp(.cmp_eq, namlen, try b.constU64(2)),
        try b.bitAnd(try b.cmp(.cmp_eq, b0, try b.constU64('.')), try b.cmp(.cmp_eq, b1, try b.constU64('.'))),
    );
    try b.branch(is_dotdot, next_entry, keep_entry);

    try enter(&b, keep_entry);
    // Reserve 1 DirEntry slot in `rd`.
    _ = try b.call(vec_reserve_elem_fn, .void, &.{ rd, try b.constU64(typeck.dir_entry_size), one });
    const rd_ptr = try b.load64(rd, 0);
    const rd_len = try b.load64(rd, 8);
    const slot = try b.gep(rd_ptr, rd_len, typeck.dir_entry_size);
    inline for (.{ 0, 8, 16, 24, 32 }) |soff| try b.store64(slot, zero, soff);
    // Compute full path length: clean_dir_len + 1 ('/') + namlen (or just namlen if clean_dir_len == 0)
    const add_sep = try b.cmp(.cmp_ne, clean_dir_len, zero);
    const sep_bytes = try b.select(.u64, add_sep, one, zero);
    const name_off = try b.add(clean_dir_len, sep_bytes);
    const total_len = try b.add(name_off, namlen);
    _ = try b.call(vec_reserve_fn, .void, &.{ slot, total_len });
    const dst_buf = try b.load64(slot, 0);
    try b.writeVar(2, keep_entry, zero);
    try b.jump(copy_dir_hdr);

    b.switchToBlock(copy_dir_hdr);
    const di = try b.readVar(2, copy_dir_hdr);
    try b.branch(try b.cmp(.cmp_ult, di, clean_dir_len), copy_dir_body, write_sep);

    try enter(&b, copy_dir_body);
    try b.store8(try b.gep(dst_buf, di, 1), try b.load8(try b.gep(dir_ptr, di, 1), 0), 0);
    try b.writeVar(2, copy_dir_body, try b.add(di, one));
    try b.jump(copy_dir_hdr);
    try b.sealBlock(copy_dir_hdr);

    try enter(&b, write_sep);
    const put_sep = try b.createBlock();
    const after_sep = try b.createBlock();
    try b.branch(add_sep, put_sep, after_sep);
    try enter(&b, put_sep);
    try b.store8(try b.gep(dst_buf, clean_dir_len, 1), try b.constU64('/'), 0);
    try b.jump(after_sep);
    try enter(&b, after_sep);
    try b.writeVar(3, after_sep, zero);
    try b.jump(copy_name_hdr);

    b.switchToBlock(copy_name_hdr);
    const ni = try b.readVar(3, copy_name_hdr);
    try b.branch(try b.cmp(.cmp_ult, ni, namlen), copy_name_body, commit_entry);

    try enter(&b, copy_name_body);
    try b.store8(try b.gep(dst_buf, try b.add(name_off, ni), 1), try b.load8(try b.gep(name_ptr, ni, 1), 0), 0);
    try b.writeVar(3, copy_name_body, try b.add(ni, one));
    try b.jump(copy_name_hdr);
    try b.sealBlock(copy_name_hdr);

    try enter(&b, commit_entry);
    try b.store64(slot, total_len, 8);
    try b.store64(slot, name_off, 24);
    try b.store64(slot, dtype, 32);
    try b.store64(slot, try b.load64(ent, 0), 40);
    try b.store64(rd, try b.add(rd_len, one), 8);
    try b.jump(next_entry);

    try enter(&b, next_entry);
    try b.writeVar(1, next_entry, try b.add(off, reclen));
    try b.jump(parse_hdr);
    try b.sealBlock(parse_hdr);
    try b.sealBlock(read_hdr);

    try enter(&b, read_done);
    try finishIo(&b, out, fd);
    return b.finish();
}
