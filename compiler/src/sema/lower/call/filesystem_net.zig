const emitCall = @import("abi.zig").emitCall;
const root = @import("../../lower.zig");
const std = root.std;
const typeck = root.typeck;
const NodeIndex = root.NodeIndex;
const TypeId = root.TypeId;
const ValueId = root.ValueId;
const Val = root.Val;
const FnLowerer = root.FnLowerer;

fn removeDarwinDirAll(self: *FnLowerer, buf: ValueId) !ValueId {
    const b = &self.b;
    const zero = try b.constU64(0);
    const rc = self.allocVarId();
    const classify = try b.createBlock();
    const remove = try b.createBlock();
    const failed = try b.createBlock();
    const done = try b.createBlock();
    const stat = try self.emitEntryAlloca(144, 8);
    const status = try b.syscall(340, &.{ buf, stat }); // Darwin lstat64
    try b.writeVar(rc, b.current_block, status);
    try b.branch(try b.cmp(.cmp_lt, status, zero), done, classify);

    // removefile also accepts regular files. Only recurse on directories and
    // remove a root symlink itself without visiting its target.
    b.switchToBlock(classify);
    try b.sealBlock(classify);
    const mode = try b.bitAnd(try b.load32(stat, 4), try b.constU64(0xf000));
    const directory = try b.cmp(.cmp_eq, mode, try b.constU64(0x4000));
    const link = try b.cmp(.cmp_eq, mode, try b.constU64(0xa000));
    try b.writeVar(rc, classify, try b.sub(zero, try b.constU64(20))); // ENOTDIR
    try b.branch(try b.bitOr(directory, link), remove, done);
    b.switchToBlock(remove);
    try b.sealBlock(remove);
    const flags = try b.select(.u64, directory, try b.constU64(1), zero); // REMOVEFILE_RECURSIVE
    const sym = try self.out.module.internExternSym(self.gpa, "removefile");
    const result = try emitCall(b, .{ .indirect = try b.externAddr(sym) }, .u64, &.{ buf, zero, flags });
    try b.writeVar(rc, remove, zero);
    try b.branch(try b.cmp(.cmp_ne, try self.maskToWidth(result, typeck.TY_I32), zero), failed, done);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    const errno = try self.out.module.internExternSym(self.gpa, "__error");
    const ptr = try emitCall(b, .{ .indirect = try b.externAddr(errno) }, .ptr, &.{});
    try b.writeVar(rc, failed, try b.sub(zero, try b.load32(ptr, 0)));
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.readVar(rc, done);
}

pub fn removeDirAll(self: *FnLowerer, path: Val) !Val {
    const b = &self.b;
    const abi = root.runtime_helpers.FileAbi.forTarget(&self.ast().cfg_env);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const result = self.allocVarId();
    const buf = try self.emitEntryAlloca(abi.pathMax(), 8);
    const validate = try b.createBlock();
    const copy = try b.createBlock();
    const trim = try b.createBlock();
    const trailing = try b.createBlock();
    const shorten = try b.createBlock();
    const remove = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(result, b.current_block, try b.sub(zero, try b.constU64(abi.nameTooLong())));
    try b.branch(try b.cmp(.cmp_ult, path.len, try b.constU64(abi.pathMax())), validate, done);
    b.switchToBlock(validate);
    try b.sealBlock(validate);
    try b.writeVar(result, validate, try b.sub(zero, try b.constU64(22)));
    try b.branch(try b.cmp(.cmp_ult, try b.memchr(path.val, zero, path.len), path.len), done, copy);
    b.switchToBlock(copy);
    try b.sealBlock(copy);
    const memcpy = try self.out.module.internExternSym(self.gpa, "memcpy");
    _ = try emitCall(b, .{ .indirect = try b.externAddr(memcpy) }, .ptr, &.{ buf, path.val, path.len });
    const length = self.allocVarId();
    try b.writeVar(length, copy, path.len);
    try b.jump(trim);
    b.switchToBlock(trim);
    const len = try b.readVar(length, trim);
    try b.branch(try b.cmp(.cmp_ult, one, len), trailing, remove);
    b.switchToBlock(trailing);
    try b.sealBlock(trailing);
    const last = try b.load8(try b.gep(buf, try b.sub(len, one), 1), 0);
    try b.branch(try b.cmp(.cmp_eq, last, try b.constU64('/')), shorten, remove);
    b.switchToBlock(shorten);
    try b.sealBlock(shorten);
    try b.writeVar(length, shorten, try b.sub(len, one));
    try b.jump(trim);
    try b.sealBlock(trim);
    b.switchToBlock(remove);
    try b.sealBlock(remove);
    try b.store8(try b.gep(buf, len, 1), zero, 0);
    const rc = if (abi == .linux_x86_64)
        try removeLinuxRoot(self, buf, len)
    else
        try removeDarwinDirAll(self, buf);
    try b.writeVar(result, b.current_block, rc);
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    const ty = try self.tctx.internResult(self.gpa, typeck.TY_VOID, try self.tctx.internIoError(self.gpa));
    return self.fdSyscallResult(ty, try b.readVar(result, done));
}

/// Resolve the caller's parent path once. Every removal after this point uses
/// the pinned parent descriptor and a single final component.
fn removeLinuxRoot(self: *FnLowerer, buf: ValueId, len: ValueId) !ValueId {
    const b = &self.b;
    const abi = root.runtime_helpers.FileAbi.forTarget(&self.ast().cfg_env);
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const cwd = try b.constU64(@bitCast(@as(i64, std.os.linux.AT.FDCWD)));
    const fallback = try self.emitEntryAlloca(2, 1);
    try b.store8(fallback, zero, 1);
    const result = self.allocVarId();
    const cursor = self.allocVarId();
    const parent_path = self.allocVarId();
    const basename_start = self.allocVarId();
    const scan = try b.createBlock();
    const inspect = try b.createBlock();
    const relative = try b.createBlock();
    const split = try b.createBlock();
    const open = try b.createBlock();
    const open_error = try b.createBlock();
    const opened = try b.createBlock();
    const root_error = try b.createBlock();
    const check_dot = try b.createBlock();
    const dot_error = try b.createBlock();
    const remove = try b.createBlock();
    const close = try b.createBlock();
    const done = try b.createBlock();
    try b.writeVar(result, b.current_block, try b.sub(zero, try b.constU64(2))); // ENOENT for an empty path
    try b.writeVar(cursor, b.current_block, len);
    try b.branch(try b.cmp(.cmp_eq, len, zero), done, scan);
    b.switchToBlock(scan);
    const position = try b.readVar(cursor, scan);
    try b.branch(try b.cmp(.cmp_eq, position, zero), relative, inspect);
    b.switchToBlock(inspect);
    try b.sealBlock(inspect);
    const separator = try b.sub(position, one);
    const ch = try b.load8(try b.gep(buf, separator, 1), 0);
    try b.writeVar(cursor, inspect, separator);
    try b.branch(try b.cmp(.cmp_eq, ch, try b.constU64('/')), split, scan);
    try b.sealBlock(scan);
    b.switchToBlock(relative);
    try b.sealBlock(relative);
    try b.store8(fallback, try b.constU64('.'), 0);
    try b.writeVar(parent_path, relative, fallback);
    try b.writeVar(basename_start, relative, zero);
    try b.jump(open);
    b.switchToBlock(split);
    try b.sealBlock(split);
    try b.store8(fallback, try b.constU64('/'), 0);
    try b.store8(try b.gep(buf, separator, 1), zero, 0);
    const parent = try b.select(.ptr, try b.cmp(.cmp_eq, separator, zero), fallback, buf);
    try b.writeVar(parent_path, split, parent);
    try b.writeVar(basename_start, split, try b.add(separator, one));
    try b.jump(open);
    b.switchToBlock(open);
    try b.sealBlock(open);
    const start = try b.readVar(basename_start, open);
    const name = try b.gep(buf, start, 1);
    const name_len = try b.sub(len, start);
    // Parent symlinks follow the caller's path semantics during this one open.
    const flags = try b.constU64(0o10000000 | 0o200000 | abi.flags().cloexec); // O_PATH | O_DIRECTORY | O_CLOEXEC
    const fd = try b.syscall(abi.nr(.openat, 0), &.{ cwd, try b.readVar(parent_path, open), flags, zero });
    try b.branch(try b.cmp(.cmp_lt, fd, zero), open_error, opened);
    b.switchToBlock(open_error);
    try b.sealBlock(open_error);
    try b.writeVar(result, open_error, fd);
    try b.jump(done);
    b.switchToBlock(opened);
    try b.sealBlock(opened);
    try b.branch(try b.cmp(.cmp_eq, name_len, zero), root_error, check_dot);
    b.switchToBlock(root_error);
    try b.sealBlock(root_error);
    try b.writeVar(result, root_error, try b.sub(zero, try b.constU64(16))); // EBUSY: filesystem root
    try b.jump(close);
    b.switchToBlock(check_dot);
    try b.sealBlock(check_dot);
    const first_dot = try b.cmp(.cmp_eq, try b.load8(name, 0), try b.constU64('.'));
    const single = try b.cmp(.cmp_eq, name_len, one);
    const double = try b.bitAnd(
        try b.cmp(.cmp_eq, name_len, try b.constU64(2)),
        try b.cmp(.cmp_eq, try b.load8(name, 1), try b.constU64('.')),
    );
    try b.branch(try b.bitAnd(first_dot, try b.bitOr(single, double)), dot_error, remove);
    b.switchToBlock(dot_error);
    try b.sealBlock(dot_error);
    try b.writeVar(result, dot_error, try b.sub(zero, try b.constU64(22))); // EINVAL: never descend through "." or ".."
    try b.jump(close);
    b.switchToBlock(remove);
    try b.sealBlock(remove);
    const rc = try b.call(try self.helper(.linux_remove_tree), .u64, &.{ fd, name, zero });
    try b.writeVar(result, b.current_block, rc);
    try b.jump(close);
    b.switchToBlock(close);
    try b.sealBlock(close);
    const first = try b.readVar(result, close);
    const closed = try b.syscall(abi.nr(.close, root.runtime_helpers.DARWIN_SYS_CLOSE), &.{fd});
    try b.writeVar(result, close, try b.select(.u64, try b.cmp(.cmp_lt, first, zero), first, closed));
    try b.jump(done);
    b.switchToBlock(done);
    try b.sealBlock(done);
    return b.readVar(result, done);
}

fn netSingleField(self: *FnLowerer, name: []const u8, field: []const u8, ty: TypeId) !TypeId {
    const sym = try self.ws.interner.intern(self.gpa, name);
    for (self.tctx.types.items(.tag), 0..) |tag, i| {
        if (tag == .struct_ty and self.tctx.structNameSym(@intCast(i)) == sym) return @intCast(i);
    }
    return self.tctx.createAnonStruct(self.gpa, sym, &.{try self.ws.interner.intern(self.gpa, field)}, &.{ty});
}

pub fn ipv4Call(self: *FnLowerer, args: []const NodeIndex) anyerror!Val {
    const slot = try self.emitEntryAlloca(4, 4);
    if (args.len == 4) {
        for (args, 0..) |arg, i| {
            const byte = try self.toScalar(try self.lowerExprWithHint(arg, typeck.TY_U8));
            try self.b.store8(slot, byte, @intCast(i));
        }
    } else {
        const octets = try self.tctx.internArray(self.gpa, typeck.TY_U8, 4);
        var bytes = try self.lowerExprWithHint(args[0], octets);
        if (bytes.ty == typeck.TY_U32)
            bytes = (try self.integerMethod(bytes, "to_be_bytes", &.{})) orelse return error.UnsupportedConstruct;
        if (bytes.ty != octets or bytes.kind != .agg_ptr) return error.UnsupportedConstruct;
        try self.b.store32(slot, try self.b.load32(bytes.val, 0), 0);
    }
    return .{ .kind = .agg_ptr, .ty = try netSingleField(self, "$net::Ipv4Addr", "ip", typeck.TY_U32), .val = slot };
}

// Keep the first errno when a prerequisite syscall failed.
fn tcpStep(self: *FnLowerer, previous: ValueId, number: u32, args: []const ValueId) !ValueId {
    const b = &self.b;
    const valid = try b.cmp(.cmp_le, try b.constU64(0), previous);
    return @import("../stdlib/net.zig").netCall(self, valid, previous, number, args);
}

pub fn tcpCall(self: *FnLowerer, args: []const NodeIndex, listen: bool) anyerror!Val {
    const abi = @import("../stdlib/socket_abi.zig").forTarget(self);
    const sa = try @import("../stdlib/net.zig").socketAddress(self, abi, try self.lowerExpr(args[0]));
    const b = &self.b;
    const zero = try b.constU64(0);
    const one = try b.constU64(1);
    const four = try b.constU64(4);
    const ns = if (args.len == 2) try self.toScalar(try self.lowerExprWithHint(args[1], typeck.TY_DURATION)) else null;
    const valid = if (ns) |n| try b.bitAnd(sa.valid, try b.cmp(.cmp_ne, n, zero)) else sa.valid;
    const checked = try b.select(.u64, valid, zero, try b.sub(zero, try b.constU64(22)));
    const fd = try tcpStep(self, checked, abi.nr(.socket), &.{ sa.family, one, zero });
    const start = if (ns != null) try tcpStep(self, fd, abi.nr(.fcntl), &.{ fd, four, try b.constU64(abi.nonblock) }) else fd;
    var rc = try tcpStep(self, start, if (listen) abi.nr(.bind) else abi.nr(.connect), &.{ fd, sa.ptr, sa.len });
    if (listen) rc = try tcpStep(self, rc, abi.nr(.listen), &.{ fd, try b.constU64(128) });
    if (ns) |n| {
        // Nonblocking connect returns EINPROGRESS. Check SO_ERROR after POLLOUT.
        const pending = try b.cmp(.cmp_eq, rc, try b.sub(zero, try b.constU64(abi.einprogress)));
        const pollfd = try self.emitEntryAlloca(8, 8);
        try b.store32(pollfd, fd, 0);
        try b.store32(pollfd, four, 4);
        const ms = try b.add(one, try b.udiv(try b.sub(n, one), try b.constU64(std.time.ns_per_ms)));
        const max = try b.constU64(std.math.maxInt(i32));
        const skip = try b.sub(zero, one);
        const count = try tcpStep(self, try b.select(.u64, pending, zero, skip), abi.nr(.poll), &.{ pollfd, one, try b.select(.u64, try b.cmp(.cmp_ult, ms, max), ms, max) });
        const ready = try b.select(.u64, try b.cmp(.cmp_eq, count, zero), try b.sub(zero, try b.constU64(abi.etimedout)), count);
        try b.store64(pollfd, four, 0);
        const status = try tcpStep(self, ready, abi.nr(.getsockopt), &.{ fd, try b.constU64(abi.sol_socket), try b.constU64(abi.so_error), try b.gep(pollfd, four, 1), pollfd });
        const result = try b.select(.u64, try b.cmp(.cmp_lt, status, zero), status, try b.sub(zero, try b.load32(pollfd, 4)));
        rc = try tcpStep(self, try b.select(.u64, pending, result, rc), abi.nr(.fcntl), &.{ fd, four, zero });
    }
    const failed = try b.cmp(.cmp_lt, rc, zero);
    _ = try tcpStep(self, try b.select(.u64, failed, fd, try b.sub(zero, one)), abi.nr(.close), &.{fd});
    const socket = try netSingleField(self, if (listen) "$net::TcpListener" else "$net::TcpStream", "fd", typeck.TY_I32);
    const result_ty = try self.tctx.internResult(self.gpa, socket, try self.tctx.internIoError(self.gpa));
    return self.fdSyscallResult(result_ty, try b.select(.u64, failed, rc, fd));
}
