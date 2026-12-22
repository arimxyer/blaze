//! Unix socket constants and sockaddr layout for the program being lowered.
const root = @import("../../lower.zig");
const FileAbi = root.runtime_helpers.FileAbi;
const SocketAbi = @This();

target: FileAbi,
af_inet6: u64,
nonblock: u64,
sol_socket: u64,
so_error: u64,
so_rcvtimeo: u64,
so_sndtimeo: u64,
einprogress: u64,
etimedout: u64,

pub fn forTarget(self: *root.FnLowerer) SocketAbi {
    return switch (FileAbi.forTarget(&self.ast().cfg_env)) {
        .darwin => .{
            .target = .darwin,
            .af_inet6 = 30,
            .nonblock = 4,
            .sol_socket = 0xffff,
            .so_error = 0x1007,
            .so_rcvtimeo = 0x1006,
            .so_sndtimeo = 0x1005,
            .einprogress = 36,
            .etimedout = 60,
        },
        .linux_x86_64 => .{
            .target = .linux_x86_64,
            .af_inet6 = 10,
            .nonblock = 0o4000,
            .sol_socket = 1,
            .so_error = 4,
            .so_rcvtimeo = 20,
            .so_sndtimeo = 21,
            .einprogress = 115,
            .etimedout = 110,
        },
    };
}

// The Darwin syscall numbers name the same operations as Linux's X64 table.
const Call = enum(u32) {
    close = 6,
    recvfrom = 29,
    accept = 30,
    getsockname = 32,
    fcntl = 92,
    socket = 97,
    connect = 98,
    bind = 104,
    setsockopt = 105,
    listen = 106,
    getsockopt = 118,
    sendto = 133,
    shutdown = 134,
    poll = 230,
};

pub fn nr(abi: SocketAbi, comptime call: Call) u32 {
    return switch (abi.target) {
        .darwin => @backingInt(call),
        .linux_x86_64 => @backingInt(@field(root.std.os.linux.syscalls.X64, @tagName(call))),
    };
}

pub const ipv4_len = 16;
pub const ipv6_len = 28;

// Darwin starts with { u8 len, u8 family }; Linux uses a native u16 family.
// The port and address offsets are identical on both targets.
pub fn header(abi: SocketAbi, comptime ip: enum { v4, v6 }) u64 {
    const family = if (ip == .v4) 2 else abi.af_inet6;
    const len = if (ip == .v4) ipv4_len else ipv6_len;
    return switch (abi.target) {
        .darwin => (family << 8) | len,
        .linux_x86_64 => family,
    };
}

pub fn loadFamily(abi: SocketAbi, b: *root.ssa.SsaBuilder, sa: root.ValueId) !root.ValueId {
    // Both Internet families fit in the low byte on these little-endian targets.
    return b.load8(sa, if (abi.target == .darwin) 1 else 0);
}
