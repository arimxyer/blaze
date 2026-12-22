//! The contract of `__blaze_linux_remove_tree`, checked by exhausting a finite
//! model of the Linux x86-64 calls it makes. The program under test is the SSA
//! that emitLinuxRemoveTree returns, executed here one instruction at a time.
//! The model owns only the kernel and the adversary, never the algorithm.
//!
//! Requires (`Machine.requires`, checked at the root and every recursive call):
//!   - parent_fd is an open directory descriptor. AT_FDCWD is not one, since
//!     another thread can change the working directory.
//!   - path is one NUL-terminated component other than "." and "..".
//!
//! Ensures (`Machine.kernel` and `Machine.ensures`):
//!   - No object outside the tree is removed, whatever is renamed or replaced
//!     by a symlink between two calls. A symlink goes, its target stays.
//!   - Every descriptor opened is closed exactly once. parent_fd stays open.
//!   - 0 means this call removed the entry at (parent_fd, path). Otherwise the
//!     result is the first error, and nothing is removed after that error.
//!     A child's ENOENT is not an error. Only getdents64 is retried on EINTR.
//!   - A crash before or after any call leaves a state that a second call
//!     finishes. Removal is not atomic: a crash can leave a partial tree.
//!
//! Not promised, because Linux has no unlink by descriptor or by type:
//!   - A directory renamed after it was opened is still emptied. The last
//!     rmdir applies to whatever empty directory then holds the name.
//!   - A root symlink replaced by a file between statx and unlinkat loses the
//!     file (`Reach.root_type_race`).
//!
//! Outside the model: power loss (nothing is synced), mount points, hard links,
//! failed calls that took effect, a second thread closing descriptors, the
//! depth limits of stack and RLIMIT_NOFILE, SSA optimization and codegen.

const std = @import("common.zig").std;
const ssa = @import("common.zig").ssa;
const linux = std.os.linux;
const emitLinuxRemoveTree = @import("filesystem.zig").emitLinuxRemoveTree;

/// The x86-64 numbers, written out so that a wrong number is unmodeled.
const Syscall = enum(u32) { close = 3, getdents64 = 217, openat = 257, unlinkat = 263, statx = 332, _ };
const open_nofollow: u64 = 0o400000;
const open_directory: u64 = 0o200000 | 0o2000000; // O_DIRECTORY | O_CLOEXEC

const self_id: ssa.FnId = 7;
const parent_fd: u64 = 3;
const first_fd: u64 = 10; // Never reused, so a stale descriptor always shows.
const mem_base: u64 = 0x10000;
const max_values = 512;
const max_depth = 4;

const Error = error{
    OutOfMemory,
    // The helper broke its contract.
    UnpinnedPath,
    BadDescriptor,
    ClosedParent,
    ExternalRemoved,
    ContinuedAfterError,
    LeakedDescriptor,
    WrongResult,
    NotRemoved,
    // The helper left the model.
    UnmodeledOp,
    UnmodeledSyscall,
    BadAddress,
    DescriptorLimit,
    DepthLimit,
    StepLimit,
    TapeLimit,
    Nondeterministic,
};

/// Situations the search has to meet, so that a green run is not a vacuous one.
const Reach = enum { partial_crash, interrupted, missing_child, not_empty, redirected_rmdir, moved_contents, root_type_race };

const Id = enum(u8) { parent, outside, external, sentinel, root, dir, file, link, spare, regular, none };
const Kind = enum(u8) { directory, regular, symlink };
const Node = struct { kind: Kind, parent: Id, name: u8 };

const Event = struct {
    kind: enum { io_error, interrupt, exchange, move, remove, add, swap_type },
    node: Id = .none,
};

const Case = struct {
    root: enum { directory, symlink, regular, missing } = .directory,
    link: bool = true,
    /// Linux reports either error for O_DIRECTORY | O_NOFOLLOW on a symlink.
    symlink_open: linux.E = .NOTDIR,
    /// Entries per getdents64 call.
    batch: u8 = 8,
    /// Adversary steps and failed calls per run.
    events: u8,
};

/// parent/t/{a/f, l -> external} and outside/{external/s, k -> external, r}.
/// Entries bind names to identities. Every symlink points to external.
const Tree = struct {
    nodes: [@typeInfo(Id).@"enum".field_names.len - 1]Node,

    fn init(case: Case) Tree {
        const full = case.root == .directory;
        return .{ .nodes = .{
            .{ .kind = .directory, .parent = .none, .name = 'p' },
            .{ .kind = .directory, .parent = .none, .name = 'o' },
            .{ .kind = .directory, .parent = .outside, .name = 'x' },
            .{ .kind = .regular, .parent = .external, .name = 's' },
            .{
                .kind = switch (case.root) {
                    .directory, .missing => .directory,
                    .symlink => .symlink,
                    .regular => .regular,
                },
                .parent = if (case.root == .missing) .none else .parent,
                .name = 't',
            },
            .{ .kind = .directory, .parent = if (full) .root else .none, .name = 'a' },
            .{ .kind = .regular, .parent = if (full) .dir else .none, .name = 'f' },
            .{ .kind = .symlink, .parent = if (full and case.link) .root else .none, .name = 'l' },
            .{ .kind = .symlink, .parent = .outside, .name = 'k' },
            .{ .kind = .regular, .parent = .outside, .name = 'r' },
        } };
    }

    fn at(t: *Tree, id: Id) *Node {
        return &t.nodes[@backingInt(id)];
    }

    fn lookup(t: *const Tree, dir: Id, name: u8) ?Id {
        for (t.nodes, 0..) |node, i| {
            const id: Id = @fromBackingInt(@intCast(i));
            if (node.parent == dir and node.name == name) return id;
        }
        return null;
    }

    /// Directory order is ".", ".." and then names, resumed after a cookie.
    fn next(t: *const Tree, dir: Id, after: u8) ?u8 {
        if (after < 2) return after + 1;
        var best: ?u8 = null;
        for (t.nodes) |node| {
            if (node.parent == dir and node.name > after and node.name < best orelse 255) best = node.name;
        }
        return best;
    }

    fn within(t: *Tree, id: Id, ancestor: Id) bool {
        var cur = id;
        while (cur != .none) : (cur = t.at(cur).parent) {
            if (cur == ancestor) return true;
        }
        return false;
    }

    /// Everything the world can do before the next call.
    fn enabled(t: *Tree, out: *[24]Event) []const Event {
        out[0] = .{ .kind = .io_error };
        out[1] = .{ .kind = .interrupt };
        var n: usize = 2;
        const spare = t.at(.spare).parent;
        for ([_]Id{ .root, .dir, .file, .link }) |id| {
            const node = t.at(id).*;
            if (node.parent == .none) continue;
            const candidates = [_]struct { bool, Event }{
                // rename refuses to put a directory below itself.
                .{ spare != .none and !(spare == .outside and node.parent == .outside) and !t.within(.spare, id), .{ .kind = .exchange, .node = id } },
                .{ node.parent != .outside, .{ .kind = .move, .node = id } },
                .{ node.kind != .directory or t.next(id, 2) == null, .{ .kind = .remove, .node = id } },
                .{ node.kind == .directory and t.at(.regular).parent == .outside, .{ .kind = .add, .node = id } },
                .{ id == .root and node.kind == .symlink and node.parent == .parent and t.at(.regular).parent == .outside, .{ .kind = .swap_type, .node = id } },
            };
            for (candidates) |candidate| {
                if (!candidate[0]) continue;
                out[n] = candidate[1];
                n += 1;
            }
        }
        return out[0..n];
    }

    fn apply(t: *Tree, event: Event) void {
        const node = t.at(event.node);
        switch (event.kind) {
            .exchange, .swap_type => {
                const other = t.at(if (event.kind == .exchange) .spare else .regular);
                std.mem.swap(Id, &node.parent, &other.parent);
                std.mem.swap(u8, &node.name, &other.name);
            },
            .move => {
                node.parent = .outside;
                node.name = 'A' + @backingInt(event.node); // Unique in outside.
            },
            .remove => node.parent = .none,
            .add => t.at(.regular).parent = event.node,
            .io_error, .interrupt => unreachable,
        }
    }
};

/// One run is a function of its picks. Counting through them visits every run.
const Tape = struct {
    picks: [128]u8 = undefined,
    widths: [128]u8 = undefined,
    len: usize = 0,
    pos: usize = 0,

    /// No earlier run has seen the present prefix.
    fn fresh(t: *const Tape) bool {
        return t.pos == t.len;
    }

    fn choose(t: *Tape, width: usize) Error!u8 {
        if (t.fresh()) {
            if (t.len == t.picks.len) return error.TapeLimit;
            t.picks[t.len] = 0;
            t.widths[t.len] = @intCast(width);
            t.len += 1;
        }
        if (t.widths[t.pos] != width) return error.Nondeterministic;
        defer t.pos += 1;
        return t.picks[t.pos];
    }

    fn advance(t: *Tape) bool {
        t.pos = 0;
        while (t.len != 0) : (t.len -= 1) {
            const last = t.len - 1;
            if (t.picks[last] + 1 < t.widths[last]) {
                t.picks[last] += 1;
                return true;
            }
        }
        return false;
    }
};

const Proof = struct {
    gpa: std.mem.Allocator,
    function: *const ssa.Function,
    covered: std.StaticBitSet(64) = .empty,
    reached: std.EnumSet(Reach) = .empty,
    recovered: std.AutoHashMapUnmanaged(Tree, void) = .empty,

    fn explore(p: *Proof, case: Case) Error!void {
        p.recovered.clearRetainingCapacity();
        var tape: Tape = .{};
        while (true) {
            var m: Machine = .init(p, case, .init(case), &tape);
            try m.run();
            if (!tape.advance()) return;
        }
    }

    /// Stop the process here. The kernel closes its descriptors and the tree
    /// stays as it is. A second call must then meet the undisturbed contract.
    fn crash(p: *Proof, m: *Machine) Error!void {
        if (m.removed != 0 and m.tree.at(.root).parent == .parent) p.reached.insert(.partial_crash);
        if ((try p.recovered.getOrPut(p.gpa, m.tree)).found_existing) return;
        var again: Machine = .init(p, m.case, m.tree, null);
        try again.run();
    }
};

const Machine = struct {
    const Descriptor = struct { node: Id, cursor: u8 = 0, open: bool = true };

    proof: *Proof,
    case: Case,
    start: Tree,
    tree: Tree,
    /// Null runs undisturbed.
    tape: ?*Tape,
    events: u8 = 0,
    fds: [8]Descriptor = undefined,
    fd_count: u8 = 0,
    depth: u8 = 0,
    /// The frame at this depth already failed with a tolerated ENOENT.
    missing: [max_depth]bool = undefined,
    first_error: i64 = 0,
    root_open: i64 = 0,
    root_removed: bool = false,
    removed: u8 = 0,
    steps: u32 = 0,
    sp: usize = 16,
    mem: [16 * 1024]u8 = undefined,

    fn init(proof: *Proof, case: Case, tree: Tree, tape: ?*Tape) Machine {
        var m: Machine = .{ .proof = proof, .case = case, .start = tree, .tree = tree, .tape = tape };
        m.mem[0..2].* = "t\x00".*;
        return m;
    }

    fn run(m: *Machine) Error!void {
        const raw: i64 = @bitCast(try m.call(.{ parent_fd, mem_base, 0 }));
        try m.ensures(raw);
        if (m.tape != null) try m.proof.crash(m);
    }

    fn requires(m: *Machine, dir: u64, path: u64) Error!void {
        _ = try m.directory(dir);
        _ = try m.component(path);
    }

    fn ensures(m: *Machine, raw: i64) Error!void {
        for (m.fds[0..m.fd_count]) |fd| if (fd.open) return error.LeakedDescriptor;
        if (m.first_error != 0) {
            if (raw != m.first_error) return error.WrongResult;
        } else if (m.root_removed) {
            if (raw != 0) return error.WrongResult;
        } else {
            // Neither removed nor failed: the root was refused as a file.
            if (m.root_open == 0 or raw != m.root_open or m.removed != 0) return error.WrongResult;
        }
        if (m.events != 0) return;
        const root = m.start.lookup(.parent, 't') orelse {
            if (raw != errno(.NOENT)) return error.NotRemoved;
            return;
        };
        const want: i64 = if (m.start.at(root).kind == .regular) m.root_open else 0;
        if (raw != want) return error.NotRemoved;
    }

    fn bytes(m: *Machine, addr: u64, len: u64) Error![]u8 {
        const start = addr -% mem_base;
        if (start > m.mem.len or len > m.mem.len - start) return error.BadAddress;
        return m.mem[@intCast(start)..][0..@intCast(len)];
    }

    /// Names in the model are one byte, so anything longer is a wider path.
    fn component(m: *Machine, addr: u64) Error!u8 {
        const name = try m.bytes(addr, 2);
        if (name[0] == 0 or name[0] == '.' or name[0] == '/' or name[1] != 0) return error.UnpinnedPath;
        return name[0];
    }

    fn descriptor(m: *Machine, fd: u64) Error!*Descriptor {
        const i = fd -% first_fd;
        if (i >= m.fd_count or !m.fds[@intCast(i)].open) return error.BadDescriptor;
        return &m.fds[@intCast(i)];
    }

    fn directory(m: *Machine, fd: u64) Error!Id {
        return if (fd == parent_fd) .parent else (try m.descriptor(fd)).node;
    }

    /// Run the emitted function. An operation it does not use yet is refused.
    fn call(m: *Machine, args: [3]u64) Error!u64 {
        if (m.depth == max_depth) return error.DepthLimit;
        try m.requires(args[0], args[1]);
        const sp = m.sp;
        m.missing[m.depth] = false;
        m.depth += 1;
        defer {
            m.depth -= 1;
            m.sp = sp;
        }
        const f = m.proof.function;
        var vals: [max_values]u64 = undefined;
        var pred: ssa.BlockId = ssa.NONE;
        var block: ssa.BlockId = 0;
        blocks: while (true) {
            m.steps += 1;
            if (m.steps > 4096) return error.StepLimit;
            m.proof.covered.set(block);
            const info = f.blocks.items[block];
            for (info.inst_start..info.inst_end) |id| {
                const x = f.insts.get(id);
                switch (x.op) {
                    .block => {},
                    .const_u64 => vals[id] = x.constVal(),
                    .param => vals[id] = args[x.aux],
                    .add => vals[id] = vals[x.lhs] +% vals[x.rhs],
                    .sub => vals[id] = vals[x.lhs] -% vals[x.rhs],
                    .shl => vals[id] = vals[x.lhs] << @truncate(vals[x.rhs]),
                    .bit_and => vals[id] = vals[x.lhs] & vals[x.rhs],
                    .bit_or => vals[id] = vals[x.lhs] | vals[x.rhs],
                    .cmp_eq => vals[id] = @intFromBool(vals[x.lhs] == vals[x.rhs]),
                    .cmp_ult => vals[id] = @intFromBool(vals[x.lhs] < vals[x.rhs]),
                    .cmp_lt => vals[id] = @intFromBool(@as(i64, @bitCast(vals[x.lhs])) < @as(i64, @bitCast(vals[x.rhs]))),
                    .select => vals[id] = if (vals[x.lhs] != 0) vals[x.rhs] else vals[x.aux],
                    .gep => vals[id] = vals[x.lhs] +% vals[x.rhs] *% x.aux,
                    .stack_alloc => {
                        const start = std.mem.alignForward(usize, m.sp, x.rhs);
                        _ = try m.bytes(mem_base + start, x.lhs);
                        vals[id] = mem_base + start;
                        m.sp = start + x.lhs;
                    },
                    .load8 => vals[id] = (try m.bytes(vals[x.lhs] +% x.rhs, 1))[0],
                    .load32 => vals[id] = std.mem.readInt(u32, (try m.bytes(vals[x.lhs] +% x.rhs, 4))[0..4], .little),
                    .load64 => vals[id] = std.mem.readInt(u64, (try m.bytes(vals[x.lhs] +% x.rhs, 8))[0..8], .little),
                    .store64 => std.mem.writeInt(u64, (try m.bytes(vals[x.lhs] +% x.aux, 8))[0..8], vals[x.rhs], .little),
                    .phi => vals[id] = for (f.phiArgsOf(id)) |arg| {
                        // Reading an earlier phi of this block needs a parallel copy.
                        if (arg.value >= info.inst_start and arg.value < id) return error.UnmodeledOp;
                        if (arg.block == pred) break vals[arg.value];
                    } else return error.UnmodeledOp,
                    .call => {
                        const a = f.callArgsOf(id);
                        if (x.aux != self_id or a.len != 3) return error.UnmodeledOp;
                        vals[id] = try m.call(.{ vals[a[0]], vals[a[1]], vals[a[2]] });
                    },
                    .syscall => {
                        var a: [6]u64 = @splat(0);
                        for (f.callArgsOf(id), 0..) |arg, i| a[i] = vals[arg];
                        vals[id] = @bitCast(try m.syscall(@fromBackingInt(x.aux), a));
                    },
                    .jump, .branch => {
                        pred = block;
                        block = if (x.op == .branch and vals[x.lhs] != 0) x.rhs else x.aux;
                        continue :blocks;
                    },
                    .ret => return vals[x.lhs],
                    else => return error.UnmodeledOp,
                }
            }
            return error.UnmodeledOp; // No terminator.
        }
    }

    fn syscall(m: *Machine, nr: Syscall, a: [6]u64) Error!i64 {
        if (m.first_error != 0 and nr != .close) return error.ContinuedAfterError;
        const fault = try m.schedule();
        // Linux releases the descriptor even when close fails.
        const rc = if (fault != null and nr != .close) fault.? else blk: {
            const done = try m.kernel(nr, a);
            break :blk fault orelse done;
        };
        if (rc < 0) m.observe(nr, rc);
        return rc;
    }

    /// Crash, then let the world act any number of times within its budget.
    fn schedule(m: *Machine) Error!?i64 {
        const tape = m.tape orelse return null;
        while (true) {
            if (tape.fresh()) try m.proof.crash(m);
            if (m.events == m.case.events) return null;
            var buffer: [24]Event = undefined;
            const options = m.tree.enabled(&buffer);
            const pick = try tape.choose(options.len + 1);
            if (pick == 0) return null;
            m.events += 1;
            const event = options[pick - 1];
            switch (event.kind) {
                .io_error => return errno(.IO),
                .interrupt => return errno(.INTR),
                .exchange, .move, .remove, .add, .swap_type => m.tree.apply(event),
            }
        }
    }

    fn kernel(m: *Machine, nr: Syscall, a: [6]u64) Error!i64 {
        const reached = &m.proof.reached;
        switch (nr) {
            .openat => {
                const dir = try m.directory(a[0]);
                const name = try m.component(a[1]);
                if (a[2] & ~open_nofollow != open_directory) return error.UnmodeledSyscall;
                var id = m.tree.lookup(dir, name) orelse return errno(.NOENT);
                if (m.tree.at(id).kind == .symlink) {
                    if (a[2] & open_nofollow != 0) return errno(m.case.symlink_open);
                    id = .external;
                }
                if (m.tree.at(id).kind != .directory) return errno(.NOTDIR);
                if (m.fd_count == m.fds.len) return error.DescriptorLimit;
                m.fds[m.fd_count] = .{ .node = id };
                defer m.fd_count += 1;
                return @intCast(first_fd + m.fd_count);
            },
            .getdents64 => {
                const fd = try m.descriptor(a[0]);
                const out = try m.bytes(a[1], a[2]);
                if (m.tree.at(fd.node).parent == .none) return errno(.NOENT);
                var used: usize = 0;
                for (0..m.case.batch) |_| {
                    const name = m.tree.next(fd.node, fd.cursor) orelse break;
                    if (out.len - used < 24) return error.UnmodeledSyscall;
                    const record = out[used..][0..24];
                    @memset(record, 0xff);
                    std.mem.writeInt(u16, record[16..18], 24, .little);
                    record[18] = linux.DT.UNKNOWN;
                    record[19..22].* = switch (name) {
                        1 => ".\x00\xff".*,
                        2 => "..\x00".*,
                        else => .{ name, 0, 0xff },
                    };
                    used += 24;
                    fd.cursor = name;
                }
                return @intCast(used);
            },
            .statx => {
                const dir = try m.directory(a[0]);
                const name = try m.component(a[1]);
                const mask: linux.STATX = @bitCast(@as(u32, @truncate(a[3])));
                if (a[2] != linux.AT.SYMLINK_NOFOLLOW or !mask.TYPE) return error.UnmodeledSyscall;
                const out = try m.bytes(a[4], @sizeOf(linux.Statx));
                const id = m.tree.lookup(dir, name) orelse return errno(.NOENT);
                @memset(out, 0xff);
                std.mem.writeInt(u16, out[@offsetOf(linux.Statx, "mode")..][0..2], switch (m.tree.at(id).kind) {
                    .directory => 0o040755,
                    .regular => 0o100644,
                    .symlink => 0o120777,
                }, .little);
                return 0;
            },
            .unlinkat => {
                const dir = try m.directory(a[0]);
                const name = try m.component(a[1]);
                const rmdir = a[2] == linux.AT.REMOVEDIR;
                if (!rmdir and a[2] != 0) return error.UnmodeledSyscall;
                const id = m.tree.lookup(dir, name) orelse return errno(.NOENT);
                const kind = m.tree.at(id).kind;
                if (rmdir and kind != .directory) {
                    reached.insert(.redirected_rmdir);
                    return errno(.NOTDIR);
                }
                if (!rmdir and kind == .directory) return errno(.ISDIR);
                if (rmdir and m.tree.next(id, 2) != null) {
                    reached.insert(.not_empty);
                    return errno(.NOTEMPTY);
                }
                switch (id) {
                    .parent, .outside, .external, .sentinel => return error.ExternalRemoved,
                    .root, .dir, .file, .link, .spare, .regular => {},
                    .none => unreachable,
                }
                if (dir == .parent) {
                    m.root_removed = true;
                    if (kind == .regular) reached.insert(.root_type_race);
                } else if (!m.tree.within(dir, .parent)) reached.insert(.moved_contents);
                m.tree.at(id).parent = .none;
                m.removed += 1;
                return 0;
            },
            .close => {
                if (a[0] == parent_fd) return error.ClosedParent;
                (try m.descriptor(a[0])).open = false;
                return 0;
            },
            _ => return error.UnmodeledSyscall,
        }
    }

    /// Which failures the caller has to be told about, by call and by depth.
    fn observe(m: *Machine, nr: Syscall, rc: i64) void {
        const reached = &m.proof.reached;
        const nested = m.depth > 1;
        if (nr == .getdents64 and rc == errno(.INTR)) {
            reached.insert(.interrupted);
        } else if (nr == .openat and (rc == errno(.NOTDIR) or rc == errno(.LOOP))) {
            if (!nested) m.root_open = rc;
        } else if (nested and rc == errno(.NOENT)) {
            reached.insert(.missing_child);
            m.missing[m.depth - 1] = true;
        } else if (nr == .close and m.missing[m.depth - 1]) {
            // The frame reports its ENOENT, which its caller accepts.
        } else if (m.first_error == 0) {
            m.first_error = rc;
        }
    }
};

fn errno(e: linux.E) i64 {
    return -@as(i64, @backingInt(e));
}

/// Unsafe variants, made by editing the emitted SSA rather than the emitter.
const Plant = enum { follow_symlinks, leak_descriptor, mask_error, resolve_in_parent };

fn plant(f: *ssa.Function, bug: Plant) !void {
    var parent: ssa.ValueId = ssa.NONE;
    for (0..f.insts.len) |id| {
        const x = f.insts.get(id);
        const nr: Syscall = @fromBackingInt(if (x.op == .syscall) x.aux else ssa.NONE);
        if (nr == .openat) parent = f.callArgsOf(id)[0];
        switch (bug) {
            .follow_symlinks => if (nr == .openat) {
                f.insts.items(.lhs)[f.callArgsOf(id)[2]] &= ~@as(u32, open_nofollow);
                return;
            },
            .leak_descriptor => if (nr == .close) return f.insts.set(id, ssa.Inst.makeConst(.u64, 0)),
            .mask_error => if (x.op == .select) {
                f.insts.items(.rhs)[id] = x.aux;
                return;
            },
            .resolve_in_parent => if (x.op == .call) {
                f.call_args.items[x.lhs] = parent;
                return;
            },
        }
    }
    return error.PlantNotApplied;
}

// The invariant: under every schedule of two disturbances and a crash, the
// emitted helper keeps the contract at the top of this file.
test "remove tree model: contract holds for every swap, fault and crash" {
    const gpa = std.testing.allocator;
    var f = try emitLinuxRemoveTree(gpa, self_id);
    defer f.deinit(gpa);
    try std.testing.expect(f.insts.len <= max_values and f.blocks.items.len <= 64);
    var proof: Proof = .{ .gpa = gpa, .function = &f };
    defer proof.recovered.deinit(gpa);

    // A batch of three splits the root listing, eight reads it whole.
    for ([_]u8{ 3, 8 }) |batch| try proof.explore(.{ .batch = batch, .events = 2 });
    try proof.explore(.{ .symlink_open = .LOOP, .events = 1 });
    for ([_]linux.E{ .NOTDIR, .LOOP }) |symlink_open|
        try proof.explore(.{ .root = .symlink, .symlink_open = symlink_open, .events = 2 });
    try proof.explore(.{ .root = .regular, .events = 2 });
    try proof.explore(.{ .root = .missing, .events = 2 });

    // Every emitted block ran, so no path of the helper is outside the proof.
    try std.testing.expectEqual(f.blocks.items.len, proof.covered.count());
    try std.testing.expectEqual(std.EnumSet(Reach).full, proof.reached);
}

test "remove tree model: the precondition refuses an unpinned root" {
    const gpa = std.testing.allocator;
    var f = try emitLinuxRemoveTree(gpa, self_id);
    defer f.deinit(gpa);
    var proof: Proof = .{ .gpa = gpa, .function = &f };
    const case: Case = .{ .events = 0 };
    var m: Machine = .init(&proof, case, .init(case), null);
    const cwd: u64 = @bitCast(@as(i64, linux.AT.FDCWD));
    try std.testing.expectError(error.BadDescriptor, m.call(.{ cwd, mem_base, 0 }));
    inline for (.{ "p/t", "/t", "t/", ".", "..", "" }) |path| {
        m.mem[0 .. path.len + 1].* = (path ++ "\x00").*;
        try std.testing.expectError(error.UnpinnedPath, m.call(.{ parent_fd, mem_base, 0 }));
    }
}

test "remove tree model: the oracle catches planted bugs" {
    const gpa = std.testing.allocator;
    // Without its own symlink the tree is only unsafe once an entry is swapped.
    const case: Case = .{ .link = false, .events = 1 };
    inline for (.{
        .{ Plant.follow_symlinks, error.ExternalRemoved },
        .{ Plant.leak_descriptor, error.LeakedDescriptor },
        .{ Plant.mask_error, error.WrongResult },
        .{ Plant.resolve_in_parent, error.NotRemoved },
    }) |row| {
        var f = try emitLinuxRemoveTree(gpa, self_id);
        defer f.deinit(gpa);
        try plant(&f, row[0]);
        var proof: Proof = .{ .gpa = gpa, .function = &f };
        defer proof.recovered.deinit(gpa);
        try std.testing.expectError(row[1], proof.explore(case));
    }
}
