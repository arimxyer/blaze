const root = @import("../lower.zig");
const std = root.std;
const workspace = root.workspace;
const resolve = root.resolve;
const typeck = root.typeck;
const lowerWorkspace = root.lowerWorkspace;

fn run(src: []const u8) !void {
    const gpa = std.testing.allocator;
    var loaded = try workspace.Workspace.loadFromSourceWithOptions(gpa, std.testing.io, "swarm21c", src, .{ .include_tests = true });
    defer loaded.deinit(gpa);
    const ws = &loaded;
    const jit = @import("../../codegen/jit.zig");
    const opt = @import("../../ir/opt.zig");
    var res = try resolve.resolveWorkspace(gpa, ws);
    defer res.deinit(gpa);
    var tc = try typeck.checkWorkspace(gpa, ws, &res);
    defer tc.deinit(gpa);
    var out = try lowerWorkspace(gpa, ws, &res, &tc, .{
        .test_mode = true,
        .test_filter = "",
        .test_panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind),
    });
    defer out.deinit(gpa);
    try std.testing.expectEqual(1, out.test_fns.items.len);
    _ = try opt.optimizeModule(gpa, &out.module);
    try opt.validateModule(gpa, &out.module);
    var compiled = try jit.HostBackend.compileModule(gpa, &out.module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();
    for (out.test_fns.items) |entry| {
        const result = try arena.callTest(entry.fn_id);
        errdefer std.debug.print("failed {s}\n", .{entry.name});
        try std.testing.expect(result == .passed);
    }
}

test "UDP loopback through a borrowed socket and a socket field" {
    try run(
        \\use std::net::{UdpSocket, SocketAddr};
        \\use std::time::Duration;
        \\struct Endpoint { socket: UdpSocket }
        \\fn transmit(socket: &UdpSocket, dst: &SocketAddr) {
        \\    socket.set_write_timeout(Some(Duration::from_millis(500))).unwrap();
        \\    let copy = socket.try_clone().unwrap();
        \\    assert_eq!(copy.local_addr().unwrap().port(), socket.local_addr().unwrap().port());
        \\    assert_eq!(socket.send_to(b"abc", dst).unwrap(), 3);
        \\}
        \\#[test] fn check() {
        \\    let sender = UdpSocket::bind("127.0.0.1:0").unwrap();
        \\    let ep = Endpoint { socket: UdpSocket::bind("127.0.0.1:0").unwrap() };
        \\    let dst = ep.socket.local_addr().unwrap();
        \\    let mut buf = [0u8; 8];
        \\    ep.socket.set_nonblocking(true).unwrap();
        \\    assert!(ep.socket.recv_from(&mut buf[..]).is_err());
        \\    ep.socket.set_nonblocking(false).unwrap();
        \\    ep.socket.set_read_timeout(Some(Duration::from_millis(500))).unwrap();
        \\    transmit(&sender, &dst);
        \\    let (n, src) = ep.socket.recv_from(&mut buf[..]).unwrap();
        \\    assert_eq!(n, 3);
        \\    assert_eq!(src.port(), sender.local_addr().unwrap().port());
        \\    assert_eq!(buf[2], 99);
        \\}
    );
}

test "file locks contend across opens and share ownership across clones" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const io = std.testing.io;
    var buf: [96]u8 = undefined;
    const path = try std.fmt.bufPrint(&buf, "/tmp/blaze_swarm21c_lock_{d}", .{std.c.getpid()});
    const file = try std.Io.Dir.createFileAbsolute(io, path, .{ .exclusive = true });
    file.close(io);
    defer std.Io.Dir.deleteFileAbsolute(io, path) catch |err| std.debug.panic("cleanup {s}: {s}", .{ path, @errorName(err) });
    const src = try std.fmt.allocPrint(std.testing.allocator,
        \\use std::fs::File;
        \\#[test] fn check() {{
        \\    let first = File::open("{s}").unwrap();
        \\    let second = File::open("{s}").unwrap();
        \\    first.lock().unwrap();
        \\    let copy = first.try_clone().unwrap();
        \\    assert_eq!(second.try_lock().unwrap_err().raw_os_error().unwrap(), {d});
        \\    copy.unlock().unwrap();
        \\    second.try_lock().unwrap();
        \\    second.unlock().unwrap();
        \\    first.lock_shared().unwrap();
        \\    second.try_lock_shared().unwrap();
        \\    second.unlock().unwrap();
        \\    first.unlock().unwrap();
        \\    first.sync_data().unwrap();
        \\    first.sync_all().unwrap();
        \\}}
    , .{ path, path, @backingInt(std.posix.E.AGAIN) });
    defer std.testing.allocator.free(src);
    try run(src);
}

test "filesystem ABI preserves descriptors and never follows removal symlinks" {
    if (@import("builtin").os.tag == .windows) return error.SkipZigTest;
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "target");
    try tmp.dir.writeFile(io, .{ .sub_path = "target/keep", .data = "retained" });
    try tmp.dir.createDirPath(io, "tree/nested");
    try tmp.dir.writeFile(io, .{ .sub_path = "tree/nested/data", .data = "removed" });
    try tmp.dir.symLink(io, "../../target", "tree/nested/alias", .{ .is_directory = true });
    try tmp.dir.symLink(io, "target", "root_link", .{ .is_directory = true });
    try tmp.dir.symLink(io, "target", "trailing_link", .{ .is_directory = true });
    const path = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(path);
    const src = try std.fmt.allocPrint(gpa,
        \\use std::fs::{{self, File}};
        \\use std::io::{{Read, Write}};
        \\use std::os::fd::{{AsFd, AsRawFd, FromRawFd, IntoRawFd, OwnedFd}};
        \\use std::os::unix::fs::MetadataExt;
        \\extern "C" {{ fn fcntl(fd: i32, cmd: i32) -> i32; }}
        \\#[test] fn check() {{
        \\    let base = std::path::Path::new("{s}");
        \\    let plain = base.join("plain");
        \\    fs::write(&plain, b"abc").unwrap();
        \\    assert_eq!(fs::read(&plain).unwrap().len(), 3usize);
        \\    let mut file = fs::OpenOptions::new().read(true).write(true).open(&plain).unwrap();
        \\    let mut bytes = [0u8; 3];
        \\    assert_eq!(file.read(&mut bytes[..]).unwrap(), 3usize);
        \\    assert_eq!(bytes[2], 99u8);
        \\    file.write_all(b"d").unwrap();
        \\    let md = file.metadata().unwrap();
        \\    assert_eq!(md.len(), 4u64);
        \\    assert_eq!(md.ino(), fs::metadata(&plain).unwrap().ino());
        \\    assert_eq!(md.dev(), fs::metadata(&plain).unwrap().dev());
        \\    assert_eq!(md.modified().unwrap(), fs::metadata(&plain).unwrap().modified().unwrap());
        \\    let transferred = {{
        \\        let owned = file.as_fd().try_clone_to_owned().unwrap();
        \\        File::from(owned)
        \\    }};
        \\    assert_eq!(transferred.metadata().unwrap().ino(), md.ino());
        \\    let raw = IntoRawFd::into_raw_fd(transferred);
        \\    let restored = unsafe {{ File::from_raw_fd(raw) }};
        \\    assert!(restored.metadata().is_ok());
        \\    drop(restored);
        \\    assert_eq!(unsafe {{ fcntl(raw, 1) }}, -1i32);
        \\    assert_eq!(std::io::Error::last_os_error().raw_os_error().unwrap(), 9i32);
        \\    let closed = file.as_raw_fd();
        \\    drop(file);
        \\    assert_eq!(unsafe {{ fcntl(closed, 1) }}, -1i32);
        \\    assert_eq!(fs::metadata(base.join("missing")).unwrap_err().kind(), std::io::ErrorKind::NotFound);
        \\    assert!(fs::remove_dir_all(&plain).is_err());
        \\    assert_eq!(fs::read(&plain).unwrap().len(), 4usize);
        \\    let alias = base.join("tree/nested/alias");
        \\    assert!(fs::symlink_metadata(&alias).unwrap().is_symlink());
        \\    assert!(fs::metadata(&alias).unwrap().is_dir());
        \\    assert_eq!(fs::canonicalize(alias.join("keep")).unwrap(), base.join("target/keep"));
        \\    let mut links = 0usize;
        \\    for entry in fs::read_dir(base.join("tree/nested")).unwrap() {{
        \\        if entry.unwrap().file_type().unwrap().is_symlink() {{ links += 1; }}
        \\    }}
        \\    assert_eq!(links, 1usize);
        \\    fs::remove_dir_all(base.join("root_link")).unwrap();
        \\    fs::remove_dir_all(base.join("trailing_link///")).unwrap();
        \\    fs::remove_dir_all(base.join("tree")).unwrap();
        \\    assert!(!base.join("tree").exists());
        \\    assert!(!base.join("root_link").exists());
        \\    assert_eq!(fs::read(base.join("target/keep")).unwrap().len(), 8usize);
        \\}}
    , .{path});
    defer gpa.free(src);
    try run(src);
}

test "remove tree pins relative parents and refuses final dot components" {
    if (comptime @import("builtin").os.tag != .linux or @import("builtin").cpu.arch != .x86_64) return error.SkipZigTest;
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "prefix/tree/nested");
    try tmp.dir.writeFile(io, .{ .sub_path = "prefix/tree/nested/data", .data = "remove" });
    try tmp.dir.createDirPath(io, "guard/child");
    try tmp.dir.writeFile(io, .{ .sub_path = "guard/keep", .data = "guard retained" });
    try tmp.dir.writeFile(io, .{ .sub_path = "guard/child/keep", .data = "child retained" });
    const path = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(path);
    const cwd = try std.Io.Dir.cwd().realPathFileAlloc(io, ".", gpa);
    defer gpa.free(cwd);
    const relative = try std.fs.path.relativeAlloc(gpa, cwd, null, cwd, path);
    defer gpa.free(relative);
    const src = try std.fmt.allocPrint(gpa,
        \\use std::fs;
        \\#[test] fn check() {{
        \\    let base = std::path::Path::new("{s}");
        \\    fs::remove_dir_all(base.join("prefix//tree///")).unwrap();
        \\    assert!(!base.join("prefix/tree").exists());
        \\    assert!(base.join("prefix").is_dir());
        \\    assert!(fs::remove_dir_all(base.join("guard/.")).is_err());
        \\    assert_eq!(fs::read(base.join("guard/keep")).unwrap(), b"guard retained");
        \\    assert_eq!(fs::read(base.join("guard/child/keep")).unwrap(), b"child retained");
        \\    assert!(fs::remove_dir_all(base.join("guard/child/..")).is_err());
        \\    assert_eq!(fs::read(base.join("guard/keep")).unwrap(), b"guard retained");
        \\    assert_eq!(fs::read(base.join("guard/child/keep")).unwrap(), b"child retained");
        \\}}
    , .{relative});
    defer gpa.free(src);
    try run(src);
}

const RemoveTreeSwap = struct {
    const Kind = enum { descendant_symlink, parent_symlink, disappearing_child };
    dir: std.Io.Dir,
    kind: Kind,
    events: u32 = 0,
    parent_fd: i32 = -1,
    allow_file: u64 = 0,
    mutation_result: i64 = 0,
    child_result: ?i64 = null,

    // The recurse call is the event: getdents64 has returned "child", but the
    // real helper has not opened it. Every mutation stays inside the tmpDir.
    fn before(self: *@This(), parent: u64, path: [*:0]const u8, allow_file: u64) callconv(.c) u64 {
        if (!std.mem.eql(u8, std.mem.span(path), "child")) return 0;
        self.events += 1;
        self.parent_fd = @intCast(parent);
        self.allow_file = allow_file;
        if (self.events != 1) return @bitCast(@as(i64, -5));
        const linux = std.os.linux;
        const rc = switch (self.kind) {
            .descendant_symlink, .disappearing_child => linux.renameat(self.parent_fd, path, self.dir.handle, "moved"),
            .parent_symlink => linux.renameat(self.dir.handle, "tree", self.dir.handle, "moved"),
        };
        self.mutation_result = @bitCast(rc);
        if (self.mutation_result < 0) return rc;
        const link = switch (self.kind) {
            .descendant_symlink => linux.symlinkat("../outside", self.parent_fd, path),
            .parent_symlink => linux.symlinkat("outside", self.dir.handle, "tree"),
            .disappearing_child => 0,
        };
        self.mutation_result = @bitCast(@as(u64, link));
        return link;
    }

    fn after(self: *@This(), path: [*:0]const u8, rc: u64) callconv(.c) void {
        if (std.mem.eql(u8, std.mem.span(path), "child")) self.child_result = @bitCast(rc);
    }
};

test "remove tree JIT replays descendant and opened parent swaps and disappearing children" {
    if (comptime @import("builtin").os.tag != .linux or @import("builtin").cpu.arch != .x86_64) return error.SkipZigTest;
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    const ssa = @import("../../ir/ssa/mod.zig");
    const opt = @import("../../ir/opt.zig");
    const jit = @import("../../codegen/jit.zig");
    var event: RemoveTreeSwap = undefined;
    var module: ssa.Module = .{};
    defer module.deinit(gpa);
    // Replace only recurse FnId. Both the root and every child execute the
    // unchanged production helper; the wrapper runs one synchronous mutation.
    const helper = try module.addFunction(gpa, try @import("../runtime_helpers/filesystem.zig").emitLinuxRemoveTree(gpa, 1));
    var b = try ssa.SsaBuilder.init(gpa, "remove_tree_interleave", &.{ .u64, .ptr, .u64 }, .u64);
    defer b.deinit();
    b.switchToBlock(try b.createBlock());
    try b.sealBlock(0);
    const parent = try b.param(0);
    const path = try b.param(1);
    const allow_file = try b.param(2);
    const state = try b.constU64(@intFromPtr(&event));
    const mutation = try b.callIndirect(try b.constU64(@intFromPtr(&RemoveTreeSwap.before)), .u64, &.{ state, parent, path, allow_file });
    const failed = try b.createBlock();
    const proceed = try b.createBlock();
    try b.branch(try b.cmp(.cmp_lt, mutation, try b.constU64(0)), failed, proceed);
    b.switchToBlock(failed);
    try b.sealBlock(failed);
    try b.ret(mutation);
    b.switchToBlock(proceed);
    try b.sealBlock(proceed);
    const rc = try b.call(helper, .u64, &.{ parent, path, allow_file });
    _ = try b.callIndirect(try b.constU64(@intFromPtr(&RemoveTreeSwap.after)), .void, &.{ state, path, rc });
    try b.ret(rc);
    try std.testing.expectEqual(1, try module.addFunction(gpa, try b.finish()));
    _ = try opt.optimizeModule(gpa, &module);
    try opt.validateModule(gpa, &module);
    var compiled = try jit.HostBackend.compileModule(gpa, &module, .native);
    defer compiled.deinit(gpa);
    var arena = try jit.JitArena.load(gpa, &compiled);
    defer arena.deinit();

    for (std.enums.values(RemoveTreeSwap.Kind)) |kind| {
        errdefer std.debug.print("remove tree swap: {s}\n", .{@tagName(kind)});
        var tmp = std.testing.tmpDir(.{});
        defer tmp.cleanup();
        try tmp.dir.createDirPath(io, "outside/child");
        try tmp.dir.writeFile(io, .{ .sub_path = "outside/keep", .data = "\x00external sentinel\xff" });
        try tmp.dir.writeFile(io, .{ .sub_path = "outside/child/data", .data = "external child" });
        try tmp.dir.createDirPath(io, "tree/child");
        try tmp.dir.writeFile(io, .{ .sub_path = "tree/child/data", .data = "original child" });
        event = .{ .dir = tmp.dir, .kind = kind };
        const result: i64 = @bitCast(try arena.call3(helper, @intCast(tmp.dir.handle), @intFromPtr(@as([*:0]const u8, "tree")), 0));
        try std.testing.expectEqual(@as(i64, 0), event.mutation_result);
        try std.testing.expectEqual(@as(u32, 1), event.events);
        try std.testing.expectEqual(@as(u64, 1), event.allow_file);
        try std.testing.expectEqual(@as(?i64, if (kind == .disappearing_child) -2 else 0), event.child_result);
        // The opened directory descriptor must close on success and error.
        try std.testing.expectEqual(@as(i64, -9), @as(i64, @bitCast(std.os.linux.fcntl(event.parent_fd, std.os.linux.F.GETFD, 0))));
        const sentinel = try tmp.dir.readFileAlloc(io, "outside/keep", gpa, .limited(64));
        defer gpa.free(sentinel);
        try std.testing.expectEqualStrings("\x00external sentinel\xff", sentinel);
        const external_child = try tmp.dir.readFileAlloc(io, "outside/child/data", gpa, .limited(64));
        defer gpa.free(external_child);
        try std.testing.expectEqualStrings("external child", external_child);
        if (kind == .parent_symlink) {
            try std.testing.expectEqual(@as(i64, -20), result); // unlinkat(AT_REMOVEDIR) refuses the replacement symlink.
            var link: [32]u8 = undefined;
            try std.testing.expectEqualStrings("outside", link[0..try tmp.dir.readLink(io, "tree", &link)]);
            var moved = try tmp.dir.openDir(io, "moved", .{ .iterate = true });
            defer moved.close(io);
            var entries = moved.iterate();
            try std.testing.expect((try entries.next(io)) == null);
        } else {
            try std.testing.expectEqual(@as(i64, 0), result);
            try std.testing.expectError(error.FileNotFound, tmp.dir.statFile(io, "tree", .{ .follow_symlinks = false }));
            const original = try tmp.dir.readFileAlloc(io, "moved/data", gpa, .limited(64));
            defer gpa.free(original);
            try std.testing.expectEqualStrings("original child", original);
        }
    }
}

test "child polling, termination and cached exit status" {
    try run(
        \\use std::process::Command;
        \\#[test] fn check() {
        \\    let mut sleeper = Command::new("/bin/sleep").arg("10").spawn().unwrap();
        \\    assert!(sleeper.id() > 0);
        \\    assert!(sleeper.try_wait().unwrap().is_none());
        \\    sleeper.kill().unwrap();
        \\    assert!(!sleeper.wait().unwrap().success());
        \\    assert!(!sleeper.try_wait().unwrap().unwrap().success());
        \\    sleeper.kill().unwrap();
        \\    let mut child = Command::new("/usr/bin/true").spawn().unwrap();
        \\    assert!(child.wait().unwrap().success());
        \\    assert!(child.try_wait().unwrap().unwrap().success());
        \\}
    );
}

test "swarm21c reverse byte iterator ordering and prefix exhaustion" {
    try run(
        \\use std::cmp::Ordering;
        \\fn canonical(bytes: &[u8], modulus: &[u8]) -> bool {
        \\    bytes.iter().rev().lt(modulus.iter().rev())
        \\}
        \\#[test] fn ordering() {
        \\    let a: &[u8] = b"za";
        \\    let b: &[u8] = b"ab";
        \\    let short: &[u8] = b"a";
        \\    assert!(canonical(a, b));
        \\    assert!(!canonical(a, a));
        \\    assert!(!canonical(b, a));
        \\    assert!(canonical(short, a));
        \\    assert!(a.iter().rev().gt(short.iter().rev()));
        \\    assert!(a.iter().rev().ge(a.iter().rev()));
        \\    assert!(a.iter().rev().le(a.iter().rev()));
        \\    assert!(a.iter().rev().eq(a.iter().rev()));
        \\    assert!(a.iter().rev().ne(b.iter().rev()));
        \\    assert_eq!(a.iter().rev().cmp(b.iter().rev()), Ordering::Less);
        \\    assert_eq!(b.iter().rev().partial_cmp(a.iter().rev()).unwrap(), Ordering::Greater);
        \\    assert!(a.iter().gt(b.iter()));
        \\    assert!((1..3).lt(1..4));
        \\    assert!([1, 2].into_iter().le([1, 3]));
        \\    let v = vec![1, 2, 3];
        \\    assert!(v.iter().take(2).lt(v.iter()));
        \\}
    );
}

test "swarm21c integer bit counts across register widths" {
    inline for (.{ "u8", "u16", "u32", "u64", "usize", "u128", "i32", "i64", "i128" }, .{ 8, 16, 32, 64, 64, 128, 32, 64, 128 }) |ty, width| {
        const bits = std.fmt.comptimePrint("{d}", .{width});
        const powers = if (ty[0] == 'u')
            "assert!(!zero.is_power_of_two()); assert!(four.is_power_of_two()); assert!(!three.is_power_of_two()); assert_eq!(three.next_power_of_two(), four); assert_eq!(zero.next_power_of_two(), 1);"
        else
            "";
        errdefer std.debug.print("integer type {s}\n", .{ty});
        try run("#[test] fn counts() { let zero: " ++ ty ++ " = 0; let four: " ++ ty ++ " = 4; let three: " ++ ty ++ " = 3; let bits: u32 = " ++ bits ++ ";" ++ powers ++
            \\    assert_eq!(zero.leading_zeros(), bits);
            \\    assert_eq!(zero.trailing_zeros(), bits);
            \\    assert_eq!(four.leading_zeros(), bits - 3);
            \\    assert_eq!(four.trailing_zeros(), 2);
            \\    assert_eq!(three.count_ones(), 2);
            \\    assert_eq!(three.count_zeros(), bits - 2);
            \\    assert_eq!((!three).leading_ones(), bits - 2);
            \\    assert_eq!(three.trailing_ones(), 2);
            \\}
        );
    }
    try run(
        \\#[test] fn wide() {
        \\    let hi = 1u128 << 91;
        \\    assert!(hi.is_power_of_two());
        \\    assert_eq!((hi - 1).next_power_of_two(), hi);
        \\    assert_eq!(hi.trailing_zeros(), 91);
        \\    assert_eq!(hi.leading_zeros(), 36);
        \\    assert_eq!((hi | 3).count_ones(), 3);
        \\}
    );
}

test "swarm21c hasher writes update state and finish is repeatable" {
    try run(
        \\use std::collections::hash_map::RandomState;
        \\use std::hash::{BuildHasher, Hasher};
        \\#[test] fn hash() {
        \\    let mut h = RandomState::new().build_hasher();
        \\    let empty = h.finish();
        \\    h.write_u64(123);
        \\    let first = h.finish();
        \\    assert!(first != empty);
        \\    h.write(b"abc");
        \\    assert!(first != h.finish());
        \\    assert_eq!(h.finish(), h.finish());
        \\}
    );
}

test "swarm21c default locks and duration arithmetic" {
    try run(
        \\use std::sync::{Mutex, RwLock};
        \\use std::time::Duration;
        \\#[test] fn defaults() {
        \\    let m: Mutex<u32> = Mutex::default();
        \\    let l: RwLock<u32> = RwLock::default();
        \\    assert_eq!(*m.lock().unwrap(), 0);
        \\    assert_eq!(*l.read().unwrap(), 0);
        \\    let d = Duration::from_secs(1);
        \\    assert!(!d.is_zero());
        \\    assert!(d.checked_sub(d).unwrap().is_zero());
        \\    let twice = d.checked_add(d).unwrap();
        \\    assert!(d.checked_sub(twice).is_none());
        \\    assert!(d.saturating_sub(twice).is_zero());
        \\    assert_eq!(d.saturating_add(d).as_secs(), 2);
        \\}
    );
}

test "swarm21c ASCII mapping, comparison and nonoverlapping matches" {
    try run(
        \\#[test] fn text() {
        \\    let s = "Ab!Ab";
        \\    assert_eq!(s.to_ascii_lowercase(), "ab!ab");
        \\    assert_eq!(s.to_ascii_uppercase(), "AB!AB");
        \\    assert_eq!(s.to_uppercase(), "AB!AB");
        \\    assert!(s.eq_ignore_ascii_case("aB!aB"));
        \\    assert!(!s.eq_ignore_ascii_case("aB"));
        \\    assert!(!s.eq_ignore_ascii_case("aB?aB"));
        \\    assert_eq!(s.matches("Ab").next().unwrap(), "Ab");
        \\    assert_eq!("aaaaa".matches("aa").count(), 2);
        \\    let bytes: &[u8] = b"Az";
        \\    let lower = bytes.to_ascii_lowercase();
        \\    assert_eq!(lower[0], b'a');
        \\    assert!(lower.eq_ignore_ascii_case(bytes));
        \\    assert_eq!(lower.to_ascii_uppercase()[1], b'Z');
        \\}
    );
}

test "swarm21c retain compacts maps and preserves value mutations" {
    inline for (.{ "HashMap", "BTreeMap" }) |map| {
        try run("use std::collections::" ++ map ++ "; #[test] fn compact() { let mut m: " ++ map ++ "<u32, u32> = " ++ map ++ "::new();" ++
            \\    m.insert(1, 10);
            \\    m.insert(2, 20);
            \\    m.insert(3, 30);
            \\    m.retain(|k, v| { *v += 1; *k != 2 });
            \\    assert_eq!(m.len(), 2);
            \\    assert!(m.get(&2).is_none());
            \\    assert_eq!(*m.get(&3).unwrap(), 31);
            \\}
        );
    }
}

test "swarm21c ordered removal, deque retention and fallible capacity" {
    try run(
        \\use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};
        \\#[test] fn collections() {
        \\    let mut tree: BTreeMap<u32, u32> = BTreeMap::new();
        \\    tree.insert(5, 50);
        \\    tree.insert(1, 10);
        \\    let (k, v) = tree.pop_first().unwrap();
        \\    assert_eq!(k, 1);
        \\    assert_eq!(v, 10);
        \\    let mut set: BTreeSet<u32> = BTreeSet::new();
        \\    set.insert(7);
        \\    set.insert(3);
        \\    set.insert(5);
        \\    set.retain(|x| *x != 3);
        \\    assert_eq!(set.pop_first().unwrap(), 5);
        \\    let mut hash: HashSet<u32> = HashSet::new();
        \\    hash.insert(4);
        \\    hash.insert(6);
        \\    hash.retain(|x| *x == 6);
        \\    assert_eq!(hash.len(), 1);
        \\    assert!(hash.contains(&6));
        \\    let mut q: VecDeque<u32> = VecDeque::new();
        \\    q.push_back(1);
        \\    q.push_back(2);
        \\    q.push_back(3);
        \\    q.pop_front();
        \\    q.retain(|x| *x > 2);
        \\    assert_eq!(q.pop_front().unwrap(), 3);
        \\    assert!(q.is_empty());
        \\    let mut buf: Vec<u8> = Vec::new();
        \\    buf.try_reserve_exact(17).unwrap();
        \\    assert!(buf.capacity() >= 17);
        \\    buf.try_reserve(50).unwrap();
        \\    assert!(buf.capacity() >= 50);
        \\}
    );
}

test "swarm21c mixed-width reversed slice iterator lt, u128 div_ceil, and IPv4 predicates" {
    try run(
        \\use std::net::UdpSocket;
        \\#[test] fn check() {
        \\    let mut modulus = [0xff; 32];
        \\    modulus[0] = 0xed;
        \\    modulus[31] = 0x7f;
        \\    let mut bytes = [0xffu8; 32];
        \\    bytes[0] = 0xec;
        \\    bytes[31] = 0x7f;
        \\    assert!(bytes.iter().rev().lt(modulus.iter().rev()));
        \\    bytes[0] = 0xed;
        \\    assert!(!bytes.iter().rev().lt(modulus.iter().rev()));
        \\    assert!(bytes.iter().rev().le(modulus.iter().rev()));
        \\    assert_eq!((10u128).div_ceil(3u128), 4u128);
        \\    assert_eq!((9u128).div_ceil(3u128), 3u128);
        \\    let s = UdpSocket::bind("127.0.0.1:0").unwrap();
        \\    let ip = s.local_addr().unwrap().ip();
        \\    assert!(ip.is_loopback());
        \\    assert!(!ip.is_unspecified());
        \\    assert!(!ip.is_multicast());
        \\}
    );
}

test {
    _ = @import("swarm21f_tests/mod.zig");
}
