const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;

/// Persistent batch executor for callers supplying compiled SFI images.
pub const sfi_test_runner = @import("../accel/mod.zig").sfi_test_runner;

const Io = std.Io;
const valid_store = @import("../valid_store.zig");
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const common = @import("common.zig");
const diagnose = @import("common.zig").diagnose;
const readManifest = @import("common.zig").readManifest;
const Bytes = @import("common.zig").Bytes;
const eq = @import("common.zig").eq;
const Target = @import("target.zig").Target;
const absolute = @import("build_cmd.zig").absolute;
const emitBuild = @import("build_cmd.zig").emitBuild;

const jit = @import("../codegen/jit.zig");
const NativeLinks = jit.JitArena.NativeLinks;
const Watch = @import("../store/linux_watch.zig").Watch;

/// Search only directories supplied by the caller. Cargo links values are
/// names, never paths. Do not guess among stale target/build directories.
pub fn nativeLibraries(tmp: Allocator, io: Io, environ: std.process.Environ, names_from_cargo: []const Bytes, explicit: []const Bytes, watch: ?*Watch) !NativeLinks {
    var libs: std.ArrayList(NativeLinks.Library) = .empty;
    for (explicit) |path| {
        const filename = if (std.fs.path.isAbsolute(path)) try tmp.dupeSentinel(u8, path, 0) else try std.fmt.allocPrintSentinel(tmp, "./{s}", .{path}, 0);
        try libs.append(tmp, .{ .path = filename });
    }
    if (names_from_cargo.len == 0) return .{ .libraries = libs.items };
    const darwin = builtin.os.tag.isDarwin();
    const search = workspace.lookupEnv(environ, if (darwin) "DYLD_LIBRARY_PATH" else "LD_LIBRARY_PATH") orelse return .{ .libraries = libs.items };
    const suffix = if (darwin) ".dylib" else ".so";
    names: for (names_from_cargo) |name| {
        if (name.len == 0) continue;
        for (name) |c| {
            if (!std.ascii.isAlphanumeric(c) and c != '-' and c != '_' and c != '.') continue :names;
        }
        const filename = try std.fmt.allocPrint(tmp, "lib{s}{s}", .{ name, suffix });
        for (libs.items) |lib| {
            if (eq(std.fs.path.basename(lib.path), filename)) continue :names;
        }
        var dirs = std.mem.tokenizeScalar(u8, search, ':');
        while (dirs.next()) |dir| {
            if (!std.fs.path.isAbsolute(dir)) continue;
            const path = try std.fs.path.joinZ(tmp, &.{ dir, filename });
            // Arm before probing: a missing, higher-priority candidate can
            // be created while this invocation uses a later directory.
            if (watch) |w| try w.path(path);
            if (!try workspace.pathExists(io, path)) {
                tmp.free(path);
                continue;
            }
            try libs.append(tmp, .{ .path = path });
            break;
        }
    }
    return .{ .libraries = libs.items };
}

test "watch rechecks native search order when a missing library appears" {
    if (builtin.os.tag != .linux) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try dir.dir.createDirPath(t.io, "first");
    try dir.dir.createDirPath(t.io, "second");
    try dir.dir.writeFile(t.io, .{ .sub_path = "second/libsample.so", .data = "" });
    const root = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const env = try std.fmt.allocPrintSentinel(a, "LD_LIBRARY_PATH={s}/first:{s}/second", .{ root, root }, 0);
    const environ: std.process.Environ = .{ .block = .{ .slice = &.{env.ptr} } };
    var watch = try Watch.init(t.allocator);
    defer watch.deinit();
    const before = try nativeLibraries(a, t.io, environ, &.{"sample"}, &.{}, &watch);
    try t.expect(std.mem.endsWith(u8, before.libraries[0].path, "/second/libsample.so"));
    try t.expect(!try watch.changed());
    try dir.dir.writeFile(t.io, .{ .sub_path = "first/libsample.so", .data = "" });
    try t.expect(try watch.changed());
    const after = try nativeLibraries(a, t.io, environ, &.{"sample"}, &.{}, &watch);
    try t.expect(std.mem.endsWith(u8, after.libraries[0].path, "/first/libsample.so"));
}

pub fn linkError(links: *const NativeLinks, err: anyerror) anyerror {
    if (links.missing) |symbol| return diagnose("unresolved native symbol '{s}'; use --native-lib <path> to supply its shared library", .{symbol});
    if (err == error.NativeLibraryLoadFailed and comptime jit.test_supported) {
        const reason = if (std.c.dlerror()) |msg| std.mem.span(msg) else "dynamic loader error";
        return diagnose("cannot load native library '{s}': {s}", .{ links.libraries[links.opened].path, reason });
    }
    return err;
}

/// A test process starts with zeroed runtime slots. Fold only slots whose
/// installer is absent from the complete module, before inlining and DCE.
/// This removes unreachable host calls, without treating externs as pure.
pub fn specializeRuntime(out: *@import("../sema/lower.zig").LoweredModule) void {
    const runtime = @import("../sema/runtime_helpers/common.zig");
    const ssa = @import("../ir/ssa/mod.zig");
    const symbols = &out.module.extern_sym_map;
    const no_catcher = !symbols.contains("_setjmp");
    const single_thread = !symbols.contains("pthread_getspecific");
    var may_stream = false;
    for (out.module.functions.items) |*f| {
        const ops = f.insts.items(.op);
        if (!may_stream and out.vec_extend_fn != null)
            may_stream = std.mem.findScalar(ssa.Op, ops, .fn_ptr) != null;
        if ((!no_catcher and !single_thread) or std.mem.findScalar(ssa.Op, ops, .global_addr) == null) continue;
        const lhs = f.insts.items(.lhs);
        for (ops, 0..) |op, i| {
            if (op != .load64 or f.insts.items(.rhs)[i] != 0 or ops[lhs[i]] != .global_addr) continue;
            const slot = lhs[lhs[i]];
            if ((no_catcher and slot == runtime.CATCH_TOP_OFF) or (single_thread and slot == runtime.ALLOC_TLS_GET_FN_OFF))
                f.insts.set(i, ssa.Inst.makeConst(.u64, 0));
        }
    }
    // A text writer stores a function pointer in its frame. Without one,
    // the shared Vec extension helper can only be writing to a byte buffer.
    if (!may_stream) {
        const extend = out.vec_extend_fn orelse return;
        const f = &out.module.functions.items[extend];
        const ops = f.insts.items(.op);
        for (ops, f.insts.items(.rhs), 0..) |op, rhs, i| {
            if (op == .cmp_eq and ops[rhs] == .const_u64 and
                f.constValueAt(rhs) == @import("../sema/runtime_helpers/vector.zig").TextWriter.marker)
                f.insts.set(i, ssa.Inst.makeConst(.i1, 0));
        }
    }
}

const TestExit = enum(u8) { invocation_failed = 101, timeout, pass, fail };

/// Runs each test in its own process, one at a time. A native fault must not
/// take down the harness or count as an expected panic. The child inherits
/// the compiled image, argv and descriptors. Its timer can only interrupt the
/// JIT thread, never a parked compiler worker.
///
/// A fork copies page tables in proportion to the compiler's memory. If
/// another test follows, its child is forked while the current test runs. It
/// gets its test, and starts its timer, only after the current child is reaped.
pub const TestRunner = struct {
    arena: *const jit.JitArena,
    timeout_ms: u32,
    spare: ?Spare = null,

    const Job = extern struct { id: u32, should_panic: bool };
    const Spare = struct {
        pid: std.c.pid_t,
        gate: [2]std.c.fd_t,

        // The child exits if the gate closes before it receives a test.
        fn close(self: Spare) void {
            for (self.gate) |fd| _ = std.c.close(fd);
        }
    };

    pub fn run(self: *TestRunner, id: u32, should_panic: bool, more: bool) !@import("../report/mod.zig").TestStatus {
        if (comptime !jit.test_supported) return error.UnsupportedPlatform;
        const pid = try self.start(.{ .id = id, .should_panic = should_panic });
        if (more) self.spare = self.prepare();
        const status = try reap(pid);
        if (status & 0x7f != 0) return .fail;
        return switch (status >> 8) {
            @backingInt(TestExit.invocation_failed) => error.TestInvocationFailed,
            @backingInt(TestExit.timeout) => .timeout,
            @backingInt(TestExit.pass) => .pass,
            else => .fail,
        };
    }

    pub fn deinit(self: *TestRunner) void {
        if (comptime !jit.test_supported) return;
        const spare = self.spare orelse return;
        self.spare = null;
        spare.close();
        _ = reap(spare.pid) catch |err| std.log.err("cannot reap an unused test process: {s}", .{@errorName(err)});
    }

    fn start(self: *TestRunner, job: Job) !std.c.pid_t {
        if (self.spare) |spare| {
            self.spare = null;
            // The read end is still open here, so this cannot raise SIGPIPE.
            const sent = while (true) {
                const n = std.c.write(spare.gate[1], std.mem.asBytes(&job), @sizeOf(Job));
                if (n >= 0 or std.c.errno(n) != .INTR) break n;
            };
            spare.close();
            if (sent == @sizeOf(Job)) return spare.pid;
            _ = try reap(spare.pid);
            return error.TestInvocationFailed;
        }
        const pid = std.c.fork();
        if (pid < 0) return error.ForkFailed;
        if (pid == 0) self.child(job);
        return pid;
    }

    /// Null is not a failure: the next run then forks its own child, and
    /// reports the error if the system still refuses.
    fn prepare(self: *const TestRunner) ?Spare {
        var gate: [2]std.c.fd_t = undefined;
        if (std.c.pipe(&gate) != 0) return null;
        const pid = std.c.fork();
        if (pid == 0) {
            _ = std.c.close(gate[1]);
            var job: Job = undefined;
            while (true) {
                const n = std.c.read(gate[0], std.mem.asBytes(&job), @sizeOf(Job));
                if (n == @sizeOf(Job)) break;
                if (n >= 0 or std.c.errno(n) != .INTR) std.c._exit(0);
            }
            _ = std.c.close(gate[0]);
            self.child(job);
        }
        const spare: Spare = .{ .pid = pid, .gate = gate };
        if (pid > 0) return spare;
        spare.close();
        return null;
    }

    fn child(self: *const TestRunner, job: Job) noreturn {
        const outcome = self.arena.callTestWithTimeout(job.id, self.timeout_ms) catch std.c._exit(@backingInt(TestExit.invocation_failed));
        if (outcome == .timed_out) std.c._exit(@backingInt(TestExit.timeout));
        const ok = if (job.should_panic) outcome == .panicked else outcome == .passed;
        std.c._exit(@backingInt(if (ok) TestExit.pass else TestExit.fail));
    }

    fn reap(pid: std.c.pid_t) !c_int {
        var status: c_int = 0;
        while (std.c.waitpid(pid, &status, 0) < 0) {
            if (std.c.errno(-1) != .INTR) return error.WaitFailed;
        }
        return status;
    }
};

// Cargo metadata must agree between compile-time env! and the guest's envp.
// Keep copies of the old values since setenv can invalidate getenv pointers.
pub const TestEnv = struct {
    const Variable = struct { key: [:0]const u8, value: [:0]const u8, old: ?[:0]const u8 };
    const EnvPtr = ?[*:0]const u8;
    const windows = builtin.os.tag == .windows;
    extern "c" fn setenv(name: [*:0]const u8, value: [*:0]const u8, overwrite: c_int) c_int;
    extern "c" fn unsetenv(name: [*:0]const u8) c_int;
    extern "c" fn _putenv_s(name: [*:0]const u8, value: [*:0]const u8) c_int;

    storage: std.heap.ArenaAllocator.State = .init,
    variables: std.ArrayList(Variable) = .empty,
    outputs: std.ArrayList(Bytes) = .empty,
    temp_dir: ?Bytes = null,
    pending: ?Target.Package = null,
    has_integration_tests: bool = false,
    environ: std.process.Environ = .empty,
    io: Io,

    fn change(key: [:0]const u8, value: ?[:0]const u8) !void {
        const rc = if (windows)
            _putenv_s(key.ptr, if (value) |v| v.ptr else "")
        else if (value) |v| setenv(key.ptr, v.ptr, 1) else unsetenv(key.ptr);
        if (rc != 0) return error.CargoEnvironmentFailed;
    }

    fn put(self: *TestEnv, tmp: Allocator, name: Bytes, value: Bytes) !void {
        if (value.len == 0) return;
        if (std.mem.findAny(u8, name, "=\x00") != null or std.mem.findScalar(u8, value, 0) != null)
            return error.InvalidCargoEnvironment;
        const key = try tmp.dupeSentinel(u8, name, 0);
        const v = try tmp.dupeSentinel(u8, value, 0);
        const old = if (std.c.getenv(key.ptr)) |p| try tmp.dupeSentinel(u8, std.mem.span(p), 0) else null;
        try self.variables.ensureUnusedCapacity(tmp, 1);
        try change(key, v);
        self.variables.appendAssumeCapacity(.{ .key = key, .value = v, .old = old });
    }

    pub fn deinit(self: *TestEnv, gpa: Allocator) void {
        while (self.variables.pop()) |v| change(v.key, v.old) catch |err|
            std.log.err("cannot restore {s}: {s}", .{ v.key, @errorName(err) });
        for (self.outputs.items) |output| Io.Dir.deleteFileAbsolute(self.io, output) catch |err| {
            if (err != error.FileNotFound) std.log.err("cannot remove {s}: {s}", .{ output, @errorName(err) });
        };
        if (self.temp_dir) |dir| Io.Dir.deleteDirAbsolute(self.io, dir) catch |err|
            std.log.err("cannot remove {s}: {s}", .{ dir, @errorName(err) });
        self.storage.promote(gpa).deinit();
    }

    pub fn merged(self: TestEnv, tmp: Allocator, original: []const EnvPtr) ![]const EnvPtr {
        if (!windows and self.variables.items.len == 0) return original;
        var env = try self.environ.createMap(tmp);
        defer env.deinit();
        for (self.variables.items) |v| try env.put(v.key, v.value);
        return (try env.createPosixBlock(tmp, .{})).slice;
    }

    pub fn init(gpa: Allocator, io: Io, path: Bytes, environ: std.process.Environ, list: bool) !TestEnv {
        var self: TestEnv = .{ .environ = environ, .io = io };
        if (valid_store.parseValId(path) != null or !try workspace.pathExists(io, path)) return self;
        errdefer self.deinit(gpa);
        {
            var arena = self.storage.promote(gpa);
            defer self.storage = arena.state;
            const tmp = arena.allocator();
            const full = try Io.Dir.cwd().realPathFileAlloc(io, path, tmp);
            const directory = (try Io.Dir.cwd().statFile(io, full, .{})).kind == .directory;
            var parent: ?Bytes = if (directory) full else std.fs.path.dirname(full);
            var under_tests = false;
            while (parent) |dir| : (parent = std.fs.path.dirname(dir)) {
                under_tests = under_tests or eq(std.fs.path.basename(dir), "tests");
                if (!try workspace.pathExists(io, try std.fs.path.join(tmp, &.{ dir, "Cargo.toml" }))) continue;
                const data = try readManifest(tmp, io, dir);
                try self.put(tmp, "CARGO_MANIFEST_DIR", dir);
                try self.put(tmp, "CARGO_PKG_NAME", data.package.name);
                try self.put(tmp, "CARGO_PKG_VERSION", data.package.version);
                if (list) break;
                const pkg: Target.Package = .{ .dir = dir, .data = data };
                const tests = try std.fs.path.join(tmp, &.{ dir, "tests" });
                self.pending = pkg;
                self.has_integration_tests = under_tests or data.tests.items.len != 0 or
                    (try workspace.pathExists(io, tests) and (try Io.Dir.cwd().statFile(io, tests, .{})).kind == .directory);
                break;
            }
        }
        return self;
    }

    pub fn discover(self: *TestEnv, gpa: Allocator, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, extra_deps: []const workspace.DepSpec, release: bool) !void {
        const pkg = self.pending orelse return;
        const item_files = res.items.items(.file_id);
        const file_paths = ws.files.items(.path);
        const file_srcs = ws.files.items(.src);
        var need_bins = false;
        // Entries follow file order. Scan each source once, not once per test.
        var scanned: u32 = workspace.NONE;
        for (res.test_items.items) |entry| {
            if (entry.ignored) continue;
            const fi = item_files[entry.item_id];
            if (fi == scanned) continue;
            scanned = fi;
            const fpath = ws.interner.get(file_paths[fi]);
            if (std.mem.find(u8, file_srcs[fi], "CARGO_BIN_EXE_") != null) {
                need_bins = true;
                break;
            }
            if (self.has_integration_tests and (std.mem.indexOf(u8, fpath, "/tests/") != null or std.mem.indexOf(u8, fpath, "\\tests\\") != null)) {
                need_bins = true;
                break;
            }
        }
        if (!need_bins) return;
        var arena = self.storage.promote(gpa);
        defer self.storage = arena.state;
        try self.binaries(gpa, arena.allocator(), pkg, extra_deps, release);
        self.pending = null;
    }

    fn binaries(self: *TestEnv, gpa: Allocator, tmp: Allocator, pkg: Target.Package, extra_deps: []const workspace.DepSpec, release: bool) !void {
        var bin_deps: std.ArrayList(workspace.DepSpec) = .empty;
        try bin_deps.appendSlice(tmp, extra_deps);
        const lib_src: ?Bytes = if (pkg.data.lib_path) |rel|
            try std.fs.path.join(tmp, &.{ pkg.dir, rel })
        else
            try workspace.implicitSource(tmp, self.io, pkg.dir, "src/lib");
        if (lib_src) |lib_path| {
            if (try workspace.pathExists(self.io, lib_path)) {
                const raw_name = pkg.data.lib_name orelse pkg.data.package.name;
                if (raw_name.len != 0) {
                    const lib_name = try tmp.dupe(u8, raw_name);
                    std.mem.replaceScalar(u8, lib_name, '-', '_');
                    const exists = for (bin_deps.items) |d| {
                        if (eq(d.name, lib_name)) break true;
                    } else false;
                    if (!exists) try bin_deps.append(tmp, .{ .name = lib_name, .path = lib_path });
                }
            }
        }
        for (pkg.data.bins.items) |entry| {
            const src = try pkg.binary(tmp, self.io, entry);
            const name = if (entry.name.len != 0) entry.name else std.fs.path.stem(src);
            try self.buildBin(gpa, tmp, name, src, bin_deps.items, release);
        }
        if (pkg.data.bins.items.len == 0 and pkg.data.package.name.len != 0) {
            if (try workspace.implicitSource(tmp, self.io, pkg.dir, "src/main")) |src|
                try self.buildBin(gpa, tmp, pkg.data.package.name, src, bin_deps.items, release);
        }
        const base = try std.fs.path.join(tmp, &.{ pkg.dir, "src", "bin" });
        var dir = Io.Dir.openDirAbsolute(self.io, base, .{ .iterate = true }) catch |err| switch (err) {
            error.FileNotFound => return,
            else => return err,
        };
        defer dir.close(self.io);
        var it = dir.iterate();
        while (try it.next(self.io)) |entry| {
            if (entry.kind == .directory or !workspace.isSource(entry.name)) continue;
            const src = try std.fs.path.join(tmp, &.{ base, entry.name });
            try self.buildBin(gpa, tmp, std.fs.path.stem(src), src, bin_deps.items, release);
        }
    }

    fn buildBin(self: *TestEnv, gpa: Allocator, tmp: Allocator, name: Bytes, src: Bytes, bin_deps: []const workspace.DepSpec, release: bool) !void {
        const key = try std.fmt.allocPrint(tmp, "CARGO_BIN_EXE_{s}", .{name});
        for (self.variables.items) |v| if (eq(v.key, key)) return;
        if (self.temp_dir == null) {
            const root = if (windows) workspace.lookupEnv(self.environ, "TEMP") orelse return error.NoTempDirectory else workspace.lookupEnv(self.environ, "TMPDIR") orelse "/tmp";
            var nonce: u128 = undefined;
            self.io.random(std.mem.asBytes(&nonce));
            const leaf = try std.fmt.allocPrint(tmp, "blaze-test-{x}", .{nonce});
            const dir = try std.fs.path.join(tmp, &.{ try absolute(tmp, self.io, root), leaf });
            try Io.Dir.createDirAbsolute(self.io, dir, if (windows) .default_dir else .fromMode(0o700));
            self.temp_dir = dir;
        }
        const leaf = try std.fmt.allocPrint(tmp, "{d}{s}", .{ self.outputs.items.len, if (windows) ".exe" else "" });
        const output = try std.fs.path.join(tmp, &.{ self.temp_dir.?, leaf });
        try self.outputs.append(tmp, output);
        var buf: [512]u8 = undefined;
        var sink = Io.Writer.Discarding.init(&buf);
        const status = try emitBuild(gpa, self.io, &sink.writer, .{
            .silent = true,
            .target = .{ .positional = src, .quiet = true },
            .build_target = switch (builtin.os.tag) {
                .macos => .aarch64_macos,
                .windows => .x86_64_windows,
                .linux => .x86_64_linux,
                else => return error.UnsupportedHost,
            },
            .out = output,
            .release = release,
            .stats = false,
            .load = .{ .deps = bin_deps, .resolve_cargo_lock = true, .compute_content_hashes = false, .environ = self.environ },
        });
        if (status != 0) return diagnose("could not build test binary '{s}' from '{s}'", .{ name, src });
        try self.put(tmp, key, output);
    }
};
