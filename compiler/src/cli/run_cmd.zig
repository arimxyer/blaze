const wire = @import("accel_wire.zig");
const builtin = @import("builtin");
const std = @import("std");
const Allocator = std.mem.Allocator;
const Io = std.Io;
const valid_store = @import("../valid_store.zig");
const workspace = @import("../sema/workspace/mod.zig");
const resolve = @import("../sema/resolve/mod.zig");
const typeck = @import("../sema/typeck.zig");
const lower = @import("../sema/lower.zig");
const ssa = @import("../ir/ssa/mod.zig");
const opt = @import("../ir/opt.zig");
const aarch64 = @import("../codegen/aarch64.zig");
const demand_jit = @import("../tier0/demand.zig");
const jit = @import("../codegen/jit.zig");
const report = @import("../report/mod.zig");
const common = @import("common.zig");
const emitReport = @import("common.zig").emitReport;
const legacyHint = @import("common.zig").legacyHint;
const diagnose = @import("common.zig").diagnose;
const positiveOption = @import("common.zig").positiveOption;
const emitDiagnostics = @import("common.zig").emitDiagnostics;
const elapsedMs = @import("common.zig").elapsedMs;
const Bytes = @import("common.zig").Bytes;
const eq = @import("common.zig").eq;
const nextValue = @import("common.zig").nextValue;
const Target = @import("target.zig").Target;
const tryJobs = @import("target.zig").tryJobs;
const parseDepSpec = @import("target.zig").parseDepSpec;
const Input = @import("target.zig").Input;
const frontendFailed = @import("check_cmd.zig").frontendFailed;
const checkDiagnostics = @import("check_cmd.zig").checkDiagnostics;
const native = @import("test_env.zig");
const TestEnv = native.TestEnv;
const test_module = @import("../store/test_module.zig");
const FunctionCache = @import("../sema/function_cache.zig").Cache;
const Session = @import("test_session.zig").Session;
const test_select = @import("test_select.zig");

// Workspace loading currently returns only an error tag for a failed
// expansion. A leading compile_error! is unconditional. Don't attribute
// errors to later invocations which could be under cfg or in a macro body.
fn expansionFailure(tmp: Allocator, io: Io, path: Bytes, pkg: ?Target.Package) !typeck.Diagnostic {
    var diag = typeck.Diagnostic{ .kind = "CompileError", .file = path, .message = "macro expansion failed (compile_error! or invalid cfg_select!)" };
    const root = if (workspace.isSource(path)) path else if (pkg) |p|
        if (p.data.lib_path) |rel| try std.fs.path.join(tmp, &.{ p.dir, rel }) else (try workspace.implicitSource(tmp, io, p.dir, "src/lib")) orelse return diag
    else
        return diag;
    const src = try workspace.readSource(.cwd(), io, tmp, root);
    const tokens = try @import("../front/lexer.zig").lex(tmp, src);
    const tags = tokens.tokens.items(.tag);
    if (tags.len < 6 or !eq(tokens.slice(src, 0), "compile_error") or tags[1] != .bang or
        tags[2] != .l_paren or (tags[3] != .str_lit and tags[3] != .raw_str_lit) or tags[4] != .r_paren) return diag;
    diag.file = root;
    diag.message = src[tokens.tokens.items(.start)[0] .. tokens.tokens.items(.start)[4] + 1];
    return diag;
}

// The shared driver parallelizes fail-fast waves only. On a body error,
// replay the selected roots for diagnostics, stopping as soon as the
// requested budget is full. Never codegen a partially recovered module.
fn lowerTests(gpa: Allocator, ws: *workspace.Workspace, res: *const resolve.ResolveResult, tc: *typeck.TypeContext, opts: lower.LowerOptions) !lower.LoweredModule {
    if (opts.collect_errors <= 1) return lower.lowerWorkspace(gpa, ws, res, tc, opts);
    var fast = opts;
    fast.collect_errors = 1;
    fast.json_errors = false;
    fast.print_error = false;
    const failure = if (lower.lowerWorkspace(gpa, ws, res, tc, fast)) |module| return module else |err| err;
    if (failure == error.OutOfMemory) return failure;

    // Replay through the same driver so local impls and test roots agree.
    var recovered = try lower.lowerWorkspace(gpa, ws, res, tc, opts);
    if (recovered.diagnostics.items.len != 0) return recovered;
    recovered.deinit(gpa);
    return failure;
}

fn pruneRun(gpa: Allocator, lowered: *lower.LoweredModule, tests: bool) !void {
    var main_root: [1]ssa.FnId = undefined;
    const roots = if (tests) try gpa.alloc(ssa.FnId, lowered.test_fns.items.len) else main_root[0..];
    defer if (tests) gpa.free(roots);
    if (tests) {
        for (lowered.test_fns.items, roots) |entry, *id| id.* = entry.fn_id;
    } else {
        main_root[0] = lowered.main_fn orelse return;
    }
    if (roots.len == 0) return;
    const remap = try opt.pruneUnreachableFunctions(gpa, &lowered.module, roots);
    defer gpa.free(remap);
    if (tests) {
        for (lowered.test_fns.items) |*entry| entry.fn_id = remap[entry.fn_id];
    } else {
        lowered.main_fn = remap[main_root[0]];
    }
}

pub fn cmdRun(init: std.process.Init, args: []const []const u8, stdout: anytype, test_mode: bool) !u8 {
    if (!test_mode and args.len != 0 and eq(args[0], "--gpu=metal")) {
        if (args.len != 2) return diagnose("usage: blaze run --gpu=metal FILE", .{});
        return @import("gpu_cmd.zig").execute(init.gpa, init.io, args[1], null, stdout);
    }
    return execute(init.gpa, init.io, init.minimal.environ, args, stdout, test_mode, null);
}

pub fn execute(gpa: Allocator, io: Io, environ: std.process.Environ, args: []const Bytes, stdout: anytype, test_mode: bool, cache_dir: ?Io.Dir) !u8 {
    return executeOnce(gpa, io, environ, args, stdout, test_mode, cache_dir, null);
}

fn executeOnce(gpa: Allocator, io: Io, environ: std.process.Environ, args: []const Bytes, stdout: anytype, test_mode: bool, cache_dir: ?Io.Dir, session: ?*Session) anyerror!u8 {
    var filters: std.ArrayList(Bytes) = .empty;
    defer filters.deinit(gpa);
    var exact = false;
    var list = false;
    var harness = false;
    var selection: test_select.Mode = .normal;
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var guest: []const []const u8 = &.{};
    var target: Target = .{};
    var jobs: u32 = 0;
    var show_stats = false;
    var lazy_slots = false;
    var release_mode = false;
    var incremental = false;
    var watch = false;
    var no_cache = false;
    var inc_path: ?Bytes = null;
    var sfi_fast = false;
    var climb_progress = false;
    var timeout_ms: u32 = 5000;
    var include_tests = test_mode;
    var deps: std.ArrayListUnmanaged(workspace.DepSpec) = .empty;
    defer deps.deinit(gpa);
    var native_paths: std.ArrayListUnmanaged(Bytes) = .empty;
    defer native_paths.deinit(gpa);

    var i: usize = 0;
    var patches = try @import("check_cmd.zig").PatchOptions.init(environ);
    while (i < args.len) : (i += 1) {
        const arg = args[i];
        if (!harness and try patches.consume(args, &i)) continue;
        if (test_mode) {
            if (eq(arg, "--")) {
                harness = true;
                guest = args[i + 1 ..];
                continue;
            }
            // JIT tests write directly to the caller's descriptors.
            if (eq(arg, "--climb-progress")) {
                climb_progress = true;
                continue;
            }
            if (eq(arg, "--nocapture") or eq(arg, "--show-output")) continue;
            if (eq(arg, "--exact")) {
                exact = true;
                continue;
            }
            if (eq(arg, "--list")) {
                list = true;
                continue;
            }
            if (eq(arg, "--ignored") or eq(arg, "--include-ignored")) {
                const only = eq(arg, "--ignored");
                if (selection != .normal and only != (selection == .ignored))
                    return diagnose("--ignored and --include-ignored conflict", .{});
                selection = if (only) .ignored else .all;
                continue;
            }
            if (harness) {
                if (eq(arg, "--format") or std.mem.startsWith(u8, arg, "--format=")) {
                    const format = if (eq(arg, "--format")) try nextValue(args, &i) else arg[9..];
                    if (!eq(format, "terse") and !eq(format, "pretty")) return diagnose("expected terse or pretty", .{});
                    target.quiet = eq(format, "terse");
                } else if (eq(arg, "--quiet") or eq(arg, "-q")) {
                    target.quiet = true;
                } else if (std.mem.startsWith(u8, arg, "-")) {
                    return diagnose("unknown test option '{s}'", .{arg});
                } else try filters.append(gpa, arg);
                continue;
            }
            if (eq(arg, "--native-lib") or std.mem.startsWith(u8, arg, "--native-lib=")) {
                const lib = if (eq(arg, "--native-lib")) try nextValue(args, &i) else arg["--native-lib=".len..];
                if (lib.len == 0 or std.mem.findScalar(u8, lib, 0) != null)
                    return diagnose("expected a shared library path for --native-lib", .{});
                try native_paths.append(gpa, lib);
                continue;
            }
            if (try positiveOption("--timeout-ms", args, &i)) |n| {
                timeout_ms = @min(n, 5000);
                continue;
            }
        }
        if (test_mode and eq(arg, "--watch")) {
            watch = true;
            incremental = true;
            continue;
        }
        if (test_mode and eq(arg, "--inc")) {
            incremental = true;
            continue;
        }
        if (test_mode and eq(arg, "--no-cache")) {
            no_cache = true;
            target.refresh = true;
            continue;
        }
        if (test_mode and (eq(arg, "--inc-cache") or std.mem.startsWith(u8, arg, "--inc-cache="))) {
            inc_path = if (eq(arg, "--inc-cache")) try nextValue(args, &i) else arg["--inc-cache=".len..];
            if (inc_path.?.len == 0) return diagnose("empty incremental cache path", .{});
            incremental = true;
            continue;
        }
        if (!test_mode and eq(arg, "--speculative")) {
            return diagnose("'--speculative' is a synthetic microbenchmark only; run 'blaze bench-ood' instead", .{});
        }
        if (!test_mode and eq(arg, "--lazy")) {
            lazy_slots = true;
            continue;
        }
        if (!test_mode and eq(arg, "--sfi-fast")) {
            sfi_fast = true;
            continue;
        }
        if (!test_mode and std.mem.eql(u8, arg, "--")) {
            guest = args[i + 1 ..];
            break;
        }
        if (try target.option(args, &i)) continue;
        if (try tryJobs(args, &i, &jobs)) continue;

        if (std.mem.eql(u8, arg, "--stats")) {
            show_stats = true;
        } else if (eq(arg, "--release")) {
            release_mode = true;
        } else if (std.mem.eql(u8, arg, "--test")) {
            include_tests = true;
        } else if (std.mem.eql(u8, arg, "--dep") and i + 1 < args.len) {
            i += 1;
            const dep = parseDepSpec(args[i]) orelse {
                return diagnose("invalid --dep '{s}' (expected name=path)", .{args[i]});
            };
            try deps.append(gpa, dep);
        } else if (std.mem.startsWith(u8, arg, "--dep=")) {
            const dep = parseDepSpec(arg["--dep=".len..]) orelse {
                return diagnose("invalid '{s}' (expected --dep=name=path)", .{arg});
            };
            try deps.append(gpa, dep);
        } else if (test_mode and std.mem.eql(u8, arg, "--filter") and i + 1 < args.len) {
            i += 1;
            try filters.append(gpa, args[i]);
        } else if (test_mode and std.mem.startsWith(u8, arg, "--filter=")) {
            try filters.append(gpa, arg[9..]);
        } else if (std.mem.startsWith(u8, arg, "-")) {
            return diagnose("unexpected or incomplete option '{s}'", .{arg});
        } else if (target.positional != null and test_mode) {
            try filters.append(gpa, arg);
        } else if (target.positional != null) {
            return diagnose("unexpected argument '{s}'", .{arg});
        } else {
            target.positional = arg;
        }
    }
    if (watch) {
        if (comptime !Session.supported) return diagnose("--watch requires Linux x86-64", .{});
        if (list or no_cache or target.refresh or patches.all or patches.len != 0 or target.reporting() or sfi_fast)
            return diagnose("--watch requires incremental tests without listing, refresh, patches or diagnostic overrides", .{});
        const root = target.positional orelse ".";
        if (target.pkg != null or target.bin != null or (session == null and !try workspace.pathExists(io, root)))
            return diagnose("--watch expects a local source file or directory path", .{});
        const live = session orelse return Session.run(gpa, io, environ, args, stdout, cache_dir, executeOnce);
        if ((cache_dir == null and workspace.lookupEnv(environ, "HOME") == null and workspace.lookupEnv(environ, "BLAZE_STORE_DIR") == null) or std.c.getenv("BLAZE_BACKTRACE") != null)
            return diagnose("--watch requires the compiler store and standard incremental execution", .{});
        try live.arm(scratch.allocator(), io, root, deps.items, native_paths.items);
    }
    const input = try Input.select(target, scratch.allocator(), io, environ, !test_mode);
    const path = input.path;
    // Listing and running must select the same package features. Binary
    // discovery stays deferred until after listing and filtering.
    var test_env: TestEnv = if (test_mode and input.id == null) try TestEnv.init(gpa, io, path, environ, false) else .{ .environ = environ, .io = io };
    defer test_env.deinit(gpa);

    const t0 = Io.Clock.Timestamp.now(io, .boot);
    // Mirror the Darwin entry point's argc/argv/envp globals for std::env::args and std::env::var_os.
    const tmp = scratch.allocator();
    const original_env: []const ?[*:0]const u8 = if (@hasField(@TypeOf(environ.block), "slice"))
        environ.block.slice
    else
        &.{};
    const env_slice = try test_env.merged(tmp, original_env);
    const argc = guest.len + 1;
    // Child exec and std::env::var_os read envp immediately after the argv terminator.
    const argv = try tmp.alloc(?[*:0]const u8, argc + 1 + env_slice.len + 1);
    argv[0] = (try tmp.dupeSentinel(u8, path, 0)).ptr;
    for (guest, 1..) |arg, index| argv[index] = (try tmp.dupeSentinel(u8, arg, 0)).ptr;
    argv[argc] = null;
    @memcpy(argv[argc + 1 ..][0..env_slice.len], env_slice);
    argv[argc + 1 + env_slice.len] = null;

    const trace_exit = if (@import("builtin").os.tag != .windows and !sfi_fast) if (std.c.getenv("BLAZE_BACKTRACE")) |v| std.mem.eql(u8, std.mem.span(v), "1") else false else false;
    if (lazy_slots and !jit.Lazy.supported_host) return diagnose("--lazy requires Apple Silicon macOS", .{});
    if (lazy_slots and (release_mode or sfi_fast)) return diagnose("--lazy conflicts with --release and --sfi-fast", .{});
    const unified = common.cfg.unified() and (test_mode or show_stats or common.cfg.explicit_format != null or common.cfg.report_html != null);
    const inc = incremental and !no_cache;
    if (inc and !wire.incremental_supported) return diagnose("--inc requires Linux x86-64 or Apple Silicon macOS", .{});
    const linux_x86 = builtin.cpu.arch == .x86_64 and builtin.os.tag == .linux;
    const cache_tests = inc and !list and linux_x86;
    var inputs = @import("../front/macro/mod.zig").Observations{ .arena = tmp };
    var load: workspace.LoadOptions = .{
        .observations = if (cache_tests) &inputs else null,
        .transforms = if (session) |s| &s.transforms else null,
        .import_cache = if (session) |s| &s.imports else null,
        // Native dependency declarations and build-script cfgs must match the JIT host.
        .target = wire.host_target,
        .deps = deps.items,
        .jobs = jobs,
        .compute_content_hashes = false,
        .include_tests = include_tests,
        .environ = environ,
        .resolve_cargo_lock = true,
    };
    // BZJIT02 stores ARM64 instructions and relocations. The test cache
    // stores target-tagged SSA and is independent of that image format.
    const dir = if (!patches.all and patches.len == 0 and ((!test_mode and !linux_x86) or cache_tests) and !trace_exit and !sfi_fast and !target.refresh and input.id == null and !target.reporting()) blk: {
        if (cache_dir) |d| break :blk d;
        if (workspace.lookupEnv(load.environ, "BLAZE_STORE_DIR")) |root| break :blk try images.openStoreDir(io, root);
        if (builtin.is_test) break :blk null;
        const home = workspace.lookupEnv(load.environ, "HOME") orelse break :blk null;
        break :blk try images.openDir(io, home);
    } else null;
    defer if (dir) |d| if (cache_dir == null) d.close(io);
    var view = ExecutionReport{ .a = tmp, .subject = path, .files = 0, .parse_ms = 0, .incremental = inc, .quiet = input.quiet };
    defer view.cases.deinit(gpa);
    const run = IncrementalRun{
        .gpa = gpa,
        .io = io,
        .session = session,
        .environ = environ,
        .cache = inc_path,
        .timeout_ms = timeout_ms,
        .argc = argc,
        .argv_ptr = @intFromPtr(argv.ptr),
        .native_paths = native_paths.items,
        .show_stats = show_stats,
        .unified = unified,
    };
    // Signatures and SSA may borrow this mapping until lowering finishes.
    var previous: ?artifact_cache.Hit = null;
    defer if (previous) |*hit| hit.deinit();
    var local_tables: artifact_cache.Probe.Tables = .{};
    defer local_tables.deinit();
    const tables = if (session) |s| &s.tables else &local_tables;
    var dependency_key: ?[32]u8 = null;
    // Selection changes the set of roots lowered into the module. Runtime
    // inputs (argv, libraries, watchdog and verdict file) are rebound below.
    const test_probe = if (cache_tests and dir != null) blk: {
        var mode: std.ArrayList(u8) = .empty;
        try mode.appendSlice(tmp, "test-ssa-v1/" ++ wire.host_target);
        try mode.appendSlice(tmp, &.{ @intFromBool(exact), @backingInt(selection), @intFromBool(release_mode) });
        for (filters.items) |pattern| {
            try mode.appendSlice(tmp, std.mem.asBytes(&pattern.len));
            try mode.appendSlice(tmp, pattern);
        }
        var p = try artifact_cache.Probe.init(.{ .a = gpa, .io = io, .dir = dir.? }, tmp, path, "test", mode.items, load);
        if (p.directory != null and load.heapsEnabled()) p.dependency_key = &dependency_key;
        if (session) |s| {
            p.watch = &s.watch;
            p.live = &s.artifacts;
        }
        switch (try p.lookupTests(tables)) {
            .exact => |found| {
                var hit = found;
                defer hit.deinit();
                var snapshot = try test_module.decode(tmp, hit.bytes);
                view.frontend_hit = true;
                view.files = snapshot.files;
                for (snapshot.ignored) |name| try view.ignore(gpa, stdout, name, unified);
                view.lookup_ms = elapsedMs(t0, Io.Clock.Timestamp.now(io, .boot));
                return run.executeTests(stdout, &snapshot, &view, .{ t0, t0, t0, t0, t0 });
            },
            .compile => |prior| {
                previous = prior;
                if (tables.dependencies) |hit| {
                    load.dependency_plan = hit.bytes();
                    if (session) |s| {
                        load.resident = &s.resident;
                        load.resident_key = dependency_key;
                    }
                }
            },
        }
        break :blk p;
    } else null;
    // Probe binds the source inventory and compiler identity. A lazy snapshot
    // is valid only for the release tier and has a separate compilation policy.
    // Optimize native test bodies before starting their execution timers.
    // Keep test cfg, assertions and panic handling independent of optimization.
    const tier: u8 = @intFromBool(test_mode or release_mode or lazy_slots);
    const probe = if (!test_mode and dir != null) try artifact_cache.Probe.init(
        .{ .a = gpa, .io = io, .dir = dir.? },
        tmp,
        path,
        "jit",
        try std.fmt.allocPrint(tmp, "BZJIT02/{s}/{d}/{s}", .{ images.target_tag, tier, if (lazy_slots) "lazy" else "module" }),
        load,
    ) else null;
    if (probe) |p| if (try p.lookup()) |key| if (try p.fetch(key)) |found| hit_block: {
        var hit = found;
        defer hit.deinit();
        const t5 = Io.Clock.Timestamp.now(io, .boot);
        var warm: demand_jit.LazyJitEngine = undefined;
        const image = if (lazy_slots) try LazyIndex.load(tmp, .{ .dir = p.c.dir, .io = io }, hit.bytes, &warm) orelse break :hit_block else try images.decode(tmp, hit.bytes);
        defer if (lazy_slots) warm.deinit();
        if (image.opt_tier != tier or !eq(image.target_tag, images.target_tag)) return error.WrongJitImage;
        var loaded_hit: jit.JitArena = undefined;
        const arena = if (lazy_slots) &warm.arena else blk: {
            loaded_hit = try jit.JitArena.load(gpa, &image.compiled);
            break :blk &loaded_hit;
        };
        defer if (!lazy_slots) arena.deinit();
        std.mem.writeInt(u64, arena.globals[0..8], argc, .little);
        std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(argv.ptr), .little);
        const t6 = Io.Clock.Timestamp.now(io, .boot);
        const result = try invoke(tmp, arena, image, if (lazy_slots) &warm else null);
        const end = Io.Clock.Timestamp.now(io, .boot);
        const counts = if (lazy_slots and show_stats) try std.fmt.allocPrint(tmp, "lazy_compiled=0/{d} tier1_hits={d} promotions=0", .{ warm.table.slots.len, warm.cache_hits }) else null;
        if (unified) {
            const report_view = ExecutionReport{ .lazy_stats = counts, .a = tmp, .subject = path, .files = 0, .parse_ms = 0, .incremental = false, .quiet = input.quiet };
            try report_view.run(io, result, image.compiled.code_words, .{ t0, t0, t0, t0, t0, t5, t6, end });
        } else if (show_stats) try stdout.print("blaze run: result={d} preparse_hits=1 lex_parse_ms=0.000 sema_ms=0.000 lower_ms=0.000 opt_ms=0.000 codegen_ms=0.000 jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} code_words={d}\n", .{ result, elapsedMs(t5, t6), elapsedMs(t6, end), elapsedMs(t0, end), image.compiled.code_words });
        if (!unified) if (counts) |line| try stdout.print("blaze run: {s}\n", .{line});
        return @truncate(result);
    };
    const parse_start = if (test_probe != null) Io.Clock.Timestamp.now(io, .boot) else t0;
    if (test_probe != null) view.lookup_ms = elapsedMs(t0, parse_start);
    // All decoded tables and subsequent mutations share one arena. A
    // partially decoded snapshot must never require a partial deinit.
    const front = if (tables.declarations != null) tmp else gpa;
    var load_input = input;
    load_input.json_errors = false;
    var ws = @import("check_cmd.zig").loadPatched(load_input, front, io, load, patches.policy(), null) catch |err| {
        if (session) |s| try s.observe(&inputs, null);
        const diag: typeck.Diagnostic = if (err == error.CompileError)
            try expansionFailure(tmp, io, path, test_env.pending)
        else
            .{ .kind = @errorName(err), .file = path };
        if (target.json_errors) {
            try emitDiagnostics(io, &.{diag}, true);
            return error.Diagnosed;
        }
        if (err == error.CompileError) return diagnose("{s}: {s}: {s}", .{ diag.file, diag.kind, diag.message });
        return err;
    };
    defer ws.deinit(front);
    if (session) |s| try s.observe(&inputs, &ws);
    const t1 = Io.Clock.Timestamp.now(io, .boot);
    const parse_ms = input.parseMs(parse_start, t1);
    view.files = ws.files.len;
    view.parse_ms = parse_ms;
    view.member_hits = ws.member_hits;
    view.dependency_hits = ws.dependency_hits;
    view.import_hits = ws.import_hits;
    view.macro_hits = ws.macro_hits;
    view.resident_hits = ws.resident_hits;
    view.transform_hits = ws.transform_hits;
    if (!list and !input.quiet and input.id == null and (show_stats or common.cfg.format == .tty or common.cfg.explicit_format != null or (test_mode and unified))) {
        const h = try input.hint(view.a, ws.files.len, parse_ms);
        if (unified) view.hint = h else try legacyHint(io, h);
    }

    var functions = FunctionCache{
        .a = tmp,
        .previous = if (previous) |hit| hit.bytes else &.{},
        .loader_symbols = ws.interner.count(),
        .session = if (session) |s| &s.semantics else null,
    };
    if (test_probe != null and !inputs.incomplete.load(.monotonic)) view.functions = &functions;
    const restored = if (view.functions != null and tables.declarations != null) try functions.restoreDeclarations(&ws, tables.declarations.?) else null;
    // The retained rows index the previous table.
    if (session) |s| if (!functions.semantic_hit) s.forgetSelection();
    // Session views share immutable tables. Their writable columns and
    // filtered test list belong to this invocation's scratch arena.
    const borrowed = session != null and restored != null;
    var res = if (restored) |snapshot| snapshot.res else try resolve.resolveWorkspace(front, &ws);
    defer if (!borrowed) res.deinit(front);
    var tctx = if (restored) |snapshot| snapshot.ctx else if (view.functions) |cache|
        try typeck.checkIncremental(front, &ws, &res, cache)
    else
        try typeck.checkWorkspace(front, &ws, &res);
    defer if (!borrowed) tctx.deinit(front);
    if (restored != null) try typeck.checkRestored(front, &ws, &res, &tctx, &functions);
    if (try frontendFailed(scratch.allocator(), io, path, &ws, &res, &tctx, unified, target.json_errors, false)) return 1;
    const t2 = Io.Clock.Timestamp.now(io, .boot);

    // A file target owns crate zero. Its Cargo dependencies provide symbols,
    // but their private test suites are not part of this invocation.
    if (test_mode) {
        const selector: test_select.Selector = .{ .filters = filters.items, .exact = exact, .mode = selection, .stored = input.id != null };
        const retained = if (session) |s| s.selected else null;
        const selected = retained orelse blk: {
            if (!borrowed) break :blk try selector.rows(tmp, &ws, &res);
            const fresh = try selector.rows(std.heap.smp_allocator, &ws, &res);
            session.?.selected = fresh;
            break :blk fresh;
        };
        selector.keep(&res.test_items, selected, if (borrowed) null else front);
        if (list) {
            for (res.test_items.items) |entry| try stdout.print("{s}: test\n", .{entry.qualified_name});
            if (!input.quiet) try stdout.print("{d} tests, 0 benchmarks\n", .{selected.len});
            return 0;
        }
        if (selected.len == 0) {
            const end = Io.Clock.Timestamp.now(io, .boot);
            return testReport(io, &view, stdout, show_stats, parse_ms, 0, 0, 0, 0, .{ t0, t1, t2, end, end, end, end, end });
        }
        try test_env.discover(gpa, &ws, &res, deps.items, release_mode);
        if (test_env.outputs.items.len != 0) view.functions = null;
    }
    const opts: lower.LowerOptions = .{
        .function_cache = view.functions,
        .jobs = jobs,
        .mode = .native,
        .emit_macho_entry = false,
        .test_mode = test_mode,
        .test_filter = null,
        .test_panic_addr = if (test_mode) @intFromPtr(&jit.blazeTestPanicUnwind) else if (trace_exit) @intFromPtr(&jit.traceExit) else 0,
        .print_error = !target.reporting() and !unified,
        .collect_errors = target.collect_errors,
        .json_errors = target.json_errors,
    };
    const demand = !lazy_slots and probe == null and jit.Lazy.supported_host and !trace_exit and !release_mode and !test_mode and !sfi_fast;
    var state: demand_jit.Demand = .{ .ws = &ws, .res = res, .tc = &tctx, .opts = opts };
    defer state.deinit(front);
    var lowered = (if (demand) state.start(front) else if (test_mode) lowerTests(front, &ws, &res, &tctx, opts) else lower.lowerWorkspace(front, &ws, &res, &tctx, opts)) catch |err| {
        if (err == error.NoMain) return diagnose("no `fn main` found in {s}", .{path});
        if (target.json_errors and err != error.OutOfMemory) return 1;
        return err;
    };
    defer lowered.deinit(front);
    if (lowered.diagnostics.items.len != 0) {
        if (test_mode and show_stats and !target.json_errors and !unified) {
            const end = Io.Clock.Timestamp.now(io, .boot);
            try stdout.print("blaze test: files={d} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} total_ms={d:.3} errors={d} ran=0\n", .{ ws.files.len, parse_ms, elapsedMs(t1, t2), elapsedMs(t2, end), elapsedMs(t0, end), lowered.diagnostics.items.len });
        }
        if (unified and !target.json_errors) {
            const diagnostics = try checkDiagnostics(scratch.allocator(), &ws, lowered.diagnostics.items, lowered.diagnostics.items.len);
            try emitReport(io, report.errorReport(common.command, path, "Lowering failed", diagnostics));
        } else try emitDiagnostics(io, lowered.diagnostics.items, target.json_errors);
        return 1;
    }
    const t3 = Io.Clock.Timestamp.now(io, .boot);

    var ignored: usize = 0;
    var ignored_names: std.ArrayList(Bytes) = .empty;
    if (test_mode) {
        try wire.useProcessTestArgs(front, &lowered, &tctx);
        native.specializeRuntime(&lowered);
        for (res.test_items.items) |entry| {
            if (!entry.ignored) continue;
            try view.ignore(gpa, stdout, entry.qualified_name, unified);
            if (inc) try ignored_names.append(tmp, entry.qualified_name);
            ignored += 1;
        }
        if (lowered.test_fns.items.len == 0) {
            const end = Io.Clock.Timestamp.now(io, .boot);
            return testReport(io, &view, stdout, show_stats, parse_ms, 0, 0, ignored, 0, .{ t0, t1, t2, t3, t3, t3, t3, end });
        }
    }
    // The ABI table is keyed by the original function IDs.
    const original_abi = if (!test_mode and lowered.main_fn != null) lowered.fn_abis.items[lowered.main_fn.?] else null;
    if (!demand and !lazy_slots) {
        try pruneRun(front, &lowered, test_mode);
        if (builtin.mode == .debug) try opt.validateModule(front, &lowered.module);
        _ = try opt.optimizeModuleWithOptions(front, &lowered.module, .{
            .level = if (tier == 1) .release else .dev,
            .hot_cold_layout = true,
            .jobs = jobs,
        });
        if (tier == 1) try pruneRun(front, &lowered, test_mode);
        if (builtin.mode == .debug) try opt.validateModule(front, &lowered.module);
    }
    const t4 = Io.Clock.Timestamp.now(io, .boot);

    const names = try tmp.alloc(Bytes, ws.native_links.items.len);
    for (ws.native_links.items, names) |sym, *name| name.* = ws.interner.get(sym);
    if (inc) {
        var snapshot = test_module.Snapshot{
            .module = lowered.module,
            .tests = lowered.test_fns.items,
            .ignored = ignored_names.items,
            .native_links = names,
            .files = ws.files.len,
        };
        // Integration binaries have invocation-local paths and must be
        // discovered and built again, even if every source file matches.
        if (test_probe) |p| if (test_env.outputs.items.len == 0 and !inputs.incomplete.load(.monotonic)) {
            const data = test_module.encode(tmp, &snapshot) catch |err| switch (err) {
                error.UnrelocatableAddress => null,
                else => return err,
            };
            if (data) |bytes| {
                const records = if (view.functions) |cache| try cache.encode() else null;
                const recorded = try p.recordTests(&ws, bytes, records, functions.snapshot);
                if (session) |s| {
                    if (recorded and ws.dependency_hits != 0 and std.meta.eql(load.resident_key, dependency_key))
                        s.resident.commit();
                }
            }
        };
        view.publish_ms = elapsedMs(t4, Io.Clock.Timestamp.now(io, .boot));
        return run.executeTests(stdout, &snapshot, &view, .{ t0, t1, t2, t3, t4 });
    }
    const previous_module = jit.current_module;
    jit.current_module = &lowered.module;
    defer jit.current_module = previous_module;
    // Never execute library constructors for --list or an empty test selection.
    var links = if (test_mode) try run.openLibraries(tmp, names) else jit.JitArena.NativeLinks{};
    defer links.close();
    if (sfi_fast) {
        const id = lowered.main_fn orelse return diagnose("no `fn main` found in {s}", .{path});
        const result = try wire.runSfiFast(gpa, io, stdout, &lowered.module, id, show_stats and !unified);
        if (unified) try view.run(io, result, null, .{ t0, t1, t2, t3, t4, t4, t4, Io.Clock.Timestamp.now(io, .boot) });
        return result;
    }
    var x86_code: ?@import("../codegen/x86_64.zig").CompiledModule = if (linux_x86) try jit.HostBackend.compileModule(gpa, &lowered.module, .native) else null;
    defer if (x86_code) |*code| code.deinit(gpa);
    var lazy: jit.Lazy = undefined;
    var engine: demand_jit.LazyJitEngine = undefined;
    var compiled = if (lazy_slots or linux_x86) aarch64.CompiledModule{} else if (demand) try lazy.prepare(gpa, &lowered.module) else try aarch64.compileModule(gpa, &lowered.module, .native);
    defer if (demand) lazy.deinit();
    if (demand) state.attach(&lazy, &lowered);
    defer compiled.deinit(gpa);
    const t5 = Io.Clock.Timestamp.now(io, .boot);

    var loaded: jit.JitArena = undefined;
    const arena = if (lazy_slots) blk: {
        const entry = lowered.main_fn orelse return diagnose("no `fn main` found in {s}", .{path});
        try engine.initCached(gpa, &lowered.module, entry, if (dir) |d| .{ .io = io, .dir = d } else null);
        jit.current_module = &engine.module;
        break :blk &engine.arena;
    } else blk: {
        loaded = (if (x86_code) |*code|
            links.load(gpa, code)
        else if (demand)
            lazy.load(gpa, &compiled)
        else
            links.load(gpa, &compiled)) catch |err| {
            if (!test_mode) if (links.missing) |symbol| return diagnose("unresolved native symbol '{s}'", .{symbol});
            return native.linkError(&links, err);
        };
        break :blk &loaded;
    };
    defer if (lazy_slots) engine.deinit() else arena.deinit();
    if (demand) try lazy.promote(lowered.main_fn.?);
    const t6 = Io.Clock.Timestamp.now(io, .boot);

    std.mem.writeInt(u64, arena.globals[0..8], argc, .little);
    std.mem.writeInt(u64, arena.globals[8..16], @intFromPtr(argv.ptr), .little);

    if (test_mode) {
        const words = if (x86_code) |*code| std.math.divCeil(u32, code.code_len, 4) catch unreachable else compiled.code_words;
        // Loading copied the image, globals and entry offsets. Do not keep
        // the emission buffers and relocation tables live across test forks.
        if (x86_code) |*code| {
            code.deinit(gpa);
            x86_code = null;
        }
        var passed: usize = 0;
        var failed: usize = 0;
        var runner: native.TestRunner = .{ .arena = arena, .timeout_ms = timeout_ms };
        defer runner.deinit();
        for (lowered.test_fns.items, 1..) |entry, following| {
            if (entry.ignored) {
                ignored += 1;
                if (unified) try view.cases.append(gpa, .{ .name = entry.name, .status = .ignored, .duration_ms = 0 }) else try stdout.print("test {s} ... ignored\n", .{entry.name});
                continue;
            }
            if (climb_progress) try Io.File.stderr().writeStreamingAll(io, @import("../climb/mod.zig").test_start);
            const start = Io.Clock.Timestamp.now(io, .boot);
            const outcome = try runner.run(entry.fn_id, entry.should_panic, following < lowered.test_fns.items.len);
            const ok = outcome == .pass;
            // Climb can hit its crate deadline before the buffered suite report.
            // Publish each completed failure while its test name is available.
            if (!ok and target.json_errors) {
                // A positional writer would overwrite earlier failures on redirection.
                var buffer: [4096]u8 = undefined;
                var stderr: Io.File.Writer = .initStreaming(.stderr(), io, &buffer);
                try typeck.writeJsonDiagnostic(&stderr.interface, .{
                    .kind = if (outcome == .timeout) "TestTimeout" else "TestFailed",
                    .file = path,
                    .fn_name = entry.name,
                    .symbol = entry.name,
                    .message = if (outcome == .timeout) "test exceeded its execution deadline" else "JIT test failed",
                });
                try stderr.interface.flush();
            }
            if (unified) try view.cases.append(gpa, .{ .name = entry.name, .status = outcome, .duration_ms = elapsedMs(start, Io.Clock.Timestamp.now(io, .boot)) });
            if (outcome == .timeout) {
                failed += 1;
                if (!unified) try stdout.print("test {s} ... TIMEOUT ({d} ms)\n", .{ entry.name, timeout_ms });
                continue;
            }
            if (ok) passed += 1 else failed += 1;
            if (!unified) try stdout.print("test {s} ... {s}\n", .{ entry.name, if (ok) "ok" else "FAILED" });
        }
        return testReport(io, &view, stdout, show_stats, parse_ms, passed, failed, ignored, words, .{ t0, t1, t2, t3, t4, t5, t6, Io.Clock.Timestamp.now(io, .boot) });
    }

    const main_id = lowered.main_fn orelse {
        return diagnose("no `fn main` found in {s}", .{path});
    };

    const main_abi = original_abi.?;
    const expected_params: u8 = if (main_abi.has_sret) 1 else 0;
    if (main_abi.ssa_param_count != expected_params) {
        return diagnose("`fn main` must take 0 parameters", .{});
    }
    var image = images.Image{ .opt_tier = tier, .main = main_id, .compiled = compiled, .size = if (main_abi.has_sret) tctx.layoutOf(main_abi.ret_ty).size else 0, .kind = if (main_abi.has_sret) (if (tctx.types.items(.tag)[main_abi.ret_ty] == .result_ty) .result else .sret) else if (main_abi.ssa_ret_type == .void) .void_ret else .scalar };
    const record = if (probe) |p| try p.record(&ws) else null;
    if (!lazy_slots) if (record) |key| {
        image.summaries = try summarizeImage(tmp, &lowered.module, &compiled);
        try probe.?.c.put(key, try images.encode(tmp, image), true);
    };
    const result = try invoke(tmp, arena, image, if (lazy_slots) &engine else null);
    if (lazy_slots) {
        if (probe) |p| {
            // Once-only calls count as hot across persistent invocations.
            // Leave untaken functions at their resolver stubs.
            for (engine.table.spans, 0..) |span, id| {
                if (span.version == 2) try engine.promoteTier1(@intCast(id));
            }
            if (record) |key| try p.c.put(key, try LazyIndex.save(tmp, &engine, image), true);
        }
        compiled.code_words = @intCast(engine.table.cursor / 4);
        if (show_stats) {
            const counts = try std.fmt.allocPrint(tmp, "lazy_compiled={d}/{d} tier1_hits={d} promotions={d}", .{ engine.backend.count, engine.table.slots.len, engine.cache_hits, engine.promotions });
            if (unified) view.lazy_stats = counts else try stdout.print("blaze run: {s}\n", .{counts});
        }
    }
    if (demand) compiled.code_words += @intCast((lazy.cursor - compiled.asBytes().len) / 4);
    const code_words = if (x86_code) |*code| std.math.divCeil(u32, code.code_len, 4) catch unreachable else compiled.code_words;
    const t7 = Io.Clock.Timestamp.now(io, .boot);

    if (unified) {
        try view.run(io, result, code_words, .{ t0, t1, t2, t3, t4, t5, t6, t7 });
    } else if (show_stats) {
        try stdout.print(
            "blaze run: result={d} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} sysroot_crates={d} code_words={d}\n",
            .{
                result,
                parse_ms,
                elapsedMs(t1, t2),
                elapsedMs(t2, t3),
                elapsedMs(t3, t4),
                elapsedMs(t4, t5),
                elapsedMs(t5, t6),
                elapsedMs(t6, t7),
                elapsedMs(t0, t7),
                ws.sysrootCrateCount(),
                code_words,
            },
        );
    }

    return @truncate(result);
}

const IncrementalRun = struct {
    gpa: Allocator,
    io: Io,
    environ: std.process.Environ,
    cache: ?Bytes,
    timeout_ms: u32,
    argc: usize,
    argv_ptr: usize,
    native_paths: []const Bytes,
    session: ?*Session = null,
    show_stats: bool,
    unified: bool,

    fn openLibraries(self: IncrementalRun, tmp: Allocator, names: []const Bytes) !jit.JitArena.NativeLinks {
        // Session.arm already covers explicit paths, even on compile errors.
        const watch = if (self.session) |s| &s.watch else null;
        var links = try native.nativeLibraries(tmp, self.io, self.environ, names, self.native_paths, watch);
        errdefer links.close();
        for (self.native_paths) |_| {
            _ = links.openNext() catch |err| return native.linkError(&links, err);
        }
        return links;
    }

    fn executeTests(self: IncrementalRun, stdout: anytype, snapshot: *test_module.Snapshot, view: *ExecutionReport, t: [5]Io.Clock.Timestamp) !u8 {
        const previous = jit.current_module;
        jit.current_module = &snapshot.module;
        defer jit.current_module = previous;
        var links = try self.openLibraries(view.a, snapshot.native_links);
        defer links.close();
        const cache_path = self.cache orelse try std.fs.path.join(view.a, &.{ try valid_store.resolveCacheDir(view.a, self.environ), "inc_exec.bxec" });
        var ignored = snapshot.ignored.len;
        const stats = wire.runIncrementalTests(self.gpa, self.io, stdout, &snapshot.module, snapshot.tests, cache_path, &ignored, .{
            .timeout_ms = self.timeout_ms,
            .emit_lines = !self.unified,
            .cases = if (self.unified) &view.cases else null,
            .argc = self.argc,
            .argv_ptr = self.argv_ptr,
            .links = &links,
        }) catch |err| switch (err) {
            error.IntegrityMismatch => return diagnose("invalid incremental test cache '{s}'; use --no-cache to run without it", .{cache_path}),
            else => return err,
        };
        view.hits = stats.cache_hits;
        view.executed = stats.executed_tests;
        const end = Io.Clock.Timestamp.now(self.io, .boot);
        if (!self.unified) try stdout.print("blaze test: cache_hits={d} ran={d}\n", .{ stats.cache_hits, stats.executed_tests });
        if (self.show_stats and !self.unified) {
            const execution_ms = view.incrementalMs(t[0], t[1], t[4], end) - view.lookup_ms - view.publish_ms;
            try stdout.print("blaze test: lookup_ms={d:.3} publish_ms={d:.3} execute_ms={d:.3}\n", .{ view.lookup_ms, view.publish_ms, execution_ms });
        }
        if (self.show_stats and !self.unified) if (view.functions) |cache| {
            try stdout.print("blaze test: member_hits={d} dependency_hits={d} import_hits={d}\n", .{ view.member_hits, view.dependency_hits, view.import_hits });
            if (self.session != null) try stdout.print("blaze test: resident_hits={d} transform_hits={d} fingerprint_hits={d} semantic_hit={d} language_hits={d} macro_hits={d}\n", .{ view.resident_hits, view.transform_hits, cache.fingerprint_hits, @intFromBool(cache.semantic_hit), cache.language_hits, view.macro_hits });
            try stdout.print("blaze test: resolution_hits={d} declaration_hits={d}\n", .{ cache.resolution_hits, cache.declaration_hits });
            try stdout.print("blaze test: signature_hits={d} check_hits={d} checked={d} lower_hits={d} lowered={d}\n", .{ cache.signature_hits, cache.check_hits, cache.checked, cache.lower_hits, cache.lowered });
        };
        if (self.show_stats and !self.unified) try stdout.print("blaze test: preparse_hits={d} lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} incremental_ms={d:.3} total_ms={d:.3} code_words={d} impure_forced={d} suite_ns={d}\n", .{ @intFromBool(view.frontend_hit), view.parse_ms, elapsedMs(t[1], t[2]), elapsedMs(t[2], t[3]), elapsedMs(t[3], t[4]), view.incrementalMs(t[0], t[1], t[4], end), elapsedMs(t[0], end), stats.code_words, stats.impure_forced, stats.elapsed_ns });
        return testReport(self.io, view, stdout, false, view.parse_ms, stats.passed, stats.failed, ignored, stats.code_words, t ++ [3]Io.Clock.Timestamp{ t[4], t[4], end });
    }
};

fn testReport(io: Io, view: *ExecutionReport, stdout: anytype, show_stats: bool, parse_ms: f64, passed: usize, failed: usize, ignored: usize, code_words: usize, t: [8]Io.Clock.Timestamp) !u8 {
    const total = elapsedMs(t[0], t[7]);
    if (wire.incremental_supported and !view.incremental and !view.quiet and total > 50.0 and passed != 0) {
        view.extra_hint = .{
            .text = "Use `--inc` to reuse compiled tests and passing results without external inputs.",
            .command = "blaze explain inc-test",
        };
    }
    if (common.cfg.unified()) {
        var timeouts: u32 = 0;
        for (view.cases.items) |case| {
            if (case.status == .timeout) timeouts += 1;
        }
        try view.emit(io, report.testReport(view.subject, .{ .passed = @intCast(passed), .failed = @intCast(failed - timeouts), .ignored = @intCast(ignored), .timed_out = timeouts, .total_ms = total, .cases = view.cases.items }), code_words, t);
        return if (failed == 0) 0 else 1;
    }
    if (show_stats) if (view.extra_hint) |h| try legacyHint(io, h);
    try stdout.print("test result: {s}. {d} passed; {d} failed", .{ if (failed == 0) "ok" else "FAILED", passed, failed });
    if (ignored != 0) try stdout.print("; {d} ignored", .{ignored});
    try stdout.print(" ({d:.2} ms)\n", .{total});
    if (show_stats) try stdout.print("blaze test: lex_parse_ms={d:.3} sema_ms={d:.3} lower_ms={d:.3} opt_ms={d:.3} codegen_ms={d:.3} jit_ms={d:.3} exec_ms={d:.3} total_ms={d:.3} code_words={d}\n", .{ parse_ms, elapsedMs(t[1], t[2]), elapsedMs(t[2], t[3]), elapsedMs(t[3], t[4]), elapsedMs(t[4], t[5]), elapsedMs(t[5], t[6]), elapsedMs(t[6], t[7]), total, code_words });
    return if (failed == 0) 0 else 1;
}

const ExecutionReport = struct {
    a: Allocator,
    subject: Bytes,
    files: usize,
    parse_ms: f64,
    incremental: bool,
    frontend_hit: bool = false,
    member_hits: usize = 0,
    dependency_hits: usize = 0,
    import_hits: usize = 0,
    macro_hits: usize = 0,
    resident_hits: usize = 0,
    transform_hits: usize = 0,
    functions: ?*FunctionCache = null,
    quiet: bool = false,
    hits: usize = 0,
    executed: usize = 0,
    lookup_ms: f64 = 0,
    publish_ms: f64 = 0,
    lazy_stats: ?Bytes = null,
    cases: std.ArrayList(report.TestCase) = .empty,
    hint: ?report.Hint = null,
    extra_hint: ?report.Hint = null,

    fn ignore(self: *ExecutionReport, gpa: Allocator, stdout: anytype, name: Bytes, unified: bool) !void {
        if (unified) try self.cases.append(gpa, .{ .name = name, .status = .ignored, .duration_ms = 0 }) else try stdout.print("test {s} ... ignored\n", .{name});
    }

    fn incrementalMs(self: *const ExecutionReport, start: Io.Clock.Timestamp, loaded: Io.Clock.Timestamp, optimized: Io.Clock.Timestamp, end: Io.Clock.Timestamp) f64 {
        if (self.frontend_hit) return elapsedMs(start, end);
        return elapsedMs(start, loaded) - self.parse_ms + elapsedMs(optimized, end);
    }

    fn run(self: *const ExecutionReport, io: Io, result: u64, words: ?usize, t: [8]Io.Clock.Timestamp) !void {
        try self.emit(io, .{ .header = .{ .command = "run", .subject = self.subject, .summary = if (self.lazy_stats) |stats| try std.fmt.allocPrint(self.a, "Program returned {d} {s}", .{ result, stats }) else try std.fmt.allocPrint(self.a, "Program returned {d}", .{result}), .status = if (@as(u8, @truncate(result)) == 0) .ok else .err, .total_ms = elapsedMs(t[0], t[7]) } }, words, t);
    }

    fn emit(self: *const ExecutionReport, io: Io, base: report.Report, words: ?usize, t: [8]Io.Clock.Timestamp) !void {
        var rep = base;
        const phases = [_]report.PhaseBar{
            .{ .name = "lex", .kind = .lex, .duration_ms = self.parse_ms, .cached = self.frontend_hit },
            .{ .name = "sema", .kind = .sema, .duration_ms = if (self.frontend_hit) 0 else elapsedMs(t[1], t[2]), .cached = self.frontend_hit },
            .{ .name = "lower", .kind = .lower, .duration_ms = if (self.frontend_hit) 0 else elapsedMs(t[2], t[3]), .cached = self.frontend_hit },
            .{ .name = "opt", .kind = .opt, .duration_ms = if (self.frontend_hit) 0 else elapsedMs(t[3], t[4]), .cached = self.frontend_hit },
            .{ .name = if (self.incremental) "inc" else "cg", .kind = if (self.incremental) .cache else .codegen, .duration_ms = if (self.incremental) self.incrementalMs(t[0], t[1], t[4], t[7]) else elapsedMs(t[4], t[5]) },
            .{ .name = "jit", .kind = .jit, .duration_ms = elapsedMs(t[5], t[6]) },
            .{ .name = "exec", .kind = .exec, .duration_ms = elapsedMs(t[6], t[7]) },
        };
        rep.phases = if (self.incremental) phases[0..5] else &phases;
        var metrics: [18]report.MetricChip = undefined;
        var count: usize = 0;
        metrics[count] = .{ .label = "Files", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.files}) };
        count += 1;
        if (words) |n| {
            metrics[count] = .{ .label = "Code Words", .value = try std.fmt.allocPrint(self.a, "{d}", .{n}) };
            count += 1;
        }
        if (self.incremental) {
            metrics[count] = .{ .label = "Cache Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.hits}), .tone = .ok };
            count += 1;
            metrics[count] = .{ .label = "Executed", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.executed}) };
            count += 1;
            if (self.functions) |cache| {
                metrics[count] = .{ .label = "Signature Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{cache.signature_hits}) };
                metrics[count + 1] = .{ .label = "Body Check Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{cache.check_hits}) };
                metrics[count + 2] = .{ .label = "Lowering Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{cache.lower_hits}) };
                metrics[count + 3] = .{ .label = "Resolved Items Reused", .value = try std.fmt.allocPrint(self.a, "{d}", .{cache.resolution_hits}) };
                metrics[count + 4] = .{ .label = "Type Declarations Reused", .value = try std.fmt.allocPrint(self.a, "{d}", .{cache.declaration_hits}) };
                metrics[count + 5] = .{ .label = "Member Files Reused", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.member_hits}) };
                metrics[count + 6] = .{ .label = "Dependency Crates Reused", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.dependency_hits}) };
                metrics[count + 7] = .{ .label = "Imported Expansions Reused", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.import_hits}) };
                count += 8;
                if (self.resident_hits != 0) {
                    metrics[count] = .{ .label = "Resident Dependency Files", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.resident_hits}) };
                    count += 1;
                }
                if (cache.session != null) {
                    metrics[count] = .{ .label = "Source Transform Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.transform_hits}) };
                    metrics[count + 1] = .{ .label = "File Fingerprint Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{cache.fingerprint_hits}) };
                    metrics[count + 2] = .{ .label = "Resident Semantic Tables", .value = if (cache.semantic_hit) "1" else "0" };
                    metrics[count + 3] = .{ .label = "Language Check Hits", .value = try std.fmt.allocPrint(self.a, "{d}", .{cache.language_hits}) };
                    metrics[count + 4] = .{ .label = "Member Macro Passes Reused", .value = try std.fmt.allocPrint(self.a, "{d}", .{self.macro_hits}) };
                    count += 5;
                }
            }
        }
        rep.metrics = metrics[0..count];
        var hints: [2]report.Hint = undefined;
        var hint_count: usize = 0;
        if (self.hint) |h| {
            hints[hint_count] = h;
            hint_count += 1;
        }
        if (self.extra_hint) |h| {
            hints[hint_count] = h;
            hint_count += 1;
        }
        rep.hints = hints[0..hint_count];
        try emitReport(io, rep);
    }
};

const artifact_cache = @import("../store/artifact_cache.zig");
const images = @import("../store/jit_image.zig");
const summary = @import("../store/fn_summary.zig");

/// The source inventory points to function keys and immutable data only.
/// Never persist process-local stubs, a patched BL, or an arena address.
const LazyIndex = struct {
    main: u32,
    kind: @FieldType(images.Image, "kind"),
    size: usize,
    keys: []const ?[32]u8,
    vtables: []const ssa.VtableEntry,
    symbols: []const Bytes,

    fn save(a: Allocator, engine: *demand_jit.LazyJitEngine, image: images.Image) !Bytes {
        const keys = try a.alloc(?[32]u8, engine.table.spans.len);
        for (engine.table.spans, keys, 0..) |span, *key, id| key.* = if (span.version == 3) try engine.compiledKey(a, @intCast(id)) else null;
        const m = &engine.module;
        const index = LazyIndex{ .main = image.main, .kind = image.kind, .size = image.size, .keys = keys, .vtables = m.vtable_entries.items, .symbols = m.extern_syms.items };
        const metadata = try std.json.Stringify.valueAlloc(a, index, .{ .emit_strings_as_arrays = true });
        return std.mem.concat(a, u8, &.{ metadata, "\n", m.rodata.items });
    }

    fn load(a: Allocator, store: images.Store, bytes: Bytes, engine: *demand_jit.LazyJitEngine) !?images.Image {
        const split = std.mem.indexOfScalar(u8, bytes, '\n') orelse return error.Corrupt;
        const index = try std.json.parseFromSliceLeaky(LazyIndex, a, bytes[0..split], .{});
        if (index.main >= index.keys.len or index.keys.len > 65536) return error.Corrupt;
        if (index.keys[index.main] == null) return null;
        // An unseen branch can run with new arguments. Require the whole
        // possible call graph before skipping the frontend.
        const entries = try a.alloc(?images.FnEntry, index.keys.len);
        var words: u32 = 0;
        for (index.keys, entries) |key, *entry| {
            entry.* = null;
            const id = key orelse continue;
            const fn_entry = try store.loadFn(a, id) orelse return null;
            for (fn_entry.calls) |c| if (c.callee >= index.keys.len or index.keys[c.callee] == null) return null;
            for (fn_entry.pointers) |p| if (p.target_fn >= index.keys.len or index.keys[p.target_fn] == null) return null;
            for (fn_entry.constants) |p| if (p.rodata_offset > bytes.len - split - 1) return error.Corrupt;
            words = try std.math.add(u32, words, @intCast(fn_entry.words.len));
            entry.* = fn_entry;
        }
        var module: ssa.Module = .{};
        try module.functions.resize(a, entries.len);
        @memset(module.functions.items, .{ .name = "cached" });
        try module.rodata.appendSlice(a, bytes[split + 1 ..]);
        for (index.vtables) |v| {
            if (v.callee >= entries.len or entries[v.callee] == null) return null;
            if (@as(usize, v.rodata_offset) + 4 > module.rodata.items.len) return error.Corrupt;
            try module.vtable_entries.append(a, v);
        }
        for (index.symbols) |sym| _ = try module.internExternSym(a, sym);
        try engine.initWarm(a, &module, index.main, store, entries);
        return .{ .main = index.main, .size = index.size, .kind = index.kind, .compiled = .{ .code_words = words }, .opt_tier = 1 };
    }
};

fn summarizeImage(a: Allocator, module: *const ssa.Module, compiled: *const aarch64.CompiledModule) ![]const summary.FnSummary {
    const offsets = compiled.fn_byte_offsets.items;
    const summaries = try a.alloc(summary.FnSummary, offsets.len);
    for (module.functions.items, offsets, summaries, 0..) |*f, offset, *record, i| {
        const end = if (i + 1 < offsets.len) offsets[i + 1] / 4 else compiled.code_words;
        record.* = summary.summarize(module, f, compiled.words.items[offset / 4 .. end]);
    }
    return summaries;
}

fn invoke(a: Allocator, arena: *jit.JitArena, image: images.Image, engine: ?*const demand_jit.LazyJitEngine) !u64 {
    var guard = arena.installCrashBacktrace();
    defer guard.deinit();
    switch (image.kind) {
        .scalar => return if (engine) |e| e.call(0) else arena.call0(image.main),
        .void_ret => {
            const f = try arena.getFn(*const fn () callconv(.c) void, image.main);
            f();
            return 0;
        },
        .result, .sret => {
            const buf = try a.alloc(u8, @max(image.size, 8));
            const f = try arena.getFn(*const fn (*anyopaque) callconv(.c) void, image.main);
            f(buf.ptr);
            return @intFromBool(image.kind == .result and std.mem.readInt(u64, buf[0..8], .little) != 0);
        },
    }
}

test "incremental CLI invalidates a computed include outside the source tree" {
    if (builtin.os.tag != .linux or !wire.incremental_supported) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try dir.dir.createDirPath(t.io, "pkg");
    try dir.dir.writeFile(t.io, .{ .sub_path = "pkg/lib.rs", .data =
        \\macro_rules! read { ($file:literal) => { include_bytes!(concat!("../", $file)) }; }
        \\#[test] fn content() { assert_eq!(read!("data.txt")[0], b'a'); }
    });
    const path = try dir.dir.realPathFileAlloc(t.io, "pkg", a);
    const cache = try std.fs.path.join(a, &.{ path, "tests.bxec" });
    for ([_][]const u8{ "abc", "abc", "xyz", "xyz" }, 0..) |data, i| {
        try dir.dir.writeFile(t.io, .{ .sub_path = "data.txt", .data = data });
        var out = Io.Writer.Allocating.init(a);
        const status = try execute(t.allocator, t.io, .empty, &.{ path, "--inc-cache", cache, "--stats" }, &out.writer, true, dir.dir);
        try t.expectEqual(@as(u8, @intFromBool(i >= 2)), status);
        try t.expectEqual(i % 2 == 1, std.mem.find(u8, out.written(), "preparse_hits=1") != null);
        if (i >= 2) try t.expect(std.mem.find(u8, out.written(), "content ... FAILED") != null);
    }
}

test "incremental CLI rechecks a changed helper without rerunning unrelated assertions" {
    if (!wire.incremental_supported) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const cache = try std.fs.path.join(a, &.{ path, "tests.bxec" });
    const source = try std.fs.path.join(a, &.{ path, "probe.rs" });
    const tests =
        \\#[test] fn depends() { assert_eq!(word(), "one"); }
        \\#[test] fn independent() { let s = String::from("ok"); assert_eq!(s.as_str(), "ok"); }
    ;
    for ([_]bool{ false, false, true, true }, 0..) |changed, i| {
        const contents = if (changed) "fn word() -> &'static str { \"two\" }\n" ++ tests else "fn word() -> &'static str { \"one\" }\n" ++ tests;
        try dir.dir.writeFile(t.io, .{ .sub_path = "probe.rs", .data = contents });
        var out = Io.Writer.Allocating.init(a);
        const status = try execute(t.allocator, t.io, .empty, &.{ source, "--inc-cache", cache, "--stats" }, &out.writer, true, dir.dir);
        if (builtin.os.tag == .linux) try t.expectEqual(i % 2 == 1, std.mem.find(u8, out.written(), "preparse_hits=1") != null);
        try t.expectEqual(@as(u8, @intFromBool(changed)), status);
        const expected = if (changed) "cache_hits=1 ran=1" else if (i == 0) "cache_hits=0 ran=2" else "cache_hits=2 ran=0";
        try t.expect(std.mem.find(u8, out.written(), expected) != null);
        if (changed) try t.expect(std.mem.find(u8, out.written(), "depends ... FAILED") != null);
    }
}

test "tier0.run lazy restores Tier-1 closure before parsing without sharing the eager key" {
    if (!jit.Lazy.supported_host) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try dir.dir.writeFile(t.io, .{ .sub_path = "main.rs", .data = "fn add(x: i32) -> i32 { x + 5 } fn main() -> i32 { add(2) }" });
    const path = try dir.dir.realPathFileAlloc(t.io, "main.rs", a);
    var out = Io.Writer.Allocating.init(a);
    try t.expectEqual(7, try execute(t.allocator, t.io, .empty, &.{ path, "--release" }, &out.writer, false, dir.dir));
    for (0..2) |i| {
        const before = out.written().len;
        try t.expectEqual(7, try execute(t.allocator, t.io, .empty, &.{ path, "--stats", "--lazy" }, &out.writer, false, dir.dir));
        const stats = out.written()[before..];
        try t.expectEqual(i == 1, std.mem.find(u8, stats, "preparse_hits=1") != null);
        if (i == 1) try t.expect(std.mem.find(u8, stats, "lazy_compiled=0/") != null);
    }
}

test "incremental CLI rebinds cached calls after the first body changes its callees" {
    if (builtin.os.tag != .linux or !wire.incremental_supported) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const source = try std.fs.path.join(a, &.{ path, "root.rs" });
    const cache = try std.fs.path.join(a, &.{ path, "verdicts.bxec" });
    const tail =
        \\#[test] fn stable() { assert_eq!(right(), 42); }
        \\fn left() -> i32 { 10 }
    ;
    for ([_][]const u8{
        "#[test] fn first() { assert_eq!(left(), 10); }\n" ++ tail ++ "\nfn right() -> i32 { 42 }",
        "#[test] fn first() { assert_eq!(right() + left(), 52); }\n" ++ tail ++ "\nfn right() -> i32 { 42 }",
        "#[test] fn first() { assert_eq!(right() + left(), 52); }\n" ++ tail ++ "\nfn right() -> i32 { 41 }",
    }, 0..) |src, i| {
        try dir.dir.writeFile(t.io, .{ .sub_path = "root.rs", .data = src });
        var out = Io.Writer.Allocating.init(a);
        const status = try execute(t.allocator, t.io, .empty, &.{ source, "--inc-cache", cache, "--stats" }, &out.writer, true, dir.dir);
        try t.expectEqual(@as(u8, @intFromBool(i == 2)), status);
        if (i == 0) continue;
        try t.expect(std.mem.find(u8, out.written(), "resolution_hits=0") == null);
        try t.expect(std.mem.find(u8, out.written(), "signature_hits=4 ") != null);
        try t.expect(std.mem.find(u8, out.written(), "check_hits=3 checked=1") != null);
        try t.expect(std.mem.find(u8, out.written(), "lower_hits=3 lowered=1") != null);
        if (i == 2) try t.expect(std.mem.find(u8, out.written(), "2 failed") != null);
    }
}

test "incremental CLI reuses shifted declarations but rebinds changed imports and layouts" {
    if (builtin.os.tag != .linux or !wire.incremental_supported) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const source = try std.fs.path.join(a, &.{ path, "names.rs" });
    const cache = try std.fs.path.join(a, &.{ path, "names.bxec" });
    const modules =
        \\mod a { pub fn answer() -> i32 { 10 } }
        \\mod b { pub fn answer() -> i32 { 11 } }
        \\#[test] fn imported() { assert_eq!(answer(), 10); }
        \\#[test] fn layout() { assert_eq!(std::mem::size_of::<Word>(), 4); }
    ;
    const first = "fn before() -> i32 { 1 }\n";
    const edited = "fn before() -> i32 { let x = 4; x + 3 }\n";
    const initial = "use a::answer; type Word = u32;\n";
    for ([_]Bytes{
        first ++ initial ++ modules,
        edited ++ initial ++ modules,
        edited ++ "use b::answer; type Word = u32;\n" ++ modules,
        edited ++ "use b::answer; type Word = u64;\n" ++ modules,
    }, 0..) |src, i| {
        try dir.dir.writeFile(t.io, .{ .sub_path = "names.rs", .data = src });
        var out = Io.Writer.Allocating.init(a);
        const status = try execute(t.allocator, t.io, .empty, &.{ source, "--inc-cache", cache, "--stats" }, &out.writer, true, dir.dir);
        try t.expectEqual(@as(u8, @intFromBool(i >= 2)), status);
        const stats = out.written();
        try t.expectEqual(i == 1, std.mem.find(u8, stats, "declaration_hits=1") != null);
        if (i >= 2) try t.expect(std.mem.find(u8, stats, "resolution_hits=0") != null);
        if (i == 2) try t.expect(std.mem.find(u8, stats, "1 failed") != null);
        if (i == 3) try t.expect(std.mem.find(u8, stats, "2 failed") != null);
    }
}

test "watch keeps test filtering local and rebinds later nodes and changed layouts" {
    if (!Session.supported) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const source = try std.fs.path.join(a, &.{ path, "live.rs" });
    const cache = try std.fs.path.join(a, &.{ path, "live.bxec" });
    var session = try Session.init(t.allocator);
    defer session.deinit();
    const tests =
        \\#[test] fn excluded() { assert_eq!(0, 1); }
        \\#[test] fn selected() { assert_eq!(value(), std::mem::size_of::<Word>()); }
    ;
    const initial = "type Word = u32; fn value() -> usize { ";
    for ([_]Bytes{
        initial ++ "4 }",
        initial ++ "5 }",
        initial ++ "6 }",
        initial ++ "let n = 3; n + 1 }",
        initial ++ "let n = 4; n + 1 }",
        "type Word = u64; fn value() -> usize { 4 }",
        "type Word = u64; fn value() -> usize { 8 }",
    }, 0..) |body, i| {
        try dir.dir.writeFile(t.io, .{ .sub_path = "live.rs", .data = try std.mem.concat(a, u8, &.{ body, tests }) });
        var out = Io.Writer.Allocating.init(a);
        const status = try executeOnce(t.allocator, t.io, .empty, &.{ source, "--watch", "--inc-cache", cache, "--filter", "selected", "--stats" }, &out.writer, true, dir.dir, &session);
        const pass = i == 0 or i == 3 or i == 6;
        try t.expectEqual(@as(u8, @intFromBool(!pass)), status);
        try t.expect(std.mem.find(u8, out.written(), if (pass) "1 passed; 0 failed" else "0 passed; 1 failed") != null);
        try t.expectEqual(i == 2 or i == 4, std.mem.find(u8, out.written(), "semantic_hit=1") != null);
    }
}

test "watch selects again when an edit renumbers the tests" {
    if (!Session.supported) return error.SkipZigTest;
    const t = std.testing;
    var dir = t.tmpDir(.{});
    defer dir.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const path = try dir.dir.realPathFileAlloc(t.io, ".", a);
    const source = try std.fs.path.join(a, &.{ path, "rows.rs" });
    const cache = try std.fs.path.join(a, &.{ path, "rows.bxec" });
    var session = try Session.init(t.allocator);
    defer session.deinit();
    const tests =
        \\#[test] fn excluded() { assert_eq!(0, 1); }
        \\#[test] #[ignore] fn selected() { assert_eq!(value(), 4); }
    ;
    const added = "#[test] fn another() { assert_eq!(0, 1); } #[test] fn selected_first() {} ";
    // The third and sixth runs reuse the resident table, and with it the rows.
    for ([_]Bytes{ "", "", "", added, added, added }, [_]u8{ '4', '5', '6', '4', '5', '6' }, 0..) |extra, value, i| {
        try dir.dir.writeFile(t.io, .{ .sub_path = "rows.rs", .data = try std.fmt.allocPrint(a, "fn value() -> i32 {{ {c} }} {s}{s}", .{ value, extra, tests }) });
        var out = Io.Writer.Allocating.init(a);
        const status = try executeOnce(t.allocator, t.io, .empty, &.{ source, "--watch", "--inc-cache", cache, "--filter", "selected", "--include-ignored", "--stats" }, &out.writer, true, dir.dir, &session);
        const pass = value == '4';
        try t.expectEqual(@as(u8, @intFromBool(!pass)), status);
        const expected: Bytes = if (i < 3)
            (if (pass) "1 passed; 0 failed" else "0 passed; 1 failed")
        else
            (if (pass) "2 passed; 0 failed" else "1 passed; 1 failed");
        try t.expect(std.mem.find(u8, out.written(), expected) != null);
        try t.expect(std.mem.find(u8, out.written(), "ignored") == null);
        try t.expectEqual(i % 3 == 2, std.mem.find(u8, out.written(), "semantic_hit=1") != null);
    }
}

test "watch rebinds inherited macro aliases and invalidates cached member expansions" {
    if (!Session.supported) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = tmp.dir;
    inline for (.{ "app", "defs" }) |name| {
        try dir.createDirPath(t.io, name ++ "/src");
        const deps = if (comptime std.mem.eql(u8, name, "app")) "[dependencies]\ndefs = { path = \"../defs\" }\n" else "";
        try dir.writeFile(t.io, .{ .sub_path = name ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ name ++ "\"\nversion = \"0.1.0\"\n" ++ deps });
    }
    const path = try dir.realPathFileAlloc(t.io, "app", a);
    const cache = try std.fs.path.join(a, &.{ try dir.realPathFileAlloc(t.io, ".", a), "test.bxec" });
    var session = try Session.init(t.allocator);
    defer session.deinit();
    try dir.writeFile(t.io, .{ .sub_path = "app/src/child.rs", .data = "use super::emit; emit!();" });
    const first = "use defs::one as emit; mod child; ";
    const second = "use defs::two as emit; mod child; ";
    const check = "#[test] fn check() { assert_eq!(child::value(), 1); }";
    for ([_]Bytes{ first ++ check, first ++ check ++ "\n", second ++ check, second ++ check ++ "\n", second ++ check ++ "\n" }, 0..) |source, i| {
        if (i == 0 or i == 4) {
            const defs = "#[macro_export] macro_rules! one { () => { pub fn value() -> i32 { 1 } } }\n" ++
                "#[macro_export] macro_rules! two { () => { pub fn value() -> i32 { ";
            try dir.writeFile(t.io, .{ .sub_path = "defs/src/lib.rs", .data = if (i == 0) defs ++ "2 } } }" else defs ++ "1 } } }" });
        }
        try dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = source });
        var out = Io.Writer.Allocating.init(a);
        const status = try executeOnce(t.allocator, t.io, .empty, &.{ path, "--watch", "--inc-cache", cache, "--stats" }, &out.writer, true, dir, &session);
        try t.expectEqual(@as(u8, @intFromBool(i == 2 or i == 3)), status);
        try t.expect(std.mem.find(u8, out.written(), if (i == 1 or i == 3) "macro_hits=1" else "macro_hits=0") != null);
    }
}

test "incremental CLI retains imported macros across member edits but invalidates transitive definitions" {
    if (builtin.os.tag != .linux or !wire.incremental_supported) return error.SkipZigTest;
    const t = std.testing;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(t.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const dir = tmp.dir;
    inline for (.{ "app", "middle", "leaf" }, .{ "middle", "leaf", "" }) |pkg, dep| {
        try dir.createDirPath(t.io, pkg ++ "/src");
        const deps = if (dep.len == 0) "" else "[dependencies]\n" ++ dep ++ " = { path = \"../" ++ dep ++ "\" }\n";
        try dir.writeFile(t.io, .{ .sub_path = pkg ++ "/Cargo.toml", .data = "[package]\nname = \"" ++ pkg ++ "\"\nversion = \"0.1.0\"\n" ++ deps });
    }
    try dir.writeFile(t.io, .{ .sub_path = "middle/src/lib.rs", .data = "leaf::provide!();" });
    try dir.writeFile(t.io, .{ .sub_path = "app/src/value", .data = "abc" });
    const path = try dir.realPathFileAlloc(t.io, "app", a);
    const cache = try std.fs.path.join(a, &.{ try dir.realPathFileAlloc(t.io, ".", a), "test.bxec" });
    const initial = "#[test] fn check() { assert_eq!(middle::answer(), 1); }";
    const edited = "#[test] fn check() { assert_eq!(include_str!(\"value\"), \"abc\"); assert_eq!(middle::answer(), 2); }";
    for ([_]Bytes{ initial, edited, edited, edited, edited }, 0..) |src, i| {
        if (i == 0 or i == 3) {
            const body = try std.fmt.allocPrint(a, "#[macro_export] macro_rules! provide {{ () => {{ pub fn answer() -> i32 {{ {d} }} }} }}", .{if (i == 0) @as(u32, 1) else 2});
            try dir.writeFile(t.io, .{ .sub_path = "leaf/src/lib.rs", .data = body });
        }
        if (i == 4) try dir.writeFile(t.io, .{ .sub_path = "app/src/value", .data = "xyz" });
        try dir.writeFile(t.io, .{ .sub_path = "app/src/lib.rs", .data = src });
        var out = Io.Writer.Allocating.init(a);
        const status = try execute(t.allocator, t.io, .empty, &.{ path, "--inc-cache", cache, "--stats" }, &out.writer, true, dir);
        try t.expectEqual(@as(u8, @intFromBool(i != 0 and i != 3)), status);
        if (i == 1) try t.expect(std.mem.find(u8, out.written(), "dependency_hits=2 import_hits=1") != null);
        try t.expectEqual(i == 2, std.mem.find(u8, out.written(), "preparse_hits=1") != null);
    }
}
