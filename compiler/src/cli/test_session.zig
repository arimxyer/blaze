const std = @import("std");
const builtin = @import("builtin");
const workspace = @import("../sema/workspace/mod.zig");
const Observations = @import("../front/macro/mod.zig").Observations;
const Probe = @import("../store/artifact_cache.zig").Probe;
const Watch = @import("../store/linux_watch.zig").Watch;
const common = @import("common.zig");
const Bytes = []const u8;
const Io = std.Io;

/// The foreground command owns the verified mappings and dependency trees.
/// Nothing in this object may borrow an invocation's scratch allocator.
pub const Session = struct {
    pub const supported = builtin.os.tag == .linux and builtin.cpu.arch == .x86_64;
    tables: Probe.Tables = .{},
    artifacts: Probe.Live = .{},
    resident: workspace.Resident = .{},
    transforms: workspace.Transforms = .{},
    imports: workspace.ImportCache = .{},
    semantics: @import("../sema/declarations.zig").Session = .{},
    watch: Watch,
    armed: bool = false,
    /// Rows of the resident test table that this command selects. Its
    /// arguments are fixed, so only a replaced table changes the answer.
    selected: ?[]const u32 = null,

    pub fn init(gpa: std.mem.Allocator) !Session {
        return .{ .watch = try Watch.init(gpa) };
    }

    pub fn deinit(self: *Session) void {
        self.forgetSelection();
        self.semantics.deinit();
        self.imports.deinit();
        self.transforms.deinit();
        self.artifacts.deinit();
        self.tables.deinit();
        self.resident.deinit(std.heap.smp_allocator);
        self.watch.deinit();
    }

    pub fn forgetSelection(self: *Session) void {
        if (self.selected) |rows| std.heap.smp_allocator.free(rows);
        self.selected = null;
    }

    pub fn run(gpa: std.mem.Allocator, io: Io, environ: std.process.Environ, args: []const Bytes, stdout: *Io.Writer, cache_dir: ?Io.Dir, comptime execute: anytype) anyerror!u8 {
        var self = try init(gpa);
        defer self.deinit();
        var previous: ?Watch = null;
        defer if (previous) |*old| old.deinit();
        while (true) {
            self.armed = false;
            _ = execute(gpa, io, environ, args, stdout, true, cache_dir, &self) catch |err| blk: {
                if (!self.armed) return err;
                switch (err) {
                    error.Diagnosed => {},
                    error.FileNotFound, error.NotDir, error.CompileError => common.printError(@errorName(err)),
                    else => return err,
                }
                break :blk 1;
            };
            try stdout.flush();

            // Retained subscriptions stay armed throughout a run. A replaced
            // queue must overlap its successor instead: an atomic save or
            // overflow during compilation must not leave us waiting forever.
            var dirty = try self.watch.changed();
            if (previous) |*old| {
                if (try old.changed()) dirty = true;
                old.deinit();
                previous = null;
            }
            if (!dirty) try self.watch.wait();
            if (!try self.watch.advance()) {
                const next = try Watch.init(gpa);
                previous = self.watch;
                self.watch = next;
            }
        }
    }

    pub fn arm(self: *Session, tmp: std.mem.Allocator, io: Io, root: Bytes, deps: []const workspace.DepSpec, libraries: []const Bytes) !void {
        try self.watch.path(root);
        for (deps) |dep| try self.watch.path(dep.path);
        for (libraries) |lib| try self.watch.path(lib);
        self.armed = true;
        const full = try Io.Dir.cwd().realPathFileAlloc(io, root, tmp);
        var parent: ?Bytes = if (workspace.isSource(root)) std.fs.path.dirname(full) else full;
        while (parent) |dir| : (parent = std.fs.path.dirname(dir)) {
            try self.watch.path(try std.fs.path.join(tmp, &.{ dir, "Cargo.toml" }));
        }
        if (!workspace.isSource(root)) try Probe.watchTree(io, full, &self.watch);
    }

    // A failed expansion, type error or empty filter may never publish a
    // journal entry. Keep its reads and negative probes live anyway.
    pub fn observe(self: *Session, inputs: *const Observations, loaded: ?*const workspace.Workspace) !void {
        if (comptime !supported) unreachable;
        inline for (.{ inputs.files, inputs.aliases }) |map| {
            var names = map.keyIterator();
            while (names.next()) |name| try self.watch.path(name.*);
        }
        const ws = loaded orelse return;
        for (ws.files.items(.path), ws.files.items(.crate_id)) |symbol, owner| {
            if (owner >= ws.indexed_crates) try self.watch.path(ws.interner.get(symbol));
        }
    }
};
