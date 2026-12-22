//! A single inotify queue covers one compiler session's inputs. Subscribe to
//! each parent before resolving its child, including absent paths and aliases.
//!
//! Subscriptions outlive a run. A cached lookup is either current or has an
//! undrained event that will dirty the run using it. Each run names its inputs
//! again: that rearms the lookups an event dropped, and stamps the rest.
const std = @import("std");
const os = @import("builtin").os.tag;
const linux = std.os.linux;
const IN = linux.IN;
const discovery = @import("../sema/workspace/discovery.zig");
const Bytes = []const u8;

pub const Watch = struct {
    fd: i32,
    /// Mounting over a directory sends it no event, so inotify alone cannot
    /// prove a cached lookup. Without this descriptor, never retain a queue.
    mounts: ?i32,
    root: *Node = undefined,
    cwd: Lookup = .{},
    arena: std.heap.ArenaAllocator,
    nodes: std.AutoHashMapUnmanaged(i32, *Node) = .empty,
    parents: std.StringHashMapUnmanaged(Lookup) = .empty,
    /// Borrow an arena-owned key, not an entry pointer a map growth can move.
    recent_parent: struct { name: Bytes = "", lookup: Lookup = .{} } = .{},
    /// The current run, and the oldest run whose inputs still matter. They
    /// differ while a run executes: it may fail before naming every input.
    run: u32 = 1,
    floor: u32 = 1,
    /// Records allocated by this queue, and those the current run stamped.
    stored: usize = 0,
    live: usize = 0,
    invalid: bool = false,

    const Kind = enum { unknown, directory, file };

    /// Linux shares a watch descriptor between all names of an inode.
    const Node = struct {
        children: std.StringHashMapUnmanaged(Edge) = .empty,
        seen: u32 = 0,
        scan: u32 = 0,
        // The kernel removed this descriptor. Edges resolve again on use.
        dead: bool = false,
    };

    const Edge = struct {
        to: Target = .unbound,
        seen: u32 = 0,
        // Later components were resolved through this name.
        traversed: bool = false,
    };

    /// Keep a link's text, not its destination. Walking the text again stamps
    /// and checks every component of the target.
    const Target = union(enum) { unbound, missing, node: *Node, link: Bytes };

    const Lookup = struct { seen: u32 = 0, node: ?*Node = null };

    pub fn init(a: std.mem.Allocator) !Watch {
        if (os != .linux) return error.UnsupportedPlatform;
        const result = linux.inotify_init1(IN.CLOEXEC | IN.NONBLOCK);
        if (linux.errno(result) != .SUCCESS) return watchError(linux.errno(result));
        const fd: i32 = @intCast(result);
        errdefer _ = linux.close(fd);
        const table = linux.open("/proc/self/mountinfo", .{ .CLOEXEC = true }, 0);
        const mounts: ?i32 = if (linux.errno(table) == .SUCCESS) @intCast(table) else null;
        errdefer if (mounts) |m| {
            _ = linux.close(m);
        };
        var self: Watch = .{ .fd = fd, .mounts = mounts, .arena = std.heap.ArenaAllocator.init(a) };
        errdefer self.arena.deinit();
        self.root = try self.adopt(try subscribe(fd, "/", true) orelse return error.FileNotFound);
        self.touch(&self.root.seen);
        return self;
    }

    pub fn deinit(self: *Watch) void {
        if (os == .linux) {
            _ = linux.close(self.fd);
            if (self.mounts) |m| _ = linux.close(m);
        }
        self.arena.deinit();
    }

    /// Start another run on this queue. False means the caller must arm a new
    /// Watch, and keep this one until that run ends to cover the gap.
    pub fn advance(self: *Watch) !bool {
        // Old names, replaced inodes and their descriptors stay allocated.
        // Rebuilding bounds them by the size of the live set.
        if (self.invalid or self.run == std.math.maxInt(u32) or self.stored > 2 * self.live + 1024) return false;
        if (try self.remounted()) return false;
        self.floor = self.run;
        self.run += 1;
        self.live = 0;
        self.touch(&self.root.seen);
        return true;
    }

    fn remounted(self: *Watch) !bool {
        var fds = [_]std.posix.pollfd{.{ .fd = self.mounts orelse return true, .events = std.posix.POLL.PRI, .revents = 0 }};
        return try std.posix.poll(&fds, 0) != 0;
    }

    /// Cover this directory's source, manifest and subdirectory entries.
    /// The inventory walk registers each traversed directory separately.
    pub fn tree(self: *Watch, name: Bytes) !void {
        if (os != .linux) return error.UnsupportedPlatform;
        const node = try self.directory(name) orelse return;
        node.scan = self.run;
    }

    /// Observe the named inode and its path, not unrelated siblings.
    pub fn path(self: *Watch, name: Bytes) !void {
        return self.watchPath(name, .unknown);
    }

    /// Register a regular entry read after arming its parent directory.
    /// That parent's events cover replacement between enumeration and
    /// subscription. Unknown entries and symlinks must use path instead.
    pub fn regularFile(self: *Watch, name: Bytes) !void {
        return self.watchPath(name, .file);
    }

    fn watchPath(self: *Watch, name: Bytes, kind: Kind) !void {
        if (os != .linux) return error.UnsupportedPlatform;
        // Share directory lookups with inventory and resolve each spelling's
        // ancestors only once per run. Keep symlinks and '..' in the spelling.
        const slash = std.mem.lastIndexOfScalar(u8, name, '/') orelse {
            _ = try self.resolve(name, 0, kind);
            return;
        };
        const parent = if (slash == 0) name[0..1] else name[0..slash];
        const dir = try self.directory(parent) orelse return;
        const leaf = name[slash + 1 ..];
        if (leaf.len == 0 or std.mem.eql(u8, leaf, ".")) return;
        if (std.mem.findScalar(u8, leaf, 0) != null) return error.InvalidPath;
        _ = try self.child(dir, name, leaf, 0, kind);
    }

    fn directory(self: *Watch, name: Bytes) anyerror!?*Node {
        if (self.recent_parent.lookup.seen == self.run and std.mem.eql(u8, self.recent_parent.name, name))
            return self.recent_parent.lookup.node;
        if (self.parents.getEntry(name)) |entry| {
            if (entry.value_ptr.seen == self.run) {
                self.recent_parent = .{ .name = entry.key_ptr.*, .lookup = entry.value_ptr.* };
                return entry.value_ptr.node;
            }
        }
        if (name.len == 0 or std.mem.findScalar(u8, name, 0) != null) return error.InvalidPath;
        // Do not hold a map entry across recursion: inserting an ancestor can
        // grow the map. The component graph still owns invalidation and watches.
        const node = if (std.mem.lastIndexOfScalar(u8, name, '/')) |slash| blk: {
            // Root and trailing separators need no new child component.
            if (slash == name.len - 1) break :blk try self.resolve(name, 0, .directory);
            const parent = if (slash == 0) name[0..1] else name[0..slash];
            const dir = try self.directory(parent) orelse break :blk null;
            const leaf = name[slash + 1 ..];
            if (std.mem.eql(u8, leaf, ".")) break :blk dir;
            break :blk try self.child(dir, name, leaf, 0, .directory);
        } else try self.resolve(name, 0, .directory);
        const entry = try self.slot(Lookup, &self.parents, name);
        entry.value_ptr.node = node;
        self.touch(&entry.value_ptr.seen);
        self.recent_parent = .{ .name = entry.key_ptr.*, .lookup = entry.value_ptr.* };
        return node;
    }

    fn touch(self: *Watch, seen: *u32) void {
        if (seen.* == self.run) return;
        seen.* = self.run;
        self.live += 1;
    }

    fn slot(self: *Watch, comptime V: type, map: *std.StringHashMapUnmanaged(V), key: Bytes) !std.StringHashMapUnmanaged(V).Entry {
        if (map.getEntry(key)) |known| return known;
        const a = self.arena.allocator();
        const entry = try map.getOrPutValue(a, try a.dupe(u8, key), .{});
        self.stored += 1;
        return .{ .key_ptr = entry.key_ptr, .value_ptr = entry.value_ptr };
    }

    fn adopt(self: *Watch, wd: i32) !*Node {
        const a = self.arena.allocator();
        const entry = try self.nodes.getOrPut(a, wd);
        if (entry.found_existing) return entry.value_ptr.*;
        errdefer _ = self.nodes.remove(wd);
        const node = try a.create(Node);
        node.* = .{};
        entry.value_ptr.* = node;
        self.stored += 1;
        return node;
    }

    fn currentDirectory(self: *Watch) !*Node {
        if (self.cwd.seen != self.run) {
            var buf: [linux.PATH_MAX]u8 = undefined;
            const len = linux.getcwd(&buf, buf.len);
            if (linux.errno(len) != .SUCCESS) return watchError(linux.errno(len));
            if (buf[0] != '/') return error.FileNotFound;
            self.cwd.node = try self.resolve(buf[0 .. len - 1], 0, .directory);
            self.touch(&self.cwd.seen);
        }
        return self.cwd.node orelse error.FileNotFound;
    }

    fn resolve(self: *Watch, name: Bytes, links: u8, last_kind: Kind) anyerror!?*Node {
        if (name.len == 0 or std.mem.findScalar(u8, name, 0) != null) return error.InvalidPath;
        var node = if (name[0] == '/') self.root else try self.currentDirectory();
        var parts = std.mem.tokenizeScalar(u8, name, '/');
        while (parts.next()) |part| {
            if (std.mem.eql(u8, part, ".")) continue;
            const kind: Kind = if (parts.index < name.len) .directory else last_kind;
            node = try self.child(node, name[0..parts.index], part, links, kind) orelse return null;
        }
        return node;
    }

    fn child(self: *Watch, dir: *Node, prefix: Bytes, part: Bytes, links: u8, kind: Kind) anyerror!?*Node {
        const edge = (try self.slot(Edge, &dir.children, part)).value_ptr;
        const bound = switch (edge.to) {
            .unbound => false,
            .node => |node| !node.dead,
            .missing, .link => true,
        };
        if (!bound) edge.to = try self.bind(prefix, kind);
        if (kind == .directory) edge.traversed = true;
        self.touch(&edge.seen);
        const target = switch (edge.to) {
            .unbound => unreachable,
            .missing => return null,
            .node => |node| {
                self.touch(&node.seen);
                return node;
            },
            .link => |text| text,
        };
        if (links == 40) return error.SymLinkLoop;
        // Do not collapse '..' lexically: a preceding link can change its
        // meaning. Watch every component of the target, even a dangling one.
        const base = if (target[0] == '/') 0 else prefix.len - part.len;
        var buf: [linux.PATH_MAX]u8 = undefined;
        if (base + target.len >= buf.len) return error.NameTooLong;
        @memcpy(buf[0..base], prefix[0..base]);
        @memcpy(buf[base..][0..target.len], target);
        return self.resolve(buf[0 .. base + target.len], links + 1, kind);
    }

    fn bind(self: *Watch, prefix: Bytes, kind: Kind) !Target {
        const z = try std.posix.toPosixPath(prefix);
        if (kind == .directory) {
            // ONLYDIR plus DONT_FOLLOW proves an ordinary directory in the
            // subscription itself. Only links need a separate readlink.
            if (subscribe(self.fd, &z, true)) |wd| {
                return if (wd) |id| .{ .node = try self.adopt(id) } else .missing;
            } else |err| switch (err) {
                error.NotDir => {},
                else => return err,
            }
        }
        if (kind != .file) {
            var target: [linux.PATH_MAX]u8 = undefined;
            const n = linux.readlink(&z, &target, target.len);
            switch (linux.errno(n)) {
                .INVAL => {}, // Not a symlink.
                .NOENT, .NOTDIR => return .missing,
                .SUCCESS => {
                    const text = try self.arena.allocator().dupe(u8, target[0..n]);
                    self.stored += 1;
                    return .{ .link = text };
                },
                else => |err| return watchError(err),
            }
        }
        const wd = try subscribe(self.fd, &z, false) orelse return .missing;
        return .{ .node = try self.adopt(wd) };
    }

    const entries = IN.CREATE | IN.DELETE | IN.MOVE;

    fn subscribe(fd: i32, name: [*:0]const u8, only_dir: bool) !?i32 {
        const mask = entries | IN.DELETE_SELF | IN.MOVE_SELF | IN.MODIFY | IN.CLOSE_WRITE | IN.ATTRIB | IN.DONT_FOLLOW | (if (only_dir) @as(u32, IN.ONLYDIR) else 0);
        const wd = linux.inotify_add_watch(fd, name, mask);
        return switch (linux.errno(wd)) {
            .SUCCESS => @intCast(wd),
            .NOENT => null,
            .NOTDIR => if (only_dir) error.NotDir else null,
            else => |err| watchError(err),
        };
    }

    fn watchError(err: linux.E) anyerror {
        return switch (err) {
            .ACCES, .PERM => error.AccessDenied,
            .MFILE => error.ProcessFdQuotaExceeded,
            .NFILE => error.SystemFdQuotaExceeded,
            .NOSPC => error.UserWatchQuotaExceeded,
            .NOMEM => error.SystemResources,
            .LOOP => error.SymLinkLoop,
            .NAMETOOLONG, .RANGE => error.NameTooLong,
            .NOENT => error.FileNotFound,
            else => error.InotifyFailed,
        };
    }

    fn discovered(name: Bytes, mask: u32) bool {
        if (mask & IN.ISDIR != 0) return !discovery.isIgnoredDir(name);
        return discovery.isSource(name) or std.mem.eql(u8, name, "Cargo.toml") or std.mem.eql(u8, name, "Cargo.lock");
    }

    /// Drop the lookups this event disproves, whichever run made them, and
    /// report whether it concerns an input that still matters.
    fn apply(self: *Watch, event: *const linux.inotify_event) bool {
        // Overflow has wd = -1 and invalidates the whole queue.
        if (event.mask & (IN.Q_OVERFLOW | IN.UNMOUNT) != 0) {
            self.invalid = true;
            return true;
        }
        const node = self.nodes.get(event.wd) orelse return false;
        const name = event.getName() orelse {
            if (event.mask & IN.IGNORED != 0) {
                node.dead = true;
                _ = self.nodes.remove(event.wd);
            }
            return node.seen >= self.floor;
        };
        const scanned = node.scan >= self.floor and discovered(name, event.mask);
        const edge = node.children.getPtr(name) orelse return scanned;
        if (event.mask & entries != 0) {
            // Names below a replaced directory or link may have resolved in
            // the new tree but been cached under the old inode, which can
            // reappear elsewhere. Such a queue cannot be repaired locally.
            const reached = switch (edge.to) {
                .node, .link => true,
                .unbound, .missing => false,
            };
            if (edge.traversed and reached) self.invalid = true else edge.* = .{ .seen = edge.seen };
        }
        return scanned or edge.seen >= self.floor;
    }

    /// Drain whole kernel records, coalescing a save's directory and inode
    /// notifications. After a hit, advance or replace the queue and name the
    /// inputs again before waiting.
    pub fn changed(self: *Watch) !bool {
        if (os != .linux) return error.UnsupportedPlatform;
        const Event = linux.inotify_event;
        var buf: [16384]u8 align(@alignOf(Event)) = undefined;
        var dirty = false;
        while (true) {
            const n = std.posix.read(self.fd, &buf) catch |err| switch (err) {
                error.WouldBlock => return dirty,
                else => return err,
            };
            if (n == 0) return error.UnexpectedEof;
            var pos: usize = 0;
            while (pos < n) {
                const event: *const Event = @ptrCast(@alignCast(&buf[pos]));
                // Every record can disprove a lookup, even after a hit.
                if (self.apply(event)) dirty = true;
                pos += @sizeOf(Event) + event.len;
            }
        }
    }

    /// Call after changed reports a finished run clean. From here only the
    /// inputs which that run named can wake the session.
    pub fn wait(self: *Watch) !void {
        if (os != .linux) return error.UnsupportedPlatform;
        self.floor = self.run;
        var fds = [_]std.posix.pollfd{.{ .fd = self.fd, .events = std.posix.POLL.IN, .revents = 0 }};
        while (true) {
            _ = try std.posix.poll(&fds, -1);
            if (fds[0].revents & (std.posix.POLL.ERR | std.posix.POLL.HUP | std.posix.POLL.NVAL) != 0) return error.InotifyFailed;
            if (try self.changed()) return;
        }
    }
};

const t = std.testing;

test "linux watch: inode edits, sibling filtering and atomic replacement" {
    if (os != .linux) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(t.io, .{ .sub_path = "input", .data = "first" });
    try tmp.dir.hardLink("input", tmp.dir, "other-name", t.io, .{});
    const name = try tmp.dir.realPathFileAlloc(t.io, "input", t.allocator);
    defer t.allocator.free(name);
    var watch = try Watch.init(t.allocator);
    defer watch.deinit();
    try watch.path(std.fs.path.dirname(name).?);
    try watch.regularFile(name);
    try watch.path(name);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "temp.rs", .data = "replacement" });
    try t.expect(!try watch.changed());
    try tmp.dir.writeFile(t.io, .{ .sub_path = "other-name", .data = "second" });
    try t.expect(try watch.changed());
    try t.expect(!try watch.changed());
    try tmp.dir.rename("temp.rs", tmp.dir, "input", t.io);
    try t.expect(try watch.changed());
}

test "linux watch: dangling relative link tracks the first missing target component" {
    if (os != .linux) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.symLink(t.io, "missing/data", "alias", .{});
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);
    var watch = try Watch.init(t.allocator);
    defer watch.deinit();
    {
        const name = try std.fs.path.join(t.allocator, &.{ root, "alias" });
        defer t.allocator.free(name);
        try watch.path(name);
    }
    try tmp.dir.createDirPath(t.io, "unrelated");
    try t.expect(!try watch.changed());
    try tmp.dir.createDirPath(t.io, "missing");
    try t.expect(try watch.changed());
}

test "linux watch: relative input follows a link and observes replacement of its ancestor" {
    if (os != .linux) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "dir");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "value", .data = "first" });
    try tmp.dir.symLink(t.io, "../value", "dir/alias", .{});
    const cwd = try std.process.currentPathAlloc(t.io, t.allocator);
    defer t.allocator.free(cwd);
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);
    const relative = try std.fs.path.relativeAlloc(t.allocator, cwd, null, cwd, root);
    defer t.allocator.free(relative);
    const name = try std.fs.path.join(t.allocator, &.{ relative, "dir/alias" });
    defer t.allocator.free(name);
    var watch = try Watch.init(t.allocator);
    defer watch.deinit();
    try watch.path(name);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "value", .data = "second" });
    try t.expect(try watch.changed());
    try tmp.dir.rename("dir", tmp.dir, "moved", t.io);
    try t.expect(try watch.changed());
}

test "linux watch: directory links preserve dot-dot and target ancestor coverage" {
    if (os != .linux) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(t.io, "real/inner");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "real/data", .data = "first" });
    try tmp.dir.symLink(t.io, "real/inner", "alias", .{});
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);
    const name = try std.fs.path.join(t.allocator, &.{ root, "alias/../data" });
    defer t.allocator.free(name);
    var watch = try Watch.init(t.allocator);
    defer watch.deinit();
    try watch.path(name);
    try tmp.dir.writeFile(t.io, .{ .sub_path = "real/data", .data = "second" });
    try t.expect(try watch.changed());
    try tmp.dir.rename("real/inner", tmp.dir, "real/moved", t.io);
    try t.expect(try watch.changed());
}

test "linux watch: tree filters generated directories and unrelated writes" {
    if (os != .linux) return error.SkipZigTest;
    var tmp = t.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
    defer t.allocator.free(root);
    const inputs = [_]Bytes{ "lib.rs", "main.bl", "Cargo.toml", "Cargo.lock" };
    for (inputs) |name| try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "old" });
    var watch = try Watch.init(t.allocator);
    defer watch.deinit();
    try watch.tree(root);
    try tmp.dir.createDirPath(t.io, "target");
    try tmp.dir.writeFile(t.io, .{ .sub_path = "log", .data = "output" });
    try t.expect(!try watch.changed());
    for (inputs) |name| {
        try tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = "new" });
        try t.expect(try watch.changed());
    }
    try tmp.dir.createDirPath(t.io, "src");
    try t.expect(try watch.changed());
}

test "linux watch: overflow invalidates even without a watch descriptor" {
    if (os != .linux) return error.SkipZigTest;
    var watch = try Watch.init(t.allocator);
    defer watch.deinit();
    try t.expect(watch.apply(&.{ .wd = -1, .mask = IN.Q_OVERFLOW, .cookie = 0, .len = 0 }));
    try t.expect(!try watch.advance());
}

const Fixture = struct {
    tmp: std.testing.TmpDir,
    root: [:0]u8,
    watch: Watch,

    fn init() !Fixture {
        var tmp = t.tmpDir(.{});
        errdefer tmp.cleanup();
        const root = try tmp.dir.realPathFileAlloc(t.io, ".", t.allocator);
        errdefer t.allocator.free(root);
        return .{ .tmp = tmp, .root = root, .watch = try Watch.init(t.allocator) };
    }

    fn deinit(f: *Fixture) void {
        f.watch.deinit();
        t.allocator.free(f.root);
        f.tmp.cleanup();
    }

    fn arm(f: *Fixture, name: Bytes) !void {
        const full = try std.fs.path.join(t.allocator, &.{ f.root, name });
        defer t.allocator.free(full);
        try f.watch.path(full);
    }

    fn save(f: *Fixture, name: Bytes, data: Bytes) !void {
        try f.tmp.dir.writeFile(t.io, .{ .sub_path = name, .data = data });
    }

    fn rename(f: *Fixture, from: Bytes, to: Bytes) !void {
        try f.tmp.dir.rename(from, f.tmp.dir, to, t.io);
    }
};

test "linux watch: a retained queue follows replaced and recreated files" {
    if (os != .linux) return error.SkipZigTest;
    var f = try Fixture.init();
    defer f.deinit();
    try f.save("input", "first");
    try f.tmp.dir.hardLink("input", f.tmp.dir, "old-inode", t.io, .{});
    try f.arm("input");
    try f.save("temp", "second");
    try f.rename("temp", "input");
    try t.expect(try f.watch.changed());
    for (0..2) |_| {
        try t.expect(try f.watch.advance());
        try f.arm("input");
        try t.expect(!try f.watch.changed());
    }
    // The replaced inode is still alive and subscribed, but not an input.
    try f.save("old-inode", "third");
    try t.expect(!try f.watch.changed());
    try f.save("input", "fourth");
    try t.expect(try f.watch.changed());

    try f.tmp.dir.deleteFile(t.io, "input");
    try t.expect(try f.watch.changed());
    try t.expect(try f.watch.advance());
    try f.arm("input");
    try f.save("input", "fifth");
    try t.expect(try f.watch.changed());
    try t.expect(try f.watch.advance());
    try f.arm("input");
    try f.save("input", "sixth");
    try t.expect(try f.watch.changed());
}

test "linux watch: a retained queue keeps edits made before a run names its inputs" {
    if (os != .linux) return error.SkipZigTest;
    var f = try Fixture.init();
    defer f.deinit();
    try f.save("input", "first");
    try f.save("other", "first");
    try f.arm("input");
    try t.expect(try f.watch.advance());
    try f.save("temp", "second");
    try f.rename("temp", "input");
    try f.arm("input");
    try t.expect(try f.watch.changed());
    // A run that fails early never names this input.
    try t.expect(try f.watch.advance());
    try f.arm("input");
    try t.expect(try f.watch.advance());
    try f.arm("other");
    try f.save("input", "third");
    try t.expect(try f.watch.changed());
    // The next complete run no longer reads it.
    try t.expect(try f.watch.advance());
    try f.arm("other");
    try f.save("input", "fourth");
    try t.expect(!try f.watch.changed());
}

test "linux watch: a retained queue retargets file links" {
    if (os != .linux) return error.SkipZigTest;
    var f = try Fixture.init();
    defer f.deinit();
    try f.save("a", "first");
    try f.save("b", "first");
    try f.tmp.dir.symLink(t.io, "a", "alias", .{});
    try f.arm("alias");
    try f.tmp.dir.symLink(t.io, "b", "temp", .{});
    try f.rename("temp", "alias");
    try t.expect(try f.watch.changed());
    for (0..2) |_| {
        try t.expect(try f.watch.advance());
        try f.arm("alias");
    }
    try f.save("a", "second");
    try t.expect(!try f.watch.changed());
    try f.save("b", "second");
    try t.expect(try f.watch.changed());
}

test "linux watch: replacing a traversed directory or link retires the queue" {
    if (os != .linux) return error.SkipZigTest;
    for ([_]Bytes{ "dir", "alias" }) |name| {
        var f = try Fixture.init();
        defer f.deinit();
        try f.tmp.dir.createDirPath(t.io, "dir");
        try f.tmp.dir.createDirPath(t.io, "other");
        try f.tmp.dir.symLink(t.io, "dir", "alias", .{});
        const input = try std.fs.path.join(t.allocator, &.{ name, "input" });
        defer t.allocator.free(input);
        // Creating a missing input is a local repair.
        try f.arm(input);
        try f.save("dir/input", "first");
        try t.expect(try f.watch.changed());
        try t.expect(try f.watch.advance());
        try f.arm(input);
        try f.rename(name, "moved");
        try f.rename("other", name);
        try t.expect(try f.watch.changed());
        try t.expect(!try f.watch.advance());
    }
}

test "linux watch: abandoned names retire the queue" {
    if (os != .linux) return error.SkipZigTest;
    var f = try Fixture.init();
    defer f.deinit();
    var buf: [32]u8 = undefined;
    for (0..4096) |i| {
        try f.arm(try std.fmt.bufPrint(&buf, "missing-{d}", .{i}));
        if (!try f.watch.advance()) return;
    }
    return error.TestUnexpectedResult;
}

test "linux watch: directory cache rearms missing parents and retains ancestor coverage" {
    if (os != .linux) return error.SkipZigTest;
    var f = try Fixture.init();
    defer f.deinit();
    const invalid = try std.fs.path.join(t.allocator, &.{ f.root, "absent/\x00input" });
    defer t.allocator.free(invalid);
    try t.expectError(error.InvalidPath, f.watch.tree(invalid));
    try f.arm("parent/dir/input");
    try f.arm("parent/dir/other");
    try f.tmp.dir.createDirPath(t.io, "parent/dir");
    try t.expect(try f.watch.changed());
    try f.save("parent/dir/input", "first");
    try f.save("parent/dir/other", "first");
    const dir = try std.fs.path.join(t.allocator, &.{ f.root, "parent/dir" });
    defer t.allocator.free(dir);
    for (0..2) |_| {
        try t.expect(try f.watch.advance());
        try f.watch.tree(dir);
        try f.arm("parent/dir/input");
        try f.arm("parent/dir/other");
        try t.expect(!try f.watch.changed());
    }
    try f.save("parent/dir/input", "second");
    try t.expect(try f.watch.changed());
    try t.expect(try f.watch.advance());
    try f.arm("parent/dir/input");
    try f.arm("parent/dir/other");
    try f.rename("parent", "moved");
    try t.expect(try f.watch.changed());
    try t.expect(!try f.watch.advance());
}
