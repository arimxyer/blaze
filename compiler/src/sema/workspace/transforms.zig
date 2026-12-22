//! One watch command, with a fixed Rust patch policy. The previous workspace
//! must be released before the next load: patched rows borrow the output bytes,
//! tokens and AST.
const std = @import("std");
const cas = @import("../../cas.zig");
const lang = @import("../../lang/mod.zig");
const macro = @import("../../front/macro/mod.zig");
const api = @import("mod.zig");

pub const Transforms = struct {
    const allocator = std.heap.smp_allocator;
    entries: std.ArrayList(?Entry) = .empty,

    const Entry = struct {
        input: union(enum) { id: cas.ContentId, bytes: []const u8 },
        output: ?[]u8,
        content_id: cas.ContentId,
        hit: bool = false,
        /// Only patched files have one. It goes stale together with the input.
        parsed: ?*Parsed = null,

        fn matches(self: *const Entry, content_id: cas.ContentId, src: []const u8) bool {
            return switch (self.input) {
                .id => |id| cas.idEql(id, content_id),
                .bytes => |bytes| std.mem.eql(u8, bytes, src),
            };
        }
    };

    /// The parse of one output under one cfg.
    const Parsed = struct {
        cfg: cas.ContentId,
        arena: std.heap.ArenaAllocator,
        row: api.SourceFileRow,

        fn init(key: cas.ContentId, row: api.SourceFileRow, src: []u8, cfg: macro.CfgEnv) !*Parsed {
            const self = try allocator.create(Parsed);
            errdefer allocator.destroy(self);
            self.cfg = key;
            self.arena = .init(allocator);
            errdefer self.arena.deinit();
            self.row = try api.parseExpanded(self.arena.allocator(), row, src, cfg, false);
            return self;
        }

        fn deinit(self: *Parsed) void {
            self.arena.deinit();
            allocator.destroy(self);
        }
    };

    pub const Reuse = union(enum) {
        /// `expand` must do new work.
        stale,
        /// The patch leaves the row as loaded.
        unchanged,
        patched: api.SourceFileRow,
    };

    pub fn deinit(self: *Transforms) void {
        for (0..self.entries.items.len) |i| self.clear(i);
        self.entries.deinit(allocator);
        self.* = .{};
    }

    pub fn clear(self: *Transforms, i: usize) void {
        const entry = self.entries.items[i] orelse return;
        if (entry.input == .bytes) allocator.free(entry.input.bytes);
        if (entry.parsed) |parsed| parsed.deinit();
        if (entry.output) |output| allocator.free(output);
        self.entries.items[i] = null;
    }

    // File order is only a lookup hint. Each worker has exclusive access to
    // one slot, even when two crates load the same path with different macros.
    pub fn prepare(self: *Transforms, count: usize) !void {
        const old = self.entries.items.len;
        if (count < old) for (count..old) |i| self.clear(i);
        try self.entries.resize(allocator, count);
        if (count > old) @memset(self.entries.items[old..], null);
    }

    /// Patched output is reparsed under the row's own cfg and this load's mode.
    pub fn reparseCfg(env: macro.CfgEnv, opts: api.LoadOptions) macro.CfgEnv {
        var cfg = env;
        cfg.is_test = opts.include_tests;
        if (cfg.features.len == 0) cfg.features = opts.features;
        return cfg;
    }

    /// Answer a row without patching, lexing or parsing, when nothing changed.
    pub fn reuse(self: *Transforms, i: usize, files: std.MultiArrayList(api.SourceFileRow).Slice, opts: api.LoadOptions) Reuse {
        const entry = self.lookup(i, files.items(.content_id)[i], files.items(.src)[i]) orelse return .stale;
        if (entry.output == null) return .unchanged;
        const parsed = entry.parsed orelse return .stale;
        if (!cas.idEql(parsed.cfg, cfgKey(reparseCfg(files.items(.ast)[i].cfg_env, opts)))) return .stale;
        return .{ .patched = borrow(entry, files.items(.path)[i], files.items(.crate_id)[i]) };
    }

    /// Patch and parse a row, reusing whichever half is still current. Null
    /// keeps the loaded row. The result borrows this slot.
    pub fn expand(self: *Transforms, i: usize, row: *const api.SourceFileRow, config: lang.PatchConfig, opts: api.LoadOptions) !?api.SourceFileRow {
        const entry = self.lookup(i, row.content_id, row.src) orelse try self.patch(i, row, config);
        const output = entry.output orelse return null;
        const cfg = reparseCfg(row.ast.cfg_env, opts);
        const key = cfgKey(cfg);
        if (entry.parsed == null or !cas.idEql(entry.parsed.?.cfg, key)) {
            const next = try Parsed.init(key, row.*, output, cfg);
            if (entry.parsed) |old| old.deinit();
            entry.parsed = next;
        }
        return borrow(entry, row.path, row.crate_id);
    }

    fn lookup(self: *Transforms, i: usize, content_id: cas.ContentId, src: []const u8) ?*Entry {
        if (self.entries.items[i]) |*entry| {
            if (!entry.matches(content_id, src)) return null;
            // The first load can precede the resident generation. Drop
            // its byte witness once the loader supplies an exact ID.
            if (entry.input == .bytes and !cas.idEql(content_id, cas.zero_id)) {
                allocator.free(entry.input.bytes);
                entry.input = .{ .id = content_id };
            }
            entry.hit = true;
            return entry;
        }
        return null;
    }

    fn patch(self: *Transforms, i: usize, row: *const api.SourceFileRow, config: lang.PatchConfig) !*Entry {
        self.clear(i);
        // patchRust owns its output. Keep neither the caller's source nor
        // its tokens or cfg. A null output is a result, not a validation pass.
        const output = try lang.patchRust(allocator, row.src, &row.lexed, config);
        errdefer if (output) |bytes| allocator.free(bytes);
        const known = !cas.idEql(row.content_id, cas.zero_id);
        self.entries.items[i] = .{
            .input = if (known) .{ .id = row.content_id } else .{ .bytes = try allocator.dupe(u8, row.src) },
            .output = output,
            .content_id = if (output == null and known) row.content_id else cas.hashDomain("blaze.src.v1", output orelse row.src),
        };
        return &self.entries.items[i].?;
    }

    // Workspace teardown must not free a borrowed row.
    fn borrow(entry: *const Entry, path: api.SymId, crate_id: api.CrateId) api.SourceFileRow {
        var row = entry.parsed.?.row;
        row.path = path;
        row.crate_id = crate_id;
        row.content_id = entry.content_id;
        row.owns_src = false;
        return row;
    }

    // The parser retains a cfg copy only for files with macro calls, so the
    // key covers the cfg that was passed, not the one the AST kept.
    fn cfgKey(cfg: macro.CfgEnv) cas.ContentId {
        return api.depPackKey(&.{ .name = "", .version = "" }, "transforms", cfg, cfg.is_test);
    }

    /// Publish after commitExpanded, which replaces the entire row.
    pub fn publish(self: *const Transforms, ws: *api.Workspace, i: usize) void {
        const entry = self.entries.items[i] orelse return;
        ws.files.items(.content_id)[i] = entry.content_id;
        ws.transform_hits += @intFromBool(entry.hit);
    }
};
