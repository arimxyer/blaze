//! Directory test loads: the inventory binds every dependency input and the
//! member file list, but not member source bytes. Keep discovery decisions and
//! just the rows changed by imported macros, not another copy of every heap.
const std = @import("std");
const api = @import("mod.zig");
const Graph = @import("graph.zig").CargoGraph;
const macro = @import("../../front/macro/mod.zig");
const manifest = @import("../../front/manifest.zig");
const registry = @import("../../store/registry_store.zig");
const codec = @import("../table_codec.zig");
const Spec = @import("../parallel_loader.zig").CrateLoadSpec;
const A = std.mem.Allocator;
const B = []const u8;

const Package = struct {
    name: B,
    links: ?B,
    start: u32,
    cfg: macro.CfgEnv,
};
const Source = struct {
    name: B,
    path: B,
    locked: ?manifest.LockPackage,
};
const Header = struct {
    root_cfg: macro.CfgEnv,
    packages: []Package,
    sources: []Source,
    symbols: []B,
    edges: []const api.CrateDepEdge,
    registry_dirs: []const B,
    files: @FieldType(macro.Observations, "files"),
    aliases: @FieldType(macro.Observations, "aliases"),
    expanded: []const u32,
};

pub const Plan = struct {
    header: Header,
    overlay: registry.Overlay,

    pub fn open(graph: *Graph, bytes: B, opts: api.LoadOptions) !?Plan {
        const obs = graph.observations orelse return null;
        var overlay = registry.Overlay.init(obs.arena, bytes);
        var r = std.Io.Reader.fixed(try overlay.header());
        var h: Header = undefined;
        try codec.read(obs.arena, &r, &h);
        if (r.bufferedLen() != 0 or h.sources.len == 0 or h.packages.len <= h.sources.len) return error.Corrupt;
        if (h.packages.len - h.sources.len != graph.packages.items.len) return null;
        // A newly installed registry source can precede a previous match.
        if (h.registry_dirs.len != 0) {
            try @import("packages.zig").indexRegistries(graph, opts.cargoPaths());
            if (graph.registry_dirs.items.len != h.registry_dirs.len) return null;
            for (graph.registry_dirs.items, h.registry_dirs) |now, old| if (!std.mem.eql(u8, now, old)) return null;
        }
        // Keep absent module candidates, canonical aliases and include inputs
        // alive for the next inventory even when the loader never opens them.
        var files = h.files.iterator();
        while (files.next()) |file| {
            const entry = try obs.files.getOrPut(obs.arena, file.key_ptr.*);
            if (entry.found_existing and !std.meta.eql(entry.value_ptr.*, file.value_ptr.*)) obs.skip();
            entry.value_ptr.* = file.value_ptr.*;
        }
        var aliases = h.aliases.iterator();
        while (aliases.next()) |alias| try obs.alias(graph.io, alias.key_ptr.*, alias.value_ptr.*);
        graph.packages.items[0].cfg = h.root_cfg;
        return .{ .header = h, .overlay = overlay };
    }

    pub fn restore(self: *const Plan, graph: *Graph, ws: *api.Workspace, gpa: A) ![]Spec {
        const h = self.header;
        const members = ws.crates.len;
        try graph.packages.ensureTotalCapacity(graph.tmp, h.packages.len);
        for (h.packages, 0..) |pkg, i| {
            if (pkg.start > h.edges.len) return error.Corrupt;
            if (i >= members) graph.packages.appendAssumeCapacity(.{ .dir = "", .m = .{} });
            const dst = &graph.packages.items[i];
            dst.cfg = pkg.cfg;
            dst.edge_start = pkg.start;
            dst.m.package.name = pkg.name;
            dst.m.package.links = pkg.links;
        }
        for (h.symbols) |name| _ = try ws.interner.intern(gpa, name);
        for (h.edges) |edge| {
            if (edge.from >= h.packages.len or edge.to >= h.packages.len or edge.alias.index() >= ws.interner.count()) return error.Corrupt;
        }
        try ws.crate_dep_edges.appendSlice(gpa, h.edges);
        const specs = try graph.tmp.alloc(Spec, h.sources.len);
        for (specs, h.sources, members..) |*spec, *source, i| {
            spec.* = .{ .crate_id = @intCast(i), .name = source.name, .root_path = source.path, .cfg = h.packages[i].cfg, .locked = if (source.locked) |*lock| lock else null };
        }
        ws.dependency_hits = specs.len;
        return specs;
    }
};

pub fn capture(graph: *Graph, ws: *api.Workspace, root_cfg: macro.CfgEnv, specs: []const Spec, first_symbol: usize, symbol_end: usize, expanded: []const u32) !void {
    const obs = graph.observations.?;
    if (obs.incomplete.load(.monotonic)) return;
    const packages = try graph.tmp.alloc(Package, graph.packages.items.len);
    for (packages, graph.packages.items) |*dst, pkg| {
        dst.* = .{ .name = pkg.m.package.name, .links = pkg.m.package.links, .start = pkg.edge_start, .cfg = pkg.cfg };
    }
    const sources = try graph.tmp.alloc(Source, specs.len);
    for (sources, specs) |*dst, spec| {
        dst.* = .{ .name = spec.name, .path = spec.root_path, .locked = if (spec.locked) |lock| .{ .name = lock.name, .version = lock.version, .source = lock.source, .checksum = lock.checksum } else null };
    }
    const symbols = try graph.tmp.alloc(B, symbol_end - first_symbol);
    for (symbols, first_symbol..) |*name, i| name.* = ws.interner.get(@fromBackingInt(@intCast(i)));
    var buffer = std.Io.Writer.Allocating.init(graph.tmp);
    try codec.write(&buffer.writer, Header{
        .root_cfg = root_cfg,
        .packages = packages,
        .sources = sources,
        .symbols = symbols,
        .edges = ws.crate_dep_edges.items,
        .registry_dirs = graph.registry_dirs.items,
        .files = obs.files,
        .aliases = obs.aliases,
        .expanded = expanded,
    });
    ws.dependency_snapshot = try registry.encodeOverlay(obs.arena, buffer.written(), ws, expanded);
}
