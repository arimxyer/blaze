//! Persist a worker's isolated body before publication changes its local IDs.
//! The declaration environment owns ItemIds; a record owns its call table and
//! aligned literal bytes. No IDs from a previous SSA module cross this boundary.
const lower = @import("../../../lower.zig");
const rows = @import("../../../function_cache.zig");
const codec = @import("../../../../store/test_module.zig");
const wire = @import("../../../../store/jit_image.zig");
const jit = @import("../../../../codegen/jit.zig");
const Slot = @import("wave.zig").Slot;
const Wave = @import("wave.zig").Wave;
const std = lower.std;
const ssa = lower.ssa;
const builtin = @import("builtin");

pub fn active(opts: lower.LowerOptions, ws: *const lower.workspace.Workspace) ?*rows.Cache {
    const cache = opts.function_cache orelse return null;
    if (builtin.os.tag != .linux or builtin.cpu.arch != .x86_64 or opts.mode != .native or
        !opts.test_mode or opts.test_panic_addr != @intFromPtr(&jit.blazeTestPanicUnwind) or opts.collect_errors > 1 or cache.environment == null) return null;
    // env! marks the observation set incomplete, including inside workers.
    const inputs = ws.observations orelse return null;
    return if (inputs.incomplete.load(.monotonic)) null else cache;
}

// A concrete nominal impl has one canonical receiver. Reconstruct it from
// this compilation's signature; TypeIds never enter the record.
fn keyFor(cache: *const rows.Cache, res: *const lower.resolve.ResolveResult, tc: *const lower.typeck.TypeContext, item: lower.ItemId) ?lower.MonoKey {
    if (item >= cache.rows.len or !cache.rows[item].reusable) return null;
    const kind = res.items.items(.kind)[item];
    if (kind == .fn_def) return .{ .item_id = item, .self_ty = lower.typeck.TY_ERROR };
    if (kind != .method_def or res.items.items(.flags)[item].is_blanket) return null;
    const sig = tc.fn_sigs.get(item) orelse return null;
    const owner = tc.types.get(sig.owner_type_id);
    const decl = switch (owner.tag) {
        .struct_ty => tc.structs.items(.item_id)[owner.a],
        .enum_ty => tc.enums.items(.item_id)[owner.a],
        else => return null,
    };
    if (decl == lower.NONE or tc.item_to_type.get(decl) != sig.owner_type_id) return null;
    return .{ .item_id = item, .self_ty = sig.owner_type_id };
}

pub fn candidate(cache: *rows.Cache, res: *const lower.resolve.ResolveResult, tc: *const lower.typeck.TypeContext, out: *const lower.LoweredModule, id: lower.FnId) ?*rows.Row {
    const spec = &out.fn_specs.items[id];
    if (spec.kind != .fn_item or spec.subst.len != 0 or spec.subst.const_len != 0 or spec.subst.aliases != null) return null;
    const key = keyFor(cache, res, tc, spec.item_id) orelse return null;
    if (key.self_ty != spec.self_ty) return null;
    const canonical = out.mono_map.get(key) orelse return null;
    return if (canonical == id) &cache.rows[spec.item_id] else null;
}

// The only process-local address and extern accepted here are the test
// panic hook (relocated by the codec) and the catch-unwind ABI's _longjmp.
// The two global words are fixed ABI offsets, not allocated static slots.
fn portable(f: *const ssa.Function, calls: usize, data_len: usize) ?usize {
    const panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind);
    const insts = f.insts.slice();
    const ops = insts.items(.op);
    var fixups: usize = 0;
    for (ops, insts.items(.lhs), insts.items(.rhs), insts.items(.aux), 0..) |op, lhs, rhs, aux, i| switch (op) {
        .call => {
            if (aux >= calls) return null;
            fixups += 1;
        },
        .str_ptr => {
            if (lhs > data_len or rhs > data_len - lhs) return null;
            fixups += 1;
        },
        .extern_addr => {
            if (lhs != 0) return null;
            fixups += 1;
        },
        .global_addr => if (lhs != lower.runtime_helpers.CATCH_TOP_OFF and lhs != lower.runtime_helpers.PANICKING_OFF) return null,
        .fn_ptr => return null,
        .const_u64 => if (insts.items(.ty)[i] == .ptr and f.constValueAt(i) != 0 and f.constValueAt(i) != panic_addr) return null,
        .call_indirect => if (ops[aux] != .extern_addr and
            !(ops[aux] == .const_u64 and insts.items(.ty)[aux] == .ptr and f.constValueAt(aux) == panic_addr)) return null,
        else => {},
    };
    return fixups;
}

pub fn capture(cache: *rows.Cache, wave: *const Wave, slot: *const Slot) ![]const u8 {
    if (wave.ws.observations.?.incomplete.load(.monotonic) or slot.static_end != null or slot.statics.count() != 0 or
        slot.constants.len != 0 or slot.entries.len != 0 or slot.lazy.len != 0 or slot.tables.len != 0 or
        slot.live_slots.count() != 0 or slot.closures.len != 0) return &.{};
    if (slot.externs.len != 0 and (slot.externs.len != 1 or !std.mem.eql(u8, slot.externs[0], "_longjmp"))) return &.{};
    const f = &slot.result.?;
    // Inherited helper IDs bypass the local table and thus have no fixup.
    const fixups = portable(f, slot.keys.len, slot.data.len) orelse return &.{};
    if (fixups != slot.fixups.len) return &.{};
    // Keep every discovery in order, even if the builder discarded the call.
    for (slot.keys) |key| switch (key) {
        .known => |id| _ = candidate(cache, wave.res, wave.tc, wave.out, id) orelse return &.{},
        .item => |mono| {
            const plain = keyFor(cache, wave.res, wave.tc, mono.item_id) orelse return &.{};
            if (!std.meta.eql(mono, plain)) return &.{};
        },
        else => return &.{},
    };
    const size = 12 + slot.keys.len * 4 + slot.data.len + codec.functionSize(f);
    var w = std.Io.Writer.fixed(try cache.a.alloc(u8, size));
    try wire.put(&w, slot.keys.len);
    for (slot.keys) |key| try wire.put(&w, switch (key) {
        .known => |id| wave.out.fn_specs.items[id].item_id,
        .item => |mono| mono.item_id,
        else => unreachable,
    });
    try wire.put(&w, slot.alignment);
    try wire.put(&w, slot.data.len);
    try w.writeAll(slot.data);
    try codec.writeFunction(&w, f);
    return w.buffered();
}

pub fn load(cache: *const rows.Cache, wave: *const Wave, slot: *Slot, row: *const rows.Row) !bool {
    if (!row.clean or row.ir.len == 0) return false;
    var r = std.Io.Reader.fixed(row.ir);
    const count: usize = try wire.get(&r);
    if (count > cache.rows.len) return error.Corrupt;
    const items = std.mem.bytesAsSlice(lower.ItemId, try r.take(count * 4));
    for (items) |item| {
        if (item >= cache.rows.len) return error.Corrupt;
        // A diagnostic can remove a previously cacheable callee.
        if (keyFor(cache, wave.res, wave.tc, item) == null) return false;
    }
    const alignment = try wire.get(&r);
    if (!std.math.isPowerOfTwo(alignment) or alignment > 1 << 29) return error.Corrupt;
    const data = try r.take(try wire.get(&r));
    var f = try codec.readFunction(wave.gpa, &r, .{ .functions = count, .rodata = data.len, .externs = 1 });
    errdefer f.deinit(wave.gpa);
    const name = wave.out.module.functions.items[slot.id].name;
    const abi = wave.out.fn_abis.items[slot.id];
    const params = lower.buildParamIrTypes(wave.tc, &wave.out.fn_specs.items[slot.id], abi);
    if (r.bufferedLen() != 0 or f.blocks.items.len == 0 or !std.mem.eql(u8, f.name, name) or
        f.param_count != abi.physicalCount() or f.ret_type != abi.ssa_ret_type or
        !std.mem.eql(ssa.IrType, f.param_types[0..f.param_count], params[0..f.param_count]) or
        portable(&f, count, data.len) == null) return error.Corrupt;
    f.name = name;
    slot.* = .{ .id = slot.id, .result = f, .replay = items, .alignment = alignment, .data = data };
    return true;
}

/// Commit only at the original FIFO position. Registration may grow all
/// module tables, including the queue, so never retain pointers into them.
pub fn replay(wave: *Wave, slot: *Slot, scratch: std.mem.Allocator) !void {
    const out = wave.out;
    const items = slot.replay.?;
    const ids = try scratch.alloc(lower.FnId, items.len);
    defer scratch.free(ids);
    for (items, ids) |item, *id| {
        const key = keyFor(wave.opts.function_cache.?, wave.res, wave.tc, item) orelse return error.Corrupt;
        id.* = try lower.ensureMonoFn(wave.gpa, wave.ws, wave.res, wave.tc, out, item, key.self_ty, key.type_args);
    }
    const base = try out.module.addAlignedRodata(wave.gpa, slot.data, slot.alignment);
    const insts = slot.result.?.insts.slice();
    for (insts.items(.op), insts.items(.lhs), insts.items(.aux)) |op, *lhs, *aux| switch (op) {
        .call => aux.* = ids[aux.*],
        .str_ptr => lhs.* += base,
        .extern_addr => lhs.* = try out.module.internExternSym(wave.gpa, "_longjmp"),
        else => {},
    };
    out.module.functions.items[slot.id] = slot.result.?;
    slot.result = null;
}
