//! Compiler-local optimized test SSA. The CAS verifies the bytes and compiler
//! identity; keep its mapping alive for borrowed names and test metadata.
const std = @import("std");
const ssa = @import("../ir/ssa/mod.zig");
const lower = @import("../sema/lower.zig");
const abi = @import("../sema/lower/call/abi.zig");
const jit = @import("../codegen/jit.zig");
const wire = @import("jit_image.zig");
const Allocator = std.mem.Allocator;
const Reader = std.Io.Reader;
const Writer = std.Io.Writer;
const Bytes = []const u8;
const magic = "BZTEST01";

pub const Snapshot = struct {
    module: ssa.Module,
    tests: []const lower.LoweredTest,
    ignored: []const Bytes,
    native_links: []const Bytes,
    files: usize,
};

// Reserved wire opcodes distinguish relocations from all literal bit patterns.
// The two immediate columns contain zeroes at these positions, never host VAs.
const panic_tag = 255;
const fork_tag = 254;
const reporter_tag = 253;
const op_count = @typeInfo(ssa.Op).@"enum".field_names.len;
const type_count = @typeInfo(ssa.IrType).@"enum".field_names.len;
const inst_bytes = 2 + 3 * @sizeOf(u32);
const tables = .{ "blocks", "block_preds", "phi_incomings", "call_args" };
const min_function = 4 + 4 + 2 + ssa.MAX_PARAMS + 4 * (tables.len + 1);
comptime {
    std.debug.assert(op_count <= reporter_tag);
    std.debug.assert(@sizeOf(ssa.BlockInfo) == 16 and @sizeOf(ssa.PhiIncoming) == 8 and @sizeOf(ssa.VtableEntry) == 8);
}

fn writeSlice(w: *Writer, items: anytype) !void {
    try wire.put(w, items.len);
    try w.writeAll(std.mem.sliceAsBytes(items));
}

fn writeNames(w: *Writer, names: []const Bytes) !void {
    try wire.put(w, names.len);
    for (names) |name| try writeSlice(w, name);
}

fn writeInsts(w: *Writer, f: *const ssa.Function) !void {
    const insts = f.insts.slice();
    try wire.put(w, insts.len);
    const ops = w.end;
    try w.writeAll(std.mem.sliceAsBytes(insts.items(.op)));
    try w.writeAll(std.mem.sliceAsBytes(insts.items(.ty)));
    const lhs = w.end;
    try w.writeAll(std.mem.sliceAsBytes(insts.items(.lhs)));
    const rhs = w.end;
    try w.writeAll(std.mem.sliceAsBytes(insts.items(.rhs)));
    try w.writeAll(std.mem.sliceAsBytes(insts.items(.aux)));

    // Patch only the output buffer. The runner still needs the original module.
    for (insts.items(.op), insts.items(.ty), 0..) |op, ty, i| {
        var at = i;
        const tag: u8 = if (op == .const_u64 and ty == .ptr) blk: {
            const value = f.constValueAt(i);
            if (value == @intFromPtr(&jit.blazeTestPanicUnwind)) break :blk panic_tag;
            if (abi.test_fork_enabled and value == @intFromPtr(&abi.forkTestProcess)) break :blk fork_tag;
            continue;
        } else if (abi.test_fork_enabled and op == .call_indirect) blk: {
            // Debug fork passes the reporter as an integer. Identify it by the
            // call operand, not by matching arbitrary integer constants.
            const callee = insts.items(.aux)[i];
            if (insts.items(.op)[callee] != .const_u64 or insts.items(.ty)[callee] != .ptr or
                f.constValueAt(callee) != @intFromPtr(&abi.forkTestProcess)) continue;
            const args = f.callArgsOf(i);
            if (args.len != 1) return error.UnrelocatableAddress;
            at = args[0];
            if (insts.items(.op)[at] != .const_u64 or insts.items(.ty)[at] != .u64 or f.constValueAt(at) <= 1)
                return error.UnrelocatableAddress;
            break :blk reporter_tag;
        } else continue;
        w.buffer[ops + at] = tag;
        @memset(w.buffer[lhs + 4 * at ..][0..4], 0);
        @memset(w.buffer[rhs + 4 * at ..][0..4], 0);
    }
}

pub fn functionSize(f: *const ssa.Function) usize {
    var size = min_function + f.name.len + inst_bytes * f.insts.len;
    inline for (tables) |field| size += std.mem.sliceAsBytes(@field(f, field).items).len;
    return size;
}

/// The writer must retain the whole function for the address fixups.
pub fn writeFunction(w: *Writer, f: *const ssa.Function) !void {
    try writeSlice(w, f.name);
    try wire.put(w, f.param_noalias_mask);
    try w.writeAll(&.{ f.param_count, @backingInt(f.ret_type) });
    try w.writeAll(std.mem.asBytes(&f.param_types));
    inline for (tables) |field| try writeSlice(w, @field(f, field).items);
    try writeInsts(w, f);
}

pub fn encode(a: Allocator, snapshot: *const Snapshot) !Bytes {
    // The Apple nested-JIT helpers also embed local addresses, outside this ABI.
    if (@import("../sema/runtime_helpers.zig").NestedJit.supported) return error.UnsupportedPlatform;
    var buf = Writer.Allocating.init(a);
    const w = &buf.writer;
    const m = &snapshot.module;
    try w.writeAll(magic);
    try wire.put(w, snapshot.files);
    try wire.put(w, m.rodata_alignment);
    try writeSlice(w, m.rodata.items);
    try writeSlice(w, m.vtable_entries.items);
    try writeNames(w, m.extern_syms.items);
    try wire.put(w, m.functions.items.len);
    for (m.functions.items) |*f| try writeFunction(w, f);
    try wire.put(w, snapshot.tests.len);
    for (snapshot.tests) |t| {
        try wire.put(w, t.fn_id);
        try w.writeAll(&.{ @intFromBool(t.should_panic), @intFromBool(t.ignored) });
        try writeSlice(w, t.name);
    }
    try writeNames(w, snapshot.ignored);
    try writeNames(w, snapshot.native_links);
    return buf.written();
}

fn count(r: *Reader, min_size: usize) !u32 {
    const n = try wire.get(r);
    if (n > r.bufferedLen() / min_size) return error.Corrupt;
    return n;
}

fn readName(r: *Reader) !Bytes {
    return r.take(try count(r, 1));
}

fn readNames(a: Allocator, r: *Reader) ![]const Bytes {
    const names = try a.alloc(Bytes, try count(r, 4));
    for (names) |*name| name.* = try readName(r);
    return names;
}

fn readList(a: Allocator, r: *Reader, list: anytype) !void {
    const T = std.meta.Elem(@TypeOf(list.items));
    const n = try count(r, @sizeOf(T));
    const items = try a.alloc(T, n);
    const dest = std.mem.sliceAsBytes(items);
    @memcpy(dest, try r.take(dest.len));
    list.* = .fromOwnedSlice(items);
}

fn inBounds(start: u32, len: u32, limit: usize) bool {
    return start <= limit and len <= limit - start;
}

pub const Limits = struct { functions: usize, rodata: usize, externs: usize };

fn readInsts(a: Allocator, r: *Reader, limits: Limits, f: *ssa.Function) !void {
    const n = try count(r, inst_bytes);
    try f.insts.setCapacity(a, n);
    f.insts.len = n;
    const insts = f.insts.slice();
    inline for (.{ .op, .ty, .lhs, .rhs, .aux }) |field| {
        const dest = std.mem.sliceAsBytes(insts.items(field));
        @memcpy(dest, try r.take(dest.len));
    }
    // Validate raw tags before reading either column as an enum.
    const ops = std.mem.sliceAsBytes(insts.items(.op));
    const tys = std.mem.sliceAsBytes(insts.items(.ty));
    for (ops, tys, insts.items(.lhs), insts.items(.rhs), insts.items(.aux)) |*tag, ty, *lhs, *rhs, aux| {
        if (ty >= type_count) return error.Corrupt;
        if (tag.* >= op_count) {
            const expected: ssa.IrType = if (tag.* == reporter_tag) .u64 else .ptr;
            if (ty != @backingInt(expected) or lhs.* != 0 or rhs.* != 0) return error.Corrupt;
            const addr: u64 = switch (tag.*) {
                panic_tag => @intFromPtr(&jit.blazeTestPanicUnwind),
                fork_tag => if (abi.test_fork_enabled) @intFromPtr(&abi.forkTestProcess) else return error.Corrupt,
                reporter_tag => if (abi.test_fork_enabled) abi.testForkReporter() else return error.Corrupt,
                else => return error.Corrupt,
            };
            tag.* = @backingInt(ssa.Op.const_u64);
            lhs.* = @truncate(addr);
            rhs.* = @truncate(addr >> 32);
            continue;
        }
        const op: ssa.Op = @fromBackingInt(tag.*);
        switch (op.operands()) {
            .none => {},
            .lhs => if (lhs.* >= n and !(op == .ret and lhs.* == ssa.NONE)) return error.Corrupt,
            .pair, .triple => if (lhs.* >= n or rhs.* >= n or (op.operands() == .triple and aux >= n)) return error.Corrupt,
            .arguments, .indirect => if (rhs.* > ssa.MAX_PARAMS or !inBounds(lhs.*, rhs.*, f.call_args.items.len) or
                (op == .call_indirect and aux >= n)) return error.Corrupt,
        }
        switch (op) {
            .param => if (aux >= f.param_count) return error.Corrupt,
            .block, .jump => if (aux >= f.blocks.items.len) return error.Corrupt,
            .branch => if (rhs.* >= f.blocks.items.len or aux >= f.blocks.items.len) return error.Corrupt,
            .phi => if (aux >= f.blocks.items.len or !inBounds(lhs.*, rhs.*, f.phi_incomings.items.len)) return error.Corrupt,
            .call, .fn_ptr => if (aux >= limits.functions) return error.Corrupt,
            .str_ptr => if (!inBounds(lhs.*, rhs.*, limits.rodata)) return error.Corrupt,
            .extern_addr => if (lhs.* >= limits.externs) return error.Corrupt,
            else => {},
        }
    }
    for (f.blocks.items) |b| {
        if (b.inst_start >= b.inst_end or b.inst_end > n or !inBounds(b.preds_start, b.preds_len, f.block_preds.items.len)) return error.Corrupt;
    }
    for (f.block_preds.items) |pred| if (pred >= f.blocks.items.len) return error.Corrupt;
    for (f.phi_incomings.items) |p| if (p.block >= f.blocks.items.len or p.value >= n) return error.Corrupt;
    for (f.call_args.items) |arg| if (arg >= n) return error.Corrupt;
}

pub fn readFunction(a: Allocator, r: *Reader, limits: Limits) !ssa.Function {
    var f: ssa.Function = .{ .name = try readName(r), .param_noalias_mask = try wire.get(r), .param_count = try r.takeByte() };
    errdefer f.deinit(a);
    const ret = try r.takeByte();
    if (f.param_count > ssa.MAX_PARAMS or ret >= type_count) return error.Corrupt;
    f.ret_type = @fromBackingInt(ret);
    const params = try r.take(ssa.MAX_PARAMS);
    for (params) |ty| if (ty >= type_count) return error.Corrupt;
    @memcpy(std.mem.asBytes(&f.param_types), params);
    inline for (tables) |field| try readList(a, r, &@field(f, field));
    try readInsts(a, r, limits, &f);
    return f;
}

pub fn decode(a: Allocator, bytes: Bytes) !Snapshot {
    var r = Reader.fixed(bytes);
    if (bytes.len < magic.len or !std.mem.eql(u8, try r.take(magic.len), magic)) return error.Corrupt;
    const files = try wire.get(&r);
    var m: ssa.Module = .{ .rodata_alignment = try wire.get(&r) };
    if (!std.math.isPowerOfTwo(m.rodata_alignment)) return error.Corrupt;
    try readList(a, &r, &m.rodata);
    try readList(a, &r, &m.vtable_entries);
    const symbols = try count(&r, 4);
    for (0..symbols) |i| {
        if (try m.internExternSym(a, try readName(&r)) != i) return error.Corrupt;
    }
    const functions = try count(&r, min_function);
    for (m.vtable_entries.items) |entry| {
        if (entry.callee >= functions or !inBounds(entry.rodata_offset, 4, m.rodata.items.len)) return error.Corrupt;
    }
    m.functions = .fromOwnedSlice(try a.alloc(ssa.Function, functions));
    const limits: Limits = .{ .functions = functions, .rodata = m.rodata.items.len, .externs = m.extern_syms.items.len };
    for (m.functions.items) |*f| f.* = try readFunction(a, &r, limits);
    const tests = try a.alloc(lower.LoweredTest, try count(&r, 10));
    for (tests) |*t| {
        const id = try wire.get(&r);
        const panic = try r.takeByte();
        const ignored = try r.takeByte();
        if (id >= functions or panic > 1 or ignored > 1) return error.Corrupt;
        t.* = .{ .fn_id = id, .should_panic = panic != 0, .ignored = ignored != 0, .name = try readName(&r) };
    }
    const ignored = try readNames(a, &r);
    const links = try readNames(a, &r);
    if (r.bufferedLen() != 0) return error.Corrupt;
    return .{ .module = m, .tests = tests, .ignored = ignored, .native_links = links, .files = files };
}

test "test module snapshot relocates panic without changing literal pointers or the running module" {
    if (@import("builtin").os.tag != .linux) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const panic_addr = @intFromPtr(&jit.blazeTestPanicUnwind);
    var module: ssa.Module = .{};
    _ = try module.addAlignedRodata(a, "data", 16);
    _ = try module.addVtable(a, &.{0});
    _ = try module.internExternSym(a, "getpid");
    var f: ssa.Function = .{ .name = "wrapper" };
    try f.insts.append(a, ssa.Inst.makeConst(.ptr, panic_addr));
    _ = try module.addFunction(a, f);
    var literal: ssa.Function = .{ .name = "null" };
    try literal.insts.append(a, ssa.Inst.makeConst(.ptr, 0));
    _ = try module.addFunction(a, literal);
    const bytes = try encode(a, &.{
        .module = module,
        .tests = &.{.{ .fn_id = 0, .name = "mod::panic", .should_panic = true, .ignored = false }},
        .ignored = &.{"skipped"},
        .native_links = &.{"m"},
        .files = 3,
    });
    // With one instruction the two immediate words are adjacent on disk.
    try std.testing.expect(std.mem.find(u8, bytes, std.mem.asBytes(&panic_addr)) == null);
    try std.testing.expectEqual(panic_addr, module.functions.items[0].constValueAt(0));
    const result = try decode(a, bytes);
    try std.testing.expectEqual(panic_addr, result.module.functions.items[0].constValueAt(0));
    try std.testing.expectEqual(0, result.module.functions.items[1].constValueAt(0));
    try std.testing.expectEqual(4, result.module.vtable_entries.items[0].rodata_offset);
    try std.testing.expectEqual(16, result.module.rodata_alignment);
    try std.testing.expectEqual(0, result.module.extern_sym_map.get("getpid").?);
    try std.testing.expect(result.tests[0].should_panic);
    try std.testing.expectEqualStrings("mod::panic", result.tests[0].name);
    try std.testing.expectEqualStrings("skipped", result.ignored[0]);
    try std.testing.expectEqualStrings("m", result.native_links[0]);
}

test "test module snapshot rejects truncated rows and oversized counts" {
    if (@import("builtin").os.tag != .linux) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var module: ssa.Module = .{};
    var f: ssa.Function = .{ .name = "test" };
    try f.insts.append(a, ssa.Inst.makeConst(.u64, 42));
    _ = try module.addFunction(a, f);
    const bytes = try encode(a, &.{ .module = module, .tests = &.{}, .ignored = &.{}, .native_links = &.{"lib"}, .files = 1 });
    for (0..bytes.len) |end| {
        if (decode(a, bytes[0..end])) |_| return error.AcceptedTruncatedSnapshot else |err| switch (err) {
            error.EndOfStream, error.Corrupt => {},
            else => return err,
        }
    }
    const bad = try a.dupe(u8, bytes);
    @memset(bad[magic.len + 8 ..][0..4], 0xff);
    try std.testing.expectError(error.Corrupt, decode(a, bad));
}

test "test module snapshot rebinds the debug fork reporter but preserves equal integer literals" {
    if (@import("builtin").os.tag != .linux or !abi.test_fork_enabled) return error.SkipZigTest;
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const previous: u64 = 0x1234_5678_9abc;
    var b = try ssa.SsaBuilder.init(a, "fork", &.{}, .u64);
    const entry = try b.createBlock();
    b.switchToBlock(entry);
    try b.sealBlock(entry);
    const fork = try b.constTyped(.ptr, @intFromPtr(&abi.forkTestProcess));
    const reporter = try b.constU64(previous);
    _ = try b.callIndirect(fork, .u64, &.{reporter});
    try b.ret(try b.constU64(previous));
    var module: ssa.Module = .{};
    _ = try module.addFunction(a, try b.finish());
    const bytes = try encode(a, &.{ .module = module, .tests = &.{}, .ignored = &.{}, .native_links = &.{}, .files = 1 });
    const result = try decode(a, bytes);
    const f = &result.module.functions.items[0];
    const ret = f.blocks.items[0].inst_end - 1;
    const call = ret - 2;
    try std.testing.expectEqual(@intFromPtr(&abi.forkTestProcess), f.constValueAt(f.insts.items(.aux)[call]));
    try std.testing.expectEqual(abi.testForkReporter(), f.constValueAt(f.callArgsOf(call)[0]));
    try std.testing.expectEqual(previous, f.constValueAt(f.insts.items(.lhs)[ret]));
}
