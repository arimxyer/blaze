//! Scalar doubles live in GPRs between instructions. Both ABIs allow
//! clobbering xmm0 and xmm1 without saving them.
const enc = @import("enc.zig");
const ssa = @import("../../ir/ssa/mod.zig");

const from_rax = "\x66\x48\x0f\x6e\xc0";
const from_r10 = "\x66\x49\x0f\x6e\xca";
const to_rax = "\x66\x48\x0f\x7e\xc0";
const cvtsi2sd = "\xf2\x48\x0f\x2a\xc0";
const cvttsd2si = "\xf2\x48\x0f\x2c\xc0";
const ucomisd = "\x66\x0f\x2e\xc1";

const skip = enc.forward;
const bind = enc.bind;

fn toInteger(c: anytype, unsigned: bool) !void {
    const b = c.b;
    const a = c.a;
    // Match FCVTZS/FCVTZU on NaN and on out-of-range inputs.
    if (unsigned) {
        // MAXSD picks its second operand for unordered inputs.
        try b.appendSlice(a, "\x66\x0f\xef\xc9\xf2\x0f\x5f\xc1");
    }
    try enc.movImm64(b, a, .r10, @bitCast(@as(f64, 0x1p63)));
    try b.appendSlice(a, from_r10 ++ ucomisd);
    if (!unsigned) {
        // CVTTSD2SI already returns INT_MIN for negative overflow.
        try b.appendSlice(a, cvttsd2si);
        try enc.movImm64(b, a, .r10, 0x7fffffffffffffff);
        try b.appendSlice(a, "\x49\x0f\x43\xc2"); // cmovae rax,r10
        try enc.movImm32(b, a, .r10, 0);
        return b.appendSlice(a, "\x49\x0f\x4a\xc2"); // cmovp rax,r10
    }
    const high = try skip(c, .ae);
    try b.appendSlice(a, cvttsd2si);
    // Conversion preserves flags.
    const done = try skip(c, .b);
    bind(c, high);
    // Subtraction is exact in [2^63,2^64). On overflow, conversion
    // yields INT_MIN, so setting the high bit again gives carry.
    try b.appendSlice(a, "\xf2\x0f\x5c\xc1" ++ cvttsd2si ++ "\x48\x0f\xba\xe8\x3f");
    const valid = try skip(c, .ae);
    try enc.movImm64(b, a, .rax, 0xffffffffffffffff);
    bind(c, valid);
    bind(c, done);
}

pub fn emit(c: anytype, x: ssa.Inst) !void {
    const b = c.b;
    const a = c.a;
    if (try compare(c, x)) |cc| {
        // Unordered sets both ZF and PF.
        if (cc == .e)
            try b.appendSlice(a, "\x0f\x94\xc0\x0f\x9b\xc4\x20\xe0")
        else if (cc == .ne)
            try b.appendSlice(a, "\x0f\x95\xc0\x0f\x9a\xc4\x08\xe0")
        else
            try b.appendSlice(a, &.{ 0x0f, 0x90 | @as(u8, @backingInt(cc)), 0xc0 });
        return b.appendSlice(a, "\x0f\xb6\xc0");
    }
    try c.read(x.lhs, .rax);
    switch (x.op) {
        .fneg => {
            try enc.movImm64(b, a, .r10, 1 << 63);
            return enc.xorReg64(b, a, .rax, .r10);
        },
        .i64_to_f64 => return b.appendSlice(a, cvtsi2sd ++ to_rax),
        .u64_to_f64 => {
            try enc.testReg64(b, a, .rax, .rax);
            const low = try skip(c, .ns);
            // Round the half to odd to preserve the sticky bit. Doubling
            // after the signed conversion then gives one rounding overall.
            try enc.movReg64(b, a, .r10, .rax);
            try enc.andImm64(b, a, .r10, 1);
            try enc.shrImm64(b, a, .rax, 1);
            try enc.orReg64(b, a, .rax, .r10);
            try b.appendSlice(a, cvtsi2sd ++ "\xf2\x0f\x58\xc0");
            try enc.jmpRel8(b, a, cvtsi2sd.len);
            bind(c, low);
            return b.appendSlice(a, cvtsi2sd ++ to_rax);
        },
        else => {},
    }
    try b.appendSlice(a, from_rax);
    switch (x.op) {
        .fsqrt => return b.appendSlice(a, "\xf2\x0f\x51\xc0" ++ to_rax),
        .f64_to_u64, .f64_to_i64 => return toInteger(c, x.op == .f64_to_u64),
        else => {},
    }
    try c.read(x.rhs, .r10);
    try b.appendSlice(a, from_r10);
    switch (x.op) {
        .fadd, .fsub, .fmul, .fdiv => {
            const opcode: u8 = switch (x.op) {
                .fadd => 0x58,
                .fsub => 0x5c,
                .fmul => 0x59,
                .fdiv => 0x5e,
                else => unreachable,
            };
            try b.appendSlice(a, &.{ 0xf2, 0x0f, opcode, 0xc1 });
            return b.appendSlice(a, to_rax);
        },

        else => unreachable,
    }
}

/// Reverse operands so unordered
/// inputs (CF set) fail both above and above-or-equal.
pub fn compare(c: anytype, x: ssa.Inst) !?enc.Cond {
    const cc: enc.Cond = switch (x.op) {
        .fcmp_eq => .e,
        .fcmp_ne => .ne,
        .fcmp_lt => .a,
        .fcmp_le => .ae,
        else => return null,
    };
    try c.read(x.lhs, .rax);
    try c.read(x.rhs, .r10);
    try c.b.appendSlice(c.a, from_rax ++ from_r10 ++ "\x66\x0f\x2e\xc8");
    return cc;
}

/// SSE2 has no byte table lookup. Compare every index with each table
/// position and merge the selected byte. Invalid indices select nothing.
fn byteTable(c: anytype) !void {
    const a = c.a;
    const b = c.b;
    try b.appendSlice(a, "\x66\x0f\xef\xd2"); // pxor xmm2,xmm2
    try enc.xorReg32(b, a, .r10, .r10);
    const loop = b.items.len;
    try b.appendSlice(a, "\x66\x41\x0f\x6e\xda" ++ // movd xmm3,r10d
        "\x66\x0f\x70\xdb\x00" ++ // pshufd xmm3,xmm3,0
        "\x66\x0f\x74\xd9" ++ // pcmpeqb xmm3,xmm1
        "\x66\x0f\x6f\xe0" ++ // movdqa xmm4,xmm0
        "\x66\x0f\x60\xe4" ++ // punpcklbw xmm4,xmm4
        "\x66\x0f\x61\xe4" ++ // punpcklwd xmm4,xmm4
        "\x66\x0f\x70\xe4\x00" ++ // pshufd xmm4,xmm4,0
        "\x66\x0f\xdb\xe3" ++ // pand xmm4,xmm3
        "\x66\x0f\xeb\xd4" ++ // por xmm2,xmm4
        "\x66\x0f\x73\xd8\x01"); // psrldq xmm0,1
    try enc.addImm64(b, a, .r10, 0x01010101);
    try enc.cmpImm64(b, a, .r10, 0x10101010);
    try enc.jccRel8(b, a, .ne, -@as(i8, @intCast(b.items.len + 2 - loop)));
    try b.appendSlice(a, "\x66\x0f\x6f\xc2"); // movdqa xmm0,xmm2
}

/// Unaligned 128-bit slots. Load all inputs before storing so the result
/// may alias either source. XMM0..4 are volatile on SysV and Win64.
pub fn vector(c: anytype, op: ssa.VectorOp, args: []const u32) !void {
    const a = c.a;
    const b = c.b;
    const count = op.arity();
    if (args.len != count) return error.UnsupportedOp;
    try c.read(args[0], .rax);
    switch (op) {
        .splat => try b.appendSlice(a, from_rax ++
            "\x66\x0f\x60\xc0\x66\x0f\x61\xc0\x66\x0f\x70\xc0\x00"),
        .vsplat64 => try b.appendSlice(a, from_rax ++ "\x66\x0f\x6c\xc0"), // punpcklqdq
        .vsplat32 => try b.appendSlice(a, from_rax ++ "\x66\x0f\x70\xc0\x00"), // pshufd
        .viota64 => {
            try b.appendSlice(a, from_rax);
            try enc.addImm64(b, a, .rax, 1);
            try b.appendSlice(a, "\x66\x48\x0f\x6e\xc8\x66\x0f\x6c\xc1");
        },
        .vsum_u64x2 => {
            try enc.loadBase64(b, a, .r10, .rax, 8);
            try enc.loadBase64(b, a, .rax, .rax, 0);
            return enc.addReg64(b, a, .rax, .r10);
        },
        .load, .vload128, .vstore128 => try b.appendSlice(a, "\xf3\x0f\x6f\x00"),
        .rev16 => try b.appendSlice(a, "\xf3\x0f\x6f\x00" ++
            "\x66\x0f\x6f\xc8" ++ // movdqa xmm1,xmm0
            "\x66\x0f\x71\xd0\x08" ++ // psrlw xmm0,8
            "\x66\x0f\x71\xf1\x08" ++ // psllw xmm1,8
            "\x66\x0f\xeb\xc1"), // por xmm0,xmm1
        .max, .min => {
            try b.appendSlice(a, "\xf3\x0f\x6f\x00");
            for ([_]u8{ 8, 4, 2, 1 }) |shift| {
                try b.appendSlice(a, "\x66\x0f\x6f\xc8"); // movdqa xmm1,xmm0
                try b.appendSlice(a, &.{ 0x66, 0x0f, 0x73, 0xd9, shift }); // psrldq xmm1
                try b.appendSlice(a, &.{ 0x66, 0x0f, if (op == .max) @as(u8, 0xde) else 0xda, 0xc1 });
            }
            try b.appendSlice(a, to_rax);
            return enc.andImm64(b, a, .rax, 255);
        },
        .sum => {
            try b.appendSlice(a, "\xf3\x0f\x6f\x00" ++
                "\x66\x0f\xef\xc9" ++ // pxor xmm1,xmm1
                "\x66\x0f\xf6\xc1" ++ // psadbw xmm0,xmm1
                "\x66\x0f\x6f\xc8" ++ // movdqa xmm1,xmm0
                "\x66\x0f\x73\xd9\x08" ++ // psrldq xmm1,8
                "\x66\x0f\xd4\xc1" ++ to_rax); // paddq xmm0,xmm1
            return enc.andImm64(b, a, .rax, 255);
        },
        .shrn => {
            if (c.f.insts.items(.op)[args[1]] != .const_u64) return error.UnsupportedOp;
            const shift = c.f.constValueAt(args[1]);
            if (shift == 0 or shift > 8) return error.UnsupportedOp;
            try b.appendSlice(a, "\xf3\x0f\x6f\x00");
            try b.appendSlice(a, &.{ 0x66, 0x0f, 0x71, 0xd0, @intCast(shift) }); // psrlw xmm0
            // Mask before PACKUSWB: narrowing truncates, not saturates.
            try b.appendSlice(a, "\x66\x0f\x75\xc9" ++ // pcmpeqw xmm1,xmm1
                "\x66\x0f\x71\xd1\x08" ++ // psrlw xmm1,8
                "\x66\x0f\xdb\xc1" ++ // pand xmm0,xmm1
                "\x66\x0f\x67\xc0" ++ to_rax); // packuswb xmm0,xmm0
            return;
        },
        .eq, .and_, .or_, .xor, .tbl, .pmax, .vadd_u64x2, .vadd_u32x4, .vadd_f64x2, .vand128, .vxor128, .vmul_u64x2, .vmla_u32x4, .vmla_f64x2 => {
            try b.appendSlice(a, "\xf3\x0f\x6f\x00");
            try c.read(args[1], .rax);
            try b.appendSlice(a, "\xf3\x0f\x6f\x08");
            if (op == .vmla_u32x4 or op == .vmla_f64x2) {
                try c.read(args[2], .rax);
                try b.appendSlice(a, "\xf3\x0f\x6f\x18"); // movdqu xmm3,[rax]
            }
            try b.appendSlice(a, switch (op) {
                .eq => "\x66\x0f\x74\xc1",
                .and_ => "\x66\x0f\xdb\xc1",
                .or_ => "\x66\x0f\xeb\xc1",
                .xor => "\x66\x0f\xef\xc1",
                .tbl => "",
                // Reduce adjacent byte pairs in each source, mask off
                // the odd lanes, then concatenate the two eight-byte halves.
                .pmax => "\x66\x0f\x6f\xd0\x66\x0f\x71\xd2\x08" ++
                    "\x66\x0f\xde\xc2" ++
                    "\x66\x0f\x6f\xd9\x66\x0f\x71\xd3\x08" ++
                    "\x66\x0f\xde\xcb" ++
                    "\x66\x0f\x75\xd2\x66\x0f\x71\xd2\x08" ++
                    "\x66\x0f\xdb\xc2\x66\x0f\xdb\xca" ++
                    "\x66\x0f\x67\xc1",
                .vadd_u64x2 => "\x66\x0f\xd4\xc1",
                .vadd_u32x4 => "\x66\x0f\xfe\xc1",
                .vadd_f64x2 => "\x66\x0f\x58\xc1",
                .vand128 => "\x66\x0f\xdb\xc1",
                .vxor128 => "\x66\x0f\xef\xc1",
                // VFMADD213PD xmm0,xmm1,xmm3. Explicit fused ops require
                // FMA3; splitting the multiply would round twice.
                .vmla_f64x2 => "\xc4\xe2\xf1\xa8\xc3",
                // PMULUDQ takes even dwords. Add both cross products
                // shifted left 32; the high-high product vanishes mod 2^64.
                .vmul_u64x2 => "\x66\x0f\x70\xd0\xb1" ++ // swap halves of x into xmm2
                    "\x66\x0f\xf4\xd1" ++ // xhi*ylo
                    "\x66\x0f\x70\xd9\xb1" ++ // swap halves of y into xmm3
                    "\x66\x0f\xf4\xd8" ++ // yhi*xlo
                    "\x66\x0f\xd4\xd3\x66\x0f\x73\xf2\x20" ++
                    "\x66\x0f\xf4\xc1\x66\x0f\xd4\xc2",
                // Compute odd lanes separately. Discard high products
                // with PSHUFD, then interleave low dwords and add.
                .vmla_u32x4 => "\x66\x0f\x70\xd0\xb1" ++
                    "\x66\x0f\xf4\xc1" ++
                    "\x66\x0f\x70\xc9\xb1\x66\x0f\xf4\xd1" ++
                    "\x66\x0f\x70\xc0\x88\x66\x0f\x70\xd2\x88" ++
                    "\x66\x0f\x62\xc2\x66\x0f\xfe\xc3",
                else => unreachable,
            });
            if (op == .tbl) try byteTable(c);
        },
    }
    try c.read(args[count - 1], .rax);
    try b.appendSlice(a, "\xf3\x0f\x7f\x00");
}
