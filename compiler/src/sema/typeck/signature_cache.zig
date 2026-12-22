//! The declaration key fixes the syntax, not the symbol table or type arena.
//! Store one resolved leaf per parameter, then the return leaf. Replay the
//! current syntax's intern operations in declaration order, including on lanes.
const std = @import("std");
const parser = @import("../../front/parser/mod.zig");
const workspace = @import("../workspace/mod.zig");
const resolve = @import("../resolve/mod.zig");
const types = @import("types.zig");
const TypeContext = @import("context.zig").TypeContext;
const Allocator = std.mem.Allocator;

// TypeContext.init pre-interns exactly this prefix. String has no fixed ID.
const string: u8 = @intCast(types.TY_ATOMIC_ORDERING + 1);

const Source = struct {
    ws: *const workspace.Workspace,
    res: *const resolve.ResolveResult,
    ctx: *const TypeContext,
    fi: types.FileId,
    scope: resolve.ScopeId,
};

fn encodeType(source: *const Source, node: types.NodeIndex, ty: types.TypeId) ?u8 {
    if (node == parser.null_node) return if (ty == types.TY_VOID) @intCast(types.TY_VOID) else null;
    const ast = &source.ws.files.items(.ast)[source.fi];
    const ctx = source.ctx;
    const tag = ast.nodes.items(.tag)[node];
    const lhs = ast.nodes.items(.lhs)[node];
    const rhs = ast.nodes.items(.rhs)[node];
    switch (tag) {
        .ty_never => return @intCast(types.TY_NEVER),
        .ty_tuple => return if (lhs == rhs) @intCast(types.TY_VOID) else null,
        .ty_paren => return encodeType(source, lhs, ty),
        .ty_path => {
            // Qualified and generic paths can create other symbols or types.
            if (rhs != lhs + 1 or ty == types.TY_ERROR) return null;
            // Even a bare alias can instantiate defaults and intern symbols.
            const name = resolve.tokText(source.ws.files.items(.src)[source.fi], &source.ws.files.items(.lexed)[source.fi], lhs);
            const sym = source.ws.interner.lookup(name) orelse return null;
            if (source.res.scopedType(source.scope, sym) != null) return null;
            if (ty <= types.TY_ATOMIC_ORDERING) return @intCast(ty);
            const row = ctx.types.get(ty);
            return if (row.tag == .string_ty and row.a == 0) string else null;
        },
        .ty_ref, .ty_ptr, .ty_slice => {
            // &[u8] is canonical, but the inner [u8] must still be interned.
            if (tag == .ty_ref and ty == types.TY_SLICE_U8 and ast.nodes.items(.tag)[lhs] == .ty_slice)
                return encodeType(source, ast.nodes.items(.lhs)[lhs], types.TY_U8);
            const row = ctx.types.get(ty);
            if (row.b != 0) return null; // e.g. &Path has nominal metadata
            switch (row.tag) {
                .ref_imm, .ref_mut, .ptr_const, .ptr_mut, .slice => return encodeType(source, lhs, row.a),
                else => return null,
            }
        },
        else => return null,
    }
}

pub fn save(a: Allocator, ws: *const workspace.Workspace, res: *const resolve.ResolveResult, ctx: *const TypeContext, sig: types.FnSig) ![]const u8 {
    const id = sig.item_id;
    if (res.items.items(.kind)[id] != .fn_def or res.items.items(.impl_node)[id] != parser.null_node or
        res.items.items(.owner_type)[id] != .empty or sig.inputs.len != 0 or res.declaring_block.contains(id)) return &.{};
    const fi = res.items.items(.file_id)[id];
    const ast = &ws.files.items(.ast)[fi];
    const info = ast.fnInfo(res.items.items(.ast_node)[id]);
    const tags = ws.files.items(.lexed)[fi].tokens.items(.tag);
    if (info.params.len != sig.param_len or tags[info.name_tok + 1] == .lt) return &.{};
    const source = Source{ .ws = ws, .res = res, .ctx = ctx, .fi = fi, .scope = res.items.items(.scope)[id] };
    const ret = encodeType(&source, info.ret_ty, sig.ret_ty) orelse return &.{};
    if (info.params.len == 0 and ret == types.TY_VOID) return &.{@intCast(types.TY_VOID)};
    const bytes = try a.alloc(u8, info.params.len + 1);
    for (info.params, ctx.fnSigParams(sig), 0..) |node, param, i| {
        const ty_node = ast.nodes.items(.rhs)[node];
        const code = if (param.is_self or param.bound_hint != types.TY_ERROR) null else encodeType(&source, ty_node, param.ty);
        bytes[i] = code orelse {
            a.free(bytes);
            return &.{};
        };
    }
    bytes[info.params.len] = ret;
    return bytes;
}

pub fn restoreType(gpa: Allocator, ws: *workspace.Workspace, ctx: *TypeContext, fi: types.FileId, node: types.NodeIndex, code: u8) error{ OutOfMemory, Corrupt }!types.TypeId {
    if (code > string or code == types.TY_ERROR) return error.Corrupt;
    if (node == parser.null_node) return if (code == types.TY_VOID) types.TY_VOID else error.Corrupt;
    const ast = &ws.files.items(.ast)[fi];
    const lhs = ast.nodes.items(.lhs)[node];
    const rhs = ast.nodes.items(.rhs)[node];
    switch (ast.nodes.items(.tag)[node]) {
        .ty_never => return if (code == types.TY_NEVER) types.TY_NEVER else error.Corrupt,
        .ty_tuple => return if (lhs == rhs and code == types.TY_VOID) types.TY_VOID else error.Corrupt,
        .ty_paren => return restoreType(gpa, ws, ctx, fi, lhs, code),
        .ty_path => {
            if (rhs != lhs + 1) return error.Corrupt;
            const name = resolve.tokText(ws.files.items(.src)[fi], &ws.files.items(.lexed)[fi], lhs);
            _ = try ws.interner.intern(gpa, name);
            if (code == string) return ctx.internString(gpa);
            return code;
        },
        .ty_ref => return ctx.internRef(gpa, try restoreType(gpa, ws, ctx, fi, lhs, code), rhs == 1),
        .ty_ptr => {
            const tok = ast.nodes.items(.main_tok)[node];
            const tags = ws.files.items(.lexed)[fi].tokens.items(.tag);
            return ctx.internPtr(gpa, try restoreType(gpa, ws, ctx, fi, lhs, code), tags[tok + 1] == .kw_mut);
        },
        .ty_slice => return ctx.internSlice(gpa, try restoreType(gpa, ws, ctx, fi, lhs, code)),
        else => return error.Corrupt,
    }
}
