//! Write-only `Out<T>` parameter read/forward enforcement (`IBX1044`, split from `certify_scan.rs`).

use std::collections::{BTreeMap, BTreeSet};

use crate::certify_alias::{BufRoot, RootSet};
use crate::diag::DiagBag;
use crate::ir::*;

/// Enforce write-only `Out<T>` parameter semantics (`IBX1044`): reading from `Out<T>` buffer
/// elements or forwarding to any non-`Out<T>` callee parameter is rejected statically.
pub(crate) fn check_out_param_reads(
    module: &Module,
    func: &Function,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
) {
    let mut out_params: BTreeSet<LocalId> = BTreeSet::new();
    for &pid in &func.params {
        let decl = &func.locals[pid.0 as usize];
        if decl.ty.is_buffer() && decl.param_mode == crate::types::ParamMode::Out {
            out_params.insert(pid);
        }
    }
    if out_params.is_empty() {
        return;
    }
    check_out_stmts(module, &func.body, &out_params, roots, diags, func);
}

fn expr_out_param_root(
    e: &Expr,
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
) -> Option<LocalId> {
    match &e.kind {
        ExprKind::Local(l) => {
            if out_params.contains(l) {
                return Some(*l);
            }
            if let Some(rs) = roots.get(l) {
                for r in &rs.roots {
                    if let BufRoot::Param(p) = r
                        && out_params.contains(p)
                    {
                        return Some(*p);
                    }
                }
            }
            None
        }
        ExprKind::Subarray { base, .. } | ExprKind::StrSlice { base, .. } => {
            expr_out_param_root(base, out_params, roots)
        }
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => expr_out_param_root(then_expr, out_params, roots)
            .or_else(|| expr_out_param_root(else_expr, out_params, roots)),
        _ => None,
    }
}

fn emit_out_read_error(diags: &mut DiagBag, func: &Function, p: LocalId, span: u32, detail: &str) {
    let pname = &func.locals[p.0 as usize].name;
    diags.error(
        "IBX1044",
        span,
        format!("Cannot {detail} write-only `Out<T>` parameter `{pname}`"),
        "`Out<T>` parameters are strictly write-only and may contain uninitialized caller memory.",
        format!("Write only to `{pname}` (or pass it to an `Out<T>` callee parameter), or declare `{pname}: InOut<...>` if contents are read."),
    );
}

fn check_out_expr(
    module: &Module,
    e: &Expr,
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
    func: &Function,
) {
    match &e.kind {
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::BinaryRead { buf, offset: index, .. }
        | ExprKind::SimdLoad { buf, index, .. } => {
            if let Some(p) = expr_out_param_root(buf, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "read from");
            }
            check_out_expr(module, buf, out_params, roots, diags, func);
            check_out_expr(module, index, out_params, roots, diags, func);
        }
        ExprKind::BufFormatWrite {
            kind,
            buf,
            offset,
            value,
            ..
        } => {
            if !matches!(buf.kind, ExprKind::Local(_)) {
                check_out_expr(module, buf, out_params, roots, diags, func);
            }
            check_out_expr(module, offset, out_params, roots, diags, func);
            if matches!(kind, crate::ir::BufFormatKind::Bytes | crate::ir::BufFormatKind::JsonStr)
                && let Some(p) = expr_out_param_root(value, out_params, roots)
            {
                emit_out_read_error(diags, func, p, value.span, "read bytes from");
            }
            check_out_expr(module, value, out_params, roots, diags, func);
        }
        ExprKind::OpenSlab { bytes: arg, .. } => {
            if let Some(p) = expr_out_param_root(arg, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "read slab from");
            }
            check_out_expr(module, arg, out_params, roots, diags, func);
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::ParseF64 {
            buf: base,
            start,
            end,
            ..
        } => {
            if let Some(p) = expr_out_param_root(base, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "read bytes from");
            }
            check_out_expr(module, base, out_params, roots, diags, func);
            check_out_expr(module, start, out_params, roots, diags, func);
            check_out_expr(module, end, out_params, roots, diags, func);
        }
        ExprKind::StrOp { args, .. } => {
            for a in args {
                if let Some(p) = expr_out_param_root(a, out_params, roots) {
                    emit_out_read_error(diags, func, p, a.span, "read bytes from");
                }
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        ExprKind::Call { callee, args } => {
            let cf = &module.functions[callee.0 as usize];
            for (idx, a) in args.iter().enumerate() {
                if let Some(p) = expr_out_param_root(a, out_params, roots) {
                    let callee_is_out = cf
                        .params
                        .get(idx)
                        .is_some_and(|&pid| cf.locals[pid.0 as usize].param_mode == crate::types::ParamMode::Out);
                    if !callee_is_out {
                        emit_out_read_error(
                            diags,
                            func,
                            p,
                            a.span,
                            &format!("pass to non-`Out<T>` parameter of `{}` from", cf.name),
                        );
                    }
                }
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            check_out_expr(module, left, out_params, roots, diags, func);
            check_out_expr(module, right, out_params, roots, diags, func);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::Old(arg)
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            check_out_expr(module, arg, out_params, roots, diags, func);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            check_out_expr(module, lo, out_params, roots, diags, func);
            check_out_expr(module, hi, out_params, roots, diags, func);
            check_out_expr(module, body, out_params, roots, diags, func);
        }
        ExprKind::Subarray { base, start, end, .. }
        | ExprKind::Clamp { val: base, lo: start, hi: end, .. } => {
            check_out_expr(module, base, out_params, roots, diags, func);
            check_out_expr(module, start, out_params, roots, diags, func);
            check_out_expr(module, end, out_params, roots, diags, func);
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            check_out_expr(module, cond, out_params, roots, diags, func);
            check_out_expr(module, then_expr, out_params, roots, diags, func);
            check_out_expr(module, else_expr, out_params, roots, diags, func);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        _ => {}
    }
}

fn check_out_stmts(
    module: &Module,
    stmts: &[Stmt],
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
    func: &Function,
) {
    for s in stmts {
        match s {
            Stmt::Contract { cond, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                check_out_expr(module, init, out_params, roots, diags, func);
            }
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. } => {
                if !matches!(buf.kind, ExprKind::Local(_)) {
                    check_out_expr(module, buf, out_params, roots, diags, func);
                }
                check_out_expr(module, index, out_params, roots, diags, func);
                check_out_expr(module, value, out_params, roots, diags, func);
            }
            Stmt::Sha256CompressBlock { state, src, offset, .. } => {
                if let Some(p) = expr_out_param_root(state, out_params, roots) {
                    emit_out_read_error(diags, func, p, state.span, "read-modify-write");
                }
                if let Some(p) = expr_out_param_root(src, out_params, roots) {
                    emit_out_read_error(diags, func, p, src.span, "read from");
                }
                check_out_expr(module, state, out_params, roots, diags, func);
                check_out_expr(module, src, out_params, roots, diags, func);
                check_out_expr(module, offset, out_params, roots, diags, func);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
                check_out_stmts(module, then_body, out_params, roots, diags, func);
                check_out_stmts(module, else_body, out_params, roots, diags, func);
            }
            Stmt::While { cond, body, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
                check_out_stmts(module, body, out_params, roots, diags, func);
            }
            Stmt::ForCounted(cf) => {
                check_out_expr(module, &cf.init, out_params, roots, diags, func);
                check_out_expr(module, &cf.limit, out_params, roots, diags, func);
                check_out_stmts(module, &cf.body, out_params, roots, diags, func);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    check_out_stmts(module, &a.body, out_params, roots, diags, func);
                }
                check_out_stmts(module, default_body, out_params, roots, diags, func);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                check_out_expr(module, scrutinee, out_params, roots, diags, func);
                for (_, b) in arms {
                    check_out_stmts(module, b, out_params, roots, diags, func);
                }
                check_out_stmts(module, default_body, out_params, roots, diags, func);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                check_out_expr(module, v, out_params, roots, diags, func);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    check_out_expr(module, a, out_params, roots, diags, func);
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}
