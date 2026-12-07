//! Tier 1 DBM verification and C11 FFI boundary enforcement for `Ranged<Lo, Hi>` refinement types (v0.8.0).

use std::fmt::Write as _;

use crate::diag::DiagBag;
use crate::ir::*;
use crate::repair_packet::{RepairPacket, build_repair_packet};
use crate::types::{StructId, Ty};
use crate::verify_dbm::{Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128};
use crate::verify_farkas::{LinFactStore, LinIneq, eval_lin_form, prove_farkas};
use crate::verify_summary::FnSummary;
use crate::verify_t1::{FnVarMap, FnVerifier, ObligationStatus};
use crate::verify_t1_eval::eval_interval;

/// Build entry DBM for a function, injecting scalar/buffer/struct/union domain bounds AND
/// `Ranged<Lo, Hi>` parameter and struct-field bounds (enforced at FFI boundaries and call sites).
pub(crate) fn build_entry_dbm(
    module: &Module,
    func: &Function,
    vmap: &FnVarMap,
    global_const_lens: &[Option<i128>],
) -> Dbm {
    let mut d = Dbm::top(vmap.n());
    let add_ty_range = |d: &mut Dbm, v: usize, ty: Ty, range: Option<(i128, i128)>| {
        match ty {
            Ty::I32 => d.add_range(v, I32_MIN_128, I32_MAX_128),
            Ty::U32 => d.add_range(v, 0, U32_MAX_128),
            Ty::I53 => d.add_range(v, I53_MIN_128, I53_MAX_128),
            _ => {}
        }
        if let Some((lo, hi)) = range {
            d.add_range(v, lo, hi);
        }
    };
    for &pid in &func.params {
        let decl = &func.locals[pid.0 as usize];
        let ty = decl.ty;
        if let Some(&v) = vmap.local_var.get(&pid) {
            add_ty_range(&mut d, v, ty, decl.range);
            if let Some(&ov) = vmap.old_local_var.get(&pid) {
                d.add_eq_offset(ov, v, 0);
            }
        } else if let Some(&lv) = vmap.len_var.get(&BufRef::Local(pid)) {
            d.add_range(lv, 0, I32_MAX_128);
        } else if let Ty::Struct(sid) = ty {
            let sdef = module.types.struct_def(sid);
            for (fi, fld) in sdef.fields.iter().enumerate() {
                if let Some(&fv) = vmap.struct_field_var.get(&(pid, fi)) {
                    add_ty_range(&mut d, fv, fld.ty, fld.range);
                }
            }
        } else if let Ty::Union(uid) = ty {
            let udef = module.types.union_def(uid);
            if let Some(&tv) = vmap.union_tag_var.get(&pid)
                && let (Some(lo), Some(hi)) = (
                    udef.arms.iter().map(|a| a.tag as i128).min(),
                    udef.arms.iter().map(|a| a.tag as i128).max(),
                )
            {
                d.add_range(tv, lo, hi);
            }
            for arm in &udef.arms {
                let sdef = module.types.struct_def(arm.struct_id);
                for (fi, fld) in sdef.fields.iter().enumerate() {
                    if let Some(&fv) = vmap.union_field_var.get(&(pid, arm.tag, fi)) {
                        add_ty_range(&mut d, fv, fld.ty, fld.range);
                    }
                }
            }
        }
    }
    for (&bref, &lv) in &vmap.len_var {
        if let BufRef::Global(gid) = bref {
            if let Some(exact_len) = global_const_lens.get(gid.0 as usize).copied().flatten() {
                d.add_range(lv, exact_len, exact_len);
            } else {
                d.add_range(lv, 0, I32_MAX_128);
            }
        }
    }
    d
}

/// Check every ranged field inside a `StructLit` or `UnionLit`.
pub(crate) fn check_ranged_struct_fields(
    v: &mut FnVerifier<'_>,
    struct_id: StructId,
    fields: &[Expr],
    state: &Dbm,
) {
    if !v.discharge || v.struct_field_ranges.is_empty() {
        return;
    }
    let checks: Vec<(usize, String, (i128, i128))> = v
        .struct_field_ranges
        .iter()
        .filter(|(sid, _, _, _)| *sid == struct_id)
        .map(|(_, fi, nm, r)| (*fi, nm.clone(), *r))
        .collect();
    for (fi, nm, range) in checks {
        if let Some(fe) = fields.get(fi) {
            check_ranged_expr(v, "ranged-field", &format!("field `{nm}`"), fe, range, fe.span, state);
        }
    }
}

/// Check every `Ranged<Lo, Hi>` parameter bound on a direct function call.
pub(crate) fn check_ranged_call_args(
    v: &mut FnVerifier<'_>,
    callee_idx: usize,
    args: &[Expr],
    state: &Dbm,
) {
    if !v.discharge {
        return;
    }
    let Some((callee_name, param_ranges)) = v
        .fn_summaries
        .get(callee_idx)
        .map(|s| (s.fn_name.clone(), s.param_ranges.clone()))
    else {
        return;
    };
    for (idx, range_opt) in param_ranges.into_iter().enumerate() {
        if let Some(range) = range_opt
            && let Some(arg) = args.get(idx)
        {
            let what = format!("argument {} of `{callee_name}`", idx + 1);
            check_ranged_expr(v, "ranged-arg", &what, arg, range, arg.span, state);
        }
    }
}

/// Fail-closed check when `FnVarMap::build` exceeds `MAX_DBM_VARS`:
/// clear callee `ret_range` so no caller trusts an unverified range, and emit `IBX2014`
/// if this function declares any `Ranged` local/return or calls any `Ranged` parameter.
pub(crate) fn fail_closed_ranged_on_vmap_overflow(
    func: &Function,
    fn_summaries: &mut [FnSummary],
    fi: usize,
    diags: &mut DiagBag,
) {
    fn_summaries[fi].ret_range = None;
    let has_local_range = func
        .locals
        .iter()
        .any(|l| !l.is_param && l.range.is_some());
    let has_ranged_call = stmts_call_ranged(&func.body, fn_summaries);
    if func.ret_range.is_some() || has_local_range || has_ranged_call {
        diags.error(
            "IBX2014",
            func.span,
            format!(
                "Function `{}` exceeds Tier 1 DBM variable budget and cannot statically verify `Ranged` bounds",
                func.name
            ),
            "Refinement `Ranged<Lo, Hi>` verification fails closed when a function exceeds the 72-variable DBM cap.",
            "Split the function into smaller helper kernels so Tier 1 DBM can verify every `Ranged` obligation.",
        );
    }
}

fn stmts_call_ranged(stmts: &[Stmt], summaries: &[FnSummary]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { init, .. } | Stmt::Assign { value: init, .. } | Stmt::ExprStmt { expr: init, .. } => {
            expr_calls_ranged(init, summaries)
        }
        Stmt::IndexAssign { buf, index, value, .. } => {
            expr_calls_ranged(buf, summaries)
                || expr_calls_ranged(index, summaries)
                || expr_calls_ranged(value, summaries)
        }
        Stmt::BinaryWrite { buf, offset, value, .. } => {
            expr_calls_ranged(buf, summaries)
                || expr_calls_ranged(offset, summaries)
                || expr_calls_ranged(value, summaries)
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_calls_ranged(cond, summaries)
                || stmts_call_ranged(then_body, summaries)
                || stmts_call_ranged(else_body, summaries)
        }
        Stmt::While { cond, body, .. } => {
            expr_calls_ranged(cond, summaries) || stmts_call_ranged(body, summaries)
        }
        Stmt::ForCounted(cf) => {
            expr_calls_ranged(&cf.init, summaries)
                || expr_calls_ranged(&cf.limit, summaries)
                || stmts_call_ranged(&cf.body, summaries)
        }
        Stmt::SwitchUnion { arms, default_body, .. } => {
            arms.iter().any(|a| stmts_call_ranged(&a.body, summaries))
                || stmts_call_ranged(default_body, summaries)
        }
        Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
            expr_calls_ranged(scrutinee, summaries)
                || arms.iter().any(|(_, b)| stmts_call_ranged(b, summaries))
                || stmts_call_ranged(default_body, summaries)
        }
        Stmt::Return { value: Some(v), .. } => expr_calls_ranged(v, summaries),
        _ => false,
    })
}

fn expr_calls_ranged(e: &Expr, summaries: &[FnSummary]) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            summaries
                .get(callee.0 as usize)
                .is_some_and(|s| s.param_ranges.iter().any(Option::is_some))
                || args.iter().any(|a| expr_calls_ranged(a, summaries))
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
            expr_calls_ranged(left, summaries) || expr_calls_ranged(right, summaries)
        }
        ExprKind::Un { arg, .. } | ExprKind::Cast { arg, .. } | ExprKind::FieldGet { base: arg, .. } => {
            expr_calls_ranged(arg, summaries)
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            expr_calls_ranged(cond, summaries)
                || expr_calls_ranged(then_expr, summaries)
                || expr_calls_ranged(else_expr, summaries)
        }
        ExprKind::StructLit { fields, .. } | ExprKind::UnionLit { fields, .. } | ExprKind::Math { args: fields, .. } => {
            fields.iter().any(|a| expr_calls_ranged(a, summaries))
        }
        _ => false,
    }
}

/// Prove `lo <= dv <= hi` using DBM bounds and Farkas linear facts for a ranged local.
pub(crate) fn check_ranged_local(
    v: &mut FnVerifier<'_>,
    local: LocalId,
    local_name: &str,
    range: (i128, i128),
    span: u32,
    state: &Dbm,
) {
    if !v.discharge || state.is_bottom() {
        return;
    }
    let (lo, hi) = range;
    let proved = v.vmap.local_var.get(&local).is_some_and(|&dv| {
        let (blo, bhi) = state.bounds(dv);
        let lo_ok = blo.is_some_and(|l| l >= lo)
            || prove_farkas(&v.facts, state, &LinIneq::from_terms([(dv, -1)], -lo)).is_some();
        let hi_ok = bhi.is_some_and(|h| h <= hi)
            || prove_farkas(&v.facts, state, &LinIneq::from_terms([(dv, 1)], hi)).is_some();
        lo_ok && hi_ok
    });
    let (line, col) = v.diags.line_col(span);
    let label = format!("{local_name} in [{lo}, {hi}]");
    if proved {
        v.push_obligation(
            "ranged",
            line,
            col,
            ObligationStatus::Proved,
            &label,
            &format!("ranged:{lo}..={hi}"),
        );
    } else {
        v.push_obligation("ranged", line, col, ObligationStatus::Residual, &label, "");
        emit_ranged_error(
            v.diags,
            v.repair_packets,
            v.fn_name,
            v.ret_ty,
            v.ret_range,
            "ranged",
            span,
            &format!("Cannot prove `{local_name}` satisfies `Ranged<{lo}, {hi}>`"),
            &format!("{local_name} >= {lo} && {local_name} <= {hi}"),
            state,
            v.vmap,
            &v.houdini_hints,
        );
    }
}

/// Prove `lo <= expr <= hi` using DBM intervals, Farkas linear facts, and callee summaries.
pub(crate) fn prove_expr_in_range(
    e: &Expr,
    range: (i128, i128),
    state: &Dbm,
    facts: &LinFactStore,
    vmap: &FnVarMap,
    fn_summaries: &[FnSummary],
) -> bool {
    let (lo, hi) = range;
    let mut iv = eval_interval(e, state, vmap);
    if let ExprKind::Call { callee, .. } = &e.kind
        && let Some(sum) = fn_summaries.get(callee.0 as usize)
    {
        for bound in [sum.ret_bounds, sum.ret_range].into_iter().flatten() {
            iv = Some(match iv {
                Some((a, b)) => (a.max(bound.0), b.min(bound.1)),
                None => bound,
            });
        }
    }
    if let Some((elo, ehi)) = iv
        && elo >= lo
        && ehi <= hi
    {
        return true;
    }
    if let Some(form) = eval_lin_form(e, facts, state, vmap) {
        let lo_ok = iv.is_some_and(|(l, _)| l >= lo)
            || prove_farkas(
                facts,
                state,
                &LinIneq::from_terms(form.scale(-1).coeffs, form.constant - lo),
            )
            .is_some();
        let hi_ok = iv.is_some_and(|(_, h)| h <= hi)
            || prove_farkas(
                facts,
                state,
                &LinIneq::from_terms(form.coeffs, hi - form.constant),
            )
            .is_some();
        return lo_ok && hi_ok;
    }
    false
}

/// Check a `Ranged<lo, hi>` return value, call argument, or struct field expression.
pub(crate) fn check_ranged_expr(
    v: &mut FnVerifier<'_>,
    kind: &'static str,
    what: &str,
    expr: &Expr,
    range: (i128, i128),
    span: u32,
    state: &Dbm,
) {
    if !v.discharge || state.is_bottom() {
        return;
    }
    let (lo, hi) = range;
    let proved = prove_expr_in_range(expr, range, state, &v.facts, v.vmap, v.fn_summaries);
    let (line, col) = v.diags.line_col(span);
    let label = format!("{what} in [{lo}, {hi}]");
    if proved {
        v.push_obligation(
            kind,
            line,
            col,
            ObligationStatus::Proved,
            &label,
            &format!("ranged:{lo}..={hi}"),
        );
    } else {
        v.push_obligation(kind, line, col, ObligationStatus::Residual, &label, "");
        emit_ranged_error(
            v.diags,
            v.repair_packets,
            v.fn_name,
            v.ret_ty,
            v.ret_range,
            kind,
            span,
            &format!("Cannot prove {what} satisfies `Ranged<{lo}, {hi}>`"),
            &format!("val >= {lo} && val <= {hi}"),
            state,
            v.vmap,
            &v.houdini_hints,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_ranged_error(
    diags: &mut DiagBag,
    repair_packets: &mut Vec<RepairPacket>,
    fn_name: &str,
    ret_ty: Ty,
    ret_range: Option<(i128, i128)>,
    kind: &'static str,
    span: u32,
    msg: &str,
    bridge: &str,
    state: &Dbm,
    vmap: &FnVarMap,
    houdini_hints: &[String],
) {
    let (line, col) = diags.line_col(span);
    diags.error(
        "IBX2014",
        span,
        msg.to_owned(),
        "Refinement type `Ranged<Lo, Hi>` requires static Tier 1 proof at every narrowing assignment, call argument, and return.",
        format!("Guard with `if (!({bridge})) ...`, clamp with `Math.min`/`Math.max`, or strengthen `requires(...)`."),
    );
    repair_packets.push(build_repair_packet(
        fn_name,
        ret_ty,
        ret_range,
        kind,
        line,
        col,
        msg,
        bridge,
        state,
        None,
        vmap,
        false,
        bridge.to_owned(),
        houdini_hints.to_vec(),
    ));
}

/// Emit warning-free strict ISO C11 range boundary checks for exported `Ranged<Lo, Hi>` params
/// (and ranged fields of exported flat POD structs) so external FFI callers cannot forge invalid values.
pub(crate) fn emit_c_ranged_check(
    expr_c: &str,
    ty: Ty,
    range: (i128, i128),
    out: &mut String,
) {
    let (lo, hi) = range;
    let (tlo, thi, cast_lo, cast_hi) = match ty {
        Ty::I32 => (
            I32_MIN_128,
            I32_MAX_128,
            format!("(int32_t)({lo}LL)"),
            format!("(int32_t)({hi}LL)"),
        ),
        Ty::U32 => (
            0,
            U32_MAX_128,
            format!("(uint32_t)({lo}ULL)"),
            format!("(uint32_t)({hi}ULL)"),
        ),
        Ty::I53 => (
            I53_MIN_128,
            I53_MAX_128,
            format!("INT64_C({lo})"),
            format!("INT64_C({hi})"),
        ),
        _ => return,
    };
    let mut conds = Vec::with_capacity(2);
    if lo > tlo {
        conds.push(format!("{expr_c} < {cast_lo}"));
    }
    if hi < thi {
        conds.push(format!("{expr_c} > {cast_hi}"));
    }
    if conds.is_empty() {
        return;
    }
    let cond = conds.join(" || ");
    let _ = writeln!(
        out,
        "    if ({cond}) {{ if (out_trap_msg) {{ *out_trap_msg = \"ranged parameter out of bounds\"; }} return IBX_TRAP_CONTRACT; }}"
    );
}
