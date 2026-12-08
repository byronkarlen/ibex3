//! v0.10.0 Tier 1 verification helpers (`LLP 0020.007`):
//! - `clamp(val, lo, hi)` interval/relational transfer and `lo <= hi` discharge,
//! - `checkedBrand<B>(x)` no-requires discharge and lockstep IR sync,
//! - `ValueArray` `push`/`pop`/`clear` DBM length havoc & assignment tracking.

use std::collections::BTreeSet;

use crate::diag::DiagBag;
use crate::ir::*;
use crate::repair_packet::{FnPacketMeta, RepairPacket};
use crate::types::{StructId, SymId, Ty};
use crate::verify_dbm::{Dbm, I32_MAX_128};
use crate::verify_farkas::{LinFactStore, LinIneq, eval_lin_form, prove_farkas};
use crate::verify_ranged::{
    fn_has_ranged_or_checked, prove_expr_in_range, verify_ranged_without_requires,
};
use crate::verify_summary::FnSummary;
use crate::verify_t1::{FnVarMap, FnVerifier, ObligationRecord, ObligationStatus};
use crate::verify_t1_eval::{eval_interval, eval_lin_expr};

/// Run modular soundness closure + no-erasable-`requires` Ranged re-check + `checkedBrand` discharge sync.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_no_requires_ranged_closure(
    module: &mut Module,
    fn_summaries: &mut [FnSummary],
    fn_had_error: &[bool],
    global_const_lens: &[Option<i128>],
    sealed_const_tables: &BTreeSet<GlobalId>,
    struct_field_ranges: &[(StructId, usize, String, (i128, i128))],
    global_names: &[String],
    global_brands: &[Option<SymId>],
    immut_globals: &[String],
    fn_names: &[String],
    fn_ret_brands: &[Option<SymId>],
    obligations: &mut Vec<ObligationRecord>,
    repair_packets: &mut Vec<RepairPacket>,
    diags: &mut DiagBag,
) {
    let nf = module.functions.len();
    for fi in 0..nf {
        if !module.functions[fi].exported
            && module.functions[fi].unchecked_depends_on_requires
            && fn_summaries[fi].call_count > 0
            && fn_summaries[fi].all_callers_proved_requires
        {
            module.functions[fi].unchecked_depends_on_requires = false;
        }
        if module.functions[fi].unchecked_depends_on_requires
            && !fn_had_error[fi]
            && fn_has_ranged_or_checked(module, &module.functions[fi], fn_summaries)
            && let Some(vmap) = FnVarMap::build(module, &module.functions[fi], sealed_const_tables)
        {
            let f = &module.functions[fi];
            let local_brands: Vec<Option<SymId>> = f.locals.iter().map(|l| l.brand).collect();
            let ret_alias = f
                .ret_brand
                .and_then(|s| module.types.brand_def(s))
                .filter(|b| b.has_declared_alias)
                .map(|b| b.alias_name.as_str());
            let mut req_idents: BTreeSet<String> = immut_globals.iter().cloned().collect();
            for &pid in &f.params {
                let l = &f.locals[pid.0 as usize];
                if !l.is_capture {
                    req_idents.insert(l.name.clone());
                }
            }
            let pm = FnPacketMeta {
                local_brands: &local_brands,
                global_names,
                global_brands,
                fn_names,
                fn_ret_brands,
                types: &module.types,
                ret_brand_alias: ret_alias,
                ret_is_branded: f.ret_brand.is_some(),
                fn_no_trap: f.req.no_trap,
                req_allowed_idents: &req_idents,
                requires_exprs: &[],
                fn_body_open_brace_end: f.body_open_brace_end,
                suppress_code_patches: f.is_monomorph_clone || f.is_synthetic_cb,
            };
            let mut tmp_pkts = Vec::new();
            let synced_body = verify_ranged_without_requires(
                module,
                f,
                &vmap,
                global_const_lens,
                struct_field_ranges,
                fn_summaries,
                Some(&pm),
                &mut tmp_pkts,
                diags,
            );
            for mut pkt in tmp_pkts {
                // `verify_ranged_without_requires` only enforces erasable-`requires` non-forgery
                // for `Ranged` obligations (`ranged`, `ranged-arg`, `ranged-return`, `ranged-field`,
                // `ranged-brand`); never demote unrelated `call-requires`/`bounds`/`int-overflow`
                // obligations that were proved under the function's real `requires(...)` contract!
                if !pkt.kind.starts_with("ranged") {
                    continue;
                }
                if let Some(ob) = obligations.iter_mut().find(|o| {
                    o.fn_name == pkt.fn_name
                        && o.kind == pkt.kind
                        && o.line == pkt.line
                        && o.col == pkt.col
                }) {
                    if ob.status == ObligationStatus::Proved {
                        ob.status = ObligationStatus::Residual;
                        ob.witness_hash.clear();
                    }
                    pkt.obligation_id = ob.id.clone();
                } else {
                    obligations.push(ObligationRecord {
                        id: pkt.obligation_id.clone(),
                        file: pkt.file.clone(),
                        fn_name: pkt.fn_name.clone(),
                        kind: pkt.kind,
                        line: pkt.line,
                        col: pkt.col,
                        status: ObligationStatus::Residual,
                        tier: "T1",
                        witness_hash: String::new(),
                        label: pkt.goal.clone(),
                    });
                }
                if !repair_packets.iter().any(|existing| {
                    existing.fn_name == pkt.fn_name
                        && existing.kind == pkt.kind
                        && existing.line == pkt.line
                        && existing.col == pkt.col
                }) {
                    repair_packets.push(pkt);
                }
            }
            sync_checked_brand_discharge(&synced_body, &mut module.functions[fi].body);
        }
    }
}

/// Copy `unchecked` discharge bits ONLY for `RangedCheck { runtime_checked: true, .. }` proved
/// by the no-requires pass back onto the live function IR (LLP 0020.007 §2.4).
pub(crate) fn sync_checked_brand_discharge(from: &[Stmt], to: &mut [Stmt]) {
    for (fs, ts) in from.iter().zip(to.iter_mut()) {
        match (fs, ts) {
            (Stmt::Let { init: fe, .. }, Stmt::Let { init: te, .. })
            | (Stmt::Assign { value: fe, .. }, Stmt::Assign { value: te, .. })
            | (Stmt::ExprStmt { expr: fe, .. }, Stmt::ExprStmt { expr: te, .. })
            | (Stmt::Contract { cond: fe, .. }, Stmt::Contract { cond: te, .. })
            | (Stmt::Fail { code: fe, .. }, Stmt::Fail { code: te, .. }) => {
                sync_checked_brand_expr(fe, te);
            }
            (Stmt::Return { value: Some(fe), .. }, Stmt::Return { value: Some(te), .. }) => {
                sync_checked_brand_expr(fe, te);
            }
            (
                Stmt::IndexAssign { buf: fb, index: fi, value: fv, .. },
                Stmt::IndexAssign { buf: tb, index: ti, value: tv, .. },
            )
            | (
                Stmt::BinaryWrite { buf: fb, offset: fi, value: fv, .. },
                Stmt::BinaryWrite { buf: tb, offset: ti, value: tv, .. },
            )
            | (
                Stmt::SimdStore { buf: fb, index: fi, value: fv, .. },
                Stmt::SimdStore { buf: tb, index: ti, value: tv, .. },
            ) => {
                sync_checked_brand_expr(fb, tb);
                sync_checked_brand_expr(fi, ti);
                sync_checked_brand_expr(fv, tv);
            }
            (
                Stmt::If { cond: fc, then_body: ft, else_body: fe, .. },
                Stmt::If { cond: tc, then_body: tt, else_body: te, .. },
            ) => {
                sync_checked_brand_expr(fc, tc);
                sync_checked_brand_discharge(ft, tt);
                sync_checked_brand_discharge(fe, te);
            }
            (Stmt::While { cond: fc, body: fb, .. }, Stmt::While { cond: tc, body: tb, .. }) => {
                sync_checked_brand_expr(fc, tc);
                sync_checked_brand_discharge(fb, tb);
            }
            (Stmt::ForCounted(fc), Stmt::ForCounted(tc)) => {
                sync_checked_brand_expr(&fc.init, &mut tc.init);
                sync_checked_brand_expr(&fc.limit, &mut tc.limit);
                sync_checked_brand_discharge(&fc.body, &mut tc.body);
            }
            (
                Stmt::SwitchUnion { arms: fa, default_body: fd, .. },
                Stmt::SwitchUnion { arms: ta, default_body: td, .. },
            ) => {
                for (a, b) in fa.iter().zip(ta.iter_mut()) {
                    sync_checked_brand_discharge(&a.body, &mut b.body);
                }
                sync_checked_brand_discharge(fd, td);
            }
            (
                Stmt::SwitchInt { scrutinee: fs, arms: fa, default_body: fd, .. },
                Stmt::SwitchInt { scrutinee: ts, arms: ta, default_body: td, .. },
            ) => {
                sync_checked_brand_expr(fs, ts);
                for ((_, a), (_, b)) in fa.iter().zip(ta.iter_mut()) {
                    sync_checked_brand_discharge(a, b);
                }
                sync_checked_brand_discharge(fd, td);
            }
            (Stmt::Print { args: fa, .. }, Stmt::Print { args: ta, .. }) => {
                for (a, b) in fa.iter().zip(ta.iter_mut()) {
                    sync_checked_brand_expr(a, b);
                }
            }
            _ => {}
        }
    }
}

fn sync_checked_brand_expr(fe: &Expr, te: &mut Expr) {
    match (&fe.kind, &mut te.kind) {
        (
            ExprKind::RangedCheck { expr: f_in, runtime_checked: true, unchecked: fu, .. },
            ExprKind::RangedCheck { expr: t_in, runtime_checked: true, unchecked: tu, .. },
        ) => {
            *tu = *fu;
            sync_checked_brand_expr(f_in, t_in);
        }
        (ExprKind::RangedCheck { expr: f_in, .. }, ExprKind::RangedCheck { expr: t_in, .. })
        | (ExprKind::Un { arg: f_in, .. }, ExprKind::Un { arg: t_in, .. })
        | (ExprKind::Cast { arg: f_in, .. }, ExprKind::Cast { arg: t_in, .. })
        | (ExprKind::FieldGet { base: f_in, .. }, ExprKind::FieldGet { base: t_in, .. })
        | (ExprKind::UnionTag { base: f_in, .. }, ExprKind::UnionTag { base: t_in, .. })
        | (ExprKind::UnionFieldGet { base: f_in, .. }, ExprKind::UnionFieldGet { base: t_in, .. })
        | (ExprKind::LengthGet { buf: f_in }, ExprKind::LengthGet { buf: t_in })
        | (ExprKind::OpenSlab { bytes: f_in, .. }, ExprKind::OpenSlab { bytes: t_in, .. })
        | (ExprKind::NewTypedArray { len: f_in, .. }, ExprKind::NewTypedArray { len: t_in, .. })
        | (ExprKind::NewValueArray { initial_cap: f_in, .. }, ExprKind::NewValueArray { initial_cap: t_in, .. })
        | (ExprKind::ValueArrayPop { arr: f_in }, ExprKind::ValueArrayPop { arr: t_in })
        | (ExprKind::ValueArrayClear { arr: f_in }, ExprKind::ValueArrayClear { arr: t_in })
        | (ExprKind::Old(f_in), ExprKind::Old(t_in)) => sync_checked_brand_expr(f_in, t_in),
        (ExprKind::Bin { left: fl, right: fr, .. }, ExprKind::Bin { left: tl, right: tr, .. })
        | (ExprKind::I53Bin { left: fl, right: fr, .. }, ExprKind::I53Bin { left: tl, right: tr, .. })
        | (ExprKind::IntDiv { left: fl, right: fr, .. }, ExprKind::IntDiv { left: tl, right: tr, .. })
        | (ExprKind::IndexGet { buf: fl, index: fr, .. }, ExprKind::IndexGet { buf: tl, index: tr, .. })
        | (ExprKind::BinaryRead { buf: fl, offset: fr, .. }, ExprKind::BinaryRead { buf: tl, offset: tr, .. })
        | (ExprKind::SlabAtField { slab: fl, index: fr, .. }, ExprKind::SlabAtField { slab: tl, index: tr, .. })
        | (ExprKind::SlabRowRev { slab: fl, index: fr, .. }, ExprKind::SlabRowRev { slab: tl, index: tr, .. })
        | (ExprKind::ValueArrayPush { arr: fl, value: fr }, ExprKind::ValueArrayPush { arr: tl, value: tr }) => {
            sync_checked_brand_expr(fl, tl);
            sync_checked_brand_expr(fr, tr);
        }
        (
            ExprKind::Clamp { val: fa, lo: fb, hi: fc, unchecked: fu },
            ExprKind::Clamp { val: ta, lo: tb, hi: tc, unchecked: tu },
        ) => {
            *tu = *fu;
            sync_checked_brand_expr(fa, ta);
            sync_checked_brand_expr(fb, tb);
            sync_checked_brand_expr(fc, tc);
        }
        (
            ExprKind::Ternary { cond: fa, then_expr: fb, else_expr: fc },
            ExprKind::Ternary { cond: ta, then_expr: tb, else_expr: tc },
        )
        | (
            ExprKind::StrSlice { base: fa, start: fb, end: fc, .. },
            ExprKind::StrSlice { base: ta, start: tb, end: tc, .. },
        )
        | (
            ExprKind::Subarray { base: fa, start: fb, end: fc, .. },
            ExprKind::Subarray { base: ta, start: tb, end: tc, .. },
        )
        | (
            ExprKind::BufFormatWrite { buf: fa, offset: fb, value: fc, .. },
            ExprKind::BufFormatWrite { buf: ta, offset: tb, value: tc, .. },
        )
        | (
            ExprKind::FixedArrayWith { base: fa, index: fb, value: fc, .. },
            ExprKind::FixedArrayWith { base: ta, index: tb, value: tc, .. },
        )
        | (
            ExprKind::ParseF64 { buf: fa, start: fb, end: fc, .. },
            ExprKind::ParseF64 { buf: ta, start: tb, end: tc, .. },
        ) => {
            sync_checked_brand_expr(fa, ta);
            sync_checked_brand_expr(fb, tb);
            sync_checked_brand_expr(fc, tc);
        }
        (ExprKind::Call { args: fa, .. }, ExprKind::Call { args: ta, .. })
        | (ExprKind::Math { args: fa, .. }, ExprKind::Math { args: ta, .. })
        | (ExprKind::StrOp { args: fa, .. }, ExprKind::StrOp { args: ta, .. })
        | (ExprKind::StructLit { fields: fa, .. }, ExprKind::StructLit { fields: ta, .. })
        | (ExprKind::UnionLit { fields: fa, .. }, ExprKind::UnionLit { fields: ta, .. }) => {
            for (a, b) in fa.iter().zip(ta.iter_mut()) {
                sync_checked_brand_expr(a, b);
            }
        }
        _ => {}
    }
}

/// Prove `lo <= hi` statically for `clamp(val, lo, hi)` via DBM difference, interval, or Farkas.
pub(crate) fn prove_clamp_bounds_ordered(
    lo: &Expr,
    hi: &Expr,
    state: &Dbm,
    facts: &LinFactStore,
    vmap: &FnVarMap,
) -> bool {
    if lo.ty == Ty::F64 {
        if let (ExprKind::LitF64(l), ExprKind::LitF64(h)) = (&lo.kind, &hi.kind) {
            return *l <= *h;
        }
        return false;
    }
    if let (Some(ll), Some(lh)) = (eval_lin_expr(lo, state, vmap), eval_lin_expr(hi, state, vmap))
        && state.diff_upper(ll.var, lh.var).is_some_and(|c| c + ll.off - lh.off <= 0)
    {
        return true;
    }
    if let (Some((_, l_hi)), Some((h_lo, _))) =
        (eval_interval(lo, state, vmap), eval_interval(hi, state, vmap))
        && l_hi <= h_lo
    {
        return true;
    }
    if let (Some(fl), Some(fh)) = (
        eval_lin_form(lo, facts, state, vmap),
        eval_lin_form(hi, facts, state, vmap),
    ) && let Some(diff) = fl.checked_add(&fh, -1)
        && let Some(rhs) = diff.constant.checked_neg()
    {
        let ineq = LinIneq::from_terms(diff.coeffs, rhs);
        if prove_farkas(facts, state, &ineq).is_some() {
            return true;
        }
    }
    false
}

/// Sound interval evaluation of `clamp(val, lo, hi)` with left-to-right havoc propagation.
pub(crate) fn eval_clamp_interval(
    val: &Expr,
    lo: &Expr,
    hi: &Expr,
    state: &Dbm,
    vmap: &FnVarMap,
) -> Option<(i128, i128)> {
    let val_iv = eval_interval(val, state, vmap);
    let s_lo = if expr_has_va_havoc(val) {
        let mut h = state.clone();
        havoc_push_effects(&mut h, val, vmap);
        std::borrow::Cow::Owned(h)
    } else {
        std::borrow::Cow::Borrowed(state)
    };
    let (l0, l1) = eval_interval(lo, &s_lo, vmap)?;
    let s_hi = if expr_has_va_havoc(lo) {
        let mut h = s_lo.into_owned();
        havoc_push_effects(&mut h, lo, vmap);
        std::borrow::Cow::Owned(h)
    } else {
        s_lo
    };
    let (h0, h1) = eval_interval(hi, &s_hi, vmap)?;
    if l0 > h1 {
        return None;
    }
    if let Some((x0, x1)) = val_iv {
        let rlo = l0.max(x0.min(h0));
        let rhi = h1.min(x1.max(l1));
        if rlo <= rhi {
            return Some((rlo, rhi));
        }
    }
    Some((l0, h1))
}

/// Apply `dst = clamp(val, lo, hi)` to DBM with exact interval + `LinVal` relational constraints `lo <= dst <= hi`.
pub(crate) fn apply_clamp_assign(
    state: &mut Dbm,
    dv: usize,
    val: &Expr,
    lo: &Expr,
    hi: &Expr,
    vmap: &FnVarMap,
) {
    let any_havoc = expr_has_va_havoc(val) || expr_has_va_havoc(lo) || expr_has_va_havoc(hi);
    let iv = eval_clamp_interval(val, lo, hi, state, vmap);
    let lo_lin = if any_havoc {
        None
    } else {
        eval_lin_expr(lo, state, vmap).filter(|l| l.var != dv)
    };
    let hi_lin = if any_havoc {
        None
    } else {
        eval_lin_expr(hi, state, vmap).filter(|l| l.var != dv)
    };
    if any_havoc {
        havoc_push_effects(state, val, vmap);
        havoc_push_effects(state, lo, vmap);
        havoc_push_effects(state, hi, vmap);
    }
    state.forget(dv);
    if let Some((rlo, rhi)) = iv {
        state.add_range(dv, rlo, rhi);
    }
    if let Some(l) = lo_lin {
        state.add_diff(l.var, dv, -l.off);
    }
    if let Some(h) = hi_lin {
        state.add_diff(dv, h.var, h.off);
    }
    state.close_canonical();
}

fn is_literal_ordered_clamp(lo: &Expr, hi: &Expr) -> bool {
    match (&lo.kind, &hi.kind) {
        (ExprKind::LitF64(l), ExprKind::LitF64(h)) => *l <= *h,
        (ExprKind::LitI32(l), ExprKind::LitI32(h)) => *l <= *h,
        (ExprKind::LitU32(l), ExprKind::LitU32(h)) => *l <= *h,
        (ExprKind::LitI53(l), ExprKind::LitI53(h)) => *l <= *h,
        (ExprKind::LitI64(l), ExprKind::LitI64(h)) => *l <= *h,
        (ExprKind::LitU64(l), ExprKind::LitU64(h)) => *l <= *h,
        _ => false,
    }
}

/// Discharge `Clamp.unchecked = true` ONLY when Tier 1 DBM statically proves `lo <= hi`
/// without relying on erasable `requires(...)` (`!v.caller_depends_on_requires`), or when
/// `lo` and `hi` are constant literals satisfying `lo <= hi` unconditionally.
pub(crate) fn check_clamp_expr(
    v: &mut FnVerifier<'_>,
    lo: &Expr,
    hi: &Expr,
    unchecked: &mut bool,
    span: u32,
    state: &Dbm,
) {
    if !v.discharge || state.is_bottom() || *unchecked {
        return;
    }
    let (line, col) = v.diags.line_col(span);
    if is_literal_ordered_clamp(lo, hi)
        || (!v.caller_depends_on_requires && prove_clamp_bounds_ordered(lo, hi, state, &v.facts, v.vmap))
    {
        *unchecked = true;
        v.push_obligation("clamp-bounds", line, col, ObligationStatus::Proved, "clamp lo <= hi", "dbm-clamp");
    } else {
        v.push_obligation("clamp-bounds", line, col, ObligationStatus::Residual, "clamp lo <= hi", "");
    }
}

/// Verify `checkedBrand<B>(x)` (LLP 0020.007 §2.4): NEVER emits `IBX2014`, and discharges
/// `*unchecked = true` ONLY when proved without erasable `requires` (`!v.caller_depends_on_requires`).
pub(crate) fn check_checked_brand_expr(
    v: &mut FnVerifier<'_>,
    expr: &Expr,
    range: (i128, i128),
    unchecked: &mut bool,
    span: u32,
    state: &Dbm,
) {
    if !v.discharge || state.is_bottom() {
        return;
    }
    let (lo, hi) = range;
    let (line, col) = v.diags.line_col(span);
    let label = format!("checkedBrand in [{lo}, {hi}]");
    let proved = !v.caller_depends_on_requires
        && prove_expr_in_range(expr, range, state, &v.facts, v.vmap, v.fn_summaries);
    if proved {
        *unchecked = true;
        v.push_obligation("ranged-checked", line, col, ObligationStatus::Proved, &label, &format!("ranged:{lo}..={hi}"));
    } else {
        v.push_obligation("ranged-checked", line, col, ObligationStatus::Residual, &label, "");
    }
}

pub(crate) fn havoc_va_expr_direct(
    state: &mut Dbm,
    arr: &Expr,
    vmap: &FnVarMap,
    exact_zero: bool,
) {
    match arr.kind {
        ExprKind::Local(l) => {
            if let Some(&lv) = vmap.len_var.get(&BufRef::Local(l)) {
                if exact_zero {
                    state.assign_const(lv, 0);
                } else {
                    state.assign_interval(lv, Some(0), Some(I32_MAX_128));
                }
                if vmap.param_va_len_vars.contains(&lv) {
                    havoc_all_global_va_lens(state, vmap);
                    for &plv in &vmap.param_va_len_vars {
                        if plv != lv {
                            state.assign_interval(plv, Some(0), Some(I32_MAX_128));
                        }
                    }
                }
            }
        }
        ExprKind::Global(g) => {
            if let Some(&lv) = vmap.len_var.get(&BufRef::Global(g)) {
                if exact_zero {
                    state.assign_const(lv, 0);
                } else {
                    state.assign_interval(lv, Some(0), Some(I32_MAX_128));
                }
            }
            havoc_all_param_va_lens(state, vmap);
        }
        _ => {}
    }
}

pub(crate) fn havoc_all_global_va_lens(state: &mut Dbm, vmap: &FnVarMap) {
    for &lv in &vmap.global_va_len_vars {
        state.assign_interval(lv, Some(0), Some(I32_MAX_128));
    }
}

pub(crate) fn havoc_all_param_va_lens(state: &mut Dbm, vmap: &FnVarMap) {
    for &lv in &vmap.param_va_len_vars {
        state.assign_interval(lv, Some(0), Some(I32_MAX_128));
    }
}

pub(crate) fn expr_has_va_havoc(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call { .. }
        | ExprKind::CallParam { .. }
        | ExprKind::ValueArrayPush { .. }
        | ExprKind::ValueArrayPop { .. }
        | ExprKind::ValueArrayClear { .. } => true,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
            expr_has_va_havoc(left) || expr_has_va_havoc(right)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::Old(arg) => expr_has_va_havoc(arg),
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. }
        | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
        | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::FixedArrayWith { base: cond, index: then_expr, value: else_expr, .. }
        | ExprKind::Quantifier { lo: cond, hi: then_expr, body: else_expr, .. } => {
            expr_has_va_havoc(cond) || expr_has_va_havoc(then_expr) || expr_has_va_havoc(else_expr)
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. } => args.iter().any(expr_has_va_havoc),
        _ => false,
    }
}

pub(crate) fn refine_cond_after_havoc(
    state: &Dbm,
    cond: &Expr,
    want_true: bool,
    vmap: &FnVarMap,
) -> Dbm {
    crate::verify_t1_eval::refine_cond(state, cond, want_true, vmap)
}

pub(crate) fn expr_touches_global_va(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call { .. } | ExprKind::CallParam { .. } => true,
        ExprKind::ValueArrayPush { arr, value } => {
            matches!(arr.kind, ExprKind::Global(_))
                || expr_touches_global_va(arr)
                || expr_touches_global_va(value)
        }
        ExprKind::ValueArrayPop { arr } | ExprKind::ValueArrayClear { arr } => {
            matches!(arr.kind, ExprKind::Global(_)) || expr_touches_global_va(arr)
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
            expr_touches_global_va(left) || expr_touches_global_va(right)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::Old(arg) => expr_touches_global_va(arg),
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. }
        | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
        | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::FixedArrayWith { base: cond, index: then_expr, value: else_expr, .. }
        | ExprKind::Quantifier { lo: cond, hi: then_expr, body: else_expr, .. } => {
            expr_touches_global_va(cond)
                || expr_touches_global_va(then_expr)
                || expr_touches_global_va(else_expr)
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. } => args.iter().any(expr_touches_global_va),
        _ => false,
    }
}

pub(crate) fn stmts_touch_global_va(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { init, .. }
        | Stmt::Assign { value: init, .. }
        | Stmt::ExprStmt { expr: init, .. }
        | Stmt::Fail { code: init, .. }
        | Stmt::Contract { cond: init, .. } => expr_touches_global_va(init),
        Stmt::Print { args, .. } => args.iter().any(expr_touches_global_va),
        Stmt::Return { value: Some(v), .. } => expr_touches_global_va(v),
        Stmt::IndexAssign { buf, index, value, .. }
        | Stmt::BinaryWrite { buf, offset: index, value, .. }
        | Stmt::SimdStore { buf, index, value, .. } => {
            expr_touches_global_va(buf)
                || expr_touches_global_va(index)
                || expr_touches_global_va(value)
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_touches_global_va(cond)
                || stmts_touch_global_va(then_body)
                || stmts_touch_global_va(else_body)
        }
        Stmt::While { cond, body, .. } => {
            expr_touches_global_va(cond) || stmts_touch_global_va(body)
        }
        Stmt::ForCounted(cf) => {
            expr_touches_global_va(&cf.init)
                || expr_touches_global_va(&cf.limit)
                || stmts_touch_global_va(&cf.body)
        }
        Stmt::SwitchUnion { arms, default_body, .. } => {
            arms.iter().any(|a| stmts_touch_global_va(&a.body))
                || stmts_touch_global_va(default_body)
        }
        Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
            expr_touches_global_va(scrutinee)
                || arms.iter().any(|(_, b)| stmts_touch_global_va(b))
                || stmts_touch_global_va(default_body)
        }
        Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => false,
    })
}

pub(crate) fn havoc_push_effects(state: &mut Dbm, e: &Expr, vmap: &FnVarMap) {
    match &e.kind {
        ExprKind::ValueArrayPush { arr, value } => {
            havoc_push_effects(state, arr, vmap);
            havoc_push_effects(state, value, vmap);
            havoc_va_expr_direct(state, arr, vmap, false);
        }
        ExprKind::ValueArrayPop { arr } => {
            havoc_push_effects(state, arr, vmap);
            havoc_va_expr_direct(state, arr, vmap, false);
        }
        ExprKind::ValueArrayClear { arr } => {
            havoc_push_effects(state, arr, vmap);
            havoc_va_expr_direct(state, arr, vmap, true);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
            havoc_push_effects(state, left, vmap);
            havoc_push_effects(state, right, vmap);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::RangedCheck { expr: arg, .. } => havoc_push_effects(state, arg, vmap),
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. }
        | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
        | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::FixedArrayWith { base: cond, index: then_expr, value: else_expr, .. } => {
            havoc_push_effects(state, cond, vmap);
            havoc_push_effects(state, then_expr, vmap);
            havoc_push_effects(state, else_expr, vmap);
        }
        ExprKind::Call { args, .. } | ExprKind::CallParam { args, .. } => {
            for a in args {
                if matches!(a.ty, Ty::ValueArray(_)) {
                    havoc_va_expr_direct(state, a, vmap, false);
                }
                havoc_push_effects(state, a, vmap);
            }
            havoc_all_global_va_lens(state, vmap);
            havoc_all_param_va_lens(state, vmap);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                havoc_push_effects(state, a, vmap);
            }
        }
        _ => {}
    }
}

pub(crate) fn collect_assigned_locals(stmts: &[Stmt], out: &mut BTreeSet<LocalId>) {
    for s in stmts {
        match s {
            Stmt::Assign { local, value, .. } => {
                out.insert(*local);
                collect_pushed_locals_expr(value, out);
            }
            Stmt::Let { local, init, .. } => {
                out.insert(*local);
                collect_pushed_locals_expr(init, out);
            }
            Stmt::ExprStmt { expr, .. } => collect_pushed_locals_expr(expr, out),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
        | Stmt::SimdStore { buf, index, value, .. } => {
                collect_pushed_locals_expr(buf, out);
                collect_pushed_locals_expr(index, out);
                collect_pushed_locals_expr(value, out);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_pushed_locals_expr(cond, out);
                collect_assigned_locals(then_body, out);
                collect_assigned_locals(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_pushed_locals_expr(cond, out);
                collect_assigned_locals(body, out);
            }
            Stmt::ForCounted(cf) => {
                out.insert(cf.iv);
                collect_pushed_locals_expr(&cf.init, out);
                collect_pushed_locals_expr(&cf.limit, out);
                collect_assigned_locals(&cf.body, out);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_assigned_locals(&a.body, out);
                }
                collect_assigned_locals(default_body, out);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                collect_pushed_locals_expr(scrutinee, out);
                for (_, b) in arms {
                    collect_assigned_locals(b, out);
                }
                collect_assigned_locals(default_body, out);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_pushed_locals_expr(a, out);
                }
            }
            Stmt::Fail { code, .. } => collect_pushed_locals_expr(code, out),
            Stmt::Return { value: Some(v), .. } => collect_pushed_locals_expr(v, out),
            _ => {}
        }
    }
}

pub(crate) fn collect_pushed_locals_expr(e: &Expr, out: &mut BTreeSet<LocalId>) {
    match &e.kind {
        ExprKind::ValueArrayPush { arr, value } => {
            if let ExprKind::Local(l) = arr.kind {
                out.insert(l);
            }
            collect_pushed_locals_expr(arr, out);
            collect_pushed_locals_expr(value, out);
        }
        ExprKind::ValueArrayPop { arr } | ExprKind::ValueArrayClear { arr } => {
            if let ExprKind::Local(l) = arr.kind {
                out.insert(l);
            }
            collect_pushed_locals_expr(arr, out);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
            collect_pushed_locals_expr(left, out);
            collect_pushed_locals_expr(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::RangedCheck { expr: arg, .. } => collect_pushed_locals_expr(arg, out),
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. }
        | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
        | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::FixedArrayWith { base: cond, index: then_expr, value: else_expr, .. } => {
            collect_pushed_locals_expr(cond, out);
            collect_pushed_locals_expr(then_expr, out);
            collect_pushed_locals_expr(else_expr, out);
        }
        ExprKind::Call { args, .. } => {
            for a in args {
                if matches!(a.ty, Ty::ValueArray(_))
                    && let ExprKind::Local(l) = a.kind
                {
                    out.insert(l);
                }
                collect_pushed_locals_expr(a, out);
            }
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                collect_pushed_locals_expr(a, out);
            }
        }
        _ => {}
    }
}

/// Reset `Clamp.unchecked` and `RangedCheck { runtime_checked: true, unchecked }` to `false`
/// before running the requires-free closure pass so it cannot inherit `requires`-tainted bits.
pub(crate) fn reset_runtime_unchecked_stmts(stmts: &mut [Stmt]) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. }
            | Stmt::Contract { cond: init, .. }
            | Stmt::Fail { code: init, .. } => reset_runtime_unchecked_expr(init),
            Stmt::Return { value: Some(v), .. } => reset_runtime_unchecked_expr(v),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
        | Stmt::SimdStore { buf, index, value, .. } => {
                reset_runtime_unchecked_expr(buf);
                reset_runtime_unchecked_expr(index);
                reset_runtime_unchecked_expr(value);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                reset_runtime_unchecked_expr(cond);
                reset_runtime_unchecked_stmts(then_body);
                reset_runtime_unchecked_stmts(else_body);
            }
            Stmt::While { cond, body, .. } => {
                reset_runtime_unchecked_expr(cond);
                reset_runtime_unchecked_stmts(body);
            }
            Stmt::ForCounted(cf) => {
                reset_runtime_unchecked_expr(&mut cf.init);
                reset_runtime_unchecked_expr(&mut cf.limit);
                reset_runtime_unchecked_stmts(&mut cf.body);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    reset_runtime_unchecked_stmts(&mut a.body);
                }
                reset_runtime_unchecked_stmts(default_body);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                exhaustive_proved,
                ..
            } => {
                *exhaustive_proved = false;
                reset_runtime_unchecked_expr(scrutinee);
                for (_, b) in arms {
                    reset_runtime_unchecked_stmts(b);
                }
                reset_runtime_unchecked_stmts(default_body);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    reset_runtime_unchecked_expr(a);
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn reset_runtime_unchecked_expr(e: &mut Expr) {
    match &mut e.kind {
        ExprKind::RangedCheck { expr, runtime_checked, unchecked, .. } => {
            if *runtime_checked {
                *unchecked = false;
            }
            reset_runtime_unchecked_expr(expr);
        }
        ExprKind::Clamp { val, lo, hi, unchecked } => {
            *unchecked = false;
            reset_runtime_unchecked_expr(val);
            reset_runtime_unchecked_expr(lo);
            reset_runtime_unchecked_expr(hi);
        }
        ExprKind::ParseF64 {
            buf,
            start,
            end,
            unchecked,
        } => {
            *unchecked = false;
            reset_runtime_unchecked_expr(buf);
            reset_runtime_unchecked_expr(start);
            reset_runtime_unchecked_expr(end);
        }
        ExprKind::SimdLoad { buf, index, unchecked, .. } => {
            *unchecked = false;
            reset_runtime_unchecked_expr(buf);
            reset_runtime_unchecked_expr(index);
        }
        ExprKind::BufFormatWrite {
            buf,
            offset,
            value,
            unchecked,
            ..
        }
        | ExprKind::FixedArrayWith {
            base: buf,
            index: offset,
            value,
            unchecked,
            ..
        } => {
            *unchecked = false;
            reset_runtime_unchecked_expr(buf);
            reset_runtime_unchecked_expr(offset);
            reset_runtime_unchecked_expr(value);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            reset_runtime_unchecked_expr(left);
            reset_runtime_unchecked_expr(right);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg) => reset_runtime_unchecked_expr(arg),
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Quantifier { lo: cond, hi: then_expr, body: else_expr, .. } => {
            reset_runtime_unchecked_expr(cond);
            reset_runtime_unchecked_expr(then_expr);
            reset_runtime_unchecked_expr(else_expr);
        }
        ExprKind::Wrap64Bin { left, right, .. } => {
            reset_runtime_unchecked_expr(left);
            reset_runtime_unchecked_expr(right);
        }
        ExprKind::Bit64Un { arg, .. } => reset_runtime_unchecked_expr(arg),
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                reset_runtime_unchecked_expr(a);
            }
        }
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitBool(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::ResultVal
        | ExprKind::FnRef(_) | ExprKind::Closure { .. } => {}
    }
}

/// Taint `all_callers_proved_requires = false` for any callee called inside an unverified context
/// (e.g., global initializers or functions that overflowed `MAX_DBM_VARS`).
pub(crate) fn taint_callees_in_stmts(stmts: &[Stmt], summaries: &mut [FnSummary]) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. }
            | Stmt::Contract { cond: init, .. }
            | Stmt::Fail { code: init, .. } => taint_callees_in_expr(init, summaries),
            Stmt::Return { value: Some(v), .. } => taint_callees_in_expr(v, summaries),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
        | Stmt::SimdStore { buf, index, value, .. } => {
                taint_callees_in_expr(buf, summaries);
                taint_callees_in_expr(index, summaries);
                taint_callees_in_expr(value, summaries);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                taint_callees_in_expr(cond, summaries);
                taint_callees_in_stmts(then_body, summaries);
                taint_callees_in_stmts(else_body, summaries);
            }
            Stmt::While { cond, body, .. } => {
                taint_callees_in_expr(cond, summaries);
                taint_callees_in_stmts(body, summaries);
            }
            Stmt::ForCounted(cf) => {
                taint_callees_in_expr(&cf.init, summaries);
                taint_callees_in_expr(&cf.limit, summaries);
                taint_callees_in_stmts(&cf.body, summaries);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    taint_callees_in_stmts(&a.body, summaries);
                }
                taint_callees_in_stmts(default_body, summaries);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                taint_callees_in_expr(scrutinee, summaries);
                for (_, b) in arms {
                    taint_callees_in_stmts(b, summaries);
                }
                taint_callees_in_stmts(default_body, summaries);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    taint_callees_in_expr(a, summaries);
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

pub(crate) fn taint_callees_in_expr(e: &Expr, summaries: &mut [FnSummary]) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if let Some(s) = summaries.get_mut(callee.0 as usize) {
                s.call_count += 1;
                s.all_callers_proved_requires = false;
            }
            for a in args {
                taint_callees_in_expr(a, summaries);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            taint_callees_in_expr(left, summaries);
            taint_callees_in_expr(right, summaries);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg) => taint_callees_in_expr(arg, summaries),
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. }
        | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
        | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::FixedArrayWith { base: cond, index: then_expr, value: else_expr, .. }
        | ExprKind::Quantifier { lo: cond, hi: then_expr, body: else_expr, .. } => {
            taint_callees_in_expr(cond, summaries);
            taint_callees_in_expr(then_expr, summaries);
            taint_callees_in_expr(else_expr, summaries);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                taint_callees_in_expr(a, summaries);
            }
        }
        ExprKind::Wrap64Bin { left, right, .. } => {
            taint_callees_in_expr(left, summaries);
            taint_callees_in_expr(right, summaries);
        }
        ExprKind::Bit64Un { arg, .. } => taint_callees_in_expr(arg, summaries),
        ExprKind::FloatBits { args, .. } => {
            for a in args {
                taint_callees_in_expr(a, summaries);
            }
        }
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitBool(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::ResultVal
        | ExprKind::FnRef(_) | ExprKind::Closure { .. } => {}
    }
}

/// Exhaustive capture-free substitution of callee `formal_params` with `actual_args`.
/// Returns `None` if ANY free `LocalId` not in `formal_params` appears anywhere in `e`,
/// preventing callee locals from capturing unrelated caller locals (`verify_summary`).
pub(crate) fn substitute_expr_args_checked(
    e: &Expr,
    formal_params: &[LocalId],
    actual_args: &[Expr],
) -> Option<Expr> {
    let mut map = std::collections::BTreeMap::new();
    for (&fp, arg) in formal_params.iter().zip(actual_args.iter()) {
        map.insert(fp, arg);
    }
    subst_expr_checked_inner(e, &map)
}

fn subst_expr_checked_inner(
    e: &Expr,
    map: &std::collections::BTreeMap<LocalId, &Expr>,
) -> Option<Expr> {
    let kind = match &e.kind {
        ExprKind::Local(l) => return map.get(l).map(|rep| (*rep).clone()),
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitBool(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::ResultVal
        | ExprKind::FnRef(_) | ExprKind::Closure { .. } => e.kind.clone(),
        ExprKind::Bin { op, left, right } => ExprKind::Bin {
            op: *op,
            left: Box::new(subst_expr_checked_inner(left, map)?),
            right: Box::new(subst_expr_checked_inner(right, map)?),
        },
        ExprKind::I53Bin { op, left, right, unchecked, spec_exact } => ExprKind::I53Bin {
            op: *op,
            left: Box::new(subst_expr_checked_inner(left, map)?),
            right: Box::new(subst_expr_checked_inner(right, map)?),
            unchecked: *unchecked,
            spec_exact: *spec_exact,
        },
        ExprKind::IntDiv { op, left, right, unchecked } => ExprKind::IntDiv {
            op: *op,
            left: Box::new(subst_expr_checked_inner(left, map)?),
            right: Box::new(subst_expr_checked_inner(right, map)?),
            unchecked: *unchecked,
        },
        ExprKind::Un { op, arg } => ExprKind::Un {
            op: *op,
            arg: Box::new(subst_expr_checked_inner(arg, map)?),
        },
        ExprKind::Cast { to, arg, mode } => ExprKind::Cast {
            to: *to,
            arg: Box::new(subst_expr_checked_inner(arg, map)?),
            mode: *mode,
        },
        ExprKind::LengthGet { buf } => ExprKind::LengthGet {
            buf: Box::new(subst_expr_checked_inner(buf, map)?),
        },
        ExprKind::FieldGet { base, struct_id, field_idx } => ExprKind::FieldGet {
            base: Box::new(subst_expr_checked_inner(base, map)?),
            struct_id: *struct_id,
            field_idx: *field_idx,
        },
        ExprKind::UnionTag { base, union_id } => ExprKind::UnionTag {
            base: Box::new(subst_expr_checked_inner(base, map)?),
            union_id: *union_id,
        },
        ExprKind::UnionFieldGet { base, union_id, arm_tag, struct_id, field_idx } => {
            ExprKind::UnionFieldGet {
                base: Box::new(subst_expr_checked_inner(base, map)?),
                union_id: *union_id,
                arm_tag: *arm_tag,
                struct_id: *struct_id,
                field_idx: *field_idx,
            }
        }
        ExprKind::IndexGet { buf, index, unchecked } => ExprKind::IndexGet {
            buf: Box::new(subst_expr_checked_inner(buf, map)?),
            index: Box::new(subst_expr_checked_inner(index, map)?),
            unchecked: *unchecked,
        },
        ExprKind::SlabAtField { slab, struct_id, index, field_idx, unchecked, range } => {
            ExprKind::SlabAtField {
                slab: Box::new(subst_expr_checked_inner(slab, map)?),
                struct_id: *struct_id,
                index: Box::new(subst_expr_checked_inner(index, map)?),
                field_idx: *field_idx,
                unchecked: *unchecked,
                range: *range,
            }
        }
        ExprKind::SlabRowRev { slab, index, unchecked } => ExprKind::SlabRowRev {
            slab: Box::new(subst_expr_checked_inner(slab, map)?),
            index: Box::new(subst_expr_checked_inner(index, map)?),
            unchecked: *unchecked,
        },
        ExprKind::BinaryRead { kind, buf, offset, unchecked } => ExprKind::BinaryRead {
            kind: *kind,
            buf: Box::new(subst_expr_checked_inner(buf, map)?),
            offset: Box::new(subst_expr_checked_inner(offset, map)?),
            unchecked: *unchecked,
        },
        ExprKind::SimdLoad { kind, buf, index, unchecked } => ExprKind::SimdLoad {
            kind: *kind,
            buf: Box::new(subst_expr_checked_inner(buf, map)?),
            index: Box::new(subst_expr_checked_inner(index, map)?),
            unchecked: *unchecked,
        },
        ExprKind::SimdOp { op, args } => ExprKind::SimdOp {
            op: *op,
            args: args
                .iter()
                .map(|a| subst_expr_checked_inner(a, map))
                .collect::<Option<Vec<_>>>()?,
        },
        ExprKind::ParseF64 {
            buf,
            start,
            end,
            unchecked,
        } => ExprKind::ParseF64 {
            buf: Box::new(subst_expr_checked_inner(buf, map)?),
            start: Box::new(subst_expr_checked_inner(start, map)?),
            end: Box::new(subst_expr_checked_inner(end, map)?),
            unchecked: *unchecked,
        },
        ExprKind::BufFormatWrite {
            kind,
            buf,
            offset,
            value,
            unchecked,
        } => ExprKind::BufFormatWrite {
            kind: *kind,
            buf: Box::new(subst_expr_checked_inner(buf, map)?),
            offset: Box::new(subst_expr_checked_inner(offset, map)?),
            value: Box::new(subst_expr_checked_inner(value, map)?),
            unchecked: *unchecked,
        },
        ExprKind::OpenSlab { struct_id, bytes } => ExprKind::OpenSlab {
            struct_id: *struct_id,
            bytes: Box::new(subst_expr_checked_inner(bytes, map)?),
        },
        ExprKind::NewTypedArray {
            kind,
            len,
            stack_promoted,
        } => ExprKind::NewTypedArray {
            kind: *kind,
            len: Box::new(subst_expr_checked_inner(len, map)?),
            stack_promoted: *stack_promoted,
        },
        ExprKind::FixedArrayLit { fa_id, elems } => {
            let mut out = Vec::with_capacity(elems.len());
            for a in elems {
                out.push(subst_expr_checked_inner(a, map)?);
            }
            ExprKind::FixedArrayLit {
                fa_id: *fa_id,
                elems: out,
            }
        }
        ExprKind::FixedArrayRepeat { fa_id, fill } => ExprKind::FixedArrayRepeat {
            fa_id: *fa_id,
            fill: Box::new(subst_expr_checked_inner(fill, map)?),
        },
        ExprKind::FixedArrayInit { fa_id, iv, body } => ExprKind::FixedArrayInit {
            fa_id: *fa_id,
            iv: *iv,
            body: Box::new(subst_expr_checked_inner(body, map)?),
        },
        ExprKind::FixedArrayWith {
            fa_id,
            base,
            index,
            value,
            unchecked,
        } => ExprKind::FixedArrayWith {
            fa_id: *fa_id,
            base: Box::new(subst_expr_checked_inner(base, map)?),
            index: Box::new(subst_expr_checked_inner(index, map)?),
            value: Box::new(subst_expr_checked_inner(value, map)?),
            unchecked: *unchecked,
        },
        ExprKind::NewValueArray { elem, initial_cap } => ExprKind::NewValueArray {
            elem: *elem,
            initial_cap: Box::new(subst_expr_checked_inner(initial_cap, map)?),
        },
        ExprKind::ValueArrayPush { arr, value } => ExprKind::ValueArrayPush {
            arr: Box::new(subst_expr_checked_inner(arr, map)?),
            value: Box::new(subst_expr_checked_inner(value, map)?),
        },
        ExprKind::ValueArrayPop { arr } => ExprKind::ValueArrayPop {
            arr: Box::new(subst_expr_checked_inner(arr, map)?),
        },
        ExprKind::ValueArrayClear { arr } => ExprKind::ValueArrayClear {
            arr: Box::new(subst_expr_checked_inner(arr, map)?),
        },
        ExprKind::Ternary { cond, then_expr, else_expr } => ExprKind::Ternary {
            cond: Box::new(subst_expr_checked_inner(cond, map)?),
            then_expr: Box::new(subst_expr_checked_inner(then_expr, map)?),
            else_expr: Box::new(subst_expr_checked_inner(else_expr, map)?),
        },
        ExprKind::StrSlice { base, start, end, unchecked } => ExprKind::StrSlice {
            base: Box::new(subst_expr_checked_inner(base, map)?),
            start: Box::new(subst_expr_checked_inner(start, map)?),
            end: Box::new(subst_expr_checked_inner(end, map)?),
            unchecked: *unchecked,
        },
        ExprKind::Subarray { base, start, end, unchecked } => ExprKind::Subarray {
            base: Box::new(subst_expr_checked_inner(base, map)?),
            start: Box::new(subst_expr_checked_inner(start, map)?),
            end: Box::new(subst_expr_checked_inner(end, map)?),
            unchecked: *unchecked,
        },
        ExprKind::RangedCheck { expr, lo, hi, runtime_checked, unchecked } => {
            ExprKind::RangedCheck {
                expr: Box::new(subst_expr_checked_inner(expr, map)?),
                lo: *lo,
                hi: *hi,
                runtime_checked: *runtime_checked,
                unchecked: *unchecked,
            }
        }
        ExprKind::Clamp { val, lo, hi, unchecked } => ExprKind::Clamp {
            val: Box::new(subst_expr_checked_inner(val, map)?),
            lo: Box::new(subst_expr_checked_inner(lo, map)?),
            hi: Box::new(subst_expr_checked_inner(hi, map)?),
            unchecked: *unchecked,
        },
        ExprKind::Old(inner) => ExprKind::Old(Box::new(subst_expr_checked_inner(inner, map)?)),
        ExprKind::Call { callee, args } => ExprKind::Call {
            callee: *callee,
            args: args.iter().map(|a| subst_expr_checked_inner(a, map)).collect::<Option<Vec<_>>>()?,
        },
        ExprKind::Math { op, args } => ExprKind::Math {
            op: *op,
            args: args.iter().map(|a| subst_expr_checked_inner(a, map)).collect::<Option<Vec<_>>>()?,
        },
        ExprKind::StrOp { op, args } => ExprKind::StrOp {
            op: *op,
            args: args.iter().map(|a| subst_expr_checked_inner(a, map)).collect::<Option<Vec<_>>>()?,
        },
        ExprKind::StructLit {
            struct_id,
            fields,
            eval_order,
        } => ExprKind::StructLit {
            struct_id: *struct_id,
            fields: fields
                .iter()
                .map(|a| subst_expr_checked_inner(a, map))
                .collect::<Option<Vec<_>>>()?,
            eval_order: eval_order.clone(),
        },
        ExprKind::UnionLit {
            union_id,
            arm_tag,
            struct_id,
            fields,
            eval_order,
        } => ExprKind::UnionLit {
            union_id: *union_id,
            arm_tag: *arm_tag,
            struct_id: *struct_id,
            fields: fields
                .iter()
                .map(|a| subst_expr_checked_inner(a, map))
                .collect::<Option<Vec<_>>>()?,
            eval_order: eval_order.clone(),
        },
        ExprKind::Wrap64Bin { op, left, right } => ExprKind::Wrap64Bin {
            op: *op,
            left: Box::new(subst_expr_checked_inner(left, map)?),
            right: Box::new(subst_expr_checked_inner(right, map)?),
        },
        ExprKind::Bit64Un { op, arg } => ExprKind::Bit64Un {
            op: *op,
            arg: Box::new(subst_expr_checked_inner(arg, map)?),
        },
        ExprKind::FloatBits { op, args } => ExprKind::FloatBits {
            op: *op,
            args: args.iter().map(|a| subst_expr_checked_inner(a, map)).collect::<Option<Vec<_>>>()?,
        },
        ExprKind::CallParam { .. } | ExprKind::Quantifier { .. } => return None,
    };
    Some(Expr {
        ty: e.ty,
        span: e.span,
        brand: e.brand,
        kind,
    })
}
