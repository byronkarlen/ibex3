//! Tier 1 DBM verification and C11 FFI boundary enforcement for `Ranged<Lo, Hi>` refinement types (v0.8.0).

use std::fmt::Write as _;

use crate::diag::DiagBag;
use crate::ir::*;
use crate::repair_packet::{FnPacketMeta, RepairPacket};
use crate::types::{StructId, Ty};
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, I64_MAX_128, I64_MIN_128,
    MAX_DBM_VARS, U32_MAX_128, U64_MAX_128,
};
use crate::verify_farkas::{LinFactStore, LinIneq, eval_lin_form, prove_farkas};
use crate::verify_summary::FnSummary;
use crate::verify_t1::{FnVarMap, FnVerifier, ObligationStatus};
use crate::verify_t1_eval::{eval_interval, eval_lin_expr, expr_is_domain_limit};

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
            Ty::I64 => d.add_range(v, I64_MIN_128, I64_MAX_128),
            Ty::U64 => d.add_range(v, 0, U64_MAX_128),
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
/// if this function touches ANY `Ranged` obligation (local, return, call arg, `RangedCheck`, or ranged struct/union literal).
pub(crate) fn fail_closed_ranged_on_vmap_overflow(
    module: &Module,
    func: &Function,
    fn_summaries: &mut [FnSummary],
    fi: usize,
    diags: &mut DiagBag,
) {
    fn_summaries[fi].ret_range = None;
    if fn_has_ranged_obligations(module, func, fn_summaries) {
        diags.error(
            "IBX2014",
            func.span,
            format!(
                "Function `{}` exceeds Tier 1 DBM variable budget and cannot statically verify `Ranged` bounds",
                func.name
            ),
            format!("Refinement `Ranged<Lo, Hi>` verification fails closed when a function exceeds the {MAX_DBM_VARS}-variable DBM cap."),
            "Split the function into smaller helper kernels so Tier 1 DBM can verify every `Ranged` obligation.",
        );
    }
}

pub(crate) fn struct_has_ranged_field(module: &Module, sid: StructId) -> bool {
    module
        .types
        .struct_def(sid)
        .fields
        .iter()
        .any(|f| f.range.is_some())
}

pub(crate) fn fn_has_ranged_obligations(
    module: &Module,
    func: &Function,
    summaries: &[FnSummary],
) -> bool {
    fn_has_ranged_impl(module, func, summaries, false)
}

pub(crate) fn fn_has_ranged_or_checked(
    module: &Module,
    func: &Function,
    summaries: &[FnSummary],
) -> bool {
    fn_has_ranged_impl(module, func, summaries, true)
}

fn fn_has_ranged_impl(
    module: &Module,
    func: &Function,
    summaries: &[FnSummary],
    include_runtime_checked: bool,
) -> bool {
    func.ret_range.is_some()
        || func.locals.iter().any(|l| l.range.is_some())
        || stmts_have_ranged_obligations(module, &func.body, summaries, include_runtime_checked)
}

fn stmts_have_ranged_obligations(
    module: &Module,
    stmts: &[Stmt],
    summaries: &[FnSummary],
    include_runtime_checked: bool,
) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { init, .. }
        | Stmt::Assign { value: init, .. }
        | Stmt::ExprStmt { expr: init, .. }
        | Stmt::Contract { cond: init, .. }
        | Stmt::Fail { code: init, .. } => {
            expr_has_ranged_obligations(module, init, summaries, include_runtime_checked)
        }
        Stmt::Print { args, .. } => args
            .iter()
            .any(|a| expr_has_ranged_obligations(module, a, summaries, include_runtime_checked)),
        Stmt::IndexAssign { buf, index, value, .. } => {
            expr_has_ranged_obligations(module, buf, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, index, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, value, summaries, include_runtime_checked)
        }
        Stmt::BinaryWrite { buf, offset, value, .. }
        | Stmt::SimdStore { buf, index: offset, value, .. }
        | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
            expr_has_ranged_obligations(module, buf, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, offset, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, value, summaries, include_runtime_checked)
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_has_ranged_obligations(module, cond, summaries, include_runtime_checked)
                || stmts_have_ranged_obligations(module, then_body, summaries, include_runtime_checked)
                || stmts_have_ranged_obligations(module, else_body, summaries, include_runtime_checked)
        }
        Stmt::While { cond, body, .. } => {
            expr_has_ranged_obligations(module, cond, summaries, include_runtime_checked)
                || stmts_have_ranged_obligations(module, body, summaries, include_runtime_checked)
        }
        Stmt::ForCounted(cf) => {
            expr_has_ranged_obligations(module, &cf.init, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, &cf.limit, summaries, include_runtime_checked)
                || stmts_have_ranged_obligations(module, &cf.body, summaries, include_runtime_checked)
        }
        Stmt::SwitchUnion { arms, default_body, .. } => {
            arms.iter()
                .any(|a| stmts_have_ranged_obligations(module, &a.body, summaries, include_runtime_checked))
                || stmts_have_ranged_obligations(module, default_body, summaries, include_runtime_checked)
        }
        Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
            expr_has_ranged_obligations(module, scrutinee, summaries, include_runtime_checked)
                || arms
                    .iter()
                    .any(|(_, b)| stmts_have_ranged_obligations(module, b, summaries, include_runtime_checked))
                || stmts_have_ranged_obligations(module, default_body, summaries, include_runtime_checked)
        }
        Stmt::Return { value: Some(v), .. } => {
            expr_has_ranged_obligations(module, v, summaries, include_runtime_checked)
        }
        Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => false,
    })
}

fn expr_has_ranged_obligations(
    module: &Module,
    e: &Expr,
    summaries: &[FnSummary],
    include_runtime_checked: bool,
) -> bool {
    match &e.kind {
        ExprKind::RangedCheck {
            expr,
            runtime_checked,
            ..
        } => {
            !*runtime_checked
                || include_runtime_checked
                || expr_has_ranged_obligations(module, expr, summaries, include_runtime_checked)
        }
        ExprKind::StructLit {
            struct_id, fields, ..
        }
        | ExprKind::UnionLit {
            struct_id, fields, ..
        } => {
            struct_has_ranged_field(module, *struct_id)
                || fields
                    .iter()
                    .any(|a| expr_has_ranged_obligations(module, a, summaries, include_runtime_checked))
        }
        ExprKind::Call { callee, args } => {
            summaries
                .get(callee.0 as usize)
                .is_some_and(|s| s.param_ranges.iter().any(Option::is_some))
                || args
                    .iter()
                    .any(|a| expr_has_ranged_obligations(module, a, summaries, include_runtime_checked))
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            expr_has_ranged_obligations(module, left, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, right, summaries, include_runtime_checked)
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
        | ExprKind::Old(arg) => {
            expr_has_ranged_obligations(module, arg, summaries, include_runtime_checked)
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            include_runtime_checked
                || expr_has_ranged_obligations(module, val, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, lo, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, hi, summaries, include_runtime_checked)
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            expr_has_ranged_obligations(module, cond, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, then_expr, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, else_expr, summaries, include_runtime_checked)
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray { base, start, end, .. }
        | ExprKind::BufFormatWrite { buf: base, offset: start, value: end, .. }
        | ExprKind::ParseF64 { buf: base, start, end, .. }
        | ExprKind::FixedArrayWith { base, index: start, value: end, .. } => {
            expr_has_ranged_obligations(module, base, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, start, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, end, summaries, include_runtime_checked)
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_has_ranged_obligations(module, lo, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, hi, summaries, include_runtime_checked)
                || expr_has_ranged_obligations(module, body, summaries, include_runtime_checked)
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::CallParam { args, .. } => args
            .iter()
            .any(|a| expr_has_ranged_obligations(module, a, summaries, include_runtime_checked)),
        _ => false,
    }
}

/// Verify all top-level `module.globals` initializers against `GlobalDecl.range`,
/// nested `ExprKind::RangedCheck`, `ExprKind::Clamp`, and ranged `StructLit`/`UnionLit` fields.
pub(crate) fn verify_globals_ranged(
    module: &mut Module,
    sealed_const_tables: &std::collections::BTreeSet<GlobalId>,
    fn_summaries: &mut [FnSummary],
    diags: &mut DiagBag,
) {
    if module.globals.is_empty() {
        return;
    }
    let mut sfr = std::collections::BTreeMap::new();
    for s in &module.types.structs {
        for (fi, fld) in s.fields.iter().enumerate() {
            if let Some(r) = fld.range {
                sfr.insert((s.id, fi), r);
            }
        }
    }
    let mut vmap = FnVarMap {
        local_var: Default::default(),
        len_var: Default::default(),
        old_local_var: Default::default(),
        for_lim_var: Default::default(),
        struct_field_var: Default::default(),
        union_tag_var: Default::default(),
        union_field_var: Default::default(),
        struct_field_ranges: sfr,
        global_ranges: Default::default(),
        global_va_len_vars: Vec::new(),
        param_va_len_vars: Vec::new(),
        local_struct_id: Default::default(),
        result_var: None,
        result_field_vars: Default::default(),
        elem_ranges: Default::default(),
        global_elem_ranges: crate::verify_t1_vars::compute_sealed_global_elem_ranges(
            module,
            sealed_const_tables,
        ),
        names: vec!["0".to_owned()],
        thresholds: Vec::new(),
    };
    let state = Dbm::top(1);
    let facts = LinFactStore::default();
    let types = &module.types;
    for g in &mut module.globals {
        crate::verify_v010::taint_callees_in_expr(&g.init, fn_summaries);
        verify_global_expr_ranged(types, &g.name, &mut g.init, &state, &facts, &vmap, fn_summaries, diags);
        if let Some((lo, hi)) = g.range
            && !matches!(g.init.kind, ExprKind::RangedCheck { lo: rlo, hi: rhi, .. } if rlo == lo && rhi == hi)
            && !prove_expr_in_range(&g.init, (lo, hi), &state, &facts, &vmap, fn_summaries)
        {
            diags.error(
                "IBX2014",
                g.span,
                format!("Cannot prove global `{}` satisfies `Ranged<{lo}, {hi}>`", g.name),
                "Top-level `Ranged<Lo, Hi>` globals must be statically proved within bounds.",
                format!("Ensure the initializer of `{}` lies within `[{lo}, {hi}]`.", g.name),
            );
        }
        if g.is_const
            && let Some(r) = g.range
        {
            vmap.global_ranges.insert(g.id, r);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_global_expr_ranged(
    types: &crate::types::TypeArena,
    gname: &str,
    e: &mut Expr,
    state: &Dbm,
    facts: &LinFactStore,
    vmap: &FnVarMap,
    fn_summaries: &[FnSummary],
    diags: &mut DiagBag,
) {
    let span = e.span;
    match &mut e.kind {
        ExprKind::RangedCheck {
            expr,
            lo,
            hi,
            runtime_checked,
            unchecked,
        } => {
            verify_global_expr_ranged(types, gname, expr, state, facts, vmap, fn_summaries, diags);
            let proved = prove_expr_in_range(expr, (*lo, *hi), state, facts, vmap, fn_summaries);
            if *runtime_checked {
                if proved {
                    *unchecked = true;
                }
            } else if !proved {
                diags.error(
                    "IBX2014",
                    span,
                    format!("Cannot prove branded initializer of global `{gname}` satisfies `Ranged<{lo}, {hi}>`"),
                    "Refinement bounds on `brand<Target>(x)` are verified statically at global initialization.",
                    format!("Ensure the argument lies within `[{lo}, {hi}]`."),
                );
            }
        }
        ExprKind::Clamp {
            val,
            lo,
            hi,
            unchecked,
        } => {
            verify_global_expr_ranged(types, gname, val, state, facts, vmap, fn_summaries, diags);
            verify_global_expr_ranged(types, gname, lo, state, facts, vmap, fn_summaries, diags);
            verify_global_expr_ranged(types, gname, hi, state, facts, vmap, fn_summaries, diags);
            if crate::verify_v010::prove_clamp_bounds_ordered(lo, hi, state, facts, vmap) {
                *unchecked = true;
            }
        }
        ExprKind::StructLit {
            struct_id, fields, ..
        }
        | ExprKind::UnionLit {
            struct_id, fields, ..
        } => {
            let sdef = types.struct_def(*struct_id);
            for (fi, fe) in fields.iter_mut().enumerate() {
                verify_global_expr_ranged(types, gname, fe, state, facts, vmap, fn_summaries, diags);
                if let Some((lo, hi)) = sdef.fields.get(fi).and_then(|f| f.range)
                    && !prove_expr_in_range(fe, (lo, hi), state, facts, vmap, fn_summaries)
                {
                    let fname = &sdef.fields[fi].name;
                    diags.error(
                        "IBX2014",
                        fe.span,
                        format!("Cannot prove field `{}.{fname}` in global `{gname}` satisfies `Ranged<{lo}, {hi}>`", sdef.name),
                        "Every `Ranged` struct field must be statically proved within bounds.",
                        format!("Ensure `{fname}` lies within `[{lo}, {hi}]`."),
                    );
                }
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            verify_global_expr_ranged(types, gname, left, state, facts, vmap, fn_summaries, diags);
            verify_global_expr_ranged(types, gname, right, state, facts, vmap, fn_summaries, diags);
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
        | ExprKind::Old(arg) => {
            verify_global_expr_ranged(types, gname, arg, state, facts, vmap, fn_summaries, diags);
        }
        ExprKind::FixedArrayWith {
            base, index, value, ..
        } => {
            verify_global_expr_ranged(types, gname, base, state, facts, vmap, fn_summaries, diags);
            verify_global_expr_ranged(types, gname, index, state, facts, vmap, fn_summaries, diags);
            verify_global_expr_ranged(types, gname, value, state, facts, vmap, fn_summaries, diags);
        }
        ExprKind::FixedArrayLit { elems, .. } => {
            for a in elems.iter_mut() {
                verify_global_expr_ranged(types, gname, a, state, facts, vmap, fn_summaries, diags);
            }
        }
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
        | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Quantifier { lo: cond, hi: then_expr, body: else_expr, .. } => {
            verify_global_expr_ranged(types, gname, cond, state, facts, vmap, fn_summaries, diags);
            verify_global_expr_ranged(types, gname, then_expr, state, facts, vmap, fn_summaries, diags);
            verify_global_expr_ranged(types, gname, else_expr, state, facts, vmap, fn_summaries, diags);
        }
        ExprKind::Call { callee, args } => {
            for a in args.iter_mut() {
                verify_global_expr_ranged(types, gname, a, state, facts, vmap, fn_summaries, diags);
            }
            if let Some(sum) = fn_summaries.get(callee.0 as usize) {
                for (idx, range_opt) in sum.param_ranges.iter().enumerate() {
                    if let Some((lo, hi)) = *range_opt
                        && let Some(arg) = args.get(idx)
                        && !prove_expr_in_range(arg, (lo, hi), state, facts, vmap, fn_summaries)
                    {
                        diags.error(
                            "IBX2014",
                            arg.span,
                            format!(
                                "Cannot prove argument {} of `{}` in global `{gname}` satisfies `Ranged<{lo}, {hi}>`",
                                idx + 1,
                                sum.fn_name
                            ),
                            "Refinement bounds on callee parameters are verified statically in global initializers.",
                            format!("Ensure the argument lies within `[{lo}, {hi}]`."),
                        );
                    }
                }
            }
        }
        ExprKind::Bit64Un { arg, .. } => {
            verify_global_expr_ranged(types, gname, arg, state, facts, vmap, fn_summaries, diags);
        }
        ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args.iter_mut() {
                verify_global_expr_ranged(types, gname, a, state, facts, vmap, fn_summaries, diags);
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

/// Check any `ExprKind::RangedCheck` nodes embedded inside contract expressions (`assert`/`ensures`/`requires`/`invariant`).
pub(crate) fn check_ranged_in_contract(v: &mut FnVerifier<'_>, e: &Expr, state: &Dbm) {
    if !v.discharge || state.is_bottom() {
        return;
    }
    match &e.kind {
        ExprKind::RangedCheck {
            expr,
            lo,
            hi,
            runtime_checked,
            ..
        } => {
            check_ranged_in_contract(v, expr, state);
            if !*runtime_checked {
                check_ranged_expr(v, "ranged-brand", "branded value", expr, (*lo, *hi), e.span, state);
            }
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            check_ranged_in_contract(v, val, state);
            check_ranged_in_contract(v, lo, state);
            check_ranged_in_contract(v, hi, state);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            check_ranged_in_contract(v, left, state);
            check_ranged_in_contract(v, right, state);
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
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg) => check_ranged_in_contract(v, arg, state),
        ExprKind::FixedArrayLit { elems, .. } => {
            for a in elems {
                check_ranged_in_contract(v, a, state);
            }
        }
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
        | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
        | ExprKind::FixedArrayWith { base: cond, index: then_expr, value: else_expr, .. } => {
            check_ranged_in_contract(v, cond, state);
            check_ranged_in_contract(v, then_expr, state);
            check_ranged_in_contract(v, else_expr, state);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            check_ranged_in_contract(v, lo, state);
            check_ranged_in_contract(v, hi, state);
            check_ranged_in_contract(v, body, state);
        }
        ExprKind::Call { callee, args } => {
            for a in args {
                check_ranged_in_contract(v, a, state);
            }
            check_ranged_call_args(v, callee.0 as usize, args, state);
            if let Some(s) = v.fn_summaries.get_mut(callee.0 as usize) {
                s.call_count += 1;
                s.all_callers_proved_requires = false;
                s.all_callers_proved_requires_boundary = false;
            }
        }
        ExprKind::StructLit {
            struct_id, fields, ..
        }
        | ExprKind::UnionLit {
            struct_id, fields, ..
        } => {
            for a in fields {
                check_ranged_in_contract(v, a, state);
            }
            check_ranged_struct_fields(v, *struct_id, fields, state);
        }
        ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                check_ranged_in_contract(v, a, state);
            }
        }
        ExprKind::LitI64(_) | ExprKind::LitU64(_) => {}
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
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

/// Sound fixed-point Houdini strengthening for `Ranged<Lo, Hi>` locals after loop widening
/// (LLP 0020.006 §2.1.4): returns `Some(cand)` ONLY if elimination reaches a fixed point
/// (`!dropped`) AND passes an explicit independent witness check `entry <= cand && step(cand) <= cand`.
pub(crate) fn strengthen_ranged_locals<F>(
    entry: &Dbm,
    safe_inv: &Dbm,
    local_ranges: &[Option<(i128, i128)>],
    vmap: &FnVarMap,
    step_fn: &mut F,
) -> Option<Dbm>
where
    F: FnMut(&Dbm) -> Dbm,
{
    if entry.is_bottom() || safe_inv.is_bottom() {
        return None;
    }
    let mut cands: Vec<(usize, i128, i128)> = Vec::new();
    for (idx, r_opt) in local_ranges.iter().enumerate() {
        let Some((lo, hi)) = *r_opt else {
            continue;
        };
        let Some(&dv) = vmap.local_var.get(&LocalId(idx as u32)) else {
            continue;
        };
        let (elo, ehi) = entry.bounds(dv);
        if elo.is_some_and(|l| l >= lo) && ehi.is_some_and(|h| h <= hi) {
            cands.push((dv, lo, hi));
        }
    }
    cands.truncate(32);
    if cands.is_empty() {
        return None;
    }
    let mut active = vec![true; cands.len()];
    let max_rounds = cands.len() + 1;
    let mut converged = false;
    for _ in 0..max_rounds {
        let mut cand = safe_inv.clone();
        for (i, &(dv, lo, hi)) in cands.iter().enumerate() {
            if active[i] {
                cand.add_range(dv, lo, hi);
            }
        }
        if cand.is_bottom() {
            return None;
        }
        let post = step_fn(&cand);
        if post.is_bottom() {
            converged = true;
            break;
        }
        let mut dropped = false;
        for (i, &(dv, lo, hi)) in cands.iter().enumerate() {
            if !active[i] {
                continue;
            }
            let (plo, phi) = post.bounds(dv);
            if !plo.is_some_and(|l| l >= lo) || !phi.is_some_and(|h| h <= hi) {
                active[i] = false;
                dropped = true;
            }
        }
        if !dropped {
            converged = true;
            break;
        }
    }
    if !converged || !active.iter().any(|&a| a) {
        return None;
    }
    let mut cand = safe_inv.clone();
    for (i, &(dv, lo, hi)) in cands.iter().enumerate() {
        if active[i] {
            cand.add_range(dv, lo, hi);
        }
    }
    cand.close_canonical();
    if cand.is_bottom() || !entry.le(&cand) {
        return None;
    }
    let verify_post = step_fn(&cand);
    if !verify_post.is_bottom() && !verify_post.le(&cand) {
        return None;
    }
    Some(cand)
}

/// Soundness pass (LLP 0020.006 §2.1.1): when a function retains `unchecked_depends_on_requires`
/// (meaning its `requires(...)` are erasable under default `ContractMode::Erase`), verify all
/// `Ranged` obligations from `entry` WITHOUT assuming `requires(...)` so erasable contracts
/// can never launder forged `Ranged` values into structs, callees, or FFI returns.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_ranged_without_requires(
    module: &Module,
    func: &Function,
    vmap: &FnVarMap,
    global_const_lens: &[Option<i128>],
    struct_field_ranges: &[(StructId, usize, String, (i128, i128))],
    fn_summaries: &[FnSummary],
    packet_meta: Option<&FnPacketMeta<'_>>,
    repair_packets: &mut Vec<RepairPacket>,
    diags: &mut DiagBag,
) -> Vec<Stmt> {
    let mut sum_clone = fn_summaries.to_vec();
    for (idx, s) in sum_clone.iter_mut().enumerate() {
        if module
            .functions
            .get(idx)
            .is_some_and(|f| f.unchecked_depends_on_requires)
        {
            s.ret_bounds = None;
            s.ret_range = None;
            s.ret_rel_params.clear();
            s.ret_rel_lens.clear();
            s.ret_field_bounds.clear();
            s.ret_field_rel_params.clear();
            s.ret_field_rel_lens.clear();
        }
    }
    let entry_no_req = build_entry_dbm(module, func, vmap, global_const_lens);
    let local_ranges: Vec<Option<(i128, i128)>> = func.locals.iter().map(|l| l.range).collect();
    let local_names: Vec<String> = func.locals.iter().map(|l| l.name.clone()).collect();
    let mut body_clone = func.body.clone();
    crate::verify_v010::reset_runtime_unchecked_stmts(&mut body_clone);
    let mut dummy_obs = Vec::new();
    let mut dummy_wit = Vec::new();
    let mut dummy_lf = Vec::new();
    let mut dummy_fc = Vec::new();
    let mut dummy_unp = false;
    let mut verifier = FnVerifier {
        fn_name: &func.name,
        ret_ty: func.ret_ty,
        ret_range: func.ret_range,
        local_ranges: &local_ranges,
        local_names: &local_names,
        struct_field_ranges,
        vmap,
        diags,
        obligations: &mut dummy_obs,
        loop_witnesses: &mut dummy_wit,
        repair_packets,
        line_facts: &mut dummy_lf,
        farkas_certs: &mut dummy_fc,
        facts: LinFactStore::default(),
        recorded_lines: std::collections::BTreeSet::new(),
        fn_summaries: &mut sum_clone,
        unproved_while: &mut dummy_unp,
        ob_seq: 0,
        discharge: true,
        houdini_hints: Vec::new(),
        packet_meta,
        cur_stmt_span: func.span,
        cur_stmt_in_block: true,
        in_loop: false,
        loop_body_open_brace_end: None,
        caller_depends_on_requires: false,
        has_opaque_branch: false,
    };
    let out = verifier.exec_stmts(&mut body_clone, entry_no_req);
    let ensures_list: Vec<Expr> = func
        .body
        .iter()
        .take_while(|s| {
            matches!(
                s,
                Stmt::Contract {
                    kind: ContractKind::Requires | ContractKind::Ensures,
                    ..
                }
            )
        })
        .filter_map(|s| match s {
            Stmt::Contract {
                kind: ContractKind::Ensures,
                cond,
                ..
            } => Some(cond.clone()),
            _ => None,
        })
        .collect();
    if !ensures_list.is_empty() {
        let mut exits = out.returns;
        if !out.normal.is_bottom() {
            exits.push((out.normal, None, None));
        }
        let saved_facts = std::mem::take(&mut verifier.facts);
        for e_cond in &ensures_list {
            for (ret_dbm, ret_lin, ret_iv) in &exits {
                let mut bound = ret_dbm.clone();
                if let Some(rv) = verifier.vmap.result_var {
                    if let Some(lv) = *ret_lin {
                        if lv.var == 0 {
                            bound.assign_const(rv, lv.off);
                        } else {
                            bound.assign_var_plus_const(rv, lv.var, lv.off);
                        }
                    } else if let Some((lo, hi)) = *ret_iv {
                        bound.assign_interval(rv, Some(lo), Some(hi));
                    }
                }
                verifier.facts = LinFactStore::default();
                check_ranged_in_contract(&mut verifier, e_cond, &bound);
            }
        }
        verifier.facts = saved_facts;
    }
    body_clone
}

/// Prove `lo <= local <= hi` using post-assign DBM/Farkas OR pre-assign `rhs` range proof.
/// On failure, emits `IBX2014` + `RepairPacket` v2 anchored on `rhs` under `pre_state` so
/// `add_guard` checks the RHS value before declaration/mutation (`LLP 0020.006 §4.1`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_ranged_local_with_rhs(
    v: &mut FnVerifier<'_>,
    local: LocalId,
    local_name: &str,
    rhs: &Expr,
    range: (i128, i128),
    span: u32,
    pre_state: &Dbm,
    pre_facts: &LinFactStore,
    post_state: &Dbm,
) {
    if !v.discharge || post_state.is_bottom() {
        return;
    }
    let (lo, hi) = range;
    let proved_post = v.vmap.local_var.get(&local).is_some_and(|&dv| {
        let (blo, bhi) = post_state.bounds(dv);
        let lo_ok = blo.is_some_and(|l| l >= lo)
            || prove_farkas(&v.facts, post_state, &LinIneq::from_terms([(dv, -1)], -lo)).is_some();
        let hi_ok = bhi.is_some_and(|h| h <= hi)
            || prove_farkas(&v.facts, post_state, &LinIneq::from_terms([(dv, 1)], hi)).is_some();
        lo_ok && hi_ok
    });
    let proved = proved_post
        || prove_expr_in_range(rhs, range, pre_state, pre_facts, v.vmap, v.fn_summaries);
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
        emit_ranged_error_expr_with_facts(
            v,
            "ranged",
            &format!("`{local_name}`"),
            rhs,
            range,
            span,
            pre_state,
            pre_facts,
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
    if let ExprKind::Call { callee, args } = &e.kind
        && let Some(sum) = fn_summaries.get(callee.0 as usize)
        && (sum.requires_clauses.is_empty()
            || crate::verify_summary::check_call_requires(state, sum, args, vmap)
                .iter()
                .all(|(ok, _)| *ok))
    {
        for bound in [sum.ret_bounds, sum.ret_range].into_iter().flatten() {
            iv = match iv {
                Some((a, b)) => {
                    let lo = a.max(bound.0);
                    let hi = b.min(bound.1);
                    (lo <= hi).then_some((lo, hi))
                }
                None => Some(bound),
            };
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
            || form
                .checked_scale(-1)
                .and_then(|neg| {
                    let rhs = form.constant.checked_sub(lo)?;
                    prove_farkas(facts, state, &LinIneq::from_terms(neg.coeffs, rhs))
                })
                .is_some();
        let hi_ok = iv.is_some_and(|(_, h)| h <= hi)
            || hi
                .checked_sub(form.constant)
                .and_then(|rhs| prove_farkas(facts, state, &LinIneq::from_terms(form.coeffs, rhs)))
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
        emit_ranged_error_expr(v, kind, what, expr, range, span, state);
    }
}

/// Build a real negated-constraint DBM (`state ∧ expr < lo` or `state ∧ expr > hi`) or
/// verified multi-variable linear violation vertex (`LLP 0020.006 §4.2`).
fn build_ranged_counter(
    expr: &Expr,
    range: (i128, i128),
    state: &Dbm,
    facts: &LinFactStore,
    vmap: &FnVarMap,
) -> (Option<Dbm>, Option<Vec<i128>>, bool, bool) {
    let (lo, hi) = range;
    if let Some(lv) = eval_lin_expr(expr, state, vmap) {
        let mut below = state.clone();
        let lo_fails = if lv.var == 0 {
            lv.off < lo
        } else {
            below.add_upper(lv.var, lo - 1 - lv.off);
            !below.is_bottom()
        };
        let mut above = state.clone();
        let hi_fails = if lv.var == 0 {
            lv.off > hi
        } else {
            above.add_lower(lv.var, hi + 1 - lv.off);
            !above.is_bottom()
        };
        let cdbm = if lo_fails && lv.var != 0 {
            Some(below)
        } else if hi_fails && lv.var != 0 {
            Some(above)
        } else if lo_fails || hi_fails {
            Some(state.clone())
        } else {
            None
        };
        return (cdbm, None, lo_fails, hi_fails);
    }
    let iv = eval_interval(expr, state, vmap);
    let lo_fails = !matches!(iv, Some((l, _)) if l >= lo);
    let hi_fails = !matches!(iv, Some((_, h)) if h <= hi);
    if let Some(form) = eval_lin_form(expr, facts, state, vmap)
        && let Some(vals) = state.extract_vertex()
    {
        let mut eval = Some(form.constant);
        for (&dv, &c) in &form.coeffs {
            eval = eval.and_then(|acc| {
                vals.get(dv)
                    .and_then(|&xv| c.checked_mul(xv))
                    .and_then(|p| acc.checked_add(p))
            });
        }
        if let Some(val) = eval
            && (val < lo || val > hi)
        {
            return (None, Some(vals), lo_fails, hi_fails);
        }
    }
    (None, None, lo_fails, hi_fails)
}

fn emit_ranged_error_expr(
    v: &mut FnVerifier<'_>,
    kind: &'static str,
    what: &str,
    expr: &Expr,
    range: (i128, i128),
    span: u32,
    state: &Dbm,
) {
    let facts = v.facts.clone();
    emit_ranged_error_expr_with_facts(v, kind, what, expr, range, span, state, &facts);
}

#[allow(clippy::too_many_arguments)]
fn emit_ranged_error_expr_with_facts(
    v: &mut FnVerifier<'_>,
    kind: &'static str,
    what: &str,
    expr: &Expr,
    range: (i128, i128),
    span: u32,
    state: &Dbm,
    facts: &LinFactStore,
) {
    let (lo, hi) = range;
    let expr_s = v.pretty_expr(expr, true);
    let (cdbm, override_v, lo_fails, hi_fails) =
        build_ranged_counter(expr, range, state, facts, v.vmap);
    let fmt_bound = |b: i128| match expr.ty {
        Ty::U32 => format!("u32({b})"),
        Ty::I53 => format!("i53({b})"),
        _ => b.to_string(),
    };
    let (lo_s, hi_s) = (fmt_bound(lo), fmt_bound(hi));
    let bridge = match (lo_fails, hi_fails) {
        (true, false) => format!("{expr_s} >= {lo_s}"),
        (false, true) => format!("{expr_s} <= {hi_s}"),
        _ => format!("{expr_s} >= {lo_s} && {expr_s} <= {hi_s}"),
    };
    let msg = format!("Cannot prove {what} satisfies `Ranged<{lo}, {hi}>`");
    let (line, col) = v.diags.line_col(span);
    v.diags.error(
        "IBX2014",
        span,
        msg.clone(),
        "Refinement type `Ranged<Lo, Hi>` requires static Tier 1 proof at every narrowing assignment, call argument, and return.",
        format!(
            "Guard with `if (!({bridge})) ...`, clamp with `clamp(...)`, or use `checkedBrand<...>(...)`."
        ),
    );
    v.push_repair_packet(
        kind,
        line,
        col,
        &msg,
        &bridge,
        state,
        cdbm.as_ref(),
        override_v.as_deref(),
        Some(crate::repair_cti::GoalCheck::Ranged { expr, lo, hi }),
        expr_is_domain_limit(expr),
        bridge.clone(),
        true,
    );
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
