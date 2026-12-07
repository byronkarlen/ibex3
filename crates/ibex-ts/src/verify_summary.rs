//! Bottom-up acyclic modular call summaries, `BinaryRead`/`BinaryWrite` DBM discharge,
//! program-constant widening thresholds, and `@ibx:require(trap-atomic)` verification (v0.5.2).

use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagBag;
use crate::ir::*;
use crate::types::{ParamMode, Ty};
use crate::verify_dbm::{Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128};
use crate::verify_t1::{FnVarMap, LinVal, sim_step_stmt, sim_step_stmts};
use crate::verify_t1_eval::{
    eval_i53_bin_range, eval_interval, eval_lin_expr, is_cond_proved, refine_cond,
};

/// Verified relational summary of one function over its parameters, buffer lengths, and return value.
#[derive(Clone, Debug, Default)]
pub struct FnSummary {
    pub fn_name: String,
    pub formal_params: Vec<LocalId>,
    /// Leading `requires(...)` clauses that callers must discharge.
    pub requires_clauses: Vec<(Expr, Option<String>)>,
    /// Declared `Ranged<Lo, Hi>` refinement bounds per formal parameter.
    pub param_ranges: Vec<Option<(i128, i128)>>,
    /// Declared `Ranged<Lo, Hi>` refinement bounds on return value.
    pub ret_range: Option<(i128, i128)>,
    /// Proved scalar return interval `(lo, hi)`.
    pub ret_bounds: Option<(i128, i128)>,
    /// Proved relational return bounds `(param_idx, lo_off, hi_off)` meaning
    /// `param + lo_off <= result <= param + hi_off`.
    pub ret_rel_params: Vec<(usize, i128, i128)>,
    /// Proved relational return bounds against buffer parameter lengths:
    /// `param_buf.length + lo_off <= result <= param_buf.length + hi_off`.
    pub ret_rel_lens: Vec<(usize, i128, i128)>,
    /// Inferred range-precise write footprint summaries (e.g. `writes(out, 0..n)`).
    pub written_ranges: Vec<String>,
    /// Number of call sites observed for this callee.
    pub call_count: usize,
    /// `true` iff every observed call site in the module statically proved every `requires` clause.
    pub all_callers_proved_requires: bool,
}

/// Compute a bottom-up topological order (callees before callers) over `module.functions`.
/// Cyclic/recursive functions are appended deterministically so summaries remain sound.
pub(crate) fn topo_order_functions(module: &Module) -> Vec<usize> {
    let nf = module.functions.len();
    let mut deps: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        collect_direct_callees_stmts(&f.body, &mut deps[i]);
        deps[i].remove(&i);
    }
    let mut visited = vec![0u8; nf]; // 0 = unvisited, 1 = visiting, 2 = done
    let mut order = Vec::with_capacity(nf);
    fn dfs(u: usize, deps: &[BTreeSet<usize>], visited: &mut [u8], order: &mut Vec<usize>) {
        visited[u] = 1;
        for &v in &deps[u] {
            if visited[v] == 0 {
                dfs(v, deps, visited, order);
            }
        }
        visited[u] = 2;
        order.push(u);
    }
    for i in 0..nf {
        if visited[i] == 0 {
            dfs(i, &deps, &mut visited, &mut order);
        }
    }
    order
}

fn collect_direct_callees_stmts(stmts: &[Stmt], out: &mut BTreeSet<usize>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => collect_direct_callees_expr(init, out),
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                collect_direct_callees_expr(buf, out);
                collect_direct_callees_expr(index, out);
                collect_direct_callees_expr(value, out);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                collect_direct_callees_expr(buf, out);
                collect_direct_callees_expr(offset, out);
                collect_direct_callees_expr(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_direct_callees_expr(cond, out);
                collect_direct_callees_stmts(then_body, out);
                collect_direct_callees_stmts(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_direct_callees_expr(cond, out);
                collect_direct_callees_stmts(body, out);
            }
            Stmt::ForCounted(cf) => {
                collect_direct_callees_expr(&cf.init, out);
                collect_direct_callees_expr(&cf.limit, out);
                collect_direct_callees_stmts(&cf.body, out);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_direct_callees_stmts(&a.body, out);
                }
                collect_direct_callees_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                collect_direct_callees_expr(scrutinee, out);
                for (_, b) in arms {
                    collect_direct_callees_stmts(b, out);
                }
                collect_direct_callees_stmts(default_body, out);
            }
            Stmt::Return { value: Some(v), .. } => collect_direct_callees_expr(v, out),
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_direct_callees_expr(a, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_direct_callees_expr(e: &Expr, out: &mut BTreeSet<usize>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            out.insert(callee.0 as usize);
            for a in args {
                collect_direct_callees_expr(a, out);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::SlabAtField {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => {
            collect_direct_callees_expr(left, out);
            collect_direct_callees_expr(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        }
        | ExprKind::RangedCheck { expr: arg, .. } => collect_direct_callees_expr(arg, out),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_direct_callees_expr(cond, out);
            collect_direct_callees_expr(then_expr, out);
            collect_direct_callees_expr(else_expr, out);
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            collect_direct_callees_expr(base, out);
            collect_direct_callees_expr(start, out);
            collect_direct_callees_expr(end, out);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                collect_direct_callees_expr(a, out);
            }
        }
        _ => {}
    }
}

pub(crate) type ExitReturnState = (Dbm, Option<LinVal>, Option<(i128, i128)>);

/// Project all reachable return states of `func` into a reusable relational `FnSummary`.
pub(crate) fn extract_fn_summary(
    func: &Function,
    exits: &[ExitReturnState],
    vmap: &FnVarMap,
    requires_clauses: Vec<(Expr, Option<String>)>,
    written_ranges: Vec<String>,
) -> FnSummary {
    let param_ranges = func
        .params
        .iter()
        .map(|&pid| func.locals[pid.0 as usize].range)
        .collect();
    let mut sum = FnSummary {
        fn_name: func.name.clone(),
        formal_params: func.params.clone(),
        requires_clauses,
        param_ranges,
        ret_range: func.ret_range,
        ret_bounds: None,
        ret_rel_params: Vec::new(),
        ret_rel_lens: Vec::new(),
        written_ranges,
        call_count: 0,
        all_callers_proved_requires: true,
    };
    if !func.ret_ty.is_int() || exits.is_empty() {
        return sum;
    }

    // 1. Scalar interval join across all return paths.
    let mut acc_lo: Option<i128> = None;
    let mut acc_hi: Option<i128> = None;
    let mut all_have_iv = true;
    for (dbm, lin, iv) in exits {
        if dbm.is_bottom() {
            continue;
        }
        let path_iv = iv.or_else(|| {
            lin.and_then(|lv| {
                let (l, h) = dbm.bounds(lv.var);
                Some((l? + lv.off, h? + lv.off))
            })
        });
        if let Some((l, h)) = path_iv {
            acc_lo = Some(acc_lo.map_or(l, |cur| cur.min(l)));
            acc_hi = Some(acc_hi.map_or(h, |cur| cur.max(h)));
        } else {
            all_have_iv = false;
            break;
        }
    }
    if all_have_iv
        && let (Some(lo), Some(hi)) = (acc_lo, acc_hi)
    {
        sum.ret_bounds = Some((lo, hi));
    }
    if let Some((rlo, rhi)) = func.ret_range {
        sum.ret_bounds = Some(match sum.ret_bounds {
            Some((lo, hi)) => (lo.max(rlo), hi.min(rhi)),
            None => (rlo, rhi),
        });
    }

    // 2. Relational bounds against each integer parameter (via `old(p)` if mutated, else `p`)
    //    and each buffer parameter's length!
    let mut assigned = BTreeSet::new();
    crate::verify_t1_eval::collect_assigned_locals(&func.body, &mut assigned);
    for (pi, &pid) in func.params.iter().enumerate() {
        let decl = &func.locals[pid.0 as usize];
        if decl.ty.is_int() {
            let pv = if assigned.contains(&pid) {
                vmap.old_local_var.get(&pid).copied()
            } else {
                vmap.local_var.get(&pid).copied()
            };
            if let Some(pvar) = pv
                && let Some((lo_off, hi_off)) = join_ret_minus_var(exits, pvar)
            {
                sum.ret_rel_params.push((pi, lo_off, hi_off));
            }
        } else if decl.ty.is_buffer()
            && !assigned.contains(&pid)
            && let Some(&lvar) = vmap.len_var.get(&BufRef::Local(pid))
            && let Some((lo_off, hi_off)) = join_ret_minus_var(exits, lvar)
        {
            sum.ret_rel_lens.push((pi, lo_off, hi_off));
        }
    }

    sum
}

/// Join `lo_off <= (ret - target_var) <= hi_off` across all non-bottom return paths.
fn join_ret_minus_var(exits: &[ExitReturnState], target_var: usize) -> Option<(i128, i128)> {
    let mut min_lo: Option<i128> = None;
    let mut max_hi: Option<i128> = None;
    let mut seen = false;
    for (dbm, lin, _) in exits {
        if dbm.is_bottom() {
            continue;
        }
        let lv = (*lin)?;
        // `ret - target = (lv.var - target) + lv.off`
        let hi = dbm.diff_upper(lv.var, target_var)?.checked_add(lv.off)?;
        let lo = dbm
            .diff_upper(target_var, lv.var)
            .and_then(|c| c.checked_neg())
            .and_then(|neg| neg.checked_add(lv.off));
        let lo_val = lo.unwrap_or(I53_MIN_128);
        min_lo = Some(min_lo.map_or(lo_val, |cur| cur.min(lo_val)));
        max_hi = Some(max_hi.map_or(hi, |cur| cur.max(hi)));
        seen = true;
    }
    if seen {
        Some((min_lo.unwrap_or(I53_MIN_128), max_hi.unwrap_or(I53_MAX_128)))
    } else {
        None
    }
}

/// Substitute formal parameter locals in `e` with caller argument expressions so a callee's
/// `requires(...)` clause can be proved directly in the caller's DBM state!
pub(crate) fn substitute_expr_args(
    e: &Expr,
    formal_params: &[LocalId],
    actual_args: &[Expr],
) -> Expr {
    let mut map = BTreeMap::new();
    for (&fp, arg) in formal_params.iter().zip(actual_args.iter()) {
        map.insert(fp, arg);
    }
    subst_expr_inner(e, &map)
}

fn subst_expr_inner(e: &Expr, map: &BTreeMap<LocalId, &Expr>) -> Expr {
    let kind = match &e.kind {
        ExprKind::Local(l) => {
            if let Some(rep) = map.get(l) {
                return (*rep).clone();
            }
            ExprKind::Local(*l)
        }
        ExprKind::Bin { op, left, right } => ExprKind::Bin {
            op: *op,
            left: Box::new(subst_expr_inner(left, map)),
            right: Box::new(subst_expr_inner(right, map)),
        },
        ExprKind::I53Bin {
            op,
            left,
            right,
            unchecked,
            spec_exact,
        } => ExprKind::I53Bin {
            op: *op,
            left: Box::new(subst_expr_inner(left, map)),
            right: Box::new(subst_expr_inner(right, map)),
            unchecked: *unchecked,
            spec_exact: *spec_exact,
        },
        ExprKind::IntDiv {
            op,
            left,
            right,
            unchecked,
        } => ExprKind::IntDiv {
            op: *op,
            left: Box::new(subst_expr_inner(left, map)),
            right: Box::new(subst_expr_inner(right, map)),
            unchecked: *unchecked,
        },
        ExprKind::Un { op, arg } => ExprKind::Un {
            op: *op,
            arg: Box::new(subst_expr_inner(arg, map)),
        },
        ExprKind::Cast { to, arg, mode } => ExprKind::Cast {
            to: *to,
            arg: Box::new(subst_expr_inner(arg, map)),
            mode: *mode,
        },
        ExprKind::LengthGet { buf } => ExprKind::LengthGet {
            buf: Box::new(subst_expr_inner(buf, map)),
        },
        ExprKind::FieldGet {
            base,
            struct_id,
            field_idx,
        } => ExprKind::FieldGet {
            base: Box::new(subst_expr_inner(base, map)),
            struct_id: *struct_id,
            field_idx: *field_idx,
        },
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => ExprKind::Ternary {
            cond: Box::new(subst_expr_inner(cond, map)),
            then_expr: Box::new(subst_expr_inner(then_expr, map)),
            else_expr: Box::new(subst_expr_inner(else_expr, map)),
        },
        ExprKind::RangedCheck { expr, lo, hi } => ExprKind::RangedCheck {
            expr: Box::new(subst_expr_inner(expr, map)),
            lo: *lo,
            hi: *hi,
        },
        other => other.clone(),
    };
    Expr {
        ty: e.ty,
        span: e.span,
        kind,
    }
}

/// Check every `requires(...)` clause of `callee_summary` at a caller call site.
/// Returns `Vec<(proved, label)>`.
pub(crate) fn check_call_requires(
    caller_state: &Dbm,
    summary: &FnSummary,
    args: &[Expr],
    caller_vmap: &FnVarMap,
) -> Vec<(bool, String)> {
    let mut out = Vec::with_capacity(summary.requires_clauses.len());
    for (req_expr, req_label) in &summary.requires_clauses {
        let subst = substitute_expr_args(req_expr, &summary.formal_params, args);
        let ok = is_cond_proved(caller_state, &subst, caller_vmap);
        let lbl = req_label
            .clone()
            .unwrap_or_else(|| format!("callee `{}` requires", summary.fn_name));
        out.push((ok, lbl));
    }
    out
}

/// Instantiate a callee's proved return summary into `state` for `dst = callee(args...)`!
pub(crate) fn apply_call_return_summary(
    state: &mut Dbm,
    dv: usize,
    summary: &FnSummary,
    args: &[Expr],
    vmap: &FnVarMap,
) {
    if state.is_bottom() {
        return;
    }
    if !summary.requires_clauses.is_empty()
        && !check_call_requires(state, summary, args, vmap)
            .iter()
            .all(|(ok, _)| *ok)
    {
        state.forget(dv);
        return;
    }
    // Pre-compute argument linear terms BEFORE forgetting `dv` (in case `dst` appears in `args`!).
    let mut rel_constraints: Vec<(usize, i128, i128)> = Vec::new();
    for &(pi, lo_off, hi_off) in &summary.ret_rel_params {
        if let Some(arg) = args.get(pi)
            && let Some(lv) = eval_lin_expr(arg, state, vmap)
            && lv.var != dv
        {
            rel_constraints.push((lv.var, lo_off + lv.off, hi_off + lv.off));
        }
    }
    for &(pi, lo_off, hi_off) in &summary.ret_rel_lens {
        if let Some(arg) = args.get(pi) {
            let bref = match arg.kind {
                ExprKind::Local(l) => Some(BufRef::Local(l)),
                ExprKind::Global(g) => Some(BufRef::Global(g)),
                _ => None,
            };
            if let Some(br) = bref
                && let Some(&lvar) = vmap.len_var.get(&br)
                && lvar != dv
            {
                rel_constraints.push((lvar, lo_off, hi_off));
            }
        }
    }

    state.forget(dv);
    if let Some((lo, hi)) = summary.ret_bounds {
        state.add_range(dv, lo, hi);
    }
    if let Some((lo, hi)) = summary.ret_range {
        state.add_range(dv, lo, hi);
    }
    for (var, lo_off, hi_off) in rel_constraints {
        if hi_off < I53_MAX_128 / 2 {
            // `dv - var <= hi_off`
            state.add_diff(dv, var, hi_off);
        }
        if lo_off > I53_MIN_128 / 2 {
            // `var - dv <= -lo_off`
            state.add_diff(var, dv, -lo_off);
        }
    }
}

/// Prove `0 <= offset && offset + width <= buf.length` for `BinaryRead` / `BinaryWrite` in DBM!
pub(crate) fn prove_binary_access(
    state: &Dbm,
    buf: &Expr,
    offset: &Expr,
    width: u32,
    vmap: &FnVarMap,
) -> Option<String> {
    if state.is_bottom() {
        return Some("unreachable".to_owned());
    }
    let bref = match buf.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let w = width as i128;
    // Lower bound: `offset >= 0`.
    let (o_lo, o_hi) = eval_interval(offset, state, vmap)?;
    if o_lo < 0 {
        return None;
    }
    // Upper bound 1: relational `offset - len <= -width` (`offset + width <= len`).
    if let Some(ol) = eval_lin_expr(offset, state, vmap)
        && let Some(d) = state.diff_upper(ol.var, len_v)
        && d + ol.off + w <= 0
    {
        return Some(format!(
            "bin-dbm:0<={}+{} && {}+{}+{w}<={}",
            vmap.names[ol.var], ol.off, vmap.names[ol.var], ol.off, vmap.names[len_v]
        ));
    }
    // Upper bound 2: constant offset against concrete buffer length lower bound.
    if let (Some(len_lo), _) = state.bounds(len_v)
        && o_hi + w <= len_lo
    {
        return Some(format!("bin-const:0<={o_lo}..{o_hi}+{w}<={len_lo}"));
    }
    None
}

/// Prove `0 <= start <= end <= buf.length` for zero-copy `.subarray(start, end)` in DBM!
pub(crate) fn prove_subarray_bounds(
    state: &Dbm,
    base: &Expr,
    start: &Expr,
    end: &Expr,
    vmap: &FnVarMap,
) -> Option<String> {
    if state.is_bottom() {
        return Some("unreachable".to_owned());
    }
    let bref = match base.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let (s_lo, s_hi) = eval_interval(start, state, vmap)?;
    let (e_lo, e_hi) = eval_interval(end, state, vmap)?;
    if s_lo < 0 {
        return None;
    }
    // Check `start <= end`
    let s_le_e = s_hi <= e_lo
        || matches!(
            (eval_lin_expr(start, state, vmap), eval_lin_expr(end, state, vmap)),
            (Some(sl), Some(el)) if state.diff_upper(sl.var, el.var).is_some_and(|d| d + sl.off - el.off <= 0)
        );
    if !s_le_e {
        return None;
    }
    // Check `end <= base.length`
    let e_le_len = matches!(state.bounds(len_v).0, Some(len_lo) if e_hi <= len_lo)
        || eval_lin_expr(end, state, vmap)
            .is_some_and(|el| state.diff_upper(el.var, len_v).is_some_and(|d| d + el.off <= 0));
    if !e_le_len {
        return None;
    }
    Some(format!("subarray-dbm:0<=start<=end<={}", vmap.names[len_v]))
}

/// Bind `Len(dst) = end - start` in DBM when assigning `dst = buf.subarray(start, end)`.
pub(crate) fn apply_subarray_len(
    state: &mut Dbm,
    lv: usize,
    start: &Expr,
    end: &Expr,
    vmap: &FnVarMap,
) {
    let s_lin = eval_lin_expr(start, state, vmap);
    let e_lin = eval_lin_expr(end, state, vmap);
    if let (Some(sl), Some(el)) = (s_lin, e_lin)
        && sl.var == 0
    {
        state.assign_var_plus_const(lv, el.var, el.off - sl.off);
        state.add_range(lv, 0, I32_MAX_128);
        return;
    }
    if let Some((lo, hi)) = eval_i53_bin_range(BinOp::Sub, end, start, state, vmap) {
        state.assign_interval(lv, Some(lo.max(0)), Some(hi.min(I32_MAX_128)));
        // Also record `lv <= end` when `start >= 0`!
        if let Some(el) = e_lin
            && eval_interval(start, state, vmap).is_some_and(|(slo, _)| slo >= 0)
        {
            state.add_diff(lv, el.var, el.off);
        }
        return;
    }
    state.assign_interval(lv, Some(0), Some(I32_MAX_128));
}

/// Collect bounded integer literals from `func` to enrich DBM widening thresholds
/// (reduces widening loss on fixed codec strides/headers like `4`, `8`, `16`, `64` without slowing convergence!).
pub(crate) fn collect_fn_thresholds(func: &Function) -> Vec<i128> {
    let mut set = BTreeSet::new();
    for v in [
        I53_MIN_128,
        I32_MIN_128,
        -2,
        -1,
        0,
        1,
        2,
        4,
        8,
        16,
        64,
        I32_MAX_128,
        U32_MAX_128,
        I53_MAX_128,
    ] {
        set.insert(v);
    }
    let mut lits = BTreeSet::new();
    collect_small_lits_stmts(&func.body, &mut lits);
    for v in lits.into_iter().take(12) {
        set.insert(v);
    }
    for l in &func.locals {
        if let Some((lo, hi)) = l.range {
            set.insert(lo);
            set.insert(hi);
        }
    }
    if let Some((lo, hi)) = func.ret_range {
        set.insert(lo);
        set.insert(hi);
    }
    set.into_iter().collect()
}

fn collect_small_lits_stmts(stmts: &[Stmt], out: &mut BTreeSet<i128>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => collect_small_lits_expr(init, out),
            Stmt::IndexAssign {
                index, value, ..
            } => {
                collect_small_lits_expr(index, out);
                collect_small_lits_expr(value, out);
            }
            Stmt::BinaryWrite { offset, value, .. } => {
                collect_small_lits_expr(offset, out);
                collect_small_lits_expr(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_small_lits_expr(cond, out);
                collect_small_lits_stmts(then_body, out);
                collect_small_lits_stmts(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_small_lits_expr(cond, out);
                collect_small_lits_stmts(body, out);
            }
            Stmt::ForCounted(cf) => {
                collect_small_lits_expr(&cf.init, out);
                collect_small_lits_expr(&cf.limit, out);
                collect_small_lits_stmts(&cf.body, out);
            }
            Stmt::Contract { cond, .. } => collect_small_lits_expr(cond, out),
            Stmt::Return { value: Some(v), .. } => collect_small_lits_expr(v, out),
            _ => {}
        }
    }
}

fn collect_small_lits_expr(e: &Expr, out: &mut BTreeSet<i128>) {
    match &e.kind {
        ExprKind::LitI32(v) if (-64..=4096).contains(v) => {
            out.insert(*v as i128);
        }
        ExprKind::LitU32(v) if *v <= 4096 => {
            out.insert(*v as i128);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. } => {
            collect_small_lits_expr(left, out);
            collect_small_lits_expr(right, out);
        }
        ExprKind::Un { arg, .. } | ExprKind::Cast { arg, .. } => {
            collect_small_lits_expr(arg, out);
        }
        ExprKind::RangedCheck { expr, lo, hi } => {
            out.insert(*lo);
            out.insert(*hi);
            collect_small_lits_expr(expr, out);
        }
        _ => {}
    }
}

/// Check `@ibx:require(trap-atomic)`: verify ZERO trap sites are reachable AFTER the first
/// write to any `Out`/`InOut` parameter (guarantees outputs are never left half-written on a trap!).
/// Returns spans of any post-write trap sites found.
pub(crate) fn check_trap_atomic_fn(
    func: &Function,
    fn_may_trap: &[bool],
    fn_writes_any: &[bool],
) -> Vec<(u32, &'static str)> {
    let mut violations = Vec::new();
    let _ = scan_atomic_stmts(
        &func.body,
        func,
        false,
        fn_may_trap,
        fn_writes_any,
        &mut violations,
    );
    violations
}

/// True if `func` has any remaining checked trap site (after Tier 1 discharge).
pub(crate) fn compute_fn_may_trap(module: &Module) -> Vec<bool> {
    let nf = module.functions.len();
    let mut may_trap = vec![false; nf];
    for (i, f) in module.functions.iter().enumerate() {
        may_trap[i] = stmts_have_direct_trap(&f.body);
    }
    let mut deps: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        collect_direct_callees_stmts(&f.body, &mut deps[i]);
    }
    loop {
        let mut changed = false;
        for i in 0..nf {
            for &c in &deps[i] {
                if may_trap[c] && !may_trap[i] {
                    may_trap[i] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    may_trap
}

fn stmts_have_direct_trap(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if !*unchecked
                    || expr_has_direct_trap(buf)
                    || expr_has_direct_trap(index)
                    || expr_has_direct_trap(value)
                {
                    return true;
                }
            }
            Stmt::BinaryWrite {
                buf,
                offset,
                value,
                unchecked,
                ..
            } => {
                if !*unchecked
                    || expr_has_direct_trap(buf)
                    || expr_has_direct_trap(offset)
                    || expr_has_direct_trap(value)
                {
                    return true;
                }
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                if expr_has_direct_trap(init) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_direct_trap(cond)
                    || stmts_have_direct_trap(then_body)
                    || stmts_have_direct_trap(else_body)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_has_direct_trap(cond) || stmts_have_direct_trap(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                let unproved_hoisted = cf.cert.hoisted_bufs.iter().enumerate().any(|(bi, &bref)| {
                    let proved = cf.cert.hoisted_guard_proved.get(bi).copied().unwrap_or(false);
                    if proved {
                        return false;
                    }
                    if cf.step > 0 {
                        let max_off = cf.cert.hoisted_max_off.get(bi).copied().unwrap_or(0);
                        cf.limit_buf != Some(bref) || cf.inclusive || max_off > 0
                    } else {
                        true
                    }
                });
                if unproved_hoisted
                    || expr_has_direct_trap(&cf.init)
                    || expr_has_direct_trap(&cf.limit)
                    || stmts_have_direct_trap(&cf.body)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_have_direct_trap(&a.body))
                    || stmts_have_direct_trap(default_body)
                {
                    return true;
                }
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                if expr_has_direct_trap(scrutinee)
                    || arms.iter().any(|(_, b)| stmts_have_direct_trap(b))
                    || stmts_have_direct_trap(default_body)
                {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } if expr_has_direct_trap(v) => return true,
            Stmt::Fail { .. } => return true,
            _ => {}
        }
    }
    false
}

fn expr_has_direct_trap(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::OpenSlab { .. }
        | ExprKind::StrSlice { .. }
        | ExprKind::NewTypedArray { .. }
        | ExprKind::NewValueArray { .. }
        | ExprKind::ValueArrayPush { .. } => true,
        ExprKind::Subarray {
            base,
            start,
            end,
            unchecked,
        } => {
            !*unchecked
                || expr_has_direct_trap(base)
                || expr_has_direct_trap(start)
                || expr_has_direct_trap(end)
        }
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        } => !*unchecked || expr_has_direct_trap(buf) || expr_has_direct_trap(index),
        ExprKind::BinaryRead {
            buf,
            offset,
            unchecked,
            ..
        } => !*unchecked || expr_has_direct_trap(buf) || expr_has_direct_trap(offset),
        ExprKind::SlabAtField {
            slab,
            index,
            unchecked,
            range,
            ..
        } => {
            !*unchecked
                || range.is_some()
                || matches!(e.ty, Ty::StrSlice | Ty::BytesView)
                || expr_has_direct_trap(slab)
                || expr_has_direct_trap(index)
        }
        ExprKind::SlabRowRev {
            slab,
            index,
            unchecked,
        } => !*unchecked || expr_has_direct_trap(slab) || expr_has_direct_trap(index),
        ExprKind::I53Bin {
            left,
            right,
            unchecked,
            spec_exact,
            ..
        } => (!*spec_exact && !*unchecked) || expr_has_direct_trap(left) || expr_has_direct_trap(right),
        ExprKind::IntDiv {
            left,
            right,
            unchecked,
            ..
        } => !*unchecked || expr_has_direct_trap(left) || expr_has_direct_trap(right),
        ExprKind::Cast { arg, mode, .. } => {
            matches!(mode, CastMode::Checked { unchecked: false }) || expr_has_direct_trap(arg)
        }
        ExprKind::Math { op: MathOp::Abs, args } if e.ty == Ty::I32 => {
            true || args.iter().any(expr_has_direct_trap)
        }
        ExprKind::Bin { left, right, .. } => {
            expr_has_direct_trap(left) || expr_has_direct_trap(right)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => expr_has_direct_trap(arg),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_has_direct_trap(cond)
                || expr_has_direct_trap(then_expr)
                || expr_has_direct_trap(else_expr)
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => args.iter().any(expr_has_direct_trap),
        _ => false,
    }
}

fn scan_atomic_stmts(
    stmts: &[Stmt],
    func: &Function,
    mut written_so_far: bool,
    fn_may_trap: &[bool],
    fn_writes_any: &[bool],
    violations: &mut Vec<(u32, &'static str)>,
) -> bool {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                span,
            } => {
                if written_so_far
                    && (!*unchecked
                        || expr_may_trap_with_calls(buf, fn_may_trap)
                        || expr_may_trap_with_calls(index, fn_may_trap)
                        || expr_may_trap_with_calls(value, fn_may_trap))
                {
                    violations.push((*span, "checked index write after earlier output mutation"));
                }
                if is_param_buf(buf, func) {
                    written_so_far = true;
                }
            }
            Stmt::BinaryWrite {
                buf,
                offset,
                value,
                unchecked,
                span,
                ..
            } => {
                if written_so_far
                    && (!*unchecked
                        || expr_may_trap_with_calls(buf, fn_may_trap)
                        || expr_may_trap_with_calls(offset, fn_may_trap)
                        || expr_may_trap_with_calls(value, fn_may_trap))
                {
                    violations.push((*span, "checked binary write after earlier output mutation"));
                }
                if is_param_buf(buf, func) {
                    written_so_far = true;
                }
            }
            Stmt::Let { init, span, .. }
            | Stmt::Assign { value: init, span, .. }
            | Stmt::ExprStmt { expr: init, span, .. } => {
                if written_so_far && expr_may_trap_with_calls(init, fn_may_trap) {
                    violations.push((*span, "trapping expression after earlier output mutation"));
                }
                if expr_calls_writer(init, fn_writes_any) {
                    written_so_far = true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
                ..
            } => {
                if written_so_far && expr_may_trap_with_calls(cond, fn_may_trap) {
                    violations.push((*span, "trapping branch condition after output mutation"));
                }
                let wt = scan_atomic_stmts(then_body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                let we = scan_atomic_stmts(else_body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                written_so_far = wt || we;
            }
            Stmt::While { cond, body, span, .. } => {
                // Inside a loop, any write on iteration k precedes traps on iteration k+1!
                let body_writes = stmts_write_param(body, func, fn_writes_any);
                if (written_so_far || body_writes) && expr_may_trap_with_calls(cond, fn_may_trap) {
                    violations.push((*span, "trapping loop condition reachable after output write"));
                }
                let w = scan_atomic_stmts(
                    body,
                    func,
                    written_so_far || body_writes,
                    fn_may_trap,
                    fn_writes_any,
                    violations,
                );
                written_so_far |= w;
            }
            Stmt::ForCounted(cf) => {
                let body_writes = stmts_write_param(&cf.body, func, fn_writes_any);
                if written_so_far
                    && (expr_may_trap_with_calls(&cf.init, fn_may_trap)
                        || expr_may_trap_with_calls(&cf.limit, fn_may_trap))
                {
                    violations.push((cf.span, "trapping loop header after output write"));
                }
                let w = scan_atomic_stmts(
                    &cf.body,
                    func,
                    written_so_far || body_writes,
                    fn_may_trap,
                    fn_writes_any,
                    violations,
                );
                written_so_far |= w;
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                let mut any_w = written_so_far;
                for a in arms {
                    any_w |= scan_atomic_stmts(&a.body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                }
                any_w |= scan_atomic_stmts(default_body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                written_so_far = any_w;
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, span } => {
                if written_so_far && expr_may_trap_with_calls(scrutinee, fn_may_trap) {
                    violations.push((*span, "trapping switch scrutinee after output write"));
                }
                let mut any_w = written_so_far;
                for (_, b) in arms {
                    any_w |= scan_atomic_stmts(b, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                }
                any_w |= scan_atomic_stmts(default_body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                written_so_far = any_w;
            }
            Stmt::Return { value: Some(v), span } => {
                if written_so_far && expr_may_trap_with_calls(v, fn_may_trap) {
                    violations.push((*span, "trapping return expression after output write"));
                }
                return written_so_far;
            }
            Stmt::Fail { span, .. } => {
                if written_so_far {
                    violations.push((*span, "`fail(...)` trap after output write"));
                }
                return written_so_far;
            }
            Stmt::Return { value: None, .. } => return written_so_far,
            _ => {}
        }
    }
    written_so_far
}

fn is_param_buf(e: &Expr, func: &Function) -> bool {
    if let ExprKind::Local(l) = e.kind {
        let d = &func.locals[l.0 as usize];
        d.is_param && d.ty.is_buffer() && d.param_mode != ParamMode::In
    } else {
        false
    }
}

fn expr_may_trap_with_calls(e: &Expr, fn_may_trap: &[bool]) -> bool {
    if expr_has_direct_trap(e) {
        return true;
    }
    let mut callees = BTreeSet::new();
    collect_direct_callees_expr(e, &mut callees);
    callees
        .into_iter()
        .any(|ci| fn_may_trap.get(ci).copied().unwrap_or(false))
}

fn expr_calls_writer(e: &Expr, fn_writes_any: &[bool]) -> bool {
    let mut callees = BTreeSet::new();
    collect_direct_callees_expr(e, &mut callees);
    callees
        .into_iter()
        .any(|ci| fn_writes_any.get(ci).copied().unwrap_or(false))
}

fn stmts_write_param(stmts: &[Stmt], func: &Function, fn_writes_any: &[bool]) -> bool {
    for s in stmts {
        match s {
            Stmt::IndexAssign { buf, .. } | Stmt::BinaryWrite { buf, .. } if is_param_buf(buf, func) => {
                return true;
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. }
                if expr_calls_writer(init, fn_writes_any) =>
            {
                return true;
            }
            Stmt::If { then_body, else_body, .. } => {
                if stmts_write_param(then_body, func, fn_writes_any)
                    || stmts_write_param(else_body, func, fn_writes_any)
                {
                    return true;
                }
            }
            Stmt::While { body, .. } if stmts_write_param(body, func, fn_writes_any) => return true,
            Stmt::ForCounted(cf) if stmts_write_param(&cf.body, func, fn_writes_any) => return true,
            Stmt::SwitchUnion { arms, default_body, .. } => {
                if arms.iter().any(|a| stmts_write_param(&a.body, func, fn_writes_any))
                    || stmts_write_param(default_body, func, fn_writes_any)
                {
                    return true;
                }
            }
            Stmt::SwitchInt { arms, default_body, .. }
                if arms.iter().any(|(_, b)| stmts_write_param(b, func, fn_writes_any))
                    || stmts_write_param(default_body, func, fn_writes_any) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// Extract leading `invariant(...)` predicates at the top of a loop body.
pub(crate) fn leading_loop_invariants(body: &[Stmt]) -> Vec<Expr> {
    let mut out = Vec::new();
    for s in body {
        match s {
            Stmt::Contract {
                kind: ContractKind::Invariant,
                cond,
                ..
            } => out.push(cond.clone()),
            Stmt::Contract {
                kind: ContractKind::Decreases,
                ..
            } => {}
            _ => break,
        }
    }
    out
}

/// Strengthen a loop-head invariant using user-written `invariant(...)` predicates!
/// Checks initiation (`entry` satisfies all user invariants) AND preservation
/// (`step(cand)` satisfies `cand`), adopting the strengthened DBM only when truly inductive.
pub(crate) fn try_strengthen_with_user_invariants<F>(
    entry: &Dbm,
    inferred: &Dbm,
    user_invs: &[Expr],
    vmap: &FnVarMap,
    step_fn: &mut F,
) -> Option<Dbm>
where
    F: FnMut(&Dbm) -> Dbm,
{
    if user_invs.is_empty() || entry.is_bottom() {
        return None;
    }
    // 1. Initiation: every user invariant must hold at loop entry!
    if !user_invs.iter().all(|c| is_cond_proved(entry, c, vmap)) {
        return None;
    }
    // 2. Refine the inferred loop invariant with all user invariants.
    let mut cand = inferred.clone();
    for c in user_invs {
        cand = refine_cond(&cand, c, true, vmap);
    }
    if cand.is_bottom() || !entry.le(&cand) {
        return None;
    }
    // 3. Preservation: one iteration from `cand` must stay inside `cand` AND preserve every user invariant!
    let post = step_fn(&cand);
    if post.le(&cand) && user_invs.iter().all(|c| is_cond_proved(&post, c, vmap)) {
        Some(cand)
    } else {
        None
    }
}

/// Build a counterexample DBM (`state ∧ (index < 0 ∨ index >= len)`) for a residual bounds check
/// so `RepairPacket` can extract a concrete integer vertex directly from the zone!
pub(crate) fn build_buf_counter_dbm(
    state: &Dbm,
    buf: &Expr,
    index: &Expr,
    width: u32,
    vmap: &FnVarMap,
) -> Option<(Dbm, String)> {
    let bref = match buf.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let lv = eval_lin_expr(index, state, vmap)?;
    let lname = &vmap.names[len_v];
    let iname = &vmap.names[lv.var];
    let w = width as i128;

    // Check both upper violation (`index + width > len`) and lower violation (`index < 0`)
    // so the emitted bridge closes EVERY failing side in one mechanical splice!
    let mut upper = state.clone();
    upper.add_diff(len_v, lv.var, lv.off + w - 1);
    let mut lower = state.clone();
    let lo_ok = if lv.var == 0 {
        lv.off >= 0
    } else {
        lower.add_upper(lv.var, -1 - lv.off);
        lower.is_bottom()
    };
    let hi_ok = upper.is_bottom();
    let fmt_lin = |off: i128| -> String {
        if lv.var == 0 {
            off.to_string()
        } else if off == 0 {
            iname.clone()
        } else if off > 0 {
            format!("{iname} + {off}")
        } else {
            format!("{iname} - {}", -off)
        }
    };
    let lo_str = format!("{} >= 0", fmt_lin(lv.off));
    let hi_str = if w == 1 {
        format!("{} < {lname}", fmt_lin(lv.off))
    } else {
        format!("{} <= {lname}", fmt_lin(lv.off + w))
    };
    match (lo_ok, hi_ok) {
        (false, false) => Some((upper, format!("{lo_str} && {hi_str}"))),
        (true, false) => Some((upper, hi_str)),
        (false, true) => Some((lower, lo_str)),
        (true, true) => None,
    }
}

/// Prove `decreases(measure)` on a `while` loop:
/// 1. Under `body_in`, `measure >= 0`,
/// 2. After executing one body iteration from a symbolic snapshot `m0 = measure`, `measure' < m0`
///    on EVERY backedge (including `continue` edges without executing the loop suffix!).
pub(crate) fn prove_while_decreases(
    body_in: &Dbm,
    measure: &Expr,
    body: &mut [Stmt],
    vmap: &FnVarMap,
    diags: &mut DiagBag,
    summaries: &mut [FnSummary],
) -> bool {
    let Some((m_lo, _)) = eval_interval(measure, body_in, vmap) else {
        return false;
    };
    if m_lo < 0 {
        return false;
    }
    if let ExprKind::Bin {
        op: BinOp::Sub,
        left,
        right,
    }
    | ExprKind::I53Bin {
        op: BinOp::Sub,
        left,
        right,
        ..
    } = &measure.kind
        && let (Some(la), Some(lb)) = (
            eval_lin_expr(left, body_in, vmap),
            eval_lin_expr(right, body_in, vmap),
        )
    {
        return prove_diff_measure_decreases(body_in, la, lb, body, vmap, diags, summaries);
    }
    if let Some(lx) = eval_lin_expr(measure, body_in, vmap)
        && lx.var != 0
    {
        return prove_diff_measure_decreases(
            body_in,
            lx,
            LinVal { var: 0, off: 0 },
            body,
            vmap,
            diags,
            summaries,
        );
    }
    false
}

fn prove_diff_measure_decreases(
    body_in: &Dbm,
    a: LinVal,
    b: LinVal,
    body: &mut [Stmt],
    vmap: &FnVarMap,
    diags: &mut DiagBag,
    summaries: &mut [FnSummary],
) -> bool {
    let orig_n = body_in.len();
    let a0 = orig_n;
    let b0 = orig_n + 1;
    let ext_n = orig_n + 2;
    let mut ext = Dbm::top(ext_n);
    for i in 0..orig_n {
        for j in 0..orig_n {
            if let Some(c) = body_in.get(i, j) {
                ext.add_diff(i, j, c);
            }
        }
    }
    ext.add_eq_offset(a0, a.var, a.off);
    ext.add_eq_offset(b0, b.var, b.off);

    let mut ext_names = vmap.names.clone();
    ext_names.push("__a0".to_owned());
    ext_names.push("__b0".to_owned());
    let ext_vmap = FnVarMap {
        local_var: vmap.local_var.clone(),
        len_var: vmap.len_var.clone(),
        old_local_var: vmap.old_local_var.clone(),
        for_lim_var: vmap.for_lim_var.clone(),
        struct_field_var: vmap.struct_field_var.clone(),
        union_tag_var: vmap.union_tag_var.clone(),
        union_field_var: vmap.union_field_var.clone(),
        struct_field_ranges: vmap.struct_field_ranges.clone(),
        local_struct_id: vmap.local_struct_id.clone(),
        result_var: vmap.result_var,
        names: ext_names,
        thresholds: vmap.thresholds.clone(),
    };

    let check_exit = |st: &Dbm| -> bool {
        if st.is_bottom() {
            return true;
        }
        let da = st.diff_upper(a.var, a0).map(|c| c + a.off);
        let db = st.diff_upper(b0, b.var).map(|c| c - b.off);
        matches!((da, db), (Some(xa), Some(xb)) if xa + xb <= -1)
    };

    let mut path_states = vec![ext];
    let mut backedges = Vec::new();
    for s in body.iter_mut() {
        let mut next_paths = Vec::new();
        for st in path_states {
            if st.is_bottom() {
                continue;
            }
            if let Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } = s
            {
                let st_t = refine_cond(&st, cond, true, &ext_vmap);
                let st_f = refine_cond(&st, cond, false, &ext_vmap);
                for (branch, b_st) in [(then_body, st_t), (else_body, st_f)] {
                    if b_st.is_bottom() {
                        continue;
                    }
                    let (norm, cont) = sim_step_stmts(branch, b_st, &ext_vmap, diags, summaries);
                    if !cont.is_bottom() {
                        backedges.push(cont);
                    }
                    if !norm.is_bottom() {
                        next_paths.push(norm);
                    }
                }
            } else {
                let (norm, cont) = sim_step_stmt(s, st, &ext_vmap, diags, summaries);
                if !cont.is_bottom() {
                    backedges.push(cont);
                }
                if !norm.is_bottom() {
                    next_paths.push(norm);
                }
            }
        }
        path_states = next_paths;
        if path_states.len() + backedges.len() > 24 {
            return false;
        }
    }
    backedges.extend(path_states);
    !backedges.is_empty() && backedges.iter().all(check_exit)
}
