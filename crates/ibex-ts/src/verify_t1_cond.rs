//! DBM bounds-proof, condition-refinement, and ensures-check helpers factored from `verify_t1_eval.rs`.

use crate::ir::*;
use crate::verify_dbm::Dbm;
use crate::verify_t1::{FnVarMap, LinVal};
use crate::verify_t1_eval::{eval_interval, eval_lin_expr};

/// Prove `0 <= index < buf.length` from the closed DBM state!
pub(crate) fn prove_buf_index(state: &Dbm, buf: &Expr, index: &Expr, vmap: &FnVarMap) -> Option<String> {
    if let crate::types::Ty::FixedArray(_, n) = buf.ty {
        let (idx_lo, idx_hi) = eval_interval(index, state, vmap)?;
        if idx_lo >= 0 && idx_hi < n as i128 {
            return Some(format!("0 <= {idx_hi} < {n} (FixedArray)"));
        }
        return None;
    }
    let bref = match buf.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let (idx_lo, _) = eval_interval(index, state, vmap)?;
    if idx_lo < 0 {
        return None;
    }
    if let Some(lv) = eval_lin_expr(index, state, vmap) {
        // Need `x_var + off <= len_v - 1` i.e. `x_var - len_v <= -1 - off`.
        if let Some(diff) = state.diff_upper(lv.var, len_v)
            && diff + lv.off <= -1
        {
            return Some(format!(
                "0 <= {}+{} < {}",
                vmap.names[lv.var], lv.off, vmap.names[len_v]
            ));
        }
    }
    // Also support pure interval proof when `idx_hi < len_lo`.
    if let (Some((_, idx_hi)), (Some(len_lo), _)) =
        (eval_interval(index, state, vmap), state.bounds(len_v))
        && idx_hi < len_lo
    {
        return Some(format!("0 <= {idx_hi} < {len_lo}"));
    }
    // Entry-checked `forall` element-range proof for direct indirect indexing `arr[idx[i]]` (`LLP 0020.017`).
    if let ExprKind::IndexGet { buf: idx_buf, .. } =
        &crate::verify_forall::strip_lossless_int_cast(index).kind
        && let ExprKind::Local(idx_l) = idx_buf.kind
        && let Some(fact) = vmap.elem_ranges.get(&idx_l)
    {
        for hi in &fact.uppers {
            let ok = (hi.var == len_v && hi.off <= -1)
                || state
                    .diff_upper(hi.var, len_v)
                    .is_some_and(|d| d.checked_add(hi.off).is_some_and(|s| s <= -1));
            if ok {
                return Some(format!(
                    "forall elem_range: 0 <= {}[...] < {}",
                    vmap.names[vmap.len_var[&BufRef::Local(idx_l)]], vmap.names[len_v]
                ));
            }
        }
    }
    None
}

/// Refine DBM state by assuming boolean expression `cond == want_true`.
pub(crate) fn refine_cond(state: &Dbm, cond: &Expr, want_true: bool, vmap: &FnVarMap) -> Dbm {
    if state.is_bottom() {
        return state.clone();
    }
    match &cond.kind {
        ExprKind::LitBool(b) => {
            if *b == want_true {
                state.clone()
            } else {
                Dbm::bottom(state.len())
            }
        }
        ExprKind::Un { op: UnOp::Not, arg } => refine_cond(state, arg, !want_true, vmap),
        ExprKind::Un { op: UnOp::Likely | UnOp::Unlikely, arg } => refine_cond(state, arg, want_true, vmap),
        ExprKind::Bin {
            op: BinOp::And,
            left,
            right,
        } => {
            if want_true {
                let s1 = refine_cond(state, left, true, vmap);
                refine_cond(&s1, right, true, vmap)
            } else {
                let s1 = refine_cond(state, left, false, vmap);
                let s2 = refine_cond(&refine_cond(state, left, true, vmap), right, false, vmap);
                s1.join(&s2)
            }
        }
        ExprKind::Bin {
            op: BinOp::Or,
            left,
            right,
        } => {
            if want_true {
                let s1 = refine_cond(state, left, true, vmap);
                let s2 = refine_cond(&refine_cond(state, left, false, vmap), right, true, vmap);
                s1.join(&s2)
            } else {
                let s1 = refine_cond(state, left, false, vmap);
                refine_cond(&s1, right, false, vmap)
            }
        }
        ExprKind::Bin { op, left, right }
            if matches!(
                op,
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Neq
            ) && left.ty.is_int()
                && right.ty.is_int() =>
        {
            if crate::verify_v010::expr_has_va_havoc(left)
                || crate::verify_v010::expr_has_va_havoc(right)
            {
                // Side-effecting operand may mutate `ValueArray` lengths between LHS and RHS;
                // havoc both operands in evaluation order without collapsing pre-havoc facts.
                let mut d = state.clone();
                crate::verify_v010::havoc_push_effects(&mut d, left, vmap);
                crate::verify_v010::havoc_push_effects(&mut d, right, vmap);
                return d;
            }
            let eff_op = if want_true { *op } else { negate_cmp(*op) };
            let mut d = state.clone();
            if let (Some(ll), Some(rl)) =
                (eval_lin_expr(left, state, vmap), eval_lin_expr(right, state, vmap))
            {
                add_lin_cmp(&mut d, eff_op, ll, rl);
                return d;
            }
            // Support `a + b <= c` or `x <= y` when one side is an interval.
            if let Some(ll) = eval_lin_expr(left, state, vmap)
                && let Some((rlo, rhi)) = eval_interval(right, state, vmap)
            {
                match eff_op {
                    BinOp::Lt => d.add_diff(ll.var, 0, rhi - 1 - ll.off),
                    BinOp::Le => d.add_diff(ll.var, 0, rhi - ll.off),
                    BinOp::Gt => d.add_diff(0, ll.var, -(rlo + 1 - ll.off)),
                    BinOp::Ge => d.add_diff(0, ll.var, -(rlo - ll.off)),
                    BinOp::Eq if rlo == rhi => {
                        d.add_diff(ll.var, 0, rhi - ll.off);
                        d.add_diff(0, ll.var, -(rlo - ll.off));
                    }
                    _ => {}
                }
            }
            d
        }
        _ => {
            let mut d = state.clone();
            crate::verify_v010::havoc_push_effects(&mut d, cond, vmap);
            d
        }
    }
}

pub(crate) fn negate_cmp(op: BinOp) -> BinOp {
    match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        BinOp::Eq => BinOp::Neq,
        BinOp::Neq => BinOp::Eq,
        other => other,
    }
}

pub(crate) fn add_lin_cmp(d: &mut Dbm, op: BinOp, l: LinVal, r: LinVal) {
    // `l.var + l.off OP r.var + r.off`  <=>  `l.var - r.var OP (r.off - l.off)`
    let k = r.off - l.off;
    match op {
        BinOp::Lt => d.add_diff(l.var, r.var, k - 1),
        BinOp::Le => d.add_diff(l.var, r.var, k),
        BinOp::Gt => d.add_diff(r.var, l.var, -k - 1),
        BinOp::Ge => d.add_diff(r.var, l.var, -k),
        BinOp::Eq => {
            d.add_diff(l.var, r.var, k);
            d.add_diff(r.var, l.var, -k);
        }
        BinOp::Neq => {
            // Exact split if either side is already at the boundary (`x != c` with `x >= c` => `x >= c + 1`).
            if d.diff_upper(r.var, l.var) == Some(-k) {
                d.add_diff(r.var, l.var, -k - 1);
            } else if d.diff_upper(l.var, r.var) == Some(k) {
                d.add_diff(l.var, r.var, k - 1);
            }
        }
        _ => {}
    }
}

/// True iff `state ⊨ cond` (negated condition yields an inconsistent / bottom DBM).
pub(crate) fn is_cond_proved(state: &Dbm, cond: &Expr, vmap: &FnVarMap) -> bool {
    if state.is_bottom() {
        return true;
    }
    if crate::verify_v010::expr_has_va_havoc(cond) {
        return false;
    }
    match &cond.kind {
        ExprKind::LitBool(b) => *b,
        ExprKind::Bin {
            op: BinOp::And,
            left,
            right,
        } => is_cond_proved(state, left, vmap) && is_cond_proved(state, right, vmap),
        ExprKind::Bin {
            op: BinOp::Or,
            left,
            right,
        } => {
            is_cond_proved(state, left, vmap)
                || is_cond_proved(&refine_cond(state, left, false, vmap), right, vmap)
        }
        ExprKind::Bin { op, left, right }
            if matches!(
                op,
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Neq
            ) && left.ty.is_int()
                && right.ty.is_int() =>
        {
            if *op == BinOp::Neq {
                // `a != b` is proved iff `a == b` is bottom!
                refine_cond(state, cond, false, vmap).is_bottom()
            } else {
                refine_cond(state, cond, false, vmap).is_bottom()
            }
        }
        _ => false,
    }
}

/// Check `ensures` predicate binding `vmap.result_var` to the returned linear value / interval,
/// so `result()` works anywhere inside compound expressions (`result() + 1 <= n`, `0 <= result()`, etc.)!
pub(crate) fn check_ensures_cond(
    ret_dbm: &Dbm,
    cond: &Expr,
    ret_lin: Option<LinVal>,
    ret_iv: Option<(i128, i128)>,
    vmap: &FnVarMap,
) -> bool {
    if ret_dbm.is_bottom() {
        return true;
    }
    if let Some(rv) = vmap.result_var {
        let mut with_res = ret_dbm.clone();
        with_res.forget(rv);
        if let Some(lv) = ret_lin {
            if lv.var == 0 {
                with_res.assign_const(rv, lv.off);
            } else {
                with_res.assign_var_plus_const(rv, lv.var, lv.off);
            }
        }
        if let Some((rlo, rhi)) = ret_iv {
            with_res.add_range(rv, rlo, rhi);
        }
        if is_cond_proved(&with_res, cond, vmap) {
            return true;
        }
    }
    match &cond.kind {
        ExprKind::Bin {
            op: BinOp::And,
            left,
            right,
        } => {
            check_ensures_cond(ret_dbm, left, ret_lin, ret_iv, vmap)
                && check_ensures_cond(ret_dbm, right, ret_lin, ret_iv, vmap)
        }
        ExprKind::Bin { op, left, right }
            if matches!(
                op,
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Neq
            ) && left.ty.is_int()
                && right.ty.is_int() =>
        {
            let resolve = |e: &Expr| -> Option<LinVal> {
                if matches!(e.kind, ExprKind::ResultVal) {
                    ret_lin
                } else {
                    eval_lin_expr(e, ret_dbm, vmap)
                }
            };
            if let (Some(ll), Some(rl)) = (resolve(left), resolve(right)) {
                let mut neg = ret_dbm.clone();
                add_lin_cmp(&mut neg, negate_cmp(*op), ll, rl);
                return neg.is_bottom();
            }
            if matches!(left.kind, ExprKind::ResultVal)
                && let (Some((rlo, rhi)), Some((blo, bhi))) =
                    (ret_iv, eval_interval(right, ret_dbm, vmap))
            {
                return match op {
                    BinOp::Ge => rlo >= bhi,
                    BinOp::Gt => rlo > bhi,
                    BinOp::Le => rhi <= blo,
                    BinOp::Lt => rhi < blo,
                    BinOp::Eq => rlo == rhi && blo == bhi && rlo == blo,
                    BinOp::Neq => rhi < blo || rlo > bhi,
                    _ => false,
                };
            }
            false
        }
        _ => is_cond_proved(ret_dbm, cond, vmap),
    }
}

/// True if `e` references `result()`.
pub(crate) fn e_cond_mentions_result(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::ResultVal => true,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. } => {
            e_cond_mentions_result(left) || e_cond_mentions_result(right)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. } => e_cond_mentions_result(arg),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            e_cond_mentions_result(cond)
                || e_cond_mentions_result(then_expr)
                || e_cond_mentions_result(else_expr)
        }
        _ => false,
    }
}

/// True if `cond` contains constructs outside the pure DBM zone fragment (quantifiers, nonlinear
/// variable-variable multiplication, or buffer content loads) so repair packets honestly report
/// `domain_limit` instead of misleadingly asking for a linear loop invariant.
pub(crate) fn expr_is_domain_limit(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Quantifier { .. }
        | ExprKind::IndexGet { .. }
        | ExprKind::SlabAtField { .. }
        | ExprKind::BinaryRead { .. }
        | ExprKind::Math { op: MathOp::Imul, .. } => true,
        ExprKind::Bin {
            op: BinOp::Mul | BinOp::Div | BinOp::Mod,
            left,
            right,
        }
        | ExprKind::I53Bin {
            op: BinOp::Mul,
            left,
            right,
            ..
        } => {
            (!matches!(left.kind, ExprKind::LitI32(_) | ExprKind::LitU32(_) | ExprKind::LitI53(_))
                && !matches!(
                    right.kind,
                    ExprKind::LitI32(_) | ExprKind::LitU32(_) | ExprKind::LitI53(_)
                ))
                || expr_is_domain_limit(left)
                || expr_is_domain_limit(right)
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. } => {
            expr_is_domain_limit(left) || expr_is_domain_limit(right)
        }
        ExprKind::Un { arg, .. } | ExprKind::Cast { arg, .. } | ExprKind::Old(arg) | ExprKind::RangedCheck { expr: arg, .. } => {
            expr_is_domain_limit(arg)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_is_domain_limit(cond)
                || expr_is_domain_limit(then_expr)
                || expr_is_domain_limit(else_expr)
        }
        _ => false,
    }
}

pub(crate) use crate::verify_v010::{
    collect_assigned_locals, collect_pushed_locals_expr, havoc_push_effects,
};

pub(crate) fn collect_counted_for_spans(stmts: &[Stmt], out: &mut Vec<u32>) {
    for s in stmts {
        match s {
            Stmt::ForCounted(cf) => {
                out.push(cf.span);
                collect_counted_for_spans(&cf.body, out);
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_counted_for_spans(then_body, out);
                collect_counted_for_spans(else_body, out);
            }
            Stmt::While { body, .. } => collect_counted_for_spans(body, out),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_counted_for_spans(&a.body, out);
                }
                collect_counted_for_spans(default_body, out);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_counted_for_spans(b, out);
                }
                collect_counted_for_spans(default_body, out);
            }
            _ => {}
        }
    }
}
