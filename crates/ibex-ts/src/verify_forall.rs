//! Entry-checked `forall` element-range facts on immutable `In` buffers (`LLP 0020.017`).
//!
//! Extracts sound per-buffer linear element bounds (`ElemRangeFact`) from leading
//! `requires(forall(0, idx.length, (k) => ...))` contracts when `idx` is an immutable,
//! non-reassigned, non-aliasing 8/16/32-bit integer `TypedArray` parameter in a function
//! with no transitive global buffer writes. Never injected during `verify_ranged_without_requires`.

use std::collections::BTreeSet;

use crate::ir::*;
use crate::types::{ParamMode, TaKind, Ty};
use crate::verify_t1::{FnVarMap, LinVal};

/// Linear element bounds proved for every element `idx[k]` (`0 <= k < idx.length`) at entry.
#[derive(Clone, Debug, Default)]
pub(crate) struct ElemRangeFact {
    /// Lower bounds `elem >= lv.var + lv.off` (`lv.var == 0` encodes constant `lv.off`).
    pub(crate) lowers: Vec<LinVal>,
    /// Upper bounds `elem <= lv.var + lv.off` (`lv.var == 0` encodes constant `lv.off`).
    pub(crate) uppers: Vec<LinVal>,
}

/// Strip lossless integer widening casts so comparisons like `idx[k] < arr.length`
/// across `u32`/`i32`/`i53` match cleanly without discarding wrapping or narrowing semantics.
pub(crate) fn strip_lossless_int_cast(mut e: &Expr) -> &Expr {
    while let ExprKind::Cast { to, arg, .. } = &e.kind {
        let lossless = *to == arg.ty
            || matches!(
                (arg.ty, *to),
                (Ty::I32, Ty::I53 | Ty::I64)
                    | (Ty::U32, Ty::I53 | Ty::I64 | Ty::U64)
                    | (Ty::I53, Ty::I64)
            );
        if lossless {
            e = arg;
        } else {
            break;
        }
    }
    e
}

/// Harvest `ElemRangeFact`s from leading `requires(...)` contracts on `func` into `vmap.elem_ranges`.
pub(crate) fn harvest_entry_forall_facts(
    module: &Module,
    func: &Function,
    fn_wrote_global: bool,
    vmap: &mut FnVarMap,
) {
    // Condition 5: refuse whenever `func` transitively writes any global or unknown buffer.
    if fn_wrote_global {
        return;
    }

    let mut assigned_locals = BTreeSet::new();
    crate::verify_v010::collect_assigned_locals(&func.body, &mut assigned_locals);

    for s in &func.body {
        match s {
            Stmt::Contract {
                kind: ContractKind::Requires,
                cond,
                ..
            } => {
                let mut conjuncts = Vec::new();
                collect_and_conjuncts(cond, &mut conjuncts);
                for c in conjuncts {
                    if let ExprKind::Quantifier {
                        is_forall: true,
                        var,
                        lo,
                        hi,
                        body,
                    } = &c.kind
                    {
                        try_harvest_quantifier(
                            module,
                            func,
                            *var,
                            lo,
                            hi,
                            body,
                            &assigned_locals,
                            vmap,
                        );
                    }
                }
            }
            Stmt::Contract {
                kind: ContractKind::Ensures,
                ..
            } => {}
            _ => break,
        }
    }
}

fn collect_and_conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::Bin {
        op: BinOp::And,
        left,
        right,
    } = &e.kind
    {
        collect_and_conjuncts(left, out);
        collect_and_conjuncts(right, out);
    } else {
        out.push(e);
    }
}

fn is_zero_const(e: &Expr) -> bool {
    matches!(
        strip_lossless_int_cast(e).kind,
        ExprKind::LitI32(0) | ExprKind::LitU32(0) | ExprKind::LitI53(0)
    )
}

fn is_disjoint_pair(func: &Function, a: LocalId, b: LocalId) -> bool {
    func.entry_exclusivity_pairs
        .iter()
        .chain(func.guaranteed_disjoint_pairs.iter())
        .any(|&(x, y)| (x == a && y == b) || (x == b && y == a))
}

#[allow(clippy::too_many_arguments)]
fn try_harvest_quantifier(
    module: &Module,
    func: &Function,
    qvar: LocalId,
    lo: &Expr,
    hi: &Expr,
    body: &Expr,
    assigned_locals: &BTreeSet<LocalId>,
    vmap: &mut FnVarMap,
) {
    // Condition 1: exact full-buffer coverage `lo == 0` and `hi == idx.length`.
    if !is_zero_const(lo) {
        return;
    }
    let idx_local = match &strip_lossless_int_cast(hi).kind {
        ExprKind::LengthGet { buf } => match buf.kind {
            ExprKind::Local(l) => l,
            _ => return,
        },
        _ => return,
    };

    // Condition 2: 8/16/32-bit integer `TypedArray` parameter, not `Out`.
    let Some(p_idx) = func.params.iter().position(|&p| p == idx_local) else {
        return;
    };
    let decl = &func.locals[idx_local.0 as usize];
    if decl.param_mode == ParamMode::Out {
        return;
    }
    if !matches!(
        decl.ty,
        Ty::TypedArray(
            TaKind::I32 | TaKind::U32 | TaKind::I16 | TaKind::U16 | TaKind::I8 | TaKind::U8
        )
    ) {
        return;
    }

    // Condition 3: immutable parameter binding (never reassigned in body).
    if assigned_locals.contains(&idx_local) {
        return;
    }

    // Condition 4: no direct/subview/aliased element writes to `idx`.
    if func.written_params.get(p_idx).copied().unwrap_or(true) {
        return;
    }
    for (w_idx, &w_local) in func.params.iter().enumerate() {
        if func.written_params.get(w_idx).copied().unwrap_or(false) {
            let w_ty = func.locals[w_local.0 as usize].ty;
            if crate::certify_scan::buffers_may_alias(decl.ty, w_ty)
                && (w_local == idx_local || !is_disjoint_pair(func, idx_local, w_local))
            {
                return;
            }
        }
    }

    // Condition 6: conjunctions of linear comparisons between `idx[k]` and immutable scalar terms.
    let mut body_conjuncts = Vec::new();
    collect_and_conjuncts(body, &mut body_conjuncts);
    let mut lowers = Vec::new();
    let mut uppers = Vec::new();

    for c in body_conjuncts {
        let ExprKind::Bin { op, left, right } = &c.kind else {
            continue;
        };
        if !matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq) {
            continue;
        }
        let (eff_op, term) = if is_idx_elem(left, idx_local, qvar) {
            let Some(t) = eval_immut_term(right, module, func, assigned_locals, vmap) else {
                continue;
            };
            (*op, t)
        } else if is_idx_elem(right, idx_local, qvar) {
            let Some(t) = eval_immut_term(left, module, func, assigned_locals, vmap) else {
                continue;
            };
            let flipped = match op {
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                BinOp::Eq => BinOp::Eq,
                _ => continue,
            };
            (flipped, t)
        } else {
            continue;
        };

        match eff_op {
            BinOp::Ge => lowers.push(term),
            BinOp::Gt => {
                if let Some(off) = term.off.checked_add(1) {
                    lowers.push(LinVal { var: term.var, off });
                }
            }
            BinOp::Le => uppers.push(term),
            BinOp::Lt => {
                if let Some(off) = term.off.checked_sub(1) {
                    uppers.push(LinVal { var: term.var, off });
                }
            }
            BinOp::Eq => {
                lowers.push(term);
                uppers.push(term);
            }
            _ => {}
        }
    }

    if !lowers.is_empty() || !uppers.is_empty() {
        let entry = vmap.elem_ranges.entry(idx_local).or_default();
        entry.lowers.extend(lowers);
        entry.uppers.extend(uppers);
    }
}

fn is_idx_elem(e: &Expr, idx_local: LocalId, qvar: LocalId) -> bool {
    let ExprKind::IndexGet { buf, index, .. } = &strip_lossless_int_cast(e).kind else {
        return false;
    };
    matches!(buf.kind, ExprKind::Local(b) if b == idx_local)
        && matches!(strip_lossless_int_cast(index).kind, ExprKind::Local(k) if k == qvar)
}

fn eval_immut_term(
    e: &Expr,
    module: &Module,
    func: &Function,
    assigned_locals: &BTreeSet<LocalId>,
    vmap: &FnVarMap,
) -> Option<LinVal> {
    let e = strip_lossless_int_cast(e);
    match &e.kind {
        ExprKind::LitI32(v) => Some(LinVal { var: 0, off: *v as i128 }),
        ExprKind::LitU32(v) => Some(LinVal { var: 0, off: *v as i128 }),
        ExprKind::LitI53(v) => Some(LinVal { var: 0, off: *v as i128 }),
        ExprKind::Un { op: UnOp::Neg, arg } => {
            let inner = eval_immut_term(arg, module, func, assigned_locals, vmap)?;
            if inner.var == 0 {
                if e.ty == Ty::U32 && inner.off != 0 {
                    return None;
                }
                let neg = inner.off.checked_neg()?;
                let (tlo, thi) = crate::verify_farkas::ty_int_bounds(e.ty)?;
                if neg < tlo || neg > thi {
                    return None;
                }
                Some(LinVal { var: 0, off: neg })
            } else {
                None
            }
        }
        ExprKind::Local(l) => {
            let decl = &func.locals[l.0 as usize];
            if decl.is_param && decl.ty.is_int() && !assigned_locals.contains(l) {
                vmap.local_var.get(l).map(|&v| LinVal { var: v, off: 0 })
            } else {
                None
            }
        }
        ExprKind::LengthGet { buf } => {
            if let Ty::FixedArray(_, n) = buf.ty {
                return Some(LinVal { var: 0, off: n as i128 });
            }
            match buf.kind {
                ExprKind::Local(b) => {
                    let decl = &func.locals[b.0 as usize];
                    if decl.is_param
                        && !assigned_locals.contains(&b)
                        && !matches!(decl.ty, Ty::ValueArray(_))
                    {
                        vmap.len_var
                            .get(&BufRef::Local(b))
                            .map(|&v| LinVal { var: v, off: 0 })
                    } else {
                        None
                    }
                }
                ExprKind::Global(g) => {
                    let gdecl = &module.globals[g.0 as usize];
                    if gdecl.is_const && !matches!(gdecl.ty, Ty::ValueArray(_)) {
                        vmap.len_var
                            .get(&BufRef::Global(g))
                            .map(|&v| LinVal { var: v, off: 0 })
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        ExprKind::I53Bin {
            op: op @ (BinOp::Add | BinOp::Sub),
            left,
            right,
            ..
        } => {
            let ll = eval_immut_term(left, module, func, assigned_locals, vmap)?;
            let rl = eval_immut_term(right, module, func, assigned_locals, vmap)?;
            match op {
                BinOp::Add => {
                    if rl.var == 0 {
                        Some(LinVal {
                            var: ll.var,
                            off: ll.off.checked_add(rl.off)?,
                        })
                    } else if ll.var == 0 {
                        Some(LinVal {
                            var: rl.var,
                            off: ll.off.checked_add(rl.off)?,
                        })
                    } else {
                        None
                    }
                }
                BinOp::Sub => {
                    if rl.var == 0 {
                        Some(LinVal {
                            var: ll.var,
                            off: ll.off.checked_sub(rl.off)?,
                        })
                    } else if ll.var == rl.var {
                        Some(LinVal {
                            var: 0,
                            off: ll.off.checked_sub(rl.off)?,
                        })
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Discharge a callee `requires(...)` clause at a caller call site, concretely verifying any
/// `forall(0, param.length, (k) => ...)` conjuncts when the caller supplies a sealed `ConstTable`
/// global whose concrete `[min, max]` element range satisfies every comparison in the body
/// (`LLP 0020.019 §3.1A`).
///
/// @ref LLP 0020.019#a-sealed-consttable-invariants--concrete-min-max-range-facts
pub(crate) fn check_call_requires_clause_with_const_tables(
    caller_state: &crate::verify_dbm::Dbm,
    req_expr: &Expr,
    formal_params: &[LocalId],
    args: &[Expr],
    caller_vmap: &FnVarMap,
) -> bool {
    let mut conjuncts = Vec::new();
    collect_and_conjuncts(req_expr, &mut conjuncts);
    if conjuncts.is_empty() {
        return false;
    }
    for conj in conjuncts {
        if let ExprKind::Quantifier {
            is_forall: true,
            var,
            lo,
            hi,
            body,
        } = &conj.kind
        {
            if !prove_call_forall_const_table(
                caller_state,
                *var,
                lo,
                hi,
                body,
                formal_params,
                args,
                caller_vmap,
            ) {
                return false;
            }
        } else {
            let ok = crate::verify_v010::substitute_expr_args_checked(conj, formal_params, args)
                .is_some_and(|subst| {
                    crate::verify_t1_cond::is_cond_proved(caller_state, &subst, caller_vmap)
                });
            if !ok {
                return false;
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn prove_call_forall_const_table(
    caller_state: &crate::verify_dbm::Dbm,
    qvar: LocalId,
    lo: &Expr,
    hi: &Expr,
    body: &Expr,
    formal_params: &[LocalId],
    args: &[Expr],
    caller_vmap: &FnVarMap,
) -> bool {
    if !is_zero_const(lo) {
        return false;
    }
    let idx_local = match &strip_lossless_int_cast(hi).kind {
        ExprKind::LengthGet { buf } => match buf.kind {
            ExprKind::Local(l) => l,
            _ => return false,
        },
        _ => return false,
    };
    let Some(p_idx) = formal_params.iter().position(|&p| p == idx_local) else {
        return false;
    };
    let Some(actual_buf) = args.get(p_idx) else {
        return false;
    };
    let ExprKind::Global(gid) = actual_buf.kind else {
        return false;
    };
    let Some(&(g_lo, g_hi)) = caller_vmap.global_elem_ranges.get(&gid) else {
        return false;
    };

    let mut body_conjuncts = Vec::new();
    collect_and_conjuncts(body, &mut body_conjuncts);
    if body_conjuncts.is_empty() {
        return false;
    }
    for c in body_conjuncts {
        let ExprKind::Bin { op, left, right } = &c.kind else {
            return false;
        };
        if !matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq) {
            return false;
        }
        let (eff_op, other_expr) = if is_idx_elem(left, idx_local, qvar) {
            (*op, right.as_ref())
        } else if is_idx_elem(right, idx_local, qvar) {
            let flipped = match op {
                BinOp::Lt => BinOp::Gt,
                BinOp::Le => BinOp::Ge,
                BinOp::Gt => BinOp::Lt,
                BinOp::Ge => BinOp::Le,
                BinOp::Eq => BinOp::Eq,
                _ => return false,
            };
            (flipped, left.as_ref())
        } else {
            return false;
        };
        if expr_mentions_local(other_expr, qvar) {
            return false;
        }
        let Some(subst_other) =
            crate::verify_v010::substitute_expr_args_checked(other_expr, formal_params, args)
        else {
            return false;
        };
        let Some((b_lo, b_hi)) =
            crate::verify_t1_eval::eval_interval(&subst_other, caller_state, caller_vmap)
        else {
            return false;
        };
        let satisfied = match eff_op {
            BinOp::Ge => g_lo >= b_hi,
            BinOp::Gt => g_lo > b_hi,
            BinOp::Le => g_hi <= b_lo,
            BinOp::Lt => g_hi < b_lo,
            BinOp::Eq => g_lo == g_hi && g_lo == b_lo && b_lo == b_hi,
            _ => false,
        };
        if !satisfied {
            return false;
        }
    }
    true
}

fn expr_mentions_local(e: &Expr, target: LocalId) -> bool {
    match &e.kind {
        ExprKind::Local(l) => *l == target,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. } => {
            expr_mentions_local(left, target) || expr_mentions_local(right, target)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::Old(arg) => expr_mentions_local(arg, target),
        ExprKind::IndexGet { buf, index, .. } => {
            expr_mentions_local(buf, target) || expr_mentions_local(index, target)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_mentions_local(cond, target)
                || expr_mentions_local(then_expr, target)
                || expr_mentions_local(else_expr, target)
        }
        ExprKind::Call { args, .. } => args.iter().any(|a| expr_mentions_local(a, target)),
        _ => false,
    }
}
