//! Pure expression, interval, linear-transfer, and condition evaluation helpers for `verify_t1.rs`.

use std::collections::BTreeSet;

use crate::ir::*;
use crate::types::{TaKind, Ty};
use crate::verify_dbm::{Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128};
use crate::verify_t1::{FnVarMap, LinVal};
use crate::verify_t15::eval_expr_tnum_dbm;

/// Prove `0 <= index < buf.length` from the closed DBM state!
pub(crate) fn prove_buf_index(state: &Dbm, buf: &Expr, index: &Expr, vmap: &FnVarMap) -> Option<String> {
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
    None
}

/// Evaluate linear form `x_var + off` with sound wrap-elimination lifting (`LLP 0017.005` §3.2).
pub(crate) fn eval_lin_expr(e: &Expr, state: &Dbm, vmap: &FnVarMap) -> Option<LinVal> {
    match &e.kind {
        ExprKind::LitI32(v) => Some(LinVal {
            var: 0,
            off: *v as i128,
        }),
        ExprKind::LitU32(v) => Some(LinVal {
            var: 0,
            off: *v as i128,
        }),
        ExprKind::LitI53(v) => Some(LinVal {
            var: 0,
            off: *v as i128,
        }),
        ExprKind::RangedCheck { expr, .. } => eval_lin_expr(expr, state, vmap),
        ExprKind::Local(l) => vmap.local_var.get(l).map(|&v| LinVal { var: v, off: 0 }),
        ExprKind::ResultVal => vmap.result_var.map(|v| LinVal { var: v, off: 0 }),
        ExprKind::FieldGet {
            base, field_idx, ..
        } => {
            if let ExprKind::Local(l) = base.kind {
                vmap.struct_field_var
                    .get(&(l, *field_idx))
                    .map(|&v| LinVal { var: v, off: 0 })
            } else {
                None
            }
        }
        ExprKind::UnionTag { base, .. } => {
            if let ExprKind::Local(l) = base.kind {
                vmap.union_tag_var.get(&l).map(|&v| LinVal { var: v, off: 0 })
            } else {
                None
            }
        }
        ExprKind::UnionFieldGet {
            base,
            arm_tag,
            field_idx,
            ..
        } => {
            if let ExprKind::Local(l) = base.kind {
                vmap.union_field_var
                    .get(&(l, *arm_tag, *field_idx))
                    .map(|&v| LinVal { var: v, off: 0 })
            } else {
                None
            }
        }
        ExprKind::Old(inner) => {
            if let ExprKind::Local(l) = inner.kind {
                vmap.old_local_var.get(&l).map(|&v| LinVal { var: v, off: 0 })
            } else {
                None
            }
        }
        ExprKind::LengthGet { buf } => {
            let bref = match buf.kind {
                ExprKind::Local(l) => BufRef::Local(l),
                ExprKind::Global(g) => BufRef::Global(g),
                _ => return None,
            };
            vmap.len_var.get(&bref).map(|&v| LinVal { var: v, off: 0 })
        }
        ExprKind::Cast { to, arg, .. } => {
            // Exact cast lifting: `i32(x)` is lossless when `x` already fits in target domain!
            let (lo, hi) = eval_interval(arg, state, vmap)?;
            let fits = match to {
                Ty::I32 => lo >= I32_MIN_128 && hi <= I32_MAX_128,
                Ty::U32 => lo >= 0 && hi <= U32_MAX_128,
                Ty::I53 => lo >= I53_MIN_128 && hi <= I53_MAX_128,
                _ => false,
            };
            if fits {
                eval_lin_expr(arg, state, vmap)
            } else {
                None
            }
        }
        ExprKind::Bin {
            op: BinOp::BitOr,
            left,
            right,
        } if matches!(right.kind, ExprKind::LitI32(0)) => {
            // JS/TS idiom `(expr) | 0`: ONLY lossless identity when `left` already fits in `i32`!
            // If `left` is a `u32` that may exceed `INT32_MAX`, `| 0` wraps negative.
            let (lo, hi) = eval_interval(left, state, vmap)?;
            if lo >= I32_MIN_128 && hi <= I32_MAX_128 {
                eval_lin_expr(left, state, vmap)
            } else {
                None
            }
        }
        ExprKind::Bin { op, left, right } if matches!(op, BinOp::Add | BinOp::Sub) => {
            let l_iv = eval_interval(left, state, vmap)?;
            let r_iv = eval_interval(right, state, vmap)?;
            let (res_lo, res_hi) = if *op == BinOp::Add {
                (l_iv.0 + r_iv.0, l_iv.1 + r_iv.1)
            } else {
                (l_iv.0 - r_iv.1, l_iv.1 - r_iv.0)
            };
            // Wrap-elimination check: only lift modulo arithmetic to ideal integer arithmetic when
            // the ideal result is proven inside the target type's representable range!
            let no_wrap = match e.ty {
                Ty::I32 => res_lo >= I32_MIN_128 && res_hi <= I32_MAX_128,
                Ty::U32 => res_lo >= 0 && res_hi <= U32_MAX_128,
                Ty::I53 => res_lo >= I53_MIN_128 && res_hi <= I53_MAX_128,
                _ => false,
            };
            if !no_wrap {
                return None;
            }
            let ll = eval_lin_expr(left, state, vmap)?;
            let rl = eval_lin_expr(right, state, vmap)?;
            if *op == BinOp::Add {
                if rl.var == 0 {
                    Some(LinVal {
                        var: ll.var,
                        off: ll.off + rl.off,
                    })
                } else if ll.var == 0 {
                    Some(LinVal {
                        var: rl.var,
                        off: ll.off + rl.off,
                    })
                } else {
                    None
                }
            } else if rl.var == 0 {
                Some(LinVal {
                    var: ll.var,
                    off: ll.off - rl.off,
                })
            } else if ll.var == rl.var {
                Some(LinVal {
                    var: 0,
                    off: ll.off - rl.off,
                })
            } else {
                None
            }
        }
        ExprKind::I53Bin {
            op, left, right, ..
        } if matches!(op, BinOp::Add | BinOp::Sub) => {
            // Checked `i53` arithmetic traps on overflow, so on any non-trapping continuation
            // the mathematical result equals ideal arithmetic!
            let ll = eval_lin_expr(left, state, vmap)?;
            let rl = eval_lin_expr(right, state, vmap)?;
            if *op == BinOp::Add {
                if rl.var == 0 {
                    Some(LinVal {
                        var: ll.var,
                        off: ll.off + rl.off,
                    })
                } else if ll.var == 0 {
                    Some(LinVal {
                        var: rl.var,
                        off: ll.off + rl.off,
                    })
                } else {
                    None
                }
            } else if rl.var == 0 {
                Some(LinVal {
                    var: ll.var,
                    off: ll.off - rl.off,
                })
            } else if ll.var == rl.var {
                Some(LinVal {
                    var: 0,
                    off: ll.off - rl.off,
                })
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Evaluate sound interval `[lo, hi]` over `i128` for integer expression `e`.
pub(crate) fn eval_interval(e: &Expr, state: &Dbm, vmap: &FnVarMap) -> Option<(i128, i128)> {
    let type_bounds = |ty: Ty| -> Option<(i128, i128)> {
        match ty {
            Ty::I32 => Some((I32_MIN_128, I32_MAX_128)),
            Ty::U32 => Some((0, U32_MAX_128)),
            Ty::I53 => Some((I53_MIN_128, I53_MAX_128)),
            _ => None,
        }
    };
    let intersect = |iv: Option<(i128, i128)>, r: Option<(i128, i128)>| match (iv, r) {
        (Some((a, b)), Some((c, d))) => { let (lo, hi) = (a.max(c), b.min(d)); (lo <= hi).then_some((lo, hi)) }
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    };
    match &e.kind {
        ExprKind::RangedCheck { expr, .. } => eval_interval(expr, state, vmap),
        ExprKind::LitI32(v) => Some((*v as i128, *v as i128)),
        ExprKind::LitU32(v) => Some((*v as i128, *v as i128)),
        ExprKind::LitI53(v) => Some((*v as i128, *v as i128)),
        ExprKind::Local(l) => {
            let &v = vmap.local_var.get(l)?;
            let (lo, hi) = state.bounds(v);
            let (tlo, thi) = type_bounds(e.ty)?;
            Some((lo.unwrap_or(tlo).max(tlo), hi.unwrap_or(thi).min(thi)))
        }
        ExprKind::ResultVal => {
            let v = vmap.result_var?;
            let (lo, hi) = state.bounds(v);
            let (tlo, thi) = type_bounds(e.ty)?;
            Some((lo.unwrap_or(tlo).max(tlo), hi.unwrap_or(thi).min(thi)))
        }
        ExprKind::FieldGet { base, struct_id, field_idx } => {
            let mut iv = type_bounds(e.ty);
            if let ExprKind::Local(l) = base.kind
                && let Some(&v) = vmap.struct_field_var.get(&(l, *field_idx))
            {
                let (lo, hi) = state.bounds(v);
                if let Some((tlo, thi)) = iv { iv = Some((lo.unwrap_or(tlo).max(tlo), hi.unwrap_or(thi).min(thi))); }
            }
            intersect(iv, vmap.struct_field_ranges.get(&(*struct_id, *field_idx)).copied())
        }
        ExprKind::UnionTag { base, .. } => {
            if let ExprKind::Local(l) = base.kind
                && let Some(&v) = vmap.union_tag_var.get(&l)
            {
                let (lo, hi) = state.bounds(v);
                let (tlo, thi) = type_bounds(e.ty)?;
                return Some((lo.unwrap_or(tlo).max(tlo), hi.unwrap_or(thi).min(thi)));
            }
            type_bounds(e.ty)
        }
        ExprKind::UnionFieldGet { base, arm_tag, struct_id, field_idx, .. } => {
            let mut iv = type_bounds(e.ty);
            if let ExprKind::Local(l) = base.kind
                && let Some(&v) = vmap.union_field_var.get(&(l, *arm_tag, *field_idx))
            {
                let (lo, hi) = state.bounds(v);
                if let Some((tlo, thi)) = iv { iv = Some((lo.unwrap_or(tlo).max(tlo), hi.unwrap_or(thi).min(thi))); }
            }
            intersect(iv, vmap.struct_field_ranges.get(&(*struct_id, *field_idx)).copied())
        }
        ExprKind::SlabAtField { range, .. } => intersect(type_bounds(e.ty), *range),
        ExprKind::Old(inner) => {
            if let ExprKind::Local(l) = inner.kind
                && let Some(&v) = vmap.old_local_var.get(&l)
            {
                let (lo, hi) = state.bounds(v);
                let (tlo, thi) = type_bounds(e.ty)?;
                return Some((lo.unwrap_or(tlo).max(tlo), hi.unwrap_or(thi).min(thi)));
            }
            type_bounds(e.ty)
        }
        ExprKind::LengthGet { buf } => {
            let bref = match buf.kind {
                ExprKind::Local(l) => BufRef::Local(l),
                ExprKind::Global(g) => BufRef::Global(g),
                _ => return Some((0, I32_MAX_128)),
            };
            if let Some(&lv) = vmap.len_var.get(&bref) {
                let (lo, hi) = state.bounds(lv);
                Some((lo.unwrap_or(0).max(0), hi.unwrap_or(I32_MAX_128).min(I32_MAX_128)))
            } else {
                Some((0, I32_MAX_128))
            }
        }
        ExprKind::Cast { to, arg, .. } => {
            let (tlo, thi) = type_bounds(*to)?;
            if let Some((lo, hi)) = eval_interval(arg, state, vmap)
                && lo >= tlo
                && hi <= thi
            {
                return Some((lo, hi));
            }
            Some((tlo, thi))
        }
        ExprKind::Un { op: UnOp::Neg, arg } => {
            let (tlo, thi) = type_bounds(e.ty)?;
            if let Some((lo, hi)) = eval_interval(arg, state, vmap) {
                let (nlo, nhi) = (-hi, -lo);
                if nlo >= tlo && nhi <= thi {
                    return Some((nlo, nhi));
                }
            }
            Some((tlo, thi))
        }
        ExprKind::Un { op: UnOp::BitNot, .. } if matches!(e.ty, Ty::I32 | Ty::U32) => {
            let tn = eval_expr_tnum_dbm(e, state, vmap);
            let (lo, hi) = if e.ty == Ty::U32 {
                let (a, b) = tn.u32_bounds();
                (a as i128, b as i128)
            } else {
                let (a, b) = tn.i32_bounds();
                (a as i128, b as i128)
            };
            Some((lo, hi))
        }
        ExprKind::Bin {
            op: BinOp::BitOr,
            left,
            right,
        } if matches!(right.kind, ExprKind::LitI32(0)) => {
            let (tlo, thi) = type_bounds(e.ty)?;
            if let Some((lo, hi)) = eval_interval(left, state, vmap)
                && lo >= I32_MIN_128
                && hi <= I32_MAX_128
            {
                return Some((lo, hi));
            }
            Some((tlo, thi))
        }
        ExprKind::Bin {
            op: BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl,
            ..
        } if matches!(e.ty, Ty::I32 | Ty::U32) => {
            let tn = eval_expr_tnum_dbm(e, state, vmap);
            let (lo, hi) = if e.ty == Ty::U32 {
                let (a, b) = tn.u32_bounds();
                (a as i128, b as i128)
            } else {
                let (a, b) = tn.i32_bounds();
                (a as i128, b as i128)
            };
            Some((lo, hi))
        }
        ExprKind::Bin {
            op: BinOp::UShr,
            left,
            right,
        } => {
            let (tlo, thi) = type_bounds(e.ty)?;
            let mut best = (tlo, thi);
            if matches!(e.ty, Ty::I32 | Ty::U32) {
                let tn = eval_expr_tnum_dbm(e, state, vmap);
                let (a, b) = if e.ty == Ty::U32 {
                    let (x, y) = tn.u32_bounds();
                    (x as i128, y as i128)
                } else {
                    let (x, y) = tn.i32_bounds();
                    (x as i128, y as i128)
                };
                best = (best.0.max(a), best.1.min(b));
            }
            if let Some((sh, sh2)) = eval_interval(right, state, vmap)
                && sh == sh2
                && (0..=31).contains(&sh)
                && let Some((lo, hi)) = eval_interval(left, state, vmap)
                && lo >= 0
                && hi <= U32_MAX_128
            {
                let (a, b) = (lo >> (sh as u32), hi >> (sh as u32));
                best = (best.0.max(a), best.1.min(b));
            }
            if best.0 <= best.1 {
                Some(best)
            } else {
                Some((tlo, thi))
            }
        }
        ExprKind::Bin {
            op: BinOp::Shr,
            left,
            right,
        } => {
            let (tlo, thi) = type_bounds(e.ty)?;
            // Soundness: signed right shift reinterprets its LHS as signed 32-bit `i32` FIRST!
            // Only apply monotonic shift bounds when `left` fits losslessly in `[I32_MIN, I32_MAX]`.
            if let Some((sh, sh2)) = eval_interval(right, state, vmap)
                && sh == sh2
                && (0..=31).contains(&sh)
                && let Some((lo, hi)) = eval_interval(left, state, vmap)
                && lo >= I32_MIN_128
                && hi <= I32_MAX_128
            {
                let slo = ((lo as i32) >> (sh as u32)) as i128;
                let shi = ((hi as i32) >> (sh as u32)) as i128;
                return Some((slo.min(shi), slo.max(shi)));
            }
            Some((tlo, thi))
        }
        ExprKind::Bin { op, left, right } if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul) => {
            let (tlo, thi) = type_bounds(e.ty)?;
            // If `left - right` is a DBM difference `x_a - x_b`, use the tighter relational bound!
            if *op == BinOp::Sub
                && let (Some(ll), Some(rl)) =
                    (eval_lin_expr(left, state, vmap), eval_lin_expr(right, state, vmap))
            {
                let d_hi = state.diff_upper(ll.var, rl.var).map(|c| c + ll.off - rl.off);
                let d_lo = state.diff_upper(rl.var, ll.var).map(|c| -(c + rl.off - ll.off));
                if let (Some(lo), Some(hi)) = (d_lo, d_hi)
                    && lo >= tlo
                    && hi <= thi
                {
                    return Some((lo, hi));
                }
            }
            if let (Some((ll, lh)), Some((rl, rh))) =
                (eval_interval(left, state, vmap), eval_interval(right, state, vmap))
            {
                let (lo, hi) = match op {
                    BinOp::Add => (ll + rl, lh + rh),
                    BinOp::Sub => (ll - rh, lh - rl),
                    BinOp::Mul => {
                        let c = [ll * rl, ll * rh, lh * rl, lh * rh];
                        (*c.iter().min().unwrap(), *c.iter().max().unwrap())
                    }
                    _ => unreachable!(),
                };
                if lo >= tlo && hi <= thi {
                    return Some((lo, hi));
                }
            }
            Some((tlo, thi))
        }
        ExprKind::I53Bin {
            op,
            left,
            right,
            spec_exact,
            ..
        } => {
            if let Some((lo, hi)) = eval_i53_bin_range(*op, left, right, state, vmap) {
                if *spec_exact {
                    Some((lo, hi))
                } else if let Some((tlo, thi)) = type_bounds(e.ty) {
                    Some((lo.max(tlo), hi.min(thi)))
                } else {
                    Some((lo, hi))
                }
            } else {
                type_bounds(e.ty)
            }
        }
        ExprKind::IndexGet { buf, .. } => match buf.ty {
            Ty::TypedArray(TaKind::U8) | Ty::BytesView | Ty::StrSlice => Some((0, 255)),
            Ty::TypedArray(TaKind::I8) => Some((-128, 127)),
            Ty::TypedArray(TaKind::U16) => Some((0, 65535)),
            Ty::TypedArray(TaKind::I16) => Some((-32768, 32767)),
            _ => type_bounds(e.ty),
        },
        ExprKind::Math { op, args } if e.ty.is_int() => match op {
            MathOp::Min if args.len() == 2 => {
                let (al, ah) = eval_interval(&args[0], state, vmap)?;
                let (bl, bh) = eval_interval(&args[1], state, vmap)?;
                Some((al.min(bl), ah.min(bh)))
            }
            MathOp::Max if args.len() == 2 => {
                let (al, ah) = eval_interval(&args[0], state, vmap)?;
                let (bl, bh) = eval_interval(&args[1], state, vmap)?;
                Some((al.max(bl), ah.max(bh)))
            }
            MathOp::Abs if args.len() == 1 => {
                let (al, ah) = eval_interval(&args[0], state, vmap)?;
                let lo = if al <= 0 && ah >= 0 { 0 } else { al.abs().min(ah.abs()) };
                let hi = al.abs().max(ah.abs());
                let (_, thi) = type_bounds(e.ty)?;
                Some((lo, hi.min(thi)))
            }
            _ => type_bounds(e.ty),
        },
        ExprKind::IntDiv {
            op, left, right, ..
        } => {
            if let (Some((ll, lh)), Some((rl, rh))) =
                (eval_interval(left, state, vmap), eval_interval(right, state, vmap))
                && (rl > 0 || rh < 0)
            {
                let (tlo, thi) = type_bounds(e.ty)?;
                let (lo, hi) = match op {
                    IntDivOp::CheckedIdiv | IntDivOp::CheckedUdiv | IntDivOp::CheckedI53Div => {
                        let c = [ll / rl, ll / rh, lh / rl, lh / rh];
                        (*c.iter().min().unwrap(), *c.iter().max().unwrap())
                    }
                    IntDivOp::CheckedImod | IntDivOp::CheckedUmod | IntDivOp::CheckedI53Mod => {
                        let m = rl.abs().max(rh.abs()) - 1;
                        if ll >= 0 {
                            (0, lh.min(m))
                        } else if lh <= 0 {
                            (ll.max(-m), 0)
                        } else {
                            (ll.max(-m), lh.min(m))
                        }
                    }
                };
                return Some((lo.max(tlo), hi.min(thi)));
            }
            type_bounds(e.ty)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            let st = refine_cond(state, cond, true, vmap);
            let sf = refine_cond(state, cond, false, vmap);
            let a = if st.is_bottom() {
                None
            } else {
                eval_interval(then_expr, &st, vmap)
            };
            let b = if sf.is_bottom() {
                None
            } else {
                eval_interval(else_expr, &sf, vmap)
            };
            match (a, b) {
                (Some((al, ah)), Some((bl, bh))) => Some((al.min(bl), ah.max(bh))),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => type_bounds(e.ty),
            }
        }
        ExprKind::BinaryRead { kind, .. } => match kind {
            BinaryKind::U16 | BinaryKind::U16BE => Some((0, 65535)),
            BinaryKind::I16 | BinaryKind::I16BE => Some((-32768, 32767)),
            BinaryKind::I32 | BinaryKind::I32BE => Some((I32_MIN_128, I32_MAX_128)),
            BinaryKind::U32 | BinaryKind::U32BE => Some((0, U32_MAX_128)),
            _ => type_bounds(e.ty),
        },
        _ => type_bounds(e.ty),
    }
}

pub(crate) fn eval_i53_bin_range(
    op: BinOp,
    left: &Expr,
    right: &Expr,
    state: &Dbm,
    vmap: &FnVarMap,
) -> Option<(i128, i128)> {
    // Use relational DBM difference when `left - right` is a tracked difference `x - y`!
    if op == BinOp::Sub
        && let (Some(ll), Some(rl)) = (eval_lin_expr(left, state, vmap), eval_lin_expr(right, state, vmap))
    {
        let d_hi = state.diff_upper(ll.var, rl.var).map(|c| c + ll.off - rl.off);
        let d_lo = state.diff_upper(rl.var, ll.var).map(|c| -(c + rl.off - ll.off));
        if let (Some(lo), Some(hi)) = (d_lo, d_hi) {
            return Some((lo, hi));
        }
    }
    let (ll, lh) = eval_interval(left, state, vmap)?;
    let (rl, rh) = eval_interval(right, state, vmap)?;
    match op {
        BinOp::Add => Some((ll + rl, lh + rh)),
        BinOp::Sub => Some((ll - rh, lh - rl)),
        BinOp::Mul => {
            let c = [ll * rl, ll * rh, lh * rl, lh * rh];
            Some((*c.iter().min().unwrap(), *c.iter().max().unwrap()))
        }
        _ => None,
    }
}

fn collect_minmax_leaves(e: &Expr, target: MathOp) -> Vec<&Expr> {
    if let ExprKind::Math { op, args } = &e.kind
        && *op == target
        && args.len() == 2
    {
        let mut v = collect_minmax_leaves(&args[0], target);
        v.extend(collect_minmax_leaves(&args[1], target));
        return v;
    }
    vec![e]
}

/// Apply scalar/buffer assignment `dst = rhs` to DBM (including ternary join and binary-search midpoint!).
pub(crate) fn apply_assign(state: &mut Dbm, dst: LocalId, rhs: &Expr, vmap: &FnVarMap) {
    if state.is_bottom() {
        return;
    }
    // If assigning a fresh buffer with known length (`new TypedArray(len)`), bind `Len(dst)`.
    if let Some(&lv) = vmap.len_var.get(&BufRef::Local(dst)) {
        match &rhs.kind {
            ExprKind::NewTypedArray { len, .. } => {
                if let Some(lin) = eval_lin_expr(len, state, vmap) {
                    state.assign_var_plus_const(lv, lin.var, lin.off);
                    state.add_range(lv, 0, I32_MAX_128);
                } else {
                    state.assign_interval(lv, Some(0), Some(I32_MAX_128));
                }
            }
            ExprKind::Local(src) => {
                if let Some(&slv) = vmap.len_var.get(&BufRef::Local(*src)) {
                    state.assign_var_plus_const(lv, slv, 0);
                } else {
                    state.assign_interval(lv, Some(0), Some(I32_MAX_128));
                }
            }
            ExprKind::Subarray { start, end, .. } | ExprKind::StrSlice { start, end, .. } => {
                crate::verify_summary::apply_subarray_len(state, lv, start, end, vmap);
            }
            ExprKind::OpenSlab { .. } | ExprKind::SlabAtField { .. } => {
                state.assign_interval(lv, Some(0), Some(I32_MAX_128));
            }
            _ => state.assign_interval(lv, Some(0), Some(I32_MAX_128)),
        }
        return;
    }

    // POD struct SROA assignment (`const c = { pos: p, end: n }` or `c = c2`).
    if vmap.struct_field_var.keys().any(|&(l, _)| l == dst) {
        let field_vars: Vec<(usize, usize)> = vmap
            .struct_field_var
            .iter()
            .filter_map(|(&(l, fi), &v)| (l == dst).then_some((fi, v)))
            .collect();
        match &rhs.kind {
            ExprKind::StructLit { fields, .. } => {
                // Compute all RHS linear terms / intervals BEFORE mutating any field of `dst`.
                let mut updates = Vec::with_capacity(field_vars.len());
                for (fi, fv) in field_vars {
                    if let Some(fe) = fields.get(fi) {
                        let lin = eval_lin_expr(fe, state, vmap);
                        let iv = eval_interval(fe, state, vmap);
                        updates.push((fv, lin, iv));
                    }
                }
                crate::verify_t1_loops::apply_parallel_field_updates(state, &updates);
            }
            ExprKind::Local(src) if *src != dst => {
                for (fi, fv) in field_vars {
                    if let Some(&sfv) = vmap.struct_field_var.get(&(*src, fi)) {
                        state.assign_var_plus_const(fv, sfv, 0);
                    } else {
                        state.forget(fv);
                    }
                }
            }
            _ => {
                let sid = vmap.local_struct_id.get(&dst).copied();
                for (fi, fv) in field_vars {
                    state.forget(fv);
                    if let Some((lo, hi)) = sid.and_then(|s| vmap.struct_field_ranges.get(&(s, fi)).copied()) {
                        state.add_range(fv, lo, hi);
                    }
                }
            }
        }
        return;
    }

    // Discriminated union SROA assignment (tracks tag + per-arm integer fields).
    if vmap.union_tag_var.contains_key(&dst) {
        crate::verify_t1_loops::apply_union_assign(state, dst, rhs, vmap);
        return;
    }

    let Some(&dv) = vmap.local_var.get(&dst) else {
        return;
    };

    // Relational integer `Math.min(a, b)` / `Math.max(a, b)` assignment (supports nested variadic folds!):
    if let ExprKind::Math { op: MathOp::Min | MathOp::Max, args } = &rhs.kind
        && rhs.ty.is_int()
        && args.len() == 2
    {
        let mut s_a = state.clone();
        let mut s_b = state.clone();
        apply_assign(&mut s_a, dst, &args[0], vmap);
        apply_assign(&mut s_b, dst, &args[1], vmap);
        let mut joined = s_a.join(&s_b);
        if let ExprKind::Math { op: MathOp::Min, .. } = &rhs.kind {
            for leaf in collect_minmax_leaves(rhs, MathOp::Min) {
                if let Some(lv) = eval_lin_expr(leaf, state, vmap) && lv.var != dv {
                    joined.add_diff(dv, lv.var, lv.off);
                }
            }
        } else {
            for leaf in collect_minmax_leaves(rhs, MathOp::Max) {
                if let Some(lv) = eval_lin_expr(leaf, state, vmap) && lv.var != dv {
                    joined.add_diff(lv.var, dv, -lv.off);
                }
            }
        }
        *state = joined;
        return;
    }

    // Exact ternary assignment: `dst = cond ? a : b` -> join(assign(then), assign(else))!
    if let ExprKind::Ternary {
        cond,
        then_expr,
        else_expr,
    } = &rhs.kind
    {
        let mut s_t = refine_cond(state, cond, true, vmap);
        let mut s_f = refine_cond(state, cond, false, vmap);
        apply_assign(&mut s_t, dst, then_expr, vmap);
        apply_assign(&mut s_f, dst, else_expr, vmap);
        *state = s_t.join(&s_f);
        return;
    }

    // Binary-search midpoint pattern: `lo + ((hi - lo) >> 1)` or `lo + ((hi - lo) >>> 1)`!
    // When `lo < hi` and `0 <= lo <= hi <= I32_MAX`, `lo_old <= mid <= hi_old - 1` holds unconditionally.
    // Compute pre-state relational bounds BEFORE forgetting `dv` so self-assignment (`hi = lo + ((hi - lo) >> 1)`)
    // NEVER adds `hi - hi <= -1` (which would unsoundly collapse a reachable state to `⊥`)!
    if let Some((lo_v, hi_v)) = recognize_midpoint(rhs, state, vmap) {
        let old = state.clone();
        let mut next = state.clone();
        next.forget(dv);
        let n = next.len();
        for k in 0..n {
            if k == dv {
                continue;
            }
            // `k - dv <= k - lo_old` since `lo_old <= dv`.
            if let Some(c) = old.diff_upper(k, lo_v) {
                next.add_diff(k, dv, c);
            }
            // `dv - k <= (hi_old - 1) - k` since `dv <= hi_old - 1`.
            if let Some(c) = old.diff_upper(hi_v, k) {
                next.add_diff(dv, k, c - 1);
            }
        }
        *state = next;
        return;
    }

    // Exact linear assignment `dst = src + off` (or constant `dst = c`).
    if let Some(lv) = eval_lin_expr(rhs, state, vmap) {
        if lv.var == 0 {
            state.assign_const(dv, lv.off);
        } else {
            state.assign_var_plus_const(dv, lv.var, lv.off);
        }
        return;
    }

    // Relational interval-offset assignment: `dst = (src + off) ± expr_in_[lo, hi]` with no wrap!
    // Soundly preserves `src + off + lo <= dst <= src + off + hi` (e.g. cursor `pos = pos + 2 + frameLen`).
    if let Some((src_v, delta_lo, delta_hi)) = extract_var_plus_interval(rhs, state, vmap) {
        if dv == src_v {
            // In-place shift by `[delta_lo, delta_hi]`:
            // `x' - k <= (x - k) + delta_hi`, and `k - x' <= (k - x) - delta_lo`.
            let old = state.clone();
            state.forget(dv);
            let n = state.len();
            for k in 0..n {
                if k == dv {
                    continue;
                }
                if let Some(d_out) = old.diff_upper(dv, k) {
                    state.add_diff(dv, k, d_out + delta_hi);
                }
                if let Some(d_in) = old.diff_upper(k, dv) {
                    state.add_diff(k, dv, d_in - delta_lo);
                }
            }
        } else {
            state.forget(dv);
            state.add_diff(src_v, dv, -delta_lo);
            state.add_diff(dv, src_v, delta_hi);
        }
        return;
    }

    // General interval assignment fallback.
    if let Some((lo, hi)) = eval_interval(rhs, state, vmap) {
        state.assign_interval(dv, Some(lo), Some(hi));
    } else {
        state.forget(dv);
    }
}

/// Extract `(src_var, delta_lo, delta_hi)` for `src + off ± expr` when no wrap can occur.
fn extract_var_plus_interval(
    rhs: &Expr,
    state: &Dbm,
    vmap: &FnVarMap,
) -> Option<(usize, i128, i128)> {
    let inner = match &rhs.kind {
        ExprKind::Bin {
            op: BinOp::BitOr,
            left,
            right,
        } if matches!(right.kind, ExprKind::LitI32(0)) => left.as_ref(),
        _ => rhs,
    };
    let (op, left, right) = match &inner.kind {
        ExprKind::Bin { op, left, right } if matches!(op, BinOp::Add | BinOp::Sub) => {
            (*op, left.as_ref(), right.as_ref())
        }
        ExprKind::I53Bin {
            op, left, right, ..
        } if matches!(op, BinOp::Add | BinOp::Sub) => (*op, left.as_ref(), right.as_ref()),
        _ => return None,
    };
    let try_side = |lin_e: &Expr, iv_e: &Expr, is_sub: bool| -> Option<(usize, i128, i128)> {
        let lv = eval_lin_expr(lin_e, state, vmap)?;
        if lv.var == 0 {
            return None;
        }
        let (ilo, ihi) = eval_interval(iv_e, state, vmap)?;
        let (dlo, dhi) = if is_sub {
            (lv.off - ihi, lv.off - ilo)
        } else {
            (lv.off + ilo, lv.off + ihi)
        };
        let (vlo, vhi) = state.bounds(lv.var);
        let (vlo, vhi) = (vlo?, vhi?);
        let (rlo, rhi) = (vlo + dlo, vhi + dhi);
        let no_wrap = match inner.ty {
            Ty::I32 => rlo >= I32_MIN_128 && rhi <= I32_MAX_128,
            Ty::U32 => rlo >= 0 && rhi <= U32_MAX_128,
            Ty::I53 => rlo >= I53_MIN_128 && rhi <= I53_MAX_128,
            _ => false,
        };
        no_wrap.then_some((lv.var, dlo, dhi))
    };
    if let Some(res) = try_side(left, right, op == BinOp::Sub) {
        return Some(res);
    }
    if op == BinOp::Add {
        return try_side(right, left, false);
    }
    None
}

/// Recognize `lo + ((hi - lo) >> 1)` / `lo + ((hi - lo) >>> 1)` when `0 <= lo < hi <= I32_MAX`.
fn recognize_midpoint(rhs: &Expr, state: &Dbm, vmap: &FnVarMap) -> Option<(usize, usize)> {
    let (left, right) = match &rhs.kind {
        ExprKind::Bin {
            op: BinOp::Add,
            left,
            right,
        }
        | ExprKind::I53Bin {
            op: BinOp::Add,
            left,
            right,
            ..
        } => (left.as_ref(), right.as_ref()),
        _ => return None,
    };
    let ExprKind::Local(lo_l) = left.kind else {
        return None;
    };
    let &lo_v = vmap.local_var.get(&lo_l)?;
    let ExprKind::Bin {
        op: BinOp::Shr | BinOp::UShr,
        left: diff_e,
        right: sh_e,
    } = &right.kind
    else {
        return None;
    };
    let is_shift1 = matches!(sh_e.kind, ExprKind::LitI32(1) | ExprKind::LitU32(1));
    if !is_shift1 {
        return None;
    }
    let (hi_e, lo_e2) = match &diff_e.kind {
        ExprKind::Bin {
            op: BinOp::Sub,
            left: hi_e,
            right: lo_e2,
        }
        | ExprKind::I53Bin {
            op: BinOp::Sub,
            left: hi_e,
            right: lo_e2,
            ..
        } => (hi_e.as_ref(), lo_e2.as_ref()),
        _ => return None,
    };
    let ExprKind::Local(hi_l) = hi_e.kind else {
        return None;
    };
    let ExprKind::Local(lo_l2) = lo_e2.kind else {
        return None;
    };
    if lo_l2 != lo_l {
        return None;
    }
    let &hi_v = vmap.local_var.get(&hi_l)?;
    // Verify `0 <= lo < hi <= I32_MAX` so `hi - lo >= 1` and cannot overflow `i32`.
    let lo_min = state.bounds(lo_v).0?;
    let hi_max = state.bounds(hi_v).1?;
    let diff_lo_hi = state.diff_upper(lo_v, hi_v)?;
    if lo_min >= 0 && hi_max <= I32_MAX_128 && diff_lo_hi <= -1 {
        Some((lo_v, hi_v))
    } else {
        None
    }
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
        _ => state.clone(),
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
        ExprKind::Un { arg, .. } | ExprKind::Cast { arg, .. } | ExprKind::Old(arg) | ExprKind::RangedCheck { expr: arg, .. } => {
            e_cond_mentions_result(arg)
        }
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

pub(crate) fn havoc_push_effects(state: &mut Dbm, e: &Expr, vmap: &FnVarMap) {
    match &e.kind {
        ExprKind::ValueArrayPush { arr, value } => {
            havoc_push_effects(state, arr, vmap);
            havoc_push_effects(state, value, vmap);
            if let ExprKind::Local(l) = arr.kind
                && let Some(&lv) = vmap.len_var.get(&BufRef::Local(l))
            {
                state.assign_interval(lv, Some(0), Some(I32_MAX_128));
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
        } => {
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
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        }
        | ExprKind::RangedCheck { expr: arg, .. } => havoc_push_effects(state, arg, vmap),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            havoc_push_effects(state, cond, vmap);
            havoc_push_effects(state, then_expr, vmap);
            havoc_push_effects(state, else_expr, vmap);
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            havoc_push_effects(state, base, vmap);
            havoc_push_effects(state, start, vmap);
            havoc_push_effects(state, end, vmap);
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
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
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                collect_pushed_locals_expr(buf, out);
                collect_pushed_locals_expr(index, out);
                collect_pushed_locals_expr(value, out);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                collect_pushed_locals_expr(buf, out);
                collect_pushed_locals_expr(offset, out);
                collect_pushed_locals_expr(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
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
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_assigned_locals(&a.body, out);
                }
                collect_assigned_locals(default_body, out);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                collect_pushed_locals_expr(scrutinee, out);
                for (_, b) in arms {
                    collect_assigned_locals(b, out);
                }
                collect_assigned_locals(default_body, out);
            }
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
        } => {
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
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        }
        | ExprKind::RangedCheck { expr: arg, .. } => collect_pushed_locals_expr(arg, out),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_pushed_locals_expr(cond, out);
            collect_pushed_locals_expr(then_expr, out);
            collect_pushed_locals_expr(else_expr, out);
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            collect_pushed_locals_expr(base, out);
            collect_pushed_locals_expr(start, out);
            collect_pushed_locals_expr(end, out);
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                collect_pushed_locals_expr(a, out);
            }
        }
        _ => {}
    }
}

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
