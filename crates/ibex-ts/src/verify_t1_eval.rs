//! Pure expression, interval, linear-transfer, and condition evaluation helpers for `verify_t1.rs`.

use crate::ir::*;
use crate::types::{TaKind, Ty};
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, I64_MAX_128, I64_MIN_128,
    U32_MAX_128, U64_MAX_128,
};
use crate::verify_t1::{FnVarMap, LinVal};
use crate::verify_t15::eval_expr_tnum_dbm;

pub(crate) use crate::verify_t1_cond::*;

pub(crate) fn eval_lin_expr(e: &Expr, state: &Dbm, vmap: &FnVarMap) -> Option<LinVal> {
    if crate::verify_v010::expr_has_va_havoc(e) {
        return None;
    }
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
        ExprKind::LitI64(v) => Some(LinVal {
            var: 0,
            off: *v as i128,
        }),
        ExprKind::LitU64(v) => Some(LinVal {
            var: 0,
            off: *v as i128,
        }),
        ExprKind::RangedCheck { expr, .. } => eval_lin_expr(expr, state, vmap),
        ExprKind::Local(l) => vmap.local_var.get(l).map(|&v| LinVal { var: v, off: 0 }),
        ExprKind::ResultVal => vmap.result_var.map(|v| LinVal { var: v, off: 0 }),
        ExprKind::FieldGet {
            base, field_idx, ..
        } => match base.kind {
            ExprKind::Local(l) => vmap
                .struct_field_var
                .get(&(l, *field_idx))
                .map(|&v| LinVal { var: v, off: 0 }),
            ExprKind::ResultVal => vmap
                .result_field_vars
                .get(field_idx)
                .map(|&v| LinVal { var: v, off: 0 }),
            _ => None,
        },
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
            if let Ty::FixedArray(_, n) = buf.ty {
                return Some(LinVal {
                    var: 0,
                    off: n as i128,
                });
            }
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
                Ty::I64 => res_lo >= I64_MIN_128 && res_hi <= I64_MAX_128,
                Ty::U64 => res_lo >= 0 && res_hi <= U64_MAX_128,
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
            Ty::I64 => Some((I64_MIN_128, I64_MAX_128)),
            Ty::U64 => Some((0, U64_MAX_128)),
            _ => None,
        }
    };
    let intersect = |iv: Option<(i128, i128)>, r: Option<(i128, i128)>| match (iv, r) {
        (Some((a, b)), Some((c, d))) => { let (lo, hi) = (a.max(c), b.min(d)); (lo <= hi).then_some((lo, hi)) }
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    };
    let clamp_bounds = |lo: Option<i128>, hi: Option<i128>, tlo: i128, thi: i128| -> (i128, i128) {
        let cl = lo.unwrap_or(tlo).max(tlo);
        let ch = hi.unwrap_or(thi).min(thi);
        if cl <= ch { (cl, ch) } else { (tlo, thi) }
    };
    match &e.kind {
        ExprKind::RangedCheck {
            expr,
            lo,
            hi,
            runtime_checked,
            ..
        } => {
            let inner = eval_interval(expr, state, vmap);
            if *runtime_checked {
                intersect(inner, Some((*lo, *hi)))
            } else {
                inner
            }
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            crate::verify_v010::eval_clamp_interval(val, lo, hi, state, vmap)
        }
        ExprKind::LitI32(v) => Some((*v as i128, *v as i128)),
        ExprKind::LitU32(v) => Some((*v as i128, *v as i128)),
        ExprKind::LitI53(v) => Some((*v as i128, *v as i128)),
        ExprKind::LitI64(v) => Some((*v as i128, *v as i128)),
        ExprKind::LitU64(v) => Some((*v as i128, *v as i128)),
        ExprKind::Local(l) => {
            let &v = vmap.local_var.get(l)?;
            let (lo, hi) = state.bounds(v);
            let (tlo, thi) = type_bounds(e.ty)?;
            Some(clamp_bounds(lo, hi, tlo, thi))
        }
        ExprKind::Global(g) => intersect(type_bounds(e.ty), vmap.global_ranges.get(g).copied()),
        ExprKind::ResultVal => {
            let v = vmap.result_var?;
            let (lo, hi) = state.bounds(v);
            let (tlo, thi) = type_bounds(e.ty)?;
            Some(clamp_bounds(lo, hi, tlo, thi))
        }
        ExprKind::FieldGet { base, struct_id, field_idx } => {
            let mut iv = type_bounds(e.ty);
            let dbm_v = match base.kind {
                ExprKind::Local(l) => vmap.struct_field_var.get(&(l, *field_idx)).copied(),
                ExprKind::ResultVal => vmap.result_field_vars.get(field_idx).copied(),
                _ => None,
            };
            if let Some(v) = dbm_v {
                let (lo, hi) = state.bounds(v);
                if let Some((tlo, thi)) = iv { iv = Some(clamp_bounds(lo, hi, tlo, thi)); }
            }
            intersect(iv, vmap.struct_field_ranges.get(&(*struct_id, *field_idx)).copied())
        }
        ExprKind::UnionTag { base, .. } => {
            if let ExprKind::Local(l) = base.kind
                && let Some(&v) = vmap.union_tag_var.get(&l)
            {
                let (lo, hi) = state.bounds(v);
                let (tlo, thi) = type_bounds(e.ty)?;
                return Some(clamp_bounds(lo, hi, tlo, thi));
            }
            type_bounds(e.ty)
        }
        ExprKind::UnionFieldGet { base, arm_tag, struct_id, field_idx, .. } => {
            let mut iv = type_bounds(e.ty);
            if let ExprKind::Local(l) = base.kind
                && let Some(&v) = vmap.union_field_var.get(&(l, *arm_tag, *field_idx))
            {
                let (lo, hi) = state.bounds(v);
                if let Some((tlo, thi)) = iv { iv = Some(clamp_bounds(lo, hi, tlo, thi)); }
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
                return Some(clamp_bounds(lo, hi, tlo, thi));
            }
            type_bounds(e.ty)
        }
        ExprKind::LengthGet { buf } => {
            if let Ty::FixedArray(_, n) = buf.ty {
                return Some((n as i128, n as i128));
            }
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
            let r_state = if crate::verify_v010::expr_has_va_havoc(left) {
                let mut h = state.clone();
                crate::verify_v010::havoc_push_effects(&mut h, left, vmap);
                std::borrow::Cow::Owned(h)
            } else {
                std::borrow::Cow::Borrowed(state)
            };
            if let Some((sh, sh2)) = eval_interval(right, &r_state, vmap)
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
            let r_state = if crate::verify_v010::expr_has_va_havoc(left) {
                let mut h = state.clone();
                crate::verify_v010::havoc_push_effects(&mut h, left, vmap);
                std::borrow::Cow::Owned(h)
            } else {
                std::borrow::Cow::Borrowed(state)
            };
            if let Some((sh, sh2)) = eval_interval(right, &r_state, vmap)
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
                && !crate::verify_v010::expr_has_va_havoc(left)
                && !crate::verify_v010::expr_has_va_havoc(right)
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
            let r_state = if crate::verify_v010::expr_has_va_havoc(left) {
                let mut h = state.clone();
                crate::verify_v010::havoc_push_effects(&mut h, left, vmap);
                std::borrow::Cow::Owned(h)
            } else {
                std::borrow::Cow::Borrowed(state)
            };
            if let (Some((ll, lh)), Some((rl, rh))) =
                (eval_interval(left, state, vmap), eval_interval(right, &r_state, vmap))
            {
                let res = match op {
                    BinOp::Add => ll.checked_add(rl).zip(lh.checked_add(rh)),
                    BinOp::Sub => ll.checked_sub(rh).zip(lh.checked_sub(rl)),
                    BinOp::Mul => (|| {
                        let c = [
                            ll.checked_mul(rl)?,
                            ll.checked_mul(rh)?,
                            lh.checked_mul(rl)?,
                            lh.checked_mul(rh)?,
                        ];
                        Some((*c.iter().min().unwrap(), *c.iter().max().unwrap()))
                    })(),
                    _ => unreachable!(),
                };
                if let Some((lo, hi)) = res
                    && lo >= tlo
                    && hi <= thi
                {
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
            } else if *spec_exact {
                // Soundness (LLP 0020.016): mathematical contract expressions whose intermediate
                // range overflows `i128` MUST remain unknown (`None`), never clamped to `type_bounds`!
                None
            } else {
                type_bounds(e.ty)
            }
        }
        ExprKind::SimdOp { op, .. } => match op {
            SimdOp::U8x16Lane(_) => Some((0, 255)),
            SimdOp::U8x16Bitmask => Some((0, 65535)),
            _ => type_bounds(e.ty),
        },
        ExprKind::IndexGet { buf, .. } => {
            let base = match buf.ty {
                Ty::TypedArray(TaKind::U8) | Ty::BytesView | Ty::StrSlice => Some((0, 255)),
                Ty::TypedArray(TaKind::I8) => Some((-128, 127)),
                Ty::TypedArray(TaKind::U16) => Some((0, 65535)),
                Ty::TypedArray(TaKind::I16) => Some((-32768, 32767)),
                _ => type_bounds(e.ty),
            }?;
            if let ExprKind::Global(gid) = buf.kind
                && let Some(&(glo, ghi)) = vmap.global_elem_ranges.get(&gid)
            {
                let lo = base.0.max(glo);
                let hi = base.1.min(ghi);
                if lo <= hi {
                    return Some((lo, hi));
                }
            }
            if let ExprKind::Local(idx_l) = buf.kind
                && let Some(fact) = vmap.elem_ranges.get(&idx_l)
            {
                let (mut lo, mut hi) = base;
                for l in &fact.lowers {
                    if l.var == 0 {
                        lo = lo.max(l.off);
                    } else if let (Some(v_lo), _) = state.bounds(l.var)
                        && let Some(b) = v_lo.checked_add(l.off)
                    {
                        lo = lo.max(b);
                    }
                }
                for u in &fact.uppers {
                    if u.var == 0 {
                        hi = hi.min(u.off);
                    } else if let (_, Some(v_hi)) = state.bounds(u.var)
                        && let Some(b) = v_hi.checked_add(u.off)
                    {
                        hi = hi.min(b);
                    }
                }
                if lo <= hi {
                    return Some((lo, hi));
                }
            }
            Some(base)
        }
        ExprKind::Math { op, args } if e.ty.is_int() => match op {
            MathOp::Min if args.len() == 2 => {
                let (al, ah) = eval_interval(&args[0], state, vmap)?;
                let mut rs = state.clone();
                crate::verify_v010::havoc_push_effects(&mut rs, &args[0], vmap);
                let (bl, bh) = eval_interval(&args[1], &rs, vmap)?;
                Some((al.min(bl), ah.min(bh)))
            }
            MathOp::Max if args.len() == 2 => {
                let (al, ah) = eval_interval(&args[0], state, vmap)?;
                let mut rs = state.clone();
                crate::verify_v010::havoc_push_effects(&mut rs, &args[0], vmap);
                let (bl, bh) = eval_interval(&args[1], &rs, vmap)?;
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
            let r_state = if crate::verify_v010::expr_has_va_havoc(left) {
                let mut h = state.clone();
                crate::verify_v010::havoc_push_effects(&mut h, left, vmap);
                std::borrow::Cow::Owned(h)
            } else {
                std::borrow::Cow::Borrowed(state)
            };
            if let (Some((ll, lh)), Some((rl, rh))) =
                (eval_interval(left, state, vmap), eval_interval(right, &r_state, vmap))
                && (rl > 0 || rh < 0)
            {
                let (tlo, thi) = type_bounds(e.ty)?;
                let (lo, hi) = match op {
                    IntDivOp::CheckedIdiv
                    | IntDivOp::CheckedUdiv
                    | IntDivOp::CheckedI53Div
                    | IntDivOp::CheckedI64Div
                    | IntDivOp::CheckedU64Div => {
                        let c = [ll / rl, ll / rh, lh / rl, lh / rh];
                        (*c.iter().min().unwrap(), *c.iter().max().unwrap())
                    }
                    IntDivOp::CheckedImod
                    | IntDivOp::CheckedUmod
                    | IntDivOp::CheckedI53Mod
                    | IntDivOp::CheckedI64Mod
                    | IntDivOp::CheckedU64Mod => {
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
            let st = crate::verify_v010::refine_cond_after_havoc(state, cond, true, vmap);
            let sf = crate::verify_v010::refine_cond_after_havoc(state, cond, false, vmap);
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
            BinaryKind::I64 | BinaryKind::I64BE => Some((I64_MIN_128, I64_MAX_128)),
            BinaryKind::U64 | BinaryKind::U64BE => Some((0, U64_MAX_128)),
            _ => type_bounds(e.ty),
        },
        ExprKind::Bit64Un { op, .. } => match op {
            Bit64UnOp::Clz | Bit64UnOp::Ctz | Bit64UnOp::Popcnt => Some((0, 64)),
            Bit64UnOp::Not => type_bounds(e.ty),
        },
        ExprKind::FloatBits { op, .. } => match op {
            FloatBitsOp::F32ToBits | FloatBitsOp::F64Hi | FloatBitsOp::F64Lo => Some((0, U32_MAX_128)),
            FloatBitsOp::F64ToBits => Some((0, U64_MAX_128)),
            _ => None,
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
        && !crate::verify_v010::expr_has_va_havoc(left)
        && !crate::verify_v010::expr_has_va_havoc(right)
        && let (Some(ll), Some(rl)) = (eval_lin_expr(left, state, vmap), eval_lin_expr(right, state, vmap))
    {
        let d_hi = state.diff_upper(ll.var, rl.var).and_then(|c| c.checked_add(ll.off)?.checked_sub(rl.off));
        let d_lo = state.diff_upper(rl.var, ll.var).and_then(|c| c.checked_add(rl.off)?.checked_sub(ll.off)?.checked_neg());
        if let (Some(lo), Some(hi)) = (d_lo, d_hi) {
            return Some((lo, hi));
        }
    }
    let (ll, lh) = eval_interval(left, state, vmap)?;
    let r_state = if crate::verify_v010::expr_has_va_havoc(left) {
        let mut h = state.clone();
        crate::verify_v010::havoc_push_effects(&mut h, left, vmap);
        std::borrow::Cow::Owned(h)
    } else {
        std::borrow::Cow::Borrowed(state)
    };
    let (rl, rh) = eval_interval(right, &r_state, vmap)?;
    match op {
        BinOp::Add => Some((ll.checked_add(rl)?, lh.checked_add(rh)?)),
        BinOp::Sub => Some((ll.checked_sub(rh)?, lh.checked_sub(rl)?)),
        BinOp::Mul => {
            let c = [
                ll.checked_mul(rl)?,
                ll.checked_mul(rh)?,
                lh.checked_mul(rl)?,
                lh.checked_mul(rh)?,
            ];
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
            ExprKind::StructLit {
                fields,
                eval_order,
                ..
            } => {
                // Evaluate fields in source order with rolling havoc; if ANY field has VA havoc,
                // never bind stale relational `LinVal` edges across field effects and persist post-havoc state.
                let any_havoc = fields.iter().any(crate::verify_v010::expr_has_va_havoc);
                let mut cur_s = state.clone();
                let mut updates = Vec::with_capacity(field_vars.len());
                let order: Vec<usize> = if eval_order.len() == fields.len() {
                    eval_order.clone()
                } else {
                    (0..fields.len()).collect()
                };
                for fi in order {
                    let fe = &fields[fi];
                    if let Some(&(_, fv)) = field_vars.iter().find(|&&(f, _)| f == fi) {
                        let lin = if any_havoc { None } else { eval_lin_expr(fe, &cur_s, vmap) };
                        let iv = eval_interval(fe, &cur_s, vmap);
                        updates.push((fv, lin, iv));
                    }
                    crate::verify_v010::havoc_push_effects(&mut cur_s, fe, vmap);
                }
                if any_havoc {
                    *state = cur_s;
                }
                crate::verify_t1_loops::apply_parallel_field_updates(state, &updates);
            }
            ExprKind::ParseF64 { start, end, .. } => {
                // `parseF64(buf, start, end)` guarantees `start <= r.next <= end` (`LLP 0020.011 §3`).
                let s_lin = eval_lin_expr(start, state, vmap);
                let e_lin = eval_lin_expr(end, state, vmap);
                let s_iv = eval_interval(start, state, vmap);
                let e_iv = eval_interval(end, state, vmap);
                for &(_, fv) in &field_vars {
                    state.forget(fv);
                }
                if let Some(&(_, nv)) = field_vars.iter().find(|&&(fi, _)| fi == 2) {
                    if let Some(sl) = s_lin
                        && sl.var != nv
                    {
                        state.add_diff(sl.var, nv, -sl.off);
                    }
                    if let Some(el) = e_lin
                        && el.var != nv
                    {
                        state.add_diff(nv, el.var, el.off);
                    }
                    let lo = s_iv.map(|(a, _)| a).unwrap_or(0).max(0);
                    let hi = e_iv.map(|(_, b)| b).unwrap_or(I32_MAX_128).min(I32_MAX_128);
                    if lo <= hi {
                        state.add_range(nv, lo, hi);
                    }
                    state.close_canonical();
                }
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
        && !crate::verify_v010::expr_has_va_havoc(rhs)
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

    // Pure numeric `clamp(val, lo, hi)` assignment: sound interval + relational `lo <= dst <= hi` for DBM `LinVal`s.
    if let ExprKind::Clamp { val, lo, hi, .. } = &rhs.kind {
        crate::verify_v010::apply_clamp_assign(state, dv, val, lo, hi, vmap);
        return;
    }

    // Exact ternary assignment: `dst = cond ? a : b` -> join(assign(then), assign(else))!
    if let ExprKind::Ternary {
        cond,
        then_expr,
        else_expr,
    } = &rhs.kind
    {
        let mut s_t = crate::verify_v010::refine_cond_after_havoc(state, cond, true, vmap);
        let mut s_f = crate::verify_v010::refine_cond_after_havoc(state, cond, false, vmap);
        apply_assign(&mut s_t, dst, then_expr, vmap);
        crate::verify_v010::havoc_push_effects(&mut s_t, then_expr, vmap);
        apply_assign(&mut s_f, dst, else_expr, vmap);
        crate::verify_v010::havoc_push_effects(&mut s_f, else_expr, vmap);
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
        if let ExprKind::RangedCheck {
            lo,
            hi,
            runtime_checked: true,
            ..
        } = rhs.kind
        {
            state.add_range(dv, lo, hi);
            state.close_canonical();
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

    // Non-negative integer division/modulo relational bounds:
    //   `a >= 0 && b >= 1 => 0 <= idiv(a, b) <= a` and `0 <= imod(a, b) <= min(a, b - 1)`.
    if let ExprKind::IntDiv { op, left, right, .. } = &rhs.kind
        && let (Some((al, ah)), Some((bl, bh))) = (
            eval_interval(left, state, vmap),
            eval_interval(right, state, vmap),
        )
        && al >= 0
        && bl >= 1
    {
        let a_lin = eval_lin_expr(left, state, vmap);
        let b_lin = eval_lin_expr(right, state, vmap);
        let is_mod = matches!(
            op,
            IntDivOp::CheckedImod | IntDivOp::CheckedUmod | IntDivOp::CheckedI53Mod
        );
        let hi_bound = if is_mod {
            ah.min(bh.saturating_sub(1))
        } else {
            ah
        };
        let a_diff = a_lin.filter(|l| l.var != dv);
        let b_diff = b_lin.filter(|l| l.var != dv);
        state.forget(dv);
        state.add_range(dv, 0, hi_bound);
        if let Some(al) = a_diff {
            state.add_diff(dv, al.var, al.off);
        }
        if is_mod
            && let Some(bl) = b_diff
        {
            state.add_diff(dv, bl.var, bl.off - 1);
        }
        return;
    }

    // Entry-checked `forall` element-range relational bounds on `dst = idx[i]` (`LLP 0020.017`):
    // inject `lo.var + lo.off <= dst <= hi.var + hi.off` directly into DBM!
    if let ExprKind::IndexGet { buf, .. } = &crate::verify_forall::strip_lossless_int_cast(rhs).kind
        && let ExprKind::Local(idx_l) = buf.kind
        && let Some(fact) = vmap.elem_ranges.get(&idx_l)
    {
        let base_iv = eval_interval(rhs, state, vmap);
        state.forget(dv);
        if let Some((lo, hi)) = base_iv {
            state.add_range(dv, lo, hi);
        }
        for lo in &fact.lowers {
            if lo.var != dv {
                state.add_diff(lo.var, dv, -lo.off);
            }
        }
        for hi in &fact.uppers {
            if hi.var != dv {
                state.add_diff(dv, hi.var, hi.off);
            }
        }
        state.close_canonical();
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
    if crate::verify_v010::expr_has_va_havoc(rhs) {
        return None;
    }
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
        let fits_ty = |ty: Ty| match ty {
            Ty::I32 => rlo >= I32_MIN_128 && rhi <= I32_MAX_128,
            Ty::U32 => rlo >= 0 && rhi <= U32_MAX_128,
            Ty::I53 => rlo >= I53_MIN_128 && rhi <= I53_MAX_128,
            Ty::I64 => rlo >= I64_MIN_128 && rhi <= I64_MAX_128,
            Ty::U64 => rlo >= 0 && rhi <= U64_MAX_128,
            _ => false,
        };
        let no_wrap = fits_ty(inner.ty) && fits_ty(rhs.ty);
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
pub(crate) fn recognize_midpoint(rhs: &Expr, state: &Dbm, vmap: &FnVarMap) -> Option<(usize, usize)> {
    if crate::verify_v010::expr_has_va_havoc(rhs) {
        return None;
    }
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

