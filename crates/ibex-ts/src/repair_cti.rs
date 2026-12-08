//! Concrete typed CTI falsification evaluator (`LLP 0020.007 §3.4`) and
//! `oxc_parser`-backed `RepairPatch` syntax validator (`LLP 0020.007 §4.3`).
//!
//! @ref LLP 0020.007#34-concrete-typed-cti-falsification-evaluator

use oxc_allocator::Allocator;
use oxc_ast::ast::Statement;
use oxc_parser::{ParseOptions, Parser};
use oxc_span::SourceType;

use crate::ir::*;
use crate::types::Ty;
use crate::verify_dbm::{Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128};
use crate::verify_t1::FnVarMap;
use crate::verify_t1_eval::eval_lin_expr;

/// Concrete obligation goal checked against an extracted DBM vertex before labeling
/// a repair packet `ReachableCounterexample`.
#[derive(Copy, Clone)]
pub(crate) enum GoalCheck<'a> {
    Bounds {
        buf: &'a Expr,
        index: &'a Expr,
        width: u32,
    },
    Subarray {
        base: &'a Expr,
        start: &'a Expr,
        end: &'a Expr,
    },
    Ranged {
        expr: &'a Expr,
        lo: i128,
        hi: i128,
    },
    Cond(&'a Expr),
    DivZero {
        op: IntDivOp,
        left: &'a Expr,
        right: &'a Expr,
    },
    Overflow {
        op: BinOp,
        ty: Ty,
        left: &'a Expr,
        right: &'a Expr,
    },
}

impl GoalCheck<'_> {
    /// Returns:
    /// - `Some(true)` if the concrete vertex concretely violates the goal,
    /// - `Some(false)` if the vertex actually satisfies the goal (spurious abstract CTI),
    /// - `None` if evaluation depends on opaque memory/calls/floats.
    pub(crate) fn is_violated(&self, vals: &[i128], vmap: &FnVarMap) -> Option<bool> {
        match *self {
            Self::Bounds { buf, index, width } => {
                let len = eval_buf_len_at_vertex(buf, vals, vmap)?;
                let idx = eval_expr_at_vertex(index, vals, vmap)?;
                Some(idx < 0 || idx.checked_add(width as i128)? > len)
            }
            Self::Subarray { base, start, end } => {
                let len = eval_buf_len_at_vertex(base, vals, vmap)?;
                let s = eval_expr_at_vertex(start, vals, vmap)?;
                let e = eval_expr_at_vertex(end, vals, vmap)?;
                Some(s < 0 || e < s || e > len)
            }
            Self::Ranged { expr, lo, hi } => {
                let v = eval_expr_at_vertex(expr, vals, vmap)?;
                Some(v < lo || v > hi)
            }
            Self::Cond(cond) => eval_cond_at_vertex(cond, vals, vmap).map(|ok| !ok),
            Self::DivZero { op, left, right } => {
                let r = eval_expr_at_vertex(right, vals, vmap)?;
                if r == 0 {
                    return Some(true);
                }
                if matches!(op, IntDivOp::CheckedIdiv | IntDivOp::CheckedImod) {
                    let l = eval_expr_at_vertex(left, vals, vmap)?;
                    return Some(l == I32_MIN_128 && r == -1);
                }
                Some(false)
            }
            Self::Overflow { op, ty, left, right } => {
                let (tlo, thi) = ty_int_limits(ty)?;
                let l = eval_expr_at_vertex(left, vals, vmap)?;
                let r = eval_expr_at_vertex(right, vals, vmap)?;
                let exact = match op {
                    BinOp::Add => l.checked_add(r)?,
                    BinOp::Sub => l.checked_sub(r)?,
                    BinOp::Mul => l.checked_mul(r)?,
                    _ => return None,
                };
                Some(exact < tlo || exact > thi)
            }
        }
    }
}

/// Construct a counterexample DBM violating `[tlo, thi]` for `left op right` so `GoalCheck::Overflow`
/// can concretely validate reachable arithmetic overflow witnesses.
pub(crate) fn build_overflow_counter_dbm(
    state: &Dbm,
    op: BinOp,
    ty: Ty,
    left: &Expr,
    right: &Expr,
    vmap: &FnVarMap,
) -> Option<Dbm> {
    let (tlo, thi) = ty_int_limits(ty)?;
    let ll = eval_lin_expr(left, state, vmap)?;
    let rl = eval_lin_expr(right, state, vmap)?;
    match op {
        BinOp::Sub => {
            // `ll.var - rl.var > thi - (ll.off - rl.off)` => `rl.var - ll.var <= -(thi - ll.off + rl.off + 1)`
            let mut hi_d = state.clone();
            hi_d.add_diff(rl.var, ll.var, -(thi - ll.off + rl.off + 1));
            if !hi_d.is_bottom() {
                return Some(hi_d);
            }
            let mut lo_d = state.clone();
            lo_d.add_diff(ll.var, rl.var, tlo - ll.off + rl.off - 1);
            if !lo_d.is_bottom() {
                return Some(lo_d);
            }
            None
        }
        BinOp::Add => {
            if rl.var == 0 && ll.var != 0 {
                let mut hi_d = state.clone();
                hi_d.add_lower(ll.var, thi - ll.off - rl.off + 1);
                if !hi_d.is_bottom() {
                    return Some(hi_d);
                }
                let mut lo_d = state.clone();
                lo_d.add_upper(ll.var, tlo - ll.off - rl.off - 1);
                if !lo_d.is_bottom() {
                    return Some(lo_d);
                }
            } else if ll.var == 0 && rl.var != 0 {
                let mut hi_d = state.clone();
                hi_d.add_lower(rl.var, thi - ll.off - rl.off + 1);
                if !hi_d.is_bottom() {
                    return Some(hi_d);
                }
                let mut lo_d = state.clone();
                lo_d.add_upper(rl.var, tlo - ll.off - rl.off - 1);
                if !lo_d.is_bottom() {
                    return Some(lo_d);
                }
            } else if ll.var != 0 && rl.var != 0 {
                let target_hi = thi - ll.off - rl.off + 1;
                let half = (thi - ll.off - rl.off) / 2 + 1;
                let mut hi_d = state.clone();
                hi_d.add_lower(ll.var, half);
                hi_d.add_lower(rl.var, half);
                if !hi_d.is_bottom() {
                    return Some(hi_d);
                }
                // Asymmetric upper-overflow pin: fix one operand at its feasible upper bound.
                let (l_lo, l_hi) = state.bounds(ll.var);
                let (r_lo, r_hi) = state.bounds(rl.var);
                if let Some(lh) = l_hi {
                    let mut d = state.clone();
                    d.add_lower(ll.var, lh);
                    d.add_lower(rl.var, target_hi.saturating_sub(lh));
                    if !d.is_bottom() {
                        return Some(d);
                    }
                }
                if let Some(rh) = r_hi {
                    let mut d = state.clone();
                    d.add_lower(rl.var, rh);
                    d.add_lower(ll.var, target_hi.saturating_sub(rh));
                    if !d.is_bottom() {
                        return Some(d);
                    }
                }
                let target_lo = tlo - ll.off - rl.off - 1;
                let half_lo = (tlo - ll.off - rl.off) / 2 - 1;
                let mut lo_d = state.clone();
                lo_d.add_upper(ll.var, half_lo);
                lo_d.add_upper(rl.var, half_lo);
                if !lo_d.is_bottom() {
                    return Some(lo_d);
                }
                if let Some(lo_l) = l_lo {
                    let mut d = state.clone();
                    d.add_upper(ll.var, lo_l);
                    d.add_upper(rl.var, target_lo.saturating_sub(lo_l));
                    if !d.is_bottom() {
                        return Some(d);
                    }
                }
                if let Some(lo_r) = r_lo {
                    let mut d = state.clone();
                    d.add_upper(rl.var, lo_r);
                    d.add_upper(ll.var, target_lo.saturating_sub(lo_r));
                    if !d.is_bottom() {
                        return Some(d);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

fn eval_buf_len_at_vertex(buf: &Expr, vals: &[i128], vmap: &FnVarMap) -> Option<i128> {
    let bref = match buf.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &lv = vmap.len_var.get(&bref)?;
    vals.get(lv).copied()
}

fn ty_int_limits(ty: Ty) -> Option<(i128, i128)> {
    match ty {
        Ty::I32 => Some((I32_MIN_128, I32_MAX_128)),
        Ty::U32 => Some((0, U32_MAX_128)),
        Ty::I53 => Some((I53_MIN_128, I53_MAX_128)),
        _ => None,
    }
}

/// Evaluate integer expression `e` concretely at DBM vertex `vals` using exact Ibex TS typed semantics.
/// Returns `None` on floats, opaque calls/memory reads, or intermediate trapping operations.
pub(crate) fn eval_expr_at_vertex(e: &Expr, vals: &[i128], vmap: &FnVarMap) -> Option<i128> {
    match &e.kind {
        ExprKind::LitI32(v) => Some(*v as i128),
        ExprKind::LitU32(v) => Some(*v as i128),
        ExprKind::LitI53(v) => Some(*v as i128),
        ExprKind::LitBool(b) => Some(i128::from(*b)),
        ExprKind::Local(l) => {
            let &dv = vmap.local_var.get(l)?;
            vals.get(dv).copied()
        }
        ExprKind::ResultVal => {
            let dv = vmap.result_var?;
            vals.get(dv).copied()
        }
        ExprKind::LengthGet { buf } => eval_buf_len_at_vertex(buf, vals, vmap),
        ExprKind::FieldGet {
            base, field_idx, ..
        } => {
            if let ExprKind::Local(l) = base.kind
                && let Some(&fv) = vmap.struct_field_var.get(&(l, *field_idx))
            {
                vals.get(fv).copied()
            } else {
                None
            }
        }
        ExprKind::UnionTag { base, .. } => {
            if let ExprKind::Local(l) = base.kind
                && let Some(&tv) = vmap.union_tag_var.get(&l)
            {
                vals.get(tv).copied()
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
            if let ExprKind::Local(l) = base.kind
                && let Some(&fv) = vmap.union_field_var.get(&(l, *arm_tag, *field_idx))
            {
                vals.get(fv).copied()
            } else {
                None
            }
        }
        ExprKind::RangedCheck {
            expr,
            lo,
            hi,
            runtime_checked,
            ..
        } => {
            let v = eval_expr_at_vertex(expr, vals, vmap)?;
            if *runtime_checked && (v < *lo || v > *hi) {
                return None;
            }
            Some(v)
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            let v = eval_expr_at_vertex(val, vals, vmap)?;
            let l = eval_expr_at_vertex(lo, vals, vmap)?;
            let h = eval_expr_at_vertex(hi, vals, vmap)?;
            if l > h {
                return None;
            }
            Some(v.clamp(l, h))
        }
        ExprKind::Un { op, arg } => {
            let a = eval_expr_at_vertex(arg, vals, vmap)?;
            match op {
                UnOp::Neg => match arg.ty {
                    Ty::I32 => Some((a as i32).wrapping_neg() as i128),
                    Ty::U32 => Some((a as u32).wrapping_neg() as i128),
                    Ty::I53 => a.checked_neg(),
                    _ => None,
                },
                UnOp::BitNot => {
                    if e.ty == Ty::U32 {
                        Some((!(a as u32)) as i128)
                    } else {
                        Some((!(a as i32)) as i128)
                    }
                }
                UnOp::Not => Some(i128::from(a == 0)),
                UnOp::Likely | UnOp::Unlikely => Some(i128::from(a != 0)),
            }
        }
        ExprKind::Cast { to, arg, mode } => {
            let a = eval_expr_at_vertex(arg, vals, vmap)?;
            if !to.is_int() {
                return None;
            }
            match mode {
                CastMode::Wrap => match to {
                    Ty::I32 => Some((a as i32) as i128),
                    Ty::U32 => Some((a as u32) as i128),
                    Ty::I53 => {
                        if (I53_MIN_128..=I53_MAX_128).contains(&a) {
                            Some(a)
                        } else {
                            None
                        }
                    }
                    _ => None,
                },
                CastMode::Checked { .. } => {
                    let (lo, hi) = ty_int_limits(*to)?;
                    if (lo..=hi).contains(&a) {
                        Some(a)
                    } else {
                        None
                    }
                }
            }
        }
        ExprKind::I53Bin {
            op,
            left,
            right,
            spec_exact,
            ..
        } => {
            let l = eval_expr_at_vertex(left, vals, vmap)?;
            let r = eval_expr_at_vertex(right, vals, vmap)?;
            let res = match op {
                BinOp::Add => l.checked_add(r)?,
                BinOp::Sub => l.checked_sub(r)?,
                BinOp::Mul => l.checked_mul(r)?,
                _ => return None,
            };
            if !*spec_exact {
                let (lo, hi) = ty_int_limits(e.ty)?;
                if res < lo || res > hi {
                    return None;
                }
            }
            Some(res)
        }
        ExprKind::IntDiv { op, left, right, .. } => {
            let l = eval_expr_at_vertex(left, vals, vmap)?;
            let r = eval_expr_at_vertex(right, vals, vmap)?;
            if r == 0 {
                return None;
            }
            match op {
                IntDivOp::CheckedIdiv => {
                    if l == I32_MIN_128 && r == -1 {
                        return None;
                    }
                    Some(((l as i32) / (r as i32)) as i128)
                }
                IntDivOp::CheckedImod => {
                    if l == I32_MIN_128 && r == -1 {
                        return None;
                    }
                    Some(((l as i32) % (r as i32)) as i128)
                }
                IntDivOp::CheckedUdiv => Some(((l as u32) / (r as u32)) as i128),
                IntDivOp::CheckedUmod => Some(((l as u32) % (r as u32)) as i128),
                IntDivOp::CheckedI53Div => Some(l / r),
                IntDivOp::CheckedI53Mod => Some(l % r),
                IntDivOp::CheckedI64Div => {
                    if l == i64::MIN as i128 && r == -1 {
                        return None;
                    }
                    Some(((l as i64) / (r as i64)) as i128)
                }
                IntDivOp::CheckedI64Mod => {
                    if l == i64::MIN as i128 && r == -1 {
                        return None;
                    }
                    Some(((l as i64) % (r as i64)) as i128)
                }
                IntDivOp::CheckedU64Div => Some(((l as u64) / (r as u64)) as i128),
                IntDivOp::CheckedU64Mod => Some(((l as u64) % (r as u64)) as i128),
            }
        }
        ExprKind::Bin { op, left, right } => {
            if matches!(
                op,
                BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or
            ) {
                return eval_cond_at_vertex(e, vals, vmap).map(i128::from);
            }
            let l = eval_expr_at_vertex(left, vals, vmap)?;
            let r = eval_expr_at_vertex(right, vals, vmap)?;
            match (e.ty, op) {
                (Ty::I32, BinOp::Add) => Some((l as i32).wrapping_add(r as i32) as i128),
                (Ty::I32, BinOp::Sub) => Some((l as i32).wrapping_sub(r as i32) as i128),
                (Ty::I32, BinOp::Mul) => Some((l as i32).wrapping_mul(r as i32) as i128),
                (Ty::U32, BinOp::Add) => Some((l as u32).wrapping_add(r as u32) as i128),
                (Ty::U32, BinOp::Sub) => Some((l as u32).wrapping_sub(r as u32) as i128),
                (Ty::U32, BinOp::Mul) => Some((l as u32).wrapping_mul(r as u32) as i128),
                (Ty::I32, BinOp::BitAnd) => Some(((l as i32) & (r as i32)) as i128),
                (Ty::I32, BinOp::BitOr) => Some(((l as i32) | (r as i32)) as i128),
                (Ty::I32, BinOp::BitXor) => Some(((l as i32) ^ (r as i32)) as i128),
                (Ty::I32, BinOp::Shl) => Some(((l as i32).wrapping_shl((r as u32) & 31)) as i128),
                (Ty::I32, BinOp::Shr) => Some(((l as i32).wrapping_shr((r as u32) & 31)) as i128),
                (Ty::U32, BinOp::BitAnd) => Some(((l as u32) & (r as u32)) as i128),
                (Ty::U32, BinOp::BitOr) => Some(((l as u32) | (r as u32)) as i128),
                (Ty::U32, BinOp::BitXor) => Some(((l as u32) ^ (r as u32)) as i128),
                (Ty::U32, BinOp::Shl) => Some(((l as u32).wrapping_shl((r as u32) & 31)) as i128),
                (Ty::U32, BinOp::UShr) => Some(((l as u32).wrapping_shr((r as u32) & 31)) as i128),
                _ => None,
            }
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            if eval_cond_at_vertex(cond, vals, vmap)? {
                eval_expr_at_vertex(then_expr, vals, vmap)
            } else {
                eval_expr_at_vertex(else_expr, vals, vmap)
            }
        }
        _ => None,
    }
}

/// Evaluate boolean predicate `e` concretely at DBM vertex `vals`.
pub(crate) fn eval_cond_at_vertex(e: &Expr, vals: &[i128], vmap: &FnVarMap) -> Option<bool> {
    match &e.kind {
        ExprKind::LitBool(b) => Some(*b),
        ExprKind::Un { op: UnOp::Not, arg } => eval_cond_at_vertex(arg, vals, vmap).map(|b| !b),
        ExprKind::Un { op: UnOp::Likely | UnOp::Unlikely, arg } => {
            eval_cond_at_vertex(arg, vals, vmap)
        }
        ExprKind::Bin { op, left, right } => match op {
            BinOp::And => {
                let l = eval_cond_at_vertex(left, vals, vmap)?;
                if !l {
                    Some(false)
                } else {
                    eval_cond_at_vertex(right, vals, vmap)
                }
            }
            BinOp::Or => {
                let l = eval_cond_at_vertex(left, vals, vmap)?;
                if l {
                    Some(true)
                } else {
                    eval_cond_at_vertex(right, vals, vmap)
                }
            }
            BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let l = eval_expr_at_vertex(left, vals, vmap)?;
                let r = eval_expr_at_vertex(right, vals, vmap)?;
                Some(match op {
                    BinOp::Eq => l == r,
                    BinOp::Neq => l != r,
                    BinOp::Lt => l < r,
                    BinOp::Le => l <= r,
                    BinOp::Gt => l > r,
                    BinOp::Ge => l >= r,
                    _ => unreachable!(),
                })
            }
            _ => None,
        },
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            if eval_cond_at_vertex(cond, vals, vmap)? {
                eval_cond_at_vertex(then_expr, vals, vmap)
            } else {
                eval_cond_at_vertex(else_expr, vals, vmap)
            }
        }
        _ => None,
    }
}

/// Verify that a candidate `RepairPatch.patch` snippet parses cleanly with `oxc_parser` as one or more
/// balanced TypeScript statements inside a function body (rejecting syntax errors and unbalanced braces).
pub(crate) fn is_valid_ts_patch(patch: &str) -> bool {
    let trimmed = patch.trim();
    if trimmed.is_empty() {
        return false;
    }
    let wrapped = format!("function __ibx_chk() {{\n{trimmed}\n}}\n");
    let allocator = Allocator::default();
    let parsed = Parser::new(&allocator, &wrapped, SourceType::ts())
        .with_options(ParseOptions::default())
        .parse();
    if !parsed.diagnostics.is_empty() || parsed.program.body.len() != 1 {
        return false;
    }
    matches!(
        &parsed.program.body[0],
        Statement::FunctionDeclaration(f)
            if f.body.as_ref().is_some_and(|b| !b.statements.is_empty())
    )
}

/// Build a counterexample DBM (`state ∧ (index < 0 ∨ index + width > len)`) for a residual bounds check.
/// Returns `(counter_dbm, lo_ok, hi_ok)` so `repair_packet.rs` can format type- and brand-aware
/// overflow-free bridges directly via `pretty_ir_expr` (LLP 0020.007 §4.3).
pub(crate) fn build_buf_counter_dbm(
    state: &Dbm,
    buf: &Expr,
    index: &Expr,
    width: u32,
    vmap: &FnVarMap,
) -> Option<(Dbm, bool, bool)> {
    let bref = match buf.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let lv = eval_lin_expr(index, state, vmap)?;
    let w = width as i128;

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
    match (lo_ok, hi_ok) {
        (false, false) => Some((upper, false, false)),
        (true, false) => Some((upper, true, false)),
        (false, true) => Some((lower, false, true)),
        (true, true) => None,
    }
}
