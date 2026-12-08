//! Tier 1.5 surgical pure-Rust domains (v0.6.0):
//! 1. **Tristate Known-Bits (`Tnum`)** — O(1) Linux-eBPF-style `(value, mask)` bitwise domain
//!    for codec masks, alignment, UTF-8 bit tags, and bounded shifts.
//! 2. **Outward-Rounded `FiniteF64` Interval Domain** — IEEE-754 `next_down`/`next_up` interval
//!    verifier backing `@ibx:require(finite)` (proving NaN / ±Inf freedom for DSP, physics, layout).

use std::collections::BTreeMap;

use crate::ir::*;
use crate::types::Ty;
use crate::verify_dbm::{Dbm, U32_MAX_128};
use crate::verify_t1::FnVarMap;

/// Linux-eBPF tristate number (`value & mask == 0`):
/// - bit `k` has `mask[k] == 1` → unknown bit
/// - bit `k` has `mask[k] == 0` → known equal to `value[k]`
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct Tnum {
    pub value: u32,
    pub mask: u32,
}

impl Tnum {
    pub const UNKNOWN: Self = Self {
        value: 0,
        mask: u32::MAX,
    };

    pub const fn constant(v: u32) -> Self {
        Self { value: v, mask: 0 }
    }

    pub const fn from_u32_range(lo: u32, hi: u32) -> Self {
        if lo == hi {
            return Self::constant(lo);
        }
        if lo > hi {
            return Self::UNKNOWN;
        }
        let diff = lo ^ hi;
        let leading = diff.leading_zeros();
        let mask = if leading == 0 {
            u32::MAX
        } else {
            u32::MAX >> leading
        };
        Self {
            value: lo & !mask,
            mask,
        }
    }

    /// Sound bitwise AND transfer (proved in `FarkasChecker.lean::tnum_and_sound`).
    pub const fn bitand(self, other: Self) -> Self {
        let alpha = self.value | self.mask;
        let beta = other.value | other.mask;
        let v = self.value & other.value;
        Self {
            value: v,
            mask: (alpha & beta) & !v,
        }
    }

    /// Sound bitwise OR transfer.
    pub const fn bitor(self, other: Self) -> Self {
        let v = self.value | other.value;
        let mu = self.mask | other.mask;
        Self {
            value: v,
            mask: mu & !v,
        }
    }

    /// Sound bitwise XOR transfer.
    pub const fn bitxor(self, other: Self) -> Self {
        let v = self.value ^ other.value;
        let mu = self.mask | other.mask;
        Self {
            value: v & !mu,
            mask: mu,
        }
    }

    pub const fn bitnot(self) -> Self {
        Self {
            value: (!self.value) & !self.mask,
            mask: self.mask,
        }
    }

    pub const fn shl(self, shift: u32) -> Self {
        let s = shift & 31;
        Self {
            value: self.value << s,
            mask: self.mask << s,
        }
    }

    pub const fn ushr(self, shift: u32) -> Self {
        let s = shift & 31;
        Self {
            value: self.value >> s,
            mask: self.mask >> s,
        }
    }

    /// Sound 32-bit wrapping addition transfer (Vishwanathan et al., CAV 2022).
    pub const fn add(self, other: Self) -> Self {
        let sm = self.mask.wrapping_add(other.mask);
        let sv = self.value.wrapping_add(other.value);
        let sigma = sm.wrapping_add(sv);
        let chi = sigma ^ sv;
        let mu = chi | self.mask | other.mask;
        Self {
            value: sv & !mu,
            mask: mu,
        }
    }

    /// Minimum and maximum unsigned 32-bit integer representable by this `Tnum`.
    pub const fn u32_bounds(self) -> (u32, u32) {
        (self.value, self.value | self.mask)
    }

    /// Minimum and maximum signed 32-bit integer representable by this `Tnum`.
    pub const fn i32_bounds(self) -> (i32, i32) {
        let sign_unknown = (self.mask & 0x8000_0000) != 0;
        if sign_unknown {
            let lo = (self.value | 0x8000_0000) as i32;
            let hi = ((self.value | self.mask) & 0x7fff_ffff) as i32;
            (lo, hi)
        } else {
            (self.value as i32, (self.value | self.mask) as i32)
        }
    }

    /// Sound join of two `Tnum` abstract values.
    pub const fn join(self, other: Self) -> Self {
        let diff = self.value ^ other.value;
        let mask = self.mask | other.mask | diff;
        Self {
            value: self.value & !mask,
            mask,
        }
    }

    /// True if every concrete value is a multiple of `2^k` (alignment check!).
    pub const fn is_aligned_pow2(self, k: u32) -> bool {
        if k == 0 {
            return true;
        }
        let low_mask = if k >= 32 { u32::MAX } else { (1u32 << k) - 1 };
        ((self.value | self.mask) & low_mask) == 0
    }
}

/// Evaluate a sound `Tnum` for a 32-bit integer expression `e`, seeding locals from DBM bounds.
pub(crate) fn eval_expr_tnum_dbm(e: &Expr, state: &Dbm, vmap: &FnVarMap) -> Tnum {
    if !matches!(e.ty, Ty::I32 | Ty::U32) {
        return Tnum::UNKNOWN;
    }
    match &e.kind {
        ExprKind::LitI32(v) => Tnum::constant(*v as u32),
        ExprKind::LitU32(v) => Tnum::constant(*v),
        ExprKind::Local(l) => {
            if let Some(&v) = vmap.local_var.get(l) {
                let (lo, hi) = state.bounds(v);
                if let (Some(lo), Some(hi)) = (lo, hi)
                    && lo >= 0
                    && hi <= U32_MAX_128
                {
                    return Tnum::from_u32_range(lo as u32, hi as u32);
                }
            }
            Tnum::UNKNOWN
        }
        ExprKind::RangedCheck { expr, .. } => eval_expr_tnum_dbm(expr, state, vmap),
        ExprKind::Un { op: UnOp::BitNot, arg } => eval_expr_tnum_dbm(arg, state, vmap).bitnot(),
        ExprKind::Bin { op, left, right } => {
            let l = eval_expr_tnum_dbm(left, state, vmap);
            let r_state = if crate::verify_v010::expr_has_va_havoc(left) {
                let mut h = state.clone();
                crate::verify_v010::havoc_push_effects(&mut h, left, vmap);
                std::borrow::Cow::Owned(h)
            } else {
                std::borrow::Cow::Borrowed(state)
            };
            let r = eval_expr_tnum_dbm(right, &r_state, vmap);
            match op {
                BinOp::BitAnd => l.bitand(r),
                BinOp::BitOr => l.bitor(r),
                BinOp::BitXor => l.bitxor(r),
                BinOp::Add => l.add(r),
                BinOp::Shl => {
                    let (slo, shi) = r.u32_bounds();
                    if shi <= 31 {
                        let mut acc = l.shl(slo);
                        for s in (slo + 1)..=shi {
                            acc = acc.join(l.shl(s));
                        }
                        acc
                    } else {
                        Tnum::UNKNOWN
                    }
                }
                BinOp::UShr => {
                    let (slo, shi) = r.u32_bounds();
                    if shi <= 31 {
                        let mut acc = l.ushr(slo);
                        for s in (slo + 1)..=shi {
                            acc = acc.join(l.ushr(s));
                        }
                        acc
                    } else {
                        Tnum::UNKNOWN
                    }
                }
                _ => Tnum::UNKNOWN,
            }
        }
        ExprKind::I53Bin {
            op: BinOp::Add,
            left,
            right,
            ..
        } if matches!(e.ty, Ty::I32 | Ty::U32) => {
            let l = eval_expr_tnum_dbm(left, state, vmap);
            let mut right_state;
            let r_s = if crate::verify_v010::expr_has_va_havoc(left) {
                right_state = state.clone();
                crate::verify_v010::havoc_push_effects(&mut right_state, left, vmap);
                &right_state
            } else {
                state
            };
            l.add(eval_expr_tnum_dbm(right, r_s, vmap))
        }
        ExprKind::Cast {
            to: Ty::I32 | Ty::U32,
            arg,
            ..
        } if matches!(arg.ty, Ty::I32 | Ty::U32) => eval_expr_tnum_dbm(arg, state, vmap),
        _ => Tnum::UNKNOWN,
    }
}

/// Evaluate a sound `Tnum` for a 32-bit integer expression `e` from an explicit local map.
pub fn eval_expr_tnum(e: &Expr, known: &BTreeMap<LocalId, Tnum>) -> Tnum {
    if !matches!(e.ty, Ty::I32 | Ty::U32) {
        return Tnum::UNKNOWN;
    }
    match &e.kind {
        ExprKind::LitI32(v) => Tnum::constant(*v as u32),
        ExprKind::LitU32(v) => Tnum::constant(*v),
        ExprKind::Local(l) => known.get(l).copied().unwrap_or(Tnum::UNKNOWN),
        ExprKind::RangedCheck { expr, .. } => eval_expr_tnum(expr, known),
        ExprKind::Un { op: UnOp::BitNot, arg } => eval_expr_tnum(arg, known).bitnot(),
        ExprKind::Bin { op, left, right } => {
            let l = eval_expr_tnum(left, known);
            let r = eval_expr_tnum(right, known);
            match op {
                BinOp::BitAnd => l.bitand(r),
                BinOp::BitOr => l.bitor(r),
                BinOp::BitXor => l.bitxor(r),
                BinOp::Add => l.add(r),
                BinOp::Shl if r.mask == 0 => l.shl(r.value),
                BinOp::UShr if r.mask == 0 => l.ushr(r.value),
                _ => Tnum::UNKNOWN,
            }
        }
        ExprKind::I53Bin {
            op: BinOp::Add,
            left,
            right,
            ..
        } if matches!(e.ty, Ty::I32 | Ty::U32) => {
            eval_expr_tnum(left, known).add(eval_expr_tnum(right, known))
        }
        ExprKind::Cast { to: Ty::I32 | Ty::U32, arg, .. } if matches!(arg.ty, Ty::I32 | Ty::U32) => {
            eval_expr_tnum(arg, known)
        }
        _ => Tnum::UNKNOWN,
    }
}

// === Outward-Rounded `FiniteF64` Interval Domain (`@ibx:require(finite)`) ===

#[derive(Copy, Clone, Debug)]
pub struct FloatInterval {
    pub lo: f64,
    pub hi: f64,
    pub finite: bool,
}

impl FloatInterval {
    pub const TOP: Self = Self {
        lo: f64::NEG_INFINITY,
        hi: f64::INFINITY,
        finite: false,
    };

    pub fn constant(v: f64) -> Self {
        if v.is_finite() {
            Self {
                lo: v,
                hi: v,
                finite: true,
            }
        } else {
            Self::TOP
        }
    }

    pub fn finite_range(lo: f64, hi: f64) -> Self {
        if lo.is_finite() && hi.is_finite() && lo <= hi {
            Self {
                lo,
                hi,
                finite: true,
            }
        } else {
            Self::TOP
        }
    }

    pub fn join(self, other: Self) -> Self {
        if !self.finite || !other.finite {
            return Self::TOP;
        }
        Self::finite_range(self.lo.min(other.lo), self.hi.max(other.hi))
    }

    pub fn add_iv(self, other: Self) -> Self {
        if !self.finite || !other.finite {
            return Self::TOP;
        }
        Self::finite_range((self.lo + other.lo).next_down(), (self.hi + other.hi).next_up())
    }

    pub fn sub_iv(self, other: Self) -> Self {
        if !self.finite || !other.finite {
            return Self::TOP;
        }
        Self::finite_range((self.lo - other.hi).next_down(), (self.hi - other.lo).next_up())
    }

    pub fn mul_iv(self, other: Self) -> Self {
        if !self.finite || !other.finite {
            return Self::TOP;
        }
        let c = [
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        ];
        if c.iter().any(|x| !x.is_finite()) {
            return Self::TOP;
        }
        let lo = c.iter().copied().fold(f64::INFINITY, f64::min).next_down();
        let hi = c.iter().copied().fold(f64::NEG_INFINITY, f64::max).next_up();
        Self::finite_range(lo, hi)
    }

    pub fn div_iv(self, other: Self) -> Self {
        if !self.finite || !other.finite {
            return Self::TOP;
        }
        // Soundness: division by an interval containing 0.0 can produce ±Inf or NaN!
        if other.lo <= 0.0 && other.hi >= 0.0 {
            return Self::TOP;
        }
        let c = [
            self.lo / other.lo,
            self.lo / other.hi,
            self.hi / other.lo,
            self.hi / other.hi,
        ];
        if c.iter().any(|x| !x.is_finite()) {
            return Self::TOP;
        }
        let lo = c.iter().copied().fold(f64::INFINITY, f64::min).next_down();
        let hi = c.iter().copied().fold(f64::NEG_INFINITY, f64::max).next_up();
        Self::finite_range(lo, hi)
    }

    pub fn sqrt(self) -> Self {
        if !self.finite || self.lo < 0.0 {
            return Self::TOP;
        }
        Self::finite_range(self.lo.sqrt().next_down().max(0.0), self.hi.sqrt().next_up())
    }

    pub fn abs(self) -> Self {
        if !self.finite {
            return Self::TOP;
        }
        let lo = if self.lo <= 0.0 && self.hi >= 0.0 {
            0.0
        } else {
            self.lo.abs().min(self.hi.abs())
        };
        let hi = self.lo.abs().max(self.hi.abs());
        Self::finite_range(lo, hi)
    }

    pub fn neg_iv(self) -> Self {
        if !self.finite {
            return Self::TOP;
        }
        Self::finite_range(-self.hi, -self.lo)
    }
}

/// Verify `@ibx:require(finite)` on a function using outward-rounded IEEE-754 interval analysis!
/// Returns spans + reasons of any operation that could produce NaN or ±Infinity.
pub(crate) fn verify_fn_finite_f64(func: &Function, assume_requires: bool) -> Vec<(u32, String)> {
    let mut env: BTreeMap<LocalId, FloatInterval> = BTreeMap::new();
    for &pid in &func.params {
        let ty = func.locals[pid.0 as usize].ty;
        match ty {
            Ty::I32 => {
                env.insert(pid, FloatInterval::finite_range(i32::MIN as f64, i32::MAX as f64));
            }
            Ty::U32 => {
                env.insert(pid, FloatInterval::finite_range(0.0, u32::MAX as f64));
            }
            Ty::I53 => {
                env.insert(pid, FloatInterval::finite_range(-9007199254740991.0, 9007199254740991.0));
            }
            Ty::F64 => {
                env.insert(pid, FloatInterval::TOP);
            }
            _ => {}
        }
    }
    // Refine `f64` parameters from leading `requires(...)` clauses ONLY on the certified entry
    // function itself (never on transitive callees whose erasable `requires` aren't proved at call sites).
    if assume_requires {
        for s in &func.body {
            match s {
                Stmt::Contract {
                    kind: ContractKind::Requires,
                    cond,
                    ..
                } => refine_float_cond(cond, true, &mut env),
                Stmt::Contract {
                    kind: ContractKind::Ensures,
                    ..
                } => {}
                _ => break,
            }
        }
    }
    let mut violations = Vec::new();
    let _ = check_finite_stmts(&func.body, env, &mut violations);
    violations
}

fn refine_float_cond(cond: &Expr, want_true: bool, env: &mut BTreeMap<LocalId, FloatInterval>) {
    match &cond.kind {
        ExprKind::Un { op: UnOp::Not, arg } => refine_float_cond(arg, !want_true, env),
        ExprKind::Un { op: UnOp::Likely | UnOp::Unlikely, arg } => refine_float_cond(arg, want_true, env),
        ExprKind::Bin { op: BinOp::And, left, right } if want_true => {
            refine_float_cond(left, true, env);
            refine_float_cond(right, true, env);
        }
        ExprKind::Bin { op: BinOp::Or, left, right } if !want_true => {
            refine_float_cond(left, false, env);
            refine_float_cond(right, false, env);
        }
        ExprKind::Bin { op, left, right }
            if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) =>
        {
            // IEEE-754 soundness: a negated comparison `!(x < c)` holds when `x` is NaN!
            // Only invert a comparison when the variable is ALREADY proven finite (non-NaN).
            let eff = if want_true {
                *op
            } else {
                match op {
                    BinOp::Lt => BinOp::Ge,
                    BinOp::Le => BinOp::Gt,
                    BinOp::Gt => BinOp::Le,
                    BinOp::Ge => BinOp::Lt,
                    _ => return,
                }
            };
            if let (ExprKind::Local(l), Some(c)) = (&left.kind, const_f64_val(right)) {
                if want_true || env.get(l).is_some_and(|iv| iv.finite) {
                    tighten_float_local(*l, eff, c, env);
                }
            } else if let (Some(c), ExprKind::Local(l)) = (const_f64_val(left), &right.kind) {
                let flipped = match eff {
                    BinOp::Lt => BinOp::Gt,
                    BinOp::Le => BinOp::Ge,
                    BinOp::Gt => BinOp::Lt,
                    BinOp::Ge => BinOp::Le,
                    _ => return,
                };
                if want_true || env.get(l).is_some_and(|iv| iv.finite) {
                    tighten_float_local(*l, flipped, c, env);
                }
            }
        }
        _ => {}
    }
}

fn const_f64_val(e: &Expr) -> Option<f64> {
    match &e.kind {
        ExprKind::LitF64(v) if v.is_finite() => Some(*v),
        ExprKind::LitI32(v) => Some(*v as f64),
        ExprKind::LitU32(v) => Some(*v as f64),
        ExprKind::RangedCheck { expr, .. } => const_f64_val(expr),
        ExprKind::Un { op: UnOp::Neg, arg } => const_f64_val(arg).map(|v| -v),
        _ => None,
    }
}

fn tighten_float_local(
    l: LocalId,
    op: BinOp,
    c: f64,
    env: &mut BTreeMap<LocalId, FloatInterval>,
) {
    let cur = env.get(&l).copied().unwrap_or(FloatInterval::TOP);
    let (mut lo, mut hi) = (cur.lo, cur.hi);
    match op {
        BinOp::Ge => lo = lo.max(c),
        BinOp::Gt => lo = lo.max(c.next_up()),
        BinOp::Le => hi = hi.min(c),
        BinOp::Lt => hi = hi.min(c.next_down()),
        _ => return,
    }
    // Preserve half-bounded intervals (`[-100, +Inf]`) until the complementary bound arrives!
    let finite = lo.is_finite() && hi.is_finite() && lo <= hi;
    env.insert(l, FloatInterval { lo, hi, finite });
}

fn eval_finite_expr(
    e: &Expr,
    env: &BTreeMap<LocalId, FloatInterval>,
    violations: &mut Vec<(u32, String)>,
    allow_unrefined_local: bool,
) -> FloatInterval {
    let res = match &e.kind {
        ExprKind::LitF64(v) => FloatInterval::constant(*v),
        ExprKind::LitI32(v) => FloatInterval::constant(*v as f64),
        ExprKind::LitU32(v) => FloatInterval::constant(*v as f64),
        ExprKind::LitI53(v) => FloatInterval::constant(*v as f64),
        ExprKind::LitI64(v) => FloatInterval::constant(*v as f64),
        ExprKind::LitU64(v) => FloatInterval::constant(*v as f64),
        ExprKind::LitBool(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::Global(_)
        | ExprKind::FnRef(_) | ExprKind::Closure { .. }
        | ExprKind::ResultVal => FloatInterval::TOP,
        ExprKind::Local(l) => env.get(l).copied().unwrap_or(FloatInterval::TOP),
        ExprKind::Cast { to, arg, .. } => {
            let a_iv = eval_finite_expr(arg, env, violations, false);
            if *to == Ty::F64 {
                match arg.ty {
                    Ty::I32 => FloatInterval::finite_range(i32::MIN as f64, i32::MAX as f64),
                    Ty::U32 => FloatInterval::finite_range(0.0, u32::MAX as f64),
                    Ty::I53 => FloatInterval::finite_range(-9007199254740991.0, 9007199254740991.0),
                    _ => a_iv,
                }
            } else {
                FloatInterval::TOP
            }
        }
        ExprKind::RangedCheck { expr, .. } => eval_finite_expr(expr, env, violations, false),
        ExprKind::Clamp { val, lo, hi, .. } => {
            let v = eval_finite_expr(val, env, violations, false);
            let l = eval_finite_expr(lo, env, violations, false);
            let h = eval_finite_expr(hi, env, violations, false);
            if e.ty == Ty::F64 && v.finite && l.finite && h.finite && l.lo <= h.hi {
                FloatInterval::finite_range(l.lo.max(v.lo.min(h.lo)), h.hi.min(v.hi.max(l.hi)))
            } else {
                FloatInterval::TOP
            }
        }
        ExprKind::Un { op, arg } => {
            let a = eval_finite_expr(arg, env, violations, false);
            if *op == UnOp::Neg && e.ty == Ty::F64 {
                a.neg_iv()
            } else {
                FloatInterval::TOP
            }
        }
        ExprKind::Bin { op: BinOp::And, left, right } => {
            let _ = eval_finite_expr(left, env, violations, false);
            let mut et = env.clone();
            refine_float_cond(left, true, &mut et);
            let _ = eval_finite_expr(right, &et, violations, false);
            FloatInterval::TOP
        }
        ExprKind::Bin { op: BinOp::Or, left, right } => {
            let _ = eval_finite_expr(left, env, violations, false);
            let mut ef = env.clone();
            refine_float_cond(left, false, &mut ef);
            let _ = eval_finite_expr(right, &ef, violations, false);
            FloatInterval::TOP
        }
        ExprKind::Bin { op, left, right } => {
            let is_cmp = matches!(
                op,
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq | BinOp::Neq
            );
            let l = eval_finite_expr(left, env, violations, is_cmp);
            let r = eval_finite_expr(right, env, violations, is_cmp);
            if e.ty == Ty::F64 {
                match op {
                    BinOp::Add => l.add_iv(r),
                    BinOp::Sub => l.sub_iv(r),
                    BinOp::Mul => {
                        if let (ExprKind::Local(a), ExprKind::Local(b)) = (&left.kind, &right.kind)
                            && a == b
                            && l.finite
                        {
                            let lo_sq = if l.lo <= 0.0 && l.hi >= 0.0 {
                                0.0
                            } else {
                                (l.lo * l.lo).min(l.hi * l.hi).next_down().max(0.0)
                            };
                            let hi_sq = (l.lo * l.lo).max(l.hi * l.hi).next_up();
                            FloatInterval::finite_range(lo_sq, hi_sq)
                        } else {
                            l.mul_iv(r)
                        }
                    }
                    BinOp::Div => l.div_iv(r),
                    _ => FloatInterval::TOP,
                }
            } else {
                FloatInterval::TOP
            }
        }
        ExprKind::Math { op, args } => {
            let vals: Vec<FloatInterval> = args
                .iter()
                .map(|a| eval_finite_expr(a, env, violations, false))
                .collect();
            if e.ty == Ty::F64 {
                match op {
                    MathOp::Sqrt => vals[0].sqrt(),
                    MathOp::Abs => vals[0].abs(),
                    MathOp::Min => {
                        if vals[0].finite && vals[1].finite {
                            FloatInterval::finite_range(vals[0].lo.min(vals[1].lo), vals[0].hi.min(vals[1].hi))
                        } else {
                            FloatInterval::TOP
                        }
                    }
                    MathOp::Max => {
                        if vals[0].finite && vals[1].finite {
                            FloatInterval::finite_range(vals[0].lo.max(vals[1].lo), vals[0].hi.max(vals[1].hi))
                        } else {
                            FloatInterval::TOP
                        }
                    }
                    MathOp::Floor | MathOp::Ceil | MathOp::Trunc => {
                        if vals[0].finite {
                            FloatInterval::finite_range(vals[0].lo.floor(), vals[0].hi.ceil())
                        } else {
                            FloatInterval::TOP
                        }
                    }
                    _ => FloatInterval::TOP,
                }
            } else {
                FloatInterval::TOP
            }
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            let _ = eval_finite_expr(cond, env, violations, false);
            let mut et = env.clone();
            let mut ef = env.clone();
            refine_float_cond(cond, true, &mut et);
            refine_float_cond(cond, false, &mut ef);
            let vt = eval_finite_expr(then_expr, &et, violations, false);
            let vf = eval_finite_expr(else_expr, &ef, violations, false);
            if e.ty == Ty::F64 {
                vt.join(vf)
            } else {
                FloatInterval::TOP
            }
        }
        ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            let _ = eval_finite_expr(left, env, violations, false);
            let _ = eval_finite_expr(right, env, violations, false);
            FloatInterval::TOP
        }
        ExprKind::FieldGet { base: arg, .. }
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
        | ExprKind::Old(arg) => {
            let _ = eval_finite_expr(arg, env, violations, false);
            FloatInterval::TOP
        }
        ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. } => {
            let _ = eval_finite_expr(a, env, violations, false);
            let _ = eval_finite_expr(b, env, violations, false);
            let _ = eval_finite_expr(c, env, violations, false);
            FloatInterval::TOP
        }
        ExprKind::SimdLoad { buf, index, .. } => {
            let _ = eval_finite_expr(buf, env, violations, false);
            let _ = eval_finite_expr(index, env, violations, false);
            FloatInterval::TOP
        }
        ExprKind::SimdOp { args, .. } => {
            for a in args {
                let _ = eval_finite_expr(a, env, violations, false);
            }
            FloatInterval::TOP
        }
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. } => {
            for a in args {
                let _ = eval_finite_expr(a, env, violations, false);
            }
            FloatInterval::TOP
        }
    };
    let is_guard_var = allow_unrefined_local
        && matches!(
            e.kind,
            ExprKind::Local(_) | ExprKind::Global(_) | ExprKind::ResultVal
        );
    if e.ty == Ty::F64 && !res.finite && !is_guard_var {
        violations.push((
            e.span,
            "f64 expression not proven finite (potential NaN or ±Infinity)".to_owned(),
        ));
    }
    res
}

type FloatEnv = BTreeMap<LocalId, FloatInterval>;

struct FiniteFlow {
    normal: Option<FloatEnv>,
    breaks: Option<FloatEnv>,
}

fn join_float_env(a: Option<FloatEnv>, b: Option<FloatEnv>) -> Option<FloatEnv> {
    match (a, b) {
        (Some(mut ea), Some(eb)) => {
            for (k, vb) in eb {
                ea.entry(k).and_modify(|va| *va = va.join(vb)).or_insert(vb);
            }
            Some(ea)
        }
        (Some(e), None) | (None, Some(e)) => Some(e),
        (None, None) => None,
    }
}

fn check_finite_stmts(
    stmts: &[Stmt],
    env_in: FloatEnv,
    violations: &mut Vec<(u32, String)>,
) -> FiniteFlow {
    let mut cur: Option<FloatEnv> = Some(env_in);
    let mut breaks: Option<FloatEnv> = None;
    for s in stmts {
        let Some(mut env) = cur else {
            break;
        };
        match s {
            Stmt::Let { local, init, .. } | Stmt::Assign { local, value: init, .. } => {
                let iv = eval_finite_expr(init, &env, violations, false);
                if init.ty == Ty::F64 {
                    env.insert(*local, iv);
                }
                cur = Some(env);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                let _ = eval_finite_expr(cond, &env, violations, false);
                let mut et = env.clone();
                let mut ef = env;
                refine_float_cond(cond, true, &mut et);
                refine_float_cond(cond, false, &mut ef);
                let ft = check_finite_stmts(then_body, et, violations);
                let ff = check_finite_stmts(else_body, ef, violations);
                cur = join_float_env(ft.normal, ff.normal);
                breaks = join_float_env(breaks, join_float_env(ft.breaks, ff.breaks));
            }
            Stmt::Return { value: Some(v), .. } => {
                let _ = eval_finite_expr(v, &env, violations, false);
                cur = None;
            }
            Stmt::Return { value: None, .. } | Stmt::Continue { .. } => {
                cur = None;
            }
            Stmt::Break { .. } => {
                breaks = join_float_env(breaks, Some(env));
                cur = None;
            }
            Stmt::IndexAssign { buf, index, value, .. } => {
                let _ = eval_finite_expr(buf, &env, violations, false);
                let _ = eval_finite_expr(index, &env, violations, false);
                let _ = eval_finite_expr(value, &env, violations, false);
                cur = Some(env);
            }
            Stmt::BinaryWrite { buf, offset, value, .. }
            | Stmt::SimdStore { buf, index: offset, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
                let _ = eval_finite_expr(buf, &env, violations, false);
                let _ = eval_finite_expr(offset, &env, violations, false);
                let _ = eval_finite_expr(value, &env, violations, false);
                cur = Some(env);
            }
            Stmt::While { cond, body, .. } => {
                let mut modified = std::collections::BTreeSet::new();
                crate::verify_v010::collect_assigned_locals(body, &mut modified);
                for l in modified {
                    env.insert(l, FloatInterval::TOP);
                }
                let _ = eval_finite_expr(cond, &env, violations, false);
                let mut eb = env.clone();
                refine_float_cond(cond, true, &mut eb);
                let fb = check_finite_stmts(body, eb, violations);
                cur = join_float_env(Some(env), fb.breaks);
            }
            Stmt::ForCounted(cf) => {
                let _ = eval_finite_expr(&cf.init, &env, violations, false);
                let _ = eval_finite_expr(&cf.limit, &env, violations, false);
                let mut modified = std::collections::BTreeSet::new();
                crate::verify_v010::collect_assigned_locals(&cf.body, &mut modified);
                for l in modified {
                    env.insert(l, FloatInterval::TOP);
                }
                let eb = env.clone();
                let fb = check_finite_stmts(&cf.body, eb, violations);
                cur = join_float_env(Some(env), fb.breaks);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                let base = env;
                let mut out_env: Option<FloatEnv> = None;
                let mut pending: Option<FloatEnv> = None;
                for arm in arms {
                    let ea = join_float_env(Some(base.clone()), pending.take()).unwrap();
                    if arm.body.is_empty() {
                        pending = Some(ea);
                        continue;
                    }
                    let fa = check_finite_stmts(&arm.body, ea, violations);
                    out_env = join_float_env(out_env, join_float_env(fa.normal, fa.breaks));
                }
                let ed = join_float_env(Some(base), pending.take()).unwrap();
                let fd = check_finite_stmts(default_body, ed, violations);
                out_env = join_float_env(out_env, join_float_env(fd.normal, fd.breaks));
                cur = out_env;
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                let _ = eval_finite_expr(scrutinee, &env, violations, false);
                let base = env;
                let mut out_env: Option<FloatEnv> = None;
                let mut pending: Option<FloatEnv> = None;
                for (_, body) in arms {
                    let ea = join_float_env(Some(base.clone()), pending.take()).unwrap();
                    if body.is_empty() {
                        pending = Some(ea);
                        continue;
                    }
                    let fa = check_finite_stmts(body, ea, violations);
                    out_env = join_float_env(out_env, join_float_env(fa.normal, fa.breaks));
                }
                let ed = join_float_env(Some(base), pending.take()).unwrap();
                let fd = check_finite_stmts(default_body, ed, violations);
                out_env = join_float_env(out_env, join_float_env(fd.normal, fd.breaks));
                cur = out_env;
            }
            Stmt::ExprStmt { expr, .. } => {
                let _ = eval_finite_expr(expr, &env, violations, false);
                cur = Some(env);
            }
            Stmt::Fail { code: expr, .. } => {
                let _ = eval_finite_expr(expr, &env, violations, false);
                cur = None;
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    let _ = eval_finite_expr(a, &env, violations, false);
                }
                cur = Some(env);
            }
            Stmt::Contract { cond, .. } => {
                let _ = eval_finite_expr(cond, &env, violations, false);
                cur = Some(env);
            }
        }
    }
    FiniteFlow {
        normal: cur,
        breaks,
    }
}
