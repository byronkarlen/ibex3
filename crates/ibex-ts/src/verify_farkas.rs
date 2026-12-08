//! Sliced Linear Fact Store + Goal-Directed Farkas Certificate Prover + 2D-Index Lemma (v0.6.0).
//!
//! Solves multi-variable linear bounds that neither DBM (`x - y <= c`) nor Octagons (`±x ± y <= c`)
//! can express — e.g. `pos + 8 + j < buf.length` in binary codecs, ring buffers, and sliding windows —
//! while producing an explicit non-negative integer **Farkas certificate** whose soundness is checked
//! by simple integer addition (and verified zero-`sorry` in `formal/IbexFormal/FarkasChecker.lean`)!

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::ir::*;
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, I64_MAX_128, I64_MIN_128,
    U32_MAX_128, U64_MAX_128,
};
use crate::verify_t1::FnVarMap;
use crate::verify_t1_eval::{eval_interval, eval_lin_expr};

/// Linear inequality `sum(c_i * x_i) <= rhs` (zero-coefficient entries are always omitted).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinIneq {
    pub coeffs: BTreeMap<usize, i128>,
    pub rhs: i128,
}

impl LinIneq {
    pub fn from_terms(terms: impl IntoIterator<Item = (usize, i128)>, rhs: i128) -> Self {
        let mut coeffs = BTreeMap::new();
        for (v, c) in terms {
            if v == 0 || c == 0 {
                continue;
            }
            let entry = coeffs.entry(v).or_insert(0);
            *entry += c;
            if *entry == 0 {
                coeffs.remove(&v);
            }
        }
        Self { coeffs, rhs }
    }

    pub fn vars(&self) -> impl Iterator<Item = usize> + '_ {
        self.coeffs.keys().copied()
    }

    pub fn format_with_names(&self, names: &[String]) -> String {
        let mut s = String::new();
        for (idx, (&v, &c)) in self.coeffs.iter().enumerate() {
            let nm = names.get(v).map(String::as_str).unwrap_or("?");
            if idx == 0 {
                match c {
                    1 => s.push_str(nm),
                    -1 => {
                        s.push('-');
                        s.push_str(nm);
                    }
                    _ => {
                        let _ = write!(s, "{c}*{nm}");
                    }
                }
            } else if c > 0 {
                if c == 1 {
                    let _ = write!(s, " + {nm}");
                } else {
                    let _ = write!(s, " + {c}*{nm}");
                }
            } else if c == -1 {
                let _ = write!(s, " - {nm}");
            } else {
                let _ = write!(s, " - {}*{nm}", -c);
            }
        }
        if s.is_empty() {
            s.push('0');
        }
        let _ = write!(s, " <= {}", self.rhs);
        s
    }
}

/// Replayable Farkas proof certificate: positive integer multipliers `(hyp_idx, mult)` such that
/// `sum(mult * hyps[hyp_idx].coeffs) == goal.coeffs` and `sum(mult * hyps[hyp_idx].rhs) <= goal.rhs`.
/// Verified independently by `verify_farkas_cert` AND `formal/IbexFormal/FarkasChecker.lean`!
#[derive(Clone, Debug)]
pub struct FarkasCert {
    pub hyps: Vec<LinIneq>,
    pub goal: LinIneq,
    pub multipliers: Vec<(usize, u64)>,
}

impl FarkasCert {
    pub fn format_human(&self, names: &[String]) -> String {
        let mut out = format!("farkas({}) = ", self.goal.format_with_names(names));
        for (i, &(hi, mult)) in self.multipliers.iter().enumerate() {
            if i > 0 {
                out.push_str(" + ");
            }
            let _ = write!(out, "{mult}*({})", self.hyps[hi].format_with_names(names));
        }
        out
    }

    /// Format this certificate as a standalone Lean 4 `checkFarkasCert` expression.
    pub fn to_lean_check_expr(&self) -> String {
        let fmt_ineq = |ineq: &LinIneq| -> String {
            let terms: Vec<String> = ineq
                .coeffs
                .iter()
                .map(|(&v, &c)| format!("({v}, {c})"))
                .collect();
            format!("{{ terms := [{}], rhs := {} }}", terms.join(", "), ineq.rhs)
        };
        let hyps_s: Vec<String> = self.hyps.iter().map(fmt_ineq).collect();
        let mults_s: Vec<String> = self
            .multipliers
            .iter()
            .map(|&(idx, m)| format!("({idx}, {m})"))
            .collect();
        format!(
            "checkFarkasCert [{}] ({}) [{}]",
            hyps_s.join(", "),
            fmt_ineq(&self.goal),
            mults_s.join(", ")
        )
    }
}

/// Independent 20-line trusted kernel checker for `FarkasCert` (identical algorithm to
/// `formal/IbexFormal/FarkasChecker.lean::checkFarkasCert`, zero search!).
pub fn verify_farkas_cert(cert: &FarkasCert) -> bool {
    if cert.multipliers.is_empty() {
        return false;
    }
    let mut sum_coeffs: BTreeMap<usize, i128> = BTreeMap::new();
    let mut sum_rhs: i128 = 0;
    for &(idx, mult) in &cert.multipliers {
        if mult == 0 || idx >= cert.hyps.len() {
            return false;
        }
        let m = mult as i128;
        let h = &cert.hyps[idx];
        let Some(mr) = m.checked_mul(h.rhs).and_then(|x| sum_rhs.checked_add(x)) else {
            return false;
        };
        sum_rhs = mr;
        for (&v, &c) in &h.coeffs {
            let Some(mc) = m.checked_mul(c) else {
                return false;
            };
            let entry = sum_coeffs.entry(v).or_insert(0);
            let Some(next) = entry.checked_add(mc) else {
                return false;
            };
            *entry = next;
            if *entry == 0 {
                sum_coeffs.remove(&v);
            }
        }
    }
    sum_coeffs == cert.goal.coeffs && sum_rhs <= cert.goal.rhs
}

/// Linear combination `sum(c_v * x_v) + constant`.
#[derive(Clone, Debug, Default)]
pub struct LinForm {
    pub coeffs: BTreeMap<usize, i128>,
    pub constant: i128,
}

impl LinForm {
    pub(crate) fn checked_add(&self, other: &Self, sign: i128) -> Option<Self> {
        let mut coeffs = self.coeffs.clone();
        for (&v, &c) in &other.coeffs {
            let delta = sign.checked_mul(c)?;
            let e = coeffs.entry(v).or_insert(0);
            *e = e.checked_add(delta)?;
            if *e == 0 {
                coeffs.remove(&v);
            }
        }
        let cdelta = sign.checked_mul(other.constant)?;
        Some(Self {
            coeffs,
            constant: self.constant.checked_add(cdelta)?,
        })
    }

    pub(crate) fn checked_scale(&self, k: i128) -> Option<Self> {
        if k == 0 {
            return Some(Self::default());
        }
        let mut coeffs = BTreeMap::new();
        for (&v, &c) in &self.coeffs {
            coeffs.insert(v, c.checked_mul(k)?);
        }
        Some(Self {
            coeffs,
            constant: self.constant.checked_mul(k)?,
        })
    }
}

/// Evaluate a multi-variable linear integer expression `e` with sound wrap-elimination!
pub(crate) fn eval_lin_form(
    e: &Expr,
    store: &LinFactStore,
    state: &Dbm,
    vmap: &FnVarMap,
) -> Option<LinForm> {
    if crate::verify_v010::expr_has_va_havoc(e) {
        return None;
    }
    match &e.kind {
        ExprKind::LitI32(v) => Some(LinForm {
            coeffs: BTreeMap::new(),
            constant: *v as i128,
        }),
        ExprKind::LitU32(v) => Some(LinForm {
            coeffs: BTreeMap::new(),
            constant: *v as i128,
        }),
        ExprKind::LitI53(v) => Some(LinForm {
            coeffs: BTreeMap::new(),
            constant: *v as i128,
        }),
        ExprKind::RangedCheck { expr, .. } => eval_lin_form(expr, store, state, vmap),
        ExprKind::Local(l) => {
            let &v = vmap.local_var.get(l)?;
            let mut coeffs = BTreeMap::new();
            coeffs.insert(v, 1);
            Some(LinForm { coeffs, constant: 0 })
        }
        ExprKind::FieldGet { base, field_idx, .. } => {
            let ExprKind::Local(l) = base.kind else {
                return None;
            };
            let &v = vmap.struct_field_var.get(&(l, *field_idx))?;
            let mut coeffs = BTreeMap::new();
            coeffs.insert(v, 1);
            Some(LinForm { coeffs, constant: 0 })
        }
        ExprKind::LengthGet { buf } => {
            let bref = match buf.kind {
                ExprKind::Local(l) => BufRef::Local(l),
                ExprKind::Global(g) => BufRef::Global(g),
                _ => return None,
            };
            let &lv = vmap.len_var.get(&bref)?;
            let mut coeffs = BTreeMap::new();
            coeffs.insert(lv, 1);
            Some(LinForm { coeffs, constant: 0 })
        }
        ExprKind::Cast { to, arg, .. } => {
            let (lo, hi) = eval_interval(arg, state, vmap)?;
            let fits = match to {
                crate::types::Ty::I32 => lo >= I32_MIN_128 && hi <= I32_MAX_128,
                crate::types::Ty::U32 => lo >= 0 && hi <= U32_MAX_128,
                crate::types::Ty::I53 => lo >= I53_MIN_128 && hi <= I53_MAX_128,
                _ => false,
            };
            if fits {
                eval_lin_form(arg, store, state, vmap)
            } else {
                None
            }
        }
        ExprKind::Bin {
            op: BinOp::BitOr,
            left,
            right,
        } if matches!(right.kind, ExprKind::LitI32(0)) => {
            let lf = eval_lin_form(left, store, state, vmap)?;
            if lin_form_fits_ty(&lf, left, crate::types::Ty::I32, store, state, vmap) {
                Some(lf)
            } else {
                None
            }
        }
        ExprKind::Bin { op, left, right } if matches!(op, BinOp::Add | BinOp::Sub) => {
            let lf = eval_lin_form(left, store, state, vmap)?;
            let rf = eval_lin_form(right, store, state, vmap)?;
            let combined = lf.checked_add(&rf, if *op == BinOp::Add { 1 } else { -1 })?;
            let (ll, lh) = eval_interval(left, state, vmap)?;
            let (rl, rh) = eval_interval(right, state, vmap)?;
            let (rlo, rhi) = if *op == BinOp::Add {
                (ll.checked_add(rl)?, lh.checked_add(rh)?)
            } else {
                (ll.checked_sub(rh)?, lh.checked_sub(rl)?)
            };
            let (tlo, thi) = ty_int_bounds(e.ty)?;
            let lo_ok = rlo >= tlo
                || combined
                    .checked_scale(-1)
                    .and_then(|neg| {
                        let rhs = combined.constant.checked_sub(tlo)?;
                        prove_farkas(store, state, &LinIneq::from_terms(neg.coeffs, rhs))
                    })
                    .is_some();
            let hi_ok = rhi <= thi
                || thi
                    .checked_sub(combined.constant)
                    .and_then(|rhs| {
                        prove_farkas(
                            store,
                            state,
                            &LinIneq::from_terms(combined.coeffs.clone(), rhs),
                        )
                    })
                    .is_some();
            if lo_ok && hi_ok {
                Some(combined)
            } else {
                None
            }
        }
        ExprKind::I53Bin {
            op,
            left,
            right,
            spec_exact,
            ..
        } if matches!(op, BinOp::Add | BinOp::Sub) => {
            let _ = spec_exact;
            let lf = eval_lin_form(left, store, state, vmap)?;
            let rf = eval_lin_form(right, store, state, vmap)?;
            lf.checked_add(&rf, if *op == BinOp::Add { 1 } else { -1 })
        }
        ExprKind::I53Bin {
            op: BinOp::Mul,
            left,
            right,
            ..
        } => {
            let (ll, lh) = eval_interval(left, state, vmap)?;
            let (rl, rh) = eval_interval(right, state, vmap)?;
            if ll == lh && (-65_536..=65_536).contains(&ll) {
                return eval_lin_form(right, store, state, vmap)
                    .and_then(|rf| rf.checked_scale(ll));
            }
            if rl == rh && (-65_536..=65_536).contains(&rl) {
                return eval_lin_form(left, store, state, vmap)
                    .and_then(|lf| lf.checked_scale(rl));
            }
            None
        }
        ExprKind::Bin {
            op: BinOp::Mul,
            left,
            right,
        } => {
            let (ll, lh) = eval_interval(left, state, vmap)?;
            let (rl, rh) = eval_interval(right, state, vmap)?;
            let cands = [
                ll.checked_mul(rl)?,
                ll.checked_mul(rh)?,
                lh.checked_mul(rl)?,
                lh.checked_mul(rh)?,
            ];
            let rlo = *cands.iter().min().unwrap();
            let rhi = *cands.iter().max().unwrap();
            let (tlo, thi) = ty_int_bounds(e.ty)?;
            if rlo < tlo || rhi > thi {
                return None;
            }
            if ll == lh && (-64..=64).contains(&ll) {
                return eval_lin_form(right, store, state, vmap)
                    .and_then(|rf| rf.checked_scale(ll));
            }
            if rl == rh && (-64..=64).contains(&rl) {
                return eval_lin_form(left, store, state, vmap)
                    .and_then(|lf| lf.checked_scale(rl));
            }
            None
        }
        _ => None,
    }
}

pub(crate) fn ty_int_bounds(ty: crate::types::Ty) -> Option<(i128, i128)> {
    match ty {
        crate::types::Ty::I32 => Some((I32_MIN_128, I32_MAX_128)),
        crate::types::Ty::U32 => Some((0, U32_MAX_128)),
        crate::types::Ty::I53 => Some((I53_MIN_128, I53_MAX_128)),
        crate::types::Ty::I64 => Some((I64_MIN_128, I64_MAX_128)),
        crate::types::Ty::U64 => Some((0, U64_MAX_128)),
        _ => None,
    }
}

fn lin_form_fits_ty(
    form: &LinForm,
    e: &Expr,
    ty: crate::types::Ty,
    store: &LinFactStore,
    state: &Dbm,
    vmap: &FnVarMap,
) -> bool {
    let Some((tlo, thi)) = ty_int_bounds(ty) else {
        return false;
    };
    if let Some((lo, hi)) = eval_interval(e, state, vmap)
        && lo >= tlo
        && hi <= thi
    {
        return true;
    }
    let lo_ok = eval_interval(e, state, vmap).is_some_and(|(lo, _)| lo >= tlo)
        || form
            .checked_scale(-1)
            .and_then(|neg| {
                let rhs = form.constant.checked_sub(tlo)?;
                prove_farkas(store, state, &LinIneq::from_terms(neg.coeffs, rhs))
            })
            .is_some();
    let hi_ok = eval_interval(e, state, vmap).is_some_and(|(_, hi)| hi <= thi)
        || thi
            .checked_sub(form.constant)
            .and_then(|rhs| {
                prove_farkas(store, state, &LinIneq::from_terms(form.coeffs.clone(), rhs))
            })
            .is_some();
    lo_ok && hi_ok
}

/// Recognized 2D product guard `len_var >= rows_var * cols_var` (for `buf[r * w + c]`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct ProdGuard {
    pub len_var: usize,
    pub rows_var: usize,
    pub cols_var: usize,
}

/// Flow-sensitive multi-variable linear fact store carried alongside the DBM!
/// Facts over loop-unmodified variables survive loops automatically with zero widening loss!
#[derive(Clone, Debug, Default)]
pub struct LinFactStore {
    pub facts: Vec<LinIneq>,
    pub prod_guards: Vec<ProdGuard>,
}

impl LinFactStore {
    pub fn add_fact(&mut self, ineq: LinIneq) {
        if ineq.coeffs.is_empty() || self.facts.len() >= 48 {
            return;
        }
        if !self.facts.contains(&ineq) {
            self.facts.push(ineq);
        }
    }

    pub fn kill_var(&mut self, var: usize) {
        self.facts.retain(|f| !f.coeffs.contains_key(&var));
        self.prod_guards
            .retain(|g| g.len_var != var && g.rows_var != var && g.cols_var != var);
    }

    pub fn kill_vars(&mut self, vars: &BTreeSet<usize>) {
        self.facts
            .retain(|f| !f.coeffs.keys().any(|v| vars.contains(v)));
        self.prod_guards.retain(|g| {
            !vars.contains(&g.len_var) && !vars.contains(&g.rows_var) && !vars.contains(&g.cols_var)
        });
    }

    /// Sound join at merge points: normalize each inequality by `gcd(|coeffs|)` and retain
    /// every linear form present on both paths with the looser (`max`) RHS (`LLP 0020.018 §3.1`).
    /// @ref LLP 0020.018#31-verifier--bufformatwrite-core-extensions — max-RHS join preserves branching cursor bounds
    pub fn intersect(&self, other: &Self) -> Self {
        fn norm_map(facts: &[LinIneq]) -> BTreeMap<BTreeMap<usize, i128>, i128> {
            let mut m: BTreeMap<BTreeMap<usize, i128>, i128> = BTreeMap::new();
            for f in facts {
                if f.coeffs.is_empty() {
                    continue;
                }
                let g = f.coeffs.values().fold(0u128, |acc, &c| {
                    let a = c.unsigned_abs();
                    if acc == 0 { a } else { gcd_u128(acc, a) }
                });
                let (key, rhs) = if g > 1 && g <= i128::MAX as u128 {
                    let gi = g as i128;
                    let kc = f.coeffs.iter().map(|(&v, &c)| (v, c / gi)).collect();
                    (kc, f.rhs.div_euclid(gi))
                } else {
                    (f.coeffs.clone(), f.rhs)
                };
                m.entry(key)
                    .and_modify(|cur| {
                        if rhs < *cur {
                            *cur = rhs;
                        }
                    })
                    .or_insert(rhs);
            }
            m
        }
        let m1 = norm_map(&self.facts);
        let m2 = norm_map(&other.facts);
        let mut joined = Vec::new();
        for (coeffs, r1) in m1 {
            if let Some(&r2) = m2.get(&coeffs) {
                joined.push(LinIneq {
                    coeffs,
                    rhs: r1.max(r2),
                });
            }
        }
        Self {
            facts: joined,
            prod_guards: self
                .prod_guards
                .iter()
                .filter(|g| other.prod_guards.contains(g))
                .copied()
                .collect(),
        }
    }

    /// Extract linear inequalities and 2D product guards from a boolean condition `cond == want_true`.
    pub(crate) fn refine_cond(&mut self, cond: &Expr, want_true: bool, dbm: &Dbm, vmap: &FnVarMap) {
        if crate::verify_v010::expr_has_va_havoc(cond) {
            return;
        }
        match &cond.kind {
            ExprKind::Un { op: UnOp::Not, arg } => self.refine_cond(arg, !want_true, dbm, vmap),
            ExprKind::Bin {
                op: BinOp::And,
                left,
                right,
            } if want_true => {
                self.refine_cond(left, true, dbm, vmap);
                self.refine_cond(right, true, dbm, vmap);
            }
            ExprKind::Bin {
                op: BinOp::Or,
                left,
                right,
            } if !want_true => {
                self.refine_cond(left, false, dbm, vmap);
                self.refine_cond(right, false, dbm, vmap);
            }
            ExprKind::Bin { op, left, right }
                if matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::Eq)
                    && left.ty.is_int()
                    && right.ty.is_int() =>
            {
                let eff_op = if want_true {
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
                // 1. Recognize 2D product guard: `len >= R * W` or `R * W <= len`!
                if let Some(pg) = recognize_prod_guard(eff_op, left, right, dbm, vmap)
                    && !self.prod_guards.contains(&pg)
                {
                    self.prod_guards.push(pg);
                }
                // 2. General multi-variable linear inequality!
                let (Some(lf), Some(rf)) = (
                    eval_lin_form(left, self, dbm, vmap),
                    eval_lin_form(right, self, dbm, vmap),
                ) else {
                    return;
                };
                let Some(diff) = lf.checked_add(&rf, -1) else {
                    return;
                }; // `lhs - rhs`
                match eff_op {
                    BinOp::Le => {
                        if let Some(rhs) = diff.constant.checked_neg() {
                            self.add_fact(LinIneq::from_terms(diff.coeffs, rhs));
                        }
                    }
                    BinOp::Lt => {
                        if let Some(rhs) =
                            diff.constant.checked_neg().and_then(|c| c.checked_sub(1))
                        {
                            self.add_fact(LinIneq::from_terms(diff.coeffs, rhs));
                        }
                    }
                    BinOp::Ge => {
                        if let Some(neg) = diff.checked_scale(-1)
                            && let Some(rhs) = neg.constant.checked_neg()
                        {
                            self.add_fact(LinIneq::from_terms(neg.coeffs, rhs));
                        }
                    }
                    BinOp::Gt => {
                        if let Some(neg) = diff.checked_scale(-1)
                            && let Some(rhs) =
                                neg.constant.checked_neg().and_then(|c| c.checked_sub(1))
                        {
                            self.add_fact(LinIneq::from_terms(neg.coeffs, rhs));
                        }
                    }
                    BinOp::Eq => {
                        if let Some(neg) = diff.checked_scale(-1)
                            && let Some(r1) = diff.constant.checked_neg()
                            && let Some(r2) = neg.constant.checked_neg()
                        {
                            self.add_fact(LinIneq::from_terms(diff.coeffs, r1));
                            self.add_fact(LinIneq::from_terms(neg.coeffs, r2));
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
}

fn recognize_prod_guard(
    op: BinOp,
    left: &Expr,
    right: &Expr,
    dbm: &Dbm,
    vmap: &FnVarMap,
) -> Option<ProdGuard> {
    let (len_e, prod_e) = match op {
        BinOp::Ge => (left, right),
        BinOp::Le => (right, left),
        _ => return None,
    };
    let len_v = match &len_e.kind {
        ExprKind::LengthGet { buf } => {
            let bref = match buf.kind {
                ExprKind::Local(l) => BufRef::Local(l),
                ExprKind::Global(g) => BufRef::Global(g),
                _ => return None,
            };
            *vmap.len_var.get(&bref)?
        }
        ExprKind::Cast { arg, .. } => {
            if let ExprKind::LengthGet { buf } = &arg.kind {
                let bref = match buf.kind {
                    ExprKind::Local(l) => BufRef::Local(l),
                    ExprKind::Global(g) => BufRef::Global(g),
                    _ => return None,
                };
                *vmap.len_var.get(&bref)?
            } else {
                return None;
            }
        }
        _ => return None,
    };
    let (a, b) = unwrap_mul_vars(prod_e, dbm, vmap, true)?;
    Some(ProdGuard {
        len_var: len_v,
        rows_var: a,
        cols_var: b,
    })
}

/// Extract `(vl, vr)` from a multiplication expression `a * b`.
/// When `require_no_wrap` is true (used when extracting a `len >= R * W` guard), verifies that
/// the multiplication itself cannot wrap modulo 2^32 (either checked `I53Bin` or bounded operands).
fn unwrap_mul_vars(
    e: &Expr,
    dbm: &Dbm,
    vmap: &FnVarMap,
    require_no_wrap: bool,
) -> Option<(usize, usize)> {
    let (inner, wrapped_by_outer) = match &e.kind {
        ExprKind::Bin {
            op: BinOp::BitOr,
            left,
            right,
        } if matches!(right.kind, ExprKind::LitI32(0)) => (left.as_ref(), true),
        ExprKind::Cast { arg, .. } => (arg.as_ref(), true),
        _ => (e, false),
    };
    let (l, r, is_checked_i53) = match &inner.kind {
        ExprKind::Bin {
            op: BinOp::Mul,
            left,
            right,
        } => (left.as_ref(), right.as_ref(), false),
        ExprKind::I53Bin {
            op: BinOp::Mul,
            left,
            right,
            ..
        } => (left.as_ref(), right.as_ref(), true),
        ExprKind::Math {
            op: MathOp::Imul,
            args,
        } if args.len() == 2 => (&args[0], &args[1], false),
        _ => return None,
    };
    if require_no_wrap && (!is_checked_i53 || wrapped_by_outer || e.ty != inner.ty) {
        let (ll, lh) = eval_interval(l, dbm, vmap)?;
        let (rl, rh) = eval_interval(r, dbm, vmap)?;
        let cands = [
            ll.checked_mul(rl)?,
            ll.checked_mul(rh)?,
            lh.checked_mul(rl)?,
            lh.checked_mul(rh)?,
        ];
        let rlo = *cands.iter().min().unwrap();
        let rhi = *cands.iter().max().unwrap();
        if !is_checked_i53 {
            let (tlo, thi) = ty_int_bounds(inner.ty)?;
            if rlo < tlo || rhi > thi {
                return None;
            }
        }
        if wrapped_by_outer || e.ty != inner.ty {
            let (elo, ehi) = ty_int_bounds(e.ty)?;
            if rlo < elo || rhi > ehi {
                return None;
            }
        }
    }
    let vl = match l.kind {
        ExprKind::Local(id) => *vmap.local_var.get(&id)?,
        _ => return None,
    };
    let vr = match r.kind {
        ExprKind::Local(id) => *vmap.local_var.get(&id)?,
        _ => return None,
    };
    Some((vl, vr))
}

/// Goal-directed Farkas prover over the sliced linear system (`store` + relevant DBM rows)!
/// Searches 1-, 2-, and 3-hypothesis positive integer combinations + Fourier-Motzkin elimination
/// over intermediate variables, verifying EVERY returned `FarkasCert` with `verify_farkas_cert`!
pub fn prove_farkas(store: &LinFactStore, dbm: &Dbm, goal: &LinIneq) -> Option<FarkasCert> {
    if dbm.is_bottom() {
        return None;
    }
    // 1. Slice hypotheses: include all multi-var facts sharing a variable with `goal`,
    //    plus DBM bounds/diffs on the slice's variables (up to 1 hop).
    let mut slice_vars: BTreeSet<usize> = goal.vars().collect();
    let mut hyps: Vec<LinIneq> = Vec::new();
    for f in &store.facts {
        if f.vars().any(|v| slice_vars.contains(&v)) {
            slice_vars.extend(f.vars());
            hyps.push(f.clone());
        }
    }
    let vars_vec: Vec<usize> = slice_vars.iter().copied().take(10).collect();
    for &a in &vars_vec {
        let (lo, hi) = dbm.bounds(a);
        if let Some(h) = hi {
            hyps.push(LinIneq::from_terms([(a, 1)], h));
        }
        if let Some(l) = lo {
            hyps.push(LinIneq::from_terms([(a, -1)], -l));
        }
        for &b in &vars_vec {
            if a != b
                && let Some(c) = dbm.diff_upper(a, b)
            {
                hyps.push(LinIneq::from_terms([(a, 1), (b, -1)], c));
            }
        }
    }
    hyps.truncate(64);
    let m = hyps.len();

    // Helper: check a candidate multiplier list and return verified `FarkasCert`.
    let try_cert = |mults: Vec<(usize, u64)>| -> Option<FarkasCert> {
        let cert = FarkasCert {
            hyps: hyps.clone(),
            goal: goal.clone(),
            multipliers: mults,
        };
        verify_farkas_cert(&cert).then_some(cert)
    };

    // Pass 1: 1-hypothesis exact / scaled implication.
    for i in 0..m {
        if let Some(cert) = try_cert(vec![(i, 1)]) {
            return Some(cert);
        }
    }

    // Pass 2: 2-hypothesis unit sum (`1*H_i + 1*H_j`) — covers `pos+8+n-len <= 0` + `j-n <= -1`!
    for i in 0..m {
        for j in (i + 1)..m {
            if let Some(cert) = try_cert(vec![(i, 1), (j, 1)]) {
                return Some(cert);
            }
        }
    }

    // Pass 3: 3-hypothesis unit sum (`1*H_i + 1*H_j + 1*H_k`) — covers chained cursor + bound + offset!
    // Filter to hypotheses that actually touch `slice_vars` and have <= 4 vars for microsecond speed.
    let small: Vec<usize> = (0..m).filter(|&i| hyps[i].coeffs.len() <= 4).take(28).collect();
    for a in 0..small.len() {
        let i = small[a];
        for b in (a + 1)..small.len() {
            let j = small[b];
            // Quick pre-filter: combined sum of i and j can cancel or match goal with one more hyp.
            for &k in small.iter().skip(b + 1) {
                if let Some(cert) = try_cert(vec![(i, 1), (j, 1), (k, 1)]) {
                    return Some(cert);
                }
            }
        }
    }

    // Pass 4: 2-hypothesis small positive integer multipliers (`a*H_i + b*H_j`, `a,b in 1..=4`).
    for &i in small.iter().take(20) {
        for &j in small.iter().take(20) {
            if i >= j {
                continue;
            }
            for ma in 1u64..=4 {
                for mb in 1u64..=4 {
                    if ma == 1 && mb == 1 {
                        continue;
                    }
                    if let Some(cert) = try_cert(vec![(i, ma), (j, mb)]) {
                        return Some(cert);
                    }
                }
            }
        }
    }

    // Pass 5: exact 2-hypothesis Fourier-Motzkin variable-cancelling multipliers (covers any
    // `StructView` stride `1..=65_536`: `stride * (i - len <= -1) + (stride * len - byteLen <= 0)`).
    for a in 0..small.len() {
        let i = small[a];
        for &j in small.iter().skip(a + 1) {
            for (&v, &ca) in &hyps[i].coeffs {
                let Some(&cb) = hyps[j].coeffs.get(&v) else {
                    continue;
                };
                if (ca > 0 && cb < 0) || (ca < 0 && cb > 0) {
                    let ua = ca.unsigned_abs();
                    let ub = cb.unsigned_abs();
                    let g = gcd_u128(ua, ub);
                    let ma = ub / g;
                    let mb = ua / g;
                    if ma <= 65_536
                        && mb <= 65_536
                        && let Some(cert) = try_cert(vec![(i, ma as u64), (j, mb as u64)])
                    {
                        return Some(cert);
                    }
                }
            }
        }
    }

    // Pass 6: slack elimination using DBM unit bounds (`-x <= -lo` / `x <= hi`) on 1- or 2-hyp sums
    // (`LLP 0020.018 §3.1`); every returned cert is verified by `verify_farkas_cert`.
    let (mut unit_lo, mut unit_hi) = (BTreeMap::new(), BTreeMap::new());
    for (idx, h) in hyps.iter().enumerate() {
        if h.coeffs.len() == 1
            && let Some((&v, &c)) = h.coeffs.iter().next()
        {
            if c == -1 { unit_lo.entry(v).or_insert(idx); }
            else if c == 1 { unit_hi.entry(v).or_insert(idx); }
        }
    }
    let try_slack = |base: &[(usize, u64)]| -> Option<FarkasCert> {
        let mut sum_c: BTreeMap<usize, i128> = BTreeMap::new();
        for &(hi, mult) in base {
            for (&v, &c) in &hyps[hi].coeffs { *sum_c.entry(v).or_insert(0) += c * (mult as i128); }
        }
        let mut mults = base.to_vec();
        for v in sum_c.keys().chain(goal.coeffs.keys()).copied().collect::<BTreeSet<_>>() {
            let diff = goal.coeffs.get(&v).copied().unwrap_or(0) - sum_c.get(&v).copied().unwrap_or(0);
            if diff == 0 { continue; }
            let (&idx, m) = if diff < 0 {
                (unit_lo.get(&v)?, u64::try_from(-diff).ok()?)
            } else {
                (unit_hi.get(&v)?, u64::try_from(diff).ok()?)
            };
            if m > 65_536 { return None; }
            mults.push((idx, m));
        }
        try_cert(mults)
    };
    for (a, &i) in small.iter().enumerate() {
        if let Some(c) = try_slack(&[(i, 1)]) { return Some(c); }
        for &j in small.iter().skip(a + 1) {
            if let Some(c) = try_slack(&[(i, 1), (j, 1)]) { return Some(c); }
        }
    }

    None
}

/// Prove `0 <= left * right <= I32_MAX` when `left * right` is `r * w` under a verified 2D `ProdGuard`!
pub(crate) fn prove_2d_mul_no_overflow(
    store: &LinFactStore,
    dbm: &Dbm,
    left: &Expr,
    right: &Expr,
    vmap: &FnVarMap,
) -> bool {
    let (ExprKind::Local(l1), ExprKind::Local(l2)) = (&left.kind, &right.kind) else {
        return false;
    };
    let (Some(&m1), Some(&m2)) = (vmap.local_var.get(l1), vmap.local_var.get(l2)) else {
        return false;
    };
    for pg in &store.prod_guards {
        for (r_v, w_v, r_lim) in [
            (m1, m2, if m2 == pg.cols_var { pg.rows_var } else { pg.cols_var }),
            (m2, m1, if m1 == pg.cols_var { pg.rows_var } else { pg.cols_var }),
        ] {
            if w_v != pg.cols_var && w_v != pg.rows_var {
                continue;
            }
            let r_nonneg = dbm.bounds(r_v).0.is_some_and(|l| l >= 0);
            let r_lt_lim = dbm.diff_upper(r_v, r_lim).is_some_and(|d| d <= -1);
            let w_nonneg = dbm.bounds(w_v).0.is_some_and(|l| l >= 0);
            if r_nonneg && r_lt_lim && w_nonneg {
                return true;
            }
        }
    }
    false
}

/// Prove multi-variable buffer access `0 <= index && index + width <= buf.length` via Farkas
/// certificates OR the 2D-index lemma (`0 <= r < R && 0 <= c < W && len >= R * W => r * W + c < len`)!
pub(crate) fn prove_farkas_or_2d_index(
    store: &LinFactStore,
    dbm: &Dbm,
    buf: &Expr,
    index: &Expr,
    width: u32,
    vmap: &FnVarMap,
) -> Option<(String, Option<FarkasCert>)> {
    if dbm.is_bottom() {
        return None;
    }
    let bref = match buf.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;

    // 1. Try 2D-index lemma (`buf[r * w + c]` with `len >= h * w` and `0 <= r < h`, `0 <= c < w`)!
    if width == 1
        && let Some(reason) = try_prove_2d_index(store, dbm, len_v, index, vmap)
    {
        return Some((reason, None));
    }

    // 2. Try general multi-variable linear Farkas certificate!
    let form = eval_lin_form(index, store, dbm, vmap)?;
    // Lower bound: `index >= 0` -> `-index <= 0` (`-coeffs <= constant`).
    let lo_ok = eval_interval(index, dbm, vmap).is_some_and(|(lo, _)| lo >= 0)
        || form
            .checked_scale(-1)
            .and_then(|neg| {
                let rhs = neg.constant.checked_neg()?;
                prove_farkas(store, dbm, &LinIneq::from_terms(neg.coeffs, rhs))
            })
            .is_some();
    if !lo_ok {
        return None;
    }
    // Upper bound: `index + width <= buf.length` -> `index - buf.length <= -width`.
    let mut u_coeffs = form.coeffs.clone();
    let entry = u_coeffs.entry(len_v).or_insert(0);
    *entry = entry.checked_sub(1)?;
    let hi_rhs = (-(width as i128)).checked_sub(form.constant)?;
    let hi_goal = LinIneq::from_terms(u_coeffs, hi_rhs);
    let cert = prove_farkas(store, dbm, &hi_goal)?;
    let desc = cert.format_human(&vmap.names);
    Some((desc, Some(cert)))
}

fn try_prove_2d_index(
    store: &LinFactStore,
    dbm: &Dbm,
    len_v: usize,
    index: &Expr,
    vmap: &FnVarMap,
) -> Option<String> {
    // Strip outer `( ... ) | 0` if present.
    let inner = match &index.kind {
        ExprKind::Bin {
            op: BinOp::BitOr,
            left,
            right,
        } if matches!(right.kind, ExprKind::LitI32(0)) => left.as_ref(),
        _ => index,
    };
    let (left, right) = match &inner.kind {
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
    let (mul_e, col_e) = if unwrap_mul_vars(left, dbm, vmap, false).is_some() {
        (left, right)
    } else if unwrap_mul_vars(right, dbm, vmap, false).is_some() {
        (right, left)
    } else {
        return None;
    };
    let (m1, m2) = unwrap_mul_vars(mul_e, dbm, vmap, false)?;
    let ExprKind::Local(col_l) = col_e.kind else {
        return None;
    };
    let &c_v = vmap.local_var.get(&col_l)?;
    // Need `c >= 0`.
    if !dbm.bounds(c_v).0.is_some_and(|l| l >= 0) {
        return None;
    }
    for pg in &store.prod_guards {
        if pg.len_var != len_v {
            continue;
        }
        // Check both orientations `(r * W + c)` where `{R, W} == {pg.rows_var, pg.cols_var}`:
        for (r_v, w_v, r_lim) in [
            (m1, m2, if m2 == pg.cols_var { pg.rows_var } else { pg.cols_var }),
            (m2, m1, if m1 == pg.cols_var { pg.rows_var } else { pg.cols_var }),
        ] {
            if w_v != pg.cols_var && w_v != pg.rows_var {
                continue;
            }
            let r_nonneg = dbm.bounds(r_v).0.is_some_and(|l| l >= 0);
            let r_lt_lim = dbm.diff_upper(r_v, r_lim).is_some_and(|d| d <= -1);
            let c_lt_w = dbm.diff_upper(c_v, w_v).is_some_and(|d| d <= -1);
            if r_nonneg && r_lt_lim && c_lt_w {
                return Some(format!(
                    "2d-index:0<={}<{} && 0<={}<{} && {}*{}<={}",
                    vmap.names[r_v],
                    vmap.names[r_lim],
                    vmap.names[c_v],
                    vmap.names[w_v],
                    vmap.names[r_lim],
                    vmap.names[w_v],
                    vmap.names[len_v],
                ));
            }
        }
    }
    None
}

/// Prove `0 <= offset && offset + extra + scale * src.length <= buf.length` for dynamic
/// `writeBytes` (`scale = 1, extra = 0`) and `writeJsonStr` (`scale = 6, extra = 2`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn prove_farkas_buf_scaled(
    store: &LinFactStore,
    dbm: &Dbm,
    buf: &Expr,
    offset: &Expr,
    src: &Expr,
    scale: i128,
    extra: i128,
    vmap: &FnVarMap,
) -> Option<(String, Option<FarkasCert>)> {
    if dbm.is_bottom() {
        return Some(("unreachable".to_owned(), None));
    }
    let bref = match buf.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let src_bref = match src.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &src_len_v = vmap.len_var.get(&src_bref)?;

    let form = eval_lin_form(offset, store, dbm, vmap)?;
    // Lower bound: `offset >= 0`.
    let lo_ok = eval_interval(offset, dbm, vmap).is_some_and(|(lo, _)| lo >= 0)
        || form
            .checked_scale(-1)
            .and_then(|neg| {
                let rhs = neg.constant.checked_neg()?;
                prove_farkas(store, dbm, &LinIneq::from_terms(neg.coeffs, rhs))
            })
            .is_some();
    if !lo_ok {
        return None;
    }

    let c_total = form.constant.checked_add(extra)?;
    // Fast DBM path for constant offset `c`.
    if form.coeffs.is_empty() {
        if scale == 1
            && let Some(d) = dbm.diff_upper(src_len_v, len_v)
            && d.checked_add(c_total).is_some_and(|s| s <= 0)
        {
            return Some((
                format!(
                    "fmt-dbm:0<={} && {}+{}<={}",
                    form.constant, c_total, vmap.names[src_len_v], vmap.names[len_v]
                ),
                None,
            ));
        }
        if let (Some(bl_lo), (_, Some(sl_hi))) = (dbm.bounds(len_v).0, dbm.bounds(src_len_v))
            && let Some(scaled) = scale.checked_mul(sl_hi)
            && c_total.checked_add(scaled).is_some_and(|s| s <= bl_lo)
        {
            return Some((
                format!("fmt-const:{c_total}+{scale}*{sl_hi}<={bl_lo}"),
                None,
            ));
        }
    }

    // General multi-variable Farkas path: `offset + scale * src.length - buf.length <= -extra`.
    let mut u_coeffs = form.coeffs.clone();
    let e_src = u_coeffs.entry(src_len_v).or_insert(0);
    *e_src = e_src.checked_add(scale)?;
    let e_len = u_coeffs.entry(len_v).or_insert(0);
    *e_len = e_len.checked_sub(1)?;
    let hi_goal = LinIneq::from_terms(u_coeffs, c_total.checked_neg()?);
    let cert = prove_farkas(store, dbm, &hi_goal)?;
    let desc = cert.format_human(&vmap.names);
    Some((desc, Some(cert)))
}

/// Prove `0 <= offset && offset + src.length <= buf.length` for dynamic `writeBytes(buf, offset, src)`
/// via DBM and/or Farkas linear-combination certificates (`LLP 0020.009` M1.5).
pub(crate) fn prove_farkas_buf_bytes(
    store: &LinFactStore,
    dbm: &Dbm,
    buf: &Expr,
    offset: &Expr,
    src: &Expr,
    vmap: &FnVarMap,
) -> Option<(String, Option<FarkasCert>)> {
    prove_farkas_buf_scaled(store, dbm, buf, offset, src, 1, 0, vmap)
}

/// Prove `0 <= offset && offset + 2 + 6 * src.length <= buf.length` for dynamic `writeJsonStr`.
/// @ref LLP 0020.018#31-verifier--bufformatwrite-core-extensions — RFC 8259 worst-case Farkas bound
pub(crate) fn prove_farkas_buf_json_str(
    store: &LinFactStore,
    dbm: &Dbm,
    buf: &Expr,
    offset: &Expr,
    src: &Expr,
    vmap: &FnVarMap,
) -> Option<(String, Option<FarkasCert>)> {
    prove_farkas_buf_scaled(store, dbm, buf, offset, src, 6, 2, vmap)
}

/// Apply precise post-call DBM + `LinFactStore` bounds for `dst = writeBytes/writeI32Dec/writeF64Dec(...)`
/// (handles both fresh `let next = ...` and self-updating `pos = write*(out, pos, ...)`!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn apply_buf_format_assign(
    state: &mut Dbm,
    facts: &mut LinFactStore,
    dst: LocalId,
    kind: BufFormatKind,
    buf: &Expr,
    offset: &Expr,
    value: &Expr,
    vmap: &FnVarMap,
) {
    if state.is_bottom() {
        return;
    }
    let Some(&dv) = vmap.local_var.get(&dst) else {
        return;
    };
    let pre_state = state.clone();
    let off_iv = eval_interval(offset, &pre_state, vmap);
    let off_lo = off_iv.map(|(lo, _)| lo.max(0)).unwrap_or(0);
    let off_hi = off_iv.map(|(_, hi)| hi);
    let off_lin = eval_lin_expr(offset, &pre_state, vmap);
    let off_form = eval_lin_form(offset, facts, &pre_state, vmap);
    let buf_len_v = match buf.kind {
        ExprKind::Local(l) => vmap.len_var.get(&BufRef::Local(l)).copied(),
        ExprKind::Global(g) => vmap.len_var.get(&BufRef::Global(g)).copied(),
        _ => None,
    };

    let bounded_w: Option<(i128, i128)> = match kind {
        BufFormatKind::I32Dec => Some((1, 11)),
        BufFormatKind::U32Dec => Some((1, 10)),
        BufFormatKind::F64Dec => Some((1, 25)),
        BufFormatKind::Bytes => match &value.kind {
            ExprKind::BytesLit(b) => {
                let k = b.len() as i128;
                Some((k, k))
            }
            _ => None,
        },
        BufFormatKind::JsonStr => match &value.kind {
            ExprKind::BytesLit(b) => {
                let k = crate::emit_c_f64::json_escaped_byte_len_const(b) as i128;
                Some((k, k))
            }
            _ => None,
        },
    };

    if let Some((min_w, max_w)) = bounded_w {
        let new_lo = off_lo.saturating_add(min_w).min(crate::verify_dbm::I32_MAX_128);
        let new_hi = off_hi
            .map(|h| h.saturating_add(max_w).min(crate::verify_dbm::I32_MAX_128))
            .unwrap_or(crate::verify_dbm::I32_MAX_128);

        if let Some(ol) = off_lin
            && ol.var == dv
        {
            // Self-updating `pos = write*(out, pos + ol.off, ...)`: shift DBM diffs & LinFactStore.
            let n = pre_state.len();
            let mut uppers = Vec::new();
            let mut lowers = Vec::new();
            for u in 1..n {
                if u == dv {
                    continue;
                }
                if let Some(c) = pre_state.diff_upper(dv, u)
                    && let Some(hi) = c.checked_add(ol.off).and_then(|x| x.checked_add(max_w))
                {
                    uppers.push((u, hi));
                }
                if let Some(c) = pre_state.diff_upper(u, dv)
                    && let Some(lo) = c.checked_sub(ol.off).and_then(|x| x.checked_sub(min_w))
                {
                    lowers.push((u, lo));
                }
            }
            state.forget(dv);
            for (u, hi) in uppers {
                state.add_diff(dv, u, hi);
            }
            for (u, lo) in lowers {
                state.add_diff(u, dv, lo);
            }
            state.add_range(dv, new_lo, new_hi);
            if let Some(blv) = buf_len_v {
                state.add_diff(dv, blv, 0);
            }
            // Shift LinFactStore facts mentioning `dv`:
            // `a * dv_old + rest <= rhs`:
            //   a > 0 => `dv_old >= dv_new - (ol.off + max_w)` => `rhs += a * (ol.off + max_w)`
            //   a < 0 => `dv_old <= dv_new - (ol.off + min_w)` => `rhs += a * (ol.off + min_w)`
            let mut next_facts = Vec::with_capacity(facts.facts.len());
            for f in &facts.facts {
                if let Some(&a) = f.coeffs.get(&dv) {
                    let delta = if a > 0 {
                        ol.off.checked_add(max_w)
                    } else {
                        ol.off.checked_add(min_w)
                    };
                    if let Some(d) = delta
                        && let Some(adj) = a.checked_mul(d)
                        && let Some(new_rhs) = f.rhs.checked_add(adj)
                    {
                        next_facts.push(LinIneq::from_terms(f.coeffs.clone(), new_rhs));
                    }
                } else {
                    next_facts.push(f.clone());
                }
            }
            facts.facts = next_facts;
            facts
                .prod_guards
                .retain(|g| g.len_var != dv && g.rows_var != dv && g.cols_var != dv);
        } else {
            state.forget(dv);
            facts.kill_var(dv);
            state.add_range(dv, new_lo, new_hi);
            if let Some(ol) = off_lin {
                if let Some(hi_d) = ol.off.checked_add(max_w) {
                    state.add_diff(dv, ol.var, hi_d);
                }
                if let Some(lo_d) = ol.off.checked_add(min_w).and_then(i128::checked_neg) {
                    state.add_diff(ol.var, dv, lo_d);
                }
            }
            if let Some(blv) = buf_len_v {
                state.add_diff(dv, blv, 0);
            }
            if let Some(of) = off_form
                && !of.coeffs.contains_key(&dv)
                && let Some(neg) = of.checked_scale(-1)
            {
                if let Some(hi_rhs) = of.constant.checked_add(max_w) {
                    let mut hi_c = neg.coeffs;
                    *hi_c.entry(dv).or_insert(0) += 1;
                    facts.add_fact(LinIneq::from_terms(hi_c, hi_rhs));
                }
                if let Some(lo_rhs) = of.constant.checked_neg().and_then(|c| c.checked_sub(min_w)) {
                    let mut lo_c = of.coeffs;
                    *lo_c.entry(dv).or_insert(0) -= 1;
                    facts.add_fact(LinIneq::from_terms(lo_c, lo_rhs));
                }
            }
        }
        return;
    }

    // Dynamic `writeBytes` (`dv == offset + slv`) or `writeJsonStr` (`offset + 2 <= dv <= offset + 2 + 6*slv`).
    let src_len_v = match value.kind {
        ExprKind::Local(l) => vmap.len_var.get(&BufRef::Local(l)).copied(),
        ExprKind::Global(g) => vmap.len_var.get(&BufRef::Global(g)).copied(),
        _ => None,
    };
    if let Some(slv) = src_len_v {
        let is_json = matches!(kind, BufFormatKind::JsonStr);
        let (min_extra, max_scale) = if is_json { (2i128, 6i128) } else { (0i128, 1i128) };
        let dyn_lo = off_lo.saturating_add(min_extra).min(crate::verify_dbm::I32_MAX_128);
        let dyn_hi = off_hi
            .and_then(|oh| pre_state.bounds(slv).1.map(|sh| (oh, sh)))
            .and_then(|(oh, sh)| max_scale.checked_mul(sh)?.checked_add(min_extra)?.checked_add(oh))
            .map(|h| h.min(crate::verify_dbm::I32_MAX_128))
            .unwrap_or(crate::verify_dbm::I32_MAX_128);
        if let Some(ol) = off_lin
            && ol.var == dv
        {
            let n = pre_state.len();
            let mut lowers = Vec::new();
            for u in 1..n {
                if u == dv {
                    continue;
                }
                if let Some(c) = pre_state.diff_upper(u, dv)
                    && let Some(lo) = c.checked_sub(ol.off).and_then(|x| x.checked_sub(min_extra))
                {
                    lowers.push((u, lo));
                }
            }
            state.forget(dv);
            for (u, lo) in lowers {
                state.add_diff(u, dv, lo);
            }
            state.add_range(dv, dyn_lo, dyn_hi);
            if !is_json {
                if let Some(neg_lo) = off_lo.checked_neg() {
                    state.add_diff(slv, dv, neg_lo);
                } else {
                    state.add_diff(slv, dv, 0);
                }
                if let Some(oh) = off_hi {
                    state.add_diff(dv, slv, oh);
                }
            }
            if let Some(blv) = buf_len_v {
                state.add_diff(dv, blv, 0);
            }
            // Sound substitution:
            //   Bytes:   dv_old = dv_new - ol.off - slv
            //   JsonStr: dv_new - ol.off - 2 - 6*slv <= dv_old <= dv_new - ol.off - 2
            let mut next_facts = Vec::with_capacity(facts.facts.len());
            for f in &facts.facts {
                if let Some(&a) = f.coeffs.get(&dv) {
                    if let Some(d_off) = ol.off.checked_add(min_extra)
                        && let Some(adj) = a.checked_mul(d_off)
                        && let Some(new_rhs) = f.rhs.checked_add(adj)
                    {
                        let mut c = f.coeffs.clone();
                        let slv_delta = if !is_json {
                            a.checked_neg()
                        } else if a > 0 {
                            a.checked_mul(-max_scale)
                        } else {
                            Some(0)
                        };
                        if let Some(sd) = slv_delta {
                            let entry = c.entry(slv).or_insert(0);
                            if let Some(ns) = entry.checked_add(sd) {
                                *entry = ns;
                                let ni = LinIneq::from_terms(c, new_rhs);
                                if !ni.coeffs.is_empty() {
                                    next_facts.push(ni);
                                }
                            }
                        }
                    }
                } else {
                    next_facts.push(f.clone());
                }
            }
            facts.facts = next_facts;
            // Seed linear upper bound from pre-state DBM (`dv <= oh` -> `dv_new - max_scale*slv <= oh + min_extra`)
            // and DBM differences (`dv <= u + c` -> `dv_new - u - max_scale*slv <= c + ol.off + min_extra`)
            // so callers whose initial cursor came from DBM (e.g. `let pos = 0;`) carry scaled bounds into Farkas!
            if let Some(oh) = off_hi
                && let Some(rhs) = oh.checked_add(min_extra)
            {
                facts.add_fact(LinIneq::from_terms([(dv, 1), (slv, -max_scale)], rhs));
            }
            for u in 1..n {
                if u == dv || u == slv {
                    continue;
                }
                if let Some(c) = pre_state.diff_upper(dv, u)
                    && let Some(rhs) = c.checked_add(ol.off).and_then(|x| x.checked_add(min_extra))
                {
                    facts.add_fact(LinIneq::from_terms([(dv, 1), (u, -1), (slv, -max_scale)], rhs));
                }
            }
            facts
                .prod_guards
                .retain(|g| g.len_var != dv && g.rows_var != dv && g.cols_var != dv);
        } else {
            state.forget(dv);
            facts.kill_var(dv);
            state.add_range(dv, dyn_lo, dyn_hi);
            if !is_json {
                if let Some(neg_lo) = off_lo.checked_neg() {
                    state.add_diff(slv, dv, neg_lo);
                } else {
                    state.add_diff(slv, dv, 0);
                }
                if let Some(oh) = off_hi {
                    state.add_diff(dv, slv, oh);
                }
            }
            if let Some(ol) = off_lin
                && let Some(neg) = ol.off.checked_add(min_extra).and_then(i128::checked_neg)
            {
                state.add_diff(ol.var, dv, neg);
            }
            if let Some(blv) = buf_len_v {
                state.add_diff(dv, blv, 0);
            }
            if let Some(of) = off_form
                && !of.coeffs.contains_key(&dv)
                && let Some(neg) = of.checked_scale(-1)
            {
                if let Some(hi_rhs) = of.constant.checked_add(min_extra) {
                    let mut hi_c = neg.coeffs;
                    let e_dv = hi_c.entry(dv).or_insert(0);
                    if let Some(ndv) = e_dv.checked_add(1) {
                        *e_dv = ndv;
                        let e_slv = hi_c.entry(slv).or_insert(0);
                        if let Some(nslv) = e_slv.checked_sub(max_scale) {
                            *e_slv = nslv;
                            facts.add_fact(LinIneq::from_terms(hi_c, hi_rhs));
                        }
                    }
                }
                if let Some(lo_rhs) = of.constant.checked_neg().and_then(|c| c.checked_sub(min_extra)) {
                    let mut lo_c = of.coeffs;
                    let e_dv = lo_c.entry(dv).or_insert(0);
                    if let Some(ndv) = e_dv.checked_sub(1) {
                        *e_dv = ndv;
                        if !is_json {
                            let e_slv = lo_c.entry(slv).or_insert(0);
                            if let Some(nslv) = e_slv.checked_add(1) {
                                *e_slv = nslv;
                                facts.add_fact(LinIneq::from_terms(lo_c, lo_rhs));
                            }
                        } else {
                            facts.add_fact(LinIneq::from_terms(lo_c, lo_rhs));
                        }
                    }
                }
            }
        }
        return;
    }

    // Fallback: unknown write width.
    state.forget(dv);
    facts.kill_var(dv);
    state.add_range(dv, off_lo, crate::verify_dbm::I32_MAX_128);
    if let Some(blv) = buf_len_v {
        state.add_diff(dv, blv, 0);
    }
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}
