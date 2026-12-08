//! Buffer-format Farkas proofs & post-call cursor transfer (split from `verify_farkas.rs`).
//!
//! Covers dynamic `writeBytes`/`writeJsonStr` capacity bounds and self-updating cursor transfers.

use crate::ir::*;
use crate::verify_dbm::Dbm;
use crate::verify_farkas::{FarkasCert, LinFactStore, LinIneq, eval_lin_form, prove_farkas};
use crate::verify_t1::FnVarMap;
use crate::verify_t1_eval::{eval_interval, eval_lin_expr};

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

/// Prove `0 <= start <= end <= base.length` for `.subarray(start, end)` / `arenaAlloc`
/// using Farkas linear-combination certificates (`LLP 0020.021 §3.2`).
pub(crate) fn prove_farkas_subarray_bounds(
    store: &LinFactStore,
    dbm: &Dbm,
    base: &Expr,
    start: &Expr,
    end: &Expr,
    vmap: &FnVarMap,
) -> Option<(String, Option<FarkasCert>)> {
    if dbm.is_bottom() {
        return Some(("unreachable".to_owned(), None));
    }
    let bref = match base.kind {
        ExprKind::Local(l) => BufRef::Local(l),
        ExprKind::Global(g) => BufRef::Global(g),
        _ => return None,
    };
    let &len_v = vmap.len_var.get(&bref)?;
    let sf = eval_lin_form(start, store, dbm, vmap)?;
    let ef = eval_lin_form(end, store, dbm, vmap)?;

    // 1. `start >= 0` (`-start <= 0`)
    let start_nonneg = eval_interval(start, dbm, vmap).is_some_and(|(lo, _)| lo >= 0)
        || sf
            .checked_scale(-1)
            .and_then(|neg| {
                let rhs = neg.constant.checked_neg()?;
                prove_farkas(store, dbm, &LinIneq::from_terms(neg.coeffs, rhs))
            })
            .is_some();
    if !start_nonneg {
        return None;
    }

    // 2. `start <= end` (`start - end <= 0`)
    let start_le_end = matches!(
        (eval_interval(start, dbm, vmap), eval_interval(end, dbm, vmap)),
        (Some((_, sh)), Some((el, _))) if sh <= el
    ) || sf
        .checked_add(&ef, -1)
        .and_then(|diff| {
            let rhs = diff.constant.checked_neg()?;
            prove_farkas(store, dbm, &LinIneq::from_terms(diff.coeffs, rhs))
        })
        .is_some();
    if !start_le_end {
        return None;
    }

    // 3. `end <= base.length` (`end - base.length <= 0`)
    let mut hi_c = ef.coeffs.clone();
    let e_len = hi_c.entry(len_v).or_insert(0);
    *e_len = e_len.checked_sub(1)?;
    let hi_goal = LinIneq::from_terms(hi_c, ef.constant.checked_neg()?);
    let cert = prove_farkas(store, dbm, &hi_goal)?;
    let desc = cert.format_human(&vmap.names);
    Some((desc, Some(cert)))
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
            facts
                .equalities
                .retain(|&k, f| k != dv && !f.coeffs.contains_key(&dv));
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
            facts
                .equalities
                .retain(|&k, f| k != dv && !f.coeffs.contains_key(&dv));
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
