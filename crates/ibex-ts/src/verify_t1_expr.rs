//! Tier-1 expression verification and obligation discharge (split from `verify_t1.rs`).

use crate::ir::*;
use crate::types::Ty;
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, I64_MAX_128, I64_MIN_128,
    U32_MAX_128, U64_MAX_128,
};
use crate::verify_farkas::{
    LinIneq, eval_lin_form, prove_2d_mul_no_overflow, prove_farkas, prove_farkas_buf_bytes,
    prove_farkas_or_2d_index,
};
use crate::verify_ranged::{
    check_ranged_call_args, check_ranged_expr, check_ranged_struct_fields,
};
use crate::verify_summary::{
    check_call_requires, prove_binary_access, prove_subarray_bounds,
};
use crate::verify_t1::{FnVerifier, ObligationStatus};
use crate::verify_t1_eval::*;
use crate::verify_v010::{check_checked_brand_expr, check_clamp_expr};

impl<'a> FnVerifier<'a> {
    pub(crate) fn check_expr(&mut self, e: &mut Expr, state: &mut Dbm) {
        if state.is_bottom() {
            return;
        }
        let span = e.span;
        let is_i32_midpoint =
            e.ty == Ty::I32 && recognize_midpoint(e, state, self.vmap).is_some();
        match &mut e.kind {
            ExprKind::Bin {
                op: BinOp::And,
                left,
                right,
            } => {
                self.check_expr(left, state);
                let mut s_rhs = crate::verify_v010::refine_cond_after_havoc(state, left, true, self.vmap);
                let base_facts = self.facts.clone();
                self.facts.refine_cond(left, true, &s_rhs, self.vmap);
                self.kill_pushed_facts(left);
                self.check_expr(right, &mut s_rhs);
                self.facts = base_facts.intersect(&self.facts);
                *state = state.join(&s_rhs);
            }
            ExprKind::Bin {
                op: BinOp::Or,
                left,
                right,
            } => {
                self.check_expr(left, state);
                let mut s_rhs = crate::verify_v010::refine_cond_after_havoc(state, left, false, self.vmap);
                let base_facts = self.facts.clone();
                self.facts.refine_cond(left, false, &s_rhs, self.vmap);
                self.kill_pushed_facts(left);
                self.check_expr(right, &mut s_rhs);
                self.facts = base_facts.intersect(&self.facts);
                *state = state.join(&s_rhs);
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.check_expr(cond, state);
                let mut s_t = crate::verify_v010::refine_cond_after_havoc(state, cond, true, self.vmap);
                let mut s_f = crate::verify_v010::refine_cond_after_havoc(state, cond, false, self.vmap);
                let base_facts = self.facts.clone();
                self.facts.refine_cond(cond, true, &s_t, self.vmap);
                self.kill_pushed_facts(cond);
                self.check_expr(then_expr, &mut s_t);
                let then_facts = std::mem::replace(&mut self.facts, base_facts);
                self.facts.refine_cond(cond, false, &s_f, self.vmap);
                self.kill_pushed_facts(cond);
                self.check_expr(else_expr, &mut s_f);
                self.facts = then_facts.intersect(&self.facts);
                *state = s_t.join(&s_f);
            }
            ExprKind::IndexGet {
                buf,
                index,
                unchecked,
            } => {
                self.check_expr(buf, state);
                self.check_expr(index, state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    if let Some(reason) = prove_buf_index(state, buf, index, self.vmap) {
                        *unchecked = true;
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "index read", &reason);
                    } else if let Some((reason, cert)) =
                        prove_farkas_or_2d_index(&self.facts, state, buf, index, 1, self.vmap)
                    {
                        *unchecked = true;
                        let seed = if let Some(c) = cert {
                            let lean = c.to_lean_check_expr();
                            self.farkas_certs.push(c);
                            lean
                        } else {
                            reason
                        };
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "index read", &seed);
                    } else {
                        self.push_obligation("bounds", line, col, ObligationStatus::Residual, "index read", "");
                        self.emit_buf_residual("bounds", "index read", line, col, buf, index, 1, state);
                    }
                }
            }
            ExprKind::SlabAtField {
                slab,
                index,
                unchecked,
                ..
            }
            | ExprKind::SlabRowRev {
                slab,
                index,
                unchecked,
            } => {
                self.check_expr(slab, state);
                self.check_expr(index, state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    if let Some(reason) = prove_buf_index(state, slab, index, self.vmap) {
                        *unchecked = true;
                        self.push_obligation("slab-bounds", line, col, ObligationStatus::Proved, "slab read", &reason);
                    } else {
                        self.push_obligation("slab-bounds", line, col, ObligationStatus::Residual, "slab read", "");
                        self.emit_buf_residual("slab-bounds", "slab read", line, col, slab, index, 1, state);
                    }
                }
            }
            ExprKind::I53Bin {
                op,
                left,
                right,
                unchecked,
                spec_exact,
            } => {
                self.check_expr(left, state);
                self.check_expr(right, state);
                if !*spec_exact && !*unchecked && self.discharge {
                    let (tlo, thi) = match e.ty {
                        Ty::I32 => (I32_MIN_128, I32_MAX_128),
                        Ty::U32 => (0, U32_MAX_128),
                        Ty::I53 => (I53_MIN_128, I53_MAX_128),
                        Ty::I64 => (I64_MIN_128, I64_MAX_128),
                        Ty::U64 => (0, U64_MAX_128),
                        _ => (I53_MIN_128, I53_MAX_128),
                    };
                    let iv_ok = eval_i53_bin_range(*op, left, right, state, self.vmap)
                        .filter(|&(lo, hi)| lo >= tlo && hi <= thi);
                    let extra_ok = iv_ok.is_none()
                        && (is_i32_midpoint
                            || (*op == BinOp::Mul
                                && e.ty == Ty::I32
                                && prove_2d_mul_no_overflow(&self.facts, state, left, right, self.vmap))
                            || (matches!(op, BinOp::Add | BinOp::Sub)
                                && eval_lin_form(left, &self.facts, state, self.vmap)
                                    .zip(eval_lin_form(right, &self.facts, state, self.vmap))
                                    .is_some_and(|(lf, rf)| {
                                        let Some(comb) =
                                            lf.checked_add(&rf, if *op == BinOp::Add { 1 } else { -1 })
                                        else {
                                            return false;
                                        };
                                        let lo_ok = eval_i53_bin_range(*op, left, right, state, self.vmap)
                                            .is_some_and(|(l, _)| l >= tlo)
                                            || comb
                                                .checked_scale(-1)
                                                .and_then(|neg| {
                                                    let rhs = comb.constant.checked_sub(tlo)?;
                                                    prove_farkas(
                                                        &self.facts,
                                                        state,
                                                        &LinIneq::from_terms(neg.coeffs, rhs),
                                                    )
                                                })
                                                .is_some();
                                        let hi_ok = eval_i53_bin_range(*op, left, right, state, self.vmap)
                                            .is_some_and(|(_, h)| h <= thi)
                                            || thi
                                                .checked_sub(comb.constant)
                                                .and_then(|rhs| {
                                                    prove_farkas(
                                                        &self.facts,
                                                        state,
                                                        &LinIneq::from_terms(comb.coeffs, rhs),
                                                    )
                                                })
                                                .is_some();
                                        lo_ok && hi_ok
                                    })));
                    let (line, col) = self.diags.line_col(span);
                    let kind_s = if e.ty == Ty::I53 { "i53-overflow" } else { "int-overflow" };
                    if let Some((lo, hi)) = iv_ok {
                        *unchecked = true;
                        self.push_obligation(kind_s, line, col, ObligationStatus::Proved, "exact integer arithmetic", &format!("int:[{lo},{hi}]"));
                    } else if extra_ok {
                        *unchecked = true;
                        self.push_obligation(kind_s, line, col, ObligationStatus::Proved, "exact integer arithmetic", "farkas-2d-int");
                    } else {
                        self.push_obligation(kind_s, line, col, ObligationStatus::Residual, "exact integer arithmetic", "");
                        self.emit_i53_residual(kind_s, *op, e.ty, left, right, line, col, state);
                    }
                }
            }
            ExprKind::Cast { to, arg, mode } => {
                self.check_expr(arg, state);
                if let CastMode::Checked { unchecked } = mode
                    && !*unchecked
                    && self.discharge
                    && arg.ty.is_int()
                {
                    let (tlo, thi) = match to {
                        Ty::I32 => (I32_MIN_128, I32_MAX_128),
                        Ty::U32 => (0, U32_MAX_128),
                        Ty::I53 => (I53_MIN_128, I53_MAX_128),
                        Ty::I64 => (I64_MIN_128, I64_MAX_128),
                        Ty::U64 => (0, U64_MAX_128),
                        _ => (I53_MIN_128, I53_MAX_128),
                    };
                    if let Some((lo, hi)) = eval_interval(arg, state, self.vmap)
                        && lo >= tlo
                        && hi <= thi
                    {
                        *unchecked = true;
                    }
                }
            }
            ExprKind::IntDiv {
                op,
                left,
                right,
                unchecked,
            } => {
                self.check_expr(left, state);
                self.check_expr(right, state);
                if !*unchecked && self.discharge {
                    let l_iv = eval_interval(left, state, self.vmap);
                    let r_iv = eval_interval(right, state, self.vmap);
                    let nonzero = matches!(r_iv, Some((rl, rh)) if rl > 0 || rh < 0);
                    let no_min_ovf = match op {
                        IntDivOp::CheckedIdiv | IntDivOp::CheckedImod => {
                            matches!(r_iv, Some((rl, rh)) if rl > -1 || rh < -1)
                                || matches!(l_iv, Some((ll, _)) if ll > I32_MIN_128)
                        }
                        IntDivOp::CheckedI64Div | IntDivOp::CheckedI64Mod => {
                            matches!(r_iv, Some((rl, rh)) if rl > -1 || rh < -1)
                                || matches!(l_iv, Some((ll, _)) if ll > I64_MIN_128)
                        }
                        _ => true,
                    };
                    let (line, col) = self.diags.line_col(span);
                    if nonzero && no_min_ovf {
                        *unchecked = true;
                        self.push_obligation("div-zero", line, col, ObligationStatus::Proved, "checked division", &format!("div:{l_iv:?}/{r_iv:?}"));
                    } else {
                        self.push_obligation("div-zero", line, col, ObligationStatus::Residual, "checked division", "");
                        self.emit_div_residual(*op, left, right, line, col, state);
                    }
                }
            }
            ExprKind::BinaryRead {
                kind,
                buf,
                offset,
                unchecked,
            } => {
                self.check_expr(buf, state);
                self.check_expr(offset, state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    if let Some(reason) =
                        prove_binary_access(state, buf, offset, kind.byte_width(), self.vmap)
                    {
                        *unchecked = true;
                        self.push_obligation(
                            "binary-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "binary read",
                            &reason,
                        );
                    } else if let Some((reason, cert)) = prove_farkas_or_2d_index(
                        &self.facts,
                        state,
                        buf,
                        offset,
                        kind.byte_width(),
                        self.vmap,
                    ) {
                        *unchecked = true;
                        let seed = if let Some(c) = cert {
                            let lean = c.to_lean_check_expr();
                            self.farkas_certs.push(c);
                            lean
                        } else {
                            reason
                        };
                        self.push_obligation(
                            "binary-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "binary read",
                            &seed,
                        );
                    } else {
                        self.push_obligation("binary-bounds", line, col, ObligationStatus::Residual, "binary read", "");
                        self.emit_buf_residual("binary-bounds", "binary read", line, col, buf, offset, kind.byte_width(), state);
                    }
                }
            }
            ExprKind::Wrap64Bin { left, right, .. } => {
                self.check_expr(left, state);
                self.check_expr(right, state);
            }
            ExprKind::Bit64Un { arg, .. } => {
                self.check_expr(arg, state);
            }
            ExprKind::FloatBits { args, .. } => {
                for a in args {
                    self.check_expr(a, state);
                }
            }
            ExprKind::SimdLoad {
                kind,
                buf,
                index,
                unchecked,
            } => {
                self.check_expr(buf, state);
                self.check_expr(index, state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    let w = kind.lanes();
                    if let Some(reason) = prove_binary_access(state, buf, index, w, self.vmap) {
                        *unchecked = true;
                        self.push_obligation("simd-bounds", line, col, ObligationStatus::Proved, "simd load", &reason);
                    } else if let Some((reason, cert)) =
                        prove_farkas_or_2d_index(&self.facts, state, buf, index, w, self.vmap)
                    {
                        *unchecked = true;
                        let seed = if let Some(c) = cert {
                            let lean = c.to_lean_check_expr();
                            self.farkas_certs.push(c);
                            lean
                        } else {
                            reason
                        };
                        self.push_obligation("simd-bounds", line, col, ObligationStatus::Proved, "simd load", &seed);
                    } else {
                        self.push_obligation("simd-bounds", line, col, ObligationStatus::Residual, "simd load", "");
                        self.emit_buf_residual("simd-bounds", "simd load", line, col, buf, index, w, state);
                    }
                }
            }
            ExprKind::SimdOp { args, .. } => {
                for a in args {
                    self.check_expr(a, state);
                }
            }
            ExprKind::ParseF64 {
                buf,
                start,
                end,
                unchecked,
            } => {
                self.check_expr(buf, state);
                self.check_expr(start, state);
                self.check_expr(end, state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    if let Some(reason) = prove_subarray_bounds(state, buf, start, end, self.vmap) {
                        *unchecked = true;
                        self.push_obligation(
                            "parse-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "parseF64",
                            &reason,
                        );
                    } else {
                        self.push_obligation(
                            "parse-bounds",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "parseF64",
                            "",
                        );
                        self.emit_subarray_residual(buf, start, end, line, col, state);
                    }
                }
            }
            ExprKind::BufFormatWrite {
                kind,
                buf,
                offset,
                value,
                unchecked,
            } => {
                self.check_expr(buf, state);
                self.check_expr(offset, state);
                self.check_expr(value, state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    let static_w: Option<u32> = match kind {
                        BufFormatKind::I32Dec => Some(11),
                        BufFormatKind::U32Dec => Some(10),
                        BufFormatKind::F64Dec => Some(25),
                        BufFormatKind::Bytes => match &value.kind {
                            ExprKind::BytesLit(b) => u32::try_from(b.len()).ok(),
                            _ => None,
                        },
                        BufFormatKind::JsonStr => match &value.kind {
                            ExprKind::BytesLit(b) => {
                                u32::try_from(crate::emit_c_f64::json_escaped_byte_len_const(b)).ok()
                            }
                            _ => None,
                        },
                    };
                    let label = match kind {
                        BufFormatKind::Bytes => "writeBytes",
                        BufFormatKind::I32Dec => "writeI32Dec",
                        BufFormatKind::U32Dec => "writeU32Dec",
                        BufFormatKind::F64Dec => "writeF64Dec",
                        BufFormatKind::JsonStr => "writeJsonStr",
                    };
                    if let Some(w) = static_w {
                        if let Some(reason) = prove_binary_access(state, buf, offset, w, self.vmap) {
                            *unchecked = true;
                            self.push_obligation(
                                "format-bounds",
                                line,
                                col,
                                ObligationStatus::Proved,
                                label,
                                &reason,
                            );
                        } else if let Some((reason, cert)) = prove_farkas_or_2d_index(
                            &self.facts,
                            state,
                            buf,
                            offset,
                            w,
                            self.vmap,
                        ) {
                            *unchecked = true;
                            let seed = if let Some(c) = cert {
                                let lean = c.to_lean_check_expr();
                                self.farkas_certs.push(c);
                                lean
                            } else {
                                reason
                            };
                            self.push_obligation(
                                "format-bounds",
                                line,
                                col,
                                ObligationStatus::Proved,
                                label,
                                &seed,
                            );
                        } else {
                            self.push_obligation(
                                "format-bounds",
                                line,
                                col,
                                ObligationStatus::Residual,
                                label,
                                "",
                            );
                            self.emit_buf_residual("format-bounds", label, line, col, buf, offset, w, state);
                        }
                    } else if let Some((reason, cert)) = match kind {
                        BufFormatKind::JsonStr => crate::verify_farkas::prove_farkas_buf_json_str(
                            &self.facts,
                            state,
                            buf,
                            offset,
                            value,
                            self.vmap,
                        ),
                        _ => prove_farkas_buf_bytes(&self.facts, state, buf, offset, value, self.vmap),
                    } {
                        *unchecked = true;
                        let seed = if let Some(c) = cert {
                            let lean = c.to_lean_check_expr();
                            self.farkas_certs.push(c);
                            lean
                        } else {
                            reason
                        };
                        self.push_obligation(
                            "format-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            label,
                            &seed,
                        );
                    } else {
                        self.push_obligation(
                            "format-bounds",
                            line,
                            col,
                            ObligationStatus::Residual,
                            label,
                            "",
                        );
                    }
                }
            }
            ExprKind::Bin { left, right, .. } => {
                self.check_expr(left, state);
                self.check_expr(right, state);
            }
            ExprKind::ValueArrayPush { arr, value } => {
                self.check_expr(arr, state);
                self.check_expr(value, state);
                self.havoc_va_target(state, arr, false);
            }
            ExprKind::ValueArrayPop { arr } => {
                self.check_expr(arr, state);
                self.havoc_va_target(state, arr, false);
            }
            ExprKind::ValueArrayClear { arr } => {
                self.check_expr(arr, state);
                self.havoc_va_target(state, arr, true);
            }
            ExprKind::Un { arg, .. }
            | ExprKind::FieldGet { base: arg, .. }
            | ExprKind::UnionTag { base: arg, .. }
            | ExprKind::UnionFieldGet { base: arg, .. }
            | ExprKind::LengthGet { buf: arg }
            | ExprKind::OpenSlab { bytes: arg, .. }
            | ExprKind::NewTypedArray { len: arg, .. }
            | ExprKind::NewValueArray {
                initial_cap: arg, ..
            }
            | ExprKind::FixedArrayRepeat { fill: arg, .. }
            | ExprKind::Old(arg) => self.check_expr(arg, state),
            ExprKind::FixedArrayLit { elems, .. } => {
                for a in elems.iter_mut() {
                    self.check_expr(a, state);
                }
            }
            ExprKind::FixedArrayInit { iv, body, .. } => {
                let mut inner = state.clone();
                let has_va = crate::verify_v010::expr_has_va_havoc(body);
                if has_va {
                    // Sound over-approximation across all iterations i = 0..N-1: havoc any
                    // ValueArray lengths touched by `body` BEFORE verifying `body` AND on `state`/`facts`!
                    crate::verify_v010::havoc_push_effects(&mut inner, body, self.vmap);
                }
                if let Ty::FixedArray(_, n) = e.ty
                    && let Some(&v) = self.vmap.local_var.get(iv)
                {
                    inner.forget(v);
                    inner.add_diff(0, v, 0);
                    inner.add_diff(v, 0, (n as i128) - 1);
                }
                self.check_expr(body, &mut inner);
                if has_va {
                    crate::verify_v010::havoc_push_effects(state, body, self.vmap);
                    let mut touched = std::collections::BTreeSet::new();
                    crate::verify_v010::collect_pushed_locals_expr(body, &mut touched);
                    for l in touched {
                        if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l)) {
                            self.facts.kill_var(lv);
                        }
                    }
                    if crate::verify_v010::expr_touches_global_va(body) {
                        for &lv in &self.vmap.global_va_len_vars {
                            self.facts.kill_var(lv);
                        }
                        for &lv in &self.vmap.param_va_len_vars {
                            self.facts.kill_var(lv);
                        }
                    }
                }
            }
            ExprKind::FixedArrayWith {
                base,
                index,
                value,
                unchecked,
                ..
            } => {
                self.check_expr(base, state);
                self.check_expr(index, state);
                self.check_expr(value, state);
                if let Ty::FixedArray(_, n) = e.ty {
                    let proved = state.is_bottom()
                        || eval_interval(index, state, self.vmap)
                            .is_some_and(|(lo, hi)| lo >= 0 && hi < n as i128);
                    if proved && self.discharge {
                        *unchecked = true;
                    }
                    let (line, col) = self.diags.line_col(e.span);
                    self.push_obligation(
                        "bounds",
                        line,
                        col,
                        if proved {
                            ObligationStatus::Proved
                        } else {
                            ObligationStatus::Residual
                        },
                        "fixedArrayWith",
                        &format!("0<=idx<{n}"),
                    );
                }
            }
            ExprKind::Call { callee, args } => {
                for a in args.iter_mut() {
                    self.check_expr(a, state);
                }
                if self.discharge {
                    let ci = callee.0 as usize;
                    if let Some(sum) = self.fn_summaries.get_mut(ci) {
                        sum.call_count += 1;
                        if !sum.requires_clauses.is_empty() {
                            let checks = check_call_requires(state, sum, args, self.vmap);
                            let (line, col) = self.diags.line_col(span);
                            let mut all_ok = true;
                            for (ok, lbl) in checks {
                                all_ok &= ok;
                                self.push_obligation(
                                    "call-requires",
                                    line,
                                    col,
                                    if ok {
                                        ObligationStatus::Proved
                                    } else {
                                        ObligationStatus::Residual
                                    },
                                    &lbl,
                                    if ok { "dbm-call-req" } else { "" },
                                );
                                if !ok {
                                    self.push_repair_packet(
                                        "call-requires",
                                        line,
                                        col,
                                        &lbl,
                                        &lbl,
                                        state,
                                        None,
                                        None,
                                        None,
                                        false,
                                        lbl.clone(),
                                        true,
                                    );
                                }
                            }
                            if !all_ok {
                                self.fn_summaries[ci].all_callers_proved_requires = false;
                                self.fn_summaries[ci].all_callers_proved_requires_boundary = false;
                            } else if self.caller_depends_on_requires {
                                self.fn_summaries[ci].all_callers_proved_requires = false;
                            }
                        }
                    }
                    check_ranged_call_args(self, ci, args, state);
                }
                for a in args.iter() {
                    if matches!(a.ty, Ty::ValueArray(_)) {
                        self.havoc_va_target(state, a, false);
                    }
                }
                crate::verify_v010::havoc_all_global_va_lens(state, self.vmap);
                crate::verify_v010::havoc_all_param_va_lens(state, self.vmap);
                for &glv in &self.vmap.global_va_len_vars {
                    self.facts.kill_var(glv);
                }
                for &plv in &self.vmap.param_va_len_vars {
                    self.facts.kill_var(plv);
                }
            }
            ExprKind::CallParam { args, .. } => {
                for a in args.iter_mut() {
                    self.check_expr(a, state);
                }
                for a in args.iter() {
                    if matches!(a.ty, Ty::ValueArray(_)) {
                        self.havoc_va_target(state, a, false);
                    }
                }
                crate::verify_v010::havoc_all_global_va_lens(state, self.vmap);
                crate::verify_v010::havoc_all_param_va_lens(state, self.vmap);
                for &glv in &self.vmap.global_va_len_vars {
                    self.facts.kill_var(glv);
                }
                for &plv in &self.vmap.param_va_len_vars {
                    self.facts.kill_var(plv);
                }
            }
            ExprKind::StructLit {
                struct_id,
                fields,
                eval_order,
            }
            | ExprKind::UnionLit {
                struct_id,
                fields,
                eval_order,
                ..
            } => {
                if eval_order.len() == fields.len() {
                    for &fi in eval_order.iter() {
                        self.check_expr(&mut fields[fi], state);
                    }
                } else {
                    for a in fields.iter_mut() {
                        self.check_expr(a, state);
                    }
                }
                check_ranged_struct_fields(self, *struct_id, fields, state);
            }
            ExprKind::Math { args, .. } | ExprKind::StrOp { args, .. } => {
                for a in args {
                    self.check_expr(a, state);
                }
            }
            ExprKind::StrSlice {
                base,
                start,
                end,
                unchecked,
            } => {
                self.check_expr(base, state);
                self.check_expr(start, state);
                self.check_expr(end, state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    if let Some(reason) = prove_subarray_bounds(state, base, start, end, self.vmap) {
                        *unchecked = true;
                        self.push_obligation(
                            "strslice-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "strSlice",
                            &reason,
                        );
                    } else {
                        self.push_obligation(
                            "strslice-bounds",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "strSlice",
                            "",
                        );
                        self.emit_subarray_residual(base, start, end, line, col, state);
                    }
                }
            }
            ExprKind::Subarray {
                base,
                start,
                end,
                unchecked,
            } => {
                self.check_expr(base, state);
                self.check_expr(start, state);
                self.check_expr(end, state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    if let Some(reason) = prove_subarray_bounds(state, base, start, end, self.vmap) {
                        *unchecked = true;
                        self.push_obligation(
                            "subarray-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "subarray slice",
                            &reason,
                        );
                    } else if let Some((reason, cert)) =
                        crate::verify_farkas_buf::prove_farkas_subarray_bounds(
                            &self.facts,
                            state,
                            base,
                            start,
                            end,
                            self.vmap,
                        )
                    {
                        *unchecked = true;
                        let seed = if let Some(c) = cert {
                            let lean = c.to_lean_check_expr();
                            self.farkas_certs.push(c);
                            lean
                        } else {
                            reason
                        };
                        self.push_obligation(
                            "subarray-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "subarray slice",
                            &seed,
                        );
                    } else {
                        self.push_obligation(
                            "subarray-bounds",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "subarray slice",
                            "",
                        );
                        self.emit_subarray_residual(base, start, end, line, col, state);
                    }
                }
            }
            ExprKind::Clamp {
                val,
                lo,
                hi,
                unchecked,
            } => {
                self.check_expr(val, state);
                self.check_expr(lo, state);
                self.check_expr(hi, state);
                check_clamp_expr(self, lo, hi, unchecked, span, state);
            }
            ExprKind::RangedCheck {
                expr,
                lo,
                hi,
                runtime_checked,
                unchecked,
            } => {
                self.check_expr(expr, state);
                if *runtime_checked {
                    check_checked_brand_expr(self, expr, (*lo, *hi), unchecked, span, state);
                } else {
                    check_ranged_expr(self, "ranged-brand", "branded value", expr, (*lo, *hi), span, state);
                }
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.check_expr(lo, state);
                self.check_expr(hi, state);
                self.check_expr(body, state);
            }
            _ => {}
        }
    }
}
