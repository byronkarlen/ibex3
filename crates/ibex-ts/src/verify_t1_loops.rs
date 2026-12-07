//! Loop fixpoint inference, user `invariant(...)` induction, termination checking,
//! and template Houdini for `verify_t1.rs` (split to keep files well under 1,500 lines).

use std::collections::{BTreeMap, BTreeSet};

use crate::certify_scan::has_any_checked_indexing_stmts;
use crate::diag::DiagBag;
use crate::ir::*;
use crate::repair_packet::run_template_houdini;
use crate::types::Ty;
use crate::verify_dbm::{Dbm, I32_MAX_128, MAX_DBM_VARS};
use crate::verify_farkas::LinFactStore;
use crate::verify_ranged::strengthen_ranged_locals;
use crate::verify_summary::{
    FnSummary, collect_fn_thresholds, leading_loop_invariants, prove_while_decreases,
    try_strengthen_with_user_invariants,
};
use crate::verify_t1::{FlowOut, FnVarMap, FnVerifier, LinVal, LoopWitness, ObligationStatus};
use crate::verify_t1_eval::*;

/// Read-only simulation helper for `verify_summary::prove_while_decreases`.
pub(crate) fn sim_step_stmts(
    stmts: &mut [Stmt],
    state: Dbm,
    vmap: &FnVarMap,
    diags: &mut DiagBag,
    fn_summaries: &mut [FnSummary],
) -> (Dbm, Dbm) {
    let mut dummy_obs = Vec::new();
    let mut dummy_wit = Vec::new();
    let mut dummy_rp = Vec::new();
    let mut dummy_lf = Vec::new();
    let mut dummy_fc = Vec::new();
    let mut dummy_unp = false;
    let mut sim = FnVerifier {
        fn_name: "",
        ret_ty: Ty::Void,
        ret_range: None,
        local_ranges: &[],
        local_names: &[],
        struct_field_ranges: &[],
        vmap,
        diags,
        obligations: &mut dummy_obs,
        loop_witnesses: &mut dummy_wit,
        repair_packets: &mut dummy_rp,
        line_facts: &mut dummy_lf,
        farkas_certs: &mut dummy_fc,
        facts: LinFactStore::default(),
        recorded_lines: BTreeSet::new(),
        fn_summaries,
        unproved_while: &mut dummy_unp,
        ob_seq: 0,
        discharge: false,
        houdini_hints: Vec::new(),
        packet_meta: None,
        cur_stmt_span: 0,
        cur_stmt_in_block: false,
        in_loop: false,
        loop_body_open_brace_end: None,
        caller_depends_on_requires: false,
        has_opaque_branch: false,
    };
    let o = sim.exec_stmts(stmts, state);
    (o.normal, o.continues)
}

pub(crate) fn sim_step_stmt(
    stmt: &mut Stmt,
    state: Dbm,
    vmap: &FnVarMap,
    diags: &mut DiagBag,
    fn_summaries: &mut [FnSummary],
) -> (Dbm, Dbm) {
    let mut dummy_obs = Vec::new();
    let mut dummy_wit = Vec::new();
    let mut dummy_rp = Vec::new();
    let mut dummy_lf = Vec::new();
    let mut dummy_fc = Vec::new();
    let mut dummy_unp = false;
    let mut sim = FnVerifier {
        fn_name: "",
        ret_ty: Ty::Void,
        ret_range: None,
        local_ranges: &[],
        local_names: &[],
        struct_field_ranges: &[],
        vmap,
        diags,
        obligations: &mut dummy_obs,
        loop_witnesses: &mut dummy_wit,
        repair_packets: &mut dummy_rp,
        line_facts: &mut dummy_lf,
        farkas_certs: &mut dummy_fc,
        facts: LinFactStore::default(),
        recorded_lines: BTreeSet::new(),
        fn_summaries,
        unproved_while: &mut dummy_unp,
        ob_seq: 0,
        discharge: false,
        houdini_hints: Vec::new(),
        packet_meta: None,
        cur_stmt_span: 0,
        cur_stmt_in_block: false,
        in_loop: false,
        loop_body_open_brace_end: None,
        caller_depends_on_requires: false,
        has_opaque_branch: false,
    };
    let o = sim.exec_stmt(stmt, state);
    (o.normal, o.continues)
}

impl<'a> FnVerifier<'a> {
    pub(crate) fn havoc_va_target(&mut self, state: &mut Dbm, arr: &Expr, exact_zero: bool) {
        crate::verify_v010::havoc_va_expr_direct(state, arr, self.vmap, exact_zero);
        match arr.kind {
            ExprKind::Local(l) => {
                if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l)) {
                    self.facts.kill_var(lv);
                    if self.vmap.param_va_len_vars.contains(&lv) {
                        for &glv in &self.vmap.global_va_len_vars {
                            self.facts.kill_var(glv);
                        }
                        for &plv in &self.vmap.param_va_len_vars {
                            self.facts.kill_var(plv);
                        }
                    }
                }
            }
            ExprKind::Global(g) => {
                if let Some(&lv) = self.vmap.len_var.get(&BufRef::Global(g)) {
                    self.facts.kill_var(lv);
                }
                for &plv in &self.vmap.param_va_len_vars {
                    self.facts.kill_var(plv);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn exec_switch_union(
        &mut self,
        scrutinee: LocalId,
        arms: &mut [UnionSwitchArm],
        default_body: &mut [Stmt],
        has_default: bool,
        state: Dbm,
    ) -> FlowOut {
        let n = self.vmap.n();
        let mut normal = Dbm::bottom(n);
        let breaks = Dbm::bottom(n);
        let mut continues = Dbm::bottom(n);
        let mut returns = Vec::new();
        let base_facts = self.facts.clone();
        let mut merged_facts: Option<LinFactStore> = None;
        let prev_in_block = self.cur_stmt_in_block;
        self.cur_stmt_in_block = false;
        let mut pending_fallthrough: Option<Dbm> = None;
        let mut pending_facts: Option<LinFactStore> = None;
        for a in arms {
            let mut arm_s = state.clone();
            if let Some(&tv) = self.vmap.union_tag_var.get(&scrutinee) {
                arm_s.add_range(tv, a.tag as i128, a.tag as i128);
            }
            let mut arm_facts = base_facts.clone();
            if let Some(ft) = pending_fallthrough.take() {
                arm_s = join_preserving_union_arms(&arm_s, &ft, self.vmap);
                arm_facts = crate::verify_t1::join_opt_facts(Some(arm_facts), pending_facts.take())
                    .unwrap_or_default();
            }
            if a.body.is_empty() {
                pending_fallthrough = Some(arm_s);
                pending_facts = Some(arm_facts);
                continue;
            }
            self.facts = arm_facts;
            let o = self.exec_stmts(&mut a.body, arm_s);
            let arm_exit = o.normal.join(&o.breaks);
            if !o.normal.is_bottom() {
                merged_facts = crate::verify_t1::join_opt_facts(merged_facts, Some(self.facts.clone()));
            }
            if !o.breaks.is_bottom() {
                merged_facts = crate::verify_t1::join_opt_facts(
                    merged_facts,
                    Some(o.break_facts.unwrap_or_default()),
                );
            }
            normal = join_preserving_union_arms(&normal, &arm_exit, self.vmap);
            continues = continues.join(&o.continues);
            returns.extend(o.returns);
        }
        if has_default || !default_body.is_empty() || pending_fallthrough.is_some() {
            let mut def_s = state;
            let mut def_facts = base_facts.clone();
            if let Some(ft) = pending_fallthrough.take() {
                def_s = join_preserving_union_arms(&def_s, &ft, self.vmap);
                def_facts = crate::verify_t1::join_opt_facts(Some(def_facts), pending_facts.take())
                    .unwrap_or_default();
            }
            self.facts = def_facts;
            let o = if default_body.is_empty() {
                FlowOut::normal(def_s)
            } else {
                self.exec_stmts(default_body, def_s)
            };
            let arm_exit = o.normal.join(&o.breaks);
            if !o.normal.is_bottom() {
                merged_facts = crate::verify_t1::join_opt_facts(merged_facts, Some(self.facts.clone()));
            }
            if !o.breaks.is_bottom() {
                merged_facts = crate::verify_t1::join_opt_facts(
                    merged_facts,
                    Some(o.break_facts.unwrap_or_default()),
                );
            }
            normal = normal.join(&arm_exit);
            continues = continues.join(&o.continues);
            returns.extend(o.returns);
        }
        self.cur_stmt_in_block = prev_in_block;
        self.facts = merged_facts.unwrap_or(base_facts);
        FlowOut {
            normal,
            breaks,
            break_facts: None,
            continues,
            returns,
        }
    }

    pub(crate) fn exec_switch_int(
        &mut self,
        scrutinee: &mut Expr,
        arms: &mut [(i32, Vec<Stmt>)],
        default_body: &mut [Stmt],
        mut state: Dbm,
    ) -> FlowOut {
        let n = self.vmap.n();
        self.check_expr(scrutinee, &mut state);
        let s_lin = eval_lin_expr(scrutinee, &state, self.vmap);
        let mut normal = Dbm::bottom(n);
        let mut continues = Dbm::bottom(n);
        let mut returns = Vec::new();
        let base_facts = self.facts.clone();
        let mut merged_facts: Option<LinFactStore> = None;
        let prev_in_block = self.cur_stmt_in_block;
        self.cur_stmt_in_block = false;
        let mut pending_fallthrough: Option<Dbm> = None;
        let mut pending_facts: Option<LinFactStore> = None;
        for (tag, body) in arms {
            let mut arm_s = state.clone();
            if let Some(lv) = s_lin
                && lv.var != 0
            {
                let target = (*tag as i128) - lv.off;
                arm_s.add_range(lv.var, target, target);
            }
            let mut arm_facts = base_facts.clone();
            if let Some(ft) = pending_fallthrough.take() {
                arm_s = arm_s.join(&ft);
                arm_facts = crate::verify_t1::join_opt_facts(Some(arm_facts), pending_facts.take())
                    .unwrap_or_default();
            }
            // Empty `case X:` falls directly into the next case or `default` (matching check_stmt/emit_c/emit_js).
            if body.is_empty() {
                pending_fallthrough = Some(arm_s);
                pending_facts = Some(arm_facts);
                continue;
            }
            self.facts = arm_facts;
            let o = self.exec_stmts(body, arm_s);
            let arm_exit = o.normal.join(&o.breaks);
            if !o.normal.is_bottom() {
                merged_facts = crate::verify_t1::join_opt_facts(merged_facts, Some(self.facts.clone()));
            }
            if !o.breaks.is_bottom() {
                merged_facts = crate::verify_t1::join_opt_facts(
                    merged_facts,
                    Some(o.break_facts.unwrap_or_default()),
                );
            }
            normal = normal.join(&arm_exit);
            continues = continues.join(&o.continues);
            returns.extend(o.returns);
        }
        let mut def_s = state;
        let mut def_facts = base_facts.clone();
        if let Some(ft) = pending_fallthrough.take() {
            def_s = def_s.join(&ft);
            def_facts = crate::verify_t1::join_opt_facts(Some(def_facts), pending_facts.take())
                .unwrap_or_default();
        }
        self.facts = def_facts;
        let o_def = if default_body.is_empty() {
            FlowOut::normal(def_s)
        } else {
            self.exec_stmts(default_body, def_s)
        };
        let def_exit = o_def.normal.join(&o_def.breaks);
        if !o_def.normal.is_bottom() {
            merged_facts = crate::verify_t1::join_opt_facts(merged_facts, Some(self.facts.clone()));
        }
        if !o_def.breaks.is_bottom() {
            merged_facts = crate::verify_t1::join_opt_facts(
                merged_facts,
                Some(o_def.break_facts.unwrap_or_default()),
            );
        }
        self.cur_stmt_in_block = prev_in_block;
        self.facts = merged_facts.unwrap_or(base_facts);
        normal = normal.join(&def_exit);
        continues = continues.join(&o_def.continues);
        returns.extend(o_def.returns);
        FlowOut {
            normal,
            breaks: Dbm::bottom(n),
            break_facts: None,
            continues,
            returns,
        }
    }

    pub(crate) fn exec_counted_for(&mut self, cf: &mut CountedFor, mut entry: Dbm) -> FlowOut {
        self.check_expr(&mut cf.init, &mut entry);
        self.check_expr(&mut cf.limit, &mut entry);
        apply_assign(&mut entry, cf.iv, &cf.init, self.vmap);

        let raw_lim_lin = eval_lin_expr(&cf.limit, &entry, self.vmap);
        let lim_iv = eval_interval(&cf.limit, &entry, self.vmap);

        // Snapshot `cf.limit` into an immutable entry DBM variable matching C/JS `const lim = ...;`!
        let lim_lin = if let Some(&snap_v) = self.vmap.for_lim_var.get(&cf.span) {
            if let Some(rl) = raw_lim_lin {
                if rl.var == 0 {
                    entry.assign_const(snap_v, rl.off);
                } else {
                    entry.assign_var_plus_const(snap_v, rl.var, rl.off);
                }
                Some(LinVal { var: snap_v, off: 0 })
            } else if let Some((lo, hi)) = lim_iv {
                entry.assign_interval(snap_v, Some(lo), Some(hi));
                Some(LinVal { var: snap_v, off: 0 })
            } else {
                None
            }
        } else {
            raw_lim_lin
        };

        let assume_for_cond = |st: &Dbm, want_true: bool| -> Dbm {
            let Some(&iv_v) = self.vmap.local_var.get(&cf.iv) else {
                return st.clone();
            };
            let mut d = st.clone();
            let op = if cf.step > 0 {
                if cf.inclusive {
                    if want_true { BinOp::Le } else { BinOp::Gt }
                } else if want_true {
                    BinOp::Lt
                } else {
                    BinOp::Ge
                }
            } else if cf.inclusive {
                if want_true { BinOp::Ge } else { BinOp::Lt }
            } else if want_true {
                BinOp::Gt
            } else {
                BinOp::Le
            };
            let lhs = LinVal { var: iv_v, off: 0 };
            if let Some(rhs) = lim_lin {
                add_lin_cmp(&mut d, op, lhs, rhs);
            } else if let Some((lo, hi)) = lim_iv {
                match op {
                    BinOp::Lt => d.add_upper(iv_v, hi - 1),
                    BinOp::Le => d.add_upper(iv_v, hi),
                    BinOp::Gt => d.add_lower(iv_v, lo + 1),
                    BinOp::Ge => d.add_lower(iv_v, lo),
                    _ => {}
                }
            }
            d
        };

        let step_body_once =
            |body: &mut [Stmt],
             st: &Dbm,
             vmap: &FnVarMap,
             diags: &mut DiagBag,
             summaries: &mut [FnSummary]|
             -> FlowOut {
                let mut dummy_obs = Vec::new();
                let mut dummy_wit = Vec::new();
                let mut dummy_rp = Vec::new();
                let mut dummy_lf = Vec::new();
                let mut dummy_fc = Vec::new();
                let mut dummy_unp = false;
                let mut sim = FnVerifier {
                    fn_name: "",
                    ret_ty: Ty::Void,
                    ret_range: None,
                    local_ranges: &[],
                    local_names: &[],
                    struct_field_ranges: &[],
                    vmap,
                    diags,
                    obligations: &mut dummy_obs,
                    loop_witnesses: &mut dummy_wit,
                    repair_packets: &mut dummy_rp,
                    line_facts: &mut dummy_lf,
                    farkas_certs: &mut dummy_fc,
                    facts: LinFactStore::default(),
                    recorded_lines: BTreeSet::new(),
                    fn_summaries: summaries,
                    unproved_while: &mut dummy_unp,
                    ob_seq: 0,
                    discharge: false,
                    houdini_hints: Vec::new(),
                    packet_meta: None,
                    cur_stmt_span: 0,
                    cur_stmt_in_block: false,
                    in_loop: false,
                    loop_body_open_brace_end: None,
                    caller_depends_on_requires: false,
        has_opaque_branch: false,
                };
                let b_in = assume_for_cond(st, true);
                let mut out = sim.exec_stmts(body, b_in);
                let mut back = out.normal.join(&out.continues);
                if let Some(&iv_v) = vmap.local_var.get(&cf.iv) {
                    back.assign_var_plus_const(iv_v, iv_v, cf.step as i128);
                }
                out.normal = back;
                out
            };

        // 1. Fixpoint inference (Miné 2006).
        let mut inv = entry.clone();
        for iter in 0..20 {
            let inv_c = inv.closed();
            let out = step_body_once(&mut cf.body, &inv_c, self.vmap, self.diags, self.fn_summaries);
            let next = entry.join(&out.normal);
            if next.le(&inv) {
                break;
            }
            inv = if iter < 2 {
                next
            } else if iter < 12 {
                inv.widen(&next, &self.vmap.thresholds)
            } else {
                inv.widen(&next, &[])
            };
        }
        inv.close_canonical();
        for _ in 0..2 {
            let out = step_body_once(&mut cf.body, &inv, self.vmap, self.diags, self.fn_summaries);
            let cand = entry.join(&out.normal);
            if cand.le(&inv) {
                let verify =
                    step_body_once(&mut cf.body, &cand, self.vmap, self.diags, self.fn_summaries);
                if entry.le(&cand) && verify.normal.le(&cand) {
                    inv = cand;
                }
            }
        }

        // 2. Witness check + user-written `invariant(...)` inductive strengthening!
        let check_out = step_body_once(&mut cf.body, &inv, self.vmap, self.diags, self.fn_summaries);
        let mut inductive = entry.le(&inv) && check_out.normal.le(&inv);
        let mut safe_inv = if inductive {
            inv
        } else {
            let mut fallback = entry.clone();
            let mut modified = BTreeSet::new();
            modified.insert(cf.iv);
            collect_assigned_locals(&cf.body, &mut modified);
            let mut touched_param_va = false;
            for l in modified {
                if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l))
                    && self.vmap.param_va_len_vars.contains(&lv)
                {
                    touched_param_va = true;
                }
                forget_local_dbm(&mut fallback, l, self.vmap);
            }
            if touched_param_va || crate::verify_v010::stmts_touch_global_va(&cf.body) {
                crate::verify_v010::havoc_all_global_va_lens(&mut fallback, self.vmap);
                crate::verify_v010::havoc_all_param_va_lens(&mut fallback, self.vmap);
            }
            fallback
        };
        let user_invs = leading_loop_invariants(&cf.body);
        if !user_invs.is_empty()
            && let Some(strengthened) = try_strengthen_with_user_invariants(
                &entry,
                &safe_inv,
                &user_invs,
                self.vmap,
                &mut |st| {
                    step_body_once(&mut cf.body, st, self.vmap, self.diags, self.fn_summaries)
                        .normal
                },
            )
        {
            safe_inv = strengthened;
            inductive = true;
        }
        if let Some(strengthened) = strengthen_ranged_locals(
            &entry,
            &safe_inv,
            self.local_ranges,
            self.vmap,
            &mut |st| {
                step_body_once(&mut cf.body, st, self.vmap, self.diags, self.fn_summaries).normal
            },
        ) {
            safe_inv = strengthened;
            inductive = true;
        }
        let prev_hints = std::mem::take(&mut self.houdini_hints);
        if self.discharge && has_any_checked_indexing_stmts(&cf.body) {
            self.houdini_hints = run_template_houdini(&entry, self.vmap, &mut |st| {
                step_body_once(&mut cf.body, st, self.vmap, self.diags, self.fn_summaries).normal
            });
        }

        // 3. Final verification & obligation discharge pass over body under `safe_inv ∧ cond`.
        // Preserve multi-variable linear facts over loop-unmodified variables across the loop!
        let mut loop_mod_locals = BTreeSet::new();
        loop_mod_locals.insert(cf.iv);
        collect_assigned_locals(&cf.body, &mut loop_mod_locals);
        let mut loop_mod_vars = BTreeSet::new();
        let mut loop_touched_param_va = false;
        for l in &loop_mod_locals {
            if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(*l))
                && self.vmap.param_va_len_vars.contains(&lv)
            {
                loop_touched_param_va = true;
            }
            collect_local_dbm_vars(*l, self.vmap, &mut loop_mod_vars);
        }
        if loop_touched_param_va || crate::verify_v010::stmts_touch_global_va(&cf.body) {
            for &glv in &self.vmap.global_va_len_vars {
                loop_mod_vars.insert(glv);
            }
            for &plv in &self.vmap.param_va_len_vars {
                loop_mod_vars.insert(plv);
            }
        }
        let mut loop_inv_facts = self.facts.clone();
        loop_inv_facts.kill_vars(&loop_mod_vars);
        let prev_facts = std::mem::replace(&mut self.facts, loop_inv_facts.clone());
        let _ = prev_facts;
        let prev_unp = *self.unproved_while;
        *self.unproved_while = false;
        let body_in = assume_for_cond(&safe_inv, true);
        let prev_in_loop = self.in_loop;
        let prev_in_block = self.cur_stmt_in_block;
        let prev_loop_brace = self.loop_body_open_brace_end;
        self.in_loop = true;
        self.cur_stmt_in_block = cf.body_open_brace_end.is_some();
        self.loop_body_open_brace_end = cf.body_open_brace_end;
        let body_out = self.exec_stmts(&mut cf.body, body_in);
        self.in_loop = prev_in_loop;
        self.cur_stmt_in_block = prev_in_block;
        self.loop_body_open_brace_end = prev_loop_brace;
        self.facts = loop_inv_facts;
        self.houdini_hints = prev_hints;
        let inner_unproved = *self.unproved_while;
        *self.unproved_while = prev_unp || inner_unproved;
        if self.discharge {
            let (line, col) = self.diags.line_col(cf.span);
            let inv_strs = safe_inv.format_invariants(&self.vmap.names);
            self.loop_witnesses.push(LoopWitness {
                file: self.diags.file().to_owned(),
                fn_name: self.fn_name.to_owned(),
                line,
                col,
                invariants: inv_strs,
                checked: inductive,
                decreases_proved: !inner_unproved,
            });
            cf.cert.bounds_eliminated = !has_any_checked_indexing_stmts(&cf.body);
            if cf.cert.hoisted_guard_proved.len() < cf.cert.hoisted_bufs.len() {
                cf.cert
                    .hoisted_guard_proved
                    .resize(cf.cert.hoisted_bufs.len(), false);
            }
            let init_lin = eval_lin_expr(&cf.init, &entry, self.vmap);
            let init_iv = eval_interval(&cf.init, &entry, self.vmap);
            for (idx, &bref) in cf.cert.hoisted_bufs.iter().enumerate() {
                let Some(&len_v) = self.vmap.len_var.get(&bref) else {
                    continue;
                };
                let max_off = cf.cert.hoisted_max_off.get(idx).copied().unwrap_or(0) as i128;
                let proved = if cf.step > 0 {
                    let extra = max_off + i128::from(cf.inclusive);
                    let nonneg = matches!(lim_iv, Some((lo, _)) if lo >= 0);
                    let fits_len = lim_lin.is_some_and(|ll| {
                        entry
                            .diff_upper(ll.var, len_v)
                            .is_some_and(|d| d + ll.off + extra <= 0)
                    });
                    nonneg && fits_len
                } else {
                    let extra = 1 + max_off;
                    let nonneg = matches!(init_iv, Some((lo, _)) if lo >= 0);
                    let fits_len = init_lin.is_some_and(|il| {
                        entry
                            .diff_upper(il.var, len_v)
                            .is_some_and(|d| d + il.off + extra <= 0)
                    });
                    nonneg && fits_len
                };
                if proved {
                    cf.cert.hoisted_guard_proved[idx] = true;
                }
            }
        }
        let exit_normal = assume_for_cond(&safe_inv, false).join(&body_out.breaks);
        FlowOut {
            normal: exit_normal,
            breaks: Dbm::bottom(self.vmap.n()),
            break_facts: None,
            continues: Dbm::bottom(self.vmap.n()),
            returns: body_out.returns,
        }
    }

    pub(crate) fn exec_while(
        &mut self,
        cond: &mut Expr,
        body: &mut [Stmt],
        body_open_brace_end: Option<u32>,
        span: u32,
        entry: Dbm,
    ) -> FlowOut {
        let step_once =
            |body: &mut [Stmt],
             cond: &Expr,
             st: &Dbm,
             vmap: &FnVarMap,
             diags: &mut DiagBag,
             summaries: &mut [FnSummary]|
             -> FlowOut {
                let mut dummy_obs = Vec::new();
                let mut dummy_wit = Vec::new();
                let mut dummy_rp = Vec::new();
                let mut dummy_lf = Vec::new();
                let mut dummy_fc = Vec::new();
                let mut dummy_unp = false;
                let mut sim = FnVerifier {
                    fn_name: "",
                    ret_ty: Ty::Void,
                    ret_range: None,
                    local_ranges: &[],
                    local_names: &[],
                    struct_field_ranges: &[],
                    vmap,
                    diags,
                    obligations: &mut dummy_obs,
                    loop_witnesses: &mut dummy_wit,
                    repair_packets: &mut dummy_rp,
                    line_facts: &mut dummy_lf,
                    farkas_certs: &mut dummy_fc,
                    facts: LinFactStore::default(),
                    recorded_lines: BTreeSet::new(),
                    fn_summaries: summaries,
                    unproved_while: &mut dummy_unp,
                    ob_seq: 0,
                    discharge: false,
                    houdini_hints: Vec::new(),
                    packet_meta: None,
                    cur_stmt_span: 0,
                    cur_stmt_in_block: false,
                    in_loop: false,
                    loop_body_open_brace_end: None,
                    caller_depends_on_requires: false,
        has_opaque_branch: false,
                };
                let mut cond_st = st.clone();
                havoc_push_effects(&mut cond_st, cond, vmap);
                let b_in = crate::verify_v010::refine_cond_after_havoc(&cond_st, cond, true, vmap);
                let mut out = sim.exec_stmts(body, b_in);
                out.normal = out.normal.join(&out.continues);
                out
            };

        let mut inv = entry.clone();
        for iter in 0..20 {
            let inv_c = inv.closed();
            let out = step_once(body, cond, &inv_c, self.vmap, self.diags, self.fn_summaries);
            let next = entry.join(&out.normal);
            if next.le(&inv) {
                break;
            }
            inv = if iter < 2 {
                next
            } else if iter < 12 {
                inv.widen(&next, &self.vmap.thresholds)
            } else {
                inv.widen(&next, &[])
            };
        }
        inv.close_canonical();
        for _ in 0..2 {
            let out = step_once(body, cond, &inv, self.vmap, self.diags, self.fn_summaries);
            let cand = entry.join(&out.normal);
            if cand.le(&inv) {
                let verify =
                    step_once(body, cond, &cand, self.vmap, self.diags, self.fn_summaries);
                if entry.le(&cand) && verify.normal.le(&cand) {
                    inv = cand;
                }
            }
        }

        let check_out = step_once(body, cond, &inv, self.vmap, self.diags, self.fn_summaries);
        let mut inductive = entry.le(&inv) && check_out.normal.le(&inv);
        let mut safe_inv = if inductive {
            inv
        } else {
            let mut fallback = entry.clone();
            let mut modified = BTreeSet::new();
            collect_assigned_locals(body, &mut modified);
            collect_pushed_locals_expr(cond, &mut modified);
            let mut touched_param_va = false;
            for l in modified {
                if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l))
                    && self.vmap.param_va_len_vars.contains(&lv)
                {
                    touched_param_va = true;
                }
                forget_local_dbm(&mut fallback, l, self.vmap);
            }
            if touched_param_va
                || crate::verify_v010::stmts_touch_global_va(body)
                || crate::verify_v010::expr_touches_global_va(cond)
            {
                crate::verify_v010::havoc_all_global_va_lens(&mut fallback, self.vmap);
                crate::verify_v010::havoc_all_param_va_lens(&mut fallback, self.vmap);
            }
            fallback
        };
        let user_invs = leading_loop_invariants(body);
        if !user_invs.is_empty()
            && let Some(strengthened) = try_strengthen_with_user_invariants(
                &entry,
                &safe_inv,
                &user_invs,
                self.vmap,
                &mut |st| {
                    step_once(body, cond, st, self.vmap, self.diags, self.fn_summaries).normal
                },
            )
        {
            safe_inv = strengthened;
            inductive = true;
        }
        if let Some(strengthened) = strengthen_ranged_locals(
            &entry,
            &safe_inv,
            self.local_ranges,
            self.vmap,
            &mut |st| step_once(body, cond, st, self.vmap, self.diags, self.fn_summaries).normal,
        ) {
            safe_inv = strengthened;
            inductive = true;
        }

        let mut decreases_proved = false;
        let dec_exprs: Vec<(Expr, u32)> = body
            .iter()
            .filter_map(|s| match s {
                Stmt::Contract {
                    kind: ContractKind::Decreases,
                    cond: m,
                    span: ms,
                    ..
                } => Some((m.clone(), *ms)),
                _ => None,
            })
            .collect();
        if self.discharge {
            let body_in = refine_cond(&safe_inv, cond, true, self.vmap);
            for (m_expr, m_span) in &dec_exprs {
                let proved = prove_while_decreases(
                    &body_in,
                    cond,
                    m_expr,
                    body,
                    self.vmap,
                    self.diags,
                    self.fn_summaries,
                );
                let (line, col) = self.diags.line_col(*m_span);
                self.push_obligation(
                    "decreases",
                    line,
                    col,
                    if proved {
                        ObligationStatus::Proved
                    } else {
                        ObligationStatus::Residual
                    },
                    "while termination measure",
                    if proved { "dbm-decreases" } else { "" },
                );
                if proved {
                    decreases_proved = true;
                }
            }
            if !decreases_proved {
                *self.unproved_while = true;
            }
            let (line, col) = self.diags.line_col(span);
            self.loop_witnesses.push(LoopWitness {
                file: self.diags.file().to_owned(),
                fn_name: self.fn_name.to_owned(),
                line,
                col,
                invariants: safe_inv.format_invariants(&self.vmap.names),
                checked: inductive,
                decreases_proved,
            });
        }

        let prev_hints = std::mem::take(&mut self.houdini_hints);
        if self.discharge && has_any_checked_indexing_stmts(body) {
            self.houdini_hints = run_template_houdini(&entry, self.vmap, &mut |st| {
                step_once(body, cond, st, self.vmap, self.diags, self.fn_summaries).normal
            });
        }
        let mut loop_mod_locals = BTreeSet::new();
        collect_assigned_locals(body, &mut loop_mod_locals);
        collect_pushed_locals_expr(cond, &mut loop_mod_locals);
        let mut loop_mod_vars = BTreeSet::new();
        let mut loop_touched_param_va = false;
        for l in &loop_mod_locals {
            if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(*l))
                && self.vmap.param_va_len_vars.contains(&lv)
            {
                loop_touched_param_va = true;
            }
            collect_local_dbm_vars(*l, self.vmap, &mut loop_mod_vars);
        }
        if loop_touched_param_va
            || crate::verify_v010::stmts_touch_global_va(body)
            || crate::verify_v010::expr_touches_global_va(cond)
        {
            for &glv in &self.vmap.global_va_len_vars {
                loop_mod_vars.insert(glv);
            }
            for &plv in &self.vmap.param_va_len_vars {
                loop_mod_vars.insert(plv);
            }
        }
        let mut loop_inv_facts = self.facts.clone();
        loop_inv_facts.kill_vars(&loop_mod_vars);
        self.facts = loop_inv_facts.clone();
        let mut cond_post = safe_inv.clone();
        self.check_expr(cond, &mut cond_post);
        let body_in = crate::verify_v010::refine_cond_after_havoc(&cond_post, cond, true, self.vmap);
        self.facts.refine_cond(cond, true, &body_in, self.vmap);
        self.kill_pushed_facts(cond);
        let prev_in_loop = self.in_loop;
        let prev_in_block = self.cur_stmt_in_block;
        let prev_loop_brace = self.loop_body_open_brace_end;
        self.in_loop = true;
        self.cur_stmt_in_block = body_open_brace_end.is_some();
        self.loop_body_open_brace_end = body_open_brace_end;
        let body_out = self.exec_stmts(body, body_in);
        self.in_loop = prev_in_loop;
        self.cur_stmt_in_block = prev_in_block;
        self.loop_body_open_brace_end = prev_loop_brace;
        self.facts = loop_inv_facts;
        self.houdini_hints = prev_hints;
        let exit_normal = crate::verify_v010::refine_cond_after_havoc(&cond_post, cond, false, self.vmap)
            .join(&body_out.breaks);
        FlowOut {
            normal: exit_normal,
            breaks: Dbm::bottom(self.vmap.n()),
            break_facts: None,
            continues: Dbm::bottom(self.vmap.n()),
            returns: body_out.returns,
        }
    }
}

impl FnVarMap {
    pub(crate) fn build(module: &Module, func: &Function) -> Option<Self> {
        let mut names = vec!["0".to_owned()];
        let mut local_var = BTreeMap::new();
        let mut len_var = BTreeMap::new();
        let mut old_local_var = BTreeMap::new();
        let mut for_lim_var = BTreeMap::new();
        let mut struct_field_var = BTreeMap::new();
        let mut union_tag_var = BTreeMap::new();
        let mut union_field_var = BTreeMap::new();
        let mut local_struct_id = BTreeMap::new();
        let mut struct_field_ranges = BTreeMap::new();
        for s in &module.types.structs {
            for (fi, f) in s.fields.iter().enumerate() {
                if let Some(r) = f.range {
                    struct_field_ranges.insert((s.id, fi), r);
                }
            }
        }
        let mut global_ranges = BTreeMap::new();
        for g in &module.globals {
            if g.is_const
                && let Some(r) = g.range
            {
                global_ranges.insert(g.id, r);
            }
        }

        let mut param_va_len_vars = Vec::new();
        for (idx, l) in func.locals.iter().enumerate() {
            let lid = LocalId(idx as u32);
            if l.ty.is_int() {
                if names.len() >= MAX_DBM_VARS {
                    return None;
                }
                local_var.insert(lid, names.len());
                names.push(l.name.clone());
            } else if l.ty.is_buffer() {
                if names.len() >= MAX_DBM_VARS {
                    return None;
                }
                let lv = names.len();
                len_var.insert(BufRef::Local(lid), lv);
                names.push(format!("{}.length", l.name));
                if l.is_param && matches!(l.ty, Ty::ValueArray(_)) {
                    param_va_len_vars.push(lv);
                }
            } else if let Ty::Struct(sid) = l.ty {
                local_struct_id.insert(lid, sid);
                let sdef = module.types.struct_def(sid);
                for (fi, f) in sdef.fields.iter().enumerate() {
                    if f.ty.is_int() && names.len() + 2 < MAX_DBM_VARS {
                        struct_field_var.insert((lid, fi), names.len());
                        names.push(format!("{}.{}", l.name, f.name));
                    }
                }
            } else if let Ty::Union(uid) = l.ty {
                let udef = module.types.union_def(uid);
                if names.len() + 2 < MAX_DBM_VARS {
                    union_tag_var.insert(lid, names.len());
                    names.push(format!("{}.kind", l.name));
                    for arm in &udef.arms {
                        let sdef = module.types.struct_def(arm.struct_id);
                        let arm_lbl = arm.tag_str.as_deref().unwrap_or("arm");
                        for (fi, f) in sdef.fields.iter().enumerate() {
                            if f.sym != udef.tag_field
                                && f.ty.is_int()
                                && names.len() + 2 < MAX_DBM_VARS
                            {
                                union_field_var.insert((lid, arm.tag, fi), names.len());
                                names.push(format!("{}.{arm_lbl}.{}", l.name, f.name));
                            }
                        }
                    }
                }
            }
        }
        let mut global_va_len_vars = Vec::new();
        for (gi, g) in module.globals.iter().enumerate() {
            if g.ty.is_buffer() && names.len() < MAX_DBM_VARS {
                let v = names.len();
                len_var.insert(BufRef::Global(GlobalId(gi as u32)), v);
                names.push(format!("{}.length", g.name));
                if matches!(g.ty, Ty::ValueArray(_)) {
                    global_va_len_vars.push(v);
                }
            }
        }
        let mut old_locals = BTreeSet::new();
        collect_old_local_ids(&func.body, &mut old_locals);
        let mut assigned_locals = BTreeSet::new();
        collect_assigned_locals(&func.body, &mut assigned_locals);
        for &pid in &func.params {
            if assigned_locals.contains(&pid) && func.locals[pid.0 as usize].ty.is_int() {
                old_locals.insert(pid);
            }
        }
        for lid in old_locals {
            if local_var.contains_key(&lid) && names.len() < MAX_DBM_VARS {
                old_local_var.insert(lid, names.len());
                names.push(format!("old({})", func.locals[lid.0 as usize].name));
            }
        }
        let mut for_spans = Vec::new();
        collect_counted_for_spans(&func.body, &mut for_spans);
        for sp in for_spans {
            if !for_lim_var.contains_key(&sp) && names.len() < MAX_DBM_VARS {
                for_lim_var.insert(sp, names.len());
                names.push(format!("__for_lim_{sp}"));
            }
        }
        let result_var = if func.ret_ty.is_int() && names.len() < MAX_DBM_VARS {
            let rv = names.len();
            names.push("result".to_owned());
            Some(rv)
        } else {
            None
        };

        let mut thresholds = collect_fn_thresholds(func);
        for &(lo, hi) in struct_field_ranges.values() {
            if !thresholds.contains(&lo) {
                thresholds.push(lo);
            }
            if !thresholds.contains(&hi) {
                thresholds.push(hi);
            }
        }
        thresholds.sort_unstable();

        Some(Self {
            local_var,
            len_var,
            old_local_var,
            for_lim_var,
            struct_field_var,
            union_tag_var,
            union_field_var,
            struct_field_ranges,
            global_ranges,
            global_va_len_vars,
            param_va_len_vars,
            local_struct_id,
            result_var,
            names,
            thresholds,
        })
    }
}

fn forget_local_dbm(d: &mut Dbm, l: LocalId, vmap: &FnVarMap) {
    if let Some(&v) = vmap.local_var.get(&l) {
        d.forget(v);
    }
    if let Some(&lv) = vmap.len_var.get(&BufRef::Local(l)) {
        d.assign_interval(lv, Some(0), Some(I32_MAX_128));
    }
    for (&(sl, _), &fv) in &vmap.struct_field_var {
        if sl == l {
            d.forget(fv);
        }
    }
    if let Some(&tv) = vmap.union_tag_var.get(&l) {
        d.forget(tv);
    }
    for (&(ul, _, _), &fv) in &vmap.union_field_var {
        if ul == l {
            d.forget(fv);
        }
    }
}

fn collect_local_dbm_vars(l: LocalId, vmap: &FnVarMap, out: &mut BTreeSet<usize>) {
    if let Some(&v) = vmap.local_var.get(&l) {
        out.insert(v);
    }
    if let Some(&lv) = vmap.len_var.get(&BufRef::Local(l)) {
        out.insert(lv);
    }
    for (&(sl, _), &fv) in &vmap.struct_field_var {
        if sl == l {
            out.insert(fv);
        }
    }
    if let Some(&tv) = vmap.union_tag_var.get(&l) {
        out.insert(tv);
    }
    for (&(ul, _, _), &fv) in &vmap.union_field_var {
        if ul == l {
            out.insert(fv);
        }
    }
}

fn arm_feasible(st: &Dbm, tag_v: usize, arm_tag: i32) -> bool {
    let (lo, hi) = st.bounds(tag_v);
    let t = arm_tag as i128;
    lo.is_none_or(|l| l <= t) && hi.is_none_or(|h| t <= h)
}

/// Sound DBM join that preserves per-arm unary bounds `[lo, hi]` for union arms feasible on only one side.
/// Because each preserved field variable is isolated to `(0, fv)` and `(fv, 0)` with `lo <= hi`,
/// Floyd-Warshall closure can never introduce spurious constraints between any other variables.
pub(crate) fn join_preserving_union_arms(a: &Dbm, b: &Dbm, vmap: &FnVarMap) -> Dbm {
    if a.is_bottom() {
        return b.clone();
    }
    if b.is_bottom() {
        return a.clone();
    }
    let mut j = a.join(b);
    if vmap.union_field_var.is_empty() {
        return j;
    }
    for (&(lid, arm_tag, _), &fv) in &vmap.union_field_var {
        let Some(&tag_v) = vmap.union_tag_var.get(&lid) else {
            continue;
        };
        let a_ok = arm_feasible(a, tag_v, arm_tag);
        let b_ok = arm_feasible(b, tag_v, arm_tag);
        let side = if a_ok && !b_ok {
            Some(a)
        } else if b_ok && !a_ok {
            Some(b)
        } else {
            None
        };
        if let Some(src) = side {
            let (lo, hi) = src.bounds(fv);
            if (lo.is_some() || hi.is_some()) && lo.zip(hi).is_none_or(|(l, h)| l <= h) {
                j.forget(fv);
                j.assign_interval(fv, lo, hi);
            }
        }
    }
    j
}

/// Apply union local assignment `dst = rhs` (supporting `UnionLit`, `Ternary`, and `Local` copy).
pub(crate) fn apply_union_assign(state: &mut Dbm, dst: LocalId, rhs: &Expr, vmap: &FnVarMap) {
    if state.is_bottom() {
        return;
    }
    let Some(&tag_v) = vmap.union_tag_var.get(&dst) else {
        return;
    };
    match &rhs.kind {
        ExprKind::UnionLit {
            arm_tag, fields, ..
        } => {
            let active_vars: Vec<(usize, usize)> = vmap
                .union_field_var
                .iter()
                .filter_map(|(&(l, t, fi), &v)| (l == dst && t == *arm_tag).then_some((fi, v)))
                .collect();
            let any_havoc = fields.iter().any(crate::verify_v010::expr_has_va_havoc);
            let mut cur_s = state.clone();
            let mut updates = Vec::with_capacity(active_vars.len());
            for (fi, fe) in fields.iter().enumerate() {
                if let Some(&(_, fv)) = active_vars.iter().find(|&&(f, _)| f == fi) {
                    updates.push((
                        fv,
                        if any_havoc { None } else { eval_lin_expr(fe, &cur_s, vmap) },
                        eval_interval(fe, &cur_s, vmap),
                    ));
                }
                crate::verify_v010::havoc_push_effects(&mut cur_s, fe, vmap);
            }
            if any_havoc {
                *state = cur_s;
            }
            state.assign_const(tag_v, *arm_tag as i128);
            for (&(l, t, _), &fv) in &vmap.union_field_var {
                if l == dst && t != *arm_tag {
                    state.forget(fv);
                }
            }
            apply_parallel_field_updates(state, &updates);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            let mut s_t = crate::verify_v010::refine_cond_after_havoc(state, cond, true, vmap);
            let mut s_f = crate::verify_v010::refine_cond_after_havoc(state, cond, false, vmap);
            apply_union_assign(&mut s_t, dst, then_expr, vmap);
            crate::verify_v010::havoc_push_effects(&mut s_t, then_expr, vmap);
            apply_union_assign(&mut s_f, dst, else_expr, vmap);
            crate::verify_v010::havoc_push_effects(&mut s_f, else_expr, vmap);
            *state = join_preserving_union_arms(&s_t, &s_f, vmap);
        }
        ExprKind::Local(src) if *src != dst => {
            if let Some(&stag) = vmap.union_tag_var.get(src) {
                state.assign_var_plus_const(tag_v, stag, 0);
            } else {
                state.forget(tag_v);
            }
            let dst_fields: Vec<(i32, usize, usize)> = vmap
                .union_field_var
                .iter()
                .filter_map(|(&(l, t, fi), &v)| (l == dst).then_some((t, fi, v)))
                .collect();
            for (t, fi, fv) in dst_fields {
                if let Some(&sfv) = vmap.union_field_var.get(&(*src, t, fi)) {
                    state.assign_var_plus_const(fv, sfv, 0);
                } else {
                    state.forget(fv);
                }
            }
        }
        _ => {
            state.forget(tag_v);
            for (&(l, _, _), &fv) in &vmap.union_field_var {
                if l == dst {
                    state.forget(fv);
                }
            }
        }
    }
}

pub(crate) type FieldUpdate = (usize, Option<LinVal>, Option<(i128, i128)>);

/// Apply parallel field updates (`p = { x: p.y, y: p.x }`) soundly without sequential overwrite.
pub(crate) fn apply_parallel_field_updates(state: &mut Dbm, updates: &[FieldUpdate]) {
    let targets: BTreeSet<usize> = updates.iter().map(|&(fv, _, _)| fv).collect();
    let has_conflict = updates
        .iter()
        .any(|&(fv, lin, _)| lin.is_some_and(|lv| lv.var != 0 && lv.var != fv && targets.contains(&lv.var)));
    if !has_conflict {
        for &(fv, lin, iv) in updates {
            if let Some(lv) = lin {
                if lv.var == 0 {
                    state.assign_const(fv, lv.off);
                } else if lv.var != fv {
                    state.assign_var_plus_const(fv, lv.var, lv.off);
                } else if lv.off != 0 {
                    state.assign_var_plus_const(fv, fv, lv.off);
                }
            } else if let Some((lo, hi)) = iv {
                state.assign_interval(fv, Some(lo), Some(hi));
            } else {
                state.forget(fv);
            }
        }
        return;
    }
    let old = state.clone();
    let n = state.len();
    for &fv in &targets {
        state.forget(fv);
    }
    for &(fv, lin, iv) in updates {
        if let Some(lv) = lin {
            if lv.var == 0 {
                state.assign_const(fv, lv.off);
            } else if !targets.contains(&lv.var) {
                state.assign_var_plus_const(fv, lv.var, lv.off);
            } else {
                let (lo, hi) = old.bounds(lv.var);
                state.assign_interval(
                    fv,
                    lo.map(|l| l + lv.off),
                    hi.map(|h| h + lv.off),
                );
                for k in 0..n {
                    if k == 0 || targets.contains(&k) {
                        continue;
                    }
                    if let Some(c) = old.diff_upper(lv.var, k) {
                        state.add_diff(fv, k, c + lv.off);
                    }
                    if let Some(c) = old.diff_upper(k, lv.var) {
                        state.add_diff(k, fv, c - lv.off);
                    }
                }
            }
        } else if let Some((lo, hi)) = iv {
            state.assign_interval(fv, Some(lo), Some(hi));
        }
    }
}

pub(crate) fn collect_old_local_ids(stmts: &[Stmt], out: &mut BTreeSet<LocalId>) {
    for s in stmts {
        match s {
            Stmt::Contract { cond, .. } => collect_old_local_ids_expr(cond, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_old_local_ids(then_body, out);
                collect_old_local_ids(else_body, out);
            }
            Stmt::While { body, .. } => collect_old_local_ids(body, out),
            Stmt::ForCounted(cf) => collect_old_local_ids(&cf.body, out),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_old_local_ids(&a.body, out);
                }
                collect_old_local_ids(default_body, out);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_old_local_ids(b, out);
                }
                collect_old_local_ids(default_body, out);
            }
            _ => {}
        }
    }
}

fn collect_old_local_ids_expr(e: &Expr, out: &mut BTreeSet<LocalId>) {
    match &e.kind {
        ExprKind::Old(inner) => {
            if let ExprKind::Local(l) = inner.kind {
                out.insert(l);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. } => {
            collect_old_local_ids_expr(left, out);
            collect_old_local_ids_expr(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            collect_old_local_ids_expr(arg, out);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            collect_old_local_ids_expr(val, out);
            collect_old_local_ids_expr(lo, out);
            collect_old_local_ids_expr(hi, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_old_local_ids_expr(lo, out);
            collect_old_local_ids_expr(hi, out);
            collect_old_local_ids_expr(body, out);
        }
        _ => {}
    }
}

pub(crate) fn body_has_opaque_branch(stmts: &[Stmt]) -> bool {
    fn is_dbm_const(e: &Expr) -> bool {
        matches!(
            e.kind,
            ExprKind::LitI32(_) | ExprKind::LitU32(_) | ExprKind::LitI53(_)
        )
    }
    fn is_dbm_atom(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitI53(_)
            | ExprKind::Local(_)
            | ExprKind::LengthGet { .. } => true,
            ExprKind::Bin { op: BinOp::Add, left, right }
            | ExprKind::I53Bin { op: BinOp::Add, left, right, .. } => {
                (is_dbm_atom(left) && is_dbm_const(right))
                    || (is_dbm_const(left) && is_dbm_atom(right))
            }
            ExprKind::Bin { op: BinOp::Sub, left, right }
            | ExprKind::I53Bin { op: BinOp::Sub, left, right, .. } => {
                is_dbm_atom(left) && is_dbm_const(right)
            }
            ExprKind::Bin { op: BinOp::BitOr, left, right }
                if matches!(right.kind, ExprKind::LitI32(0)) && left.ty.is_int() =>
            {
                is_dbm_atom(left)
            }
            ExprKind::Cast { arg, .. } if arg.ty == e.ty => is_dbm_atom(arg),
            ExprKind::RangedCheck { expr: arg, .. } => is_dbm_atom(arg),
            _ => false,
        }
    }
    fn is_dbm_exact_cond(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::LitBool(_) => true,
            ExprKind::Bin { op: BinOp::And | BinOp::Or, left, right } => {
                is_dbm_exact_cond(left) && is_dbm_exact_cond(right)
            }
            ExprKind::Un { op: UnOp::Not, arg } => is_dbm_exact_cond(arg),
            ExprKind::Bin {
                op: BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
                left,
                right,
            } => is_dbm_atom(left) && is_dbm_atom(right),
            _ => false,
        }
    }
    fn expr_is_opaque_assign(e: &Expr) -> bool {
        if e.ty.is_int() {
            !is_dbm_atom(e)
        } else if e.ty == Ty::Bool {
            !is_dbm_exact_cond(e)
        } else {
            false
        }
    }
    for s in stmts {
        let hit = match s {
            Stmt::If { cond, then_body, else_body, .. } => {
                !is_dbm_exact_cond(cond)
                    || body_has_opaque_branch(then_body)
                    || body_has_opaque_branch(else_body)
            }
            Stmt::Let { init, .. } | Stmt::Assign { value: init, .. } => expr_is_opaque_assign(init),
            Stmt::While { body, .. } => body_has_opaque_branch(body),
            Stmt::ForCounted(cf) => body_has_opaque_branch(&cf.body),
            Stmt::SwitchUnion { arms, default_body, .. } => {
                arms.iter().any(|a| body_has_opaque_branch(&a.body))
                    || body_has_opaque_branch(default_body)
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                !is_dbm_atom(scrutinee)
                    || arms.iter().any(|(_, b)| body_has_opaque_branch(b))
                    || body_has_opaque_branch(default_body)
            }
            _ => false,
        };
        if hit {
            return true;
        }
    }
    false
}

pub(crate) fn has_any_while(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::While { .. } => return true,
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if has_any_while(then_body) || has_any_while(else_body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if has_any_while(&cf.body) {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| has_any_while(&a.body)) || has_any_while(default_body) {
                    return true;
                }
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } if arms.iter().any(|(_, b)| has_any_while(b)) || has_any_while(default_body) => {
                return true;
            }
            _ => {}
        }
    }
    false
}
