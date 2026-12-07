//! Pure-Rust Tier 1 Relational Verifier (`LLP 0017.005` Milestone 2).
//!
//! Zero external dependencies, `<20 ms`/module, backed by an independent read-only loop witness
//! checker (`verify_loop_inductive`) so every discharged bounds check, `i53` overflow check,
//! checked division/modulo check, and linear contract carries an independently checked proof.

use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagBag;
use crate::ir::*;
use crate::repair_packet::{LineFacts, RepairPacket, build_repair_packet, stable_obligation_id};
use crate::trap::sha256_hex;
use crate::types::{StructId, Ty};
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128,
};
use crate::verify_farkas::{
    FarkasCert, LinFactStore, LinForm, LinIneq, eval_lin_form, prove_2d_mul_no_overflow,
    prove_farkas, prove_farkas_or_2d_index,
};
use crate::verify_ranged::{
    build_entry_dbm, check_ranged_call_args, check_ranged_expr, check_ranged_local,
    check_ranged_struct_fields, fail_closed_ranged_on_vmap_overflow,
};
use crate::verify_summary::{
    FnSummary, apply_call_return_summary, build_buf_counter_dbm, check_call_requires,
    extract_fn_summary, prove_binary_access, prove_subarray_bounds, topo_order_functions,
};
use crate::verify_t1_eval::*;
pub(crate) use crate::verify_t1_loops::{has_any_while, sim_step_stmt, sim_step_stmts};

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ObligationStatus {
    Proved,
    Refuted,
    Residual,
}

impl ObligationStatus {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Proved => "proved",
            Self::Refuted => "refuted",
            Self::Residual => "residual",
        }
    }
}

#[derive(Clone, Debug)]
pub struct ObligationRecord {
    pub id: String,
    pub fn_name: String,
    pub kind: &'static str,
    pub line: u32,
    pub col: u32,
    pub status: ObligationStatus,
    pub tier: &'static str,
    pub witness_hash: String,
    pub label: String,
}

#[derive(Clone, Debug)]
pub struct LoopWitness {
    pub fn_name: String,
    pub line: u32,
    pub col: u32,
    pub invariants: Vec<String>,
    pub checked: bool,
    pub decreases_proved: bool,
}

#[derive(Clone, Debug, Default)]
pub struct VerifyT1Summary {
    pub obligations: Vec<ObligationRecord>,
    pub loop_witnesses: Vec<LoopWitness>,
    pub vacuity_checked: bool,
    pub fn_unproved_while: Vec<bool>,
    pub fn_summaries: Vec<FnSummary>,
    pub repair_packets: Vec<RepairPacket>,
    pub line_facts: Vec<LineFacts>,
    pub farkas_certs: Vec<FarkasCert>,
}

/// Linear term `var + offset` (or constant `V0 + offset`) recognized over `TypedIR`.
#[derive(Copy, Clone, Debug)]
pub(crate) struct LinVal {

    pub(crate) var: usize, // `0` represents constant zero anchor `V0`
    pub(crate) off: i128,
}

type ReturnState = (Dbm, Option<LinVal>, Option<(i128, i128)>);

#[derive(Clone, Debug)]
pub(crate) struct FlowOut {
    pub(crate) normal: Dbm,
    pub(crate) breaks: Dbm,
    pub(crate) continues: Dbm,
    pub(crate) returns: Vec<ReturnState>,
}

impl FlowOut {
    fn normal(d: Dbm) -> Self {
        let n = d.len();
        Self {
            normal: d,
            breaks: Dbm::bottom(n),
            continues: Dbm::bottom(n),
            returns: Vec::new(),
        }
    }
}

pub(crate) struct FnVarMap {
    pub(crate) local_var: BTreeMap<LocalId, usize>,
    pub(crate) len_var: BTreeMap<BufRef, usize>,
    /// Optional snapshot variable for `old(local)` / `old(buf.length)`.
    pub(crate) old_local_var: BTreeMap<LocalId, usize>,
    /// Immutable entry-snapshot DBM variable for each counted `for` loop's `limit` expression.
    pub(crate) for_lim_var: BTreeMap<u32, usize>,
    /// POD struct SROA integer fields `(struct_local, field_idx) -> dbm_var`.
    pub(crate) struct_field_var: BTreeMap<(LocalId, usize), usize>,
    /// Discriminant tag DBM variable for `Ty::Union` locals (`l.kind`).
    pub(crate) union_tag_var: BTreeMap<LocalId, usize>,
    /// Narrowed union-arm integer fields `(union_local, arm_tag, field_idx) -> dbm_var`.
    pub(crate) union_field_var: BTreeMap<(LocalId, i32, usize), usize>,
    /// Synthetic `result()` DBM variable for compound `ensures(...)` checks.
    pub(crate) result_var: Option<usize>,
    pub(crate) names: Vec<String>,
    pub(crate) thresholds: Vec<i128>,
}

impl FnVarMap {
    pub(crate) fn n(&self) -> usize {
        self.names.len()
    }
}

/// Run Tier 1 relational verification across the whole module, discharging proven bounds/overflow/div
/// checks directly on `TypedIR` and collecting obligation records + checked loop witnesses.
pub fn verify_module_t1(module: &mut Module, diags: &mut DiagBag) -> VerifyT1Summary {
    let nf = module.functions.len();
    let mut fn_summaries: Vec<FnSummary> = module
        .functions
        .iter()
        .map(|f| {
            let mut reqs = Vec::new();
            for s in &f.body {
                match s {
                    Stmt::Contract {
                        kind: ContractKind::Requires,
                        cond,
                        label,
                        ..
                    } => reqs.push((cond.clone(), label.clone())),
                    Stmt::Contract {
                        kind: ContractKind::Ensures,
                        ..
                    } => {}
                    _ => break,
                }
            }
            let param_ranges = f
                .params
                .iter()
                .map(|&pid| f.locals[pid.0 as usize].range)
                .collect();
            FnSummary {
                fn_name: f.name.clone(),
                formal_params: f.params.clone(),
                requires_clauses: reqs,
                param_ranges,
                ret_range: f.ret_range,
                all_callers_proved_requires: true,
                ..Default::default()
            }
        })
        .collect();

    let mut summary = VerifyT1Summary {
        obligations: Vec::new(),
        loop_witnesses: Vec::new(),
        vacuity_checked: true,
        fn_unproved_while: vec![false; nf],
        fn_summaries: Vec::new(),
        repair_packets: Vec::new(),
        line_facts: Vec::new(),
        farkas_certs: Vec::new(),
    };

    // Snapshot immutable global const table lengths.
    let global_const_lens: Vec<Option<i128>> = module
        .globals
        .iter()
        .map(|g| match &g.init.kind {
            ExprKind::ConstTable(d) => Some(match d {
                ConstTableData::F64(v) => v.len() as i128,
                ConstTableData::F32(v) => v.len() as i128,
                ConstTableData::I32(v) => v.len() as i128,
                ConstTableData::U32(v) => v.len() as i128,
                ConstTableData::U8(v) => v.len() as i128,
            }),
            ExprKind::BytesLit(b) => Some(b.len() as i128),
            _ => None,
        })
        .collect();

    let mut struct_field_ranges: Vec<(StructId, usize, String, (i128, i128))> = Vec::new();
    for s in &module.types.structs {
        for (fi, fld) in s.fields.iter().enumerate() {
            if let Some(r) = fld.range {
                struct_field_ranges.push((s.id, fi, format!("{}.{}", s.name, fld.name), r));
            }
        }
    }

    // Verify bottom-up in topological call-graph order so callees export proved relational
    // summaries to their callers with zero inlining!
    let order = topo_order_functions(module);
    for fi in order {
        let Some(vmap) = FnVarMap::build(module, &module.functions[fi]) else {
            summary.fn_unproved_while[fi] = has_any_while(&module.functions[fi].body);
            fail_closed_ranged_on_vmap_overflow(&module.functions[fi], &mut fn_summaries, fi, diags);
            continue;
        };
        let fn_name = module.functions[fi].name.clone();
        let fn_ret_ty = module.functions[fi].ret_ty;
        let fn_ret_range = module.functions[fi].ret_range;
        let local_ranges: Vec<Option<(i128, i128)>> =
            module.functions[fi].locals.iter().map(|l| l.range).collect();
        let local_names: Vec<String> =
            module.functions[fi].locals.iter().map(|l| l.name.clone()).collect();
        let entry = build_entry_dbm(module, &module.functions[fi], &vmap, &global_const_lens);

        // Step 1: <1 ms vacuity check on leading `requires(...)` preconditions (LLP 0017.005 §5.3).
        let mut after_req = entry.clone();
        let mut entry_facts = LinFactStore::default();
        let mut vacuous = false;
        let mut req_idx = 0usize;
        for s in &module.functions[fi].body {
            match s {
                Stmt::Contract {
                    kind: ContractKind::Requires,
                    cond,
                    span,
                    label,
                } => {
                    req_idx += 1;
                    after_req = refine_cond(&after_req, cond, true, &vmap);
                    entry_facts.refine_cond(cond, true, &after_req, &vmap);
                    if after_req.is_bottom() {
                        vacuous = true;
                        let (line, col) = diags.line_col(*span);
                        diags.error(
                            "IBX3003",
                            *span,
                            format!(
                                "Vacuous/contradictory `requires` precondition in `{fn_name}` (always false)"
                            ),
                            "Contradictory preconditions make every downstream assertion vacuously true and indicate a spec bug.",
                            "Relax or fix the conflicting `requires(...)` clauses.",
                        );
                        summary.obligations.push(ObligationRecord {
                            id: stable_obligation_id(&fn_name, "vacuity", "requires", &format!("{req_idx}")),
                            fn_name: fn_name.clone(),
                            kind: "vacuity",
                            line,
                            col,
                            status: ObligationStatus::Refuted,
                            tier: "T1",
                            witness_hash: sha256_hex(b"vacuous-requires"),
                            label: label
                                .clone()
                                .unwrap_or_else(|| "requires satisfiability".to_owned()),
                        });
                        break;
                    }
                }
                Stmt::Contract {
                    kind: ContractKind::Ensures,
                    ..
                } => {}
                _ => break,
            }
        }
        if vacuous {
            continue;
        }
        // Soundness: assume entry `requires` during Tier 1, and mark `unchecked_depends_on_requires`.
        // For internal callees whose callers ALL statically prove its `requires`, cleared below!
        module.functions[fi].unchecked_depends_on_requires = req_idx > 0;

        let ensures_list: Vec<(Expr, u32, Option<String>)> = module.functions[fi]
            .body
            .iter()
            .take_while(|s| {
                matches!(
                    s,
                    Stmt::Contract {
                        kind: ContractKind::Requires | ContractKind::Ensures,
                        ..
                    }
                )
            })
            .filter_map(|s| match s {
                Stmt::Contract {
                    kind: ContractKind::Ensures,
                    cond,
                    span,
                    label,
                } => Some((cond.clone(), *span, label.clone())),
                _ => None,
            })
            .collect();

        let mut verifier = FnVerifier {
            fn_name: &fn_name,
            ret_ty: fn_ret_ty,
            ret_range: fn_ret_range,
            local_ranges: &local_ranges,
            local_names: &local_names,
            struct_field_ranges: &struct_field_ranges,
            vmap: &vmap,
            diags,
            obligations: &mut summary.obligations,
            loop_witnesses: &mut summary.loop_witnesses,
            repair_packets: &mut summary.repair_packets,
            line_facts: &mut summary.line_facts,
            farkas_certs: &mut summary.farkas_certs,
            facts: entry_facts,
            recorded_lines: BTreeSet::new(),
            fn_summaries: &mut fn_summaries,
            unproved_while: &mut summary.fn_unproved_while[fi],
            ob_seq: 0,
            discharge: true,
            houdini_hints: Vec::new(),
        };

        let out = verifier.exec_stmts(&mut module.functions[fi].body, after_req);

        let mut all_exits = out.returns;
        if !out.normal.is_bottom() {
            all_exits.push((out.normal, None, None));
        }

        // Verify top-level `ensures(...)` on all reachable return paths (including implicit void exit).
        if !ensures_list.is_empty() {
            for (e_cond, e_span, e_label) in &ensures_list {
                let (line, col) = verifier.diags.line_col(*e_span);
                let all_proved = !all_exits.is_empty()
                    && all_exits.iter().all(|(ret_dbm, ret_lin, ret_iv)| {
                        check_ensures_cond(ret_dbm, e_cond, *ret_lin, *ret_iv, verifier.vmap)
                    });
                let lbl = e_label.as_deref().unwrap_or("postcondition");
                verifier.push_obligation(
                    "ensures",
                    line,
                    col,
                    if all_proved {
                        ObligationStatus::Proved
                    } else {
                        ObligationStatus::Residual
                    },
                    lbl,
                    if all_proved { "dbm-ensures" } else { "" },
                );
                if !all_proved {
                    let sample = all_exits
                        .first()
                        .map(|(d, _, _)| d.clone())
                        .unwrap_or_else(|| Dbm::top(verifier.vmap.n()));
                    let is_dl = expr_is_domain_limit(e_cond)
                        || (e_cond_mentions_result(e_cond)
                            && all_exits.iter().any(|(_, lin, _)| lin.is_none()));
                    let pkt = build_repair_packet(
                        &fn_name,
                        fn_ret_ty,
                        fn_ret_range,
                        "ensures",
                        line,
                        col,
                        lbl,
                        lbl,
                        &sample,
                        None,
                        verifier.vmap,
                        is_dl,
                        if is_dl {
                            String::new()
                        } else {
                            lbl.to_owned()
                        },
                        Vec::new(),
                    );
                    verifier.repair_packets.push(pkt);
                }
            }
        }

        // Project verified exit states into a modular `FnSummary` for callers!
        let reqs = fn_summaries[fi].requires_clauses.clone();
        let prev_calls = fn_summaries[fi].call_count;
        let prev_all_ok = fn_summaries[fi].all_callers_proved_requires;
        let mut extracted = extract_fn_summary(&module.functions[fi], &all_exits, &vmap, reqs, Vec::new());
        extracted.call_count = prev_calls;
        extracted.all_callers_proved_requires = prev_all_ok;
        fn_summaries[fi] = extracted;
    }

    // Modular soundness closure: for non-exported internal functions with `requires(...)`,
    // if EVERY caller in the module statically proved its `requires`, it is safe to trust
    // `unchecked` elisions even under `ContractMode::Erase`!
    for (fi, f) in module.functions.iter_mut().enumerate() {
        if !f.exported
            && f.unchecked_depends_on_requires
            && fn_summaries[fi].call_count > 0
            && fn_summaries[fi].all_callers_proved_requires
        {
            f.unchecked_depends_on_requires = false;
        }
    }

    summary.fn_summaries = fn_summaries;
    summary
}

pub(crate) struct FnVerifier<'a> {
    pub(crate) fn_name: &'a str,
    pub(crate) ret_ty: Ty,
    pub(crate) ret_range: Option<(i128, i128)>,
    pub(crate) local_ranges: &'a [Option<(i128, i128)>],
    pub(crate) local_names: &'a [String],
    pub(crate) struct_field_ranges: &'a [(StructId, usize, String, (i128, i128))],
    pub(crate) vmap: &'a FnVarMap,
    pub(crate) diags: &'a mut DiagBag,
    pub(crate) obligations: &'a mut Vec<ObligationRecord>,
    pub(crate) loop_witnesses: &'a mut Vec<LoopWitness>,
    pub(crate) repair_packets: &'a mut Vec<RepairPacket>,
    pub(crate) line_facts: &'a mut Vec<LineFacts>,
    pub(crate) farkas_certs: &'a mut Vec<FarkasCert>,
    pub(crate) facts: LinFactStore,
    pub(crate) recorded_lines: BTreeSet<u32>,
    pub(crate) fn_summaries: &'a mut [FnSummary],
    pub(crate) unproved_while: &'a mut bool,
    pub(crate) ob_seq: u32,
    /// `true` during final verification/discharge pass; `false` during fixpoint/witness checking!
    pub(crate) discharge: bool,
    /// Houdini invariant candidates for the innermost enclosing loop (attached to residual repair packets).
    pub(crate) houdini_hints: Vec<String>,
}

impl<'a> FnVerifier<'a> {
    fn update_facts_assign(&mut self, local: LocalId, rhs_lin: Option<LinForm>) {
        if let Some(&dv) = self.vmap.local_var.get(&local) {
            self.facts.kill_var(dv);
            if let Some(form) = rhs_lin
                && form.coeffs.len() >= 2
                && !form.coeffs.contains_key(&dv)
            {
                let mut pos = form.coeffs.clone();
                pos.insert(dv, -1);
                self.facts.add_fact(LinIneq::from_terms(pos, -form.constant));
                let mut neg: std::collections::BTreeMap<usize, i128> =
                    form.coeffs.iter().map(|(&k, &v)| (k, -v)).collect();
                neg.insert(dv, 1);
                self.facts.add_fact(LinIneq::from_terms(neg, form.constant));
            }
        }
        for (&(sl, _), &fv) in &self.vmap.struct_field_var {
            if sl == local {
                self.facts.kill_var(fv);
            }
        }
        if let Some(&tv) = self.vmap.union_tag_var.get(&local) {
            self.facts.kill_var(tv);
        }
        for (&(ul, _, _), &fv) in &self.vmap.union_field_var {
            if ul == local {
                self.facts.kill_var(fv);
            }
        }
        if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(local)) {
            self.facts.kill_var(lv);
        }
    }

    fn kill_pushed_facts(&mut self, e: &Expr) {
        let mut pushed = BTreeSet::new();
        collect_pushed_locals_expr(e, &mut pushed);
        for l in pushed {
            if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l)) {
                self.facts.kill_var(lv);
            }
        }
    }

    fn record_line_facts(&mut self, span: u32, state: &Dbm) {
        if !self.discharge || state.is_bottom() {
            return;
        }
        let (line, _) = self.diags.line_col(span);
        if self.recorded_lines.insert(line) {
            let facts = state
                .format_invariants(&self.vmap.names)
                .into_iter()
                .filter(|s| !s.contains("__for_lim_"))
                .collect();
            self.line_facts.push(LineFacts {
                fn_name: self.fn_name.to_owned(),
                line,
                facts,
            });
        }
    }

    pub(crate) fn push_obligation(
        &mut self,
        kind: &'static str,
        line: u32,
        col: u32,
        status: ObligationStatus,
        label: &str,
        witness_seed: &str,
    ) {
        if !self.discharge {
            return;
        }
        self.ob_seq += 1;
        let hash = if witness_seed.is_empty() {
            String::new()
        } else {
            sha256_hex(witness_seed.as_bytes())
        };
        let stable = stable_obligation_id(self.fn_name, kind, label, &format!("{}", self.ob_seq));
        self.obligations.push(ObligationRecord {
            id: stable,
            fn_name: self.fn_name.to_owned(),
            kind,
            line,
            col,
            status,
            tier: "T1",
            witness_hash: hash,
            label: label.to_owned(),
        });
    }

    pub(crate) fn exec_stmts(&mut self, stmts: &mut [Stmt], mut state: Dbm) -> FlowOut {
        let n = self.vmap.n();
        let mut breaks = Dbm::bottom(n);
        let mut continues = Dbm::bottom(n);
        let mut returns = Vec::new();

        for s in stmts {
            if state.is_bottom() {
                break;
            }
            let out = self.exec_stmt(s, state);
            state = out.normal;
            breaks = breaks.join(&out.breaks);
            continues = continues.join(&out.continues);
            returns.extend(out.returns);
        }

        FlowOut {
            normal: state,
            breaks,
            continues,
            returns,
        }
    }

    pub(crate) fn exec_stmt(&mut self, stmt: &mut Stmt, mut state: Dbm) -> FlowOut {
        let n = self.vmap.n();
        let stmt_span = match stmt {
            Stmt::Let { span, .. }
            | Stmt::Assign { span, .. }
            | Stmt::IndexAssign { span, .. }
            | Stmt::BinaryWrite { span, .. }
            | Stmt::If { span, .. }
            | Stmt::While { span, .. }
            | Stmt::SwitchUnion { span, .. }
            | Stmt::SwitchInt { span, .. }
            | Stmt::Return { span, .. }
            | Stmt::Break { span }
            | Stmt::Continue { span }
            | Stmt::ExprStmt { span, .. }
            | Stmt::Print { span, .. }
            | Stmt::Contract { span, .. } | Stmt::Fail { span, .. } => *span,
            Stmt::ForCounted(cf) => cf.span,
        };
        self.record_line_facts(stmt_span, &state);
        match stmt {
            Stmt::Let { local, init, span } => {
                self.record_line_facts(*span, &state);
                self.check_expr(init, &state);
                self.kill_pushed_facts(init);
                havoc_push_effects(&mut state, init, self.vmap);
                let rhs_lin = eval_lin_form(init, &self.facts, &state, self.vmap);
                if let ExprKind::Call { callee, args } = &init.kind
                    && let Some(&dv) = self.vmap.local_var.get(local)
                    && let Some(sum) = self.fn_summaries.get(callee.0 as usize)
                {
                    apply_call_return_summary(&mut state, dv, sum, args, self.vmap);
                } else {
                    apply_assign(&mut state, *local, init, self.vmap);
                }
                self.update_facts_assign(*local, rhs_lin);
                if let Some(range) = self.local_ranges.get(local.0 as usize).copied().flatten() {
                    let lname = self
                        .local_names
                        .get(local.0 as usize)
                        .cloned()
                        .unwrap_or_default();
                    check_ranged_local(self, *local, &lname, range, *span, &state);
                }
                FlowOut::normal(state)
            }
            Stmt::Assign { local, value, span } => {
                self.record_line_facts(*span, &state);
                self.check_expr(value, &state);
                self.kill_pushed_facts(value);
                havoc_push_effects(&mut state, value, self.vmap);
                let rhs_lin = eval_lin_form(value, &self.facts, &state, self.vmap);
                if let ExprKind::Call { callee, args } = &value.kind
                    && let Some(&dv) = self.vmap.local_var.get(local)
                    && let Some(sum) = self.fn_summaries.get(callee.0 as usize)
                {
                    apply_call_return_summary(&mut state, dv, sum, args, self.vmap);
                } else {
                    apply_assign(&mut state, *local, value, self.vmap);
                }
                self.update_facts_assign(*local, rhs_lin);
                if let Some(range) = self.local_ranges.get(local.0 as usize).copied().flatten() {
                    let lname = self
                        .local_names
                        .get(local.0 as usize)
                        .cloned()
                        .unwrap_or_default();
                    check_ranged_local(self, *local, &lname, range, *span, &state);
                }
                FlowOut::normal(state)
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                span,
            } => {
                self.record_line_facts(*span, &state);
                self.check_expr(buf, &state);
                self.check_expr(index, &state);
                self.check_expr(value, &state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(*span);
                    if let Some(reason) = prove_buf_index(&state, buf, index, self.vmap) {
                        *unchecked = true;
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "index write", &reason);
                    } else if let Some((reason, cert)) =
                        prove_farkas_or_2d_index(&self.facts, &state, buf, index, 1, self.vmap)
                    {
                        *unchecked = true;
                        let seed = if let Some(c) = cert {
                            let lean = c.to_lean_check_expr();
                            self.farkas_certs.push(c);
                            lean
                        } else {
                            reason
                        };
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "index write", &seed);
                    } else {
                        self.push_obligation("bounds", line, col, ObligationStatus::Residual, "index write", "");
                        let cti = build_buf_counter_dbm(&state, buf, index, 1, self.vmap);
                        let (cdbm, bridge) = match &cti {
                            Some((d, b)) => (Some(d), b.clone()),
                            None => (None, "0 <= index < buf.length".to_owned()),
                        };
                        self.repair_packets.push(build_repair_packet(
                            self.fn_name,
                            self.ret_ty,
                            self.ret_range,
                            "bounds",
                            line,
                            col,
                            "index write",
                            "0 <= index < buf.length",
                            &state,
                            cdbm,
                            self.vmap,
                            expr_is_domain_limit(index),
                            bridge,
                            self.houdini_hints.clone(),
                        ));
                    }
                }
                self.kill_pushed_facts(buf);
                self.kill_pushed_facts(index);
                self.kill_pushed_facts(value);
                havoc_push_effects(&mut state, buf, self.vmap);
                havoc_push_effects(&mut state, index, self.vmap);
                havoc_push_effects(&mut state, value, self.vmap);
                FlowOut::normal(state)
            }
            Stmt::BinaryWrite {
                kind,
                buf,
                offset,
                value,
                unchecked,
                span,
            } => {
                self.record_line_facts(*span, &state);
                self.check_expr(buf, &state);
                self.check_expr(offset, &state);
                self.check_expr(value, &state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(*span);
                    if let Some(reason) =
                        prove_binary_access(&state, buf, offset, kind.byte_width(), self.vmap)
                    {
                        *unchecked = true;
                        self.push_obligation(
                            "binary-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "binary write",
                            &reason,
                        );
                    } else if let Some((reason, cert)) = prove_farkas_or_2d_index(
                        &self.facts,
                        &state,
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
                            "binary write",
                            &seed,
                        );
                    } else {
                        self.push_obligation(
                            "binary-bounds",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "binary write",
                            "",
                        );
                        let cti = build_buf_counter_dbm(&state, buf, offset, kind.byte_width(), self.vmap);
                        let (cdbm, bridge) = match &cti {
                            Some((d, b)) => (Some(d), b.clone()),
                            None => (None, format!("0 <= offset && offset + {} <= buf.length", kind.byte_width())),
                        };
                        self.repair_packets.push(build_repair_packet(
                            self.fn_name,
                            self.ret_ty,
                            self.ret_range,
                            "binary-bounds",
                            line,
                            col,
                            "binary write",
                            &format!("0 <= offset && offset + {} <= buf.length", kind.byte_width()),
                            &state,
                            cdbm,
                            self.vmap,
                            expr_is_domain_limit(offset),
                            bridge,
                            self.houdini_hints.clone(),
                        ));
                    }
                }
                self.kill_pushed_facts(buf);
                self.kill_pushed_facts(offset);
                self.kill_pushed_facts(value);
                havoc_push_effects(&mut state, buf, self.vmap);
                havoc_push_effects(&mut state, offset, self.vmap);
                havoc_push_effects(&mut state, value, self.vmap);
                FlowOut::normal(state)
            }
            Stmt::ExprStmt { expr, .. } => {
                self.check_expr(expr, &state);
                self.kill_pushed_facts(expr);
                havoc_push_effects(&mut state, expr, self.vmap);
                FlowOut::normal(state)
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    self.check_expr(a, &state);
                }
                FlowOut::normal(state)
            }
            Stmt::Return { value, span } => {
                let (ret_lin, ret_iv) = if let Some(v) = value {
                    self.check_expr(v, &state);
                    if let Some(range) = self.ret_range {
                        check_ranged_expr(self, "ranged-return", "return value", v, range, *span, &state);
                    }
                    (
                        eval_lin_expr(v, &state, self.vmap),
                        eval_interval(v, &state, self.vmap),
                    )
                } else {
                    (None, None)
                };
                FlowOut {
                    normal: Dbm::bottom(n),
                    breaks: Dbm::bottom(n),
                    continues: Dbm::bottom(n),
                    returns: vec![(state, ret_lin, ret_iv)],
                }
            }
            Stmt::Break { .. } => FlowOut {
                normal: Dbm::bottom(n),
                breaks: state,
                continues: Dbm::bottom(n),
                returns: Vec::new(),
            },
            Stmt::Continue { .. } => FlowOut {
                normal: Dbm::bottom(n),
                breaks: Dbm::bottom(n),
                continues: state,
                returns: Vec::new(),
            },
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                self.check_expr(cond, &state);
                let s_then = refine_cond(&state, cond, true, self.vmap);
                let s_else = refine_cond(&state, cond, false, self.vmap);
                let base_facts = self.facts.clone();
                self.facts.refine_cond(cond, true, &s_then, self.vmap);
                let o_then = self.exec_stmts(then_body, s_then);
                let then_facts = std::mem::replace(&mut self.facts, base_facts);
                self.facts.refine_cond(cond, false, &s_else, self.vmap);
                let o_else = self.exec_stmts(else_body, s_else);
                let else_facts = std::mem::take(&mut self.facts);
                self.facts = if o_then.normal.is_bottom() && !o_else.normal.is_bottom() {
                    else_facts
                } else if !o_then.normal.is_bottom() && o_else.normal.is_bottom() {
                    then_facts
                } else {
                    then_facts.intersect(&else_facts)
                };
                let mut returns = o_then.returns;
                returns.extend(o_else.returns);
                FlowOut {
                    normal: crate::verify_t1_loops::join_preserving_union_arms(
                        &o_then.normal,
                        &o_else.normal,
                        self.vmap,
                    ),
                    breaks: o_then.breaks.join(&o_else.breaks),
                    continues: o_then.continues.join(&o_else.continues),
                    returns,
                }
            }
            Stmt::SwitchUnion {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                let mut normal = Dbm::bottom(n);
                let breaks = Dbm::bottom(n);
                let mut continues = Dbm::bottom(n);
                let mut returns = Vec::new();
                let base_facts = self.facts.clone();
                let mut merged_facts: Option<LinFactStore> = None;
                for a in arms {
                    let mut arm_s = state.clone();
                    if let Some(&tv) = self.vmap.union_tag_var.get(scrutinee) {
                        arm_s.add_range(tv, a.tag as i128, a.tag as i128);
                    }
                    self.facts = base_facts.clone();
                    let o = self.exec_stmts(&mut a.body, arm_s);
                    let arm_exit = o.normal.join(&o.breaks);
                    if !arm_exit.is_bottom() {
                        merged_facts = Some(match merged_facts {
                            Some(prev) => prev.intersect(&self.facts),
                            None => self.facts.clone(),
                        });
                    }
                    normal = crate::verify_t1_loops::join_preserving_union_arms(
                        &normal,
                        &arm_exit,
                        self.vmap,
                    );
                    continues = continues.join(&o.continues);
                    returns.extend(o.returns);
                }
                if !default_body.is_empty() {
                    self.facts = base_facts.clone();
                    let o = self.exec_stmts(default_body, state);
                    let arm_exit = o.normal.join(&o.breaks);
                    if !arm_exit.is_bottom() {
                        merged_facts = Some(match merged_facts {
                            Some(prev) => prev.intersect(&self.facts),
                            None => self.facts.clone(),
                        });
                    }
                    normal = normal.join(&arm_exit);
                    continues = continues.join(&o.continues);
                    returns.extend(o.returns);
                }
                self.facts = merged_facts.unwrap_or(base_facts);
                FlowOut {
                    normal,
                    breaks,
                    continues,
                    returns,
                }
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                self.check_expr(scrutinee, &state);
                let s_lin = eval_lin_expr(scrutinee, &state, self.vmap);
                let mut normal = Dbm::bottom(n);
                let mut continues = Dbm::bottom(n);
                let mut returns = Vec::new();
                let base_facts = self.facts.clone();
                let mut merged_facts: Option<LinFactStore> = None;
                for (tag, body) in arms {
                    let mut arm_s = state.clone();
                    if let Some(lv) = s_lin
                        && lv.var != 0
                    {
                        let target = (*tag as i128) - lv.off;
                        arm_s.add_range(lv.var, target, target);
                    }
                    self.facts = base_facts.clone();
                    let o = self.exec_stmts(body, arm_s);
                    let arm_exit = o.normal.join(&o.breaks);
                    if !arm_exit.is_bottom() {
                        merged_facts = Some(match merged_facts {
                            Some(prev) => prev.intersect(&self.facts),
                            None => self.facts.clone(),
                        });
                    }
                    normal = normal.join(&arm_exit);
                    continues = continues.join(&o.continues);
                    returns.extend(o.returns);
                }
                self.facts = base_facts.clone();
                let o_def = if default_body.is_empty() {
                    FlowOut::normal(state)
                } else {
                    self.exec_stmts(default_body, state)
                };
                let def_exit = o_def.normal.join(&o_def.breaks);
                if !def_exit.is_bottom() {
                    merged_facts = Some(match merged_facts {
                        Some(prev) => prev.intersect(&self.facts),
                        None => self.facts.clone(),
                    });
                }
                self.facts = merged_facts.unwrap_or(base_facts);
                normal = normal.join(&def_exit);
                continues = continues.join(&o_def.continues);
                returns.extend(o_def.returns);
                FlowOut {
                    normal,
                    breaks: Dbm::bottom(n),
                    continues,
                    returns,
                }
            }
            Stmt::ForCounted(cf) => self.exec_counted_for(cf, state),
            Stmt::While {
                cond, body, span, ..
            } => self.exec_while(cond, body, *span, state),
            Stmt::Fail { code, .. } => {
                self.check_expr(code, &state);
                FlowOut {
                    normal: Dbm::bottom(n),
                    breaks: Dbm::bottom(n),
                    continues: Dbm::bottom(n),
                    returns: Vec::new(),
                }
            }
            Stmt::Contract {
                kind,
                cond,
                label,
                span,
            } => {
                match kind {
                    ContractKind::Requires => {
                        // Already assumed at entry (and vacuity-checked).
                    }
                    ContractKind::Ensures => {
                        // Checked at every `return` / function exit.
                    }
                    ContractKind::Assert | ContractKind::Invariant => {
                        let (line, col) = self.diags.line_col(*span);
                        let proved = is_cond_proved(&state, cond, self.vmap);
                        let status = if proved {
                            ObligationStatus::Proved
                        } else if refine_cond(&state, cond, true, self.vmap).is_bottom() {
                            ObligationStatus::Refuted
                        } else {
                            ObligationStatus::Residual
                        };
                        let kind_s = if *kind == ContractKind::Invariant {
                            "invariant"
                        } else {
                            "assert"
                        };
                        let seed = if proved {
                            format!("dbm-{kind_s}-{line}:{col}")
                        } else {
                            String::new()
                        };
                        self.push_obligation(
                            kind_s,
                            line,
                            col,
                            status,
                            label.as_deref().unwrap_or(kind_s),
                            &seed,
                        );
                        // After a checked assertion/invariant, sound to refine with `cond` only if proved!
                        if proved {
                            state = refine_cond(&state, cond, true, self.vmap);
                        }
                    }
                    ContractKind::Decreases => {
                        // Checked at enclosing `while` loop level.
                    }
                }
                FlowOut::normal(state)
            }
        }
    }

    /// Discharge obligations inside expressions with short-circuit branch refinement!
    pub(crate) fn check_expr(&mut self, e: &mut Expr, state: &Dbm) {
        if state.is_bottom() {
            return;
        }
        let span = e.span;
        match &mut e.kind {
            ExprKind::Bin {
                op: BinOp::And,
                left,
                right,
            } => {
                self.check_expr(left, state);
                let s_rhs = refine_cond(state, left, true, self.vmap);
                self.check_expr(right, &s_rhs);
            }
            ExprKind::Bin {
                op: BinOp::Or,
                left,
                right,
            } => {
                self.check_expr(left, state);
                let s_rhs = refine_cond(state, left, false, self.vmap);
                self.check_expr(right, &s_rhs);
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.check_expr(cond, state);
                let s_t = refine_cond(state, cond, true, self.vmap);
                let s_f = refine_cond(state, cond, false, self.vmap);
                self.check_expr(then_expr, &s_t);
                self.check_expr(else_expr, &s_f);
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
                        let cti = build_buf_counter_dbm(state, buf, index, 1, self.vmap);
                        let (cdbm, bridge) = match &cti {
                            Some((d, b)) => (Some(d), b.clone()),
                            None => (None, "0 <= index < buf.length".to_owned()),
                        };
                        self.repair_packets.push(build_repair_packet(
                            self.fn_name,
                            self.ret_ty,
                            self.ret_range,
                            "bounds",
                            line,
                            col,
                            "index read",
                            "0 <= index < buf.length",
                            state,
                            cdbm,
                            self.vmap,
                            expr_is_domain_limit(index),
                            bridge,
                            self.houdini_hints.clone(),
                        ));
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
                    if let Some(reason) = prove_buf_index(state, slab, index, self.vmap) {
                        *unchecked = true;
                        let (line, col) = self.diags.line_col(span);
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "slab read", &reason);
                    } else {
                        let (line, col) = self.diags.line_col(span);
                        self.push_obligation("bounds", line, col, ObligationStatus::Residual, "slab read", "");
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
                        _ => (I53_MIN_128, I53_MAX_128),
                    };
                    let iv_ok = eval_i53_bin_range(*op, left, right, state, self.vmap)
                        .filter(|&(lo, hi)| lo >= tlo && hi <= thi);
                    let extra_ok = iv_ok.is_none()
                        && ((*op == BinOp::Mul
                            && e.ty == Ty::I32
                            && prove_2d_mul_no_overflow(&self.facts, state, left, right, self.vmap))
                            || (matches!(op, BinOp::Add | BinOp::Sub)
                                && eval_lin_form(left, &self.facts, state, self.vmap)
                                    .zip(eval_lin_form(right, &self.facts, state, self.vmap))
                                    .is_some_and(|(lf, rf)| {
                                        let comb = lf.add(&rf, if *op == BinOp::Add { 1 } else { -1 });
                                        let lo_ok = eval_i53_bin_range(*op, left, right, state, self.vmap)
                                            .is_some_and(|(l, _)| l >= tlo)
                                            || prove_farkas(
                                                &self.facts,
                                                state,
                                                &LinIneq::from_terms(comb.scale(-1).coeffs, comb.constant - tlo),
                                            )
                                            .is_some();
                                        let hi_ok = eval_i53_bin_range(*op, left, right, state, self.vmap)
                                            .is_some_and(|(_, h)| h <= thi)
                                            || prove_farkas(
                                                &self.facts,
                                                state,
                                                &LinIneq::from_terms(comb.coeffs, thi - comb.constant),
                                            )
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
                    let no_min_ovf = !matches!(op, IntDivOp::CheckedIdiv | IntDivOp::CheckedImod)
                        || matches!(r_iv, Some((rl, rh)) if rl > -1 || rh < -1)
                        || matches!(l_iv, Some((ll, _)) if ll > I32_MIN_128);
                    let (line, col) = self.diags.line_col(span);
                    if nonzero && no_min_ovf {
                        *unchecked = true;
                        self.push_obligation("div-zero", line, col, ObligationStatus::Proved, "checked division", &format!("div:{l_iv:?}/{r_iv:?}"));
                    } else {
                        self.push_obligation("div-zero", line, col, ObligationStatus::Residual, "checked division", "");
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
                        self.push_obligation(
                            "binary-bounds",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "binary read",
                            "",
                        );
                        let cti = build_buf_counter_dbm(state, buf, offset, kind.byte_width(), self.vmap);
                        let (cdbm, bridge) = match &cti {
                            Some((d, b)) => (Some(d), b.clone()),
                            None => (None, format!("0 <= offset && offset + {} <= buf.length", kind.byte_width())),
                        };
                        self.repair_packets.push(build_repair_packet(
                            self.fn_name,
                            self.ret_ty,
                            self.ret_range,
                            "binary-bounds",
                            line,
                            col,
                            "binary read",
                            &format!("0 <= offset && offset + {} <= buf.length", kind.byte_width()),
                            state,
                            cdbm,
                            self.vmap,
                            expr_is_domain_limit(offset),
                            bridge,
                            self.houdini_hints.clone(),
                        ));
                    }
                }
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::ValueArrayPush {
                arr: left,
                value: right,
            } => {
                self.check_expr(left, state);
                self.check_expr(right, state);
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
            | ExprKind::Old(arg) => self.check_expr(arg, state),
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
                                    self.repair_packets.push(build_repair_packet(
                                        self.fn_name,
                                        self.ret_ty,
                                        self.ret_range,
                                        "call-requires",
                                        line,
                                        col,
                                        &lbl,
                                        &lbl,
                                        state,
                                        None,
                                        self.vmap,
                                        false,
                                        lbl.clone(),
                                        self.houdini_hints.clone(),
                                    ));
                                }
                            }
                            if !all_ok {
                                self.fn_summaries[ci].all_callers_proved_requires = false;
                            }
                        }
                    }
                    check_ranged_call_args(self, ci, args, state);
                }
            }
            ExprKind::StructLit {
                struct_id, fields, ..
            }
            | ExprKind::UnionLit {
                struct_id, fields, ..
            } => {
                for a in fields.iter_mut() {
                    self.check_expr(a, state);
                }
                check_ranged_struct_fields(self, *struct_id, fields, state);
            }
            ExprKind::Math { args, .. } | ExprKind::StrOp { args, .. } => {
                for a in args {
                    self.check_expr(a, state);
                }
            }
            ExprKind::StrSlice { base, start, end } => {
                self.check_expr(base, state);
                self.check_expr(start, state);
                self.check_expr(end, state);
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
                    } else {
                        self.push_obligation(
                            "subarray-bounds",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "subarray slice",
                            "",
                        );
                    }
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

