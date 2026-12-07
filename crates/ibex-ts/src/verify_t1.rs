//! Pure-Rust Tier 1 Relational Verifier (`LLP 0017.005` Milestone 2).
//!
//! Zero external dependencies, `<20 ms`/module, backed by an independent read-only loop witness
//! checker (`verify_loop_inductive`) so every discharged bounds check, `i53` overflow check,
//! checked division/modulo check, and linear contract carries an independently checked proof.

use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagBag;
use crate::ir::*;
use crate::repair_packet::{FnPacketMeta, LineFacts, RepairPacket, stable_obligation_id};
use crate::trap::sha256_hex;
use crate::types::{StructId, SymId, Ty};
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, U32_MAX_128,
};
use crate::verify_farkas::{
    FarkasCert, LinFactStore, LinForm, LinIneq, eval_lin_form, prove_2d_mul_no_overflow,
    prove_farkas, prove_farkas_or_2d_index,
};
use crate::verify_ranged::{
    build_entry_dbm, check_ranged_call_args, check_ranged_expr, check_ranged_in_contract,
    check_ranged_local_with_rhs, check_ranged_struct_fields, fail_closed_ranged_on_vmap_overflow,
    verify_globals_ranged,
};
use crate::verify_v010::{
    check_checked_brand_expr, check_clamp_expr, run_no_requires_ranged_closure,
};
use crate::verify_summary::{
    FnSummary, apply_call_return_summary, check_call_requires, extract_fn_summary,
    prove_binary_access, prove_subarray_bounds, topo_order_functions,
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
    /// Static `Ranged<Lo, Hi>` bounds per `(StructId, field_idx)` for read-site interval injection.
    pub(crate) struct_field_ranges: BTreeMap<(StructId, usize), (i128, i128)>,
    /// Verified `Ranged<Lo, Hi>` bounds per immutable global for read-site interval injection.
    pub(crate) global_ranges: BTreeMap<GlobalId, (i128, i128)>,
    /// Struct type ID per `Ty::Struct` local (for re-seeding field ranges on assignment).
    pub(crate) local_struct_id: BTreeMap<LocalId, StructId>,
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

    // Verify top-level globals against `Ranged` bounds and nested `RangedCheck`/`StructLit`.
    verify_globals_ranged(module, &mut fn_summaries, diags);
    let global_names: Vec<String> = module.globals.iter().map(|g| g.name.clone()).collect();
    let global_brands: Vec<Option<SymId>> = module.globals.iter().map(|g| g.brand).collect();
    let immut_globals: Vec<String> = module
        .globals
        .iter()
        .filter(|g| g.is_const)
        .map(|g| g.name.clone())
        .collect();
    let fn_names: Vec<String> = module.functions.iter().map(|f| f.name.clone()).collect();
    let fn_ret_brands: Vec<Option<SymId>> = module.functions.iter().map(|f| f.ret_brand).collect();
    let mut fn_had_error = vec![false; nf];
    // Verify bottom-up in topological call-graph order so callees export proved relational
    // summaries to their callers with zero inlining!
    let order = topo_order_functions(module);
    for fi in order {
        let diag_before = diags.len();
        let Some(vmap) = FnVarMap::build(module, &module.functions[fi]) else {
            summary.fn_unproved_while[fi] = has_any_while(&module.functions[fi].body);
            crate::verify_v010::taint_callees_in_stmts(&module.functions[fi].body, &mut fn_summaries);
            fail_closed_ranged_on_vmap_overflow(module, &module.functions[fi], &mut fn_summaries, fi, diags);
            continue;
        };
        let fn_name = module.functions[fi].name.clone();
        let fn_ret_ty = module.functions[fi].ret_ty;
        let fn_ret_range = module.functions[fi].ret_range;
        let fn_body_open_brace_end = module.functions[fi].body_open_brace_end;
        let fn_span = module.functions[fi].span;
        let ret_brand_alias: Option<String> = module.functions[fi]
            .ret_brand
            .and_then(|sym| module.types.brand_def(sym))
            .filter(|b| b.has_declared_alias)
            .map(|b| b.alias_name.clone());
        let local_ranges: Vec<Option<(i128, i128)>> =
            module.functions[fi].locals.iter().map(|l| l.range).collect();
        let local_names: Vec<String> =
            module.functions[fi].locals.iter().map(|l| l.name.clone()).collect();
        let local_brands: Vec<Option<SymId>> =
            module.functions[fi].locals.iter().map(|l| l.brand).collect();
        let mut req_allowed_idents: BTreeSet<String> = immut_globals.iter().cloned().collect();
        for &pid in &module.functions[fi].params {
            req_allowed_idents.insert(module.functions[fi].locals[pid.0 as usize].name.clone());
        }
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

        let packet_meta = FnPacketMeta {
            local_brands: &local_brands,
            global_names: &global_names,
            global_brands: &global_brands,
            fn_names: &fn_names,
            fn_ret_brands: &fn_ret_brands,
            types: &module.types,
            ret_brand_alias: ret_brand_alias.as_deref(),
            ret_is_branded: module.functions[fi].ret_brand.is_some(),
            req_allowed_idents: &req_allowed_idents,
            fn_body_open_brace_end,
        };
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
            packet_meta: Some(&packet_meta),
            cur_stmt_span: fn_span,
            cur_stmt_in_block: true,
            in_loop: false,
            loop_body_open_brace_end: None,
            caller_depends_on_requires: req_idx > 0,
        };

        let out = verifier.exec_stmts(&mut module.functions[fi].body, after_req);

        let mut all_exits = out.returns;
        if !out.normal.is_bottom() {
            all_exits.push((out.normal, None, None));
        }

        // Verify top-level `ensures(...)` on all reachable return paths (including implicit void exit).
        verifier.verify_ensures_list(&ensures_list, &all_exits);

        // Project verified exit states into a modular `FnSummary` for callers!
        let reqs = fn_summaries[fi].requires_clauses.clone();
        let prev_calls = fn_summaries[fi].call_count;
        let prev_all_ok = fn_summaries[fi].all_callers_proved_requires;
        let mut extracted = extract_fn_summary(&module.functions[fi], &all_exits, &vmap, reqs, Vec::new());
        extracted.call_count = prev_calls;
        extracted.all_callers_proved_requires = prev_all_ok;
        fn_summaries[fi] = extracted;
        fn_had_error[fi] = diags.len() > diag_before;
    }

    // Modular soundness closure + no-erasable-`requires` Ranged re-check (LLP 0017.006 §2.1.1, LLP 0017.007 §2.4):
    run_no_requires_ranged_closure(
        module,
        &mut fn_summaries,
        &fn_had_error,
        &global_const_lens,
        &struct_field_ranges,
        &global_names,
        &global_brands,
        &immut_globals,
        &fn_names,
        &fn_ret_brands,
        &mut summary.repair_packets,
        diags,
    );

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
    pub(crate) packet_meta: Option<&'a FnPacketMeta<'a>>,
    pub(crate) cur_stmt_span: u32,
    pub(crate) cur_stmt_in_block: bool,
    pub(crate) in_loop: bool,
    pub(crate) loop_body_open_brace_end: Option<u32>,
    pub(crate) caller_depends_on_requires: bool,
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
                file: self.diags.file().to_owned(),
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
        let prev_stmt_span = self.cur_stmt_span;
        self.cur_stmt_span = stmt_span;
        self.record_line_facts(stmt_span, &state);
        let flow = match stmt {
            Stmt::Let { local, init, span } => {
                self.record_line_facts(*span, &state);
                self.check_expr(init, &state);
                let pre_state = state.clone();
                let pre_facts = self.facts.clone();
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
                if let Some(range) = self.local_ranges.get(local.0 as usize).copied().flatten()
                    && !matches!(init.kind, ExprKind::RangedCheck { lo, hi, .. } if (lo, hi) == range)
                {
                    let lname = self.local_names.get(local.0 as usize).cloned().unwrap_or_default();
                    check_ranged_local_with_rhs(self, *local, &lname, init, range, *span, &pre_state, &pre_facts, &state);
                }
                FlowOut::normal(state)
            }
            Stmt::Assign { local, value, span } => {
                self.record_line_facts(*span, &state);
                self.check_expr(value, &state);
                let pre_state = state.clone();
                let pre_facts = self.facts.clone();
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
                if let Some(range) = self.local_ranges.get(local.0 as usize).copied().flatten()
                    && !matches!(value.kind, ExprKind::RangedCheck { lo, hi, .. } if (lo, hi) == range)
                {
                    let lname = self.local_names.get(local.0 as usize).cloned().unwrap_or_default();
                    check_ranged_local_with_rhs(self, *local, &lname, value, range, *span, &pre_state, &pre_facts, &state);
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
                self.kill_pushed_facts(buf);
                havoc_push_effects(&mut state, buf, self.vmap);
                self.check_expr(index, &state);
                self.kill_pushed_facts(index);
                havoc_push_effects(&mut state, index, self.vmap);
                self.check_expr(value, &state);
                self.kill_pushed_facts(value);
                havoc_push_effects(&mut state, value, self.vmap);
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
                        self.emit_buf_residual("bounds", "index write", line, col, buf, index, 1, &state);
                    }
                }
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
                        self.push_obligation("binary-bounds", line, col, ObligationStatus::Residual, "binary write", "");
                        self.emit_buf_residual("binary-bounds", "binary write", line, col, buf, offset, kind.byte_width(), &state);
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
                    self.kill_pushed_facts(a);
                    havoc_push_effects(&mut state, a, self.vmap);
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
                then_braced,
                else_braced,
                ..
            } => {
                self.check_expr(cond, &state);
                self.kill_pushed_facts(cond);
                havoc_push_effects(&mut state, cond, self.vmap);
                let s_then = refine_cond(&state, cond, true, self.vmap);
                let s_else = refine_cond(&state, cond, false, self.vmap);
                let base_facts = self.facts.clone();
                let prev_in_block = self.cur_stmt_in_block;
                self.facts.refine_cond(cond, true, &s_then, self.vmap);
                self.cur_stmt_in_block = *then_braced;
                let o_then = self.exec_stmts(then_body, s_then);
                let then_facts = std::mem::replace(&mut self.facts, base_facts);
                self.facts.refine_cond(cond, false, &s_else, self.vmap);
                self.cur_stmt_in_block = *else_braced;
                let o_else = self.exec_stmts(else_body, s_else);
                self.cur_stmt_in_block = prev_in_block;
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
                let prev_in_block = self.cur_stmt_in_block;
                self.cur_stmt_in_block = false;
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
                self.cur_stmt_in_block = prev_in_block;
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
                self.kill_pushed_facts(scrutinee);
                havoc_push_effects(&mut state, scrutinee, self.vmap);
                let s_lin = eval_lin_expr(scrutinee, &state, self.vmap);
                let mut normal = Dbm::bottom(n);
                let mut continues = Dbm::bottom(n);
                let mut returns = Vec::new();
                let base_facts = self.facts.clone();
                let mut merged_facts: Option<LinFactStore> = None;
                let prev_in_block = self.cur_stmt_in_block;
                self.cur_stmt_in_block = false;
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
                self.cur_stmt_in_block = prev_in_block;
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
                cond,
                body,
                body_open_brace_end,
                span,
                ..
            } => self.exec_while(cond, body, *body_open_brace_end, *span, state),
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
                check_ranged_in_contract(self, cond, &state);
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
                        } else if self.discharge {
                            let neg = refine_cond(&state, cond, false, self.vmap);
                            let cdbm = (!neg.is_bottom() && !state.le(&neg)).then_some(neg);
                            let is_dl = expr_is_domain_limit(cond);
                            let bridge = if is_dl { String::new() } else { self.pretty_expr(cond, false) };
                            let lbl = label.as_deref().unwrap_or(kind_s);
                            self.push_repair_packet(
                                kind_s,
                                line,
                                col,
                                lbl,
                                if bridge.is_empty() { lbl } else { &bridge },
                                &state,
                                cdbm.as_ref(),
                                None,
                                Some(crate::repair_cti::GoalCheck::Cond(cond)),
                                is_dl,
                                bridge.clone(),
                                !is_dl,
                            );
                        }
                    }
                    ContractKind::Decreases => {
                        // Checked at enclosing `while` loop level.
                    }
                }
                FlowOut::normal(state)
            }
        };
        self.cur_stmt_span = prev_stmt_span;
        flow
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
                let mut post = state.clone();
                havoc_push_effects(&mut post, cond, self.vmap);
                let s_t = refine_cond(&post, cond, true, self.vmap);
                let s_f = refine_cond(&post, cond, false, self.vmap);
                self.check_expr(then_expr, &s_t);
                self.check_expr(else_expr, &s_f);
            }
            ExprKind::IndexGet {
                buf,
                index,
                unchecked,
            } => {
                self.check_expr(buf, state);
                let mut post = state.clone();
                havoc_push_effects(&mut post, buf, self.vmap);
                self.check_expr(index, &post);
                havoc_push_effects(&mut post, index, self.vmap);
                let mut idx_facts = self.facts.clone();
                let mut touched = BTreeSet::new();
                collect_pushed_locals_expr(buf, &mut touched);
                collect_pushed_locals_expr(index, &mut touched);
                if !touched.is_empty() {
                    let mut killed = BTreeSet::new();
                    for l in touched {
                        if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l)) {
                            killed.insert(lv);
                        }
                    }
                    idx_facts.kill_vars(&killed);
                }
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(span);
                    if let Some(reason) = prove_buf_index(&post, buf, index, self.vmap) {
                        *unchecked = true;
                        self.push_obligation("bounds", line, col, ObligationStatus::Proved, "index read", &reason);
                    } else if let Some((reason, cert)) =
                        prove_farkas_or_2d_index(&idx_facts, &post, buf, index, 1, self.vmap)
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
                        self.emit_buf_residual("bounds", "index read", line, col, buf, index, 1, &post);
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
            | ExprKind::ValueArrayPop { arr: arg }
            | ExprKind::ValueArrayClear { arr: arg }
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
                            if !all_ok || self.caller_depends_on_requires {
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

