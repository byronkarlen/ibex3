//! Pure-Rust Tier 1 Relational Verifier (`LLP 0020.005` Milestone 2).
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
use crate::verify_dbm::Dbm;
use crate::verify_farkas::{
    FarkasCert, LinFactStore, LinForm, LinIneq, apply_buf_format_assign, eval_lin_form,
    prove_farkas_or_2d_index,
};
use crate::verify_ranged::{
    build_entry_dbm, check_ranged_expr, check_ranged_in_contract,
    check_ranged_local_with_rhs, fail_closed_ranged_on_vmap_overflow,
    verify_globals_ranged,
};
use crate::verify_v010::run_no_requires_ranged_closure;
use crate::verify_summary::{
    FnSummary, apply_call_return_struct_summary, apply_call_return_summary, extract_fn_summary,
    prove_binary_access, topo_order_functions,
};
use crate::verify_t1_eval::*;
pub(crate) use crate::verify_t1_loops::{
    body_has_opaque_branch, has_any_while, sim_step_stmt, sim_step_stmts,
};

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
    pub file: String,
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
    pub file: String,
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
    pub fn_vmap_overflow: Vec<bool>,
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
    pub(crate) break_facts: Option<LinFactStore>,
    pub(crate) continues: Dbm,
    pub(crate) returns: Vec<ReturnState>,
}

pub(crate) fn join_opt_facts(
    a: Option<LinFactStore>,
    b: Option<LinFactStore>,
) -> Option<LinFactStore> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.intersect(&y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

impl FlowOut {
    pub(crate) fn normal(d: Dbm) -> Self {
        let n = d.len();
        Self {
            normal: d,
            breaks: Dbm::bottom(n),
            break_facts: None,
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
    /// DBM length variables of global `ValueArray<T>` bindings (havoced on push/pop/clear & calls).
    pub(crate) global_va_len_vars: Vec<usize>,
    /// DBM length variables of `ValueArray<T>` parameter bindings (may alias global `ValueArray`s).
    pub(crate) param_va_len_vars: Vec<usize>,
    /// Struct type ID per `Ty::Struct` local (for re-seeding field ranges on assignment).
    pub(crate) local_struct_id: BTreeMap<LocalId, StructId>,
    /// Synthetic `result()` DBM variable for compound `ensures(...)` checks.
    pub(crate) result_var: Option<usize>,
    /// Per-field scalar `result().<field>` DBM variables for struct-returning functions (`LLP 0020.009 M1.2`).
    pub(crate) result_field_vars: BTreeMap<usize, usize>,
    /// Entry-checked `forall` element-range facts on immutable `In` integer buffers (`LLP 0020.017`).
    /// Never populated during `verify_ranged_without_requires` (`run_no_requires_ranged_closure`).
    pub(crate) elem_ranges: BTreeMap<LocalId, crate::verify_forall::ElemRangeFact>,
    /// Concrete `[min, max]` element-range facts on sealed immutable integer `ConstTable` globals
    /// (`LLP 0020.019 §3.1A`). Unconditional (not derived from erasable `requires`).
    pub(crate) global_elem_ranges: BTreeMap<GlobalId, (i128, i128)>,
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
pub fn verify_module_t1(
    module: &mut Module,
    wrote_global: &[bool],
    sealed_const_tables: &BTreeSet<GlobalId>,
    diags: &mut DiagBag,
) -> VerifyT1Summary {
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
                all_callers_proved_requires_boundary: true,
                ..Default::default()
            }
        })
        .collect();

    let mut summary = VerifyT1Summary {
        obligations: Vec::new(),
        loop_witnesses: Vec::new(),
        vacuity_checked: true,
        fn_unproved_while: vec![false; nf],
        fn_vmap_overflow: vec![false; nf],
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
    verify_globals_ranged(module, sealed_const_tables, &mut fn_summaries, diags);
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
        let Some(mut vmap) = FnVarMap::build(module, &module.functions[fi], sealed_const_tables) else {
            summary.fn_vmap_overflow[fi] = true;
            summary.fn_unproved_while[fi] = has_any_while(&module.functions[fi].body);
            crate::verify_v010::taint_callees_in_stmts(&module.functions[fi].body, &mut fn_summaries);
            fail_closed_ranged_on_vmap_overflow(module, &module.functions[fi], &mut fn_summaries, fi, diags);
            continue;
        };
        let fn_wrote_global = wrote_global.get(fi).copied().unwrap_or(true);
        crate::verify_forall::harvest_entry_forall_facts(
            module,
            &module.functions[fi],
            fn_wrote_global,
            &mut vmap,
        );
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
            let l = &module.functions[fi].locals[pid.0 as usize];
            if !l.is_capture {
                req_allowed_idents.insert(l.name.clone());
            }
        }
        let entry = build_entry_dbm(module, &module.functions[fi], &vmap, &global_const_lens);

        // Step 1: <1 ms vacuity check on leading `requires(...)` preconditions (LLP 0020.005 §5.3).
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
                            file: diags.file().to_owned(),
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

        let requires_exprs: Vec<Expr> = module.functions[fi]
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
                    kind: ContractKind::Requires,
                    cond,
                    ..
                } => Some(cond.clone()),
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
            fn_no_trap: module.functions[fi].req.no_trap,
            req_allowed_idents: &req_allowed_idents,
            requires_exprs: &requires_exprs,
            fn_body_open_brace_end,
            suppress_code_patches: module.functions[fi].is_monomorph_clone
                || module.functions[fi].is_synthetic_cb,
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
            has_opaque_branch: body_has_opaque_branch(&module.functions[fi].body),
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
        let prev_all_ok_boundary = fn_summaries[fi].all_callers_proved_requires_boundary;
        let mut extracted = extract_fn_summary(&module.functions[fi], &all_exits, &vmap, reqs, Vec::new());
        extracted.call_count = prev_calls;
        extracted.all_callers_proved_requires = prev_all_ok;
        extracted.all_callers_proved_requires_boundary = prev_all_ok_boundary;
        fn_summaries[fi] = extracted;
        fn_had_error[fi] = diags.len() > diag_before;
    }

    // Modular soundness closure + no-erasable-`requires` Ranged re-check (LLP 0020.006 §2.1.1, LLP 0020.007 §2.4):
    run_no_requires_ranged_closure(
        module,
        &mut fn_summaries,
        &fn_had_error,
        &global_const_lens,
        sealed_const_tables,
        &struct_field_ranges,
        &global_names,
        &global_brands,
        &immut_globals,
        &fn_names,
        &fn_ret_brands,
        &mut summary.obligations,
        &mut summary.repair_packets,
        diags,
    );

    // Transitive boundary-verified callee elision (`LLP 0020.025 §2`):
    crate::verify_summary::compute_boundary_unchecked_closure(
        module,
        &mut fn_summaries,
        &fn_had_error,
        &summary.fn_vmap_overflow,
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
    pub(crate) has_opaque_branch: bool,
}

impl<'a> FnVerifier<'a> {
    fn update_facts_assign(&mut self, local: LocalId, rhs_lin: Option<LinForm>) {
        if let Some(&dv) = self.vmap.local_var.get(&local) {
            self.facts.kill_var(dv);
            if let Some(form) = rhs_lin
                && !form.coeffs.is_empty()
                && !form.coeffs.contains_key(&dv)
            {
                if form.coeffs.len() <= 8 {
                    self.facts.equalities.insert(dv, form.clone());
                }
                if form.coeffs.len() >= 2
                    || form.coeffs.values().any(|&c| c != 1)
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

    /// Record exact linear equality `sub.length == end - start` for dynamic `subarray`/`strSlice`
    /// (`LLP 0020.018 §3.1`), enabling Farkas bounds proofs on sliced tokens and pool spans.
    /// @ref LLP 0020.018#31-verifier--bufformatwrite-core-extensions — dynamic slice exact length facts
    fn record_subarray_lin_facts(
        &mut self,
        state: &mut Dbm,
        local: LocalId,
        rhs: &Expr,
        pre_state: &Dbm,
        pre_facts: &LinFactStore,
    ) {
        let (ExprKind::Subarray { start, end, .. } | ExprKind::StrSlice { start, end, .. }) =
            &rhs.kind
        else {
            return;
        };
        let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(local)) else {
            return;
        };
        let Some(sf) = eval_lin_form(start, pre_facts, pre_state, self.vmap) else {
            return;
        };
        let Some(ef) = eval_lin_form(end, pre_facts, pre_state, self.vmap) else {
            return;
        };
        if sf.coeffs.contains_key(&lv) || ef.coeffs.contains_key(&lv) {
            return;
        }
        let mut diff_c = ef.coeffs.clone();
        for (&v, &c) in &sf.coeffs {
            let e = diff_c.entry(v).or_insert(0);
            let Some(n) = e.checked_sub(c) else {
                return;
            };
            *e = n;
            if *e == 0 {
                diff_c.remove(&v);
            }
        }
        let Some(diff_k) = ef.constant.checked_sub(sf.constant) else {
            return;
        };
        if diff_c.len() == 1
            && let Some((&v, &c)) = diff_c.iter().next()
            && c == 1
        {
            state.assign_var_plus_const(lv, v, diff_k);
            state.add_range(lv, 0, crate::verify_dbm::I32_MAX_128);
        }
        let mut hi_c: BTreeMap<usize, i128> = BTreeMap::new();
        for (&v, &c) in &diff_c {
            let Some(nc) = c.checked_neg() else {
                return;
            };
            hi_c.insert(v, nc);
        }
        *hi_c.entry(lv).or_insert(0) += 1;
        self.facts.add_fact(LinIneq::from_terms(hi_c, diff_k));
        if let Some(neg_k) = diff_k.checked_neg() {
            let mut lo_c = diff_c;
            *lo_c.entry(lv).or_insert(0) -= 1;
            self.facts.add_fact(LinIneq::from_terms(lo_c, neg_k));
        }
    }

    pub(crate) fn kill_pushed_facts(&mut self, e: &Expr) {
        let mut pushed = BTreeSet::new();
        collect_pushed_locals_expr(e, &mut pushed);
        let mut touched_param_va = false;
        for l in pushed {
            if let Some(&lv) = self.vmap.len_var.get(&BufRef::Local(l)) {
                self.facts.kill_var(lv);
                if self.vmap.param_va_len_vars.contains(&lv) {
                    touched_param_va = true;
                }
            }
        }
        if touched_param_va || crate::verify_v010::expr_touches_global_va(e) {
            for &glv in &self.vmap.global_va_len_vars {
                self.facts.kill_var(glv);
            }
            for &plv in &self.vmap.param_va_len_vars {
                self.facts.kill_var(plv);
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
            file: self.diags.file().to_owned(),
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
        let mut break_facts: Option<LinFactStore> = None;
        let mut continues = Dbm::bottom(n);
        let mut returns = Vec::new();

        for s in stmts {
            if state.is_bottom() {
                break;
            }
            let out = self.exec_stmt(s, state);
            state = out.normal;
            breaks = breaks.join(&out.breaks);
            break_facts = join_opt_facts(break_facts, out.break_facts);
            continues = continues.join(&out.continues);
            returns.extend(out.returns);
        }

        FlowOut {
            normal: state,
            breaks,
            break_facts,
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
            | Stmt::SimdStore { span, .. }
            | Stmt::Sha256CompressBlock { span, .. }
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
                self.check_expr(init, &mut state);
                let pre_state = state.clone();
                let pre_facts = self.facts.clone();
                let rhs_lin = eval_lin_form(init, &self.facts, &state, self.vmap);
                if let ExprKind::BufFormatWrite {
                    kind,
                    buf,
                    offset,
                    value,
                    ..
                } = &init.kind
                {
                    apply_buf_format_assign(
                        &mut state,
                        &mut self.facts,
                        *local,
                        *kind,
                        buf,
                        offset,
                        value,
                        self.vmap,
                    );
                } else {
                    if let ExprKind::Call { callee, args } = &init.kind
                        && let Some(&dv) = self.vmap.local_var.get(local)
                        && let Some(sum) = self.fn_summaries.get(callee.0 as usize)
                    {
                        apply_call_return_summary(&mut state, dv, sum, args, self.vmap);
                    } else if let ExprKind::Call { callee, args } = &init.kind
                        && self.vmap.local_struct_id.contains_key(local)
                        && let Some(sum) = self.fn_summaries.get(callee.0 as usize)
                    {
                        apply_call_return_struct_summary(&mut state, *local, sum, args, self.vmap);
                    } else {
                        apply_assign(&mut state, *local, init, self.vmap);
                    }
                    self.update_facts_assign(*local, rhs_lin);
                    self.record_subarray_lin_facts(&mut state, *local, init, &pre_state, &pre_facts);
                    // Record exact linear quotient fact `stride * local - buf.length <= 0` for
                    // `idiv(buf.length, stride)` (enables Farkas discharge of `StructView` row bounds).
                    if let ExprKind::IntDiv {
                        op: IntDivOp::CheckedIdiv,
                        left,
                        right,
                        ..
                    } = &init.kind
                        && let ExprKind::LengthGet { buf } = &left.kind
                        && let ExprKind::LitI32(stride) = right.kind
                        && stride >= 1
                        && let Some(&dv) = self.vmap.local_var.get(local)
                        && let Some(bref) = match buf.kind {
                            ExprKind::Local(l) => Some(BufRef::Local(l)),
                            ExprKind::Global(g) => Some(BufRef::Global(g)),
                            _ => None,
                        }
                        && let Some(&lv) = self.vmap.len_var.get(&bref)
                    {
                        let s128 = stride as i128;
                        state.add_range(dv, 0, crate::verify_dbm::I32_MAX_128 / s128);
                        self.facts.add_fact(LinIneq::from_terms([(dv, s128), (lv, -1)], 0));
                    }
                    // Relational remainder bound: `left >= 0 && right >= 1 => 0 <= imod(left, right) <= right - 1`.
                    if let ExprKind::IntDiv {
                        op: IntDivOp::CheckedImod | IntDivOp::CheckedUmod | IntDivOp::CheckedI53Mod,
                        left,
                        right,
                        ..
                    } = &init.kind
                        && let Some(&dv) = self.vmap.local_var.get(local)
                        && eval_interval(left, &pre_state, self.vmap).is_some_and(|(ll, _)| ll >= 0)
                        && eval_interval(right, &pre_state, self.vmap).is_some_and(|(rl, _)| rl >= 1)
                        && let Some(rlin) = eval_lin_expr(right, &pre_state, self.vmap)
                        && rlin.var != 0
                        && rlin.var != dv
                    {
                        state.add_diff(dv, rlin.var, rlin.off - 1);
                        self.facts
                            .add_fact(LinIneq::from_terms([(dv, 1), (rlin.var, -1)], rlin.off - 1));
                    }
                }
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
                self.check_expr(value, &mut state);
                let pre_state = state.clone();
                let pre_facts = self.facts.clone();
                let rhs_lin = eval_lin_form(value, &self.facts, &state, self.vmap);
                if let ExprKind::BufFormatWrite {
                    kind,
                    buf,
                    offset,
                    value: fmt_val,
                    ..
                } = &value.kind
                {
                    apply_buf_format_assign(
                        &mut state,
                        &mut self.facts,
                        *local,
                        *kind,
                        buf,
                        offset,
                        fmt_val,
                        self.vmap,
                    );
                } else {
                    if let ExprKind::Call { callee, args } = &value.kind
                        && let Some(&dv) = self.vmap.local_var.get(local)
                        && let Some(sum) = self.fn_summaries.get(callee.0 as usize)
                    {
                        apply_call_return_summary(&mut state, dv, sum, args, self.vmap);
                    } else if let ExprKind::Call { callee, args } = &value.kind
                        && self.vmap.local_struct_id.contains_key(local)
                        && let Some(sum) = self.fn_summaries.get(callee.0 as usize)
                    {
                        apply_call_return_struct_summary(&mut state, *local, sum, args, self.vmap);
                    } else {
                        apply_assign(&mut state, *local, value, self.vmap);
                    }
                    self.update_facts_assign(*local, rhs_lin);
                    self.record_subarray_lin_facts(&mut state, *local, value, &pre_state, &pre_facts);
                    if let ExprKind::IntDiv {
                        op: IntDivOp::CheckedIdiv,
                        left,
                        right,
                        ..
                    } = &value.kind
                        && let ExprKind::LengthGet { buf } = &left.kind
                        && let ExprKind::LitI32(stride) = right.kind
                        && stride >= 1
                        && let Some(&dv) = self.vmap.local_var.get(local)
                        && let Some(bref) = match buf.kind {
                            ExprKind::Local(l) => Some(BufRef::Local(l)),
                            ExprKind::Global(g) => Some(BufRef::Global(g)),
                            _ => None,
                        }
                        && let Some(&lv) = self.vmap.len_var.get(&bref)
                    {
                        let s128 = stride as i128;
                        state.add_range(dv, 0, crate::verify_dbm::I32_MAX_128 / s128);
                        self.facts.add_fact(LinIneq::from_terms([(dv, s128), (lv, -1)], 0));
                    }
                    // Relational remainder bound: `left >= 0 && right >= 1 => 0 <= imod(left, right) <= right - 1`.
                    if let ExprKind::IntDiv {
                        op: IntDivOp::CheckedImod | IntDivOp::CheckedUmod | IntDivOp::CheckedI53Mod,
                        left,
                        right,
                        ..
                    } = &value.kind
                        && let Some(&dv) = self.vmap.local_var.get(local)
                        && eval_interval(left, &pre_state, self.vmap).is_some_and(|(ll, _)| ll >= 0)
                        && eval_interval(right, &pre_state, self.vmap).is_some_and(|(rl, _)| rl >= 1)
                        && let Some(rlin) = eval_lin_expr(right, &pre_state, self.vmap)
                        && rlin.var != 0
                        && rlin.var != dv
                    {
                        state.add_diff(dv, rlin.var, rlin.off - 1);
                        self.facts
                            .add_fact(LinIneq::from_terms([(dv, 1), (rlin.var, -1)], rlin.off - 1));
                    }
                }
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
                self.check_expr(buf, &mut state);
                self.check_expr(index, &mut state);
                self.check_expr(value, &mut state);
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
            Stmt::SimdStore {
                kind,
                buf,
                index,
                value,
                unchecked,
                span,
            } => {
                self.record_line_facts(*span, &state);
                self.check_expr(buf, &mut state);
                self.check_expr(index, &mut state);
                self.check_expr(value, &mut state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(*span);
                    let w = kind.lanes();
                    if let Some(reason) = prove_binary_access(&state, buf, index, w, self.vmap) {
                        *unchecked = true;
                        self.push_obligation(
                            "simd-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "simd store",
                            &reason,
                        );
                    } else if let Some((reason, cert)) =
                        prove_farkas_or_2d_index(&self.facts, &state, buf, index, w, self.vmap)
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
                            "simd-bounds",
                            line,
                            col,
                            ObligationStatus::Proved,
                            "simd store",
                            &seed,
                        );
                    } else {
                        self.push_obligation(
                            "simd-bounds",
                            line,
                            col,
                            ObligationStatus::Residual,
                            "simd store",
                            "",
                        );
                        self.emit_buf_residual("simd-bounds", "simd store", line, col, buf, index, w, &state);
                    }
                }
                FlowOut::normal(state)
            }
            Stmt::Sha256CompressBlock { state: st_buf, src, offset, unchecked, span } => {
                self.record_line_facts(*span, &state);
                self.check_expr(st_buf, &mut state);
                self.check_expr(src, &mut state);
                self.check_expr(offset, &mut state);
                if !*unchecked && self.discharge {
                    let (line, col) = self.diags.line_col(*span);
                    let zero = Expr::unbranded(Ty::I32, *span, ExprKind::LitI32(0));
                    let st_ok = prove_binary_access(&state, st_buf, &zero, 8, self.vmap).is_some()
                        || prove_farkas_or_2d_index(&self.facts, &state, st_buf, &zero, 8, self.vmap).is_some();
                    let blk_reason = prove_binary_access(&state, src, offset, 64, self.vmap).or_else(|| {
                        prove_farkas_or_2d_index(&self.facts, &state, src, offset, 64, self.vmap).map(|(r, c)| {
                            if let Some(cert) = c {
                                let lean = cert.to_lean_check_expr();
                                self.farkas_certs.push(cert);
                                lean
                            } else {
                                r
                            }
                        })
                    });
                    if st_ok && let Some(reason) = blk_reason {
                        *unchecked = true;
                        self.push_obligation("sha256-bounds", line, col, ObligationStatus::Proved, "sha256CompressBlock", &reason);
                    } else {
                        self.push_obligation("sha256-bounds", line, col, ObligationStatus::Residual, "sha256CompressBlock", "");
                        if !st_ok {
                            self.emit_buf_residual("sha256-bounds", "sha256CompressBlock state", line, col, st_buf, &zero, 8, &state);
                        } else {
                            self.emit_buf_residual("sha256-bounds", "sha256CompressBlock block", line, col, src, offset, 64, &state);
                        }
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
                self.check_expr(buf, &mut state);
                self.check_expr(offset, &mut state);
                self.check_expr(value, &mut state);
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
                FlowOut::normal(state)
            }
            Stmt::ExprStmt { expr, .. } => {
                self.check_expr(expr, &mut state);
                FlowOut::normal(state)
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    self.check_expr(a, &mut state);
                }
                FlowOut::normal(state)
            }
            Stmt::Return { value, span } => {
                let (ret_lin, ret_iv) = if let Some(v) = value {
                    self.check_expr(v, &mut state);
                    if let Some(range) = self.ret_range {
                        check_ranged_expr(self, "ranged-return", "return value", v, range, *span, &state);
                    }
                    if !self.vmap.result_field_vars.is_empty() {
                        crate::verify_t1_vars::apply_struct_return_fields(&mut state, v, self.vmap);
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
                    break_facts: None,
                    continues: Dbm::bottom(n),
                    returns: vec![(state, ret_lin, ret_iv)],
                }
            }
            Stmt::Break { .. } => FlowOut {
                normal: Dbm::bottom(n),
                break_facts: (!state.is_bottom()).then(|| self.facts.clone()),
                breaks: state,
                continues: Dbm::bottom(n),
                returns: Vec::new(),
            },
            Stmt::Continue { .. } => FlowOut {
                normal: Dbm::bottom(n),
                breaks: Dbm::bottom(n),
                break_facts: None,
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
                self.check_expr(cond, &mut state);
                let s_then = crate::verify_v010::refine_cond_after_havoc(&state, cond, true, self.vmap);
                let s_else = crate::verify_v010::refine_cond_after_havoc(&state, cond, false, self.vmap);
                let base_facts = self.facts.clone();
                let prev_in_block = self.cur_stmt_in_block;
                self.facts.refine_cond(cond, true, &s_then, self.vmap);
                self.kill_pushed_facts(cond);
                self.cur_stmt_in_block = *then_braced;
                let o_then = self.exec_stmts(then_body, s_then);
                let then_facts = std::mem::replace(&mut self.facts, base_facts);
                self.facts.refine_cond(cond, false, &s_else, self.vmap);
                self.kill_pushed_facts(cond);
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
                    break_facts: join_opt_facts(o_then.break_facts, o_else.break_facts),
                    continues: o_then.continues.join(&o_else.continues),
                    returns,
                }
            }
            Stmt::SwitchUnion {
                scrutinee,
                arms,
                default_body,
                has_default,
                ..
            } => self.exec_switch_union(*scrutinee, arms, default_body, *has_default, state),
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                exhaustive_proved,
                ..
            } => self.exec_switch_int(scrutinee, arms, default_body, exhaustive_proved, state),
            Stmt::ForCounted(cf) => self.exec_counted_for(cf, state),
            Stmt::While {
                cond,
                body,
                body_open_brace_end,
                span,
                ..
            } => self.exec_while(cond, body, *body_open_brace_end, *span, state),
            Stmt::Fail { code, .. } => {
                self.check_expr(code, &mut state);
                FlowOut {
                    normal: Dbm::bottom(n),
                    breaks: Dbm::bottom(n),
                    break_facts: None,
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
                if *kind != ContractKind::Ensures {
                    check_ranged_in_contract(self, cond, &state);
                }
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
                            let is_refuted = status == ObligationStatus::Refuted;
                            let neg = refine_cond(&state, cond, false, self.vmap);
                            let cdbm =
                                (!neg.is_bottom() && (is_refuted || !state.le(&neg))).then_some(neg);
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
                                !is_dl && !is_refuted,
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

}
