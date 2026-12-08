//! Codegen-enforced efficiency certification (`--certify`) over `TypedIR`.
//!
//! Proves and marks five concrete properties directly on `TypedIR` so `emit_c.rs` enforces them:
//!   1. `no-alloc`          — zero heap allocations in transitive closure
//!   2. `bounds-eliminated` — single pre-loop guard + unchecked raw pointer indexing in C11
//!   3. `no-indirect-call`  — zero function pointers, vtables, or closures
//!   4. `disjoint-buffers`  — proven non-aliasing or pre-loop overlap guard + `restrict` fast loop
//!   5. `no-vm-boundary`    — zero untyped `ibex-vm` crossings
//!
//! @ref LLP 0020#2-codegen-enforced-efficiency-certification---certify — T0 certification proofs

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::certify_alias::{BufRoot, analyze_module_aliasing_and_effects, roots_disjoint_in_caller};
use crate::certify_scan::*;
use crate::diag::{DiagBag, Diagnostic, push_json_str};
use crate::ir::*;
use crate::repair_packet::{LineFacts, RepairPacket};
use crate::trap::compute_recursive_fns;
use crate::types::{FnId, Ty};
use crate::verify_farkas::FarkasCert;
use crate::verify_summary::{
    FnSummary, check_trap_atomic_fn, compute_fn_may_trap, compute_fn_violates_trap_atomic,
};
use crate::verify_t1::{LoopWitness, ObligationRecord, ObligationStatus, verify_module_t1};
use crate::verify_t15::verify_fn_finite_f64;

#[derive(Clone, Debug)]
pub struct LoopCertEntry {
    pub line: u32,
    pub col: u32,
    pub bounds_eliminated: bool,
    pub no_alloc: bool,
    pub no_indirect_call: bool,
    pub disjoint_buffers: bool,
    pub no_vm_boundary: bool,
    pub hoisted_buffer_count: usize,
    pub alias_guard_count: usize,
    pub notes: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct FnCertEntry {
    pub name: String,
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub exported: bool,
    pub export_safe: bool,
    pub tier: &'static str,
    pub no_alloc: bool,
    pub bounds_eliminated: bool,
    pub no_indirect_call: bool,
    pub disjoint_buffers: bool,
    pub no_vm_boundary: bool,
    pub entry_exclusivity_checks: usize,
    pub loops: Vec<LoopCertEntry>,
    pub notes: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct CertReport {
    pub filename: String,
    pub source_files: Vec<String>,
    pub certified_ok: bool,
    pub functions: Vec<FnCertEntry>,
    pub obligations: Vec<ObligationRecord>,
    pub loop_witnesses: Vec<LoopWitness>,
    pub vacuity_checked: bool,
    pub fn_summaries: Vec<FnSummary>,
    pub repair_packets: Vec<RepairPacket>,
    pub line_facts: Vec<LineFacts>,
    pub farkas_certs: Vec<FarkasCert>,
    pub diagnostics: Vec<Diagnostic>,
}

impl CertReport {
    pub fn format_human(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "ibex-ts certify: {} ({})",
            self.filename,
            if self.certified_ok { "PASS" } else { "FAIL" }
        );
        for f in &self.functions {
            let loc = if f.file != self.filename {
                format!("{}:{}:{}", f.file, f.line, f.col)
            } else {
                format!("{}:{}", f.line, f.col)
            };
            let _ = writeln!(
                out,
                "  fn {} ({loc}) [{}|safe={}] no-alloc={} bounds-elim={} no-indirect={} disjoint={} no-vm={} excl={}",
                f.name,
                f.tier,
                yes_no(f.export_safe),
                yes_no(f.no_alloc),
                yes_no(f.bounds_eliminated),
                yes_no(f.no_indirect_call),
                yes_no(f.disjoint_buffers),
                yes_no(f.no_vm_boundary),
                f.entry_exclusivity_checks,
            );
            for l in &f.loops {
                let _ = writeln!(
                    out,
                    "    loop {}:{} bounds-elim={} no-alloc={} disjoint={} (hoisted_bufs={}, alias_guards={})",
                    l.line,
                    l.col,
                    yes_no(l.bounds_eliminated),
                    yes_no(l.no_alloc),
                    yes_no(l.disjoint_buffers),
                    l.hoisted_buffer_count,
                    l.alias_guard_count,
                );
                for n in &l.notes {
                    let _ = writeln!(out, "      note: {n}");
                }
            }
            for n in &f.notes {
                let _ = writeln!(out, "    note: {n}");
            }
        }
        let proved_count = self
            .obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::Proved)
            .count();
        let residual_count = self
            .obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::Residual)
            .count();
        let refuted_count = self
            .obligations
            .iter()
            .filter(|o| o.status == ObligationStatus::Refuted)
            .count();
        if !self.obligations.is_empty() || !self.loop_witnesses.is_empty() {
            let _ = writeln!(
                out,
                "  verify-t1: proved={} residual={} refuted={} loop-witnesses={} vacuity={}",
                proved_count,
                residual_count,
                refuted_count,
                self.loop_witnesses.len(),
                yes_no(self.vacuity_checked),
            );
        }
        for d in &self.diagnostics {
            let _ = writeln!(out, "{}", d.format_human());
        }
        out
    }

    pub fn format_json(&self) -> String {
        format!("{{{}}}", self.format_json_fields(true, true))
    }

    /// Format the interior fields of the certification JSON object with optional `"ok"` and
    /// `"diagnostics"` keys so CLI wrappers can embed certification fields cleanly without
    /// duplicate JSON keys.
    pub fn format_json_fields(&self, include_ok: bool, include_diagnostics: bool) -> String {
        let mut out = String::with_capacity(self.functions.len() * 256 + 128);
        out.push_str("\"file\":");
        push_json_str(&mut out, &self.filename);
        if include_ok {
            let _ = write!(out, ",\"ok\":{}", self.certified_ok);
        }
        out.push_str(",\"functions\":[");
        for (i, f) in self.functions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_json_str(&mut out, &f.name);
            out.push_str(",\"file\":");
            push_json_str(&mut out, &f.file);
            let _ = write!(
                out,
                ",\"line\":{},\"col\":{},\"exported\":{},\"exportSafe\":{},\"tier\":\"{}\",\"noAlloc\":{},\"boundsEliminated\":{},\"noIndirectCall\":{},\"disjointBuffers\":{},\"noVmBoundary\":{},\"entryExclusivityChecks\":{},\"loops\":[",
                f.line,
                f.col,
                f.exported,
                f.export_safe,
                f.tier,
                f.no_alloc,
                f.bounds_eliminated,
                f.no_indirect_call,
                f.disjoint_buffers,
                f.no_vm_boundary,
                f.entry_exclusivity_checks
            );
            for (li, l) in f.loops.iter().enumerate() {
                if li > 0 {
                    out.push(',');
                }
                let _ = write!(
                    out,
                    "{{\"line\":{},\"col\":{},\"boundsEliminated\":{},\"noAlloc\":{},\"noIndirectCall\":{},\"disjointBuffers\":{},\"noVmBoundary\":{},\"hoistedBuffers\":{},\"aliasGuards\":{},\"notes\":[",
                    l.line,
                    l.col,
                    l.bounds_eliminated,
                    l.no_alloc,
                    l.no_indirect_call,
                    l.disjoint_buffers,
                    l.no_vm_boundary,
                    l.hoisted_buffer_count,
                    l.alias_guard_count
                );
                for (ni, n) in l.notes.iter().enumerate() {
                    if ni > 0 {
                        out.push(',');
                    }
                    push_json_str(&mut out, n);
                }
                out.push_str("]}");
            }
            out.push_str("],\"notes\":[");
            for (ni, n) in f.notes.iter().enumerate() {
                if ni > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, n);
            }
            out.push_str("]}");
        }
        out.push_str("],\"certVersion\":2,\"vacuityChecked\":");
        let _ = write!(out, "{},", self.vacuity_checked);
        out.push_str(&self.format_json_obligations());
        out.push_str(",\"loopWitnesses\":[");
        for (i, w) in self.loop_witnesses.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"file\":");
            push_json_str(&mut out, &w.file);
            out.push_str(",\"fn\":");
            push_json_str(&mut out, &w.fn_name);
            let _ = write!(
                out,
                ",\"line\":{},\"col\":{},\"checked\":{},\"decreasesProved\":{},\"invariants\":[",
                w.line, w.col, w.checked, w.decreases_proved
            );
            for (ii, inv) in w.invariants.iter().enumerate() {
                if ii > 0 {
                    out.push(',');
                }
                push_json_str(&mut out, inv);
            }
            out.push_str("]}");
        }
        out.push_str("],\"farkasCerts\":[");
        for (i, fc) in self.farkas_certs.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"leanCheck\":");
            push_json_str(&mut out, &fc.to_lean_check_expr());
            out.push('}');
        }
        out.push(']');
        if include_diagnostics {
            out.push_str(",\"diagnostics\":[");
            for (i, d) in self.diagnostics.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                out.push_str("{\"code\":");
                push_json_str(&mut out, d.code);
                let _ = write!(out, ",\"line\":{},\"col\":{},\"message\":", d.line, d.col);
                push_json_str(&mut out, &d.message);
                out.push_str(",\"fix\":");
                push_json_str(&mut out, &d.fix_hint);
                out.push('}');
            }
            out.push(']');
        }
        out
    }

    /// Format the `"obligations":[...]` JSON field (used by both passing and failing `--certify-json`).
    pub fn format_json_obligations(&self) -> String {
        let mut out = String::from("\"obligations\":[");
        for (i, o) in self.obligations.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"id\":");
            push_json_str(&mut out, &o.id);
            out.push_str(",\"file\":");
            push_json_str(&mut out, &o.file);
            out.push_str(",\"fn\":");
            push_json_str(&mut out, &o.fn_name);
            out.push_str(",\"kind\":");
            push_json_str(&mut out, o.kind);
            let _ = write!(
                out,
                ",\"line\":{},\"col\":{},\"status\":\"{}\",\"tier\":\"{}\",\"witnessHash\":",
                o.line,
                o.col,
                o.status.as_str(),
                o.tier
            );
            push_json_str(&mut out, &o.witness_hash);
            out.push_str(",\"label\":");
            push_json_str(&mut out, &o.label);
            out.push('}');
        }
        out.push(']');
        out
    }
}

fn yes_no(b: bool) -> &'static str {
    if b { "yes" } else { "no" }
}

/// Analyze and annotate a `TypedIR` module in place, enforcing `@ibx:require(...)` and optional `--certify-strict`.
pub fn certify_module(module: &mut Module, src: &str, strict: bool) -> CertReport {
    let mut diags = DiagBag::new(&module.filename, src);
    // Step 0 (`LLP 0020.014`): Promote eligible non-escaping constant-size `new TypedArray(N)`
    // declarations to stack storage and validate `FixedArray<T, N>` frame/call-DAG stack caps.
    crate::stack_promote::promote_stack_arrays_and_check_budgets(module, &mut diags);
    let nf = module.functions.len();

    // Step 1: Compute direct allocation, call graph, and transitive written buffer parameters.
    let mut direct_alloc = vec![false; nf];
    let mut direct_calls: Vec<Vec<FnId>> = vec![Vec::new(); nf];
    let mut written_params: Vec<Vec<bool>> = module
        .functions
        .iter()
        .map(|f| vec![false; f.params.len()])
        .collect();
    let mut param_forwards: Vec<Vec<(usize, FnId, usize)>> = vec![Vec::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        scan_stmts_alloc_calls(&f.body, &mut direct_alloc[i], &mut direct_calls[i]);
        scan_stmts_written_params(&f.body, &f.params, &mut written_params[i], &mut param_forwards[i]);
    }
    // Fixed-point transitive closure for `may_alloc[fn]` and `written_params[fn][param_idx]`.
    let mut may_alloc = direct_alloc.clone();
    loop {
        let mut changed = false;
        for i in 0..nf {
            if !may_alloc[i] {
                for &callee in &direct_calls[i] {
                    if may_alloc[callee.0 as usize] {
                        may_alloc[i] = true;
                        changed = true;
                        break;
                    }
                }
            }
            for &(p_idx, callee, callee_p_idx) in &param_forwards[i] {
                if callee_p_idx < written_params[callee.0 as usize].len()
                    && written_params[callee.0 as usize][callee_p_idx]
                    && !written_params[i][p_idx]
                {
                    written_params[i][p_idx] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Step 1b: Interprocedural exclusivity propagation (G6), readonly/aliasing call checks, and effects.
    let alias_effects = analyze_module_aliasing_and_effects(
        module,
        &direct_calls,
        &mut written_params,
        &mut param_forwards,
        &mut diags,
    );
    let recursive_fns = compute_recursive_fns(module);
    let module_has_mut_global = module.globals.iter().any(|g| !g.is_const);

    // Step 2: Analyze every function and every counted loop, mutating `TypedIR` to mark
    // proven-safe `unchecked = true` indexing, entry exclusivity checks, and `LoopCert` guards.
    let global_tys: Vec<Ty> = module.globals.iter().map(|g| g.ty).collect();
    let mut fn_entries = Vec::with_capacity(nf);

    for i in 0..nf {
        let func = &mut module.functions[i];
        let local_tys: Vec<Ty> = func.locals.iter().map(|l| l.ty).collect();
        let (line, col) = diags.line_col(func.span);
        let fn_no_alloc = !may_alloc[i];
        let mut loops = Vec::new();
        let mut fn_notes = Vec::new();
        if !fn_no_alloc {
            fn_notes.push("allocates buffer (`new TypedArray` / `new ValueArray` / `.push`) directly or via callee".into());
        }

        let entry_exclusivity_pairs = alias_effects.entry_exclusivity[i].clone();
        let guaranteed_disjoint_pairs = alias_effects.guaranteed_disjoint[i].clone();
        let disjoint_set: BTreeSet<(LocalId, LocalId)> =
            guaranteed_disjoint_pairs.iter().copied().collect();
        func.entry_exclusivity_pairs = entry_exclusivity_pairs.clone();
        func.guaranteed_disjoint_pairs = guaranteed_disjoint_pairs;
        func.written_params = written_params[i].clone();

        certify_stmts(
            &mut func.body,
            &local_tys,
            &global_tys,
            &alias_effects.global_roots,
            &may_alloc,
            &alias_effects.impure,
            &disjoint_set,
            &alias_effects.fn_roots[i],
            &mut loops,
            &mut diags,
            strict,
        );

        let all_loops_bounds = loops.iter().all(|l| l.bounds_eliminated);
        let all_loops_disjoint = loops.iter().all(|l| l.disjoint_buffers);
        let fn_req = func.req;

        if fn_req.no_mutable_global && module_has_mut_global {
            diags.error(
                "IBX2009",
                func.span,
                format!("Function `{}` failed `no-mutable-global` certification", func.name),
                "Module declares a non-`const` top-level global variable (`let`), breaking stateless re-entrancy.",
                "Replace mutable module globals with explicit `InOut<T>` parameters or `const` tables.",
            );
        }
        if fn_req.bit_exact && alias_effects.non_bit_exact[i] {
            diags.error(
                "IBX2006",
                func.span,
                format!("Function `{}` failed `bit-exact` certification", func.name),
                "Function transitively calls libm transcendentals (`Math.sin/cos/tan/exp/log/pow`), whose last ULP varies across platforms.",
                "Restrict `bit-exact` kernels to IEEE-754 `+ - * / sqrt floor ceil trunc abs min max fround` and integer ops.",
            );
        }
        if fn_req.pure && alias_effects.impure[i] {
            diags.error(
                "IBX2008",
                func.span,
                format!("Function `{}` failed `pure` certification", func.name),
                "Pure functions cannot mutate buffer parameters, read/write mutable globals, or call `console.log`.",
                "Remove buffer writes, mutable global accesses, and printing from `pure` functions.",
            );
        }
        if (fn_req.total || fn_req.step_bounded) && recursive_fns[i] {
            diags.error(
                "IBX2007",
                func.span,
                format!("Function `{}` failed `total` certification (recursion)", func.name),
                "Recursive functions are not statically proven terminating under `total`.",
                "Rewrite recursively-defined algorithms iteratively with bounded counted `for` or `while` with `decreases(...)`.",
            );
        }

        // Mandatory pure-2A export safety: every `export function` MUST be transitively `no-alloc` (LLP 0020.001 §2.1).
        if (func.exported || fn_req.no_alloc || strict) && !fn_no_alloc {
            diags.error(
                "IBX2001",
                func.span,
                if func.exported {
                    format!("Exported kernel `{}` failed mandatory `no-alloc` safety (LLP 0020.001 §2.1)", func.name)
                } else {
                    format!("Function `{}` failed `no-alloc` certification", func.name)
                },
                "Exported Ibex TS kernels must be strictly `no-alloc` (zero `new TypedArray`/`new ValueArray`/`.push` in transitive callees) to guarantee leak-free host-owned memory safety.",
                "Pre-allocate caller-owned `TypedArray` buffers outside the kernel and pass them as parameters (keep test harnesses non-exported).",
            );
        }
        if fn_req.disjoint_buffers && !all_loops_disjoint {
            diags.error(
                "IBX2004",
                func.span,
                format!("Function `{}` failed `disjoint-buffers` certification", func.name),
                "Could not emit a disjoint-buffer fast path for a loop writing to a buffer.",
                "Ensure indexed buffers in the loop are loop-invariant parameters or locals.",
            );
        }

        // Decouple memory safety (`export_safe = fn_no_alloc`) from `T0` optimization tier.
        let tier = if fn_no_alloc && all_loops_bounds && all_loops_disjoint {
            "T0"
        } else {
            "T1"
        };

        fn_entries.push(FnCertEntry {
            name: func.name.clone(),
            file: module.filename.clone(),
            line,
            col,
            exported: func.exported,
            export_safe: fn_no_alloc,
            tier,
            no_alloc: fn_no_alloc,
            bounds_eliminated: all_loops_bounds,
            no_indirect_call: true, // Enforced unconditionally by checker
            disjoint_buffers: all_loops_disjoint,
            no_vm_boundary: true, // Enforced unconditionally by checker
            entry_exclusivity_checks: entry_exclusivity_pairs.len(),
            loops,
            notes: fn_notes,
        });
    }

    // Step 3: Run pure-Rust Tier 1 relational verifier (DBM + independent loop witness checker)
    // to discharge general bounds checks, `i53` overflow, checked div/mod, and contracts!
    let t1 = verify_module_t1(
        module,
        &alias_effects.wrote_global,
        &alias_effects.sealed_const_tables,
        &mut diags,
    );

    // Step 4: Refresh own `bounds_eliminated`, then propagate `bounds_eliminated`,
    // `disjoint_buffers`, `total` (unproved `while` + recursion), and `tier` TRANSITIVELY
    // across `direct_calls` so an exported wrapper never claims `T0` or `total` over a weaker callee!
    let nf = module.functions.len();
    let mut own_bounds_elim = vec![false; nf];
    let mut own_disjoint = vec![false; nf];
    let mut trans_unproved_while = t1.fn_unproved_while.clone();
    let mut trans_rec = recursive_fns.clone();
    for (i, func) in module.functions.iter().enumerate() {
        let entry = &mut fn_entries[i];
        let mut loop_idx = 0usize;
        refresh_loop_bounds_post_t1(&func.body, &mut entry.loops, &mut loop_idx, &mut diags);
        let fn_checked_remaining = has_any_checked_indexing_stmts(&func.body);
        own_bounds_elim[i] =
            !fn_checked_remaining && entry.loops.iter().all(|l| l.bounds_eliminated);
        own_disjoint[i] = entry.disjoint_buffers;
    }
    let mut trans_bounds_elim = own_bounds_elim;
    let mut trans_disjoint = own_disjoint;
    loop {
        let mut changed = false;
        for i in 0..nf {
            for &callee in &direct_calls[i] {
                let ci = callee.0 as usize;
                if !trans_bounds_elim[ci] && trans_bounds_elim[i] {
                    trans_bounds_elim[i] = false;
                    changed = true;
                }
                if !trans_disjoint[ci] && trans_disjoint[i] {
                    trans_disjoint[i] = false;
                    changed = true;
                }
                if trans_unproved_while[ci] && !trans_unproved_while[i] {
                    trans_unproved_while[i] = true;
                    changed = true;
                }
                if trans_rec[ci] && !trans_rec[i] {
                    trans_rec[i] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (i, func) in module.functions.iter().enumerate() {
        let entry = &mut fn_entries[i];
        entry.bounds_eliminated = trans_bounds_elim[i];
        entry.disjoint_buffers = trans_disjoint[i];
        entry.tier = if entry.no_alloc && entry.bounds_eliminated && entry.disjoint_buffers {
            "T0"
        } else {
            "T1"
        };
        if func.req.bounds_eliminated && !entry.bounds_eliminated {
            diags.error(
                "IBX2002",
                func.span,
                format!("Function `{}` failed `bounds-eliminated` certification on one or more loops or callees", func.name),
                "A loop, expression, or transitive callee indexes a buffer not statically proven within `0..len`.",
                "Use a canonical counted `for` loop or add relational bounds / `requires(...)`.",
            );
        }
        if (func.req.total || func.req.step_bounded) && !recursive_fns[i] && (trans_unproved_while[i] || trans_rec[i]) {
            diags.error(
                "IBX2007",
                func.span,
                format!("Function `{}` failed `total` certification (unproven `while` termination or recursive callee)", func.name),
                "A `while` loop (or transitive callee) lacks a Tier-1-verified `decreases(...)` termination measure.",
                "Add `decreases(hi - lo)` (or rewrite as a bounded counted `for` loop).",
            );
        }
        if func.req.no_io && alias_effects.has_io[i] {
            diags.error(
                "IBX2022",
                func.span,
                format!("Function `{}` failed `no-io` certification", func.name),
                "`no-io` (including `realtime-audio` and `rollback-deterministic`) forbids `console.log`/`print` in transitive callees (`LLP 0020.015 §3.1`).",
                "Remove logging/printing from certified kernels.",
            );
        }
        if func.req.recursion_free && trans_rec[i] {
            diags.error(
                "IBX2020",
                func.span,
                format!("Function `{}` failed `recursion-free` certification", func.name),
                "`recursion-free` (and `realtime-audio` / `max-stack`) forbids direct or transitive recursion to guarantee bounded call depth (`LLP 0020.015 §3.2`).",
                "Rewrite recursive helpers iteratively using bounded loops.",
            );
        }
    }

    // Step 5: Verify `@ibx:require(trap-atomic)` (compositional: zero trap sites reachable after
    // first `Out`/`InOut`/view/VA/global mutation, directly or via any non-atomic callee).
    let fn_may_trap = compute_fn_may_trap(
        module,
        &t1.obligations,
        &recursive_fns,
        &alias_effects.unproved_export_alias_spans,
    );
    let fn_violates_atomic = compute_fn_violates_trap_atomic(
        module,
        &alias_effects.fn_roots,
        &fn_may_trap,
        &alias_effects.wrote_global,
        &alias_effects.unproved_export_alias_spans,
        &t1.obligations,
        &diags,
    );
    for (fi, func) in module.functions.iter().enumerate() {
        if func.req.trap_atomic {
            let violations = check_trap_atomic_fn(
                module,
                func,
                &alias_effects.fn_roots[fi],
                &fn_may_trap,
                &alias_effects.wrote_global,
                &fn_violates_atomic,
                &alias_effects.unproved_export_alias_spans[fi],
                &t1.obligations,
                &diags,
            );
            for (vspan, why) in violations {
                diags.error(
                    "IBX2011",
                    vspan,
                    format!(
                        "Function `{}` failed `trap-atomic` certification ({why})",
                        func.name
                    ),
                    "A trap reachable after mutating an `Out`/`InOut` buffer can leave outputs half-written.",
                    "Validate all inputs / discharge checks before the first write to any `Out`/`InOut` buffer.",
                );
            }
        }
        if func.req.no_trap && fn_may_trap[func.id.0 as usize] {
            diags.error(
                "IBX2013",
                func.span,
                format!("Function `{}` failed `no-trap` certification", func.name),
                "Function or a transitive callee still has an undischarged runtime check (bounds, overflow, division, cast, or `fail(...)`).",
                "Add `requires(...)` bounds so Tier 1 / Farkas discharges all checks, or remove `no-trap`.",
            );
        }
        if func.req.finite {
            // Check `func` AND every transitively called internal function so `void`/`i32` helpers
            // cannot smuggle unguarded non-finite `f64` operations past `certify("finite")`.
            let mut visited = BTreeSet::new();
            let mut queue = vec![func.id.0 as usize];
            visited.insert(func.id.0 as usize);
            while let Some(cur_idx) = queue.pop() {
                let target_fn = &module.functions[cur_idx];
                if crate::emit_c_simd::fn_uses_f32x4(&module.types, target_fn) {
                    diags.error(
                        "IBX2019",
                        if cur_idx == func.id.0 as usize { target_fn.span } else { func.span },
                        format!(
                            "Function `{}` cannot certify `finite` while using `f32x4` SIMD operations",
                            func.name
                        ),
                        "Tier 1.5 finite interval analysis tracks scalar `f64` ranges only (`LLP 0020.013 §2`).",
                        "Remove `certify(\"finite\")` on SIMD `f32x4` kernels or use scalar `f64`.",
                    );
                }
                let violations = verify_fn_finite_f64(target_fn, cur_idx == func.id.0 as usize);
                for (vspan, why) in violations {
                    let msg = if cur_idx == func.id.0 as usize {
                        format!("Function `{}` failed `finite` certification ({why})", func.name)
                    } else {
                        format!(
                            "Function `{}` failed `finite` certification via callee `{}` ({why})",
                            func.name, target_fn.name
                        )
                    };
                    diags.error(
                        "IBX2012",
                        if cur_idx == func.id.0 as usize { vspan } else { func.span },
                        msg,
                        "Outward-rounded IEEE-754 interval analysis could not prove this `f64` operation stays finite (non-NaN, non-Inf).",
                        "Bound input `f64` parameters via `requires(x >= -1000 && x <= 1000)` and guard divisors away from 0 / `Math.sqrt` inputs >= 0.",
                    );
                }
                for &callee in &direct_calls[cur_idx] {
                    let ci = callee.0 as usize;
                    if visited.insert(ci) {
                        queue.push(ci);
                    }
                }
            }
        }
    }

    let certified_ok = !diags.has_errors();
    CertReport {
        filename: module.filename.clone(),
        source_files: vec![module.filename.clone()],
        certified_ok,
        functions: fn_entries,
        obligations: t1.obligations,
        loop_witnesses: t1.loop_witnesses,
        vacuity_checked: t1.vacuity_checked,
        fn_summaries: t1.fn_summaries,
        repair_packets: t1.repair_packets,
        line_facts: t1.line_facts,
        farkas_certs: t1.farkas_certs,
        diagnostics: diags.into_vec(),
    }
}

fn refresh_loop_bounds_post_t1(
    stmts: &[Stmt],
    loops: &mut [LoopCertEntry],
    cursor: &mut usize,
    diags: &mut DiagBag,
) {
    for s in stmts {
        match s {
            Stmt::ForCounted(cf) => {
                let my_idx = *cursor;
                *cursor += 1;
                let still_checked = has_any_checked_indexing_stmts(&cf.body);
                let ok = !still_checked;
                if let Some(le) = loops.get_mut(my_idx) {
                    le.bounds_eliminated = ok;
                    if ok {
                        le.notes.retain(|n| !n.contains("not statically proven in bounds"));
                    }
                }
                if cf.req.bounds_eliminated && !ok {
                    diags.error(
                        "IBX2002",
                        cf.span,
                        "Counted `for` loop failed `bounds-eliminated` certification",
                        "Residual dynamic bounds check remains after T0 + T1 relational verification.",
                        "Ensure indices are bounded by loop induction variables or DBM-provable invariants.",
                    );
                }
                refresh_loop_bounds_post_t1(&cf.body, loops, cursor, diags);
            }
            Stmt::While { body, req, span, .. } => {
                let my_idx = *cursor;
                // NOTE: certify_stmts pushed child loops BEFORE the While entry itself!
                refresh_loop_bounds_post_t1(body, loops, cursor, diags);
                let while_idx = *cursor;
                *cursor += 1;
                let _ = my_idx;
                let still_checked = has_any_checked_indexing_stmts(body);
                let ok = !still_checked;
                if let Some(le) = loops.get_mut(while_idx) {
                    le.bounds_eliminated = ok;
                    if ok {
                        le.notes.retain(|n| !n.contains("per-access bounds checks"));
                    }
                }
                if req.bounds_eliminated && !ok {
                    diags.error(
                        "IBX2002",
                        *span,
                        "`while` loop failed `bounds-eliminated` certification",
                        "Residual dynamic bounds check remains in `while` loop after T1 relational verification.",
                        "Strengthen loop bounds or rewrite as a canonical counted `for` loop.",
                    );
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                refresh_loop_bounds_post_t1(then_body, loops, cursor, diags);
                refresh_loop_bounds_post_t1(else_body, loops, cursor, diags);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    refresh_loop_bounds_post_t1(&a.body, loops, cursor, diags);
                }
                refresh_loop_bounds_post_t1(default_body, loops, cursor, diags);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    refresh_loop_bounds_post_t1(b, loops, cursor, diags);
                }
                refresh_loop_bounds_post_t1(default_body, loops, cursor, diags);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn certify_stmts(
    stmts: &mut [Stmt],
    local_tys: &[Ty],
    global_tys: &[Ty],
    global_roots: &[Option<BufRoot>],
    may_alloc: &[bool],
    impure_fns: &[bool],
    disjoint_set: &BTreeSet<(LocalId, LocalId)>,
    fn_roots: &BTreeMap<LocalId, BufRoot>,
    loops: &mut Vec<LoopCertEntry>,
    diags: &mut DiagBag,
    strict: bool,
) {
    for stmt in stmts {
        match stmt {
            Stmt::ForCounted(cf) => {
                certify_counted_for(
                    cf,
                    local_tys,
                    global_tys,
                    global_roots,
                    may_alloc,
                    impure_fns,
                    disjoint_set,
                    fn_roots,
                    loops,
                    diags,
                    strict,
                );
            }
            Stmt::While { body, req, span, .. } => {
                let (line, col) = diags.line_col(*span);
                let mut alloc = false;
                let mut calls = Vec::new();
                scan_stmts_alloc_calls(body, &mut alloc, &mut calls);
                let loop_no_alloc = !alloc && calls.iter().all(|c| !may_alloc[c.0 as usize]);
                certify_stmts(
                    body,
                    local_tys,
                    global_tys,
                    global_roots,
                    may_alloc,
                    impure_fns,
                    disjoint_set,
                    fn_roots,
                    loops,
                    diags,
                    strict,
                );
                let has_checked_idx = has_any_checked_indexing_stmts(body);
                let loop_bounds_elim = !has_checked_idx;
                let mut notes = Vec::new();
                if has_checked_idx {
                    notes.push("`while` loop contains buffer indexing with per-access bounds checks (use counted `for` for `bounds-eliminated`)".into());
                }
                if !loop_no_alloc {
                    notes.push("loop body allocates".into());
                }
                if (req.no_alloc || strict) && !loop_no_alloc {
                    diags.error(
                        "IBX2001",
                        *span,
                        "`while` loop failed `no-alloc` certification",
                        "Heap allocation inside loop causes allocator overhead.",
                        "Hoist buffer allocations outside the loop.",
                    );
                }
                loops.push(LoopCertEntry {
                    line,
                    col,
                    bounds_eliminated: loop_bounds_elim,
                    no_alloc: loop_no_alloc,
                    no_indirect_call: true,
                    disjoint_buffers: true,
                    no_vm_boundary: true,
                    hoisted_buffer_count: 0,
                    alias_guard_count: 0,
                    notes,
                });
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                certify_stmts(
                    then_body,
                    local_tys,
                    global_tys,
                    global_roots,
                    may_alloc,
                    impure_fns,
                    disjoint_set,
                    fn_roots,
                    loops,
                    diags,
                    strict,
                );
                certify_stmts(
                    else_body,
                    local_tys,
                    global_tys,
                    global_roots,
                    may_alloc,
                    impure_fns,
                    disjoint_set,
                    fn_roots,
                    loops,
                    diags,
                    strict,
                );
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    certify_stmts(
                        &mut a.body,
                        local_tys,
                        global_tys,
                        global_roots,
                        may_alloc,
                        impure_fns,
                        disjoint_set,
                        fn_roots,
                        loops,
                        diags,
                        strict,
                    );
                }
                certify_stmts(
                    default_body,
                    local_tys,
                    global_tys,
                    global_roots,
                    may_alloc,
                    impure_fns,
                    disjoint_set,
                    fn_roots,
                    loops,
                    diags,
                    strict,
                );
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    certify_stmts(
                        b,
                        local_tys,
                        global_tys,
                        global_roots,
                        may_alloc,
                        impure_fns,
                        disjoint_set,
                        fn_roots,
                        loops,
                        diags,
                        strict,
                    );
                }
                certify_stmts(
                    default_body,
                    local_tys,
                    global_tys,
                    global_roots,
                    may_alloc,
                    impure_fns,
                    disjoint_set,
                    fn_roots,
                    loops,
                    diags,
                    strict,
                );
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn certify_counted_for(
    cf: &mut CountedFor,
    local_tys: &[Ty],
    global_tys: &[Ty],
    global_roots: &[Option<BufRoot>],
    may_alloc: &[bool],
    impure_fns: &[bool],
    disjoint_set: &BTreeSet<(LocalId, LocalId)>,
    fn_roots: &BTreeMap<LocalId, BufRoot>,
    loops: &mut Vec<LoopCertEntry>,
    diags: &mut DiagBag,
    strict: bool,
) {
    let (line, col) = diags.line_col(cf.span);
    let mut notes = Vec::new();

    // 1. Check allocation freedom in loop body.
    let mut direct_alloc = false;
    let mut calls = Vec::new();
    scan_stmts_alloc_calls(&cf.body, &mut direct_alloc, &mut calls);
    let no_alloc = !direct_alloc && calls.iter().all(|c| !may_alloc[c.0 as usize]);
    if !no_alloc {
        notes.push("loop body performs allocation directly or via callee".into());
    }

    // 2. Check iv & buffer invariance + gather all indexed buffers.
    let mut mutated_locals = BTreeSet::new();
    let mut declared_in_loop = BTreeSet::new();
    let mut pushed_bufs = BTreeSet::new();
    let mut read_bufs = BTreeSet::new();
    let mut written_bufs = BTreeSet::new();
    let mut iv_indexed_bufs: BTreeMap<BufRef, u32> = BTreeMap::new();
    let mut non_iv_indexed = false;

    scan_loop_body(
        &cf.body,
        cf.iv,
        &mut mutated_locals,
        &mut declared_in_loop,
        &mut pushed_bufs,
        &mut read_bufs,
        &mut written_bufs,
        &mut iv_indexed_bufs,
        &mut non_iv_indexed,
    );

    let iv_clean = !mutated_locals.contains(&cf.iv);
    let mut hoisted_bufs = Vec::new();
    let mut hoisted_max_off = Vec::new();

    let direction_safe = if cf.step > 0 {
        let init_nonneg = matches!(
            cf.init.kind,
            ExprKind::LitI32(v) if v >= 0
        ) || matches!(cf.init.kind, ExprKind::LitU32(_));
        if !init_nonneg {
            notes.push("loop start is not statically proven >= 0".into());
        }
        init_nonneg
    } else if cf.step < 0 && cf.iv_ty == Ty::I32 {
        let lim_nonneg = match cf.limit.kind {
            ExprKind::LitI32(v) => {
                if cf.inclusive {
                    v >= 0
                } else {
                    v >= -1
                }
            }
            ExprKind::LitU32(_) => true,
            _ => false,
        };
        if !lim_nonneg {
            notes.push("downward loop lower bound is not statically proven >= 0".into());
        }
        lim_nonneg
    } else {
        false
    };
    if !iv_clean {
        notes.push("loop induction variable is modified inside loop body".into());
    }

    let has_early_exit = stmts_have_early_exit(&cf.body);
    let body_touches_global_va = crate::verify_v010::stmts_touch_global_va(&cf.body)
        || pushed_bufs.iter().any(|b| match b {
            BufRef::Global(_) => true,
            BufRef::Local(l) => matches!(
                fn_roots.get(l),
                Some(BufRoot::Param(_) | BufRoot::ArenaSlice { parent: crate::certify_alias::ArenaParent::Param(_), .. })
            ),
        });
    // Disable unproved T0 hoisting when `cf.step.abs() > 1` so strided loops (`i += 4`) never
    // emit speculative `step == 1` pre-loop guards (`LLP 0020.013 §4.2`); Tier-1 DBM discharges them.
    if direction_safe && iv_clean && cf.step.abs() == 1 {
        for (&bref, &max_off) in &iv_indexed_bufs {
            let reassigned = matches!(
                bref,
                BufRef::Local(l) if mutated_locals.contains(&l) || declared_in_loop.contains(&l)
            );
            let is_va_buf = match bref {
                BufRef::Local(l) => matches!(local_tys.get(l.0 as usize), Some(Ty::ValueArray(_))),
                BufRef::Global(g) => matches!(global_tys.get(g.0 as usize), Some(Ty::ValueArray(_))),
            };
            let resized = pushed_bufs.contains(&bref) || (is_va_buf && body_touches_global_va);
            // Soundness: if the loop can `return`/`break` early (e.g. `firstZero`), NEVER emit a
            // speculative pre-loop trap guard `lim > buf.len` that would trap before the early exit!
            // Only hoist unconditionally when no runtime pre-loop guard is needed (`limit == buf.length`,
            // non-inclusive, `max_off == 0`); other accesses in early-exit loops are discharged by Tier 1 DBM!
            let guard_free = cf.step > 0 && cf.limit_buf == Some(bref) && !cf.inclusive && max_off == 0;
            if has_early_exit && !guard_free {
                continue;
            }
            if !reassigned && !resized {
                hoisted_bufs.push(bref);
                hoisted_max_off.push(max_off);
            } else {
                notes.push("indexed buffer is reassigned or resized inside loop".into());
            }
        }
    }

    // Mark every proven `buf[iv]` access inside this loop as `unchecked = true`!
    // emit_c.rs will emit ONE pre-loop guard `lim <= buf.len` (when `lim` is not `buf.length`)
    // and then index `buf.ptr[iv]` directly with zero per-iteration bounds checks!
    if !hoisted_bufs.is_empty() {
        let hoisted_set: BTreeSet<BufRef> = hoisted_bufs.iter().copied().collect();
        mark_unchecked_in_stmts(&mut cf.body, cf.iv, &hoisted_set);
    }

    // Recurse into nested loops so inner counted loops also prove & mark their own `buf[inner_iv]`.
    let mut child_loops = Vec::new();
    certify_stmts(
        &mut cf.body,
        local_tys,
        global_tys,
        global_roots,
        may_alloc,
        impure_fns,
        disjoint_set,
        fn_roots,
        &mut child_loops,
        diags,
        strict,
    );

    // A loop is `bounds-eliminated` iff ZERO checked buffer accesses remain anywhere in its body.
    let remaining_checked = has_any_checked_indexing_stmts(&cf.body);
    let bounds_eliminated = !remaining_checked;
    if remaining_checked && non_iv_indexed {
        notes.push("contains buffer index expression not statically proven in bounds".into());
    }

    // 3. Disjoint-buffer aliasing proof / pre-loop overlap guard planning.
    // For every writable TypedArray/ValueArray in `written_bufs`, pair against any other buffer
    // in `read_bufs ∪ written_bufs` that shares the same element type (or raw bytes).
    let mut alias_guard_pairs = Vec::new();
    let mut restrict_bufs = Vec::new();
    let all_bufs: BTreeSet<BufRef> = read_bufs.union(&written_bufs).copied().collect();
    let all_loop_invariant = all_bufs.iter().all(|b| match b {
        BufRef::Local(l) => {
            !mutated_locals.contains(l)
                && !pushed_bufs.contains(b)
                && (!declared_in_loop.contains(l)
                    || (!written_bufs.contains(b) && fn_roots.contains_key(l)))
        }
        BufRef::Global(_) => !pushed_bufs.contains(b),
    });

    let calls_all_pure = calls.iter().all(|c| !impure_fns[c.0 as usize]);
    let disjoint_buffers = if written_bufs.is_empty() {
        true
    } else if all_loop_invariant && calls_all_pure {
        for &w in &written_bufs {
            let w_ty = buf_ty(w, local_tys, global_tys);
            let w_loop_local = matches!(w, BufRef::Local(l) if declared_in_loop.contains(&l));
            if !w_loop_local
                && matches!(w_ty, Ty::TypedArray(_))
                && !loop_body_has_non_hoisted_buf_use(&cf.body, w)
            {
                restrict_bufs.push(w);
            }
            for &other in &all_bufs {
                if other == w {
                    continue;
                }
                let o_ty = buf_ty(other, local_tys, global_tys);
                let buf_root = |br: BufRef| -> Option<BufRoot> {
                    match br {
                        BufRef::Local(l) => fn_roots.get(&l).copied(),
                        BufRef::Global(g) => global_roots.get(g.0 as usize).copied().flatten(),
                    }
                };
                let already_entry_guarded =
                    roots_disjoint_in_caller(buf_root(w), buf_root(other), disjoint_set);
                if !already_entry_guarded && buffers_may_alias(w_ty, o_ty) {
                    let pair = if w < other { (w, other) } else { (other, w) };
                    if !alias_guard_pairs.contains(&pair) {
                        alias_guard_pairs.push(pair);
                    }
                }
            }
        }
        for &r in &read_bufs {
            let r_loop_local = matches!(r, BufRef::Local(l) if declared_in_loop.contains(&l));
            if !r_loop_local
                && !restrict_bufs.contains(&r)
                && matches!(buf_ty(r, local_tys, global_tys), Ty::TypedArray(_) | Ty::BytesView)
                && !loop_body_has_non_hoisted_buf_use(&cf.body, r)
            {
                restrict_bufs.push(r);
            }
        }
        true
    } else {
        notes.push("cannot hoist disjoint-buffer `restrict` guard across calls or buffer mutation".into());
        false
    };

    let hoisted_guard_proved = vec![false; hoisted_bufs.len()];
    cf.cert = LoopCert {
        bounds_eliminated,
        no_alloc,
        no_indirect_call: true,
        disjoint_buffers,
        no_vm_boundary: true,
        hoisted_bufs: hoisted_bufs.clone(),
        hoisted_max_off,
        hoisted_guard_proved,
        alias_guard_pairs: alias_guard_pairs.clone(),
        restrict_bufs,
    };

    if (cf.req.no_alloc || strict) && !no_alloc {
        diags.error(
            "IBX2001",
            cf.span,
            "Counted `for` loop failed `no-alloc` certification",
            "Heap allocation inside a hot loop adds allocator overhead.",
            "Move buffer allocations before the loop.",
        );
    }
    if cf.req.disjoint_buffers && !disjoint_buffers {
        diags.error(
            "IBX2004",
            cf.span,
            "Counted `for` loop failed `disjoint-buffers` certification",
            "Writable buffers could not be versioned with a `restrict` fast path.",
            "Keep buffer bindings loop-invariant and avoid helper calls inside the inner vector loop.",
        );
    }

    loops.push(LoopCertEntry {
        line,
        col,
        bounds_eliminated,
        no_alloc,
        no_indirect_call: true,
        disjoint_buffers,
        no_vm_boundary: true,
        hoisted_buffer_count: hoisted_bufs.len(),
        alias_guard_count: alias_guard_pairs.len(),
        notes,
    });
    loops.extend(child_loops);
}

/// True if `stmts` contains a `return` or `break` targeting the enclosing loop (not nested loops).
fn stmts_have_early_exit(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Return { .. } | Stmt::Break { .. } => return true,
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_early_exit(then_body) || stmts_have_early_exit(else_body) {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_have_early_exit(&a.body))
                    || stmts_have_early_exit(default_body)
                {
                    return true;
                }
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                if arms.iter().any(|(_, b)| stmts_have_early_exit(b))
                    || stmts_have_early_exit(default_body)
                {
                    return true;
                }
            }
            Stmt::While { body, .. } => {
                if stmts_have_return(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) if stmts_have_return(&cf.body) => return true,
            _ => {}
        }
    }
    false
}

fn stmts_have_return(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Return { .. } => return true,
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_have_return(then_body) || stmts_have_return(else_body) {
                    return true;
                }
            }
            Stmt::While { body, .. } => {
                if stmts_have_return(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) if stmts_have_return(&cf.body) => return true,
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_have_return(&a.body)) || stmts_have_return(default_body)
                {
                    return true;
                }
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } if arms.iter().any(|(_, b)| stmts_have_return(b))
                || stmts_have_return(default_body) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

