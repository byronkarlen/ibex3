//! Codegen-enforced efficiency certification (`--certify`) over `TypedIR`.
//!
//! Proves and marks five concrete properties directly on `TypedIR` so `emit_c.rs` enforces them:
//!   1. `no-alloc`          — zero heap allocations in transitive closure
//!   2. `bounds-eliminated` — single pre-loop guard + unchecked raw pointer indexing in C11
//!   3. `no-indirect-call`  — zero function pointers, vtables, or closures
//!   4. `disjoint-buffers`  — proven non-aliasing or pre-loop overlap guard + `restrict` fast loop
//!   5. `no-vm-boundary`    — zero untyped `ibex-vm` crossings
//!
//! @ref LLP 0017#2-codegen-enforced-efficiency-certification---certify — T0 certification proofs

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::diag::{DiagBag, Diagnostic, push_json_str};
use crate::certify_scan::*;
use crate::ir::*;
use crate::types::{FnId, Ty};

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
    pub certified_ok: bool,
    pub functions: Vec<FnCertEntry>,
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
            let _ = writeln!(
                out,
                "  fn {} ({}:{}) [{}|safe={}] no-alloc={} bounds-elim={} no-indirect={} disjoint={} no-vm={} excl={}",
                f.name,
                f.line,
                f.col,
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
        for d in &self.diagnostics {
            let _ = writeln!(out, "{}", d.format_human());
        }
        out
    }

    pub fn format_json(&self) -> String {
        let mut out = String::with_capacity(self.functions.len() * 256 + 128);
        out.push_str("{\"file\":");
        push_json_str(&mut out, &self.filename);
        let _ = write!(out, ",\"ok\":{},\"functions\":[", self.certified_ok);
        for (i, f) in self.functions.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            out.push_str("{\"name\":");
            push_json_str(&mut out, &f.name);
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
        out.push_str("],\"diagnostics\":[");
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
        out.push_str("]}");
        out
    }
}

fn yes_no(b: bool) -> &'static str {
    if b { "yes" } else { "no" }
}

/// Analyze and annotate a `TypedIR` module in place, enforcing `@ibx:require(...)` and optional `--certify-strict`.
pub fn certify_module(module: &mut Module, src: &str, strict: bool) -> CertReport {
    let mut diags = DiagBag::new(&module.filename, src);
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

        // Compute entry-checked `&mut` exclusivity pairs on exported kernels (LLP 0017.001 §2.2):
        // every written `TypedArray` parameter must not overlap ANY other buffer parameter in byte range.
        let mut entry_exclusivity_pairs = Vec::new();
        if func.exported {
            let buf_params: Vec<(usize, LocalId, Ty)> = func
                .params
                .iter()
                .enumerate()
                .filter_map(|(idx, &lid)| {
                    let ty = local_tys[lid.0 as usize];
                    ty.is_buffer().then_some((idx, lid, ty))
                })
                .collect();
            for &(m_idx, m_lid, m_ty) in &buf_params {
                if matches!(m_ty, Ty::TypedArray(_)) && written_params[i][m_idx] {
                    for &(_, o_lid, _) in &buf_params {
                        if o_lid == m_lid {
                            continue;
                        }
                        let pair = if m_lid < o_lid { (m_lid, o_lid) } else { (o_lid, m_lid) };
                        if !entry_exclusivity_pairs.contains(&pair) {
                            entry_exclusivity_pairs.push(pair);
                        }
                    }
                }
            }
        }
        func.entry_exclusivity_pairs = entry_exclusivity_pairs.clone();
        func.written_params = written_params[i].clone();

        certify_stmts(
            &mut func.body,
            &local_tys,
            &global_tys,
            &may_alloc,
            &entry_exclusivity_pairs,
            &mut loops,
            &mut diags,
            strict,
        );

        let all_loops_bounds = loops.iter().all(|l| l.bounds_eliminated);
        let all_loops_disjoint = loops.iter().all(|l| l.disjoint_buffers);
        let fn_req = func.req;

        // Mandatory pure-2A export safety: every `export function` MUST be transitively `no-alloc` (LLP 0017.001 §2.1).
        if (func.exported || fn_req.no_alloc || strict) && !fn_no_alloc {
            diags.error(
                "IBX2001",
                func.span,
                if func.exported {
                    format!("Exported kernel `{}` failed mandatory `no-alloc` safety (LLP 0017.001 §2.1)", func.name)
                } else {
                    format!("Function `{}` failed `no-alloc` certification", func.name)
                },
                "Exported Ibex TS kernels must be strictly `no-alloc` (zero `new TypedArray`/`new ValueArray`/`.push` in transitive callees) to guarantee leak-free host-owned memory safety.",
                "Pre-allocate caller-owned `TypedArray` buffers outside the kernel and pass them as parameters (keep test harnesses non-exported).",
            );
        }
        if fn_req.bounds_eliminated && !all_loops_bounds {
            diags.error(
                "IBX2002",
                func.span,
                format!("Function `{}` failed `bounds-eliminated` certification on one or more loops", func.name),
                "A loop inside this function indexes a buffer with an expression not statically proven within `0..len`.",
                "Use a canonical `for (let i = 0; i < buf.length; i++)` loop indexing `buf[i]` without mutating `i` or resizing `buf`.",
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

    let certified_ok = !diags.has_errors();
    CertReport {
        filename: module.filename.clone(),
        certified_ok,
        functions: fn_entries,
        diagnostics: diags.into_vec(),
    }
}

#[allow(clippy::too_many_arguments)]
fn certify_stmts(
    stmts: &mut [Stmt],
    local_tys: &[Ty],
    global_tys: &[Ty],
    may_alloc: &[bool],
    entry_exclusivity: &[(LocalId, LocalId)],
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
                    may_alloc,
                    entry_exclusivity,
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
                    may_alloc,
                    entry_exclusivity,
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
                if req.bounds_eliminated && !loop_bounds_elim {
                    diags.error(
                        "IBX2002",
                        *span,
                        "`while` loop cannot certify `bounds-eliminated`",
                        "Bounds elimination requires a canonical counted `for` loop with static induction bounds.",
                        "Rewrite as `for (let i = 0; i < buf.length; i++)`.",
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
                    may_alloc,
                    entry_exclusivity,
                    loops,
                    diags,
                    strict,
                );
                certify_stmts(
                    else_body,
                    local_tys,
                    global_tys,
                    may_alloc,
                    entry_exclusivity,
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
                        may_alloc,
                        entry_exclusivity,
                        loops,
                        diags,
                        strict,
                    );
                }
                certify_stmts(
                    default_body,
                    local_tys,
                    global_tys,
                    may_alloc,
                    entry_exclusivity,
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
                        may_alloc,
                        entry_exclusivity,
                        loops,
                        diags,
                        strict,
                    );
                }
                certify_stmts(
                    default_body,
                    local_tys,
                    global_tys,
                    may_alloc,
                    entry_exclusivity,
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
    may_alloc: &[bool],
    entry_exclusivity: &[(LocalId, LocalId)],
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
    let mut pushed_bufs = BTreeSet::new();
    let mut read_bufs = BTreeSet::new();
    let mut written_bufs = BTreeSet::new();
    let mut iv_indexed_bufs: BTreeMap<BufRef, u32> = BTreeMap::new();
    let mut non_iv_indexed = false;

    scan_loop_body(
        &cf.body,
        cf.iv,
        &mut mutated_locals,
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

    if direction_safe && iv_clean {
        for (&bref, &max_off) in &iv_indexed_bufs {
            let reassigned = matches!(bref, BufRef::Local(l) if mutated_locals.contains(&l));
            let resized = pushed_bufs.contains(&bref);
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
        may_alloc,
        entry_exclusivity,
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
        BufRef::Local(l) => !mutated_locals.contains(l) && !pushed_bufs.contains(b),
        BufRef::Global(_) => !pushed_bufs.contains(b),
    });

    let disjoint_buffers = if written_bufs.is_empty() {
        true
    } else if all_loop_invariant && calls.is_empty() {
        for &w in &written_bufs {
            let w_ty = buf_ty(w, local_tys, global_tys);
            if matches!(w_ty, Ty::TypedArray(_)) {
                restrict_bufs.push(w);
            }
            for &other in &all_bufs {
                if other == w {
                    continue;
                }
                let o_ty = buf_ty(other, local_tys, global_tys);
                let already_entry_guarded = match (w, other) {
                    (BufRef::Local(a), BufRef::Local(b)) => {
                        let p = if a < b { (a, b) } else { (b, a) };
                        entry_exclusivity.contains(&p)
                    }
                    _ => false,
                };
                if !already_entry_guarded && buffers_may_alias(w_ty, o_ty) {
                    let pair = if w < other { (w, other) } else { (other, w) };
                    if !alias_guard_pairs.contains(&pair) {
                        alias_guard_pairs.push(pair);
                    }
                }
            }
        }
        for &r in &read_bufs {
            if !restrict_bufs.contains(&r) && matches!(buf_ty(r, local_tys, global_tys), Ty::TypedArray(_) | Ty::BytesView) {
                restrict_bufs.push(r);
            }
        }
        true
    } else {
        notes.push("cannot hoist disjoint-buffer `restrict` guard across calls or buffer mutation".into());
        false
    };

    cf.cert = LoopCert {
        bounds_eliminated,
        no_alloc,
        no_indirect_call: true,
        disjoint_buffers,
        no_vm_boundary: true,
        hoisted_bufs: hoisted_bufs.clone(),
        hoisted_max_off,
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
    if cf.req.bounds_eliminated && !bounds_eliminated {
        diags.error(
            "IBX2002",
            cf.span,
            "Counted `for` loop failed `bounds-eliminated` certification",
            notes.join("; "),
            "Ensure `init >= 0`, `step > 0`, index strictly with the induction variable `i`, and do not modify `i` or push to indexed buffers inside the loop.",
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

