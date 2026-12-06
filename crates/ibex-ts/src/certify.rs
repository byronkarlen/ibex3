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

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::diag::{DiagBag, Diagnostic, push_json_str};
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
    pub tier: &'static str,
    pub no_alloc: bool,
    pub bounds_eliminated: bool,
    pub no_indirect_call: bool,
    pub disjoint_buffers: bool,
    pub no_vm_boundary: bool,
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
                "  fn {} ({}:{}) [{}] no-alloc={} bounds-elim={} no-indirect={} disjoint={} no-vm={}",
                f.name,
                f.line,
                f.col,
                f.tier,
                yes_no(f.no_alloc),
                yes_no(f.bounds_eliminated),
                yes_no(f.no_indirect_call),
                yes_no(f.disjoint_buffers),
                yes_no(f.no_vm_boundary),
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
                ",\"line\":{},\"col\":{},\"tier\":\"{}\",\"noAlloc\":{},\"boundsEliminated\":{},\"noIndirectCall\":{},\"disjointBuffers\":{},\"noVmBoundary\":{},\"loops\":[",
                f.line,
                f.col,
                f.tier,
                f.no_alloc,
                f.bounds_eliminated,
                f.no_indirect_call,
                f.disjoint_buffers,
                f.no_vm_boundary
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

    // Step 1: Compute direct allocation & call graph across all functions.
    let mut direct_alloc = vec![false; nf];
    let mut direct_calls: Vec<Vec<FnId>> = vec![Vec::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        scan_stmts_alloc_calls(&f.body, &mut direct_alloc[i], &mut direct_calls[i]);
    }
    // Fixed-point transitive closure for `may_alloc[fn]`.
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
        }
        if !changed {
            break;
        }
    }

    // Step 2: Analyze every function and every counted loop, mutating `TypedIR` to mark
    // proven-safe `unchecked = true` indexing and `LoopCert` hoisted guards.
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

        certify_stmts(
            &mut func.body,
            &local_tys,
            &global_tys,
            &may_alloc,
            &mut loops,
            &mut diags,
            strict,
        );

        let all_loops_bounds = loops.iter().all(|l| l.bounds_eliminated);
        let all_loops_disjoint = loops.iter().all(|l| l.disjoint_buffers);
        let fn_req = func.req;

        if (fn_req.no_alloc || strict) && !fn_no_alloc {
            diags.error(
                "IBX2001",
                func.span,
                format!("Function `{}` failed `no-alloc` certification", func.name),
                "`no-alloc` requires zero heap allocations inside this function and its transitive callees.",
                "Pre-allocate `TypedArray` / `ValueArray<T>` buffers outside the kernel and pass them as parameters.",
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

        let tier = if fn_no_alloc && all_loops_bounds && all_loops_disjoint {
            "T0"
        } else {
            "T1"
        };

        fn_entries.push(FnCertEntry {
            name: func.name.clone(),
            line,
            col,
            tier,
            no_alloc: fn_no_alloc,
            bounds_eliminated: all_loops_bounds,
            no_indirect_call: true, // Enforced unconditionally by v0.1 checker
            disjoint_buffers: all_loops_disjoint,
            no_vm_boundary: true, // Enforced unconditionally by v0.1 checker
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

fn certify_stmts(
    stmts: &mut [Stmt],
    local_tys: &[Ty],
    global_tys: &[Ty],
    may_alloc: &[bool],
    loops: &mut Vec<LoopCertEntry>,
    diags: &mut DiagBag,
    strict: bool,
) {
    for stmt in stmts {
        match stmt {
            Stmt::ForCounted(cf) => {
                certify_counted_for(cf, local_tys, global_tys, may_alloc, loops, diags, strict);
            }
            Stmt::While { body, req, span, .. } => {
                let (line, col) = diags.line_col(*span);
                let mut alloc = false;
                let mut calls = Vec::new();
                scan_stmts_alloc_calls(body, &mut alloc, &mut calls);
                let loop_no_alloc = !alloc && calls.iter().all(|c| !may_alloc[c.0 as usize]);
                certify_stmts(body, local_tys, global_tys, may_alloc, loops, diags, strict);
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
                certify_stmts(then_body, local_tys, global_tys, may_alloc, loops, diags, strict);
                certify_stmts(else_body, local_tys, global_tys, may_alloc, loops, diags, strict);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    certify_stmts(&mut a.body, local_tys, global_tys, may_alloc, loops, diags, strict);
                }
                certify_stmts(default_body, local_tys, global_tys, may_alloc, loops, diags, strict);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    certify_stmts(b, local_tys, global_tys, may_alloc, loops, diags, strict);
                }
                certify_stmts(default_body, local_tys, global_tys, may_alloc, loops, diags, strict);
            }
            _ => {}
        }
    }
}

fn certify_counted_for(
    cf: &mut CountedFor,
    local_tys: &[Ty],
    global_tys: &[Ty],
    may_alloc: &[bool],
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
    let mut iv_indexed_bufs = BTreeSet::new();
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

    let init_nonneg = matches!(
        cf.init.kind,
        ExprKind::LitI32(v) if v >= 0
    ) || matches!(cf.init.kind, ExprKind::LitU32(_));

    let iv_clean = !mutated_locals.contains(&cf.iv);
    let mut hoisted_bufs = Vec::new();

    if !init_nonneg {
        notes.push("loop start is not statically proven >= 0".into());
    }
    if !iv_clean {
        notes.push("loop induction variable is modified inside loop body".into());
    }

    if init_nonneg && iv_clean && cf.step > 0 {
        for &bref in &iv_indexed_bufs {
            let reassigned = matches!(bref, BufRef::Local(l) if mutated_locals.contains(&l));
            let resized = pushed_bufs.contains(&bref);
            if !reassigned && !resized {
                hoisted_bufs.push(bref);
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
                if buffers_may_alias(w_ty, o_ty) {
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

fn buf_ty(b: BufRef, local_tys: &[Ty], global_tys: &[Ty]) -> Ty {
    match b {
        BufRef::Local(l) => local_tys[l.0 as usize],
        BufRef::Global(g) => global_tys[g.0 as usize],
    }
}

fn buffers_may_alias(a: Ty, b: Ty) -> bool {
    a.is_buffer() && b.is_buffer()
}

fn expr_buf_ref(e: &Expr) -> Option<BufRef> {
    match e.kind {
        ExprKind::Local(l) => Some(BufRef::Local(l)),
        ExprKind::Global(g) => Some(BufRef::Global(g)),
        _ => None,
    }
}

fn scan_stmts_alloc_calls(stmts: &[Stmt], alloc: &mut bool, calls: &mut Vec<FnId>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } | Stmt::Assign { value: init, .. } | Stmt::ExprStmt { expr: init, .. } => {
                scan_expr_alloc_calls(init, alloc, calls);
            }
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                scan_expr_alloc_calls(buf, alloc, calls);
                scan_expr_alloc_calls(index, alloc, calls);
                scan_expr_alloc_calls(value, alloc, calls);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_expr_alloc_calls(cond, alloc, calls);
                scan_stmts_alloc_calls(then_body, alloc, calls);
                scan_stmts_alloc_calls(else_body, alloc, calls);
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_alloc_calls(cond, alloc, calls);
                scan_stmts_alloc_calls(body, alloc, calls);
            }
            Stmt::ForCounted(cf) => {
                scan_expr_alloc_calls(&cf.init, alloc, calls);
                scan_expr_alloc_calls(&cf.limit, alloc, calls);
                scan_stmts_alloc_calls(&cf.body, alloc, calls);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_stmts_alloc_calls(&a.body, alloc, calls);
                }
                scan_stmts_alloc_calls(default_body, alloc, calls);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_expr_alloc_calls(scrutinee, alloc, calls);
                for (_, b) in arms {
                    scan_stmts_alloc_calls(b, alloc, calls);
                }
                scan_stmts_alloc_calls(default_body, alloc, calls);
            }
            Stmt::Return { value: Some(v), .. } => scan_expr_alloc_calls(v, alloc, calls),
            Stmt::Print { args, .. } => {
                for a in args {
                    scan_expr_alloc_calls(a, alloc, calls);
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn scan_expr_alloc_calls(e: &Expr, alloc: &mut bool, calls: &mut Vec<FnId>) {
    match &e.kind {
        ExprKind::NewTypedArray { len, .. } => {
            *alloc = true;
            scan_expr_alloc_calls(len, alloc, calls);
        }
        ExprKind::NewValueArray { initial_cap, .. } => {
            *alloc = true;
            scan_expr_alloc_calls(initial_cap, alloc, calls);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            *alloc = true;
            scan_expr_alloc_calls(arr, alloc, calls);
            scan_expr_alloc_calls(value, alloc, calls);
        }
        ExprKind::Call { callee, args } => {
            calls.push(*callee);
            for a in args {
                scan_expr_alloc_calls(a, alloc, calls);
            }
        }
        ExprKind::Bin { left, right, .. } | ExprKind::IntDiv { left, right, .. } => {
            scan_expr_alloc_calls(left, alloc, calls);
            scan_expr_alloc_calls(right, alloc, calls);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. } => scan_expr_alloc_calls(arg, alloc, calls),
        ExprKind::Math { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                scan_expr_alloc_calls(a, alloc, calls);
            }
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_alloc_calls(cond, alloc, calls);
            scan_expr_alloc_calls(then_expr, alloc, calls);
            scan_expr_alloc_calls(else_expr, alloc, calls);
        }
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField {
            slab: buf, index, ..
        }
        | ExprKind::SlabRowRev {
            slab: buf, index, ..
        } => {
            scan_expr_alloc_calls(buf, alloc, calls);
            scan_expr_alloc_calls(index, alloc, calls);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_loop_body(
    stmts: &[Stmt],
    iv: LocalId,
    mutated_locals: &mut BTreeSet<LocalId>,
    pushed_bufs: &mut BTreeSet<BufRef>,
    read_bufs: &mut BTreeSet<BufRef>,
    written_bufs: &mut BTreeSet<BufRef>,
    iv_indexed_bufs: &mut BTreeSet<BufRef>,
    non_iv_indexed: &mut bool,
) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => scan_loop_expr(
                init,
                iv,
                pushed_bufs,
                read_bufs,
                iv_indexed_bufs,
                non_iv_indexed,
            ),
            Stmt::Assign { local, value, .. } => {
                mutated_locals.insert(*local);
                scan_loop_expr(
                    value,
                    iv,
                    pushed_bufs,
                    read_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                if let Some(bref) = expr_buf_ref(buf) {
                    written_bufs.insert(bref);
                    if matches!(index.kind, ExprKind::Local(l) if l == iv) {
                        iv_indexed_bufs.insert(bref);
                    } else {
                        *non_iv_indexed = true;
                    }
                } else {
                    *non_iv_indexed = true;
                }
                scan_loop_expr(index, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_expr(value, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_loop_expr(cond, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_body(
                    then_body,
                    iv,
                    mutated_locals,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
                scan_loop_body(
                    else_body,
                    iv,
                    mutated_locals,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::While { cond, body, .. } => {
                scan_loop_expr(cond, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_body(
                    body,
                    iv,
                    mutated_locals,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::ForCounted(inner) => {
                scan_loop_expr(&inner.init, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_expr(&inner.limit, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_body(
                    &inner.body,
                    iv,
                    mutated_locals,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_loop_body(
                        &a.body,
                        iv,
                        mutated_locals,
                        pushed_bufs,
                        read_bufs,
                        written_bufs,
                        iv_indexed_bufs,
                        non_iv_indexed,
                    );
                }
                scan_loop_body(
                    default_body,
                    iv,
                    mutated_locals,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_loop_expr(scrutinee, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                for (_, b) in arms {
                    scan_loop_body(
                        b,
                        iv,
                        mutated_locals,
                        pushed_bufs,
                        read_bufs,
                        written_bufs,
                        iv_indexed_bufs,
                        non_iv_indexed,
                    );
                }
                scan_loop_body(
                    default_body,
                    iv,
                    mutated_locals,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::Return { value: Some(e), .. } | Stmt::ExprStmt { expr: e, .. } => {
                scan_loop_expr(e, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    scan_loop_expr(a, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                }
            }
            _ => {}
        }
    }
}

fn scan_loop_expr(
    e: &Expr,
    iv: LocalId,
    pushed_bufs: &mut BTreeSet<BufRef>,
    read_bufs: &mut BTreeSet<BufRef>,
    iv_indexed_bufs: &mut BTreeSet<BufRef>,
    non_iv_indexed: &mut bool,
) {
    match &e.kind {
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField {
            slab: buf, index, ..
        }
        | ExprKind::SlabRowRev {
            slab: buf, index, ..
        } => {
            if let Some(bref) = expr_buf_ref(buf) {
                read_bufs.insert(bref);
                if matches!(index.kind, ExprKind::Local(l) if l == iv) {
                    iv_indexed_bufs.insert(bref);
                } else {
                    *non_iv_indexed = true;
                }
            } else {
                *non_iv_indexed = true;
            }
            scan_loop_expr(index, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            if let Some(bref) = expr_buf_ref(arr) {
                pushed_bufs.insert(bref);
            }
            scan_loop_expr(value, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        ExprKind::Bin { left, right, .. } | ExprKind::IntDiv { left, right, .. } => {
            scan_loop_expr(left, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            scan_loop_expr(right, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        } => scan_loop_expr(arg, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed),
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                scan_loop_expr(a, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            }
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_loop_expr(cond, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            scan_loop_expr(then_expr, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            scan_loop_expr(else_expr, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        _ => {}
    }
}

fn mark_unchecked_in_stmts(stmts: &mut [Stmt], iv: LocalId, hoisted: &BTreeSet<BufRef>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => mark_unchecked_in_expr(init, iv, hoisted),
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if let Some(bref) = expr_buf_ref(buf)
                    && hoisted.contains(&bref) && matches!(index.kind, ExprKind::Local(l) if l == iv) {
                        *unchecked = true;
                    }
                mark_unchecked_in_expr(index, iv, hoisted);
                mark_unchecked_in_expr(value, iv, hoisted);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                mark_unchecked_in_expr(cond, iv, hoisted);
                mark_unchecked_in_stmts(then_body, iv, hoisted);
                mark_unchecked_in_stmts(else_body, iv, hoisted);
            }
            Stmt::While { cond, body, .. } => {
                mark_unchecked_in_expr(cond, iv, hoisted);
                mark_unchecked_in_stmts(body, iv, hoisted);
            }
            Stmt::ForCounted(inner) => {
                mark_unchecked_in_expr(&mut inner.init, iv, hoisted);
                mark_unchecked_in_expr(&mut inner.limit, iv, hoisted);
                // Do not shadow iv inside nested loop if same LocalId (unique by construction).
                mark_unchecked_in_stmts(&mut inner.body, iv, hoisted);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    mark_unchecked_in_stmts(&mut a.body, iv, hoisted);
                }
                mark_unchecked_in_stmts(default_body, iv, hoisted);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                mark_unchecked_in_expr(scrutinee, iv, hoisted);
                for (_, b) in arms {
                    mark_unchecked_in_stmts(b, iv, hoisted);
                }
                mark_unchecked_in_stmts(default_body, iv, hoisted);
            }
            Stmt::Return { value: Some(v), .. } => mark_unchecked_in_expr(v, iv, hoisted),
            Stmt::Print { args, .. } => {
                for a in args {
                    mark_unchecked_in_expr(a, iv, hoisted);
                }
            }
            _ => {}
        }
    }
}

fn mark_unchecked_in_expr(e: &mut Expr, iv: LocalId, hoisted: &BTreeSet<BufRef>) {
    match &mut e.kind {
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        }
        | ExprKind::SlabAtField {
            slab: buf,
            index,
            unchecked,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: buf,
            index,
            unchecked,
        } => {
            if let Some(bref) = expr_buf_ref(buf)
                && hoisted.contains(&bref) && matches!(index.kind, ExprKind::Local(l) if l == iv) {
                    *unchecked = true;
                }
            mark_unchecked_in_expr(index, iv, hoisted);
        }
        ExprKind::Bin { left, right, .. } | ExprKind::IntDiv { left, right, .. } => {
            mark_unchecked_in_expr(left, iv, hoisted);
            mark_unchecked_in_expr(right, iv, hoisted);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        } => mark_unchecked_in_expr(arg, iv, hoisted),
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                mark_unchecked_in_expr(a, iv, hoisted);
            }
        }
        ExprKind::ValueArrayPush { arr, value } => {
            mark_unchecked_in_expr(arr, iv, hoisted);
            mark_unchecked_in_expr(value, iv, hoisted);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            mark_unchecked_in_expr(cond, iv, hoisted);
            mark_unchecked_in_expr(then_expr, iv, hoisted);
            mark_unchecked_in_expr(else_expr, iv, hoisted);
        }
        _ => {}
    }
}

fn has_any_checked_indexing_stmts(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                if has_any_checked_indexing_expr(init) {
                    return true;
                }
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if !*unchecked
                    || has_any_checked_indexing_expr(buf)
                    || has_any_checked_indexing_expr(index)
                    || has_any_checked_indexing_expr(value)
                {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if has_any_checked_indexing_expr(cond)
                    || has_any_checked_indexing_stmts(then_body)
                    || has_any_checked_indexing_stmts(else_body)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if has_any_checked_indexing_expr(cond) || has_any_checked_indexing_stmts(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if has_any_checked_indexing_expr(&cf.init)
                    || has_any_checked_indexing_expr(&cf.limit)
                    || has_any_checked_indexing_stmts(&cf.body)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| has_any_checked_indexing_stmts(&a.body))
                    || has_any_checked_indexing_stmts(default_body)
                {
                    return true;
                }
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                if has_any_checked_indexing_expr(scrutinee)
                    || arms.iter().any(|(_, b)| has_any_checked_indexing_stmts(b))
                    || has_any_checked_indexing_stmts(default_body)
                {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } if has_any_checked_indexing_expr(v) => {
                return true;
            }
            Stmt::Print { args, .. } if args.iter().any(has_any_checked_indexing_expr) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn has_any_checked_indexing_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        }
        | ExprKind::SlabAtField {
            slab: buf,
            index,
            unchecked,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: buf,
            index,
            unchecked,
        } => {
            !*unchecked
                || has_any_checked_indexing_expr(buf)
                || has_any_checked_indexing_expr(index)
        }
        ExprKind::Bin { left, right, .. } | ExprKind::IntDiv { left, right, .. } => {
            has_any_checked_indexing_expr(left) || has_any_checked_indexing_expr(right)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        } => has_any_checked_indexing_expr(arg),
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            args.iter().any(has_any_checked_indexing_expr)
        }
        ExprKind::ValueArrayPush { arr, value } => {
            has_any_checked_indexing_expr(arr) || has_any_checked_indexing_expr(value)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            has_any_checked_indexing_expr(cond)
                || has_any_checked_indexing_expr(then_expr)
                || has_any_checked_indexing_expr(else_expr)
        }
        _ => false,
    }
}
