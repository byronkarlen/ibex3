//! Stack promotion for constant-size non-escaping `new TypedArray(N)` and
//! frame / call-DAG stack budget verification for `FixedArray<T, N>` (`LLP 0020.014`).

use std::collections::{BTreeMap, BTreeSet};

use crate::certify_alias::{
    BufRoot, FnRetSummary, RootSet, collect_mutated_and_subview_locals, compute_fn_local_roots,
    compute_fn_ret_summaries, compute_global_roots, expr_buf_roots,
};
use crate::certify_scan::scan_stmts_alloc_calls;
use crate::diag::DiagBag;
use crate::ir::*;
use crate::trap::compute_recursive_fns;
use crate::types::{FnId, Ty, TypeArena};

pub(crate) const FRAME_STACK_MAX_BYTES: u32 = 16_384;
pub(crate) const RECURSIVE_FIXED_MAX_BYTES: u32 = 256;
pub(crate) const CALL_DAG_STACK_MAX_BYTES: u32 = 65_536;
pub(crate) const SCRATCH_MAX_ELEMS: u32 = 1_024;
pub(crate) const SCRATCH_MAX_BYTES: u32 = 8_192;

/// Run BEFORE `certify_scan.rs` / `verify_trap.rs` / `certify.rs` (`LLP 0020.014 §3.2`).
/// 1. Validates `FixedArray<T, N>` single-value, per-frame, recursive, and call-DAG stack caps (`IBX1080`).
/// 2. Promotes eligible outermost non-escaping constant-size `new TypedArray(N)` declarations to
///    `stack_promoted = true` while respecting both frame (16 KB) and call-DAG (64 KB) caps.
pub(crate) fn promote_stack_arrays_and_check_budgets(module: &mut Module, diags: &mut DiagBag) {
    let nf = module.functions.len();
    if nf == 0 {
        return;
    }

    // 1. Validate per-value 4 KB cap on all finalized FixedArray types after layout solving.
    for fa in &module.types.fixed_arrays {
        if fa.c_size > crate::check_fixed::FIXED_ARRAY_MAX_BYTES {
            diags.error(
                "IBX1080",
                0,
                format!(
                    "`FixedArray<{}, {}>` size ({} bytes) exceeds 4,096-byte value cap",
                    fa.elem.display(&module.types),
                    fa.len,
                    fa.c_size
                ),
                "Single `FixedArray<T, N>` values are capped at 4,096 bytes (`LLP 0020.014 §2.1`).",
                "Reduce `N` or use a stack-promoted `new TypedArray(N)` / caller-owned buffer.",
            );
        }
    }

    let recursive_fns = compute_recursive_fns(module);
    let mut direct_calls: Vec<Vec<FnId>> = vec![Vec::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        let mut dummy_alloc = false;
        scan_stmts_alloc_calls(&f.body, &mut dummy_alloc, &mut direct_calls[i]);
    }

    // 2. Compute base FixedArray frame bytes (params + locals + ret_ty containing FixedArray).
    let mut frame_bytes: Vec<u32> = vec![0u32; nf];
    for (i, f) in module.functions.iter().enumerate() {
        let mut bytes = module.types.fixed_array_bytes(f.ret_ty);
        for l in &f.locals {
            bytes = bytes.saturating_add(module.types.fixed_array_bytes(l.ty));
        }
        frame_bytes[i] = bytes;
        if recursive_fns[i] && bytes > RECURSIVE_FIXED_MAX_BYTES {
            diags.error(
                "IBX1080",
                f.span,
                format!(
                    "Recursive function `{}` uses {bytes} bytes of `FixedArray` stack storage (max {RECURSIVE_FIXED_MAX_BYTES} bytes)",
                    f.name
                ),
                "Functions in recursion cycles are capped at 256 bytes of `FixedArray` frame storage to prevent stack overflow (`LLP 0020.014 §2.1`).",
                "Move `FixedArray` storage out of recursive cycles or rewrite iteratively.",
            );
        } else if bytes > FRAME_STACK_MAX_BYTES {
            diags.error(
                "IBX1080",
                f.span,
                format!(
                    "Function `{}` uses {bytes} bytes of `FixedArray` stack storage (max {FRAME_STACK_MAX_BYTES} bytes)",
                    f.name
                ),
                "Per-function stack budget across params, locals, and return values containing `FixedArray`s is capped at 16,384 bytes (`LLP 0020.014 §2.1`).",
                "Reduce `FixedArray` count/size or pass a caller-owned `TypedArray`.",
            );
        }
    }

    // Check call-DAG cumulative stack cap for FixedArray frames alone.
    let base_dag = compute_dag_max_stack(&frame_bytes, &direct_calls, &recursive_fns);
    for (i, f) in module.functions.iter().enumerate() {
        if !recursive_fns[i] && base_dag[i] > CALL_DAG_STACK_MAX_BYTES {
            diags.error(
                "IBX1080",
                f.span,
                format!(
                    "Call path from `{}` requires {} bytes of cumulative stack storage (max {CALL_DAG_STACK_MAX_BYTES} bytes)",
                    f.name, base_dag[i]
                ),
                "Cumulative frame stack across any non-recursive call path is capped at 65,536 bytes (`LLP 0020.014 §2.1`).",
                "Reduce `FixedArray` frame sizes along this call chain.",
            );
        }
    }

    // 3. Identify eligible outermost non-escaping constant-size `new TypedArray(N)` candidates.
    let global_roots = compute_global_roots(module);
    let ret_summaries = compute_fn_ret_summaries(module, &global_roots);

    let mut candidates: Vec<(usize, usize, u32)> = Vec::new();
    for (i, f) in module.functions.iter().enumerate() {
        if recursive_fns[i] {
            continue;
        }
        let mut mutated = BTreeSet::new();
        let mut subview_defs = BTreeSet::new();
        collect_mutated_and_subview_locals(&f.body, false, &mut mutated, &mut subview_defs);
        let roots = compute_fn_local_roots(f, &global_roots, &mutated, &ret_summaries);

        for (s_idx, s) in f.body.iter().enumerate() {
            let Stmt::Let { local, init, .. } = s else {
                continue;
            };
            let ExprKind::NewTypedArray { kind, len, .. } = &init.kind else {
                continue;
            };
            if mutated.contains(local) {
                continue;
            }
            let Some(n) = const_positive_u32(len) else {
                continue;
            };
            if n == 0 || n > SCRATCH_MAX_ELEMS {
                continue;
            }
            let Some(byte_size) = n.checked_mul(kind.elem_size()) else {
                continue;
            };
            if byte_size > SCRATCH_MAX_BYTES {
                continue;
            }
            if local_root_escapes(
                f,
                *local,
                &module.types,
                &global_roots,
                &roots,
                &mutated,
                &ret_summaries,
            ) {
                continue;
            }
            candidates.push((i, s_idx, byte_size));
        }
    }

    // 4. Commit promotions greedily while strictly enforcing both 16 KB frame and 64 KB DAG caps.
    for (fi, s_idx, byte_size) in candidates {
        let next_frame = frame_bytes[fi].saturating_add(byte_size);
        if next_frame > FRAME_STACK_MAX_BYTES {
            continue;
        }
        let prev = frame_bytes[fi];
        frame_bytes[fi] = next_frame;
        let dag = compute_dag_max_stack(&frame_bytes, &direct_calls, &recursive_fns);
        let dag_ok = (0..nf).all(|k| recursive_fns[k] || dag[k] <= CALL_DAG_STACK_MAX_BYTES);
        if dag_ok {
            if let Stmt::Let { init, .. } = &mut module.functions[fi].body[s_idx]
                && let ExprKind::NewTypedArray { stack_promoted, .. } = &mut init.kind
            {
                *stack_promoted = true;
            }
        } else {
            frame_bytes[fi] = prev;
        }
    }
}

fn const_positive_u32(e: &Expr) -> Option<u32> {
    match e.kind {
        ExprKind::LitI32(v) if v > 0 => Some(v as u32),
        ExprKind::LitU32(v) if v > 0 => Some(v),
        ExprKind::LitI53(v) if v > 0 && v <= u32::MAX as i64 => Some(v as u32),
        _ => None,
    }
}

/// Verify compiled per-function stack usage from Clang `-fstack-usage` (`.su`) output across the
/// `recursion-free` transitive call DAG for every exported function declaring `max-stack` /
/// `max-stack(N)` (`IBX2021`, `LLP 0020.015 §3.2`).
///
/// Rejects any `dynamic` / non-`static` compiled frame and includes export wrappers, POD shims,
/// transitive `ibx_impl_*` callees, and any un-inlined `ibx_*` runtime helper frames present in `.su`.
pub fn verify_compiled_stack_usage(
    module: &Module,
    su_text: &str,
    symbol_prefix: &str,
) -> Result<Vec<(String, u32)>, String> {
    let needs_check = module
        .functions
        .iter()
        .any(|f| f.exported && f.req.max_stack_bytes.is_some());
    if !needs_check {
        return Ok(Vec::new());
    }

    let mut su_map: std::collections::HashMap<String, (u32, bool)> = std::collections::HashMap::new();
    for line in su_text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let mut parts = trimmed.split('\t');
        let Some(loc_fn) = parts.next() else { continue };
        let Some(bytes_s) = parts.next() else { continue };
        let Some(qual) = parts.next() else { continue };
        let fn_sym = loc_fn.rsplit(':').next().unwrap_or("").trim();
        let Ok(bytes) = bytes_s.trim().parse::<u32>() else { continue };
        let is_dynamic = qual.trim() != "static";
        su_map
            .entry(fn_sym.to_owned())
            .and_modify(|(b, dyn_f)| {
                *b = (*b).max(bytes);
                *dyn_f |= is_dynamic;
            })
            .or_insert((bytes, is_dynamic));
    }

    let nf = module.functions.len();
    let recursive_fns = compute_recursive_fns(module);
    let mut direct_calls: Vec<Vec<FnId>> = vec![Vec::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        let mut dummy_alloc = false;
        scan_stmts_alloc_calls(&f.body, &mut dummy_alloc, &mut direct_calls[i]);
    }

    let mut known_mod_syms: BTreeSet<String> = BTreeSet::new();
    let mut impl_frames: Vec<u32> = vec![0u32; nf];
    let mut impl_dynamic: Vec<bool> = vec![false; nf];
    let mut impl_nf_frames: Vec<u32> = vec![0u32; nf];
    let mut impl_nf_dynamic: Vec<bool> = vec![false; nf];
    for (i, f) in module.functions.iter().enumerate() {
        let impl_sym = crate::emit_c::c_impl_symbol(f);
        if let Some(&(b, d)) = su_map.get(&impl_sym) {
            impl_frames[i] = b;
            impl_dynamic[i] = d;
        }
        known_mod_syms.insert(impl_sym);
        let impl_nf_sym = crate::emit_c::c_impl_nf_symbol(f);
        if let Some(&(b, d)) = su_map.get(&impl_nf_sym) {
            impl_nf_frames[i] = b;
            impl_nf_dynamic[i] = d;
        }
        known_mod_syms.insert(impl_nf_sym);
        if f.exported {
            known_mod_syms.insert(crate::emit_c::c_fn_symbol(f, symbol_prefix));
            known_mod_syms.insert(crate::emit_c::c_fueled_fn_symbol(f, symbol_prefix));
            known_mod_syms.insert(crate::emit_wasm::wasm_export_symbol(f, symbol_prefix, false));
            known_mod_syms.insert(crate::emit_wasm::wasm_export_symbol(f, symbol_prefix, true));
        }
    }

    // Conservatively include any un-inlined runtime helper frames emitted under `ibx_*`.
    let mut helper_extra: u32 = 0;
    let mut helper_dynamic = false;
    for (sym, &(b, d)) in &su_map {
        if sym.starts_with("ibx_") && !known_mod_syms.contains(sym) {
            helper_extra = helper_extra.saturating_add(b);
            helper_dynamic |= d;
        }
    }

    let dag_impl = compute_dag_max_stack(&impl_frames, &direct_calls, &recursive_fns);
    let dag_impl_nf = compute_dag_max_stack(&impl_nf_frames, &direct_calls, &recursive_fns);
    let mut trans_dyn: Vec<bool> = (0..nf)
        .map(|i| impl_dynamic[i] || impl_nf_dynamic[i])
        .collect();
    let mut trans_rec = recursive_fns;
    loop {
        let mut changed = false;
        for i in 0..nf {
            for &c in &direct_calls[i] {
                let ci = c.0 as usize;
                if trans_dyn[ci] && !trans_dyn[i] {
                    trans_dyn[i] = true;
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

    let mut report = Vec::new();
    for (i, f) in module.functions.iter().enumerate() {
        if !f.exported {
            continue;
        }
        let Some(limit) = f.req.max_stack_bytes else {
            continue;
        };
        if trans_rec[i] {
            return Err(format!(
                "IBX2020: Exported function `{}` is recursive and cannot certify `max-stack({limit})`",
                f.name
            ));
        }
        let mut wrap_unfueled = 0u32;
        let mut wrap_fueled = 0u32;
        let mut wrap_dyn = false;
        for wsym in [
            crate::emit_c::c_fn_symbol(f, symbol_prefix),
            crate::emit_wasm::wasm_export_symbol(f, symbol_prefix, false),
        ] {
            if let Some(&(b, d)) = su_map.get(&wsym) {
                wrap_unfueled = wrap_unfueled.max(b);
                wrap_dyn |= d;
            }
        }
        for wsym in [
            crate::emit_c::c_fueled_fn_symbol(f, symbol_prefix),
            crate::emit_wasm::wasm_export_symbol(f, symbol_prefix, true),
        ] {
            if let Some(&(b, d)) = su_map.get(&wsym) {
                wrap_fueled = wrap_fueled.max(b);
                wrap_dyn |= d;
            }
        }
        if wrap_dyn || trans_dyn[i] || helper_dynamic {
            return Err(format!(
                "IBX2021: Exported function `{}` has a dynamic compiled stack frame (rejected under `max-stack({limit})`)",
                f.name
            ));
        }
        let total = wrap_unfueled
            .saturating_add(dag_impl_nf[i])
            .max(wrap_fueled.saturating_add(dag_impl[i]))
            .saturating_add(helper_extra);
        if total > limit {
            return Err(format!(
                "IBX2021: Exported function `{}` compiled stack usage ({total} bytes via -fstack-usage) exceeds `max-stack({limit})`",
                f.name
            ));
        }
        report.push((f.name.clone(), total));
    }
    Ok(report)
}

fn compute_dag_max_stack(
    frame_bytes: &[u32],
    direct_calls: &[Vec<FnId>],
    recursive_fns: &[bool],
) -> Vec<u32> {
    let nf = frame_bytes.len();
    let mut memo: Vec<Option<u32>> = vec![None; nf];
    let mut visiting = vec![false; nf];
    fn dfs(
        u: usize,
        frame_bytes: &[u32],
        direct_calls: &[Vec<FnId>],
        recursive_fns: &[bool],
        visiting: &mut [bool],
        memo: &mut [Option<u32>],
    ) -> u32 {
        if let Some(v) = memo[u] {
            return v;
        }
        if visiting[u] || recursive_fns[u] {
            return frame_bytes[u];
        }
        visiting[u] = true;
        let mut child_max = 0u32;
        for &callee in &direct_calls[u] {
            let c = callee.0 as usize;
            if !recursive_fns[c] {
                child_max = child_max.max(dfs(c, frame_bytes, direct_calls, recursive_fns, visiting, memo));
            }
        }
        visiting[u] = false;
        let tot = frame_bytes[u].saturating_add(child_max);
        memo[u] = Some(tot);
        tot
    }
    for i in 0..nf {
        let _ = dfs(i, frame_bytes, direct_calls, recursive_fns, &mut visiting, &mut memo);
    }
    memo.into_iter().map(|v| v.unwrap_or(0)).collect()
}

/// True if `ty` is or transitively contains a borrowed buffer/view (`StrSlice`, `BytesView`,
/// `TypedArray`, `SlabView`) that could carry a dangling pointer to a stack-promoted buffer.
fn ty_contains_view(ty: Ty, types: &TypeArena) -> bool {
    match ty {
        Ty::StrSlice | Ty::BytesView | Ty::TypedArray(_) | Ty::SlabView(_) => true,
        Ty::ValueArray(elem) => ty_contains_view(elem.ty(), types),
        Ty::Struct(sid) => types
            .struct_def(sid)
            .fields
            .iter()
            .any(|f| ty_contains_view(f.ty, types)),
        Ty::Union(uid) => types
            .union_def(uid)
            .arms
            .iter()
            .any(|a| ty_contains_view(Ty::Struct(a.struct_id), types)),
        Ty::FixedArray(fa_id, _) => ty_contains_view(types.fixed_array_def(fa_id).elem, types),
        _ => false,
    }
}

/// Sound interprocedural escape check for `BufRoot::Fresh(target)` (`LLP 0020.014 §3.1(5)`).
fn local_root_escapes(
    func: &Function,
    target: LocalId,
    types: &TypeArena,
    global_roots: &[RootSet],
    roots: &BTreeMap<LocalId, RootSet>,
    mutated: &BTreeSet<LocalId>,
    ret_summaries: &[FnRetSummary],
) -> bool {
    let root = BufRoot::Fresh(target);
    let carries = |rs: &RootSet| rs.unknown || rs.roots.contains(&root);
    #[allow(clippy::too_many_arguments)]
    fn walk_stmts(
        stmts: &[Stmt],
        func: &Function,
        target: LocalId,
        root: BufRoot,
        types: &TypeArena,
        global_roots: &[RootSet],
        roots: &BTreeMap<LocalId, RootSet>,
        mutated: &BTreeSet<LocalId>,
        ret_summaries: &[FnRetSummary],
        carries: &dyn Fn(&RootSet) -> bool,
    ) -> bool {
        for s in stmts {
            match s {
                Stmt::Return { value: Some(v), .. } => {
                    if v.ty.is_buffer() {
                        let rs = expr_buf_roots(v, func, global_roots, roots, mutated, ret_summaries);
                        if carries(&rs) {
                            return true;
                        }
                    }
                    if walk_expr(v, func, types, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::Assign { local, value, .. } => {
                    if *local != target && value.ty.is_buffer() {
                        let rs = expr_buf_roots(value, func, global_roots, roots, mutated, ret_summaries);
                        if rs.roots.contains(&root)
                            && roots.get(local).is_none_or(|drs| drs.unknown)
                        {
                            return true;
                        }
                    }
                    if walk_expr(value, func, types, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::Let { local, init, .. } => {
                    if *local != target && init.ty.is_buffer() && mutated.contains(local) {
                        let rs = expr_buf_roots(init, func, global_roots, roots, mutated, ret_summaries);
                        if rs.roots.contains(&root)
                            && roots.get(local).is_none_or(|drs| drs.unknown)
                        {
                            return true;
                        }
                    }
                    if walk_expr(init, func, types, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::IndexAssign { buf, index, value, .. }
                | Stmt::BinaryWrite { buf, offset: index, value, .. }
                | Stmt::SimdStore { buf, index, value, .. }
                | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                    if walk_expr(buf, func, types, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_expr(index, func, types, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_expr(value, func, types, global_roots, roots, mutated, ret_summaries, carries)
                    {
                        return true;
                    }
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    if walk_expr(cond, func, types, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_stmts(then_body, func, target, root, types, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_stmts(else_body, func, target, root, types, global_roots, roots, mutated, ret_summaries, carries)
                    {
                        return true;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    if walk_expr(cond, func, types, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_stmts(body, func, target, root, types, global_roots, roots, mutated, ret_summaries, carries)
                    {
                        return true;
                    }
                }
                Stmt::ForCounted(cf) => {
                    if walk_expr(&cf.init, func, types, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_expr(&cf.limit, func, types, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_stmts(&cf.body, func, target, root, types, global_roots, roots, mutated, ret_summaries, carries)
                    {
                        return true;
                    }
                }
                Stmt::SwitchUnion { arms, default_body, .. } => {
                    for a in arms {
                        if walk_stmts(&a.body, func, target, root, types, global_roots, roots, mutated, ret_summaries, carries) {
                            return true;
                        }
                    }
                    if walk_stmts(default_body, func, target, root, types, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                    if walk_expr(scrutinee, func, types, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                    for (_, b) in arms {
                        if walk_stmts(b, func, target, root, types, global_roots, roots, mutated, ret_summaries, carries) {
                            return true;
                        }
                    }
                    if walk_stmts(default_body, func, target, root, types, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::ExprStmt { expr, .. } | Stmt::Fail { code: expr, .. } => {
                    if walk_expr(expr, func, types, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::Print { args, .. } => {
                    for a in args {
                        if walk_expr(a, func, types, global_roots, roots, mutated, ret_summaries, carries) {
                            return true;
                        }
                    }
                }
                Stmt::Return { value: None, .. }
                | Stmt::Break { .. }
                | Stmt::Continue { .. }
                | Stmt::Contract { .. } => {}
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn walk_expr(
        e: &Expr,
        func: &Function,
        types: &TypeArena,
        global_roots: &[RootSet],
        roots: &BTreeMap<LocalId, RootSet>,
        mutated: &BTreeSet<LocalId>,
        ret_summaries: &[FnRetSummary],
        carries: &dyn Fn(&RootSet) -> bool,
    ) -> bool {
        match &e.kind {
            ExprKind::StructLit { fields, .. }
            | ExprKind::UnionLit { fields, .. }
            | ExprKind::FixedArrayLit { elems: fields, .. } => {
                for f in fields {
                    if f.ty.is_buffer() {
                        let rs = expr_buf_roots(f, func, global_roots, roots, mutated, ret_summaries);
                        if carries(&rs) {
                            return true;
                        }
                    }
                    if walk_expr(f, func, types, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                false
            }
            ExprKind::FixedArrayRepeat { fill: arg, .. }
            | ExprKind::FixedArrayInit { body: arg, .. } => {
                if arg.ty.is_buffer() {
                    let rs = expr_buf_roots(arg, func, global_roots, roots, mutated, ret_summaries);
                    if carries(&rs) {
                        return true;
                    }
                }
                walk_expr(arg, func, types, global_roots, roots, mutated, ret_summaries, carries)
            }
            ExprKind::ValueArrayPush { arr, value } => {
                if value.ty.is_buffer() {
                    let rs = expr_buf_roots(value, func, global_roots, roots, mutated, ret_summaries);
                    if carries(&rs) {
                        return true;
                    }
                }
                walk_expr(arr, func, types, global_roots, roots, mutated, ret_summaries, carries)
                    || walk_expr(value, func, types, global_roots, roots, mutated, ret_summaries, carries)
            }
            ExprKind::Closure { captures, .. } => captures.iter().any(|c| {
                if c.ty.is_buffer() {
                    let rs = expr_buf_roots(c, func, global_roots, roots, mutated, ret_summaries);
                    if carries(&rs) {
                        return true;
                    }
                }
                walk_expr(c, func, types, global_roots, roots, mutated, ret_summaries, carries)
            }),
            ExprKind::Call { args, .. } | ExprKind::CallParam { args, .. } => {
                let passes_target = args.iter().any(|a| {
                    a.ty.is_buffer()
                        && carries(&expr_buf_roots(
                            a,
                            func,
                            global_roots,
                            roots,
                            mutated,
                            ret_summaries,
                        ))
                });
                if passes_target {
                    if ty_contains_view(e.ty, types) {
                        return true;
                    }
                    if args.iter().any(|a| {
                        matches!(a.ty, Ty::ValueArray(el) if ty_contains_view(el.ty(), types))
                    }) {
                        return true;
                    }
                }
                args.iter()
                    .any(|a| walk_expr(a, func, types, global_roots, roots, mutated, ret_summaries, carries))
            }
            ExprKind::Math { args, .. }
            | ExprKind::FloatBits { args, .. }
            | ExprKind::StrOp { args, .. }
            | ExprKind::SimdOp { args, .. } => args
                .iter()
                .any(|a| walk_expr(a, func, types, global_roots, roots, mutated, ret_summaries, carries)),
            ExprKind::Bin { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::Wrap64Bin { left, right, .. }
            | ExprKind::IndexGet { buf: left, index: right, .. }
            | ExprKind::SlabAtField { slab: left, index: right, .. }
            | ExprKind::SlabRowRev { slab: left, index: right, .. }
            | ExprKind::BinaryRead { buf: left, offset: right, .. }
            | ExprKind::SimdLoad { buf: left, index: right, .. } => {
                walk_expr(left, func, types, global_roots, roots, mutated, ret_summaries, carries)
                    || walk_expr(right, func, types, global_roots, roots, mutated, ret_summaries, carries)
            }
            ExprKind::Un { arg, .. }
            | ExprKind::Bit64Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::FieldGet { base: arg, .. }
            | ExprKind::UnionTag { base: arg, .. }
            | ExprKind::UnionFieldGet { base: arg, .. }
            | ExprKind::LengthGet { buf: arg }
            | ExprKind::OpenSlab { bytes: arg, .. }
            | ExprKind::NewTypedArray { len: arg, .. }
            | ExprKind::NewValueArray { initial_cap: arg, .. }
            | ExprKind::ValueArrayPop { arr: arg }
            | ExprKind::ValueArrayClear { arr: arg }
            | ExprKind::Old(arg)
            | ExprKind::RangedCheck { expr: arg, .. } => {
                walk_expr(arg, func, types, global_roots, roots, mutated, ret_summaries, carries)
            }
            ExprKind::Ternary { cond, then_expr, else_expr }
            | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr, .. }
            | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
            | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
            | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
            | ExprKind::FixedArrayWith { base: cond, index: then_expr, value: else_expr, .. }
            | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. }
            | ExprKind::Quantifier { lo: cond, hi: then_expr, body: else_expr, .. } => {
                walk_expr(cond, func, types, global_roots, roots, mutated, ret_summaries, carries)
                    || walk_expr(then_expr, func, types, global_roots, roots, mutated, ret_summaries, carries)
                    || walk_expr(else_expr, func, types, global_roots, roots, mutated, ret_summaries, carries)
            }
            ExprKind::LitF64(_)
            | ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitI53(_)
            | ExprKind::LitI64(_)
            | ExprKind::LitU64(_)
            | ExprKind::LitBool(_)
            | ExprKind::Local(_)
            | ExprKind::Global(_)
            | ExprKind::BytesLit(_)
            | ExprKind::ConstTable(_)
            | ExprKind::ComptimeTable { .. }
            | ExprKind::FnRef(_)
            | ExprKind::ResultVal => false,
        }
    }

    walk_stmts(
        &func.body,
        func,
        target,
        root,
        types,
        global_roots,
        roots,
        mutated,
        ret_summaries,
        &carries,
    )
}
