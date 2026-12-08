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
use crate::types::FnId;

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
            if local_root_escapes(f, *local, &global_roots, &roots, &mutated, &ret_summaries) {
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

/// Sound interprocedural escape check for `BufRoot::Fresh(target)` (`LLP 0020.014 §3.1(5)`).
fn local_root_escapes(
    func: &Function,
    target: LocalId,
    global_roots: &[RootSet],
    roots: &BTreeMap<LocalId, RootSet>,
    mutated: &BTreeSet<LocalId>,
    ret_summaries: &[FnRetSummary],
) -> bool {
    let root = BufRoot::Fresh(target);
    let carries = |rs: &RootSet| rs.unknown || rs.roots.contains(&root);
    fn walk_stmts(
        stmts: &[Stmt],
        func: &Function,
        target: LocalId,
        root: BufRoot,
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
                    if walk_expr(v, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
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
                    if walk_expr(value, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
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
                    if walk_expr(init, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::IndexAssign { buf, index, value, .. }
                | Stmt::BinaryWrite { buf, offset: index, value, .. }
                | Stmt::SimdStore { buf, index, value, .. } => {
                    if walk_expr(buf, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_expr(index, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_expr(value, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                    {
                        return true;
                    }
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    if walk_expr(cond, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_stmts(then_body, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_stmts(else_body, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                    {
                        return true;
                    }
                }
                Stmt::While { cond, body, .. } => {
                    if walk_expr(cond, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_stmts(body, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                    {
                        return true;
                    }
                }
                Stmt::ForCounted(cf) => {
                    if walk_expr(&cf.init, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_expr(&cf.limit, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                        || walk_stmts(&cf.body, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                    {
                        return true;
                    }
                }
                Stmt::SwitchUnion { arms, default_body, .. } => {
                    for a in arms {
                        if walk_stmts(&a.body, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
                            return true;
                        }
                    }
                    if walk_stmts(default_body, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                    if walk_expr(scrutinee, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                    for (_, b) in arms {
                        if walk_stmts(b, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
                            return true;
                        }
                    }
                    if walk_stmts(default_body, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::ExprStmt { expr, .. } | Stmt::Fail { code: expr, .. } => {
                    if walk_expr(expr, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                Stmt::Print { args, .. } => {
                    for a in args {
                        if walk_expr(a, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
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
        target: LocalId,
        root: BufRoot,
        global_roots: &[RootSet],
        roots: &BTreeMap<LocalId, RootSet>,
        mutated: &BTreeSet<LocalId>,
        ret_summaries: &[FnRetSummary],
        carries: &dyn Fn(&RootSet) -> bool,
    ) -> bool {
        match &e.kind {
            ExprKind::StructLit { fields, .. } | ExprKind::UnionLit { fields, .. } => {
                for f in fields {
                    if f.ty.is_buffer() {
                        let rs = expr_buf_roots(f, func, global_roots, roots, mutated, ret_summaries);
                        if carries(&rs) {
                            return true;
                        }
                    }
                    if walk_expr(f, func, target, root, global_roots, roots, mutated, ret_summaries, carries) {
                        return true;
                    }
                }
                false
            }
            ExprKind::ValueArrayPush { arr, value } => {
                if value.ty.is_buffer() {
                    let rs = expr_buf_roots(value, func, global_roots, roots, mutated, ret_summaries);
                    if carries(&rs) {
                        return true;
                    }
                }
                walk_expr(arr, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                    || walk_expr(value, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
            }
            ExprKind::Closure { captures, .. } => captures.iter().any(|c| {
                if c.ty.is_buffer() {
                    let rs = expr_buf_roots(c, func, global_roots, roots, mutated, ret_summaries);
                    if carries(&rs) {
                        return true;
                    }
                }
                walk_expr(c, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
            }),
            ExprKind::Call { args, .. }
            | ExprKind::CallParam { args, .. }
            | ExprKind::Math { args, .. }
            | ExprKind::FloatBits { args, .. }
            | ExprKind::StrOp { args, .. }
            | ExprKind::FixedArrayLit { elems: args, .. } => args
                .iter()
                .any(|a| walk_expr(a, func, target, root, global_roots, roots, mutated, ret_summaries, carries)),
            ExprKind::Bin { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::Wrap64Bin { left, right, .. }
            | ExprKind::IndexGet { buf: left, index: right, .. }
            | ExprKind::SlabAtField { slab: left, index: right, .. }
            | ExprKind::SlabRowRev { slab: left, index: right, .. }
            | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
                walk_expr(left, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                    || walk_expr(right, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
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
            | ExprKind::FixedArrayRepeat { fill: arg, .. }
            | ExprKind::FixedArrayInit { body: arg, .. }
            | ExprKind::Old(arg)
            | ExprKind::RangedCheck { expr: arg, .. } => {
                walk_expr(arg, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
            }
            ExprKind::Ternary { cond, then_expr, else_expr }
            | ExprKind::StrSlice { base: cond, start: then_expr, end: else_expr }
            | ExprKind::Subarray { base: cond, start: then_expr, end: else_expr, .. }
            | ExprKind::BufFormatWrite { buf: cond, offset: then_expr, value: else_expr, .. }
            | ExprKind::ParseF64 { buf: cond, start: then_expr, end: else_expr, .. }
            | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. }
            | ExprKind::Quantifier { lo: cond, hi: then_expr, body: else_expr, .. } => {
                walk_expr(cond, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                    || walk_expr(then_expr, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
                    || walk_expr(else_expr, func, target, root, global_roots, roots, mutated, ret_summaries, carries)
            }
            _ => false,
        }
    }

    walk_stmts(
        &func.body,
        func,
        target,
        root,
        global_roots,
        roots,
        mutated,
        ret_summaries,
        &carries,
    )
}
