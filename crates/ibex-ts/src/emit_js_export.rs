//! Export-wrapper splitting, function-entry hoisted `DataView` analysis & emission,
//! and compact `ForCounted` bound analysis for `emit_js` (`LLP 0020.026`).
//!
//! Mirrors `emit_c.rs`'s export-wrapper / `__ibx_core_<f>` split so internal and recursive
//! calls skip redundant JS domain validation while preserving recursion-depth limits,
//! `entry_exclusivity_pairs`, and `ContractMode::Boundary` `requires(...)` on every entry.
//!
//! @ref LLP 0020.026#3-settled-design-option-a — symmetric JS export-wrapper split & hoisted DataView

use std::fmt::Write as _;

use crate::emit_js::{JsEmitOptions, JsEmitter, js_local_name};
use crate::emit_js_rt::UsedHelpers;
use crate::ir::*;
use crate::types::*;

/// Mirror of `JsEmitter::allow_unchecked` usable before constructing `JsEmitter`.
pub(crate) fn fn_allow_unchecked(func: &Function, opts: &JsEmitOptions) -> bool {
    !opts.force_checked_bounds
        && (!func.unchecked_depends_on_requires
            || opts.contracts == ContractMode::Check
            || (opts.contracts == ContractMode::Boundary
                && (func.exported || func.unchecked_ok_under_boundary)))
}

/// Count leading `Requires` / `Ensures` contract statements (matching `emit_js.rs`).
pub(crate) fn leading_contract_prefix(func: &Function) -> usize {
    let mut n = 0usize;
    while n < func.body.len() {
        match &func.body[n] {
            Stmt::Contract {
                kind: ContractKind::Requires | ContractKind::Ensures,
                ..
            } => n += 1,
            _ => break,
        }
    }
    n
}

/// Mark every `FnId` targeted by at least one internal `ExprKind::Call` anywhere in `module`.
pub(crate) fn compute_internal_call_targets(module: &Module) -> Vec<bool> {
    let mut called = vec![false; module.functions.len()];
    for g in &module.globals {
        mark_calls_expr(&g.init, &mut called);
    }
    for f in &module.functions {
        mark_calls_stmts(&f.body, &mut called);
    }
    called
}

fn mark_calls_stmts(stmts: &[Stmt], called: &mut [bool]) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => mark_calls_expr(init, called),
            Stmt::Assign { value, .. } => mark_calls_expr(value, called),
            Stmt::IndexAssign { buf, index, value, .. } => {
                mark_calls_expr(buf, called);
                mark_calls_expr(index, called);
                mark_calls_expr(value, called);
            }
            Stmt::BinaryWrite { buf, offset, value, .. } => {
                mark_calls_expr(buf, called);
                mark_calls_expr(offset, called);
                mark_calls_expr(value, called);
            }
            Stmt::SimdStore { buf, index, value, .. } => {
                mark_calls_expr(buf, called);
                mark_calls_expr(index, called);
                mark_calls_expr(value, called);
            }
            Stmt::Sha256CompressBlock { state, src, offset, .. } => {
                mark_calls_expr(state, called);
                mark_calls_expr(src, called);
                mark_calls_expr(offset, called);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                mark_calls_expr(cond, called);
                mark_calls_stmts(then_body, called);
                mark_calls_stmts(else_body, called);
            }
            Stmt::While { cond, body, .. } => {
                mark_calls_expr(cond, called);
                mark_calls_stmts(body, called);
            }
            Stmt::ForCounted(cf) => {
                mark_calls_expr(&cf.init, called);
                mark_calls_expr(&cf.limit, called);
                mark_calls_stmts(&cf.body, called);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    mark_calls_stmts(&a.body, called);
                }
                mark_calls_stmts(default_body, called);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                mark_calls_expr(scrutinee, called);
                for (_, body) in arms {
                    mark_calls_stmts(body, called);
                }
                mark_calls_stmts(default_body, called);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    mark_calls_expr(v, called);
                }
            }
            Stmt::ExprStmt { expr, .. } => mark_calls_expr(expr, called),
            Stmt::Print { args, .. } => {
                for a in args {
                    mark_calls_expr(a, called);
                }
            }
            Stmt::Contract { cond, .. } => mark_calls_expr(cond, called),
            Stmt::Fail { code, .. } => mark_calls_expr(code, called),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn mark_calls_expr(e: &Expr, called: &mut [bool]) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if let Some(slot) = called.get_mut(callee.0 as usize) {
                *slot = true;
            }
            for a in args {
                mark_calls_expr(a, called);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. } => {
            mark_calls_expr(left, called);
            mark_calls_expr(right, called);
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
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => mark_calls_expr(arg, called),
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField { slab: buf, index, .. }
        | ExprKind::SlabRowRev { slab: buf, index, .. }
        | ExprKind::SimdLoad { buf, index, .. } => {
            mark_calls_expr(buf, called);
            mark_calls_expr(index, called);
        }
        ExprKind::BinaryRead { buf, offset, .. } => {
            mark_calls_expr(buf, called);
            mark_calls_expr(offset, called);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            mark_calls_expr(arr, called);
            mark_calls_expr(value, called);
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            mark_calls_expr(cond, called);
            mark_calls_expr(then_expr, called);
            mark_calls_expr(else_expr, called);
        }
        ExprKind::FixedArrayWith { base, index, value, .. } => {
            mark_calls_expr(base, called);
            mark_calls_expr(index, called);
            mark_calls_expr(value, called);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            mark_calls_expr(val, called);
            mark_calls_expr(lo, called);
            mark_calls_expr(hi, called);
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray { base, start, end, .. }
        | ExprKind::ParseF64 { buf: base, start, end, .. } => {
            mark_calls_expr(base, called);
            mark_calls_expr(start, called);
            mark_calls_expr(end, called);
        }
        ExprKind::BufFormatWrite { buf, offset, value, .. } => {
            mark_calls_expr(buf, called);
            mark_calls_expr(offset, called);
            mark_calls_expr(value, called);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            mark_calls_expr(lo, called);
            mark_calls_expr(hi, called);
            mark_calls_expr(body, called);
        }
        ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                mark_calls_expr(a, called);
            }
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
        | ExprKind::ResultVal => {}
    }
}

/// Exhaustively mark every `LocalId` written by `Stmt::Assign` or mutated as a `ForCounted` IV.
pub(crate) fn collect_assigned_locals(func: &Function) -> Vec<bool> {
    let mut assigned = vec![false; func.locals.len()];
    mark_assigned_stmts(&func.body, &mut assigned);
    assigned
}

fn mark_assigned_stmts(stmts: &[Stmt], assigned: &mut [bool]) {
    for s in stmts {
        match s {
            Stmt::Assign { local, .. } => {
                if let Some(slot) = assigned.get_mut(local.0 as usize) {
                    *slot = true;
                }
            }
            Stmt::ForCounted(cf) => {
                if let Some(slot) = assigned.get_mut(cf.iv.0 as usize) {
                    *slot = true;
                }
                mark_assigned_stmts(&cf.body, assigned);
            }
            Stmt::If { then_body, else_body, .. } => {
                mark_assigned_stmts(then_body, assigned);
                mark_assigned_stmts(else_body, assigned);
            }
            Stmt::While { body, .. } => mark_assigned_stmts(body, assigned),
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    mark_assigned_stmts(&a.body, assigned);
                }
                mark_assigned_stmts(default_body, assigned);
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                for (_, body) in arms {
                    mark_assigned_stmts(body, assigned);
                }
                mark_assigned_stmts(default_body, assigned);
            }
            Stmt::Let { .. }
            | Stmt::IndexAssign { .. }
            | Stmt::BinaryWrite { .. }
            | Stmt::SimdStore { .. }
            | Stmt::Sha256CompressBlock { .. }
            | Stmt::Return { .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::ExprStmt { .. }
            | Stmt::Print { .. }
            | Stmt::Contract { .. }
            | Stmt::Fail { .. } => {}
        }
    }
}

/// Collect immutable `Uint8Array` / `BytesView` parameters eligible for one function-entry
/// hoisted `DataView` (`>= 1` unchecked `BinaryRead`/`BinaryWrite` in a loop OR `>= 2` straight-line).
pub(crate) fn collect_hoisted_dv_params(
    func: &Function,
    opts: &JsEmitOptions,
    assigned: &[bool],
    req_prefix: usize,
) -> Vec<LocalId> {
    if !fn_allow_unchecked(func, opts) {
        return Vec::new();
    }
    let mut in_loop = vec![0u32; func.locals.len()];
    let mut total = vec![0u32; func.locals.len()];
    count_dv_stmts(&func.body[req_prefix..], false, &mut in_loop, &mut total);
    let mut out = Vec::new();
    for &pid in &func.params {
        let idx = pid.0 as usize;
        if assigned.get(idx).copied().unwrap_or(true) {
            continue;
        }
        let ty = func.locals[idx].ty;
        if !matches!(ty, Ty::TypedArray(TaKind::U8) | Ty::BytesView) {
            continue;
        }
        if in_loop[idx] >= 1 || total[idx] >= 2 {
            out.push(pid);
        }
    }
    out
}

fn count_dv_stmts(stmts: &[Stmt], in_loop: bool, loop_cnt: &mut [u32], tot_cnt: &mut [u32]) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => count_dv_expr(init, in_loop, loop_cnt, tot_cnt),
            Stmt::Assign { value, .. } => count_dv_expr(value, in_loop, loop_cnt, tot_cnt),
            Stmt::IndexAssign { buf, index, value, .. } => {
                count_dv_expr(buf, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(index, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(value, in_loop, loop_cnt, tot_cnt);
            }
            Stmt::BinaryWrite { buf, offset, value, unchecked, .. } => {
                if *unchecked
                    && let ExprKind::Local(l) = buf.kind
                {
                    tot_cnt[l.0 as usize] += 1;
                    if in_loop {
                        loop_cnt[l.0 as usize] += 1;
                    }
                }
                count_dv_expr(buf, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(offset, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(value, in_loop, loop_cnt, tot_cnt);
            }
            Stmt::SimdStore { buf, index, value, .. } => {
                count_dv_expr(buf, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(index, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(value, in_loop, loop_cnt, tot_cnt);
            }
            Stmt::Sha256CompressBlock { state, src, offset, .. } => {
                count_dv_expr(state, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(src, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(offset, in_loop, loop_cnt, tot_cnt);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                count_dv_expr(cond, in_loop, loop_cnt, tot_cnt);
                count_dv_stmts(then_body, in_loop, loop_cnt, tot_cnt);
                count_dv_stmts(else_body, in_loop, loop_cnt, tot_cnt);
            }
            Stmt::While { cond, body, .. } => {
                count_dv_expr(cond, true, loop_cnt, tot_cnt);
                count_dv_stmts(body, true, loop_cnt, tot_cnt);
            }
            Stmt::ForCounted(cf) => {
                count_dv_expr(&cf.init, in_loop, loop_cnt, tot_cnt);
                count_dv_expr(&cf.limit, in_loop, loop_cnt, tot_cnt);
                count_dv_stmts(&cf.body, true, loop_cnt, tot_cnt);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    count_dv_stmts(&a.body, in_loop, loop_cnt, tot_cnt);
                }
                count_dv_stmts(default_body, in_loop, loop_cnt, tot_cnt);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                count_dv_expr(scrutinee, in_loop, loop_cnt, tot_cnt);
                for (_, body) in arms {
                    count_dv_stmts(body, in_loop, loop_cnt, tot_cnt);
                }
                count_dv_stmts(default_body, in_loop, loop_cnt, tot_cnt);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    count_dv_expr(v, in_loop, loop_cnt, tot_cnt);
                }
            }
            Stmt::ExprStmt { expr, .. } => count_dv_expr(expr, in_loop, loop_cnt, tot_cnt),
            Stmt::Print { args, .. } => {
                for a in args {
                    count_dv_expr(a, in_loop, loop_cnt, tot_cnt);
                }
            }
            Stmt::Contract { .. } => {
                // Contracts may be erased or run in old-eval; never count them toward hoisting.
            }
            Stmt::Fail { code, .. } => count_dv_expr(code, in_loop, loop_cnt, tot_cnt),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn count_dv_expr(e: &Expr, in_loop: bool, loop_cnt: &mut [u32], tot_cnt: &mut [u32]) {
    match &e.kind {
        ExprKind::BinaryRead { buf, offset, unchecked, .. } => {
            if *unchecked
                && let ExprKind::Local(l) = buf.kind
            {
                tot_cnt[l.0 as usize] += 1;
                if in_loop {
                    loop_cnt[l.0 as usize] += 1;
                }
            }
            count_dv_expr(buf, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(offset, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::Old(_) => {}
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. } => {
            count_dv_expr(left, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(right, in_loop, loop_cnt, tot_cnt);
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
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            count_dv_expr(arg, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::FixedArrayInit { body, .. } => {
            count_dv_expr(body, true, loop_cnt, tot_cnt);
        }
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField { slab: buf, index, .. }
        | ExprKind::SlabRowRev { slab: buf, index, .. }
        | ExprKind::SimdLoad { buf, index, .. } => {
            count_dv_expr(buf, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(index, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            count_dv_expr(arr, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(value, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            count_dv_expr(cond, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(then_expr, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(else_expr, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::FixedArrayWith { base, index, value, .. } => {
            count_dv_expr(base, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(index, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(value, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            count_dv_expr(val, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(lo, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(hi, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray { base, start, end, .. }
        | ExprKind::ParseF64 { buf: base, start, end, .. } => {
            count_dv_expr(base, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(start, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(end, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::BufFormatWrite { buf, offset, value, .. } => {
            count_dv_expr(buf, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(offset, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(value, in_loop, loop_cnt, tot_cnt);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            count_dv_expr(lo, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(hi, in_loop, loop_cnt, tot_cnt);
            count_dv_expr(body, true, loop_cnt, tot_cnt);
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                count_dv_expr(a, in_loop, loop_cnt, tot_cnt);
            }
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
        | ExprKind::ResultVal => {}
    }
}

/// True when `func` has at least one JS export domain check emitted by `emit_js_export_domain_checks`.
pub(crate) fn fn_has_export_domain_checks(func: &Function, hoisted_dvs: &[LocalId]) -> bool {
    if !func.exported {
        return false;
    }
    func.params.iter().any(|&pid| {
        hoisted_dvs.contains(&pid)
            || matches!(
                func.locals[pid.0 as usize].ty,
                Ty::I32
                    | Ty::U32
                    | Ty::I53
                    | Ty::I64
                    | Ty::U64
                    | Ty::Bool
                    | Ty::TypedArray(_)
                    | Ty::BytesView
                    | Ty::StrSlice
                    | Ty::SlabView(_)
                    | Ty::Struct(_)
            )
    })
}

/// Decide which exported functions split into public wrapper `<f>` + internal core `__ibx_core_<f>`.
pub(crate) fn compute_split_exports(
    module: &Module,
    recursive_fns: &[bool],
    internal_calls: &[bool],
    all_hoisted_dvs: &[Vec<LocalId>],
) -> Vec<bool> {
    module
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| {
            if !f.exported {
                return false;
            }
            if !f.bundle_params.is_empty() {
                return true;
            }
            let is_rec = recursive_fns.get(i).copied().unwrap_or(false);
            let called = internal_calls.get(i).copied().unwrap_or(false);
            is_rec || (called && fn_has_export_domain_checks(f, &all_hoisted_dvs[i]))
        })
        .collect()
}

/// Emit `Uint8Array` runtime guard for hoisted `DataView` parameters at the JS export boundary.
pub(crate) fn emit_js_hoisted_dv_export_guards(
    func: &Function,
    param_names: &[String],
    hoisted_dvs: &[LocalId],
    used: &mut UsedHelpers,
    out: &mut String,
) {
    if !func.exported || hoisted_dvs.is_empty() {
        return;
    }
    for (i, &pid) in func.params.iter().enumerate() {
        if hoisted_dvs.contains(&pid) {
            used.trap = true;
            let var = &param_names[i];
            let pname = &func.locals[pid.0 as usize].name;
            let _ = writeln!(
                out,
                "  if (!({var} instanceof Uint8Array)) __ibxTrap(\"expected Uint8Array for `{pname}`\");"
            );
        }
    }
}

/// Emit the public export wrapper `[export ]function <f>(...)` that performs bundle unpacking
/// (when present) and JS domain/type checks, then tail-calls `__ibx_core_<f>(...[, 0])`.
pub(crate) fn emit_js_export_wrapper(
    module: &Module,
    func: &Function,
    esm_exports: bool,
    is_rec: bool,
    hoisted_dvs: &[LocalId],
    used: &mut UsedHelpers,
    out: &mut String,
) {
    let mut wrapper_body = String::new();
    let (logical_names, flat_vars) = if !func.bundle_params.is_empty() {
        crate::emit_view_bundle::emit_js_single_snapshot_unpack(
            func,
            false,
            "  ",
            &mut wrapper_body,
        )
    } else {
        let names: Vec<String> = func.params.iter().map(|&pid| js_local_name(func, pid)).collect();
        (names.clone(), names)
    };
    let call_vars = emit_js_wrapper_domain_checks(
        module,
        func,
        &flat_vars,
        hoisted_dvs,
        used,
        &mut wrapper_body,
    );
    if esm_exports {
        out.push_str("export ");
    }
    let _ = writeln!(out, "function {}({}) {{", func.name, logical_names.join(", "));
    out.push_str(&wrapper_body);
    let mut args = call_vars;
    if is_rec {
        args.push("0".to_owned());
    }
    if matches!(func.ret_ty, Ty::Void | Ty::Error) {
        let _ = writeln!(out, "  __ibx_core_{}({});", func.name, args.join(", "));
    } else {
        let _ = writeln!(out, "  return __ibx_core_{}({});", func.name, args.join(", "));
    }
    out.push_str("}\n\n");
}

/// Emit JS export domain checks against arbitrary variable names (`flat_vars`), returning the
/// final argument expressions to forward to `__ibx_core_<f>` (non-mutating for `const` bundle vars).
fn emit_js_wrapper_domain_checks(
    module: &Module,
    func: &Function,
    flat_vars: &[String],
    hoisted_dvs: &[LocalId],
    used: &mut UsedHelpers,
    out: &mut String,
) -> Vec<String> {
    let mut call_vars = flat_vars.to_vec();
    for (i, &pid) in func.params.iter().enumerate() {
        let l = &func.locals[pid.0 as usize];
        let var = &flat_vars[i];
        let pname = &l.name;
        if hoisted_dvs.contains(&pid) {
            used.trap = true;
            let _ = writeln!(
                out,
                "  if (!({var} instanceof Uint8Array)) __ibxTrap(\"expected Uint8Array for `{pname}`\");"
            );
        }
        match l.ty {
            Ty::I32 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {var} !== \"number\" || ({var} | 0) !== {var}) __ibxTrap(\"expected exact i32 for `{pname}`\");"
                );
                if let Some((lo, hi)) = l.range {
                    let _ = writeln!(
                        out,
                        "  if ({var} < {lo} || {var} > {hi}) __ibxTrap(\"ranged parameter `{pname}` out of bounds [{lo}, {hi}]\");"
                    );
                }
            }
            Ty::U32 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {var} !== \"number\" || ({var} >>> 0) !== {var}) __ibxTrap(\"expected exact u32 for `{pname}`\");"
                );
                if let Some((lo, hi)) = l.range {
                    let _ = writeln!(
                        out,
                        "  if ({var} < {lo} || {var} > {hi}) __ibxTrap(\"ranged parameter `{pname}` out of bounds [{lo}, {hi}]\");"
                    );
                }
            }
            Ty::I53 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {var} !== \"number\" || !Number.isSafeInteger({var})) __ibxTrap(\"expected exact i53 for `{pname}`\");"
                );
                if let Some((lo, hi)) = l.range {
                    let _ = writeln!(
                        out,
                        "  if ({var} < {lo} || {var} > {hi}) __ibxTrap(\"ranged parameter `{pname}` out of bounds [{lo}, {hi}]\");"
                    );
                }
            }
            Ty::I64 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {var} !== \"bigint\" || {var} < -9223372036854775808n || {var} > 9223372036854775807n) __ibxTrap(\"expected exact i64 for `{pname}`\");"
                );
            }
            Ty::U64 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {var} !== \"bigint\" || {var} < 0n || {var} > 18446744073709551615n) __ibxTrap(\"expected exact u64 for `{pname}`\");"
                );
            }
            Ty::Bool => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {var} !== \"boolean\") __ibxTrap(\"expected boolean for `{pname}`\");"
                );
            }
            Ty::TypedArray(_) | Ty::BytesView | Ty::StrSlice => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if ({var}.length > 2147483647) __ibxTrap(\"buffer length exceeds i32 max\");"
                );
            }
            Ty::SlabView(sid) => {
                let stride = module.types.struct_def(sid).slab_stride.unwrap_or(8);
                used.open_slab = true;
                let sv = format!("__ibx_sv_{i}");
                let _ = writeln!(
                    out,
                    "  const {sv} = ({var} instanceof Uint8Array) ? __ibxOpenSlab({var}, {stride}) : (({var} && {var}._ibxRaw instanceof Uint8Array) ? __ibxOpenSlab({var}._ibxRaw, {stride}) : {var});"
                );
                call_vars[i] = sv;
            }
            Ty::Struct(sid) => {
                used.trap = true;
                let s = module.types.struct_def(sid);
                let _ = writeln!(
                    out,
                    "  if (typeof {var} !== \"object\" || {var} === null) __ibxTrap(\"expected object for `{pname}`\");"
                );
                let mut snap_fields = Vec::with_capacity(s.fields.len());
                for (fi, fld) in s.fields.iter().enumerate() {
                    let fnm = &fld.name;
                    let tmp = format!("__ibx_p_{i}_{fi}");
                    let _ = writeln!(out, "  const {tmp} = {var}.{fnm};");
                    match fld.ty {
                        Ty::I32 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"number\" || ({tmp} | 0) !== {tmp}) __ibxTrap(\"expected exact i32 for `{pname}.{fnm}`\");"
                            );
                        }
                        Ty::U32 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"number\" || ({tmp} >>> 0) !== {tmp}) __ibxTrap(\"expected exact u32 for `{pname}.{fnm}`\");"
                            );
                        }
                        Ty::I53 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"number\" || !Number.isSafeInteger({tmp})) __ibxTrap(\"expected exact i53 for `{pname}.{fnm}`\");"
                            );
                        }
                        Ty::I64 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"bigint\" || {tmp} < -9223372036854775808n || {tmp} > 9223372036854775807n) __ibxTrap(\"expected exact i64 for `{pname}.{fnm}`\");"
                            );
                        }
                        Ty::U64 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"bigint\" || {tmp} < 0n || {tmp} > 18446744073709551615n) __ibxTrap(\"expected exact u64 for `{pname}.{fnm}`\");"
                            );
                        }
                        Ty::F64 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"number\") __ibxTrap(\"expected number for `{pname}.{fnm}`\");"
                            );
                        }
                        Ty::Bool => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"boolean\") __ibxTrap(\"expected boolean for `{pname}.{fnm}`\");"
                            );
                        }
                        _ => {}
                    }
                    if let Some((lo, hi)) = fld.range {
                        let _ = writeln!(
                            out,
                            "  if ({tmp} < {lo} || {tmp} > {hi}) __ibxTrap(\"ranged field `{pname}.{fnm}` out of bounds [{lo}, {hi}]\");"
                        );
                    }
                    snap_fields.push(format!("{fnm}: {tmp}"));
                }
                let st = format!("__ibx_st_{i}");
                let _ = writeln!(out, "  const {st} = {{ {} }};", snap_fields.join(", "));
                call_vars[i] = st;
            }
            _ => {}
        }
    }
    call_vars
}

/// Emit a direct hoisted `DataView.get*` call for a certified unchecked `BinaryRead`.
pub(crate) fn emit_hoisted_dv_read(
    e: &mut JsEmitter<'_>,
    kind: BinaryKind,
    dv_var: &str,
    offset: &Expr,
) {
    let (method, le) = match kind {
        BinaryKind::U16 => ("getUint16", "true"),
        BinaryKind::I16 => ("getInt16", "true"),
        BinaryKind::I32 => ("getInt32", "true"),
        BinaryKind::U32 => ("getUint32", "true"),
        BinaryKind::F32 => ("getFloat32", "true"),
        BinaryKind::F64 => ("getFloat64", "true"),
        BinaryKind::I64 => ("getBigInt64", "true"),
        BinaryKind::U64 => ("getBigUint64", "true"),
        BinaryKind::U16BE => ("getUint16", "false"),
        BinaryKind::I16BE => ("getInt16", "false"),
        BinaryKind::I32BE => ("getInt32", "false"),
        BinaryKind::U32BE => ("getUint32", "false"),
        BinaryKind::F32BE => ("getFloat32", "false"),
        BinaryKind::F64BE => ("getFloat64", "false"),
        BinaryKind::I64BE => ("getBigInt64", "false"),
        BinaryKind::U64BE => ("getBigUint64", "false"),
    };
    let _ = write!(e.out, "{dv_var}.{method}(");
    e.emit_expr(offset);
    let _ = write!(e.out, ", {le})");
}

fn is_simple_atomic_expr(expr: &Expr) -> bool {
    matches!(
        expr.kind,
        ExprKind::Local(_)
            | ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitI53(_)
            | ExprKind::LitF64(_)
    )
}

/// Emit a direct hoisted `DataView.set*` statement for a certified unchecked `BinaryWrite`,
/// unconditionally preserving canonical `+qNaN` bit patterns for `F32`/`F64` (both LE and BE).
pub(crate) fn emit_hoisted_dv_write(
    e: &mut JsEmitter<'_>,
    kind: BinaryKind,
    dv_var: &str,
    offset: &Expr,
    value: &Expr,
) {
    e.write_indent();
    match kind {
        BinaryKind::F32 | BinaryKind::F32BE | BinaryKind::F64 | BinaryKind::F64BE => {
            let le = matches!(kind, BinaryKind::F32 | BinaryKind::F64);
            let le_s = if le { "true" } else { "false" };
            let is_f64 = matches!(kind, BinaryKind::F64 | BinaryKind::F64BE);
            let simple_off = is_simple_atomic_expr(offset);
            let simple_val = is_simple_atomic_expr(value);
            if simple_off && simple_val {
                let mut o_str = String::new();
                let mut v_str = String::new();
                std::mem::swap(&mut o_str, e.out);
                e.emit_expr(offset);
                std::mem::swap(&mut o_str, e.out);
                std::mem::swap(&mut v_str, e.out);
                e.emit_expr(value);
                std::mem::swap(&mut v_str, e.out);
                emit_canon_float_dv_set(e.out, dv_var, &o_str, &v_str, is_f64, le_s);
                e.out.push('\n');
            } else {
                e.out.push_str("{ const __bo = ");
                e.emit_expr(offset);
                e.out.push_str(", __bv = ");
                e.emit_expr(value);
                e.out.push_str("; ");
                emit_canon_float_dv_set(e.out, dv_var, "__bo", "__bv", is_f64, le_s);
                e.out.push_str(" }\n");
            }
        }
        _ => {
            let (method, le) = match kind {
                BinaryKind::U16 => ("setUint16", "true"),
                BinaryKind::I16 => ("setInt16", "true"),
                BinaryKind::I32 => ("setInt32", "true"),
                BinaryKind::U32 => ("setUint32", "true"),
                BinaryKind::I64 => ("setBigInt64", "true"),
                BinaryKind::U64 => ("setBigUint64", "true"),
                BinaryKind::U16BE => ("setUint16", "false"),
                BinaryKind::I16BE => ("setInt16", "false"),
                BinaryKind::I32BE => ("setInt32", "false"),
                BinaryKind::U32BE => ("setUint32", "false"),
                BinaryKind::I64BE => ("setBigInt64", "false"),
                BinaryKind::U64BE => ("setBigUint64", "false"),
                BinaryKind::F32 | BinaryKind::F32BE | BinaryKind::F64 | BinaryKind::F64BE => {
                    unreachable!()
                }
            };
            let _ = write!(e.out, "{dv_var}.{method}(");
            e.emit_expr(offset);
            e.out.push_str(", ");
            e.emit_expr(value);
            let _ = writeln!(e.out, ", {le});");
        }
    }
}

fn emit_canon_float_dv_set(
    out: &mut String,
    dv_var: &str,
    off: &str,
    val: &str,
    is_f64: bool,
    le_s: &str,
) {
    if is_f64 {
        if le_s == "true" {
            let _ = write!(
                out,
                "if ({val} === {val}) {dv_var}.setFloat64({off}, {val}, true); else {{ {dv_var}.setUint32({off}, 0, true); {dv_var}.setUint32({off} + 4, 2146959360, true); }}"
            );
        } else {
            let _ = write!(
                out,
                "if ({val} === {val}) {dv_var}.setFloat64({off}, {val}, false); else {{ {dv_var}.setUint32({off}, 2146959360, false); {dv_var}.setUint32({off} + 4, 0, false); }}"
            );
        }
    } else {
        let _ = write!(
            out,
            "if ({val} === {val}) {dv_var}.setFloat32({off}, {val}, {le_s}); else {dv_var}.setUint32({off}, 2143289344, {le_s});"
        );
    }
}

/// If `expr` is an integer literal or an unmodified local/param (`!= iv`), return its direct
/// JS text so `ForCounted` can omit the redundant `const __init_N` / `const __lim_N` temp.
pub(crate) fn simple_for_bound_str(
    func: &Function,
    expr: &Expr,
    iv: LocalId,
    assigned: &[bool],
) -> Option<String> {
    match expr.kind {
        ExprKind::LitI32(v) => Some(v.to_string()),
        ExprKind::LitU32(v) => Some(v.to_string()),
        ExprKind::LitI53(v) => Some(v.to_string()),
        ExprKind::Local(l) if l != iv && !assigned.get(l.0 as usize).copied().unwrap_or(true) => {
            Some(js_local_name(func, l))
        }
        _ => None,
    }
}
