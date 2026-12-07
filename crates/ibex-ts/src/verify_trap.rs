//! Exhaustive `no-trap` and `trap-atomic` static verification over `TypedIR`.
//!
//! Split from `verify_summary.rs` to keep every file well under the 1,500-line cap.

use std::collections::BTreeSet;

use crate::ir::*;
use crate::types::{ParamMode, Ty};
use crate::verify_summary::{collect_direct_callees_expr, collect_direct_callees_stmts};
use crate::verify_t1::{ObligationRecord, ObligationStatus};

/// Check `@ibx:require(trap-atomic)`: verify ZERO trap sites are reachable AFTER the first
/// write to any `Out`/`InOut` parameter (guarantees outputs are never left half-written on a trap!).
/// Returns spans of any post-write trap sites found.
pub(crate) fn check_trap_atomic_fn(
    func: &Function,
    fn_may_trap: &[bool],
    fn_writes_any: &[bool],
) -> Vec<(u32, &'static str)> {
    let mut violations = Vec::new();
    let _ = scan_atomic_stmts(
        &func.body,
        func,
        false,
        fn_may_trap,
        fn_writes_any,
        &mut violations,
    );
    violations
}

/// True if `func` has any remaining checked trap site (after Tier 1 discharge) or unproved
/// `call-requires` / `assert` obligation.
pub(crate) fn compute_fn_may_trap(module: &Module, obligations: &[ObligationRecord]) -> Vec<bool> {
    let nf = module.functions.len();
    let mut may_trap = vec![false; nf];
    for (i, f) in module.functions.iter().enumerate() {
        let has_unproved_call_or_assert = obligations.iter().any(|o| {
            o.fn_name == f.name
                && matches!(o.kind, "call-requires" | "assert")
                && o.status != ObligationStatus::Proved
        });
        may_trap[i] = has_unproved_call_or_assert || stmts_have_direct_trap(&f.body);
    }
    let mut deps: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); nf];
    for (i, f) in module.functions.iter().enumerate() {
        collect_direct_callees_stmts(&f.body, &mut deps[i]);
    }
    loop {
        let mut changed = false;
        for i in 0..nf {
            for &c in &deps[i] {
                if may_trap[c] && !may_trap[i] {
                    may_trap[i] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    may_trap
}

fn stmts_have_direct_trap(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if !*unchecked
                    || expr_has_direct_trap(buf)
                    || expr_has_direct_trap(index)
                    || expr_has_direct_trap(value)
                {
                    return true;
                }
            }
            Stmt::BinaryWrite {
                buf,
                offset,
                value,
                unchecked,
                ..
            } => {
                if !*unchecked
                    || expr_has_direct_trap(buf)
                    || expr_has_direct_trap(offset)
                    || expr_has_direct_trap(value)
                {
                    return true;
                }
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                if expr_has_direct_trap(init) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_has_direct_trap(cond)
                    || stmts_have_direct_trap(then_body)
                    || stmts_have_direct_trap(else_body)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_has_direct_trap(cond) || stmts_have_direct_trap(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                let unproved_hoisted = cf.cert.hoisted_bufs.iter().enumerate().any(|(bi, &bref)| {
                    let proved = cf.cert.hoisted_guard_proved.get(bi).copied().unwrap_or(false);
                    if proved {
                        return false;
                    }
                    if cf.step > 0 {
                        let max_off = cf.cert.hoisted_max_off.get(bi).copied().unwrap_or(0);
                        cf.limit_buf != Some(bref) || cf.inclusive || max_off > 0
                    } else {
                        true
                    }
                });
                if unproved_hoisted
                    || expr_has_direct_trap(&cf.init)
                    || expr_has_direct_trap(&cf.limit)
                    || stmts_have_direct_trap(&cf.body)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_have_direct_trap(&a.body))
                    || stmts_have_direct_trap(default_body)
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
                if expr_has_direct_trap(scrutinee)
                    || arms.iter().any(|(_, b)| stmts_have_direct_trap(b))
                    || stmts_have_direct_trap(default_body)
                {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if expr_has_direct_trap(v) {
                    return true;
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
            Stmt::Print { args, .. } => {
                if args.iter().any(expr_has_direct_trap) {
                    return true;
                }
            }
            Stmt::Fail { .. } => return true,
        }
    }
    false
}

fn expr_has_direct_trap(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::OpenSlab { .. }
        | ExprKind::StrSlice { .. }
        | ExprKind::NewTypedArray { .. }
        | ExprKind::NewValueArray { .. }
        | ExprKind::ValueArrayPush { .. }
        | ExprKind::ValueArrayPop { .. } => true,
        ExprKind::ValueArrayClear { arr } => expr_has_direct_trap(arr),
        ExprKind::Clamp {
            val,
            lo,
            hi,
            unchecked,
        } => {
            !*unchecked
                || expr_has_direct_trap(val)
                || expr_has_direct_trap(lo)
                || expr_has_direct_trap(hi)
        }
        ExprKind::Subarray {
            base,
            start,
            end,
            unchecked,
        } => {
            !*unchecked
                || expr_has_direct_trap(base)
                || expr_has_direct_trap(start)
                || expr_has_direct_trap(end)
        }
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        } => !*unchecked || expr_has_direct_trap(buf) || expr_has_direct_trap(index),
        ExprKind::BinaryRead {
            buf,
            offset,
            unchecked,
            ..
        } => !*unchecked || expr_has_direct_trap(buf) || expr_has_direct_trap(offset),
        ExprKind::SlabAtField {
            slab,
            index,
            unchecked,
            range,
            ..
        } => {
            !*unchecked
                || range.is_some()
                || matches!(e.ty, Ty::StrSlice | Ty::BytesView)
                || expr_has_direct_trap(slab)
                || expr_has_direct_trap(index)
        }
        ExprKind::SlabRowRev {
            slab,
            index,
            unchecked,
        } => !*unchecked || expr_has_direct_trap(slab) || expr_has_direct_trap(index),
        ExprKind::I53Bin {
            left,
            right,
            unchecked,
            spec_exact,
            ..
        } => (!*spec_exact && !*unchecked) || expr_has_direct_trap(left) || expr_has_direct_trap(right),
        ExprKind::IntDiv {
            left,
            right,
            unchecked,
            ..
        } => !*unchecked || expr_has_direct_trap(left) || expr_has_direct_trap(right),
        ExprKind::Cast { arg, mode, .. } => {
            matches!(mode, CastMode::Checked { unchecked: false }) || expr_has_direct_trap(arg)
        }
        ExprKind::Math { op: MathOp::Abs, args } if e.ty == Ty::I32 => {
            true || args.iter().any(expr_has_direct_trap)
        }
        ExprKind::Bin { left, right, .. } => {
            expr_has_direct_trap(left) || expr_has_direct_trap(right)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg } => expr_has_direct_trap(arg),
        ExprKind::RangedCheck {
            expr: arg,
            runtime_checked,
            unchecked,
            ..
        } => (*runtime_checked && !*unchecked) || expr_has_direct_trap(arg),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_has_direct_trap(cond)
                || expr_has_direct_trap(then_expr)
                || expr_has_direct_trap(else_expr)
        }
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => args.iter().any(expr_has_direct_trap),
        ExprKind::Old(arg) => expr_has_direct_trap(arg),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_has_direct_trap(lo) || expr_has_direct_trap(hi) || expr_has_direct_trap(body)
        }
        ExprKind::LitBool(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitF64(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::FnRef(_)
        | ExprKind::ResultVal => false,
    }
}

/// Left-to-right intra-expression atomicity check: returns `true` if any trap occurs after
/// `*written` becomes `true` (updating `*written` when a buffer-writing helper is called).
fn scan_expr_atomic(
    e: &Expr,
    written: &mut bool,
    fn_may_trap: &[bool],
    fn_writes_any: &[bool],
) -> bool {
    match &e.kind {
        ExprKind::LitBool(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitF64(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::FnRef(_)
        | ExprKind::ResultVal => false,
        ExprKind::Un { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg) => scan_expr_atomic(arg, written, fn_may_trap, fn_writes_any),
        ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        }
        | ExprKind::ValueArrayPop { arr: arg } => {
            scan_expr_atomic(arg, written, fn_may_trap, fn_writes_any) || *written
        }
        ExprKind::ValueArrayPush { arr, value } => {
            scan_expr_atomic(arr, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(value, written, fn_may_trap, fn_writes_any)
                || *written
        }
        ExprKind::StrSlice { base, start, end } => {
            scan_expr_atomic(base, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(start, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(end, written, fn_may_trap, fn_writes_any)
                || *written
        }
        ExprKind::Clamp {
            val,
            lo,
            hi,
            unchecked,
        } => {
            scan_expr_atomic(val, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(lo, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(hi, written, fn_may_trap, fn_writes_any)
                || (!*unchecked && *written)
        }
        ExprKind::Subarray {
            base,
            start,
            end,
            unchecked,
        } => {
            scan_expr_atomic(base, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(start, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(end, written, fn_may_trap, fn_writes_any)
                || (!*unchecked && *written)
        }
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        } => {
            scan_expr_atomic(buf, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(index, written, fn_may_trap, fn_writes_any)
                || (!*unchecked && *written)
        }
        ExprKind::BinaryRead {
            buf,
            offset,
            unchecked,
            ..
        } => {
            scan_expr_atomic(buf, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(offset, written, fn_may_trap, fn_writes_any)
                || (!*unchecked && *written)
        }
        ExprKind::SlabAtField {
            slab,
            index,
            unchecked,
            range,
            ..
        } => {
            let direct =
                !*unchecked || range.is_some() || matches!(e.ty, Ty::StrSlice | Ty::BytesView);
            scan_expr_atomic(slab, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(index, written, fn_may_trap, fn_writes_any)
                || (direct && *written)
        }
        ExprKind::SlabRowRev {
            slab,
            index,
            unchecked,
        } => {
            scan_expr_atomic(slab, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(index, written, fn_may_trap, fn_writes_any)
                || (!*unchecked && *written)
        }
        ExprKind::Bin { op, left, right } => {
            if scan_expr_atomic(left, written, fn_may_trap, fn_writes_any) {
                return true;
            }
            if matches!(op, BinOp::And | BinOp::Or) {
                let mut rw = *written;
                let bad = scan_expr_atomic(right, &mut rw, fn_may_trap, fn_writes_any);
                *written |= rw;
                bad
            } else {
                scan_expr_atomic(right, written, fn_may_trap, fn_writes_any)
            }
        }
        ExprKind::I53Bin {
            left,
            right,
            unchecked,
            spec_exact,
            ..
        } => {
            scan_expr_atomic(left, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(right, written, fn_may_trap, fn_writes_any)
                || (!*spec_exact && !*unchecked && *written)
        }
        ExprKind::IntDiv {
            left,
            right,
            unchecked,
            ..
        } => {
            scan_expr_atomic(left, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(right, written, fn_may_trap, fn_writes_any)
                || (!*unchecked && *written)
        }
        ExprKind::Cast { arg, mode, .. } => {
            scan_expr_atomic(arg, written, fn_may_trap, fn_writes_any)
                || (matches!(mode, CastMode::Checked { unchecked: false }) && *written)
        }
        ExprKind::RangedCheck {
            expr: arg,
            runtime_checked,
            unchecked,
            ..
        } => {
            scan_expr_atomic(arg, written, fn_may_trap, fn_writes_any)
                || (*runtime_checked && !*unchecked && *written)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            if scan_expr_atomic(cond, written, fn_may_trap, fn_writes_any) {
                return true;
            }
            let mut wt = *written;
            let mut we = *written;
            let bt = scan_expr_atomic(then_expr, &mut wt, fn_may_trap, fn_writes_any);
            let be = scan_expr_atomic(else_expr, &mut we, fn_may_trap, fn_writes_any);
            *written = wt || we;
            bt || be
        }
        ExprKind::Call { callee, args } => {
            for a in args {
                if scan_expr_atomic(a, written, fn_may_trap, fn_writes_any) {
                    return true;
                }
            }
            let ci = callee.0 as usize;
            if *written && fn_may_trap.get(ci).copied().unwrap_or(false) {
                return true;
            }
            if fn_writes_any.get(ci).copied().unwrap_or(false) {
                *written = true;
            }
            false
        }
        ExprKind::Math { op, args } => {
            for a in args {
                if scan_expr_atomic(a, written, fn_may_trap, fn_writes_any) {
                    return true;
                }
            }
            matches!(op, MathOp::Abs) && e.ty == Ty::I32 && *written
        }
        ExprKind::CallParam { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            args.iter()
                .any(|a| scan_expr_atomic(a, written, fn_may_trap, fn_writes_any))
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            scan_expr_atomic(lo, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(hi, written, fn_may_trap, fn_writes_any)
                || scan_expr_atomic(body, written, fn_may_trap, fn_writes_any)
        }
    }
}

fn scan_atomic_stmts(
    stmts: &[Stmt],
    func: &Function,
    mut written_so_far: bool,
    fn_may_trap: &[bool],
    fn_writes_any: &[bool],
    violations: &mut Vec<(u32, &'static str)>,
) -> bool {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                span,
            } => {
                if scan_expr_atomic(buf, &mut written_so_far, fn_may_trap, fn_writes_any)
                    || scan_expr_atomic(index, &mut written_so_far, fn_may_trap, fn_writes_any)
                    || scan_expr_atomic(value, &mut written_so_far, fn_may_trap, fn_writes_any)
                    || (written_so_far && !*unchecked)
                {
                    violations.push((*span, "checked index write after earlier output mutation"));
                }
                if is_param_buf(buf, func) {
                    written_so_far = true;
                }
            }
            Stmt::BinaryWrite {
                buf,
                offset,
                value,
                unchecked,
                span,
                ..
            } => {
                if scan_expr_atomic(buf, &mut written_so_far, fn_may_trap, fn_writes_any)
                    || scan_expr_atomic(offset, &mut written_so_far, fn_may_trap, fn_writes_any)
                    || scan_expr_atomic(value, &mut written_so_far, fn_may_trap, fn_writes_any)
                    || (written_so_far && !*unchecked)
                {
                    violations.push((*span, "checked binary write after earlier output mutation"));
                }
                if is_param_buf(buf, func) {
                    written_so_far = true;
                }
            }
            Stmt::Let { init, span, .. }
            | Stmt::Assign { value: init, span, .. }
            | Stmt::ExprStmt { expr: init, span, .. } => {
                if scan_expr_atomic(init, &mut written_so_far, fn_may_trap, fn_writes_any) {
                    violations.push((*span, "trapping expression after earlier output mutation"));
                }
            }
            Stmt::Print { args, span } => {
                if args
                    .iter()
                    .any(|a| scan_expr_atomic(a, &mut written_so_far, fn_may_trap, fn_writes_any))
                {
                    violations.push((*span, "trapping `print` argument after earlier output mutation"));
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                span,
                ..
            } => {
                if scan_expr_atomic(cond, &mut written_so_far, fn_may_trap, fn_writes_any) {
                    violations.push((*span, "trapping branch condition after output mutation"));
                }
                let wt = scan_atomic_stmts(then_body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                let we = scan_atomic_stmts(else_body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                written_so_far = wt || we;
            }
            Stmt::While { cond, body, span, .. } => {
                let body_writes = stmts_write_param(body, func, fn_writes_any);
                let mut cond_w = written_so_far || body_writes;
                if scan_expr_atomic(cond, &mut cond_w, fn_may_trap, fn_writes_any) {
                    violations.push((*span, "trapping loop condition reachable after output write"));
                }
                let w = scan_atomic_stmts(
                    body,
                    func,
                    cond_w,
                    fn_may_trap,
                    fn_writes_any,
                    violations,
                );
                written_so_far |= w || cond_w;
            }
            Stmt::ForCounted(cf) => {
                let body_writes = stmts_write_param(&cf.body, func, fn_writes_any);
                if scan_expr_atomic(&cf.init, &mut written_so_far, fn_may_trap, fn_writes_any)
                    || scan_expr_atomic(&cf.limit, &mut written_so_far, fn_may_trap, fn_writes_any)
                {
                    violations.push((cf.span, "trapping loop header after output write"));
                }
                let w = scan_atomic_stmts(
                    &cf.body,
                    func,
                    written_so_far || body_writes,
                    fn_may_trap,
                    fn_writes_any,
                    violations,
                );
                written_so_far |= w;
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                let mut any_w = written_so_far;
                for a in arms {
                    any_w |= scan_atomic_stmts(&a.body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                }
                any_w |= scan_atomic_stmts(default_body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                written_so_far = any_w;
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, span } => {
                if scan_expr_atomic(scrutinee, &mut written_so_far, fn_may_trap, fn_writes_any) {
                    violations.push((*span, "trapping switch scrutinee after output write"));
                }
                let mut any_w = written_so_far;
                for (_, b) in arms {
                    any_w |= scan_atomic_stmts(b, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                }
                any_w |= scan_atomic_stmts(default_body, func, written_so_far, fn_may_trap, fn_writes_any, violations);
                written_so_far = any_w;
            }
            Stmt::Return { value: Some(v), span } => {
                if scan_expr_atomic(v, &mut written_so_far, fn_may_trap, fn_writes_any) {
                    violations.push((*span, "trapping return expression after output write"));
                }
                return written_so_far;
            }
            Stmt::Fail { code, span, .. } => {
                let _ = scan_expr_atomic(code, &mut written_so_far, fn_may_trap, fn_writes_any);
                if written_so_far {
                    violations.push((*span, "`fail(...)` trap after output write"));
                }
                return written_so_far;
            }
            Stmt::Return { value: None, .. } => return written_so_far,
            Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::Contract { .. } => {}
        }
    }
    written_so_far
}

fn is_param_buf(e: &Expr, func: &Function) -> bool {
    if let ExprKind::Local(l) = e.kind {
        let d = &func.locals[l.0 as usize];
        d.is_param && d.ty.is_buffer() && d.param_mode != ParamMode::In
    } else {
        false
    }
}

fn expr_calls_writer(e: &Expr, fn_writes_any: &[bool]) -> bool {
    let mut callees = BTreeSet::new();
    collect_direct_callees_expr(e, &mut callees);
    callees
        .into_iter()
        .any(|ci| fn_writes_any.get(ci).copied().unwrap_or(false))
}

fn stmts_write_param(stmts: &[Stmt], func: &Function, fn_writes_any: &[bool]) -> bool {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                if is_param_buf(buf, func)
                    || expr_calls_writer(buf, fn_writes_any)
                    || expr_calls_writer(index, fn_writes_any)
                    || expr_calls_writer(value, fn_writes_any)
                {
                    return true;
                }
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                if is_param_buf(buf, func)
                    || expr_calls_writer(buf, fn_writes_any)
                    || expr_calls_writer(offset, fn_writes_any)
                    || expr_calls_writer(value, fn_writes_any)
                {
                    return true;
                }
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                if expr_calls_writer(init, fn_writes_any) {
                    return true;
                }
            }
            Stmt::Print { args, .. } => {
                if args.iter().any(|a| expr_calls_writer(a, fn_writes_any)) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_calls_writer(cond, fn_writes_any)
                    || stmts_write_param(then_body, func, fn_writes_any)
                    || stmts_write_param(else_body, func, fn_writes_any)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_calls_writer(cond, fn_writes_any)
                    || stmts_write_param(body, func, fn_writes_any)
                {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if expr_calls_writer(&cf.init, fn_writes_any)
                    || expr_calls_writer(&cf.limit, fn_writes_any)
                    || stmts_write_param(&cf.body, func, fn_writes_any)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_write_param(&a.body, func, fn_writes_any))
                    || stmts_write_param(default_body, func, fn_writes_any)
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
                if expr_calls_writer(scrutinee, fn_writes_any)
                    || arms.iter().any(|(_, b)| stmts_write_param(b, func, fn_writes_any))
                    || stmts_write_param(default_body, func, fn_writes_any)
                {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                if expr_calls_writer(v, fn_writes_any) {
                    return true;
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

