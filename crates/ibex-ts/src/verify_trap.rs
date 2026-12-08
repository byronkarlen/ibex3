//! Exhaustive `no-trap` and `trap-atomic` static verification over `TypedIR`.
//!
//! Split from `verify_summary.rs` to keep every file well under the 1,500-line cap.

use std::collections::{BTreeMap, BTreeSet};

use crate::certify_alias::BufRoot;
use crate::diag::DiagBag;
use crate::ir::*;
use crate::types::{ParamMode, Ty};
use crate::verify_summary::collect_direct_callees_stmts;
use crate::verify_t1::{ObligationRecord, ObligationStatus};

struct AtomicCtx<'a> {
    module: &'a Module,
    func: &'a Function,
    fn_roots: &'a BTreeMap<LocalId, BufRoot>,
    fn_may_trap: &'a [bool],
    fn_wrote_global: &'a [bool],
    fn_violates_atomic: &'a [bool],
    unproved_export_alias_spans: &'a BTreeSet<u32>,
    unproved_contract_locs: &'a BTreeSet<(u32, u32)>,
    unproved_call_req_locs: &'a BTreeSet<(u32, u32)>,
    has_unproved_ensures: bool,
    diags: &'a DiagBag,
}

struct UnprovedFnObligations {
    contract_locs: BTreeSet<(u32, u32)>,
    call_req_locs: BTreeSet<(u32, u32)>,
    has_ensures: bool,
}

fn collect_unproved_fn_obligations(
    fn_name: &str,
    obligations: &[ObligationRecord],
) -> UnprovedFnObligations {
    let mut contract_locs = BTreeSet::new();
    let mut call_req_locs = BTreeSet::new();
    let mut has_ensures = false;
    for o in obligations {
        if o.fn_name != fn_name || o.status == ObligationStatus::Proved {
            continue;
        }
        match o.kind {
            "assert" | "invariant" | "decreases" => {
                contract_locs.insert((o.line, o.col));
            }
            "call-requires" => {
                call_req_locs.insert((o.line, o.col));
            }
            "ensures" => {
                has_ensures = true;
            }
            _ => {}
        }
    }
    UnprovedFnObligations {
        contract_locs,
        call_req_locs,
        has_ensures,
    }
}

/// Bottom-up fixed point computing which functions violate `trap-atomic` (either directly or by
/// calling a helper that mutates outputs and may trap before returning).
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_fn_violates_trap_atomic(
    module: &Module,
    fn_roots: &[BTreeMap<LocalId, BufRoot>],
    fn_may_trap: &[bool],
    fn_wrote_global: &[bool],
    unproved_export_alias_spans: &[BTreeSet<u32>],
    obligations: &[ObligationRecord],
    diags: &DiagBag,
) -> Vec<bool> {
    let nf = module.functions.len();
    let unproved_by_fn: Vec<UnprovedFnObligations> = module
        .functions
        .iter()
        .map(|f| collect_unproved_fn_obligations(&f.name, obligations))
        .collect();
    let mut violates = vec![false; nf];
    loop {
        let mut changed = false;
        for (i, func) in module.functions.iter().enumerate() {
            if violates[i] {
                continue;
            }
            let u = &unproved_by_fn[i];
            let ctx = AtomicCtx {
                module,
                func,
                fn_roots: &fn_roots[i],
                fn_may_trap,
                fn_wrote_global,
                fn_violates_atomic: &violates,
                unproved_export_alias_spans: &unproved_export_alias_spans[i],
                unproved_contract_locs: &u.contract_locs,
                unproved_call_req_locs: &u.call_req_locs,
                has_unproved_ensures: u.has_ensures,
                diags,
            };
            let mut v = Vec::new();
            let wrote_exit = scan_atomic_stmts(&func.body, &ctx, false, &mut v);
            if wrote_exit && u.has_ensures {
                v.push((func.span, "unproved `ensures` postcondition after output write"));
            }
            if !v.is_empty() {
                violates[i] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    violates
}

/// Check `@ibx:require(trap-atomic)`: verify ZERO trap sites are reachable AFTER the first
/// write to any `Out`/`InOut` parameter (guarantees outputs are never left half-written on a trap!).
/// Returns spans of any post-write trap sites found.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_trap_atomic_fn(
    module: &Module,
    func: &Function,
    fn_roots: &BTreeMap<LocalId, BufRoot>,
    fn_may_trap: &[bool],
    fn_wrote_global: &[bool],
    fn_violates_atomic: &[bool],
    unproved_export_alias_spans: &BTreeSet<u32>,
    obligations: &[ObligationRecord],
    diags: &DiagBag,
) -> Vec<(u32, &'static str)> {
    let u = collect_unproved_fn_obligations(&func.name, obligations);
    let ctx = AtomicCtx {
        module,
        func,
        fn_roots,
        fn_may_trap,
        fn_wrote_global,
        fn_violates_atomic,
        unproved_export_alias_spans,
        unproved_contract_locs: &u.contract_locs,
        unproved_call_req_locs: &u.call_req_locs,
        has_unproved_ensures: u.has_ensures,
        diags,
    };
    let mut violations = Vec::new();
    let wrote_exit = scan_atomic_stmts(&func.body, &ctx, false, &mut violations);
    if wrote_exit && u.has_ensures {
        violations.push((func.span, "unproved `ensures` postcondition after output write"));
    }
    violations
}

/// True if `func` has any remaining checked trap site (after Tier 1 discharge), unproved
/// contract/call-requires/export-alias check, or belongs to a recursive cycle (`IBX_TRAP_STACK`).
pub(crate) fn compute_fn_may_trap(
    module: &Module,
    obligations: &[ObligationRecord],
    recursive_fns: &[bool],
    unproved_export_alias_spans: &[BTreeSet<u32>],
) -> Vec<bool> {
    let nf = module.functions.len();
    let mut may_trap = vec![false; nf];
    for (i, f) in module.functions.iter().enumerate() {
        let has_unproved_contract = obligations.iter().any(|o| {
            o.fn_name == f.name
                && matches!(
                    o.kind,
                    "call-requires" | "assert" | "invariant" | "ensures" | "decreases"
                )
                && o.status != ObligationStatus::Proved
        });
        let has_unproved_export_alias = unproved_export_alias_spans
            .get(i)
            .is_some_and(|s| !s.is_empty());
        let divisors = crate::check_struct_view::collect_buf_divisor_facts(&f.body);
        may_trap[i] = recursive_fns.get(i).copied().unwrap_or(false)
            || has_unproved_contract
            || has_unproved_export_alias
            || stmts_have_direct_trap(&f.body, &divisors);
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

fn stmts_have_direct_trap(stmts: &[Stmt], divisors: &BTreeMap<BufRef, Vec<u32>>) -> bool {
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
            Stmt::BinaryWrite { buf, offset, value, unchecked, .. }
            | Stmt::SimdStore { buf, index: offset, value, unchecked, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: value, offset, unchecked, .. } => {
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
                if crate::check_struct_view::is_proved_sv_stride_guard(cond, then_body, else_body, divisors) {
                    continue;
                }
                if expr_has_direct_trap(cond)
                    || stmts_have_direct_trap(then_body, divisors)
                    || stmts_have_direct_trap(else_body, divisors)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_has_direct_trap(cond) || stmts_have_direct_trap(body, divisors) {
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
                    || stmts_have_direct_trap(&cf.body, divisors)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_have_direct_trap(&a.body, divisors))
                    || stmts_have_direct_trap(default_body, divisors)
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
                    || arms.iter().any(|(_, b)| stmts_have_direct_trap(b, divisors))
                    || stmts_have_direct_trap(default_body, divisors)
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
        | ExprKind::NewValueArray { .. }
        | ExprKind::ValueArrayPush { .. }
        | ExprKind::ValueArrayPop { .. } => true,
        ExprKind::StrSlice {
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
        ExprKind::NewTypedArray { len, stack_promoted, .. } => {
            !*stack_promoted || expr_has_direct_trap(len)
        }
        ExprKind::FixedArrayLit { elems, .. } => elems.iter().any(expr_has_direct_trap),
        ExprKind::FixedArrayRepeat { fill, .. } => expr_has_direct_trap(fill),
        ExprKind::FixedArrayInit { body, .. } => expr_has_direct_trap(body),
        ExprKind::FixedArrayWith {
            base,
            index,
            value,
            unchecked,
            ..
        } => {
            !*unchecked
                || expr_has_direct_trap(base)
                || expr_has_direct_trap(index)
                || expr_has_direct_trap(value)
        }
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
        ExprKind::BinaryRead { buf, offset, unchecked, .. }
        | ExprKind::SimdLoad { buf, index: offset, unchecked, .. } => {
            !*unchecked || expr_has_direct_trap(buf) || expr_has_direct_trap(offset)
        }
        ExprKind::ParseF64 {
            buf,
            start,
            end,
            unchecked,
        } => {
            !*unchecked
                || expr_has_direct_trap(buf)
                || expr_has_direct_trap(start)
                || expr_has_direct_trap(end)
        }
        ExprKind::BufFormatWrite {
            buf,
            offset,
            value,
            unchecked,
            ..
        } => {
            !*unchecked
                || expr_has_direct_trap(buf)
                || expr_has_direct_trap(offset)
                || expr_has_direct_trap(value)
        }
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
        ExprKind::Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. } => {
            expr_has_direct_trap(left) || expr_has_direct_trap(right)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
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
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. } => args.iter().any(expr_has_direct_trap),
        ExprKind::Old(arg) => expr_has_direct_trap(arg),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            expr_has_direct_trap(lo) || expr_has_direct_trap(hi) || expr_has_direct_trap(body)
        }
        ExprKind::LitBool(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitF64(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::FnRef(_) | ExprKind::Closure { .. }
        | ExprKind::ResultVal => false,
    }
}

/// Left-to-right intra-expression atomicity check: returns `true` if any trap occurs after
/// `*written` becomes `true` (updating `*written` when a buffer-writing helper or `ValueArray`
/// mutator executes), or if a callee itself violates `trap-atomic`.
fn scan_expr_atomic(e: &Expr, ctx: &AtomicCtx<'_>, written: &mut bool) -> bool {
    match &e.kind {
        ExprKind::LitBool(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitF64(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::FnRef(_) | ExprKind::Closure { .. }
        | ExprKind::ResultVal => false,
        ExprKind::Un { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::Old(arg) => scan_expr_atomic(arg, ctx, written),
        ExprKind::ValueArrayClear { arr } => {
            if scan_expr_atomic(arr, ctx, written) {
                return true;
            }
            if is_param_buf(arr, ctx.func, ctx.fn_roots) {
                *written = true;
            }
            false
        }
        ExprKind::ValueArrayPop { arr } => {
            if scan_expr_atomic(arr, ctx, written) || *written {
                return true;
            }
            if is_param_buf(arr, ctx.func, ctx.fn_roots) {
                *written = true;
            }
            false
        }
        ExprKind::ValueArrayPush { arr, value } => {
            if scan_expr_atomic(arr, ctx, written)
                || scan_expr_atomic(value, ctx, written)
                || *written
            {
                return true;
            }
            if is_param_buf(arr, ctx.func, ctx.fn_roots) {
                *written = true;
            }
            false
        }
        ExprKind::NewTypedArray { len: arg, stack_promoted, .. } => {
            scan_expr_atomic(arg, ctx, written) || (!*stack_promoted && *written)
        }
        ExprKind::FixedArrayLit { elems, .. } => {
            elems.iter().any(|a| scan_expr_atomic(a, ctx, written))
        }
        ExprKind::FixedArrayRepeat { fill, .. } => scan_expr_atomic(fill, ctx, written),
        ExprKind::FixedArrayInit { body, .. } => scan_expr_atomic(body, ctx, written),
        ExprKind::FixedArrayWith {
            base,
            index,
            value,
            unchecked,
            ..
        } => {
            scan_expr_atomic(base, ctx, written)
                || scan_expr_atomic(index, ctx, written)
                || scan_expr_atomic(value, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        } => scan_expr_atomic(arg, ctx, written) || *written,
        ExprKind::StrSlice {
            base,
            start,
            end,
            unchecked,
        } => {
            scan_expr_atomic(base, ctx, written)
                || scan_expr_atomic(start, ctx, written)
                || scan_expr_atomic(end, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::Clamp {
            val,
            lo,
            hi,
            unchecked,
        } => {
            scan_expr_atomic(val, ctx, written)
                || scan_expr_atomic(lo, ctx, written)
                || scan_expr_atomic(hi, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::Subarray {
            base,
            start,
            end,
            unchecked,
        } => {
            scan_expr_atomic(base, ctx, written)
                || scan_expr_atomic(start, ctx, written)
                || scan_expr_atomic(end, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        } => {
            scan_expr_atomic(buf, ctx, written)
                || scan_expr_atomic(index, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::BinaryRead { buf, offset, unchecked, .. }
        | ExprKind::SimdLoad { buf, index: offset, unchecked, .. } => {
            scan_expr_atomic(buf, ctx, written)
                || scan_expr_atomic(offset, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::ParseF64 {
            buf,
            start,
            end,
            unchecked,
        } => {
            scan_expr_atomic(buf, ctx, written)
                || scan_expr_atomic(start, ctx, written)
                || scan_expr_atomic(end, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::BufFormatWrite {
            buf,
            offset,
            value,
            unchecked,
            ..
        } => {
            if scan_expr_atomic(buf, ctx, written)
                || scan_expr_atomic(offset, ctx, written)
                || scan_expr_atomic(value, ctx, written)
                || (!*unchecked && *written)
            {
                return true;
            }
            if is_param_buf(buf, ctx.func, ctx.fn_roots) {
                *written = true;
            }
            false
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
            scan_expr_atomic(slab, ctx, written)
                || scan_expr_atomic(index, ctx, written)
                || (direct && *written)
        }
        ExprKind::SlabRowRev {
            slab,
            index,
            unchecked,
        } => {
            scan_expr_atomic(slab, ctx, written)
                || scan_expr_atomic(index, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::Bin { op, left, right } => {
            if scan_expr_atomic(left, ctx, written) {
                return true;
            }
            if matches!(op, BinOp::And | BinOp::Or) {
                let mut rw = *written;
                let bad = scan_expr_atomic(right, ctx, &mut rw);
                *written |= rw;
                bad
            } else {
                scan_expr_atomic(right, ctx, written)
            }
        }
        ExprKind::I53Bin {
            left,
            right,
            unchecked,
            spec_exact,
            ..
        } => {
            scan_expr_atomic(left, ctx, written)
                || scan_expr_atomic(right, ctx, written)
                || (!*spec_exact && !*unchecked && *written)
        }
        ExprKind::IntDiv {
            left,
            right,
            unchecked,
            ..
        } => {
            scan_expr_atomic(left, ctx, written)
                || scan_expr_atomic(right, ctx, written)
                || (!*unchecked && *written)
        }
        ExprKind::Cast { arg, mode, .. } => {
            scan_expr_atomic(arg, ctx, written)
                || (matches!(mode, CastMode::Checked { unchecked: false }) && *written)
        }
        ExprKind::RangedCheck {
            expr: arg,
            runtime_checked,
            unchecked,
            ..
        } => {
            scan_expr_atomic(arg, ctx, written)
                || (*runtime_checked && !*unchecked && *written)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            if scan_expr_atomic(cond, ctx, written) {
                return true;
            }
            let mut wt = *written;
            let mut we = *written;
            let bt = scan_expr_atomic(then_expr, ctx, &mut wt);
            let be = scan_expr_atomic(else_expr, ctx, &mut we);
            *written = wt || we;
            bt || be
        }
        ExprKind::Call { callee, args } => {
            for a in args {
                if scan_expr_atomic(a, ctx, written) {
                    return true;
                }
            }
            let ci = callee.0 as usize;
            let writes_ext = call_writes_external(
                ctx.module,
                ci,
                args,
                ctx.func,
                ctx.fn_roots,
                ctx.fn_wrote_global,
            );
            if writes_ext && ctx.fn_violates_atomic.get(ci).copied().unwrap_or(false) {
                return true;
            }
            let call_loc = ctx.diags.line_col(e.span);
            if *written
                && (ctx.fn_may_trap.get(ci).copied().unwrap_or(false)
                    || ctx.unproved_call_req_locs.contains(&call_loc)
                    || ctx.unproved_export_alias_spans.contains(&e.span))
            {
                return true;
            }
            if writes_ext {
                *written = true;
            }
            false
        }
        ExprKind::Math { op, args } => {
            for a in args {
                if scan_expr_atomic(a, ctx, written) {
                    return true;
                }
            }
            matches!(op, MathOp::Abs) && e.ty == Ty::I32 && *written
        }
        ExprKind::Wrap64Bin { left, right, .. } => {
            scan_expr_atomic(left, ctx, written) || scan_expr_atomic(right, ctx, written)
        }
        ExprKind::Bit64Un { arg, .. } => scan_expr_atomic(arg, ctx, written),
        ExprKind::CallParam { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. } => {
            args.iter().any(|a| scan_expr_atomic(a, ctx, written))
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            scan_expr_atomic(lo, ctx, written)
                || scan_expr_atomic(hi, ctx, written)
                || scan_expr_atomic(body, ctx, written)
        }
    }
}

fn for_has_unproved_hoisted_guard(cf: &CountedFor) -> bool {
    cf.cert.hoisted_bufs.iter().enumerate().any(|(bi, &bref)| {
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
    })
}

fn scan_atomic_stmts(
    stmts: &[Stmt],
    ctx: &AtomicCtx<'_>,
    mut written_so_far: bool,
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
                if scan_expr_atomic(buf, ctx, &mut written_so_far)
                    || scan_expr_atomic(index, ctx, &mut written_so_far)
                    || scan_expr_atomic(value, ctx, &mut written_so_far)
                    || (written_so_far && !*unchecked)
                {
                    violations.push((*span, "checked index write after earlier output mutation"));
                }
                if is_param_buf(buf, ctx.func, ctx.fn_roots) {
                    written_so_far = true;
                }
            }
            Stmt::BinaryWrite { buf, offset, value, unchecked, span, .. }
            | Stmt::SimdStore { buf, index: offset, value, unchecked, span, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: value, offset, unchecked, span, .. } => {
                if scan_expr_atomic(buf, ctx, &mut written_so_far)
                    || scan_expr_atomic(offset, ctx, &mut written_so_far)
                    || scan_expr_atomic(value, ctx, &mut written_so_far)
                    || (written_so_far && !*unchecked)
                {
                    violations.push((*span, "checked binary/simd write after earlier output mutation"));
                }
                if is_param_buf(buf, ctx.func, ctx.fn_roots) {
                    written_so_far = true;
                }
            }
            Stmt::Let { init, span, .. }
            | Stmt::Assign { value: init, span, .. }
            | Stmt::ExprStmt { expr: init, span, .. } => {
                if scan_expr_atomic(init, ctx, &mut written_so_far) {
                    violations.push((*span, "trapping expression or non-atomic helper after output mutation"));
                }
            }
            Stmt::Print { args, span } => {
                if args
                    .iter()
                    .any(|a| scan_expr_atomic(a, ctx, &mut written_so_far))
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
                let divs = crate::check_struct_view::collect_buf_divisor_facts(&ctx.func.body);
                if crate::check_struct_view::is_proved_sv_stride_guard(cond, then_body, else_body, &divs) {
                    continue;
                }
                if scan_expr_atomic(cond, ctx, &mut written_so_far) {
                    violations.push((*span, "trapping branch condition after output mutation"));
                }
                let wt = scan_atomic_stmts(then_body, ctx, written_so_far, violations);
                let we = scan_atomic_stmts(else_body, ctx, written_so_far, violations);
                written_so_far = wt || we;
            }
            Stmt::While { cond, body, span, .. } => {
                let body_writes = stmts_write_param(body, ctx);
                let mut cond_w = written_so_far || body_writes;
                if scan_expr_atomic(cond, ctx, &mut cond_w) {
                    violations.push((*span, "trapping loop condition reachable after output write"));
                }
                let w = scan_atomic_stmts(body, ctx, cond_w, violations);
                written_so_far |= w || cond_w;
            }
            Stmt::ForCounted(cf) => {
                let body_writes = stmts_write_param(&cf.body, ctx);
                if scan_expr_atomic(&cf.init, ctx, &mut written_so_far)
                    || scan_expr_atomic(&cf.limit, ctx, &mut written_so_far)
                    || (written_so_far && for_has_unproved_hoisted_guard(cf))
                {
                    violations.push((cf.span, "trapping loop header or pre-loop bounds guard after output write"));
                }
                let w = scan_atomic_stmts(&cf.body, ctx, written_so_far || body_writes, violations);
                written_so_far |= w;
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                let mut any_w = written_so_far;
                for a in arms {
                    any_w |= scan_atomic_stmts(&a.body, ctx, written_so_far, violations);
                }
                any_w |= scan_atomic_stmts(default_body, ctx, written_so_far, violations);
                written_so_far = any_w;
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, span, .. } => {
                if scan_expr_atomic(scrutinee, ctx, &mut written_so_far) {
                    violations.push((*span, "trapping switch scrutinee after output write"));
                }
                let mut any_w = written_so_far;
                for (_, b) in arms {
                    any_w |= scan_atomic_stmts(b, ctx, written_so_far, violations);
                }
                any_w |= scan_atomic_stmts(default_body, ctx, written_so_far, violations);
                written_so_far = any_w;
            }
            Stmt::Return { value: Some(v), span } => {
                if scan_expr_atomic(v, ctx, &mut written_so_far) {
                    violations.push((*span, "trapping return expression or non-atomic helper after output write"));
                } else if written_so_far && ctx.has_unproved_ensures {
                    violations.push((*span, "unproved `ensures` postcondition after output write"));
                }
                return false;
            }
            Stmt::Fail { code, span, .. } => {
                if scan_expr_atomic(code, ctx, &mut written_so_far) || written_so_far {
                    violations.push((*span, "`fail(...)` trap after output write"));
                }
                return false;
            }
            Stmt::Contract {
                kind: ContractKind::Assert | ContractKind::Invariant | ContractKind::Decreases,
                span,
                ..
            } => {
                let loc = ctx.diags.line_col(*span);
                if written_so_far && ctx.unproved_contract_locs.contains(&loc) {
                    violations.push((*span, "unproved `assert`/`invariant`/`decreases` after output write"));
                }
            }
            Stmt::Return { value: None, span } => {
                if written_so_far && ctx.has_unproved_ensures {
                    violations.push((*span, "unproved `ensures` postcondition after output write"));
                }
                return false;
            }
            Stmt::Break { .. } | Stmt::Continue { .. } | Stmt::Contract { .. } => {}
        }
    }
    written_so_far
}

fn call_writes_external(
    module: &Module,
    ci: usize,
    args: &[Expr],
    func: &Function,
    fn_roots: &BTreeMap<LocalId, BufRoot>,
    fn_wrote_global: &[bool],
) -> bool {
    if fn_wrote_global.get(ci).copied().unwrap_or(false) {
        return true;
    }
    let Some(callee_fn) = module.functions.get(ci) else {
        return true;
    };
    for (k, arg) in args.iter().enumerate() {
        if callee_fn.written_params.get(k).copied().unwrap_or(false)
            && is_param_buf(arg, func, fn_roots)
        {
            return true;
        }
    }
    false
}

fn is_param_buf(e: &Expr, func: &Function, fn_roots: &BTreeMap<LocalId, BufRoot>) -> bool {
    match &e.kind {
        ExprKind::Global(_) => true,
        ExprKind::Subarray { base, .. } => is_param_buf(base, func, fn_roots),
        ExprKind::Local(l) => {
            let d = &func.locals[l.0 as usize];
            if !d.ty.is_buffer() {
                return false;
            }
            if d.is_param {
                return d.param_mode != ParamMode::In;
            }
            match fn_roots.get(l) {
                Some(
                    BufRoot::Fresh(_)
                    | BufRoot::ConstTable
                    | BufRoot::ConstGlobal(_)
                    | BufRoot::ArenaSlice { parent: crate::certify_alias::ArenaParent::Fresh(_), .. },
                ) => false,
                Some(
                    BufRoot::Param(p)
                    | BufRoot::ArenaSlice { parent: crate::certify_alias::ArenaParent::Param(p), .. },
                ) => func.locals[p.0 as usize].param_mode != ParamMode::In,
                Some(BufRoot::MutGlobal(_)) | None => true,
            }
        }
        _ => false,
    }
}

fn expr_writes_buf(e: &Expr, ctx: &AtomicCtx<'_>) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            call_writes_external(
                ctx.module,
                callee.0 as usize,
                args,
                ctx.func,
                ctx.fn_roots,
                ctx.fn_wrote_global,
            ) || args.iter().any(|a| expr_writes_buf(a, ctx))
        }
        ExprKind::ValueArrayClear { arr } | ExprKind::ValueArrayPop { arr } => {
            is_param_buf(arr, ctx.func, ctx.fn_roots) || expr_writes_buf(arr, ctx)
        }
        ExprKind::ValueArrayPush { arr, value } => {
            is_param_buf(arr, ctx.func, ctx.fn_roots)
                || expr_writes_buf(arr, ctx)
                || expr_writes_buf(value, ctx)
        }
        ExprKind::ParseF64 {
            buf, start, end, ..
        } => expr_writes_buf(buf, ctx) || expr_writes_buf(start, ctx) || expr_writes_buf(end, ctx),
        ExprKind::BufFormatWrite {
            buf, offset, value, ..
        } => {
            is_param_buf(buf, ctx.func, ctx.fn_roots)
                || expr_writes_buf(buf, ctx)
                || expr_writes_buf(offset, ctx)
                || expr_writes_buf(value, ctx)
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
            expr_writes_buf(left, ctx) || expr_writes_buf(right, ctx)
        }
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. }
        | ExprKind::FixedArrayWith { base: cond, index: then_expr, value: else_expr, .. } => {
            expr_writes_buf(cond, ctx)
                || expr_writes_buf(then_expr, ctx)
                || expr_writes_buf(else_expr, ctx)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::RangedCheck { expr: arg, .. } => expr_writes_buf(arg, ctx),
        ExprKind::CallParam { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. } => {
            args.iter().any(|a| expr_writes_buf(a, ctx))
        }
        _ => false,
    }
}

fn stmts_write_param(stmts: &[Stmt], ctx: &AtomicCtx<'_>) -> bool {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                if is_param_buf(buf, ctx.func, ctx.fn_roots)
                    || expr_writes_buf(buf, ctx)
                    || expr_writes_buf(index, ctx)
                    || expr_writes_buf(value, ctx)
                {
                    return true;
                }
            }
            Stmt::BinaryWrite { buf, offset, value, .. }
            | Stmt::SimdStore { buf, index: offset, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
                if is_param_buf(buf, ctx.func, ctx.fn_roots)
                    || expr_writes_buf(buf, ctx)
                    || expr_writes_buf(offset, ctx)
                    || expr_writes_buf(value, ctx)
                {
                    return true;
                }
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                if expr_writes_buf(init, ctx) {
                    return true;
                }
            }
            Stmt::Print { args, .. } => {
                if args.iter().any(|a| expr_writes_buf(a, ctx)) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_writes_buf(cond, ctx)
                    || stmts_write_param(then_body, ctx)
                    || stmts_write_param(else_body, ctx)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_writes_buf(cond, ctx) || stmts_write_param(body, ctx) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if expr_writes_buf(&cf.init, ctx)
                    || expr_writes_buf(&cf.limit, ctx)
                    || stmts_write_param(&cf.body, ctx)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_write_param(&a.body, ctx))
                    || stmts_write_param(default_body, ctx)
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
                if expr_writes_buf(scrutinee, ctx)
                    || arms.iter().any(|(_, b)| stmts_write_param(b, ctx))
                    || stmts_write_param(default_body, ctx)
                {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                if expr_writes_buf(v, ctx) {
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

pub(crate) fn scan_fn_direct_effects(
    module: &Module,
    stmts: &[Stmt],
    has_non_bit_exact: &mut bool,
    has_impure_io_or_global: &mut bool,
    has_io: &mut bool,
) {
    for s in stmts {
        match s {
            Stmt::Print { args, .. } => {
                *has_impure_io_or_global = true;
                *has_io = true;
                for a in args {
                    scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
                }
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                scan_expr_effects(module, init, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                if matches!(buf.kind, ExprKind::Global(_)) {
                    *has_impure_io_or_global = true;
                }
                scan_expr_effects(module, buf, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, index, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, value, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::BinaryWrite { buf, offset, value, .. }
            | Stmt::SimdStore { buf, index: offset, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
                if matches!(buf.kind, ExprKind::Global(_)) {
                    *has_impure_io_or_global = true;
                }
                scan_expr_effects(module, buf, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, offset, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, value, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, then_body, has_non_bit_exact, has_impure_io_or_global, has_io);
                scan_fn_direct_effects(module, else_body, has_non_bit_exact, has_impure_io_or_global, has_io);
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, body, has_non_bit_exact, has_impure_io_or_global, has_io);
            }
            Stmt::ForCounted(cf) => {
                scan_expr_effects(module, &cf.init, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, &cf.limit, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, &cf.body, has_non_bit_exact, has_impure_io_or_global, has_io);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_fn_direct_effects(module, &a.body, has_non_bit_exact, has_impure_io_or_global, has_io);
                }
                scan_fn_direct_effects(module, default_body, has_non_bit_exact, has_impure_io_or_global, has_io);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_expr_effects(module, scrutinee, has_non_bit_exact, has_impure_io_or_global);
                for (_, b) in arms {
                    scan_fn_direct_effects(module, b, has_non_bit_exact, has_impure_io_or_global, has_io);
                }
                scan_fn_direct_effects(module, default_body, has_non_bit_exact, has_impure_io_or_global, has_io);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                scan_expr_effects(module, v, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
        }
    }
}

fn scan_expr_effects(
    module: &Module,
    e: &Expr,
    has_non_bit_exact: &mut bool,
    has_impure_io_or_global: &mut bool,
) {
    match &e.kind {
        ExprKind::Global(g) => {
            if !module.globals[g.0 as usize].is_const {
                *has_impure_io_or_global = true;
            }
        }
        ExprKind::Math { op, args } => {
            if matches!(
                op,
                MathOp::Sin | MathOp::Cos | MathOp::Tan | MathOp::Exp | MathOp::Log | MathOp::Pow
            ) {
                *has_non_bit_exact = true;
            }
            for a in args {
                scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IndexGet {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::SlabAtField {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        }
        | ExprKind::SimdLoad {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => {
            scan_expr_effects(module, left, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, right, has_non_bit_exact, has_impure_io_or_global);
        }
        ExprKind::ParseF64 {
            buf, start, end, ..
        } => {
            scan_expr_effects(module, buf, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, start, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, end, has_non_bit_exact, has_impure_io_or_global);
        }
        ExprKind::BufFormatWrite {
            buf, offset, value, ..
        } => {
            if matches!(buf.kind, ExprKind::Global(_)) {
                *has_impure_io_or_global = true;
            }
            scan_expr_effects(module, buf, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, offset, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, value, has_non_bit_exact, has_impure_io_or_global);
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
        }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            scan_expr_effects(module, arg, has_non_bit_exact, has_impure_io_or_global)
        }
        ExprKind::Call { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
            }
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray {
            base, start, end, ..
        }
        | ExprKind::Clamp {
            val: base,
            lo: start,
            hi: end,
            ..
        } => {
            scan_expr_effects(module, base, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, start, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, end, has_non_bit_exact, has_impure_io_or_global);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, then_expr, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, else_expr, has_non_bit_exact, has_impure_io_or_global);
        }
        _ => {}
    }
}

