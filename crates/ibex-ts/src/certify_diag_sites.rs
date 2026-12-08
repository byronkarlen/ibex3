//! Per-site bounds & trap IR walkers for `IBX2002` and `IBX2013` diagnostics.

use std::collections::{BTreeMap, BTreeSet};

use crate::certify_diag::{
    MAX_SITES_PER_FN, PrettyMeta, SiteFinding, format_buf_format_why_fix, push_unique_site,
};
use crate::diag::DiagBag;
use crate::ir::*;
use crate::types::Ty;
use crate::verify_t1::{ObligationRecord, ObligationStatus};

/// Collect direct unchecked bounds sites (mirroring `has_any_checked_indexing_stmts`).
pub(crate) fn collect_direct_bounds_sites(module: &Module, func: &Function) -> Vec<SiteFinding> {
    let meta = PrettyMeta::for_fn(module, func);
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    collect_bounds_stmts(module, &meta, &func.body, &mut out, &mut seen);
    if out.iter().any(|f| f.category == "format-bounds") {
        enrich_format_bounds_findings(module, func, &meta, &mut out);
    }
    out
}

fn is_two_var_add_sub(e: &Expr) -> bool {
    let is_non_lit = |x: &Expr| {
        !matches!(
            x.kind,
            ExprKind::LitI32(_)
                | ExprKind::LitU32(_)
                | ExprKind::LitI53(_)
                | ExprKind::LitI64(_)
                | ExprKind::LitU64(_)
                | ExprKind::LitF64(_)
        )
    };
    match &e.kind {
        ExprKind::I53Bin {
            op: BinOp::Add | BinOp::Sub,
            left,
            right,
            ..
        }
        | ExprKind::Bin {
            op: BinOp::Add | BinOp::Sub,
            left,
            right,
        } => is_non_lit(left) && is_non_lit(right),
        _ => false,
    }
}

fn bounds_fix_hint(b: &str, i: &str, index: &Expr) -> String {
    if is_two_var_add_sub(index) {
        format!(
            "Prove `0 <= {i} && {i} < {b}.length` via `requires(...)`, loop `invariant(...)`, or guard — for 3-variable sums like `a + b < len`, track a 2-variable `end` cursor (`0 <= i && i <= end && end <= {b}.length`) or guard before indexing."
        )
    } else {
        format!(
            "Prove `0 <= {i} && {i} < {b}.length` via a counted `for`, `requires(...)`, loop `invariant(...)`, or guard."
        )
    }
}

fn collect_bounds_stmts(
    module: &Module,
    meta: &PrettyMeta,
    stmts: &[Stmt],
    out: &mut Vec<SiteFinding>,
    seen: &mut BTreeSet<(u32, &'static str)>,
) {
    for s in stmts {
        if out.len() >= MAX_SITES_PER_FN {
            return;
        }
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                collect_bounds_expr(module, meta, init, out, seen);
            }
            Stmt::IndexAssign { buf, index, value, unchecked, span } => {
                if !*unchecked {
                    let b = meta.expr(module, buf);
                    let i = meta.expr(module, index);
                    push_unique_site(out, seen, SiteFinding {
                        span: *span,
                        category: "bounds",
                        detail: format!("indexed write `{b}[{i}] = ...`"),
                        why: format!("Tier 1 DBM/Farkas could not statically prove `0 <= {i} < {b}.length`."),
                        fix: bounds_fix_hint(&b, &i, index),
                        goal: format!("0 <= {i} && {i} < {b}.length"),
                    });
                }
                collect_bounds_expr(module, meta, buf, out, seen);
                collect_bounds_expr(module, meta, index, out, seen);
                collect_bounds_expr(module, meta, value, out, seen);
            }
            Stmt::BinaryWrite { kind, buf, offset, value, unchecked, span } => {
                if !*unchecked {
                    let b = meta.expr(module, buf);
                    let o = meta.expr(module, offset);
                    let w = kind.byte_width();
                    push_unique_site(out, seen, SiteFinding {
                        span: *span,
                        category: "bounds",
                        detail: format!("binary write to `{b}` at `{o}` ({w} bytes)"),
                        why: format!("Could not prove `0 <= {o} && {o} <= {b}.length - {w}`."),
                        fix: format!("Add an overflow-safe guard `if ({o} < 0 || {b}.length < {w} || {o} > {b}.length - {w}) return ...` or `requires(...)`."),
                        goal: format!("0 <= {o} && {w} <= {b}.length && {o} <= {b}.length - {w}"),
                    });
                }
                collect_bounds_expr(module, meta, buf, out, seen);
                collect_bounds_expr(module, meta, offset, out, seen);
                collect_bounds_expr(module, meta, value, out, seen);
            }
            Stmt::SimdStore { kind, buf, index, value, unchecked, span } => {
                if !*unchecked {
                    let b = meta.expr(module, buf);
                    let i = meta.expr(module, index);
                    let w = kind.lanes();
                    push_unique_site(out, seen, SiteFinding {
                        span: *span,
                        category: "bounds",
                        detail: format!("SIMD store to `{b}` at `{i}` ({w} lanes)"),
                        why: format!("Could not prove `0 <= {i} && {i} <= {b}.length - {w}`."),
                        fix: format!("Loop with `i <= {b}.length - {w}` or guard `{b}.length >= {w} && {i} <= {b}.length - {w}`."),
                        goal: format!("0 <= {i} && {w} <= {b}.length && {i} <= {b}.length - {w}"),
                    });
                }
                collect_bounds_expr(module, meta, buf, out, seen);
                collect_bounds_expr(module, meta, index, out, seen);
                collect_bounds_expr(module, meta, value, out, seen);
            }
            Stmt::Sha256CompressBlock { state, src, offset, unchecked, span } => {
                if !*unchecked {
                    let s = meta.expr(module, state);
                    let b = meta.expr(module, src);
                    let o = meta.expr(module, offset);
                    push_unique_site(out, seen, SiteFinding {
                        span: *span,
                        category: "bounds",
                        detail: format!("SHA-256 compress `{b}` at `{o}` into `{s}`"),
                        why: format!("Could not prove `{s}.length >= 8 && 0 <= {o} && {o} <= {b}.length - 64`."),
                        fix: format!("Guard `{s}.length >= 8 && {o} >= 0 && {b}.length >= 64 && {o} <= {b}.length - 64`."),
                        goal: format!("8 <= {s}.length && 0 <= {o} && 64 <= {b}.length && {o} <= {b}.length - 64"),
                    });
                }
                collect_bounds_expr(module, meta, state, out, seen);
                collect_bounds_expr(module, meta, src, out, seen);
                collect_bounds_expr(module, meta, offset, out, seen);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_bounds_expr(module, meta, cond, out, seen);
                collect_bounds_stmts(module, meta, then_body, out, seen);
                collect_bounds_stmts(module, meta, else_body, out, seen);
            }
            Stmt::While { cond, body, .. } => {
                collect_bounds_expr(module, meta, cond, out, seen);
                collect_bounds_stmts(module, meta, body, out, seen);
            }
            Stmt::ForCounted(cf) => {
                collect_bounds_expr(module, meta, &cf.init, out, seen);
                collect_bounds_expr(module, meta, &cf.limit, out, seen);
                collect_bounds_stmts(module, meta, &cf.body, out, seen);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_bounds_stmts(module, meta, &a.body, out, seen);
                }
                collect_bounds_stmts(module, meta, default_body, out, seen);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                collect_bounds_expr(module, meta, scrutinee, out, seen);
                for (_, b) in arms {
                    collect_bounds_stmts(module, meta, b, out, seen);
                }
                collect_bounds_stmts(module, meta, default_body, out, seen);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                collect_bounds_expr(module, meta, v, out, seen);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_bounds_expr(module, meta, a, out, seen);
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
        }
    }
}

fn collect_bounds_expr(
    module: &Module,
    meta: &PrettyMeta,
    e: &Expr,
    out: &mut Vec<SiteFinding>,
    seen: &mut BTreeSet<(u32, &'static str)>,
) {
    if out.len() >= MAX_SITES_PER_FN {
        return;
    }
    match &e.kind {
        ExprKind::IndexGet { buf, index, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let i = meta.expr(module, index);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "bounds",
                    detail: format!("indexed read `{b}[{i}]`"),
                    why: format!("Tier 1 DBM/Farkas could not statically prove `0 <= {i} < {b}.length`."),
                    fix: bounds_fix_hint(&b, &i, index),
                    goal: format!("0 <= {i} && {i} < {b}.length"),
                });
            }
            collect_bounds_expr(module, meta, buf, out, seen);
            collect_bounds_expr(module, meta, index, out, seen);
        }
        ExprKind::BinaryRead { kind, buf, offset, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let o = meta.expr(module, offset);
                let w = kind.byte_width();
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "bounds",
                    detail: format!("binary read `{}` ({w} bytes)", meta.expr(module, e)),
                    why: format!("Could not prove `0 <= {o} && {o} <= {b}.length - {w}`."),
                    fix: format!("Add guard `if ({o} < 0 || {b}.length < {w} || {o} > {b}.length - {w}) return ...` or `requires(...)`."),
                    goal: format!("0 <= {o} && {w} <= {b}.length && {o} <= {b}.length - {w}"),
                });
            }
            collect_bounds_expr(module, meta, buf, out, seen);
            collect_bounds_expr(module, meta, offset, out, seen);
        }
        ExprKind::SimdLoad { kind, buf, index, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let i = meta.expr(module, index);
                let w = kind.lanes();
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "bounds",
                    detail: format!("SIMD load from `{b}` at `{i}` ({w} lanes)"),
                    why: format!("Could not prove `0 <= {i} && {i} <= {b}.length - {w}`."),
                    fix: format!("Bound loop limit to `<= {b}.length - {w}` or guard `{b}.length >= {w} && {i} <= {b}.length - {w}`."),
                    goal: format!("0 <= {i} && {w} <= {b}.length && {i} <= {b}.length - {w}"),
                });
            }
            collect_bounds_expr(module, meta, buf, out, seen);
            collect_bounds_expr(module, meta, index, out, seen);
        }
        ExprKind::BufFormatWrite { kind, buf, offset, value, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let o = meta.expr(module, offset);
                let v = meta.expr(module, value);
                let (why, fix, goal) = format_buf_format_why_fix(*kind, &b, &o, &v);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "format-bounds",
                    detail: format!("buffer format write `{}`", meta.expr(module, e)),
                    why,
                    fix,
                    goal,
                });
            }
            collect_bounds_expr(module, meta, buf, out, seen);
            collect_bounds_expr(module, meta, offset, out, seen);
            collect_bounds_expr(module, meta, value, out, seen);
        }
        ExprKind::ParseF64 { buf, start, end, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let s = meta.expr(module, start);
                let en = meta.expr(module, end);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "bounds",
                    detail: format!("`parseF64({b}, {s}, {en})`"),
                    why: format!("Could not prove `0 <= {s} <= {en} <= {b}.length`."),
                    fix: format!("Guard or require `0 <= {s} && {s} <= {en} && {en} <= {b}.length`."),
                    goal: format!("0 <= {s} && {s} <= {en} && {en} <= {b}.length"),
                });
            }
            collect_bounds_expr(module, meta, buf, out, seen);
            collect_bounds_expr(module, meta, start, out, seen);
            collect_bounds_expr(module, meta, end, out, seen);
        }
        ExprKind::FixedArrayWith { base, index, value, unchecked, .. } => {
            if !*unchecked {
                let i = meta.expr(module, index);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "fixed-array-bounds",
                    detail: format!("`fixedArrayWith(..., {i}, ...)`"),
                    why: format!("Could not prove index `{i}` is within the fixed array length."),
                    fix: format!("Guard or require `0 <= {i} && {i} < N`."),
                    goal: format!("0 <= {i} && {i} < N"),
                });
            }
            collect_bounds_expr(module, meta, base, out, seen);
            collect_bounds_expr(module, meta, index, out, seen);
            collect_bounds_expr(module, meta, value, out, seen);
        }
        ExprKind::SlabAtField { slab, index, unchecked, .. }
        | ExprKind::SlabRowRev { slab, index, unchecked } => {
            if !*unchecked {
                let s = meta.expr(module, slab);
                let i = meta.expr(module, index);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "slab-bounds",
                    detail: format!("slab access `{s}` at `{i}`"),
                    why: format!("Could not prove `0 <= {i} < {s}.length`."),
                    fix: format!("Use a counted `for (let i: i32 = 0; i < {s}.length; i++)` or require `0 <= {i} && {i} < {s}.length`."),
                    goal: format!("0 <= {i} && {i} < {s}.length"),
                });
            }
            collect_bounds_expr(module, meta, slab, out, seen);
            collect_bounds_expr(module, meta, index, out, seen);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            collect_bounds_expr(module, meta, left, out, seen);
            collect_bounds_expr(module, meta, right, out, seen);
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
        | ExprKind::RangedCheck { expr: arg, .. } => collect_bounds_expr(module, meta, arg, out, seen),
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray { base, start, end, .. }
        | ExprKind::Clamp { val: base, lo: start, hi: end, .. }
        | ExprKind::Ternary { cond: base, then_expr: start, else_expr: end }
        | ExprKind::Quantifier { lo: base, hi: start, body: end, .. } => {
            collect_bounds_expr(module, meta, base, out, seen);
            collect_bounds_expr(module, meta, start, out, seen);
            collect_bounds_expr(module, meta, end, out, seen);
        }
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                collect_bounds_expr(module, meta, a, out, seen);
            }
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
        | ExprKind::FnRef(_)
        | ExprKind::ResultVal => {}
    }
}

/// Collect direct trap sites inside `func` (mirroring `verify_trap.rs::compute_fn_may_trap`).
pub(crate) fn collect_direct_trap_sites(
    module: &Module,
    func: &Function,
    fn_idx: usize,
    obligations: &[ObligationRecord],
    recursive_fns: &[bool],
    unproved_export_alias_spans: &[BTreeSet<u32>],
    diags: &DiagBag,
) -> Vec<SiteFinding> {
    let meta = PrettyMeta::for_fn(module, func);
    let divisors = crate::check_struct_view::collect_buf_divisor_facts(&func.body);
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();

    collect_trap_stmts(module, &meta, &func.body, &divisors, &mut out, &mut seen);

    if recursive_fns.get(fn_idx).copied().unwrap_or(false) {
        push_unique_site(&mut out, &mut seen, SiteFinding {
            span: func.span,
            category: "recursion",
            detail: format!("recursive call cycle involving `{}`", func.name),
            why: "Recursive functions carry a runtime stack-depth trap (`IBX_TRAP_STACK`) incompatible with `no-trap`.".into(),
            fix: "Rewrite the recursion iteratively with a bounded counted `for` loop or a `while` loop with `decreases(...)`.".into(),
            goal: "acyclic call graph (no recursion)".into(),
        });
    }

    if let Some(alias_spans) = unproved_export_alias_spans.get(fn_idx) {
        for &sp in alias_spans {
            push_unique_site(&mut out, &mut seen, SiteFinding {
                span: sp,
                category: "export-alias",
                detail: "call to exported function with potentially overlapping writable buffers".into(),
                why: "Calling an `export function` whose writable buffer arguments are not statically proven disjoint inserts a runtime overlap trap.".into(),
                fix: "Pass distinct buffer parameters/disjoint `.subarray(...)` slices, or call a non-exported internal helper.".into(),
                goal: "disjoint writable buffer arguments".into(),
            });
        }
    }

    for o in obligations {
        if o.fn_name != func.name || o.status == ObligationStatus::Proved {
            continue;
        }
        if matches!(
            o.kind,
            "call-requires" | "assert" | "invariant" | "ensures" | "decreases"
        ) {
            let off = diags.line_start_offset(o.line).saturating_add(o.col.saturating_sub(1));
            let (why, fix) = match o.kind {
                "call-requires" => (
                    format!("Unproved callee precondition (`{}`) may trap at runtime.", o.label),
                    "Ensure the caller establishes every `requires(...)` clause of the callee (via caller `requires(...)` or an `if (...) return ...` guard before the call).".into(),
                ),
                "invariant" => (
                    format!("Unproved loop `invariant` (`{}`).", o.label),
                    "Strengthen/fix the loop `invariant(...)` so entry and backedge both hold in Tier 1 DBM (2-variable relations).".into(),
                ),
                "decreases" => (
                    format!("Unproved `decreases` termination measure (`{}`).", o.label),
                    "Provide a strictly decreasing non-negative integer measure like `decreases(hi - lo)`.".into(),
                ),
                "ensures" => (
                    format!("Unproved postcondition `ensures` (`{}`).", o.label),
                    "Check that every return path establishes the `ensures(...)` condition in Tier 1 DBM.".into(),
                ),
                _ => (
                    format!("Unproved `assert` (`{}`) may trap at runtime.", o.label),
                    "Prove the assertion condition statically or replace with an `if (...) return ...` branch.".into(),
                ),
            };
            push_unique_site(&mut out, &mut seen, SiteFinding {
                span: off,
                category: o.kind,
                detail: format!("unproved `{}` ({})", o.kind, o.label),
                why,
                fix,
                goal: o.label.clone(),
            });
        }
    }

    if out.iter().any(|f| f.category == "format-bounds") {
        enrich_format_bounds_findings(module, func, &meta, &mut out);
    }

    out
}

fn collect_trap_stmts(
    module: &Module,
    meta: &PrettyMeta,
    stmts: &[Stmt],
    divisors: &BTreeMap<BufRef, Vec<u32>>,
    out: &mut Vec<SiteFinding>,
    seen: &mut BTreeSet<(u32, &'static str)>,
) {
    for s in stmts {
        if out.len() >= MAX_SITES_PER_FN {
            return;
        }
        match s {
            Stmt::IndexAssign { buf, index, value, unchecked, span } => {
                if !*unchecked {
                    let b = meta.expr(module, buf);
                    let i = meta.expr(module, index);
                    push_unique_site(out, seen, SiteFinding {
                        span: *span,
                        category: "bounds",
                        detail: format!("unchecked write `{b}[{i}] = ...`"),
                        why: format!("Could not prove `0 <= {i} < {b}.length`."),
                        fix: bounds_fix_hint(&b, &i, index),
                        goal: format!("0 <= {i} && {i} < {b}.length"),
                    });
                }
                collect_trap_expr(module, meta, buf, out, seen);
                collect_trap_expr(module, meta, index, out, seen);
                collect_trap_expr(module, meta, value, out, seen);
            }
            Stmt::BinaryWrite { kind, buf, offset, value, unchecked, span } => {
                if !*unchecked {
                    let b = meta.expr(module, buf);
                    let o = meta.expr(module, offset);
                    let w = kind.byte_width();
                    push_unique_site(out, seen, SiteFinding {
                        span: *span,
                        category: "bounds",
                        detail: format!("unchecked binary write to `{b}` at `{o}` ({w} bytes)"),
                        why: format!("Could not prove `0 <= {o} && {o} <= {b}.length - {w}`."),
                        fix: format!("Guard `if ({o} < 0 || {b}.length < {w} || {o} > {b}.length - {w}) return ...` or add `requires(...)`."),
                        goal: format!("0 <= {o} && {w} <= {b}.length && {o} <= {b}.length - {w}"),
                    });
                }
                collect_trap_expr(module, meta, buf, out, seen);
                collect_trap_expr(module, meta, offset, out, seen);
                collect_trap_expr(module, meta, value, out, seen);
            }
            Stmt::SimdStore { kind, buf, index, value, unchecked, span } => {
                if !*unchecked {
                    let b = meta.expr(module, buf);
                    let i = meta.expr(module, index);
                    let w = kind.lanes();
                    push_unique_site(out, seen, SiteFinding {
                        span: *span,
                        category: "bounds",
                        detail: format!("unchecked SIMD store to `{b}` at `{i}` ({w} lanes)"),
                        why: format!("Could not prove `0 <= {i} && {i} <= {b}.length - {w}`."),
                        fix: format!("Ensure `0 <= {i} && {i} <= {b}.length - {w}` via loop limit or guard."),
                        goal: format!("0 <= {i} && {w} <= {b}.length && {i} <= {b}.length - {w}"),
                    });
                }
                collect_trap_expr(module, meta, buf, out, seen);
                collect_trap_expr(module, meta, index, out, seen);
                collect_trap_expr(module, meta, value, out, seen);
            }
            Stmt::Sha256CompressBlock { state, src, offset, unchecked, span } => {
                if !*unchecked {
                    let s = meta.expr(module, state);
                    let b = meta.expr(module, src);
                    let o = meta.expr(module, offset);
                    push_unique_site(out, seen, SiteFinding {
                        span: *span,
                        category: "bounds",
                        detail: format!("unchecked SHA-256 compress `{b}` at `{o}` into `{s}`"),
                        why: format!("Could not prove `{s}.length >= 8 && 0 <= {o} && {o} <= {b}.length - 64`."),
                        fix: format!("Ensure `{s}.length >= 8 && 0 <= {o} && {o} <= {b}.length - 64`."),
                        goal: format!("8 <= {s}.length && 0 <= {o} && 64 <= {b}.length && {o} <= {b}.length - 64"),
                    });
                }
                collect_trap_expr(module, meta, state, out, seen);
                collect_trap_expr(module, meta, src, out, seen);
                collect_trap_expr(module, meta, offset, out, seen);
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                collect_trap_expr(module, meta, init, out, seen);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                if crate::check_struct_view::is_proved_sv_stride_guard(cond, then_body, else_body, divisors) {
                    continue;
                }
                collect_trap_expr(module, meta, cond, out, seen);
                collect_trap_stmts(module, meta, then_body, divisors, out, seen);
                collect_trap_stmts(module, meta, else_body, divisors, out, seen);
            }
            Stmt::While { cond, body, .. } => {
                collect_trap_expr(module, meta, cond, out, seen);
                collect_trap_stmts(module, meta, body, divisors, out, seen);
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
                if unproved_hoisted {
                    let lim = meta.expr(module, &cf.limit);
                    push_unique_site(out, seen, SiteFinding {
                        span: cf.span,
                        category: "hoisted-bounds",
                        detail: format!("counted `for` loop hoisted pre-check (limit `{lim}`)"),
                        why: "Loop hoisted a runtime buffer-length pre-check that Tier 1 could not statically discharge.".into(),
                        fix: format!("Ensure `0 <= {lim}` and `{lim} <= buf.length` (accounting for any constant index offset) via `requires(...)` or a pre-loop guard."),
                        goal: format!("hoisted loop limit `{lim}` within all indexed buffer lengths"),
                    });
                }
                collect_trap_expr(module, meta, &cf.init, out, seen);
                collect_trap_expr(module, meta, &cf.limit, out, seen);
                collect_trap_stmts(module, meta, &cf.body, divisors, out, seen);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_trap_stmts(module, meta, &a.body, divisors, out, seen);
                }
                collect_trap_stmts(module, meta, default_body, divisors, out, seen);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                collect_trap_expr(module, meta, scrutinee, out, seen);
                for (_, b) in arms {
                    collect_trap_stmts(module, meta, b, divisors, out, seen);
                }
                collect_trap_stmts(module, meta, default_body, divisors, out, seen);
            }
            Stmt::Return { value: Some(v), .. } => collect_trap_expr(module, meta, v, out, seen),
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_trap_expr(module, meta, a, out, seen);
                }
            }
            Stmt::Fail { msg: message, span, .. } => {
                let is_sv = message.as_deref().is_some_and(|m| m.contains("StructView"));
                let (cat, detail, why, fix) = if is_sv {
                    let msg = message.as_deref().unwrap_or("StructView stride mismatch");
                    (
                        "struct-view-stride",
                        format!("`openStructView` stride check ({msg})"),
                        "`openStructView` traps if `buf.length` is not an exact multiple of the struct stride.".into(),
                        "Add `requires(imod(buf.length, STRIDE) === 0)` (or guard `if (imod(buf.length, STRIDE) !== 0) return ...`) before `openStructView`.".into(),
                    )
                } else {
                    (
                        "fail",
                        format!("reachable `fail(...)`{}", message.as_deref().map(|m| format!(" (\"{m}\")")).unwrap_or_default()),
                        "`fail(...)` unconditionally traps when reachable.".into(),
                        "Return an error code / `Result` / `-1` instead of calling `fail(...)` under `no-trap`.".into(),
                    )
                };
                push_unique_site(out, seen, SiteFinding {
                    span: *span,
                    category: cat,
                    detail,
                    why,
                    fix,
                    goal: if is_sv { "imod(buf.length, STRIDE) === 0".into() } else { "no reachable fail(...)".into() },
                });
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
        }
    }
}

fn wrapping_hint_for_bin(ty: Ty, op: BinOp, l: &str, r: &str) -> String {
    match (ty, op) {
        (Ty::I32, BinOp::Add) => format!("For wrapping 32-bit math use `(({l} + {r}) | 0)`; for exact math prove bounds via `requires(...)` or guard."),
        (Ty::I32, BinOp::Sub) => format!("For wrapping 32-bit math use `(({l} - {r}) | 0)`; for exact math prove bounds via `requires(...)` or guard."),
        (Ty::I32, BinOp::Mul) => format!("For wrapping 32-bit math use `Math.imul({l}, {r})`; for exact math prove bounds via `requires(...)` or use `i53`/`f64`."),
        (Ty::U32, BinOp::Add) => format!("For wrapping `u32` math use `(({l} + {r}) >>> 0)`; for exact math prove `0 <= {l} + {r} <= 4294967295`."),
        (Ty::U32, BinOp::Sub) => format!("For wrapping `u32` math use `(({l} - {r}) >>> 0)`; for exact math prove `{l} >= {r}`."),
        (Ty::U32, BinOp::Mul) => format!("For wrapping `u32` math use `(Math.imul({l}, {r}) >>> 0)`; for exact math prove bounds."),
        (Ty::I64, BinOp::Add) => format!("For wrapping `i64` math use `i64AddWrap({l}, {r})`; for exact math prove 64-bit bounds."),
        (Ty::I64, BinOp::Sub) => format!("For wrapping `i64` math use `i64SubWrap({l}, {r})`; for exact math prove 64-bit bounds."),
        (Ty::I64, BinOp::Mul) => format!("For wrapping `i64` math use `i64MulWrap({l}, {r})`; for exact math prove 64-bit bounds."),
        (Ty::U64, BinOp::Add) => format!("For wrapping `u64` math use `u64AddWrap({l}, {r})`; for exact math prove 64-bit bounds."),
        (Ty::U64, BinOp::Sub) => format!("For wrapping `u64` math use `u64SubWrap({l}, {r})`; for exact math prove `{l} >= {r}`."),
        (Ty::U64, BinOp::Mul) => format!("For wrapping `u64` math use `u64MulWrap({l}, {r})`; for exact math prove 64-bit bounds."),
        _ => format!("Prove `{l}` and `{r}` stay within `{}` range via `requires(...)`/guard, or use explicit wrapping arithmetic.", match ty { Ty::I53 => "i53", _ => "integer" }),
    }
}

fn collect_trap_expr(
    module: &Module,
    meta: &PrettyMeta,
    e: &Expr,
    out: &mut Vec<SiteFinding>,
    seen: &mut BTreeSet<(u32, &'static str)>,
) {
    if out.len() >= MAX_SITES_PER_FN {
        return;
    }
    match &e.kind {
        ExprKind::IndexGet { buf, index, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let i = meta.expr(module, index);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "bounds",
                    detail: format!("unchecked read `{b}[{i}]`"),
                    why: format!("Could not prove `0 <= {i} < {b}.length`."),
                    fix: bounds_fix_hint(&b, &i, index),
                    goal: format!("0 <= {i} && {i} < {b}.length"),
                });
            }
            collect_trap_expr(module, meta, buf, out, seen);
            collect_trap_expr(module, meta, index, out, seen);
        }
        ExprKind::BinaryRead { kind, buf, offset, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let o = meta.expr(module, offset);
                let w = kind.byte_width();
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "bounds",
                    detail: format!("unchecked binary read `{}` ({w} bytes)", meta.expr(module, e)),
                    why: format!("Could not prove `0 <= {o} && {o} <= {b}.length - {w}`."),
                    fix: format!("Add guard `if ({o} < 0 || {b}.length < {w} || {o} > {b}.length - {w}) return ...` or `requires(...)`."),
                    goal: format!("0 <= {o} && {w} <= {b}.length && {o} <= {b}.length - {w}"),
                });
            }
            collect_trap_expr(module, meta, buf, out, seen);
            collect_trap_expr(module, meta, offset, out, seen);
        }
        ExprKind::SimdLoad { kind, buf, index, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let i = meta.expr(module, index);
                let w = kind.lanes();
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "bounds",
                    detail: format!("unchecked SIMD load from `{b}` at `{i}` ({w} lanes)"),
                    why: format!("Could not prove `0 <= {i} && {i} <= {b}.length - {w}`."),
                    fix: format!("Bound loop limit to `<= {b}.length - {w}` or guard `{b}.length >= {w} && {i} <= {b}.length - {w}`."),
                    goal: format!("0 <= {i} && {w} <= {b}.length && {i} <= {b}.length - {w}"),
                });
            }
            collect_trap_expr(module, meta, buf, out, seen);
            collect_trap_expr(module, meta, index, out, seen);
        }
        ExprKind::BufFormatWrite { kind, buf, offset, value, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let o = meta.expr(module, offset);
                let v = meta.expr(module, value);
                let (why, fix, goal) = format_buf_format_why_fix(*kind, &b, &o, &v);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "format-bounds",
                    detail: format!("unchecked format write `{}`", meta.expr(module, e)),
                    why,
                    fix,
                    goal,
                });
            }
            collect_trap_expr(module, meta, buf, out, seen);
            collect_trap_expr(module, meta, offset, out, seen);
            collect_trap_expr(module, meta, value, out, seen);
        }
        ExprKind::I53Bin { op, left, right, unchecked, spec_exact } => {
            if !*spec_exact && !*unchecked {
                let l = meta.expr(module, left);
                let r = meta.expr(module, right);
                let sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    _ => "op",
                };
                let tname = e.ty.display(&module.types);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "int-overflow",
                    detail: format!("exact `{tname}` arithmetic `{l} {sym} {r}` may overflow"),
                    why: format!("Bare `{sym}` on `{tname}` is exact-or-trap in Ibex TS and Tier 1 could not prove the result stays in `{tname}` range."),
                    fix: wrapping_hint_for_bin(e.ty, *op, &l, &r),
                    goal: format!("{l} {sym} {r} fits in {tname}"),
                });
            }
            collect_trap_expr(module, meta, left, out, seen);
            collect_trap_expr(module, meta, right, out, seen);
        }
        ExprKind::IntDiv { op, left, right, unchecked } => {
            if !*unchecked {
                let l = meta.expr(module, left);
                let r = meta.expr(module, right);
                let expr_s = meta.expr(module, e);
                let signed = matches!(op, IntDivOp::CheckedIdiv | IntDivOp::CheckedImod | IntDivOp::CheckedI64Div | IntDivOp::CheckedI64Mod);
                let fix = if signed {
                    format!("Prove `{r} !== 0` (and `{r} !== -1` or `{l} > -2147483648` for signed division) via `requires(...)` or an `if` guard.")
                } else {
                    format!("Prove `{r} !== 0` via `requires(...)` or an `if ({r} === 0) return ...` guard.")
                };
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "div-zero",
                    detail: format!("checked integer division `{expr_s}`"),
                    why: "Integer division traps on divisor `0` (and on `INT_MIN / -1` for signed `idiv`/`imod`).".into(),
                    fix,
                    goal: format!("{r} !== 0"),
                });
            }
            collect_trap_expr(module, meta, left, out, seen);
            collect_trap_expr(module, meta, right, out, seen);
        }
        ExprKind::Cast { to, arg, mode } => {
            if matches!(mode, CastMode::Checked { unchecked: false }) {
                let a = meta.expr(module, arg);
                let to_s = to.display(&module.types);
                let from_s = arg.ty.display(&module.types);
                let wrap_hint = match to {
                    Ty::I32 => format!("Use `({a}) | 0` or `i32Wrap({a})` for wrapping conversion, or prove `{a}` fits in `i32` (`[-2147483648, 2147483647]`)."),
                    Ty::U32 => format!("Use `({a}) >>> 0` or `u32Wrap({a})` for wrapping conversion, or prove `0 <= {a} <= 4294967295`."),
                    _ => format!("Prove `{a}` fits in `{to_s}` range via `requires(...)` or an explicit `if`/clamp guard before `{to_s}({a})`."),
                };
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "cast-range",
                    detail: format!("checked cast `{to_s}({a})` from `{from_s}`"),
                    why: format!("`{to_s}(...)` traps if `{a}` is NaN/Inf/fractional or outside `{to_s}` bounds."),
                    fix: wrap_hint,
                    goal: format!("{a} fits in {to_s}"),
                });
            }
            collect_trap_expr(module, meta, arg, out, seen);
        }
        ExprKind::Math { op: MathOp::Abs, args } if e.ty == Ty::I32 => {
            let a = args.first().map(|x| meta.expr(module, x)).unwrap_or_else(|| "x".into());
            push_unique_site(out, seen, SiteFinding {
                span: e.span,
                category: "math-abs-i32",
                detail: format!("`Math.abs({a})` on `i32`"),
                why: "`Math.abs` on `i32` traps on `INT32_MIN` (`-2147483648`) and is conservatively marked trapping under `no-trap`.".into(),
                fix: format!("Replace with `({a} < 0 ? ((0 - {a}) | 0) : {a})` (or widen with `Math.abs(f64({a}))`)."),
                goal: "avoid Math.abs on i32 under no-trap".into(),
            });
            for a in args {
                collect_trap_expr(module, meta, a, out, seen);
            }
        }
        ExprKind::Subarray { base, start, end, unchecked }
        | ExprKind::StrSlice { base, start, end, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, base);
                let s = meta.expr(module, start);
                let en = meta.expr(module, end);
                let cat = if matches!(e.kind, ExprKind::StrSlice { .. }) { "str-slice-bounds" } else { "subarray-bounds" };
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: cat,
                    detail: format!("unchecked slice `{b}` [{s}..{en}]"),
                    why: format!("Could not prove `0 <= {s} && {s} <= {en} && {en} <= {b}.length`."),
                    fix: format!("Guard or require `0 <= {s} && {s} <= {en} && {en} <= {b}.length` before slicing."),
                    goal: format!("0 <= {s} && {s} <= {en} && {en} <= {b}.length"),
                });
            }
            collect_trap_expr(module, meta, base, out, seen);
            collect_trap_expr(module, meta, start, out, seen);
            collect_trap_expr(module, meta, end, out, seen);
        }
        ExprKind::ParseF64 { buf, start, end, unchecked } => {
            if !*unchecked {
                let b = meta.expr(module, buf);
                let s = meta.expr(module, start);
                let en = meta.expr(module, end);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "bounds",
                    detail: format!("`parseF64({b}, {s}, {en})`"),
                    why: format!("Could not prove `0 <= {s} <= {en} <= {b}.length`."),
                    fix: format!("Guard or require `0 <= {s} && {s} <= {en} && {en} <= {b}.length`."),
                    goal: format!("0 <= {s} && {s} <= {en} && {en} <= {b}.length"),
                });
            }
            collect_trap_expr(module, meta, buf, out, seen);
            collect_trap_expr(module, meta, start, out, seen);
            collect_trap_expr(module, meta, end, out, seen);
        }
        ExprKind::Clamp { val, lo, hi, unchecked } => {
            if !*unchecked {
                let l = meta.expr(module, lo);
                let h = meta.expr(module, hi);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "clamp-bounds",
                    detail: format!("`clamp(..., {l}, {h})` bounds order not proved"),
                    why: format!("`clamp(x, {l}, {h})` traps if `{l} > {h}` (or `NaN` for `f64`)."),
                    fix: format!("Use ordered literal bounds or prove `{l} <= {h}` via `requires(...)` / `if ({l} > {h}) return ...`."),
                    goal: format!("{l} <= {h}"),
                });
            }
            collect_trap_expr(module, meta, val, out, seen);
            collect_trap_expr(module, meta, lo, out, seen);
            collect_trap_expr(module, meta, hi, out, seen);
        }
        ExprKind::RangedCheck { expr, lo, hi, runtime_checked, unchecked } => {
            if *runtime_checked && !*unchecked {
                let x = meta.expr(module, expr);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "checked-brand",
                    detail: format!("`checkedBrand({x}, {lo}, {hi})`"),
                    why: format!("`checkedBrand` retains a runtime bounds trap unless `{lo} <= {x} <= {hi}` is proved without erasable `requires`."),
                    fix: format!("Guard `if ({x} < {lo} || {x} > {hi}) return ...` or clamp with `clamp({x}, {lo}, {hi})` before branding."),
                    goal: format!("{lo} <= {x} && {x} <= {hi}"),
                });
            }
            collect_trap_expr(module, meta, expr, out, seen);
        }
        ExprKind::FixedArrayWith { base, index, value, unchecked, .. } => {
            if !*unchecked {
                let i = meta.expr(module, index);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "fixed-array-bounds",
                    detail: format!("`fixedArrayWith(..., {i}, ...)`"),
                    why: format!("Could not prove `0 <= {i} < N`."),
                    fix: format!("Guard or require `0 <= {i} && {i} < N`."),
                    goal: format!("0 <= {i} && {i} < N"),
                });
            }
            collect_trap_expr(module, meta, base, out, seen);
            collect_trap_expr(module, meta, index, out, seen);
            collect_trap_expr(module, meta, value, out, seen);
        }
        ExprKind::OpenSlab { bytes, .. } => {
            push_unique_site(out, seen, SiteFinding {
                span: e.span,
                category: "open-slab",
                detail: "`openSlab(...)`".into(),
                why: "`openSlab` performs runtime IBSL v1 header/stride validation that may trap on malformed bytes.".into(),
                fix: "Open the slab at the outer boundary and pass `SlabView<Row>` into `no-trap` kernels.".into(),
                goal: "avoid openSlab inside no-trap function".into(),
            });
            collect_trap_expr(module, meta, bytes, out, seen);
        }
        ExprKind::NewTypedArray { len, stack_promoted, .. } => {
            if !*stack_promoted {
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "alloc",
                    detail: "heap-allocated `new TypedArray(...)`".into(),
                    why: "Heap allocation may trap on OOM under `no-trap`.".into(),
                    fix: "Pass a caller-owned `TypedArray` parameter or use a constant-size outermost non-escaping scratch `<= 8 KB`.".into(),
                    goal: "zero heap allocation".into(),
                });
            }
            collect_trap_expr(module, meta, len, out, seen);
        }
        ExprKind::NewValueArray { initial_cap, .. } => {
            push_unique_site(out, seen, SiteFinding {
                span: e.span,
                category: "alloc",
                detail: "`new ValueArray(...)`".into(),
                why: "Growable `ValueArray` allocates heap memory and may trap on OOM.".into(),
                fix: "Use caller-owned `TypedArray` buffers or `FixedArray<T, N>` under `no-trap`.".into(),
                goal: "zero heap allocation".into(),
            });
            collect_trap_expr(module, meta, initial_cap, out, seen);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            push_unique_site(out, seen, SiteFinding {
                span: e.span,
                category: "alloc",
                detail: format!("`{}.push(...)`", meta.expr(module, arr)),
                why: "`ValueArray.push` may reallocate and trap on OOM.".into(),
                fix: "Write into a pre-allocated caller `TypedArray` with an explicit index cursor.".into(),
                goal: "zero heap allocation".into(),
            });
            collect_trap_expr(module, meta, arr, out, seen);
            collect_trap_expr(module, meta, value, out, seen);
        }
        ExprKind::ValueArrayPop { arr } => {
            push_unique_site(out, seen, SiteFinding {
                span: e.span,
                category: "bounds",
                detail: format!("`{}.pop()`", meta.expr(module, arr)),
                why: "`ValueArray.pop()` traps when the array is empty.".into(),
                fix: "Use an explicit `TypedArray` + stack-top `i32` cursor guarded by `top > 0`.".into(),
                goal: "non-empty pop".into(),
            });
            collect_trap_expr(module, meta, arr, out, seen);
        }
        ExprKind::SlabAtField { slab, index, unchecked, range, .. } => {
            if !*unchecked || range.is_some() || matches!(e.ty, Ty::StrSlice | Ty::BytesView) {
                let s = meta.expr(module, slab);
                let i = meta.expr(module, index);
                let why = if !*unchecked {
                    format!("Could not prove `0 <= {i} < {s}.length`.")
                } else {
                    "Ranged or string/bytes slab field load performs a runtime validation trap.".into()
                };
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "slab-bounds",
                    detail: format!("slab field read `{}`", meta.expr(module, e)),
                    why,
                    fix: format!("Prove `0 <= {i} < {s}.length` (and note ranged/slice slab columns trap on corrupt slabs)."),
                    goal: format!("0 <= {i} && {i} < {s}.length"),
                });
            }
            collect_trap_expr(module, meta, slab, out, seen);
            collect_trap_expr(module, meta, index, out, seen);
        }
        ExprKind::SlabRowRev { slab, index, unchecked } => {
            if !*unchecked {
                let s = meta.expr(module, slab);
                let i = meta.expr(module, index);
                push_unique_site(out, seen, SiteFinding {
                    span: e.span,
                    category: "slab-bounds",
                    detail: format!("`{s}.rowRev({i})`"),
                    why: format!("Could not prove `0 <= {i} < {s}.length`."),
                    fix: format!("Prove `0 <= {i} && {i} < {s}.length`."),
                    goal: format!("0 <= {i} && {i} < {s}.length"),
                });
            }
            collect_trap_expr(module, meta, slab, out, seen);
            collect_trap_expr(module, meta, index, out, seen);
        }
        ExprKind::Bin { left, right, .. } | ExprKind::Wrap64Bin { left, right, .. } => {
            collect_trap_expr(module, meta, left, out, seen);
            collect_trap_expr(module, meta, right, out, seen);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg) => collect_trap_expr(module, meta, arg, out, seen),
        ExprKind::Ternary { cond, then_expr, else_expr }
        | ExprKind::Quantifier { lo: cond, hi: then_expr, body: else_expr, .. } => {
            collect_trap_expr(module, meta, cond, out, seen);
            collect_trap_expr(module, meta, then_expr, out, seen);
            collect_trap_expr(module, meta, else_expr, out, seen);
        }
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                collect_trap_expr(module, meta, a, out, seen);
            }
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
        | ExprKind::FnRef(_)
        | ExprKind::ResultVal => {}
    }
}

/// Compute exact Tier-1 worst-case byte formulas for lowered `fmt`/`jsonFmt` write sequences
/// and attach them to `format-bounds` findings so agents never have to count static bytes by hand.
fn enrich_format_bounds_findings(
    module: &Module,
    func: &Function,
    meta: &PrettyMeta,
    out: &mut [SiteFinding],
) {
    let mut by_span: BTreeMap<u32, (String, String)> = BTreeMap::new();
    collect_fmt_formulas_stmts(module, func, meta, &func.body, &mut by_span);
    for f in out.iter_mut() {
        if f.category == "format-bounds"
            && let Some((buf_s, formula)) = by_span.get(&f.span)
        {
            f.why.push_str(&format!(
                " Exact worst-case bytes for this format sequence: `{formula}`."
            ));
            f.fix = format!(
                "For this format sequence, require `maxOut({buf_s}, {formula})` or guard `if ({buf_s}.length < {formula}) return -1;`."
            );
        }
    }
}

#[derive(Default)]
struct FmtChainAcc {
    buf_s: String,
    init_offset: Option<String>,
    const_bytes: usize,
    var_terms: Vec<String>,
    spans: Vec<u32>,
}

fn fmt_step_cost(
    module: &Module,
    meta: &PrettyMeta,
    temp_exprs: &BTreeMap<LocalId, String>,
    kind: BufFormatKind,
    val: &Expr,
) -> (usize, Option<String>) {
    let val_name = |v: &Expr| -> String {
        if let ExprKind::Local(l) = v.kind
            && let Some(orig) = temp_exprs.get(&l)
        {
            return orig.clone();
        }
        meta.expr(module, v)
    };
    match kind {
        BufFormatKind::Bytes => match &val.kind {
            ExprKind::BytesLit(b) => (b.len(), None),
            _ => (0, Some(format!("{}.length", val_name(val)))),
        },
        BufFormatKind::I32Dec => (11, None),
        BufFormatKind::U32Dec => (10, None),
        BufFormatKind::F64Dec => (25, None),
        BufFormatKind::JsonStr => match &val.kind {
            ExprKind::BytesLit(b) => (2 + 6 * b.len(), None),
            _ => (2, Some(format!("6 * {}.length", val_name(val)))),
        },
    }
}

fn branch_single_fmt_write(
    stmts: &[Stmt],
    cursor: LocalId,
) -> Option<(BufFormatKind, &Expr, &Expr, u32)> {
    if stmts.len() != 1 {
        return None;
    }
    if let Stmt::Assign { local, value, .. } = &stmts[0]
        && *local == cursor
        && let ExprKind::BufFormatWrite {
            kind,
            buf,
            offset,
            value: fval,
            ..
        } = &value.kind
        && matches!(offset.kind, ExprKind::Local(ol) if ol == cursor)
    {
        return Some((*kind, buf, fval, value.span));
    }
    None
}

fn format_chain_expr(acc: &FmtChainAcc) -> String {
    let mut parts: Vec<String> = Vec::new();
    if let Some(init) = &acc.init_offset
        && init != "0"
    {
        parts.push(init.clone());
    }
    if acc.const_bytes > 0 || (parts.is_empty() && acc.var_terms.is_empty()) {
        parts.push(acc.const_bytes.to_string());
    }
    parts.extend(acc.var_terms.iter().cloned());
    parts.join(" + ")
}

fn collect_fmt_formulas_stmts(
    module: &Module,
    func: &Function,
    meta: &PrettyMeta,
    stmts: &[Stmt],
    by_span: &mut BTreeMap<u32, (String, String)>,
) {
    let mut temp_exprs: BTreeMap<LocalId, String> = BTreeMap::new();
    let mut init_offsets: BTreeMap<LocalId, String> = BTreeMap::new();
    let mut chains: BTreeMap<LocalId, FmtChainAcc> = BTreeMap::new();

    for s in stmts {
        match s {
            Stmt::Let { local, init, .. } => {
                let lname = func.locals[local.0 as usize].name.as_str();
                if lname.starts_with("__fmt_v") || lname.starts_with("__fmt_buf") {
                    temp_exprs.insert(*local, meta.expr(module, init));
                }
                if lname.starts_with("__fmt_p") {
                    let init_s = match &init.kind {
                        ExprKind::Cast { arg, .. } => meta.expr(module, arg),
                        _ => meta.expr(module, init),
                    };
                    init_offsets.insert(*local, init_s);
                }
            }
            Stmt::Assign { local, value, .. } => {
                if let ExprKind::BufFormatWrite {
                    kind,
                    buf,
                    offset,
                    value: fval,
                    ..
                } = &value.kind
                    && matches!(offset.kind, ExprKind::Local(ol) if ol == *local)
                {
                    let buf_s = if let ExprKind::Local(bl) = buf.kind
                        && let Some(orig) = temp_exprs.get(&bl)
                    {
                        orig.clone()
                    } else {
                        meta.expr(module, buf)
                    };
                    let entry = chains.entry(*local).or_insert_with(|| FmtChainAcc {
                        buf_s,
                        init_offset: init_offsets
                            .get(local)
                            .cloned()
                            .or_else(|| Some(func.locals[local.0 as usize].name.clone())),
                        ..Default::default()
                    });
                    let (cb, vt) = fmt_step_cost(module, meta, &temp_exprs, *kind, fval);
                    entry.const_bytes += cb;
                    if let Some(t) = vt {
                        entry.var_terms.push(t);
                    }
                    entry.spans.push(value.span);
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                let mut handled = false;
                if let [Stmt::Assign { local: cursor, .. }] = then_body.as_slice()
                    && let Some((tk, tbuf, tval, tspan)) = branch_single_fmt_write(then_body, *cursor)
                    && let Some((ek, _, eval, espan)) = branch_single_fmt_write(else_body, *cursor)
                {
                    let (tc, tv) = fmt_step_cost(module, meta, &temp_exprs, tk, tval);
                    let (ec, ev) = fmt_step_cost(module, meta, &temp_exprs, ek, eval);
                    if tv.is_none() && ev.is_none() {
                        let buf_s = if let ExprKind::Local(bl) = tbuf.kind
                            && let Some(orig) = temp_exprs.get(&bl)
                        {
                            orig.clone()
                        } else {
                            meta.expr(module, tbuf)
                        };
                        let entry = chains.entry(*cursor).or_insert_with(|| FmtChainAcc {
                            buf_s,
                            init_offset: init_offsets
                                .get(cursor)
                                .cloned()
                                .or_else(|| Some(func.locals[cursor.0 as usize].name.clone())),
                            ..Default::default()
                        });
                        entry.const_bytes += tc.max(ec);
                        entry.spans.push(tspan);
                        entry.spans.push(espan);
                        handled = true;
                    }
                }
                if !handled {
                    collect_fmt_formulas_stmts(module, func, meta, then_body, by_span);
                    collect_fmt_formulas_stmts(module, func, meta, else_body, by_span);
                }
            }
            Stmt::While { body, .. } => {
                collect_fmt_formulas_stmts(module, func, meta, body, by_span);
            }
            Stmt::ForCounted(cf) => {
                collect_fmt_formulas_stmts(module, func, meta, &cf.body, by_span);
            }
            Stmt::SwitchUnion {
                arms,
                default_body,
                ..
            } => {
                for a in arms {
                    collect_fmt_formulas_stmts(module, func, meta, &a.body, by_span);
                }
                collect_fmt_formulas_stmts(module, func, meta, default_body, by_span);
            }
            Stmt::SwitchInt {
                arms,
                default_body,
                ..
            } => {
                for (_, b) in arms {
                    collect_fmt_formulas_stmts(module, func, meta, b, by_span);
                }
                collect_fmt_formulas_stmts(module, func, meta, default_body, by_span);
            }
            _ => {}
        }
    }

    for acc in chains.values() {
        let formula = format_chain_expr(acc);
        for &sp in &acc.spans {
            by_span.insert(sp, (acc.buf_s.clone(), formula.clone()));
        }
    }
}

