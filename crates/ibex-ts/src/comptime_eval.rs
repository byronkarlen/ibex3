//! Post-monomorphization fenced `bit-exact` compile-time table evaluator (`LLP 0020.019 §3.1C`).
//!
//! Evaluates `comptime{U8,I32,U32,F64}Table(len, fill)` builders over a strictly fenced,
//! auditable, `bit-exact` pure subset of `TypedIR` (zero new crate dependencies), freezes the
//! resulting buffer into `ExprKind::ConstTable`, verifies optional `assertTableRange(lo, hi)`
//! declarations, and marks comptime-only non-exported helpers `is_comptime_only = true` so
//! `dead_prune` strips 100% of builder code even under `PruneRoots::EntryAll`.
//!
//! @ref LLP 0020.019#31-pillar-1--sealed-rom-consttables-call-site-forall-discharge--fenced-comptime

use std::collections::BTreeSet;

use crate::diag::DiagBag;
use crate::ir::*;
use crate::comptime_interp::{EvalErr, eval_builder};
use crate::types::{FnId, TaKind, Ty};

pub(crate) const MAX_COMPTIME_TABLE_BYTES: usize = 256 * 1024;
pub(crate) const MAX_COMPTIME_MODULE_BYTES: usize = 1024 * 1024;

/// Run post-monomorphization `comptime*Table` evaluation across `module`.
pub(crate) fn eval_comptime_tables(module: &mut Module, diags: &mut DiagBag) {
    let mut comptime_roots: Vec<FnId> = Vec::new();
    for g in &module.globals {
        if let ExprKind::ComptimeTable { fill_fn, .. } = g.init.kind {
            comptime_roots.push(fill_fn);
        }
    }
    if comptime_roots.is_empty() {
        return;
    }

    // Collect every function transitively reachable from `comptime` builders BEFORE folding.
    let comptime_reachable = collect_reachable_fns(module, &comptime_roots);

    // Evaluate `ComptimeTable` globals in declaration order so later builders can read earlier ROM tables.
    let mut total_rom_bytes: usize = 0;
    let ng = module.globals.len();
    for gi in 0..ng {
        let (kind, len, fill_fn, assert_range, span) = match module.globals[gi].init.kind {
            ExprKind::ComptimeTable {
                kind,
                len,
                fill_fn,
                assert_range,
            } => (kind, len, fill_fn, assert_range, module.globals[gi].init.span),
            _ => continue,
        };
        let elem_bytes = ta_elem_bytes(kind);
        let byte_size = (len as usize).saturating_mul(elem_bytes);
        total_rom_bytes = total_rom_bytes.saturating_add(byte_size);
        if total_rom_bytes > MAX_COMPTIME_MODULE_BYTES {
            diags.error(
                "IBX1150",
                span,
                format!(
                    "Total `comptime` ROM table size ({total_rom_bytes} bytes) exceeds 1 MiB module cap"
                ),
                "Compile-time frozen ROM tables are capped at 1 MiB per module to protect `.rodata`/`.wasm`/`.ibc` size (`LLP 0020.019 §3.1C`).",
                "Reduce table lengths or pack values into narrower `u8`/`i32` tables.",
            );
            continue;
        }

        // Validate fenced `bit-exact` pure IR subset across `fill_fn` and all transitive callees.
        let mut visited = BTreeSet::new();
        let before_errs = diags.len();
        validate_comptime_fn(module, fill_fn, &mut visited, diags);
        if diags.len() > before_errs {
            // Replace with zeroed table so downstream passes never see `ComptimeTable`.
            module.globals[gi].init =
                Expr::unbranded(Ty::TypedArray(kind), span, ExprKind::ConstTable(zero_table(kind, len)));
            continue;
        }

        match eval_builder(module, gi, kind, len, fill_fn, span) {
            Ok(data) => {
                if let Some((lo, hi)) = assert_range {
                    check_const_table_range(&data, lo, hi, span, diags);
                }
                module.globals[gi].init =
                    Expr::unbranded(Ty::TypedArray(kind), span, ExprKind::ConstTable(data));
            }
            Err(EvalErr { span: esp, msg }) => {
                diags.error(
                    "IBX1150",
                    esp,
                    format!("`comptime` table builder failed: {msg}"),
                    "Compile-time table builders must terminate within fuel without trapping (`LLP 0020.019 §3.1C`).",
                    "Fix the trap, contract failure, or loop bound inside the `comptime` builder.",
                );
                module.globals[gi].init = Expr::unbranded(
                    Ty::TypedArray(kind),
                    span,
                    ExprKind::ConstTable(zero_table(kind, len)),
                );
            }
        }
    }

    // Mark non-exported functions reachable ONLY from `comptime` builders as `is_comptime_only = true`
    // so `dead_prune` strips 100% of builder code even under `PruneRoots::EntryAll` (`LLP 0020.019 §3.1C`).
    let mut runtime_roots: Vec<FnId> = Vec::new();
    for (fi, f) in module.functions.iter().enumerate() {
        let fid = FnId(fi as u32);
        if f.exported || (!f.name.starts_with("ibxm_") && !comptime_reachable.contains(&fid)) {
            runtime_roots.push(fid);
        }
    }
    for g in &module.globals {
        collect_expr_fn_refs(&g.init, &mut runtime_roots);
    }
    let runtime_reachable = collect_reachable_fns(module, &runtime_roots);
    for &fid in &comptime_reachable {
        let f = &mut module.functions[fid.0 as usize];
        if !f.exported && !runtime_reachable.contains(&fid) {
            f.is_comptime_only = true;
        }
    }
}

/// Check that every element of an integer `ConstTableData` lies within `[lo, hi]`, emitting `IBX1151`.
pub(crate) fn check_const_table_range(
    data: &ConstTableData,
    lo: i128,
    hi: i128,
    span: u32,
    diags: &mut DiagBag,
) {
    let violation: Option<(usize, i128)> = match data {
        ConstTableData::I32(v) => v
            .iter()
            .enumerate()
            .find_map(|(i, &x)| ((x as i128) < lo || (x as i128) > hi).then_some((i, x as i128))),
        ConstTableData::U32(v) => v
            .iter()
            .enumerate()
            .find_map(|(i, &x)| ((x as i128) < lo || (x as i128) > hi).then_some((i, x as i128))),
        ConstTableData::U8(v) => v
            .iter()
            .enumerate()
            .find_map(|(i, &x)| ((x as i128) < lo || (x as i128) > hi).then_some((i, x as i128))),
        ConstTableData::F32(_) | ConstTableData::F64(_) => {
            diags.error(
                "IBX1151",
                span,
                "`assertTableRange` only supports integer constant tables (`i32`/`u32`/`u8`)",
                "Element-range invariants apply to integer ROM tables.",
                "Use `i32Table`, `u32Table`, `u8Table`, or their `comptime*Table` equivalents.",
            );
            return;
        }
    };
    if let Some((idx, val)) = violation {
        diags.error(
            "IBX1151",
            span,
            format!("`assertTableRange` failed: table[{idx}] = {val} is outside [{lo}, {hi}]"),
            "Every element of an asserted ROM table must satisfy `lo <= table[i] <= hi` at compile time (`LLP 0020.019 §3.1C`).",
            "Fix the table builder or widen the asserted range bounds.",
        );
    }
}

pub(crate) const fn ta_elem_bytes(kind: TaKind) -> usize {
    match kind {
        TaKind::U8 | TaKind::I8 => 1,
        TaKind::U16 | TaKind::I16 => 2,
        TaKind::I32 | TaKind::U32 | TaKind::F32 => 4,
        TaKind::F64 | TaKind::I64 | TaKind::U64 => 8,
    }
}

fn zero_table(kind: TaKind, len: u32) -> ConstTableData {
    let n = len as usize;
    match kind {
        TaKind::U8 => ConstTableData::U8(vec![0; n]),
        TaKind::I32 => ConstTableData::I32(vec![0; n]),
        TaKind::U32 => ConstTableData::U32(vec![0; n]),
        TaKind::F32 => ConstTableData::F32(vec![0.0; n]),
        _ => ConstTableData::F64(vec![0.0; n]),
    }
}

fn collect_reachable_fns(module: &Module, roots: &[FnId]) -> BTreeSet<FnId> {
    let mut visited = BTreeSet::new();
    let mut stack: Vec<FnId> = roots.to_vec();
    while let Some(fid) = stack.pop() {
        if !visited.insert(fid) {
            continue;
        }
        let mut refs = Vec::new();
        collect_stmts_fn_refs(&module.functions[fid.0 as usize].body, &mut refs);
        for r in refs {
            if !visited.contains(&r) {
                stack.push(r);
            }
        }
    }
    visited
}

fn collect_stmts_fn_refs(stmts: &[Stmt], out: &mut Vec<FnId>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => collect_expr_fn_refs(init, out),
            Stmt::Assign { value, .. } => collect_expr_fn_refs(value, out),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                collect_expr_fn_refs(buf, out);
                collect_expr_fn_refs(index, out);
                collect_expr_fn_refs(value, out);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_expr_fn_refs(cond, out);
                collect_stmts_fn_refs(then_body, out);
                collect_stmts_fn_refs(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_fn_refs(cond, out);
                collect_stmts_fn_refs(body, out);
            }
            Stmt::ForCounted(cf) => {
                collect_expr_fn_refs(&cf.init, out);
                collect_expr_fn_refs(&cf.limit, out);
                collect_stmts_fn_refs(&cf.body, out);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_stmts_fn_refs(&a.body, out);
                }
                collect_stmts_fn_refs(default_body, out);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                collect_expr_fn_refs(scrutinee, out);
                for (_, b) in arms {
                    collect_stmts_fn_refs(b, out);
                }
                collect_stmts_fn_refs(default_body, out);
            }
            Stmt::Return { value: Some(v), .. }
            | Stmt::ExprStmt { expr: v, .. }
            | Stmt::Contract { cond: v, .. } => collect_expr_fn_refs(v, out),
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_expr_fn_refs(a, out);
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Fail { .. } => {}
        }
    }
}

fn collect_expr_fn_refs(e: &Expr, out: &mut Vec<FnId>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            out.push(*callee);
            for a in args {
                collect_expr_fn_refs(a, out);
            }
        }
        ExprKind::FnRef(fid) => out.push(*fid),
        ExprKind::Closure { fn_id, captures } => {
            out.push(*fn_id);
            for c in captures {
                collect_expr_fn_refs(c, out);
            }
        }
        ExprKind::ComptimeTable { fill_fn, .. } => out.push(*fill_fn),
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. } => {
            collect_expr_fn_refs(left, out);
            collect_expr_fn_refs(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::Old(arg) => collect_expr_fn_refs(arg, out),
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            collect_expr_fn_refs(cond, out);
            collect_expr_fn_refs(then_expr, out);
            collect_expr_fn_refs(else_expr, out);
        }
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField { slab: buf, index, .. }
        | ExprKind::SlabRowRev { slab: buf, index, .. }
        | ExprKind::BinaryRead { buf, offset: index, .. }
        | ExprKind::SimdLoad { buf, index, .. }
        | ExprKind::ValueArrayPush { arr: buf, value: index } => {
            collect_expr_fn_refs(buf, out);
            collect_expr_fn_refs(index, out);
        }
        ExprKind::Subarray { base, start, end, .. }
        | ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::ParseF64 { buf: base, start, end, .. } => {
            collect_expr_fn_refs(base, out);
            collect_expr_fn_refs(start, out);
            collect_expr_fn_refs(end, out);
        }
        ExprKind::BufFormatWrite { buf, offset, value, .. }
        | ExprKind::FixedArrayWith { base: buf, index: offset, value, .. } => {
            collect_expr_fn_refs(buf, out);
            collect_expr_fn_refs(offset, out);
            collect_expr_fn_refs(value, out);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            collect_expr_fn_refs(val, out);
            collect_expr_fn_refs(lo, out);
            collect_expr_fn_refs(hi, out);
        }
        ExprKind::StructLit { fields, .. }
        | ExprKind::UnionLit { fields, .. }
        | ExprKind::FixedArrayLit { elems: fields, .. }
        | ExprKind::Math { args: fields, .. }
        | ExprKind::FloatBits { args: fields, .. }
        | ExprKind::SimdOp { args: fields, .. }
        | ExprKind::StrOp { args: fields, .. }
        | ExprKind::CallParam { args: fields, .. } => {
            for a in fields {
                collect_expr_fn_refs(a, out);
            }
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_expr_fn_refs(lo, out);
            collect_expr_fn_refs(hi, out);
            collect_expr_fn_refs(body, out);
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
        | ExprKind::ResultVal => {}
    }
}

// ---------------------------------------------------------------------------
// Strict fenced `bit-exact` pure subset validation (`IBX1152`)
// ---------------------------------------------------------------------------

fn validate_comptime_fn(
    module: &Module,
    fid: FnId,
    visited: &mut BTreeSet<FnId>,
    diags: &mut DiagBag,
) {
    if !visited.insert(fid) {
        return;
    }
    let f = &module.functions[fid.0 as usize];
    validate_comptime_stmts(module, &f.body, visited, diags);
}

fn validate_comptime_stmts(
    module: &Module,
    stmts: &[Stmt],
    visited: &mut BTreeSet<FnId>,
    diags: &mut DiagBag,
) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => validate_comptime_expr(module, init, visited, diags),
            Stmt::Assign { value, .. } => validate_comptime_expr(module, value, visited, diags),
            Stmt::IndexAssign { buf, index, value, .. } => {
                validate_comptime_expr(module, buf, visited, diags);
                validate_comptime_expr(module, index, visited, diags);
                validate_comptime_expr(module, value, visited, diags);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                validate_comptime_expr(module, cond, visited, diags);
                validate_comptime_stmts(module, then_body, visited, diags);
                validate_comptime_stmts(module, else_body, visited, diags);
            }
            Stmt::While { cond, body, .. } => {
                validate_comptime_expr(module, cond, visited, diags);
                validate_comptime_stmts(module, body, visited, diags);
            }
            Stmt::ForCounted(cf) => {
                validate_comptime_expr(module, &cf.init, visited, diags);
                validate_comptime_expr(module, &cf.limit, visited, diags);
                validate_comptime_stmts(module, &cf.body, visited, diags);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    validate_comptime_stmts(module, &a.body, visited, diags);
                }
                validate_comptime_stmts(module, default_body, visited, diags);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                validate_comptime_expr(module, scrutinee, visited, diags);
                for (_, b) in arms {
                    validate_comptime_stmts(module, b, visited, diags);
                }
                validate_comptime_stmts(module, default_body, visited, diags);
            }
            Stmt::Return { value: Some(v), .. }
            | Stmt::ExprStmt { expr: v, .. }
            | Stmt::Contract { cond: v, .. } => validate_comptime_expr(module, v, visited, diags),
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Fail { .. } => {}
            Stmt::Print { span, .. } => {
                reject_comptime(*span, "`console.log` / `print`", diags);
            }
            Stmt::BinaryWrite { span, .. } => {
                reject_comptime(*span, "binary codec writes (`write*LE`/`BE`)", diags);
            }
            Stmt::SimdStore { span, .. } => {
                reject_comptime(*span, "SIMD vector stores", diags);
            }
            Stmt::Sha256CompressBlock { span, .. } => {
                reject_comptime(*span, "`sha256CompressBlock`", diags);
            }
        }
    }
}

fn reject_comptime(span: u32, what: &str, diags: &mut DiagBag) {
    diags.error(
        "IBX1152",
        span,
        format!("{what} is outside the fenced `bit-exact` `comptime` builder subset (`LLP 0020.019 §3.1C`)"),
        "Compile-time table builders are fenced to strictly bit-exact, side-effect-free pure operations so baked ROM bytes match Stock Node bit-for-bit.",
        "Use integer/bit-exact f64 arithmetic, TypedArray/BytesLit/ConstTable indexing, and pure loops/helpers.",
    );
}

fn validate_comptime_expr(
    module: &Module,
    e: &Expr,
    visited: &mut BTreeSet<FnId>,
    diags: &mut DiagBag,
) {
    match &e.kind {
        ExprKind::Global(gid) => {
            let g = &module.globals[gid.0 as usize];
            if !g.is_const {
                reject_comptime(
                    e.span,
                    &format!("reading mutable global `{}`", g.name),
                    diags,
                );
            }
        }
        ExprKind::Math { op, args } => {
            if !op.is_bit_exact() {
                reject_comptime(
                    e.span,
                    "non-bit-exact transcendental (`Math.sin/cos/tan/exp/log/pow`)",
                    diags,
                );
            }
            for a in args {
                validate_comptime_expr(module, a, visited, diags);
            }
        }
        ExprKind::Call { callee, args } => {
            for a in args {
                validate_comptime_expr(module, a, visited, diags);
            }
            validate_comptime_fn(module, *callee, visited, diags);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. } => {
            validate_comptime_expr(module, left, visited, diags);
            validate_comptime_expr(module, right, visited, diags);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            validate_comptime_expr(module, arg, visited, diags);
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            validate_comptime_expr(module, cond, visited, diags);
            validate_comptime_expr(module, then_expr, visited, diags);
            validate_comptime_expr(module, else_expr, visited, diags);
        }
        ExprKind::IndexGet { buf, index, .. } => {
            validate_comptime_expr(module, buf, visited, diags);
            validate_comptime_expr(module, index, visited, diags);
        }
        ExprKind::Subarray { base, start, end, .. }
        | ExprKind::StrSlice { base, start, end, .. } => {
            validate_comptime_expr(module, base, visited, diags);
            validate_comptime_expr(module, start, visited, diags);
            validate_comptime_expr(module, end, visited, diags);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            validate_comptime_expr(module, val, visited, diags);
            validate_comptime_expr(module, lo, visited, diags);
            validate_comptime_expr(module, hi, visited, diags);
        }
        ExprKind::FixedArrayWith { base, index, value, .. } => {
            validate_comptime_expr(module, base, visited, diags);
            validate_comptime_expr(module, index, visited, diags);
            validate_comptime_expr(module, value, visited, diags);
        }
        ExprKind::StructLit { fields, .. }
        | ExprKind::UnionLit { fields, .. }
        | ExprKind::FixedArrayLit { elems: fields, .. }
        | ExprKind::FloatBits { args: fields, .. }
        | ExprKind::StrOp { args: fields, .. } => {
            for a in fields {
                validate_comptime_expr(module, a, visited, diags);
            }
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            validate_comptime_expr(module, lo, visited, diags);
            validate_comptime_expr(module, hi, visited, diags);
            validate_comptime_expr(module, body, visited, diags);
        }
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitBool(_)
        | ExprKind::Local(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_) => {}
        ExprKind::SlabAtField { .. }
        | ExprKind::SlabRowRev { .. }
        | ExprKind::OpenSlab { .. } => reject_comptime(e.span, "`SlabView` operations", diags),
        ExprKind::NewValueArray { .. }
        | ExprKind::ValueArrayPush { .. }
        | ExprKind::ValueArrayPop { .. }
        | ExprKind::ValueArrayClear { .. } => {
            reject_comptime(e.span, "`ValueArray` operations", diags);
        }
        ExprKind::BinaryRead { .. } => {
            reject_comptime(e.span, "binary codec reads (`read*LE`/`BE`)", diags);
        }
        ExprKind::BufFormatWrite { .. } => {
            reject_comptime(e.span, "buffer format writes (`fmt`/`jsonFmt`/`write*`)", diags);
        }
        ExprKind::ParseF64 { .. } => reject_comptime(e.span, "`parseF64`", diags),
        ExprKind::SimdLoad { .. } | ExprKind::SimdOp { .. } => {
            reject_comptime(e.span, "SIMD operations", diags);
        }
        ExprKind::FnRef(_)
        | ExprKind::Closure { .. }
        | ExprKind::CallParam { .. }
        | ExprKind::ComptimeTable { .. }
        | ExprKind::Old(_)
        | ExprKind::ResultVal => {
            reject_comptime(e.span, "unsupported non-value expression", diags);
        }
    }
}

