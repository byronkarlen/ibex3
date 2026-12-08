//! Structured AI-agent repair packets (v2 — `LLP 0020.006 §4`), stable obligation IDs,
//! context-/brand-aware IR pretty-printing, honest DBM+Farkas CTIs, block-validated
//! `insertAt` spans, 1-round template Houdini, and `facts --at <line>` inspection.
//!
//! @ref LLP 0020.006#4-milestone-c--agent-grade-repairpacket-v2 — RepairPacket v2

use std::collections::BTreeSet;
use std::fmt::Write as _;

use crate::diag::push_json_str;
use crate::ir::*;
use crate::repair_cti::{GoalCheck, build_buf_counter_dbm, is_valid_ts_patch};
use crate::trap::sha256_hex;
use crate::types::{SymId, Ty, TypeArena};
use crate::verify_dbm::{
    Dbm, I32_MAX_128, I32_MIN_128, I53_MAX_128, I53_MIN_128, I64_MAX_128, I64_MIN_128,
    U32_MAX_128, U64_MAX_128,
};
use crate::verify_farkas::LinFactStore;
use crate::verify_t1::{FnVarMap, FnVerifier, LinVal, ObligationStatus};
use crate::verify_t1_eval::{
    check_ensures_cond, e_cond_mentions_result, eval_interval, eval_lin_expr, expr_is_domain_limit,
    refine_cond,
};

/// Stable semantic obligation ID independent of line numbers (`OB-<8 hex chars>`).
pub fn stable_obligation_id(fn_name: &str, kind: &str, label: &str, goal: &str) -> String {
    let raw = format!("{fn_name}|{kind}|{label}|{goal}");
    let h = sha256_hex(raw.as_bytes());
    format!("OB-{}", &h[..8])
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum RepairClass {
    ReachableCounterexample,
    AbstractCounterexample,
    InvariantTooStrong,
    InvariantTooWeak,
    DomainLimit,
    NoCounterexampleFound,
}

impl RepairClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ReachableCounterexample => "reachable_counterexample",
            Self::AbstractCounterexample => "abstract_counterexample",
            Self::InvariantTooStrong => "invariant_too_strong",
            Self::InvariantTooWeak => "invariant_too_weak",
            Self::DomainLimit => "domain_limit",
            Self::NoCounterexampleFound => "no_counterexample_found",
        }
    }
}

/// Exact byte-offset insertion anchor for mechanical splicing by AI agents (`LLP 0020.006 §4.4`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct PatchAnchor {
    pub start: u32,
    pub end: u32,
    pub line: u32,
    pub col: u32,
}

#[derive(Clone, Debug)]
pub struct RepairPatch {
    pub edit_class: &'static str, // "add_invariant" | "add_guard" | "strengthen_requires"
    pub patch: String,
    pub rationale: String,
    pub insert_at: Option<PatchAnchor>,
    pub insert_file: Option<String>,
}

#[derive(Clone, Debug)]
pub struct RepairPacket {
    pub obligation_id: String,
    pub file: String,
    pub fn_name: String,
    pub kind: &'static str,
    pub line: u32,
    pub col: u32,
    pub goal: String,
    pub classification: RepairClass,
    pub known_facts: Vec<String>,
    pub missing_bridge: String,
    pub vertex: Vec<(String, i128)>,
    pub suggested_patches: Vec<RepairPatch>,
}

/// Abstract DBM state snapshot at a source line for `ibex3c --ibx --facts-at [file:]<line>`.
#[derive(Clone, Debug)]
pub struct LineFacts {
    pub file: String,
    pub fn_name: String,
    pub line: u32,
    pub facts: Vec<String>,
}

/// Per-function metadata threaded into `FnVerifier` for `RepairPacket` v2 pretty-printing,
/// brand-aware early returns, free-variable `requires` filtering, and `insertAt` spans.
pub(crate) struct FnPacketMeta<'a> {
    pub local_brands: &'a [Option<SymId>],
    pub global_names: &'a [String],
    pub global_brands: &'a [Option<SymId>],
    pub fn_names: &'a [String],
    pub fn_ret_brands: &'a [Option<SymId>],
    pub types: &'a TypeArena,
    pub ret_brand_alias: Option<&'a str>,
    pub ret_is_branded: bool,
    pub fn_no_trap: bool,
    pub req_allowed_idents: &'a BTreeSet<String>,
    pub requires_exprs: &'a [Expr],
    pub fn_body_open_brace_end: u32,
    pub suppress_code_patches: bool,
}

/// Context for pretty-printing `TypedIR` expressions into valid `.ibx.ts` syntax.
pub(crate) struct PrettyCtx<'a> {
    pub local_names: &'a [String],
    pub local_brands: &'a [Option<SymId>],
    pub global_names: &'a [String],
    pub global_brands: &'a [Option<SymId>],
    pub fn_names: &'a [String],
    pub fn_ret_brands: &'a [Option<SymId>],
    pub types: &'a TypeArena,
}

impl<'a> FnPacketMeta<'a> {
    pub(crate) fn pretty_ctx(&self, local_names: &'a [String]) -> PrettyCtx<'a> {
        PrettyCtx {
            local_names,
            local_brands: self.local_brands,
            global_names: self.global_names,
            global_brands: self.global_brands,
            fn_names: self.fn_names,
            fn_ret_brands: self.fn_ret_brands,
            types: self.types,
        }
    }
}

/// Anchor + scope configuration for building one `RepairPacket` v2.
pub(crate) struct PacketBuildCtx<'a> {
    pub file: &'a str,
    pub fn_name: &'a str,
    pub ret_ty: Ty,
    pub ret_range: Option<(i128, i128)>,
    pub ret_brand_alias: Option<&'a str>,
    pub ret_is_branded: bool,
    pub fn_no_trap: bool,
    pub facts: &'a LinFactStore,
    pub in_loop: bool,
    pub guard_anchor: Option<PatchAnchor>,
    pub req_anchor: Option<PatchAnchor>,
    pub inv_anchor: Option<PatchAnchor>,
    pub req_allowed_idents: Option<&'a BTreeSet<String>>,
    pub requires_exprs: &'a [Expr],
    pub override_obligation_id: Option<&'a str>,
    pub override_vertex: Option<&'a [i128]>,
    pub goal_check: Option<GoalCheck<'a>>,
    pub allow_code_patches: bool,
    pub is_refuted: bool,
    pub path_is_opaque: bool,
}

/// Pretty-print a `TypedIR` expression as valid `.ibx.ts` source syntax.
/// When `unbrand_scalars` is `true`, branded scalar leaves/fields/calls are wrapped in
/// `unbrand(...)` so generated guards/bridges never trigger `IBX1045`.
pub(crate) fn pretty_ir_expr(e: &Expr, ctx: &PrettyCtx<'_>, unbrand_scalars: bool) -> String {
    let wrap_brand = |s: String, has_brand: bool| -> String {
        if unbrand_scalars && has_brand {
            format!("unbrand({s})")
        } else {
            s
        }
    };
    match &e.kind {
        ExprKind::Local(l) => {
            let name = ctx
                .local_names
                .get(l.0 as usize)
                .cloned()
                .unwrap_or_else(|| format!("v{}", l.0));
            let branded = e.brand.is_some()
                || ctx.local_brands.get(l.0 as usize).copied().flatten().is_some();
            wrap_brand(name, branded)
        }
        ExprKind::Global(g) => {
            let name = ctx
                .global_names
                .get(g.0 as usize)
                .cloned()
                .unwrap_or_else(|| format!("g{}", g.0));
            let branded = e.brand.is_some()
                || ctx.global_brands.get(g.0 as usize).copied().flatten().is_some();
            wrap_brand(name, branded)
        }
        ExprKind::LitI32(v) => v.to_string(),
        ExprKind::LitU32(v) => format!("u32({v})"),
        ExprKind::LitI53(v) => format!("i53({v})"),
        ExprKind::LitF64(v) => {
            let s = format!("{v:?}");
            if s.contains('.') || s.contains('e') || s.contains('E') {
                s
            } else {
                format!("{s}.0")
            }
        }
        ExprKind::LitBool(b) => if *b { "true" } else { "false" }.to_owned(),
        ExprKind::RangedCheck { expr, .. } => pretty_ir_expr(expr, ctx, unbrand_scalars),
        ExprKind::Un { op, arg } => match op {
            UnOp::Neg => format!("(-{})", pretty_ir_expr(arg, ctx, true)),
            UnOp::Not => format!("(!{})", pretty_ir_expr(arg, ctx, false)),
            UnOp::BitNot => format!("(~{})", pretty_ir_expr(arg, ctx, true)),
        },
        ExprKind::I53Bin { op, left, right, .. } => {
            let l = pretty_ir_expr(left, ctx, true);
            let r = pretty_ir_expr(right, ctx, true);
            let sym = bin_op_str(*op);
            format!("({l} {sym} {r})")
        }
        ExprKind::Bin { op, left, right } => {
            if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul)
                && matches!(left.ty, Ty::I32 | Ty::U32)
            {
                let l = pretty_ir_expr(left, ctx, true);
                let r = pretty_ir_expr(right, ctx, true);
                return match (left.ty, op) {
                    (Ty::U32, BinOp::Add) => format!("(({l} + {r}) >>> 0)"),
                    (Ty::U32, BinOp::Sub) => format!("(({l} - {r}) >>> 0)"),
                    (Ty::U32, BinOp::Mul) => format!("(Math.imul({l}, {r}) >>> 0)"),
                    (_, BinOp::Add) => format!("(({l} + {r}) | 0)"),
                    (_, BinOp::Sub) => format!("(({l} - {r}) | 0)"),
                    _ => format!("Math.imul({l}, {r})"),
                };
            }
            let unb = !matches!(op, BinOp::And | BinOp::Or);
            let l = pretty_ir_expr(left, ctx, unb);
            let r = pretty_ir_expr(right, ctx, unb);
            let sym = bin_op_str(*op);
            format!("({l} {sym} {r})")
        }
        ExprKind::IntDiv { op, left, right, .. } => {
            let l = pretty_ir_expr(left, ctx, true);
            let r = pretty_ir_expr(right, ctx, true);
            let name = match op {
                IntDivOp::CheckedIdiv | IntDivOp::CheckedI53Div | IntDivOp::CheckedI64Div => "idiv",
                IntDivOp::CheckedImod | IntDivOp::CheckedI53Mod | IntDivOp::CheckedI64Mod => "imod",
                IntDivOp::CheckedUdiv | IntDivOp::CheckedU64Div => "udiv",
                IntDivOp::CheckedUmod | IntDivOp::CheckedU64Mod => "umod",
            };
            format!("{name}({l}, {r})")
        }
        ExprKind::Cast { to, arg, .. } => {
            if *to == arg.ty {
                return pretty_ir_expr(arg, ctx, unbrand_scalars);
            }
            let a = pretty_ir_expr(arg, ctx, true);
            match to {
                Ty::I32 => format!("i32({a})"),
                Ty::U32 => format!("u32({a})"),
                Ty::I53 => format!("i53({a})"),
                Ty::I64 => format!("i64({a})"),
                Ty::U64 => format!("u64({a})"),
                Ty::F64 => format!("f64({a})"),
                _ => a,
            }
        }
        ExprKind::FieldGet { base, struct_id, field_idx } => {
            let b = pretty_ir_expr(base, ctx, false);
            let fdef = &ctx.types.struct_def(*struct_id).fields[*field_idx];
            wrap_brand(format!("{b}.{}", fdef.name), fdef.brand.is_some())
        }
        ExprKind::UnionFieldGet { base, struct_id, field_idx, .. } => {
            let b = pretty_ir_expr(base, ctx, false);
            let fdef = &ctx.types.struct_def(*struct_id).fields[*field_idx];
            wrap_brand(format!("{b}.{}", fdef.name), fdef.brand.is_some())
        }
        ExprKind::SlabAtField { slab, struct_id, index, field_idx, .. } => {
            let s = pretty_ir_expr(slab, ctx, false);
            let i = pretty_ir_expr(index, ctx, true);
            let fdef = &ctx.types.struct_def(*struct_id).fields[*field_idx];
            wrap_brand(format!("{s}.at({i}).{}", fdef.name), fdef.brand.is_some())
        }
        ExprKind::IndexGet { buf, index, .. } => {
            format!("{}[{}]", pretty_ir_expr(buf, ctx, false), pretty_ir_expr(index, ctx, true))
        }
        ExprKind::BinaryRead { kind, buf, offset, .. } => {
            let helper = match kind {
                BinaryKind::U16 => "readU16LE",
                BinaryKind::I16 => "readI16LE",
                BinaryKind::I32 => "readI32LE",
                BinaryKind::U32 => "readU32LE",
                BinaryKind::I64 => "readI64LE",
                BinaryKind::U64 => "readU64LE",
                BinaryKind::F32 => "readF32LE",
                BinaryKind::F64 => "readF64LE",
                BinaryKind::U16BE => "readU16BE",
                BinaryKind::I16BE => "readI16BE",
                BinaryKind::I32BE => "readI32BE",
                BinaryKind::U32BE => "readU32BE",
                BinaryKind::I64BE => "readI64BE",
                BinaryKind::U64BE => "readU64BE",
                BinaryKind::F32BE => "readF32BE",
                BinaryKind::F64BE => "readF64BE",
            };
            format!(
                "{helper}({}, {})",
                pretty_ir_expr(buf, ctx, false),
                pretty_ir_expr(offset, ctx, true)
            )
        }
        ExprKind::BufFormatWrite { kind, buf, offset, value, .. } => {
            let h = match kind {
                BufFormatKind::Bytes => "writeBytes",
                BufFormatKind::I32Dec => "writeI32Dec",
                BufFormatKind::F64Dec => "writeF64Dec",
            };
            format!("{h}({}, {}, {})", pretty_ir_expr(buf, ctx, false), pretty_ir_expr(offset, ctx, true), pretty_ir_expr(value, ctx, true))
        }
        ExprKind::ParseF64 { buf, start, end, .. } => format!(
            "parseF64({}, {}, {})",
            pretty_ir_expr(buf, ctx, false), pretty_ir_expr(start, ctx, true), pretty_ir_expr(end, ctx, true)
        ),
        ExprKind::LengthGet { buf } => format!("{}.length", pretty_ir_expr(buf, ctx, false)),
        ExprKind::Call { callee, args } => {
            let fname = ctx
                .fn_names
                .get(callee.0 as usize)
                .map(String::as_str)
                .unwrap_or("fn");
            let a: Vec<String> = args.iter().map(|x| pretty_ir_expr(x, ctx, false)).collect();
            let branded = ctx
                .fn_ret_brands
                .get(callee.0 as usize)
                .copied()
                .flatten()
                .is_some();
            wrap_brand(format!("{fname}({})", a.join(", ")), branded)
        }
        ExprKind::Math { op, args } => {
            let a: Vec<String> = args.iter().map(|x| pretty_ir_expr(x, ctx, true)).collect();
            let m = match op {
                MathOp::Sqrt => "Math.sqrt",
                MathOp::Abs => "Math.abs",
                MathOp::Floor => "Math.floor",
                MathOp::Ceil => "Math.ceil",
                MathOp::Trunc => "Math.trunc",
                MathOp::Min => "Math.min",
                MathOp::Max => "Math.max",
                MathOp::Imul => "Math.imul",
                MathOp::Clz32 => "Math.clz32",
                MathOp::Fround => "Math.fround",
                MathOp::F64TotalCmp => "f64TotalCmp",
                MathOp::Sin => "Math.sin",
                MathOp::Cos => "Math.cos",
                MathOp::Tan => "Math.tan",
                MathOp::Exp => "Math.exp",
                MathOp::Log => "Math.log",
                MathOp::Pow => "Math.pow",
            };
            format!("{m}({})", a.join(", "))
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => format!(
            "({} ? {} : {})",
            pretty_ir_expr(cond, ctx, false),
            pretty_ir_expr(then_expr, ctx, unbrand_scalars),
            pretty_ir_expr(else_expr, ctx, unbrand_scalars)
        ),
        ExprKind::Clamp { val, lo, hi, .. } => format!(
            "clamp({}, {}, {})",
            pretty_ir_expr(val, ctx, true),
            pretty_ir_expr(lo, ctx, true),
            pretty_ir_expr(hi, ctx, true)
        ),
        ExprKind::ValueArrayPop { arr } => format!("{}.pop()", pretty_ir_expr(arr, ctx, false)),
        ExprKind::ValueArrayClear { arr } => format!("{}.clear()", pretty_ir_expr(arr, ctx, false)),
        ExprKind::Old(inner) => format!("old({})", pretty_ir_expr(inner, ctx, false)),
        ExprKind::ResultVal => "result".to_owned(),
        _ => "expr".to_owned(),
    }
}

fn bin_op_str(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Mod => "%",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::UShr => ">>>",
        BinOp::Eq => "===",
        BinOp::Neq => "!==",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
    }
}

/// Check whether a concrete vertex `vals` satisfies all recorded `LinFactStore` constraints.
pub(crate) fn vertex_satisfies_lin_facts(vals: &[i128], facts: &LinFactStore) -> bool {
    for ineq in &facts.facts {
        let mut lhs: i128 = 0;
        for (&v, &c) in &ineq.coeffs {
            let Some(&xv) = vals.get(v) else {
                return false;
            };
            let Some(next) = c.checked_mul(xv).and_then(|p| lhs.checked_add(p)) else {
                return false;
            };
            lhs = next;
        }
        if lhs > ineq.rhs {
            return false;
        }
    }
    for pg in &facts.prod_guards {
        let (Some(&len), Some(&rows), Some(&cols)) = (
            vals.get(pg.len_var),
            vals.get(pg.rows_var),
            vals.get(pg.cols_var),
        ) else {
            return false;
        };
        let Some(prod) = rows.checked_mul(cols) else {
            return false;
        };
        if len < prod {
            return false;
        }
    }
    true
}

/// True if `bridge` looks like valid executable TS boolean syntax (not a prose label,
/// fallback `expr` placeholder, or side-effecting user function call).
pub(crate) fn is_code_bridge(bridge: &str) -> bool {
    let s = bridge.trim();
    if s.is_empty() || s.contains("result") || s.contains("old(") {
        return false;
    }
    if matches!(s, "postcondition" | "assert" | "invariant" | "expr") {
        return false;
    }
    // Reject fallback `expr` placeholder tokens and any user function call `foo(...)`
    // (pure built-in casts/unbrand/Math are allowed) so `add_guard` never duplicates side effects.
    let bytes = s.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_alphabetic() || bytes[i] == b'_' || bytes[i] == b'$' {
            let start = i;
            let prev_is_dot = i > 0 && bytes[i - 1] == b'.';
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
            {
                i += 1;
            }
            let ident = &s[start..i];
            if !prev_is_dot && ident == "expr" {
                return false;
            }
            if i < bytes.len() && bytes[i] == b'(' && !is_pure_bridge_call(ident, prev_is_dot) {
                return false;
            }
        } else {
            i += 1;
        }
    }
    s.contains("<=")
        || s.contains(">=")
        || s.contains("===")
        || s.contains("!==")
        || s.contains('<')
        || s.contains('>')
        || s.contains("&&")
        || s.contains("||")
        || s.starts_with('!')
}

fn is_pure_bridge_call(ident: &str, after_dot: bool) -> bool {
    if after_dot {
        return matches!(
            ident,
            "min" | "max" | "abs" | "floor" | "ceil" | "trunc" | "sqrt" | "imul" | "clz32" | "fround" | "at"
        );
    }
    matches!(
        ident,
        "unbrand" | "brand" | "checkedBrand" | "clamp" | "i32" | "u32" | "i53" | "f64" | "idiv" | "imod" | "idiv53" | "imod53" | "udiv" | "umod" | "checkedDiv" | "checkedMod" | "f64TotalCmp"
    )
}

/// True iff every free root identifier in `bridge` is a function parameter or immutable global
/// (or a known Ibex TS pure builtin), so `requires(bridge)` is well-scoped at function entry.
pub(crate) fn bridge_idents_allowed_in_requires(
    bridge: &str,
    allowed: &BTreeSet<String>,
) -> bool {
    let bytes = bridge.as_bytes();
    let mut i = 0usize;
    let mut saw_ident = false;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_alphabetic() || b == b'_' || b == b'$' {
            let prev_is_dot = i > 0 && bytes[i - 1] == b'.';
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'$')
            {
                i += 1;
            }
            if prev_is_dot {
                continue;
            }
            let ident = &bridge[start..i];
            if matches!(
                ident,
                "true"
                    | "false"
                    | "Math"
                    | "unbrand"
                    | "brand"
                    | "checkedBrand"
                    | "clamp"
                    | "i32"
                    | "u32"
                    | "i53"
                    | "f64"
                    | "idiv"
                    | "imod"
                    | "idiv53"
                    | "imod53"
                    | "udiv"
                    | "umod"
                    | "checkedDiv"
                    | "checkedMod"
                    | "f64TotalCmp"
                    | "readU16LE"
                    | "readI16LE"
                    | "readI32LE"
                    | "readU32LE"
                    | "readF32LE"
                    | "readF64LE"
                    | "readU16BE"
                    | "readI16BE"
                    | "readI32BE"
                    | "readU32BE"
                    | "readF32BE"
                    | "readF64BE"
            ) {
                continue;
            }
            saw_ident = true;
            if !allowed.contains(ident) {
                return false;
            }
        } else {
            i += 1;
        }
    }
    saw_ident
}

/// Build a structured `RepairPacket` v2 directly from closed DBM + linear facts (zero SMT!).
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_repair_packet(
    ctx: &PacketBuildCtx<'_>,
    kind: &'static str,
    line: u32,
    col: u32,
    label: &str,
    goal: &str,
    state: &Dbm,
    counter_dbm: Option<&Dbm>,
    vmap: &FnVarMap,
    is_domain_limit: bool,
    missing_bridge: String,
    houdini_invs: Vec<String>,
) -> RepairPacket {
    let obligation_id = ctx
        .override_obligation_id
        .map(str::to_owned)
        .unwrap_or_else(|| stable_obligation_id(ctx.fn_name, kind, label, goal));
    let known_facts = state
        .format_invariants(&vmap.names)
        .into_iter()
        .filter(|s| !s.contains("__for_lim_"))
        .take(8)
        .collect();

    // Never emit a satisfying vertex, and keep `vertex` empty on `DomainLimit`.
    let extracted_vals: Option<Vec<i128>> = if is_domain_limit {
        None
    } else if let Some(ov) = ctx.override_vertex {
        Some(ov.to_vec())
    } else {
        counter_dbm.and_then(Dbm::extract_vertex)
    };
    let mut vertex = Vec::new();
    if let Some(vals) = &extracted_vals {
        for (i, &val) in vals.iter().enumerate().skip(1) {
            if let Some(name) = vmap.names.get(i)
                && !name.starts_with("__for_lim_")
            {
                vertex.push((name.clone(), val));
            }
            if vertex.len() >= 10 {
                break;
            }
        }
    }

    let classification = if is_domain_limit {
        RepairClass::DomainLimit
    } else if let Some(vals) = &extracted_vals
        && !vertex.is_empty()
    {
        if ctx.in_loop {
            if ctx.goal_check.and_then(|gc| gc.is_violated(vals, vmap)) == Some(false) {
                vertex.clear();
            }
            if ctx.is_refuted && kind == "invariant" {
                RepairClass::InvariantTooStrong
            } else {
                RepairClass::InvariantTooWeak
            }
        } else if ctx.path_is_opaque || (kind != "ensures" && !vertex_satisfies_lin_facts(vals, ctx.facts)) {
            RepairClass::AbstractCounterexample
        } else {
            let mut req_falsified = false;
            let mut req_opaque = false;
            for req in ctx.requires_exprs {
                match crate::repair_cti::eval_cond_at_vertex(req, vals, vmap) {
                    Some(true) => {}
                    Some(false) => {
                        req_falsified = true;
                        break;
                    }
                    None => req_opaque = true,
                }
            }
            if req_falsified {
                vertex.clear();
                RepairClass::AbstractCounterexample
            } else if req_opaque {
                RepairClass::AbstractCounterexample
            } else {
                match ctx.goal_check.map(|gc| gc.is_violated(vals, vmap)) {
                    Some(Some(true)) | None => RepairClass::ReachableCounterexample,
                    Some(Some(false)) => {
                        // Spurious abstract vertex concretely satisfies the goal; do not report a false CTI!
                        vertex.clear();
                        RepairClass::AbstractCounterexample
                    }
                    Some(None) => RepairClass::AbstractCounterexample,
                }
            }
        }
    } else {
        RepairClass::NoCounterexampleFound
    };

    let mut suggested_patches = Vec::new();
    let mk_file = |anchor: Option<PatchAnchor>| anchor.map(|_| ctx.file.to_owned());
    for inv in houdini_invs {
        let patch = if ctx.inv_anchor.is_some() {
            format!("\n    invariant({inv});")
        } else {
            format!("invariant({inv});")
        };
        if is_valid_ts_patch(&patch) {
            suggested_patches.push(RepairPatch {
                edit_class: "add_invariant",
                patch,
                rationale: "Inductive zone candidate verified by 1-round template Houdini.".to_owned(),
                insert_at: ctx.inv_anchor,
                insert_file: mk_file(ctx.inv_anchor),
            });
        }
    }
    if !is_domain_limit && ctx.allow_code_patches && is_code_bridge(&missing_bridge) {
        let early_ret = build_early_return(
            ctx.ret_ty,
            ctx.ret_range,
            ctx.ret_brand_alias,
            ctx.ret_is_branded,
        );
        let suppress_trapping_guard = ctx.fn_no_trap && early_ret.starts_with("fail(");
        let guard_patch = format!("if (!({missing_bridge})) {early_ret}");
        if kind != "invariant" && !suppress_trapping_guard && is_valid_ts_patch(&guard_patch) {
            suggested_patches.push(RepairPatch {
                edit_class: "add_guard",
                patch: guard_patch,
                rationale: "Runtime guard directly closes the missing relational fact.".to_owned(),
                insert_at: ctx.guard_anchor,
                insert_file: mk_file(ctx.guard_anchor),
            });
        }
        if !kind.starts_with("ranged")
            && let Some(allowed) = ctx.req_allowed_idents
            && bridge_idents_allowed_in_requires(&missing_bridge, allowed)
        {
            let patch = if ctx.req_anchor.is_some() {
                format!("\n    requires({missing_bridge});")
            } else {
                format!("requires({missing_bridge});")
            };
            if is_valid_ts_patch(&patch) {
                suggested_patches.push(RepairPatch {
                    edit_class: "strengthen_requires",
                    patch,
                    rationale:
                        "Precondition closes the obligation (WARNING: strengthens API contract)."
                            .to_owned(),
                    insert_at: ctx.req_anchor,
                    insert_file: mk_file(ctx.req_anchor),
                });
            }
        }
    }

    RepairPacket {
        obligation_id,
        file: ctx.file.to_owned(),
        fn_name: ctx.fn_name.to_owned(),
        kind,
        line,
        col,
        goal: goal.to_owned(),
        classification,
        known_facts,
        missing_bridge,
        vertex,
        suggested_patches,
    }
}

fn build_early_return(
    ret_ty: Ty,
    ret_range: Option<(i128, i128)>,
    ret_brand_alias: Option<&str>,
    ret_is_branded: bool,
) -> String {
    if ret_is_branded {
        if let Some(alias) = ret_brand_alias
            && ret_ty.is_numeric()
        {
            let inner = match (ret_ty, ret_range) {
                (Ty::I32, Some((lo, _))) => format!("{lo}"),
                (Ty::U32, Some((lo, _))) => format!("u32({lo})"),
                (Ty::I53, Some((lo, _))) => format!("i53({lo})"),
                (Ty::I32, None) => "0".to_owned(),
                (Ty::U32, None) => "u32(0)".to_owned(),
                (Ty::I53, None) => "i53(0)".to_owned(),
                (Ty::F64, _) => "0.0".to_owned(),
                _ => "0".to_owned(),
            };
            return format!("return brand<{alias}>({inner});");
        }
        return "fail(1, \"precondition failed\");".to_owned();
    }
    match (ret_ty, ret_range) {
        (Ty::I32, Some((lo, _))) => format!("return {lo};"),
        (Ty::U32, Some((lo, _))) => format!("return u32({lo});"),
        (Ty::I53, Some((lo, _))) => format!("return i53({lo});"),
        (Ty::Void, _) => "return;".to_owned(),
        (Ty::Bool, _) => "return false;".to_owned(),
        (Ty::I32, _) => "return -1;".to_owned(),
        (Ty::U32, _) => "return u32(0);".to_owned(),
        (Ty::I53, _) => "return i53(-1);".to_owned(),
        (Ty::F64, _) => "return -1.0;".to_owned(),
        (Ty::Struct(_) | Ty::Union(_), _) => "fail(1, \"precondition failed\");".to_owned(),
        _ => "fail(1, \"precondition failed\");".to_owned(),
    }
}

impl<'a> FnVerifier<'a> {
    pub(crate) fn make_anchor(&self, offset: u32) -> PatchAnchor {
        let (line, col) = self.diags.line_col(offset);
        PatchAnchor {
            start: offset,
            end: offset,
            line,
            col,
        }
    }

    pub(crate) fn pretty_expr(&self, e: &Expr, unbrand_scalars: bool) -> String {
        if let Some(meta) = self.packet_meta {
            pretty_ir_expr(e, &meta.pretty_ctx(self.local_names), unbrand_scalars)
        } else {
            "expr".to_owned()
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn push_repair_packet(
        &mut self,
        kind: &'static str,
        line: u32,
        col: u32,
        label: &str,
        goal: &str,
        state: &Dbm,
        counter_dbm: Option<&Dbm>,
        override_vertex: Option<&[i128]>,
        goal_check: Option<GoalCheck<'_>>,
        is_domain_limit: bool,
        missing_bridge: String,
        allow_code_patches: bool,
    ) {
        let suppress = self.packet_meta.is_some_and(|m| m.suppress_code_patches);
        let guard_anchor = if !suppress && self.cur_stmt_in_block {
            Some(self.make_anchor(self.cur_stmt_span))
        } else {
            None
        };
        let req_anchor = if suppress {
            None
        } else {
            self.packet_meta
                .map(|m| self.make_anchor(m.fn_body_open_brace_end))
        };
        let inv_anchor = if suppress {
            None
        } else {
            self.loop_body_open_brace_end.map(|off| self.make_anchor(off))
        };
        let allow_code_patches = allow_code_patches && !suppress;
        let (override_obligation_id, is_refuted) = self
            .obligations
            .last()
            .filter(|o| o.fn_name == self.fn_name && o.kind == kind && o.line == line && o.col == col)
            .map_or((None, false), |o| {
                (Some(o.id.as_str()), o.status == crate::verify_t1::ObligationStatus::Refuted)
            });
        let path_is_opaque = !is_refuted && self.has_opaque_branch;
        let ctx = PacketBuildCtx {
            file: self.diags.file(),
            fn_name: self.fn_name,
            ret_ty: self.ret_ty,
            ret_range: self.ret_range,
            ret_brand_alias: self.packet_meta.and_then(|m| m.ret_brand_alias),
            ret_is_branded: self.packet_meta.is_some_and(|m| m.ret_is_branded),
            fn_no_trap: self.packet_meta.is_some_and(|m| m.fn_no_trap),
            facts: &self.facts,
            in_loop: self.in_loop,
            guard_anchor,
            req_anchor,
            inv_anchor,
            req_allowed_idents: self.packet_meta.map(|m| m.req_allowed_idents),
            requires_exprs: self.packet_meta.map_or(&[], |m| m.requires_exprs),
            override_obligation_id,
            override_vertex,
            goal_check,
            allow_code_patches,
            is_refuted,
            path_is_opaque,
        };
        let pkt = build_repair_packet(
            &ctx,
            kind,
            line,
            col,
            label,
            goal,
            state,
            counter_dbm,
            self.vmap,
            is_domain_limit,
            missing_bridge,
            self.houdini_hints.clone(),
        );
        self.repair_packets.push(pkt);
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn emit_buf_residual(
        &mut self,
        kind: &'static str,
        label: &str,
        line: u32,
        col: u32,
        buf: &Expr,
        index: &Expr,
        width: u32,
        state: &Dbm,
    ) {
        let b_s = self.pretty_expr(buf, false);
        let i_s = self.pretty_expr(index, true);
        let (lo_str, hi_str) = match index.ty {
            Ty::U32 => (
                String::new(),
                if width == 1 {
                    format!("{i_s} < u32({b_s}.length)")
                } else {
                    format!("u32({width}) <= u32({b_s}.length) && {i_s} <= u32({b_s}.length) - u32({width})")
                },
            ),
            Ty::I53 => (
                format!("{i_s} >= i53(0)"),
                if width == 1 {
                    format!("{i_s} < i53({b_s}.length)")
                } else {
                    format!("i53({width}) <= i53({b_s}.length) && {i_s} <= i53({b_s}.length) - i53({width})")
                },
            ),
            _ => (
                format!("{i_s} >= 0"),
                if width == 1 {
                    format!("{i_s} < {b_s}.length")
                } else {
                    format!("{width} <= {b_s}.length && {i_s} <= {b_s}.length - {width}")
                },
            ),
        };
        let full_goal = if lo_str.is_empty() {
            hi_str.clone()
        } else {
            format!("{lo_str} && {hi_str}")
        };
        let cti = build_buf_counter_dbm(state, buf, index, width, self.vmap);
        let (cdbm, bridge) = match &cti {
            Some((d, lo_ok, hi_ok)) => {
                let b = match (*lo_ok || lo_str.is_empty(), *hi_ok) {
                    (false, false) => full_goal.clone(),
                    (true, false) => hi_str.clone(),
                    (false, true) => lo_str.clone(),
                    (true, true) => full_goal.clone(),
                };
                (Some(d), b)
            }
            None => (None, full_goal.clone()),
        };
        self.push_repair_packet(
            kind,
            line,
            col,
            label,
            &full_goal,
            state,
            cdbm,
            None,
            Some(GoalCheck::Bounds { buf, index, width }),
            expr_is_domain_limit(index),
            bridge,
            true,
        );
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn emit_i53_residual(
        &mut self,
        kind: &'static str,
        op: BinOp,
        ty: Ty,
        left: &Expr,
        right: &Expr,
        line: u32,
        col: u32,
        state: &Dbm,
    ) {
        let (tlo, thi) = match ty {
            Ty::I32 => (I32_MIN_128, I32_MAX_128),
            Ty::U32 => (0, U32_MAX_128),
            Ty::I53 => (I53_MIN_128, I53_MAX_128),
            Ty::I64 => (I64_MIN_128, I64_MAX_128),
            Ty::U64 => (0, U64_MAX_128),
            _ => (I53_MIN_128, I53_MAX_128),
        };
        let l_s = self.pretty_expr(left, true);
        let r_s = self.pretty_expr(right, true);
        let sym = bin_op_str(op);
        let goal = format!("{tlo} <= {l_s} {sym} {r_s} <= {thi}");
        let is_dl = op == BinOp::Mul || expr_is_domain_limit(left) || expr_is_domain_limit(right);
        let bridge = if matches!(ty, Ty::I32 | Ty::U32) && matches!(op, BinOp::Add | BinOp::Sub) {
            format!("i53({l_s}) {sym} i53({r_s}) >= i53({tlo}) && i53({l_s}) {sym} i53({r_s}) <= i53({thi})")
        } else {
            String::new()
        };
        let cdbm = crate::repair_cti::build_overflow_counter_dbm(state, op, ty, left, right, self.vmap);
        self.push_repair_packet(
            kind,
            line,
            col,
            "exact integer arithmetic",
            &goal,
            state,
            cdbm.as_ref(),
            None,
            Some(GoalCheck::Overflow { op, ty, left, right }),
            is_dl,
            bridge,
            !is_dl,
        );
    }

    pub(crate) fn emit_div_residual(
        &mut self,
        op: IntDivOp,
        left: &Expr,
        right: &Expr,
        line: u32,
        col: u32,
        state: &Dbm,
    ) {
        let l_s = self.pretty_expr(left, true);
        let r_s = self.pretty_expr(right, true);
        let mut cdbm: Option<Dbm> = None;
        let mut parts: Vec<String> = Vec::new();
        let r_iv = eval_interval(right, state, self.vmap);
        let zero_possible = !matches!(r_iv, Some((rl, rh)) if rl > 0 || rh < 0);
        if zero_possible {
            parts.push(format!("{r_s} !== 0"));
            if let Some(rlv) = eval_lin_expr(right, state, self.vmap)
                && rlv.var != 0
            {
                let mut z = state.clone();
                z.add_range(rlv.var, -rlv.off, -rlv.off);
                if !z.is_bottom() {
                    cdbm = Some(z);
                }
            }
        }
        if matches!(op, IntDivOp::CheckedIdiv | IntDivOp::CheckedImod) {
            let l_iv = eval_interval(left, state, self.vmap);
            let min_ovf = !matches!(r_iv, Some((rl, rh)) if rl > -1 || rh < -1)
                && !matches!(l_iv, Some((ll, _)) if ll > I32_MIN_128);
            if min_ovf {
                parts.push(format!("!({l_s} === -2147483648 && {r_s} === -1)"));
                if cdbm.is_none()
                    && let (Some(llv), Some(rlv)) = (
                        eval_lin_expr(left, state, self.vmap),
                        eval_lin_expr(right, state, self.vmap),
                    )
                    && llv.var != 0
                    && rlv.var != 0
                {
                    let mut m = state.clone();
                    m.add_range(llv.var, I32_MIN_128 - llv.off, I32_MIN_128 - llv.off);
                    m.add_range(rlv.var, -1 - rlv.off, -1 - rlv.off);
                    if !m.is_bottom() {
                        cdbm = Some(m);
                    }
                }
            }
        }
        let bridge = parts.join(" && ");
        let goal = if bridge.is_empty() {
            format!("{r_s} !== 0")
        } else {
            bridge.clone()
        };
        self.push_repair_packet(
            "div-zero",
            line,
            col,
            "checked division",
            &goal,
            state,
            cdbm.as_ref(),
            None,
            Some(GoalCheck::DivZero { op, left, right }),
            expr_is_domain_limit(right),
            bridge,
            true,
        );
    }

    pub(crate) fn emit_subarray_residual(
        &mut self,
        base: &Expr,
        start: &Expr,
        end: &Expr,
        line: u32,
        col: u32,
        state: &Dbm,
    ) {
        let b_s = self.pretty_expr(base, false);
        let s_s = self.pretty_expr(start, true);
        let e_s = self.pretty_expr(end, true);
        let bridge = match (start.ty, end.ty) {
            (Ty::I32, Ty::I32) => format!("{s_s} >= 0 && {s_s} <= {e_s} && {e_s} <= {b_s}.length"),
            (Ty::U32, Ty::U32) => format!("{s_s} <= {e_s} && {e_s} <= u32({b_s}.length)"),
            (Ty::I53, Ty::I53) => format!("{s_s} >= i53(0) && {s_s} <= {e_s} && {e_s} <= i53({b_s}.length)"),
            _ => format!("i53({s_s}) >= i53(0) && i53({s_s}) <= i53({e_s}) && i53({e_s}) <= i53({b_s}.length)"),
        };
        let mut cdbm: Option<Dbm> = None;
        if let Some(slv) = eval_lin_expr(start, state, self.vmap) {
            if slv.var != 0 {
                let mut d = state.clone();
                d.add_upper(slv.var, -1 - slv.off);
                if !d.is_bottom() {
                    cdbm = Some(d);
                }
            }
            if cdbm.is_none()
                && let Some(elv) = eval_lin_expr(end, state, self.vmap)
            {
                let mut d = state.clone();
                d.add_diff(elv.var, slv.var, slv.off - elv.off - 1);
                if !d.is_bottom() {
                    cdbm = Some(d);
                }
                if cdbm.is_none()
                    && let Some(bref) = match base.kind {
                        ExprKind::Local(l) => Some(BufRef::Local(l)),
                        ExprKind::Global(g) => Some(BufRef::Global(g)),
                        _ => None,
                    }
                    && let Some(&len_v) = self.vmap.len_var.get(&bref)
                {
                    let mut d2 = state.clone();
                    d2.add_diff(len_v, elv.var, elv.off - 1);
                    if !d2.is_bottom() {
                        cdbm = Some(d2);
                    }
                }
            }
        }
        self.push_repair_packet(
            "subarray-bounds",
            line,
            col,
            "subarray slice",
            &bridge,
            state,
            cdbm.as_ref(),
            None,
            Some(GoalCheck::Subarray { base, start, end }),
            expr_is_domain_limit(start) || expr_is_domain_limit(end),
            bridge.clone(),
            true,
        );
    }

    #[allow(clippy::type_complexity)]
    pub(crate) fn verify_ensures_list(
        &mut self,
        ensures_list: &[(Expr, u32, Option<String>)],
        all_exits: &[(Dbm, Option<LinVal>, Option<(i128, i128)>)],
    ) {
        if ensures_list.is_empty() {
            return;
        }
        let prev_in_block = self.cur_stmt_in_block;
        self.cur_stmt_in_block = false;
        for (e_cond, e_span, e_label) in ensures_list {
            let saved_facts = std::mem::take(&mut self.facts);
            for (ret_dbm, ret_lin, ret_iv) in all_exits {
                let mut bound = ret_dbm.clone();
                if let Some(rv) = self.vmap.result_var {
                    if let Some(lv) = *ret_lin {
                        if lv.var == 0 {
                            bound.assign_const(rv, lv.off);
                        } else {
                            bound.assign_var_plus_const(rv, lv.var, lv.off);
                        }
                    } else if let Some((lo, hi)) = *ret_iv {
                        bound.assign_interval(rv, Some(lo), Some(hi));
                    }
                }
                self.facts = LinFactStore::default();
                crate::verify_ranged::check_ranged_in_contract(self, e_cond, &bound);
            }
            self.facts = saved_facts;
            let (line, col) = self.diags.line_col(*e_span);
            let failing_exit = all_exits.iter().find(|(ret_dbm, ret_lin, ret_iv)| {
                !check_ensures_cond(ret_dbm, e_cond, *ret_lin, *ret_iv, self.vmap)
            });
            let all_proved = !all_exits.is_empty() && failing_exit.is_none();
            let all_exits_refuted = !all_proved
                && !all_exits.is_empty()
                && !crate::verify_v010::expr_has_va_havoc(e_cond)
                && all_exits.iter().all(|(d, rlin, riv)| {
                    let mut bound = d.clone();
                    if let Some(rv) = self.vmap.result_var {
                        if let Some(lv) = *rlin {
                            if lv.var == 0 {
                                bound.assign_const(rv, lv.off);
                            } else {
                                bound.assign_var_plus_const(rv, lv.var, lv.off);
                            }
                        } else if let Some((lo, hi)) = *riv {
                            bound.assign_interval(rv, Some(lo), Some(hi));
                        }
                    }
                    !bound.is_bottom() && refine_cond(&bound, e_cond, true, self.vmap).is_bottom()
                });
            let lbl = e_label.as_deref().unwrap_or("postcondition");
            self.push_obligation(
                "ensures",
                line,
                col,
                if all_proved {
                    ObligationStatus::Proved
                } else if all_exits_refuted {
                    ObligationStatus::Refuted
                } else {
                    ObligationStatus::Residual
                },
                lbl,
                if all_proved {
                    "dbm-ensures"
                } else if all_exits_refuted {
                    "dbm-refuted"
                } else {
                    ""
                },
            );
            if !all_proved {
                if all_exits_refuted {
                    self.diags.error(
                        "IBX3005",
                        *e_span,
                        format!("[ENSURES_REFUTED] Refuted `ensures` postcondition in `{}` (violated on every reachable return)", self.fn_name),
                        "Tier 1 DBM proved that every reachable return path contradicts this `ensures(...)` clause.",
                        "Fix the return value or update the postcondition (note: bare parameter names in `ensures` denote post-state values; use `old(param)` for entry-state values).",
                    );
                }
                let (sample, cdbm, exit_refuted) = if let Some((d, rlin, riv)) = failing_exit {
                    let mut bound = d.clone();
                    if let Some(rv) = self.vmap.result_var {
                        if let Some(lv) = *rlin {
                            if lv.var == 0 {
                                bound.assign_const(rv, lv.off);
                            } else {
                                bound.assign_var_plus_const(rv, lv.var, lv.off);
                            }
                        } else if let Some((lo, hi)) = *riv {
                            bound.assign_interval(rv, Some(lo), Some(hi));
                        }
                    }
                    let exit_ref = refine_cond(&bound, e_cond, true, self.vmap).is_bottom();
                    let neg = refine_cond(&bound, e_cond, false, self.vmap);
                    (
                        bound.clone(),
                        (!neg.is_bottom() && (exit_ref || !bound.le(&neg))).then_some(neg),
                        exit_ref,
                    )
                } else {
                    (Dbm::top(self.vmap.n()), None, false)
                };
                let is_dl = expr_is_domain_limit(e_cond)
                    || (e_cond_mentions_result(e_cond)
                        && all_exits.iter().any(|(_, lin, _)| lin.is_none()));
                let bridge = if is_dl {
                    String::new()
                } else {
                    self.pretty_expr(e_cond, false)
                };
                self.push_repair_packet(
                    "ensures",
                    line,
                    col,
                    lbl,
                    if bridge.is_empty() { lbl } else { &bridge },
                    &sample,
                    cdbm.as_ref(),
                    None,
                    Some(GoalCheck::Cond(e_cond)),
                    is_dl,
                    bridge.clone(),
                    !is_dl && !all_exits_refuted && !exit_refuted,
                );
            }
        }
        self.cur_stmt_in_block = prev_in_block;
    }
}

/// Format repair packets as compact machine-readable JSON for AI coding agents (`--explain`).
pub fn format_repair_packets_json(packets: &[RepairPacket]) -> String {
    let mut out = String::from("{\"repairPackets\":[");
    for (i, p) in packets.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"id\":");
        push_json_str(&mut out, &p.obligation_id);
        out.push_str(",\"file\":");
        push_json_str(&mut out, &p.file);
        out.push_str(",\"fn\":");
        push_json_str(&mut out, &p.fn_name);
        out.push_str(",\"kind\":");
        push_json_str(&mut out, p.kind);
        let _ = write!(out, ",\"line\":{},\"col\":{},\"goal\":", p.line, p.col);
        push_json_str(&mut out, &p.goal);
        out.push_str(",\"status\":");
        push_json_str(&mut out, p.classification.as_str());
        out.push_str(",\"missingBridge\":");
        push_json_str(&mut out, &p.missing_bridge);
        out.push_str(",\"knownFacts\":[");
        for (j, f) in p.known_facts.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            push_json_str(&mut out, f);
        }
        out.push_str("],\"vertex\":{");
        for (j, (k, v)) in p.vertex.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            push_json_str(&mut out, k);
            let _ = write!(out, ":{v}");
        }
        out.push_str("},\"suggestedPatches\":[");
        for (j, sp) in p.suggested_patches.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            out.push_str("{\"editClass\":");
            push_json_str(&mut out, sp.edit_class);
            out.push_str(",\"patch\":");
            push_json_str(&mut out, &sp.patch);
            out.push_str(",\"rationale\":");
            push_json_str(&mut out, &sp.rationale);
            if let Some(a) = sp.insert_at {
                out.push_str(",\"insertAt\":{\"file\":");
                push_json_str(&mut out, sp.insert_file.as_deref().unwrap_or(&p.file));
                let _ = write!(
                    out,
                    ",\"start\":{},\"end\":{},\"line\":{},\"col\":{}}}",
                    a.start, a.end, a.line, a.col
                );
            } else {
                out.push_str(",\"insertAt\":null");
            }
            out.push('}');
        }
        out.push_str("]}");
    }
    out.push_str("]}");
    out
}

/// Format verified facts at a given source line (`--facts-at [file:]<line>`).
pub fn format_facts_at_line(snapshots: &[LineFacts], target_line: u32) -> String {
    format_facts_at_file_line(snapshots, None, target_line)
}

fn find_facts_at_file_line<'a>(
    snapshots: &'a [LineFacts],
    file_filter: Option<&str>,
    target_line: u32,
) -> Option<&'a LineFacts> {
    let mut best: Option<&LineFacts> = None;
    for s in snapshots {
        if let Some(ff) = file_filter
            && s.file != ff
            && !s.file.ends_with(ff)
        {
            continue;
        }
        if s.line == target_line {
            return Some(s);
        }
        if s.line < target_line
            && target_line - s.line <= 5
            && best.is_none_or(|b| s.line >= b.line)
        {
            best = Some(s);
        }
    }
    best
}

/// Format verified facts matching an optional file suffix and target line (`--facts-at file.ibx.ts:42`).
pub fn format_facts_at_file_line(
    snapshots: &[LineFacts],
    file_filter: Option<&str>,
    target_line: u32,
) -> String {
    let Some(snap) = find_facts_at_file_line(snapshots, file_filter, target_line) else {
        return format!("No verified DBM facts recorded near line {target_line}.\n");
    };
    let mut out = format!(
        "ibex-ts facts @ {}:{} (fn `{}`):\n",
        snap.file, snap.line, snap.fn_name
    );
    if snap.facts.is_empty() {
        out.push_str("  (top — no tight scalar/relational bounds)\n");
    } else {
        for f in &snap.facts {
            let _ = writeln!(out, "  • {f}");
        }
    }
    out
}

/// Format `--facts-at` lookup as a single JSON object (embedded inside unified CLI JSON output).
pub fn format_facts_at_file_line_json(
    snapshots: &[LineFacts],
    file_filter: Option<&str>,
    target_line: u32,
) -> String {
    let Some(snap) = find_facts_at_file_line(snapshots, file_filter, target_line) else {
        return format!(
            "{{\"requestedLine\":{target_line},\"found\":false,\"facts\":[]}}"
        );
    };
    let mut out = format!("{{\"requestedLine\":{target_line},\"found\":true,\"file\":");
    push_json_str(&mut out, &snap.file);
    let _ = write!(out, ",\"line\":{},\"fn\":", snap.line);
    push_json_str(&mut out, &snap.fn_name);
    out.push_str(",\"facts\":[");
    for (i, f) in snap.facts.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        push_json_str(&mut out, f);
    }
    out.push_str("]}");
    out
}

/// 1-round Template Houdini: given an entry state and a loop-step closure, test simple candidate
/// zone atoms (`0 <= v`, `v <= len`, `v <= param`) and return the maximal inductive subset!
pub(crate) fn run_template_houdini<F>(
    entry: &Dbm,
    vmap: &FnVarMap,
    step_fn: &mut F,
) -> Vec<String>
where
    F: FnMut(&Dbm) -> Dbm,
{
    if entry.is_bottom() {
        return Vec::new();
    }
    let mut cands: Vec<(usize, usize, i128, String)> = Vec::new();
    for (&_lid, &v) in &vmap.local_var {
        let name = &vmap.names[v];
        if entry.diff_upper(0, v).is_some_and(|c| c <= 0) {
            cands.push((0, v, 0, format!("{name} >= 0")));
        }
        for &lv in vmap.len_var.values() {
            let lname = &vmap.names[lv];
            if entry.diff_upper(v, lv).is_some_and(|c| c <= 0) {
                cands.push((v, lv, 0, format!("{name} <= {lname}")));
            }
        }
    }
    cands.truncate(24);
    if cands.is_empty() {
        return Vec::new();
    }

    let mut active: Vec<bool> = vec![true; cands.len()];
    for _ in 0..8 {
        let mut assume = Dbm::top(entry.len());
        for (i, &(a, b, c, _)) in cands.iter().enumerate() {
            if active[i] {
                assume.add_diff(a, b, c);
            }
        }
        if assume.is_bottom() {
            return Vec::new();
        }
        let post = step_fn(&assume);
        let mut dropped = false;
        for (i, &(a, b, c, _)) in cands.iter().enumerate() {
            if active[i] && !post.diff_upper(a, b).is_some_and(|d| d <= c) {
                active[i] = false;
                dropped = true;
            }
        }
        if !dropped {
            break;
        }
    }

    cands
        .into_iter()
        .enumerate()
        .filter_map(|(i, (_, _, _, text))| active[i].then_some(text))
        .take(4)
        .collect()
}
