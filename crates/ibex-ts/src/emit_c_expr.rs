//! Strict ISO C11 expression, binary-op, and math-intrinsic emitter for Ibex TS (`TypedIR -> C11`).
//!
//! Lowers fallible expressions into statement preludes with explicit `uint32_t` status checks
//! (`LLP 0020.003`, zero GNU `({ ... })` statement expressions, strict left-to-right JS order)
//! while keeping certified `T0` unchecked expressions completely inline with zero temporaries.
//!
//! @ref LLP 0020.003#22-decision-option-a-explicit-status-propagation-over-setjmplongjmp — ISO C11 lowering

use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_impl_symbol, c_type};
use crate::emit_c_contracts::{
    c_pod_struct_name, c_pod_union_name, c_pod_va_name, c_pod_va_u_name, c_va_new_fn,
    c_va_push_fn, c_va_u_new_fn, c_va_u_push_fn, write_c_byte_string, write_const_table_elems,
};
use crate::emit_c_ops::i64_offset_str;
use crate::ir::*;
use crate::types::*;

/// True if evaluating `e` may trap, call a user function, or emit statements.
/// When `allow_unchecked` is `false`, `unchecked: true` operations still emit runtime checks and
/// are conservatively treated as trapping.
pub(crate) fn expr_may_trap_or_call(e: &Expr, allow_unchecked: bool) -> bool {
    match &e.kind {
        ExprKind::Call { .. }
        | ExprKind::CallParam { .. }
        | ExprKind::OpenSlab { .. }
        | ExprKind::NewTypedArray { .. }
        | ExprKind::NewValueArray { .. }
        | ExprKind::ValueArrayPush { .. }
        | ExprKind::ValueArrayPop { .. }
        | ExprKind::ValueArrayClear { .. }
        | ExprKind::StrSlice { .. }
        | ExprKind::StrOp { .. }
        | ExprKind::BinaryRead { .. }
        | ExprKind::BufFormatWrite { .. }
        | ExprKind::ParseF64 { .. }
        | ExprKind::Quantifier { .. } => true,
        ExprKind::IndexGet { buf, index, unchecked }
        | ExprKind::SimdLoad { buf, index, unchecked, .. } => {
            !(allow_unchecked && *unchecked)
                || expr_may_trap_or_call(buf, allow_unchecked)
                || expr_may_trap_or_call(index, allow_unchecked)
        }
        ExprKind::Subarray { base, start, end, unchecked } => {
            !(allow_unchecked && *unchecked)
                || expr_may_trap_or_call(base, allow_unchecked)
                || expr_may_trap_or_call(start, allow_unchecked)
                || expr_may_trap_or_call(end, allow_unchecked)
        }
        ExprKind::SlabAtField {
            slab,
            index,
            unchecked,
            range,
            ..
        } => {
            !(allow_unchecked && *unchecked)
                || matches!(e.ty, Ty::StrSlice | Ty::BytesView)
                || range.is_some()
                || expr_may_trap_or_call(slab, allow_unchecked)
                || expr_may_trap_or_call(index, allow_unchecked)
        }
        ExprKind::SlabRowRev {
            slab,
            index,
            unchecked,
        } => {
            !(allow_unchecked && *unchecked)
                || expr_may_trap_or_call(slab, allow_unchecked)
                || expr_may_trap_or_call(index, allow_unchecked)
        }
        ExprKind::IntDiv { left, right, unchecked, .. } => {
            !(allow_unchecked && *unchecked)
                || expr_may_trap_or_call(left, allow_unchecked)
                || expr_may_trap_or_call(right, allow_unchecked)
        }
        ExprKind::Clamp { val, lo, hi, unchecked, .. } => {
            !(allow_unchecked && *unchecked)
                || expr_may_trap_or_call(val, allow_unchecked)
                || expr_may_trap_or_call(lo, allow_unchecked)
                || expr_may_trap_or_call(hi, allow_unchecked)
        }
        ExprKind::Un { arg, .. } => is_spec_i128(arg) || expr_may_trap_or_call(arg, allow_unchecked),
        ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg) => expr_may_trap_or_call(arg, allow_unchecked),
        ExprKind::FixedArrayLit { elems, .. } => {
            elems.iter().any(|x| expr_may_trap_or_call(x, allow_unchecked))
        }
        ExprKind::RangedCheck {
            expr: arg,
            runtime_checked,
            ..
        } => *runtime_checked || expr_may_trap_or_call(arg, allow_unchecked),
        ExprKind::Cast { to, arg, mode } => {
            matches!(mode, CastMode::Checked { .. } if *to != arg.ty)
                || (*to == Ty::I53 && arg.ty == Ty::F64)
                || is_spec_i128(arg)
                || expr_may_trap_or_call(arg, allow_unchecked)
        }
        ExprKind::Bin { op, left, right } => {
            let narrows_spec = !matches!(
                op,
                BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) && (is_spec_i128(left) || is_spec_i128(right));
            narrows_spec
                || expr_may_trap_or_call(left, allow_unchecked)
                || expr_may_trap_or_call(right, allow_unchecked)
        }
        ExprKind::I53Bin {
            left,
            right,
            spec_exact,
            unchecked,
            ..
        } => {
            (!*spec_exact && !(allow_unchecked && *unchecked))
                || expr_may_trap_or_call(left, allow_unchecked)
                || expr_may_trap_or_call(right, allow_unchecked)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_may_trap_or_call(cond, allow_unchecked)
                || expr_may_trap_or_call(then_expr, allow_unchecked)
                || expr_may_trap_or_call(else_expr, allow_unchecked)
        }
        ExprKind::Math { op, args } => {
            (*op == MathOp::Abs && e.ty == Ty::I32)
                || args.iter().any(is_spec_i128)
                || args.iter().any(|x| expr_may_trap_or_call(x, allow_unchecked))
        }
        ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::Closure { captures: args, .. } => {
            args.iter().any(|x| expr_may_trap_or_call(x, allow_unchecked))
        }
        ExprKind::Wrap64Bin { left, right, .. } => {
            expr_may_trap_or_call(left, allow_unchecked)
                || expr_may_trap_or_call(right, allow_unchecked)
        }
        ExprKind::Bit64Un { arg, .. } => expr_may_trap_or_call(arg, allow_unchecked),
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
        | ExprKind::FnRef(_)
        | ExprKind::ResultVal => false,
    }
}

/// True if `e` MUST NOT be evaluated eagerly across short-circuit `&&` / `||` / `?:` boundaries
/// (including unchecked buffer loads whose safety depends on the left-hand guard).
pub(crate) fn expr_needs_short_circuit(e: &Expr) -> bool {
    expr_may_trap_or_call(e, false)
}

fn expr_is_pure_atom(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::LitF64(_)
            | ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitI53(_)
            | ExprKind::LitBool(_)
            | ExprKind::Local(_)
            | ExprKind::Global(_)
    )
}

impl<'a> FnCEmitter<'a> {
    /// Evaluate `e` when subsequent sibling expressions (`later`) might trap or call helpers
    /// that mutate buffers: spills non-atomic `e` to a temp so left-to-right semantics hold strictly.
    pub(crate) fn eval_expr_for_lhs(&mut self, e: &Expr, later: &[&Expr]) -> String {
        let v = self.eval_expr(e);
        let allow_unck = self.allow_unchecked();
        if later.iter().any(|x| expr_may_trap_or_call(x, allow_unck))
            && !expr_is_pure_atom(e)
            && !matches!(e.ty, Ty::Void | Ty::Error | Ty::Fn(_) | Ty::ValueArray(_))
        {
            let tmp = self.fresh("lhs");
            let ty = if is_spec_i128(e) {
                "IbxI128".to_owned()
            } else {
                c_type(&self.module.types, e.ty, &self.opts.symbol_prefix)
            };
            self.write_indent();
            let _ = writeln!(self.out, "{ty} {tmp} = {v};");
            tmp
        } else {
            v
        }
    }

    /// Lower `e` into a pure C11 expression string, emitting any fallible prelude statements into `self.out`.
    pub(crate) fn eval_expr(&mut self, e: &Expr) -> String {
        match &e.kind {
            ExprKind::LitF64(v) => {
                if v.is_nan() {
                    "((double)NAN)".to_owned()
                } else if v.is_infinite() {
                    if *v < 0.0 {
                        "(-((double)INFINITY))".to_owned()
                    } else {
                        "((double)INFINITY)".to_owned()
                    }
                } else if *v == 0.0 && v.is_sign_negative() {
                    "(-0.0)".to_owned()
                } else {
                    let s = format!("{v:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        s
                    } else {
                        format!("{s}.0")
                    }
                }
            }
            ExprKind::LitI32(v) => {
                if *v == i32::MIN {
                    "(-2147483647 - 1)".to_owned()
                } else {
                    v.to_string()
                }
            }
            ExprKind::LitU32(v) => format!("{v}u"),
            ExprKind::LitI53(v) => format!("INT64_C({v})"),
            ExprKind::LitI64(v) => {
                if *v == i64::MIN {
                    "(-INT64_C(9223372036854775807) - INT64_C(1))".to_owned()
                } else {
                    format!("INT64_C({v})")
                }
            }
            ExprKind::LitU64(v) => format!("UINT64_C({v})"),
            ExprKind::LitBool(b) => {
                if *b { "1u".to_owned() } else { "0u".to_owned() }
            }
            ExprKind::Local(l) => {
                if self.in_old_eval
                    && let Some((_, snap)) = self.old_param_snaps.iter().find(|(id, _)| id == l)
                {
                    snap.clone()
                } else {
                    let loc = &self.func.locals[l.0 as usize];
                    if (loc.is_param && matches!(loc.ty, Ty::ValueArray(_)))
                        || self.owned_va_ptrs.contains(l)
                    {
                        format!("(*l_{})", l.0)
                    } else {
                        format!("l_{}", l.0)
                    }
                }
            }
            ExprKind::Global(g) => format!("g_{}", self.module.globals[g.0 as usize].name),
            ExprKind::Un { op, arg } => {
                let a_raw = self.eval_expr(arg);
                let a = self.emit_narrow_spec_i128(arg, &a_raw);
                match op {
                    UnOp::Neg => {
                        if arg.ty == Ty::I32 {
                            format!("ibx_i32_neg({a})")
                        } else if arg.ty == Ty::U32 {
                            format!("(0u - ({a}))")
                        } else {
                            format!("(-({a}))")
                        }
                    }
                    UnOp::Not => format!("(!({a}))"),
                    UnOp::BitNot => format!("ibx_u32_to_i32(~(uint32_t)({a}))"),
                }
            }
            ExprKind::Bin { op, left, right } => self.eval_bin(*op, left, right),
            ExprKind::I53Bin {
                op,
                left,
                right,
                unchecked,
                spec_exact,
            } => {
                let l_raw = self.eval_expr_for_lhs(left, &[right]);
                let r_raw = self.eval_expr(right);
                if *spec_exact {
                    let helper = match op {
                        BinOp::Add => "ibx_i128_add",
                        BinOp::Sub => "ibx_i128_sub",
                        BinOp::Mul => "ibx_i128_mul",
                        _ => "ibx_i128_add",
                    };
                    let l128 = i128_spec_str(left, &l_raw);
                    let r128 = i128_spec_str(right, &r_raw);
                    format!("{helper}({l128}, {r128})")
                } else if *unchecked && self.allow_unchecked() {
                    let l = self.emit_narrow_spec_i128(left, &l_raw);
                    let r = self.emit_narrow_spec_i128(right, &r_raw);
                    let sym = match op {
                        BinOp::Add => "+",
                        BinOp::Sub => "-",
                        BinOp::Mul => "*",
                        _ => "+",
                    };
                    format!("(({l}) {sym} ({r}))")
                } else {
                    let l = self.emit_narrow_spec_i128(left, &l_raw);
                    let r = self.emit_narrow_spec_i128(right, &r_raw);
                    let (cty, helper) = match (e.ty, op) {
                        (Ty::I32, BinOp::Add) => ("int32_t", "ibx_checked_i32_add"),
                        (Ty::I32, BinOp::Sub) => ("int32_t", "ibx_checked_i32_sub"),
                        (Ty::I32, BinOp::Mul) => ("int32_t", "ibx_checked_i32_mul"),
                        (Ty::U32, BinOp::Add) => ("uint32_t", "ibx_checked_u32_add"),
                        (Ty::U32, BinOp::Sub) => ("uint32_t", "ibx_checked_u32_sub"),
                        (Ty::U32, BinOp::Mul) => ("uint32_t", "ibx_checked_u32_mul"),
                        (Ty::I64, BinOp::Add) => ("int64_t", "ibx_checked_i64_add"),
                        (Ty::I64, BinOp::Sub) => ("int64_t", "ibx_checked_i64_sub"),
                        (Ty::I64, BinOp::Mul) => ("int64_t", "ibx_checked_i64_mul"),
                        (Ty::U64, BinOp::Add) => ("uint64_t", "ibx_checked_u64_add"),
                        (Ty::U64, BinOp::Sub) => ("uint64_t", "ibx_checked_u64_sub"),
                        (Ty::U64, BinOp::Mul) => ("uint64_t", "ibx_checked_u64_mul"),
                        (_, BinOp::Add) => ("int64_t", "ibx_i53_add"),
                        (_, BinOp::Sub) => ("int64_t", "ibx_i53_sub"),
                        (_, BinOp::Mul) => ("int64_t", "ibx_i53_mul"),
                        _ => ("int64_t", "ibx_i53_add"),
                    };
                    let res = self.fresh("arith");
                    let st = self.fresh("st");
                    self.write_indent();
                    let _ = writeln!(self.out, "{cty} {res} = 0;");
                    self.write_indent();
                    let _ = writeln!(
                        self.out,
                        "uint32_t {st} = {helper}({l}, {r}, &{res}, ibx_msg);"
                    );
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    res
                }
            }
            ExprKind::IntDiv {
                op,
                left,
                right,
                unchecked,
            } => {
                let l_raw = self.eval_expr_for_lhs(left, &[right]);
                let r_raw = self.eval_expr(right);
                let l = self.emit_narrow_spec_i128(left, &l_raw);
                let r = self.emit_narrow_spec_i128(right, &r_raw);
                let is_div = matches!(
                    op,
                    IntDivOp::CheckedIdiv
                        | IntDivOp::CheckedUdiv
                        | IntDivOp::CheckedI53Div
                        | IntDivOp::CheckedI64Div
                        | IntDivOp::CheckedU64Div
                );
                if *unchecked && self.allow_unchecked() {
                    let sym = if is_div { "/" } else { "%" };
                    format!("(({l}) {sym} ({r}))")
                } else {
                    let (cty, helper) = match op {
                        IntDivOp::CheckedIdiv => ("int32_t", "ibx_checked_i32_div"),
                        IntDivOp::CheckedImod => ("int32_t", "ibx_checked_i32_mod"),
                        IntDivOp::CheckedUdiv => ("uint32_t", "ibx_checked_u32_div"),
                        IntDivOp::CheckedUmod => ("uint32_t", "ibx_checked_u32_mod"),
                        IntDivOp::CheckedI53Div => ("int64_t", "ibx_checked_i53_div"),
                        IntDivOp::CheckedI53Mod => ("int64_t", "ibx_checked_i53_mod"),
                        IntDivOp::CheckedI64Div => ("int64_t", "ibx_checked_i64_div"),
                        IntDivOp::CheckedI64Mod => ("int64_t", "ibx_checked_i64_mod"),
                        IntDivOp::CheckedU64Div => ("uint64_t", "ibx_checked_u64_div"),
                        IntDivOp::CheckedU64Mod => ("uint64_t", "ibx_checked_u64_mod"),
                    };
                    let res = self.fresh("div");
                    let st = self.fresh("st");
                    self.write_indent();
                    let _ = writeln!(self.out, "{cty} {res} = 0;");
                    self.write_indent();
                    let _ = writeln!(
                        self.out,
                        "uint32_t {st} = {helper}({l}, {r}, &{res}, ibx_msg);"
                    );
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    res
                }
            }
            ExprKind::Cast { to, arg, mode } => {
                let a_raw = self.eval_expr(arg);
                let a = self.emit_narrow_spec_i128(arg, &a_raw);
                if let CastMode::Checked { unchecked } = mode {
                    if *to == arg.ty {
                        return a;
                    }
                    let eff_unchecked = *unchecked && self.allow_unchecked();
                    match (*to, arg.ty) {
                        (Ty::I32, Ty::U32) if eff_unchecked => format!("(int32_t)({a})"),
                        (Ty::I32, Ty::I53 | Ty::I64 | Ty::U64) if eff_unchecked => format!("(int32_t)({a})"),
                        (Ty::U32, Ty::I32 | Ty::I53 | Ty::I64 | Ty::U64) if eff_unchecked => format!("(uint32_t)({a})"),
                        (Ty::I53, Ty::I64 | Ty::U64) if eff_unchecked => format!("(int64_t)({a})"),
                        (Ty::I64, Ty::U64) if eff_unchecked => format!("(int64_t)({a})"),
                        (Ty::U64, Ty::I32 | Ty::I53 | Ty::I64) if eff_unchecked => format!("(uint64_t)({a})"),
                        (Ty::I32, Ty::U32) => self.emit_checked_cast("int32_t", "ibx_checked_u32_to_i32", &a),
                        (Ty::I32, Ty::I53 | Ty::I64) => self.emit_checked_cast("int32_t", "ibx_checked_i53_to_i32", &a),
                        (Ty::I32, Ty::U64) => self.emit_checked_cast("int32_t", "ibx_checked_u64_to_i32", &a),
                        (Ty::I32, Ty::F64) => self.emit_checked_cast("int32_t", "ibx_checked_f64_to_i32", &a),
                        (Ty::U32, Ty::I32) => self.emit_checked_cast("uint32_t", "ibx_checked_i32_to_u32", &a),
                        (Ty::U32, Ty::I53 | Ty::I64) => self.emit_checked_cast("uint32_t", "ibx_checked_i53_to_u32", &a),
                        (Ty::U32, Ty::U64) => self.emit_checked_cast("uint32_t", "ibx_checked_u64_to_u32", &a),
                        (Ty::U32, Ty::F64) => self.emit_checked_cast("uint32_t", "ibx_checked_f64_to_u32", &a),
                        (Ty::I53, Ty::F64) => self.emit_checked_cast("int64_t", "ibx_f64_to_i53", &a),
                        (Ty::I53, Ty::I64) => self.emit_checked_cast("int64_t", "ibx_i53_check", &a),
                        (Ty::I53, Ty::U64) => self.emit_checked_cast("int64_t", "ibx_checked_u64_to_i53", &a),
                        (Ty::I53, Ty::U32) => format!("(int64_t)(uint32_t)({a})"),
                        (Ty::I53, _) => format!("(int64_t)({a})"),
                        (Ty::I64, Ty::F64) => self.emit_checked_cast("int64_t", "ibx_checked_f64_to_i64", &a),
                        (Ty::I64, Ty::U64) => self.emit_checked_cast("int64_t", "ibx_checked_u64_to_i64", &a),
                        (Ty::I64, Ty::U32) => format!("(int64_t)(uint32_t)({a})"),
                        (Ty::I64, _) => format!("(int64_t)({a})"),
                        (Ty::U64, Ty::F64) => self.emit_checked_cast("uint64_t", "ibx_checked_f64_to_u64", &a),
                        (Ty::U64, Ty::I32 | Ty::I53 | Ty::I64) => self.emit_checked_cast("uint64_t", "ibx_checked_i64_to_u64", &format!("(int64_t)({a})")),
                        (Ty::U64, _) => format!("(uint64_t)({a})"),
                        (Ty::I32, _) => format!("(int32_t)({a})"),
                        (Ty::U32, _) => format!("(uint32_t)({a})"),
                        (Ty::F64, _) => format!("(double)({a})"),
                        _ => a,
                    }
                } else {
                    match (*to, arg.ty) {
                        (Ty::I32, Ty::F64) => format!("ibx_f64_to_i32({a})"),
                        (Ty::U32, Ty::F64) => format!("ibx_f64_to_u32({a})"),
                        (Ty::I53, Ty::F64) => self.emit_checked_cast("int64_t", "ibx_f64_to_i53", &a),
                        (Ty::I53, Ty::U32) => format!("(int64_t)(uint32_t)({a})"),
                        (Ty::I53, Ty::I53) => a,
                        (Ty::I53, _) => format!("(int64_t)({a})"),
                        (Ty::I64, Ty::U64) => format!("ibx_u64_to_i64({a})"),
                        (Ty::I64, Ty::I64) => a,
                        (Ty::I64, Ty::U32) => format!("(int64_t)(uint32_t)({a})"),
                        (Ty::I64, _) => format!("(int64_t)({a})"),
                        (Ty::U64, Ty::U64) => a,
                        (Ty::U64, _) => format!("(uint64_t)({a})"),
                        (Ty::I32, Ty::I53 | Ty::I64 | Ty::U64) => format!("ibx_u32_to_i32((uint32_t)({a}))"),
                        (Ty::I32, Ty::U32) => format!("ibx_u32_to_i32({a})"),
                        (Ty::I32, Ty::I32) => a,
                        (Ty::I32, _) => format!("ibx_u32_to_i32((uint32_t)({a}))"),
                        (Ty::U32, Ty::U32) => a,
                        (Ty::U32, _) => format!("(uint32_t)({a})"),
                        (Ty::F64, _) => format!("(double)({a})"),
                        _ => a,
                    }
                }
            }
            ExprKind::Math { op, args } => self.eval_math(*op, args, e.ty),
            ExprKind::Wrap64Bin { op, left, right } => {
                let l = self.eval_expr_for_lhs(left, &[right]);
                let r = self.eval_expr(right);
                match (e.ty, op) {
                    (Ty::I64, Wrap64Op::Add) => format!("ibx_i64_add_wrap({l}, {r})"),
                    (Ty::I64, Wrap64Op::Sub) => format!("ibx_i64_sub_wrap({l}, {r})"),
                    (Ty::I64, Wrap64Op::Mul) => format!("ibx_i64_mul_wrap({l}, {r})"),
                    (Ty::I64, Wrap64Op::Shl) => format!("ibx_i64_shl({l}, (uint32_t)({r}))"),
                    (Ty::I64, Wrap64Op::Shr) => format!("ibx_i64_shr({l}, (uint32_t)({r}))"),
                    (Ty::U64, Wrap64Op::Add) => format!("((uint64_t)({l}) + (uint64_t)({r}))"),
                    (Ty::U64, Wrap64Op::Sub) => format!("((uint64_t)({l}) - (uint64_t)({r}))"),
                    (Ty::U64, Wrap64Op::Mul) => format!("((uint64_t)({l}) * (uint64_t)({r}))"),
                    (Ty::U64, Wrap64Op::Shl) => format!("ibx_u64_shl({l}, (uint32_t)({r}))"),
                    (Ty::U64, Wrap64Op::Shr) => format!("ibx_u64_shr({l}, (uint32_t)({r}))"),
                    (Ty::U64, Wrap64Op::Rotl) => format!("ibx_u64_rotl({l}, (uint32_t)({r}))"),
                    (Ty::U64, Wrap64Op::Rotr) => format!("ibx_u64_rotr({l}, (uint32_t)({r}))"),
                    _ => format!("({l})"),
                }
            }
            ExprKind::Bit64Un { op, arg } => {
                let a = self.eval_expr(arg);
                match op {
                    Bit64UnOp::Not if e.ty == Ty::I64 => format!("ibx_u64_to_i64(~(uint64_t)({a}))"),
                    Bit64UnOp::Not => format!("(~(uint64_t)({a}))"),
                    Bit64UnOp::Clz => format!("ibx_clz64((uint64_t)({a}))"),
                    Bit64UnOp::Ctz => format!("ibx_ctz64((uint64_t)({a}))"),
                    Bit64UnOp::Popcnt => format!("ibx_popcnt64((uint64_t)({a}))"),
                }
            }
            ExprKind::FloatBits { op, args } => {
                let mut vs = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    if i + 1 < args.len() {
                        let rest: Vec<&Expr> = args[i + 1..].iter().collect();
                        vs.push(self.eval_expr_for_lhs(a, &rest));
                    } else {
                        vs.push(self.eval_expr(a));
                    }
                }
                match op {
                    FloatBitsOp::F32ToBits => format!("ibx_f32_to_bits({})", vs[0]),
                    FloatBitsOp::F32FromBits => format!("ibx_f32_from_bits({})", vs[0]),
                    FloatBitsOp::F64ToBits => format!("ibx_f64_to_bits({})", vs[0]),
                    FloatBitsOp::F64FromBits => format!("ibx_f64_from_bits({})", vs[0]),
                    FloatBitsOp::F64Hi => format!("ibx_f64_hi({})", vs[0]),
                    FloatBitsOp::F64Lo => format!("ibx_f64_lo({})", vs[0]),
                    FloatBitsOp::F64FromWords => format!("ibx_f64_from_words({}, {})", vs[0], vs[1]),
                }
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let use_i128 = is_spec_i128(then_expr) || is_spec_i128(else_expr);
                if expr_needs_short_circuit(then_expr) || expr_needs_short_circuit(else_expr) {
                    let c = self.eval_expr(cond);
                    let res = self.fresh("tern");
                    let rty = if use_i128 {
                        "IbxI128".to_owned()
                    } else {
                        c_type(&self.module.types, e.ty, &self.opts.symbol_prefix)
                    };
                    self.write_indent();
                    let _ = writeln!(self.out, "{rty} {res};");
                    self.write_indent();
                    let _ = writeln!(self.out, "if (({c}) != 0) {{");
                    self.indent += 1;
                    let tv_raw = self.eval_expr(then_expr);
                    let tv = if use_i128 { i128_spec_str(then_expr, &tv_raw) } else { tv_raw };
                    self.write_indent();
                    let _ = writeln!(self.out, "{res} = {tv};");
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("} else {\n");
                    self.indent += 1;
                    let ev_raw = self.eval_expr(else_expr);
                    let ev = if use_i128 { i128_spec_str(else_expr, &ev_raw) } else { ev_raw };
                    self.write_indent();
                    let _ = writeln!(self.out, "{res} = {ev};");
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                    res
                } else {
                    let c = self.eval_expr(cond);
                    let t_raw = self.eval_expr(then_expr);
                    let f_raw = self.eval_expr(else_expr);
                    let t = if use_i128 { i128_spec_str(then_expr, &t_raw) } else { t_raw };
                    let f = if use_i128 { i128_spec_str(else_expr, &f_raw) } else { f_raw };
                    format!("(({c}) ? ({t}) : ({f}))")
                }
            }
            ExprKind::Call { callee, args } => {
                let f = self.module.func(*callee);
                let mut evaled = Vec::with_capacity(args.len() + 3);
                for (i, a) in args.iter().enumerate() {
                    let later: Vec<&Expr> = args[i + 1..].iter().collect();
                    let v_raw = self.eval_expr_for_lhs(a, &later);
                    let v = self.emit_narrow_spec_i128(a, &v_raw);
                    let is_va_param = f
                        .params
                        .get(i)
                        .is_some_and(|pid| matches!(f.locals[pid.0 as usize].ty, Ty::ValueArray(_)));
                    if is_va_param {
                        evaled.push(format!("&({v})"));
                    } else {
                        evaled.push(v);
                    }
                }
                let sym = c_impl_symbol(f);
                if self.is_fn_recursive(*callee) {
                    if self.is_fn_recursive(self.func.id) {
                        evaled.push("ibx_depth + 1u".to_owned());
                    } else {
                        evaled.push("0u".to_owned());
                    }
                }
                let st = self.fresh("st");
                evaled.push("ibx_budget".to_owned());
                if matches!(f.ret_ty, Ty::Void | Ty::Error) {
                    evaled.push("ibx_msg".to_owned());
                    self.write_indent();
                    let _ = writeln!(self.out, "uint32_t {st} = {sym}({});", evaled.join(", "));
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    String::new()
                } else {
                    let res = self.fresh("call");
                    let rty = c_type(&self.module.types, f.ret_ty, &self.opts.symbol_prefix);
                    evaled.push(format!("&{res}"));
                    evaled.push("ibx_msg".to_owned());
                    self.write_indent();
                    let _ = writeln!(self.out, "{rty} {res};");
                    self.write_indent();
                    let _ = writeln!(self.out, "uint32_t {st} = {sym}({});", evaled.join(", "));
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    self.maybe_stash_va_temp(e, res)
                }
            }
            ExprKind::StructLit {
                struct_id,
                fields,
                eval_order,
            } => {
                let s = self.module.types.struct_def(*struct_id);
                let mut fvals = vec![String::new(); fields.len()];
                let order: Vec<usize> = if eval_order.len() == fields.len() {
                    eval_order.clone()
                } else {
                    (0..fields.len()).collect()
                };
                for (pos, &fi) in order.iter().enumerate() {
                    let f = &fields[fi];
                    let later: Vec<&Expr> = order[pos + 1..].iter().map(|&j| &fields[j]).collect();
                    let fv = self.eval_expr_for_lhs(f, &later);
                    fvals[fi] = self.emit_narrow_spec_i128(f, &fv);
                }
                let cname = c_pod_struct_name(&s.name, &self.opts.symbol_prefix);
                let mut out = format!("({cname}){{ ");
                if fvals.is_empty() {
                    out.push_str(".dummy = 0u");
                }
                for (i, fv) in fvals.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let _ = write!(out, ".f_{} = {fv}", s.fields[i].name);
                }
                out.push_str(" }");
                out
            }
            ExprKind::UnionLit {
                union_id,
                arm_tag,
                struct_id,
                fields,
                eval_order,
            } => {
                let u = self.module.types.union_def(*union_id);
                let arm_s = self.module.types.struct_def(*struct_id);
                let mut fvals = vec![String::new(); fields.len()];
                let order: Vec<usize> = if eval_order.len() == fields.len() {
                    eval_order.clone()
                } else {
                    (0..fields.len()).collect()
                };
                for (pos, &fi) in order.iter().enumerate() {
                    let f = &fields[fi];
                    let later: Vec<&Expr> = order[pos + 1..].iter().map(|&j| &fields[j]).collect();
                    let fv = self.eval_expr_for_lhs(f, &later);
                    fvals[fi] = self.emit_narrow_spec_i128(f, &fv);
                }
                let cname = c_pod_union_name(&u.name, &self.opts.symbol_prefix);
                let mut out = format!(
                    "({cname}){{ .kind = {arm_tag}, .u = {{ .arm_{arm_tag} = {{ "
                );
                if fvals.is_empty() {
                    out.push_str(".dummy = 0u");
                }
                for (i, fv) in fvals.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    let _ = write!(out, ".f_{} = {fv}", arm_s.fields[i].name);
                }
                out.push_str(" } } }");
                out
            }
            ExprKind::FieldGet {
                base,
                struct_id,
                field_idx,
            } => {
                let fname = &self.module.types.struct_def(*struct_id).fields[*field_idx].name;
                let b = self.eval_expr(base);
                format!("({b}).f_{fname}")
            }
            ExprKind::UnionTag { base, .. } => {
                let b = self.eval_expr(base);
                format!("({b}).kind")
            }
            ExprKind::UnionFieldGet {
                base,
                arm_tag,
                struct_id,
                field_idx,
                ..
            } => {
                let fname = &self.module.types.struct_def(*struct_id).fields[*field_idx].name;
                let b = self.eval_expr(base);
                format!("({b}).u.arm_{arm_tag}.f_{fname}")
            }
            ExprKind::IndexGet {
                buf,
                index,
                unchecked,
            } => {
                if let Ty::FixedArray(_, fa_len) = buf.ty {
                    return self.emit_fixed_index_get(buf, index, e.ty, fa_len, *unchecked);
                }
                let bref = match buf.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                let cast_prefix = match buf.ty {
                    Ty::TypedArray(TaKind::F32) => "(double)",
                    Ty::TypedArray(TaKind::I16 | TaKind::I8 | TaKind::U16 | TaKind::U8)
                    | Ty::BytesView
                    | Ty::StrSlice => "(int32_t)",
                    _ => "",
                };
                let eff_unchecked = *unchecked && self.allow_unchecked();
                if eff_unchecked
                    && let Some(br) = bref
                    && let Some(pname) = self.lookup_ptr_alias(br).map(str::to_owned)
                {
                    let iv_raw = self.eval_expr(index);
                    let iv = self.emit_narrow_spec_i128(index, &iv_raw);
                    return format!("{cast_prefix}{pname}[{iv}]");
                }
                let bv = self.eval_expr_for_lhs(buf, &[index]);
                let iv_raw = self.eval_expr(index);
                if eff_unchecked {
                    let iv = self.emit_narrow_spec_i128(index, &iv_raw);
                    return format!("{cast_prefix}({bv}).ptr[(uint32_t)({iv})]");
                }
                let iv = iv_raw;
                let idx_tmp = self.fresh("i");
                let res_tmp = self.fresh("el");
                let is_spec_idx = is_spec_i128(index);
                let ity = if is_spec_idx {
                    "IbxI128".to_owned()
                } else {
                    c_type(&self.module.types, index.ty, &self.opts.symbol_prefix)
                };
                let rty = c_type(&self.module.types, e.ty, &self.opts.symbol_prefix);
                self.write_indent();
                let _ = writeln!(self.out, "{ity} {idx_tmp} = {iv};");
                self.write_indent();
                if is_spec_idx {
                    let _ = writeln!(
                        self.out,
                        "if (ibx_i128_cmp({idx_tmp}, ibx_i128_i64(0)) < 0 || ibx_i128_cmp({idx_tmp}, ibx_i128_u64((uint64_t)({bv}).len)) >= 0) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
                    );
                } else if index.ty == Ty::I32 {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} < 0 || (uint32_t){idx_tmp} >= ({bv}).len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
                    );
                } else if index.ty == Ty::I53 {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} < 0 || (uint64_t){idx_tmp} >= (uint64_t)({bv}).len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} >= ({bv}).len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
                    );
                }
                self.write_indent();
                let u32_idx = if is_spec_idx {
                    format!("(uint32_t)({idx_tmp}.lo)")
                } else {
                    format!("(uint32_t){idx_tmp}")
                };
                let _ = writeln!(
                    self.out,
                    "{rty} {res_tmp} = {cast_prefix}({bv}).ptr[{u32_idx}];"
                );
                res_tmp
            }
            ExprKind::LengthGet { buf } => {
                if let Ty::FixedArray(_, n) = buf.ty {
                    if expr_may_trap_or_call(buf, self.allow_unchecked()) {
                        let b = self.eval_expr(buf);
                        self.write_indent();
                        let _ = writeln!(self.out, "(void)({b});");
                    }
                    format!("{n}")
                } else {
                    let b = self.eval_expr(buf);
                    format!("(int32_t)(({b}).len)")
                }
            }
            ExprKind::SlabAtField {
                slab,
                struct_id,
                index,
                field_idx,
                unchecked,
                range,
            } => {
                let sdef = self.module.types.struct_def(*struct_id);
                let fdef = &sdef.fields[*field_idx];
                let stride = sdef.slab_stride.unwrap_or(8);
                let foff = fdef.slab_offset;
                let bref = match slab.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                let eff_unchecked = *unchecked && self.allow_unchecked();
                if matches!(fdef.ty, Ty::StrSlice | Ty::BytesView) {
                    if eff_unchecked
                        && let Some(br) = bref
                        && let Some((rname, _, pname, plname)) = self.lookup_slab_alias(br)
                    {
                        let (rname, pname, plname) =
                            (rname.to_owned(), pname.to_owned(), plname.to_owned());
                        let iv = self.eval_expr(index);
                        let res = self.fresh("str");
                        let st = self.fresh("st");
                        self.write_indent();
                        let _ = writeln!(self.out, "IbxBytesView {res};");
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "uint32_t {st} = ibx_slab_read_str({rname} + (size_t)(uint32_t)({iv}) * {stride}u + {foff}u, {pname}, {plname}, &{res}, ibx_msg);"
                        );
                        self.write_indent();
                        let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                        return res;
                    }
                    let sv = self.eval_expr_for_lhs(slab, &[index]);
                    let iv_raw = self.eval_expr(index);
                    let iv = self.emit_narrow_spec_i128(index, &iv_raw);
                    let idx_tmp = self.fresh("si");
                    let sl_tmp = self.fresh("sl");
                    let res = self.fresh("str");
                    let st = self.fresh("st");
                    let ity = c_type(&self.module.types, index.ty, &self.opts.symbol_prefix);
                    self.write_indent();
                    let _ = writeln!(self.out, "{ity} {idx_tmp} = {iv};");
                    self.write_indent();
                    let _ = writeln!(self.out, "IbxSlabView {sl_tmp} = {sv};");
                    if !eff_unchecked {
                        self.write_indent();
                        if index.ty == Ty::I32 {
                            let _ = writeln!(
                                self.out,
                                "if ({idx_tmp} < 0 || (uint32_t){idx_tmp} >= {sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                            );
                        } else if index.ty == Ty::I53 {
                            let _ = writeln!(
                                self.out,
                                "if ({idx_tmp} < 0 || (uint64_t){idx_tmp} >= (uint64_t){sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                            );
                        } else {
                            let _ = writeln!(
                                self.out,
                                "if ({idx_tmp} >= {sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                            );
                        }
                    }
                    self.write_indent();
                    let _ = writeln!(self.out, "IbxBytesView {res};");
                    self.write_indent();
                    let _ = writeln!(
                        self.out,
                        "uint32_t {st} = ibx_slab_read_str({sl_tmp}.rows + (size_t)(uint32_t){idx_tmp} * {stride}u + {foff}u, {sl_tmp}.pool, {sl_tmp}.pool_len, &{res}, ibx_msg);"
                    );
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    return res;
                }

                let reader = match fdef.ty {
                    Ty::F64 => "ibx_slab_read_f64",
                    Ty::I32 => "ibx_slab_read_i32",
                    Ty::U32 => "ibx_slab_read_u32",
                    Ty::Bool => "ibx_slab_read_bool",
                    _ => "ibx_slab_read_u32",
                };
                let read_expr = if eff_unchecked
                    && let Some(br) = bref
                    && let Some((rname, _, _, _)) = self.lookup_slab_alias(br)
                {
                    let rname = rname.to_owned();
                    let iv = self.eval_expr(index);
                    format!("{reader}({rname} + (size_t)(uint32_t)({iv}) * {stride}u + {foff}u)")
                } else {
                    let sv = self.eval_expr_for_lhs(slab, &[index]);
                    let iv = self.eval_expr(index);
                    if eff_unchecked {
                        format!(
                            "{reader}(({sv}).rows + (size_t)(uint32_t)({iv}) * {stride}u + {foff}u)"
                        )
                    } else {
                        let idx_tmp = self.fresh("si");
                        let sl_tmp = self.fresh("sl");
                        let ity = c_type(&self.module.types, index.ty, &self.opts.symbol_prefix);
                        self.write_indent();
                        let _ = writeln!(self.out, "{ity} {idx_tmp} = {iv};");
                        self.write_indent();
                        let _ = writeln!(self.out, "IbxSlabView {sl_tmp} = {sv};");
                        self.write_indent();
                        if index.ty == Ty::I32 {
                            let _ = writeln!(
                                self.out,
                                "if ({idx_tmp} < 0 || (uint32_t){idx_tmp} >= {sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                            );
                        } else if index.ty == Ty::I53 {
                            let _ = writeln!(
                                self.out,
                                "if ({idx_tmp} < 0 || (uint64_t){idx_tmp} >= (uint64_t){sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                            );
                        } else {
                            let _ = writeln!(
                                self.out,
                                "if ({idx_tmp} >= {sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                            );
                        }
                        format!(
                            "{reader}({sl_tmp}.rows + (size_t)(uint32_t){idx_tmp} * {stride}u + {foff}u)"
                        )
                    }
                };
                if let Some((lo, hi)) = *range {
                    let res = self.fresh("sf");
                    let rty = c_type(&self.module.types, e.ty, &self.opts.symbol_prefix);
                    self.write_indent();
                    let _ = writeln!(self.out, "{rty} {res} = {read_expr};");
                    self.emit_impl_ranged_trap(&res, e.ty, (lo, hi));
                    return res;
                }
                if eff_unchecked {
                    return read_expr;
                }
                let res = self.fresh("sf");
                let rty = c_type(&self.module.types, e.ty, &self.opts.symbol_prefix);
                self.write_indent();
                let _ = writeln!(self.out, "{rty} {res} = {read_expr};");
                res
            }
            ExprKind::SlabRowRev {
                slab,
                index,
                unchecked,
            } => {
                let bref = match slab.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                let eff_unchecked = *unchecked && self.allow_unchecked();
                if eff_unchecked
                    && let Some(br) = bref
                    && let Some((_, dname, _, _)) = self.lookup_slab_alias(br)
                {
                    let dname = dname.to_owned();
                    let iv_raw = self.eval_expr(index);
                    let iv = self.emit_narrow_spec_i128(index, &iv_raw);
                    return format!("ibx_slab_read_u32({dname} + (size_t)(uint32_t)({iv}) * 24u + 8u)");
                }
                let sv = self.eval_expr_for_lhs(slab, &[index]);
                let iv_raw = self.eval_expr(index);
                let iv = self.emit_narrow_spec_i128(index, &iv_raw);
                if eff_unchecked {
                    return format!(
                        "ibx_slab_read_u32(({sv}).dir + (size_t)(uint32_t)({iv}) * 24u + 8u)"
                    );
                }
                let idx_tmp = self.fresh("ri");
                let sl_tmp = self.fresh("sl");
                let res = self.fresh("rev");
                let ity = c_type(&self.module.types, index.ty, &self.opts.symbol_prefix);
                self.write_indent();
                let _ = writeln!(self.out, "{ity} {idx_tmp} = {iv};");
                self.write_indent();
                let _ = writeln!(self.out, "IbxSlabView {sl_tmp} = {sv};");
                self.write_indent();
                if index.ty == Ty::I32 {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} < 0 || (uint32_t){idx_tmp} >= {sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                    );
                } else if index.ty == Ty::I53 {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} < 0 || (uint64_t){idx_tmp} >= (uint64_t){sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} >= {sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                    );
                }
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "uint32_t {res} = ibx_slab_read_u32({sl_tmp}.dir + (size_t)(uint32_t){idx_tmp} * 24u + 8u);"
                );
                res
            }
            ExprKind::OpenSlab { struct_id, bytes } => {
                let stride = self
                    .module
                    .types
                    .struct_def(*struct_id)
                    .slab_stride
                    .unwrap_or(8);
                let bv = self.eval_expr(bytes);
                let btmp = self.fresh("sb");
                let res = self.fresh("slab");
                let st = self.fresh("st");
                self.write_indent();
                let _ = writeln!(self.out, "IbxBytesView {btmp} = {{ (const uint8_t *)({bv}).ptr, ({bv}).len }};");
                self.write_indent();
                let _ = writeln!(self.out, "IbxSlabView {res};");
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "uint32_t {st} = ibx_slab_open({btmp}.ptr, {btmp}.len, {stride}u, &{res}, ibx_msg);"
                );
                self.write_indent();
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                res
            }
            ExprKind::NewTypedArray { kind, len, .. } => {
                let ctor = match kind {
                    TaKind::F64 => "ibx_new_f64_arr",
                    TaKind::F32 => "ibx_new_f32_arr",
                    TaKind::I32 => "ibx_new_i32_arr",
                    TaKind::U32 => "ibx_new_u32_arr",
                    TaKind::I64 => "ibx_new_i64_arr",
                    TaKind::U64 => "ibx_new_u64_arr",
                    TaKind::I16 => "ibx_new_i16_arr",
                    TaKind::U16 => "ibx_new_u16_arr",
                    TaKind::I8 => "ibx_new_i8_arr",
                    TaKind::U8 => "ibx_new_u8_arr",
                };
                let lv_raw = self.eval_expr(len);
                let lv = self.emit_narrow_spec_i128(len, &lv_raw);
                let res = self.fresh("arr");
                let st = self.fresh("st");
                self.write_indent();
                let _ = writeln!(self.out, "{} {res};", kind.c_arr_type());
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "uint32_t {st} = {ctor}((int32_t)({lv}), &{res}, ibx_msg);"
                );
                self.write_indent();
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                res
            }
            ExprKind::FixedArrayLit { fa_id, elems } => self.emit_fixed_array_lit(*fa_id, elems),
            ExprKind::FixedArrayRepeat { fa_id, fill } => self.emit_fixed_array_repeat(*fa_id, fill),
            ExprKind::FixedArrayInit { fa_id, iv, body } => {
                self.emit_fixed_array_init(*fa_id, *iv, body)
            }
            ExprKind::NewValueArray {
                elem,
                initial_cap,
            } => {
                let lv_raw = self.eval_expr(initial_cap);
                let lv = self.emit_narrow_spec_i128(initial_cap, &lv_raw);
                let pfx = &self.opts.symbol_prefix;
                let (ty_s, ctor) = match elem {
                    ValueElem::Struct(sid) => {
                        let sname = &self.module.types.struct_def(*sid).name;
                        (c_pod_va_name(sname, pfx), c_va_new_fn(sname, pfx))
                    }
                    ValueElem::Union(uid) => {
                        let uname = &self.module.types.union_def(*uid).name;
                        (c_pod_va_u_name(uname, pfx), c_va_u_new_fn(uname, pfx))
                    }
                };
                let res = self.fresh("va");
                let st = self.fresh("st");
                self.write_indent();
                let _ = writeln!(self.out, "{ty_s} {res};");
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "uint32_t {st} = {ctor}((int32_t)({lv}), &{res}, ibx_msg);"
                );
                self.write_indent();
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                self.maybe_stash_va_temp(e, res)
            }
            ExprKind::ValueArrayPush { arr, value } => {
                let av = self.eval_expr_for_lhs(arr, &[value]);
                let vv = self.eval_expr(value);
                if let Ty::ValueArray(elem) = arr.ty {
                    let pfx = &self.opts.symbol_prefix;
                    let ctor = match elem {
                        ValueElem::Struct(sid) => {
                            c_va_push_fn(&self.module.types.struct_def(sid).name, pfx)
                        }
                        ValueElem::Union(uid) => {
                            c_va_u_push_fn(&self.module.types.union_def(uid).name, pfx)
                        }
                    };
                    let res = self.fresh("plen");
                    let st = self.fresh("st");
                    self.write_indent();
                    let _ = writeln!(self.out, "int32_t {res} = 0;");
                    self.write_indent();
                    let _ = writeln!(
                        self.out,
                        "uint32_t {st} = {ctor}(&({av}), {vv}, &{res}, ibx_msg);"
                    );
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    res
                } else {
                    "0".to_owned()
                }
            }
            ExprKind::ValueArrayPop { arr } => self.eval_va_pop_expr(arr),
            ExprKind::ValueArrayClear { arr } => self.eval_va_clear_expr(arr),
            ExprKind::Clamp {
                val,
                lo,
                hi,
                unchecked,
            } => self.eval_clamp_expr(e.ty, val, lo, hi, *unchecked),
            ExprKind::BytesLit(bytes) => {
                let mut s = String::from("((IbxBytesView){ (const uint8_t *)");
                write_c_byte_string(bytes, &mut s);
                let _ = write!(s, ", {}u }})", bytes.len());
                s
            }
            ExprKind::StrSlice { base, start, end } => {
                let bv = self.eval_expr_for_lhs(base, &[start, end]);
                let sv_raw = self.eval_expr_for_lhs(start, &[end]);
                let sv = self.emit_narrow_spec_i128(start, &sv_raw);
                let ev_raw = self.eval_expr(end);
                let ev = self.emit_narrow_spec_i128(end, &ev_raw);
                let s64 = i64_offset_str(start.ty, &sv);
                let e64 = i64_offset_str(end.ty, &ev);
                let res = self.fresh("slc");
                let st = self.fresh("st");
                self.write_indent();
                let _ = writeln!(self.out, "IbxBytesView {res};");
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "uint32_t {st} = ibx_str_slice((const uint8_t *)({bv}).ptr, ({bv}).len, {s64}, {e64}, &{res}, ibx_msg);"
                );
                self.write_indent();
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                res
            }
            ExprKind::Subarray {
                base,
                start,
                end,
                unchecked,
            } => {
                let bv = self.eval_expr_for_lhs(base, &[start, end]);
                let sv_raw = self.eval_expr_for_lhs(start, &[end]);
                let sv = self.emit_narrow_spec_i128(start, &sv_raw);
                let ev_raw = self.eval_expr(end);
                let ev = self.emit_narrow_spec_i128(end, &ev_raw);
                let s64 = i64_offset_str(start.ty, &sv);
                let e64 = i64_offset_str(end.ty, &ev);
                let b_tmp = self.fresh("sb");
                let s_tmp = self.fresh("ss");
                let e_tmp = self.fresh("se");
                let len_tmp = self.fresh("slen");
                let res = self.fresh("sub");
                let arr_ty = c_type(&self.module.types, e.ty, &self.opts.symbol_prefix);
                self.write_indent();
                let _ = writeln!(self.out, "{arr_ty} {b_tmp} = {bv};");
                self.write_indent();
                let _ = writeln!(self.out, "int64_t {s_tmp} = {s64};");
                self.write_indent();
                let _ = writeln!(self.out, "int64_t {e_tmp} = {e64};");
                if *unchecked && self.allow_unchecked() {
                    self.write_indent();
                    let _ = writeln!(self.out, "uint32_t {len_tmp} = (uint32_t)({e_tmp} - {s_tmp});");
                } else {
                    let st = self.fresh("st");
                    self.write_indent();
                    let _ = writeln!(self.out, "uint32_t {len_tmp} = 0u;");
                    self.write_indent();
                    let _ = writeln!(
                        self.out,
                        "uint32_t {st} = ibx_subarray_check({b_tmp}.len, {s_tmp}, {e_tmp}, &{len_tmp}, ibx_msg);"
                    );
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                }
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "{arr_ty} {res} = {{ {len_tmp} == 0u ? NULL : ({b_tmp}.ptr + (size_t){s_tmp}), {len_tmp} }};"
                );
                res
            }
            ExprKind::StrOp { op, args } => {
                let (helper, rty) = match op {
                    StrOp::Eq => ("ibx_str_eq", "uint8_t"),
                    StrOp::StartsWith => ("ibx_str_starts_with", "uint8_t"),
                    StrOp::Contains => ("ibx_str_contains", "uint8_t"),
                    StrOp::ContainsAsciiFold => ("ibx_str_contains_fold", "uint8_t"),
                    StrOp::Compare => ("ibx_str_compare", "int32_t"),
                    StrOp::Hash32 => ("ibx_str_hash32", "uint32_t"),
                };
                let mut evaled = Vec::with_capacity(args.len() + 3);
                for (i, a) in args.iter().enumerate() {
                    let later: Vec<&Expr> = args[i + 1..].iter().collect();
                    let v = self.eval_expr_for_lhs(a, &later);
                    if matches!(a.ty, Ty::BytesView | Ty::StrSlice) {
                        evaled.push(v);
                    } else {
                        evaled.push(format!(
                            "((IbxBytesView){{ (const uint8_t *)({v}).ptr, ({v}).len }})"
                        ));
                    }
                }
                let res = self.fresh("str");
                let st = self.fresh("st");
                evaled.push("ibx_budget".to_owned());
                evaled.push(format!("&{res}"));
                evaled.push("ibx_msg".to_owned());
                self.write_indent();
                let _ = writeln!(self.out, "{rty} {res} = 0;");
                self.write_indent();
                let _ = writeln!(self.out, "uint32_t {st} = {helper}({});", evaled.join(", "));
                self.write_indent();
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                res
            }
            ExprKind::BinaryRead {
                kind,
                buf,
                offset,
                unchecked,
            } => {
                let bv = self.eval_expr_for_lhs(buf, &[offset]);
                let ov_raw = self.eval_expr(offset);
                let ov = self.emit_narrow_spec_i128(offset, &ov_raw);
                let res = self.fresh("rd");
                let rty = c_type(&self.module.types, e.ty, &self.opts.symbol_prefix);
                if *unchecked && self.allow_unchecked() && kind.is_le() {
                    let off_expr = format!("(size_t)(uint32_t)({ov})");
                    self.write_indent();
                    match kind {
                        BinaryKind::U16 => {
                            let _ = writeln!(self.out, "uint16_t _raw_{res} = 0u; memcpy(&_raw_{res}, (const uint8_t *)({bv}).ptr + {off_expr}, 2u); {rty} {res} = (int32_t)_raw_{res};");
                        }
                        BinaryKind::I16 => {
                            let _ = writeln!(self.out, "int16_t _raw_{res} = 0; memcpy(&_raw_{res}, (const uint8_t *)({bv}).ptr + {off_expr}, 2u); {rty} {res} = (int32_t)_raw_{res};");
                        }
                        BinaryKind::I32 => {
                            let _ = writeln!(self.out, "{rty} {res} = 0; memcpy(&{res}, (const uint8_t *)({bv}).ptr + {off_expr}, 4u);");
                        }
                        BinaryKind::U32 => {
                            let _ = writeln!(self.out, "{rty} {res} = 0u; memcpy(&{res}, (const uint8_t *)({bv}).ptr + {off_expr}, 4u);");
                        }
                        BinaryKind::F32 => {
                            let _ = writeln!(self.out, "float _raw_{res} = 0.0f; memcpy(&_raw_{res}, (const uint8_t *)({bv}).ptr + {off_expr}, 4u); {rty} {res} = (double)_raw_{res};");
                        }
                        BinaryKind::F64 => {
                            let _ = writeln!(self.out, "{rty} {res} = 0.0; memcpy(&{res}, (const uint8_t *)({bv}).ptr + {off_expr}, 8u);");
                        }
                        BinaryKind::I64 | BinaryKind::U64 => {
                            let _ = writeln!(self.out, "{rty} {res} = 0; memcpy(&{res}, (const uint8_t *)({bv}).ptr + {off_expr}, 8u);");
                        }
                        _ => unreachable!(),
                    }
                } else {
                    let helper = kind.c_read_helper();
                    let o64 = i64_offset_str(offset.ty, &ov);
                    let st = self.fresh("st");
                    self.write_indent();
                    let _ = writeln!(self.out, "{rty} {res} = 0;");
                    self.write_indent();
                    let _ = writeln!(
                        self.out,
                        "uint32_t {st} = {helper}((const uint8_t *)({bv}).ptr, ({bv}).len, {o64}, &{res}, ibx_msg);"
                    );
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                }
                res
            }
            ExprKind::BufFormatWrite {
                kind,
                buf,
                offset,
                value,
                unchecked,
            } => {
                let bv = self.eval_expr_for_lhs(buf, &[offset, value]);
                let ov_raw = self.eval_expr_for_lhs(offset, &[value]);
                let ov = self.emit_narrow_spec_i128(offset, &ov_raw);
                let o64 = i64_offset_str(offset.ty, &ov);
                let vv_raw = self.eval_expr(value);
                let vv = self.emit_narrow_spec_i128(value, &vv_raw);
                let res = self.fresh("fmt");
                let unchk = *unchecked && self.allow_unchecked();
                match (kind, unchk) {
                    (BufFormatKind::Bytes, true) => {
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "int32_t {res} = ibx_write_bytes_unchecked(({bv}).ptr, {o64}, ({vv}).ptr, ({vv}).len);"
                        );
                    }
                    (BufFormatKind::Bytes, false) => {
                        let st = self.fresh("st");
                        self.write_indent();
                        let _ = writeln!(self.out, "int32_t {res} = 0;");
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "uint32_t {st} = ibx_write_bytes(({bv}).ptr, ({bv}).len, {o64}, ({vv}).ptr, ({vv}).len, &{res}, ibx_msg);"
                        );
                        self.write_indent();
                        let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    }
                    (BufFormatKind::I32Dec, true) => {
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "int32_t {res} = ibx_write_i32_dec_unchecked(({bv}).ptr, {o64}, (int32_t)({vv}));"
                        );
                    }
                    (BufFormatKind::I32Dec, false) => {
                        let st = self.fresh("st");
                        self.write_indent();
                        let _ = writeln!(self.out, "int32_t {res} = 0;");
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "uint32_t {st} = ibx_write_i32_dec(({bv}).ptr, ({bv}).len, {o64}, (int32_t)({vv}), &{res}, ibx_msg);"
                        );
                        self.write_indent();
                        let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    }
                    (BufFormatKind::F64Dec, true) => {
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "int32_t {res} = ibx_write_f64_dec_unchecked(({bv}).ptr, {o64}, (double)({vv}));"
                        );
                    }
                    (BufFormatKind::F64Dec, false) => {
                        let st = self.fresh("st");
                        self.write_indent();
                        let _ = writeln!(self.out, "int32_t {res} = 0;");
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "uint32_t {st} = ibx_write_f64_dec(({bv}).ptr, ({bv}).len, {o64}, (double)({vv}), &{res}, ibx_msg);"
                        );
                        self.write_indent();
                        let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    }
                }
                res
            }
            ExprKind::ParseF64 {
                buf,
                start,
                end,
                unchecked,
            } => self.emit_parse_f64(e.ty, buf, start, end, *unchecked),
            ExprKind::SimdLoad {
                kind,
                buf,
                index,
                unchecked,
            } => self.emit_simd_load(*kind, buf, index, *unchecked),
            ExprKind::SimdOp { op, args } => self.emit_simd_op(*op, args),
            ExprKind::ConstTable(data) => {
                let kind = data.ta_kind();
                let len = match data {
                    ConstTableData::F64(v) => v.len(),
                    ConstTableData::F32(v) => v.len(),
                    ConstTableData::I32(v) => v.len(),
                    ConstTableData::U32(v) => v.len(),
                    ConstTableData::U8(v) => v.len(),
                };
                let mut s = format!("(({}){{ ({}[]){{ ", kind.c_arr_type(), kind.c_elem());
                write_const_table_elems(data, &mut s);
                let _ = write!(s, " }}, {len}u }})");
                s
            }
            ExprKind::Old(inner) => {
                let ptr = std::ptr::from_ref(e) as usize;
                if let Some((_, snap)) = self.old_snapshots.iter().find(|(k, _)| *k == ptr) {
                    snap.clone()
                } else {
                    let prev = self.in_old_eval;
                    self.in_old_eval = true;
                    let v = self.eval_expr(inner);
                    self.in_old_eval = prev;
                    v
                }
            }
            ExprKind::ResultVal => self
                .cur_result_var
                .clone()
                .unwrap_or_else(|| "(*ibx_out)".to_owned()),
            ExprKind::Quantifier {
                is_forall,
                var,
                lo,
                hi,
                body,
            } => {
                let lo_raw = self.eval_expr_for_lhs(lo, &[hi]);
                let hi_raw = self.eval_expr(hi);
                let lo_v = if is_spec_i128(lo) {
                    self.emit_checked_cast("int64_t", "ibx_i128_checked_to_i53", &lo_raw)
                } else {
                    lo_raw
                };
                let hi_v = if is_spec_i128(hi) {
                    self.emit_checked_cast("int64_t", "ibx_i128_checked_to_i53", &hi_raw)
                } else {
                    hi_raw
                };
                let res = self.fresh("q");
                let qi = self.fresh("qi");
                let qp = self.fresh("qp");
                let init_b = if *is_forall { "1u" } else { "0u" };
                self.write_indent();
                let _ = writeln!(self.out, "uint8_t {res} = {init_b};");
                self.write_indent();
                let _ = writeln!(self.out, "uint64_t {qp} = 0u;");
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "for (int64_t {qi} = (int64_t)({lo_v}); {qi} < (int64_t)({hi_v}); {qi}++) {{"
                );
                self.indent += 1;
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "if (ibx_budget) {{ {qp}++; if (IBX_UNLIKELY({qp} >= 4096u)) {{ uint32_t _qst = ibx_budget_charge(ibx_budget, {qp}, ibx_msg); if (IBX_UNLIKELY(_qst != IBX_OK)) return _qst; {qp} = 0u; }} }}"
                );
                self.write_indent();
                let _ = writeln!(self.out, "int32_t l_{} = (int32_t){qi};", var.0);
                let bv = self.eval_expr(body);
                self.write_indent();
                if *is_forall {
                    let _ = writeln!(self.out, "if (!({bv})) {{ {res} = 0u; break; }}");
                } else {
                    let _ = writeln!(self.out, "if ({bv}) {{ {res} = 1u; break; }}");
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "if (ibx_budget && {qp} > 0u) {{ uint32_t _qst = ibx_budget_charge(ibx_budget, {qp}, ibx_msg); if (IBX_UNLIKELY(_qst != IBX_OK)) return _qst; }}"
                );
                res
            }
            ExprKind::RangedCheck {
                expr,
                lo,
                hi,
                runtime_checked,
                unchecked,
            } => self.eval_ranged_check_expr(e.ty, expr, *lo, *hi, *runtime_checked, *unchecked),
            ExprKind::FnRef(_) | ExprKind::Closure { .. } | ExprKind::CallParam { .. } => "0".to_owned(),
        }
    }

}

pub(crate) use crate::emit_c_ops::{i128_spec_str, is_spec_i128, module_uses_alloc};
