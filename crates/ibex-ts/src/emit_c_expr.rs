//! Strict ISO C11 expression, binary-op, and math-intrinsic emitter for Ibex TS (`TypedIR -> C11`).
//!
//! Lowers fallible expressions into statement preludes with explicit `uint32_t` status checks
//! (`LLP 0017.003`, zero GNU `({ ... })` statement expressions, strict left-to-right JS order)
//! while keeping certified `T0` unchecked expressions completely inline with zero temporaries.
//!
//! @ref LLP 0017.003#22-decision-option-a-explicit-status-propagation-over-setjmplongjmp — ISO C11 lowering

use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_impl_symbol, c_type};
use crate::emit_c_contracts::{
    c_pod_struct_name, c_pod_union_name, c_pod_va_name, c_pod_va_u_name, c_va_new_fn,
    c_va_push_fn, c_va_u_new_fn, c_va_u_push_fn,
};
use crate::ir::*;
use crate::types::*;

/// True if evaluating `e` may trap, call a user function, or perform a side effect.
pub(crate) fn expr_may_trap_or_call(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Call { .. }
        | ExprKind::OpenSlab { .. }
        | ExprKind::NewTypedArray { .. }
        | ExprKind::NewValueArray { .. }
        | ExprKind::ValueArrayPush { .. }
        | ExprKind::ValueArrayPop { .. }
        | ExprKind::ValueArrayClear { .. }
        | ExprKind::StrSlice { .. }
        | ExprKind::StrOp { .. }
        | ExprKind::BinaryRead { .. } => true,
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        } => {
            !*unchecked
                || is_spec_i128(index)
                || expr_may_trap_or_call(buf)
                || expr_may_trap_or_call(index)
        }
        ExprKind::Subarray {
            base,
            start,
            end,
            unchecked,
        } => {
            !*unchecked
                || expr_may_trap_or_call(base)
                || expr_may_trap_or_call(start)
                || expr_may_trap_or_call(end)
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
                || expr_may_trap_or_call(slab)
                || expr_may_trap_or_call(index)
        }
        ExprKind::SlabRowRev {
            slab,
            index,
            unchecked,
        } => !*unchecked || expr_may_trap_or_call(slab) || expr_may_trap_or_call(index),
        ExprKind::Un { arg, .. } => is_spec_i128(arg) || expr_may_trap_or_call(arg),
        ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::Old(arg) => expr_may_trap_or_call(arg),
        ExprKind::RangedCheck {
            expr: arg,
            runtime_checked,
            unchecked,
            ..
        } => (*runtime_checked && !*unchecked) || expr_may_trap_or_call(arg),
        ExprKind::Clamp {
            val,
            lo,
            hi,
            unchecked,
        } => {
            !*unchecked
                || expr_may_trap_or_call(val)
                || expr_may_trap_or_call(lo)
                || expr_may_trap_or_call(hi)
        }
        ExprKind::Cast { to, arg, mode } => {
            matches!(mode, CastMode::Checked { unchecked: false } if *to != arg.ty)
                || (*to == Ty::I53 && arg.ty == Ty::F64)
                || is_spec_i128(arg)
                || expr_may_trap_or_call(arg)
        }
        ExprKind::Bin { op, left, right } => {
            let narrows_spec = !matches!(
                op,
                BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
            ) && (is_spec_i128(left) || is_spec_i128(right));
            narrows_spec || expr_may_trap_or_call(left) || expr_may_trap_or_call(right)
        }
        ExprKind::IntDiv {
            left,
            right,
            unchecked,
            ..
        } => {
            !*unchecked
                || is_spec_i128(left)
                || is_spec_i128(right)
                || expr_may_trap_or_call(left)
                || expr_may_trap_or_call(right)
        }
        ExprKind::I53Bin {
            left,
            right,
            unchecked,
            spec_exact,
            ..
        } => {
            (!*unchecked && !*spec_exact)
                || (!*spec_exact && (is_spec_i128(left) || is_spec_i128(right)))
                || expr_may_trap_or_call(left)
                || expr_may_trap_or_call(right)
        }
        ExprKind::Quantifier { .. } => true,
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_may_trap_or_call(cond)
                || expr_may_trap_or_call(then_expr)
                || expr_may_trap_or_call(else_expr)
        }
        ExprKind::Math { op, args } => {
            (*op == MathOp::Abs && e.ty == Ty::I32)
                || args.iter().any(is_spec_i128)
                || args.iter().any(expr_may_trap_or_call)
        }
        ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => args.iter().any(expr_may_trap_or_call),
        _ => false,
    }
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
        if later.iter().any(|x| expr_may_trap_or_call(x))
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
                    IntDivOp::CheckedIdiv | IntDivOp::CheckedUdiv | IntDivOp::CheckedI53Div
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
                        (Ty::I32, Ty::I53) if eff_unchecked => format!("(int32_t)({a})"),
                        (Ty::U32, Ty::I32) if eff_unchecked => format!("(uint32_t)({a})"),
                        (Ty::U32, Ty::I53) if eff_unchecked => format!("(uint32_t)({a})"),
                        (Ty::I32, Ty::U32) => self.emit_checked_cast("int32_t", "ibx_checked_u32_to_i32", &a),
                        (Ty::I32, Ty::I53) => self.emit_checked_cast("int32_t", "ibx_checked_i53_to_i32", &a),
                        (Ty::I32, Ty::F64) => self.emit_checked_cast("int32_t", "ibx_checked_f64_to_i32", &a),
                        (Ty::U32, Ty::I32) => self.emit_checked_cast("uint32_t", "ibx_checked_i32_to_u32", &a),
                        (Ty::U32, Ty::I53) => self.emit_checked_cast("uint32_t", "ibx_checked_i53_to_u32", &a),
                        (Ty::U32, Ty::F64) => self.emit_checked_cast("uint32_t", "ibx_checked_f64_to_u32", &a),
                        (Ty::I53, Ty::F64) => self.emit_checked_cast("int64_t", "ibx_f64_to_i53", &a),
                        (Ty::I53, Ty::U32) => format!("(int64_t)(uint32_t)({a})"),
                        (Ty::I53, _) => format!("(int64_t)({a})"),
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
                        (Ty::I32, Ty::I53) => format!("ibx_u32_to_i32((uint32_t)({a}))"),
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
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let use_i128 = is_spec_i128(then_expr) || is_spec_i128(else_expr);
                if expr_may_trap_or_call(then_expr) || expr_may_trap_or_call(else_expr) {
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
            ExprKind::StructLit { struct_id, fields } => {
                let s = self.module.types.struct_def(*struct_id);
                let mut fvals = Vec::with_capacity(fields.len());
                for (i, f) in fields.iter().enumerate() {
                    let later: Vec<&Expr> = fields[i + 1..].iter().collect();
                    let fv = self.eval_expr_for_lhs(f, &later);
                    fvals.push(self.emit_narrow_spec_i128(f, &fv));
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
            } => {
                let u = self.module.types.union_def(*union_id);
                let arm_s = self.module.types.struct_def(*struct_id);
                let mut fvals = Vec::with_capacity(fields.len());
                for (i, f) in fields.iter().enumerate() {
                    let later: Vec<&Expr> = fields[i + 1..].iter().collect();
                    let fv = self.eval_expr_for_lhs(f, &later);
                    fvals.push(self.emit_narrow_spec_i128(f, &fv));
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
                let b = self.eval_expr(buf);
                format!("(int32_t)(({b}).len)")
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
            ExprKind::NewTypedArray { kind, len } => {
                let ctor = match kind {
                    TaKind::F64 => "ibx_new_f64_arr",
                    TaKind::F32 => "ibx_new_f32_arr",
                    TaKind::I32 => "ibx_new_i32_arr",
                    TaKind::U32 => "ibx_new_u32_arr",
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
                ..
            } => {
                let helper = kind.c_read_helper();
                let bv = self.eval_expr_for_lhs(buf, &[offset]);
                let ov_raw = self.eval_expr(offset);
                let ov = self.emit_narrow_spec_i128(offset, &ov_raw);
                let o64 = i64_offset_str(offset.ty, &ov);
                let res = self.fresh("rd");
                let st = self.fresh("st");
                let rty = c_type(&self.module.types, e.ty, &self.opts.symbol_prefix);
                self.write_indent();
                let _ = writeln!(self.out, "{rty} {res} = 0;");
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "uint32_t {st} = {helper}((const uint8_t *)({bv}).ptr, ({bv}).len, {o64}, &{res}, ibx_msg);"
                );
                self.write_indent();
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                res
            }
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
                let init_b = if *is_forall { "1u" } else { "0u" };
                self.write_indent();
                let _ = writeln!(self.out, "uint8_t {res} = {init_b};");
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "for (int64_t {qi} = (int64_t)({lo_v}); {qi} < (int64_t)({hi_v}); {qi}++) {{"
                );
                self.indent += 1;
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
                res
            }
            ExprKind::RangedCheck {
                expr,
                lo,
                hi,
                runtime_checked,
                unchecked,
            } => self.eval_ranged_check_expr(e.ty, expr, *lo, *hi, *runtime_checked, *unchecked),
            ExprKind::FnRef(_) | ExprKind::CallParam { .. } => "0".to_owned(),
        }
    }

    fn eval_bin(&mut self, op: BinOp, left: &Expr, right: &Expr) -> String {
        // Short-circuit `&&` and `||` when RHS may trap or call!
        if matches!(op, BinOp::And | BinOp::Or) && expr_may_trap_or_call(right) {
            let l = self.eval_expr(left);
            let res = self.fresh("sc");
            self.write_indent();
            let _ = writeln!(self.out, "uint8_t {res} = ({l}) ? 1u : 0u;");
            self.write_indent();
            if op == BinOp::And {
                let _ = writeln!(self.out, "if ({res}) {{");
            } else {
                let _ = writeln!(self.out, "if (!{res}) {{");
            }
            self.indent += 1;
            let r = self.eval_expr(right);
            self.write_indent();
            let _ = writeln!(self.out, "{res} = ({r}) ? 1u : 0u;");
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
            return res;
        }

        let l = self.eval_expr_for_lhs(left, &[right]);
        let r = self.eval_expr(right);
        if matches!(
            op,
            BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        ) && (is_spec_i128(left) || is_spec_i128(right))
        {
            let cmp_op = match op {
                BinOp::Eq => "==",
                BinOp::Neq => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                _ => "==",
            };
            let l128 = i128_spec_str(left, &l);
            let r128 = i128_spec_str(right, &r);
            return format!("(ibx_i128_cmp({l128}, {r128}) {cmp_op} 0)");
        }
        let l = self.emit_narrow_spec_i128(left, &l);
        let r = self.emit_narrow_spec_i128(right, &r);
        if matches!(left.ty, Ty::I32 | Ty::U32) {
            match op {
                BinOp::Shl => {
                    return format!(
                        "ibx_i32_shl(ibx_u32_to_i32((uint32_t)({l})), ibx_u32_to_i32((uint32_t)({r})))"
                    );
                }
                BinOp::Shr => {
                    return format!(
                        "ibx_i32_shr(ibx_u32_to_i32((uint32_t)({l})), ibx_u32_to_i32((uint32_t)({r})))"
                    );
                }
                BinOp::UShr => return format!("ibx_u32_shr((uint32_t)({l}), (uint32_t)({r}))"),
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    let sym = match op {
                        BinOp::BitAnd => "&",
                        BinOp::BitOr => "|",
                        _ => "^",
                    };
                    return format!("ibx_u32_to_i32((uint32_t)({l}) {sym} (uint32_t)({r}))");
                }
                _ => {}
            }
        }
        if left.ty == Ty::I32 {
            match op {
                BinOp::Add => return format!("ibx_i32_add({l}, {r})"),
                BinOp::Sub => return format!("ibx_i32_sub({l}, {r})"),
                BinOp::Mul => return format!("ibx_i32_mul({l}, {r})"),
                _ => {}
            }
        }
        if left.ty == Ty::F64 && op == BinOp::Mod {
            return format!("fmod({l}, {r})");
        }
        let sym = match op {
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
            BinOp::UShr => ">>",
            BinOp::Eq => "==",
            BinOp::Neq => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        };
        format!("(({l}) {sym} ({r}))")
    }

    fn emit_checked_cast(&mut self, cty: &str, helper: &str, arg: &str) -> String {
        let res = self.fresh("cast");
        let st = self.fresh("st");
        self.write_indent();
        let _ = writeln!(self.out, "{cty} {res} = 0;");
        self.write_indent();
        let _ = writeln!(
            self.out,
            "uint32_t {st} = {helper}({arg}, &{res}, ibx_msg);"
        );
        self.write_indent();
        let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        res
    }

    fn eval_math(&mut self, op: MathOp, args: &[Expr], res_ty: Ty) -> String {
        let mut vals = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let later: Vec<&Expr> = args[i + 1..].iter().collect();
            let raw = self.eval_expr_for_lhs(a, &later);
            vals.push(self.emit_narrow_spec_i128(a, &raw));
        }
        match op {
            MathOp::Sqrt => format!("sqrt({})", vals[0]),
            MathOp::Abs => match res_ty {
                Ty::I32 => self.emit_checked_cast("int32_t", "ibx_checked_i32_abs", &vals[0]),
                Ty::I53 => format!("ibx_i53_abs({})", vals[0]),
                _ => format!("fabs({})", vals[0]),
            },
            MathOp::Floor => format!("floor({})", vals[0]),
            MathOp::Ceil => format!("ceil({})", vals[0]),
            MathOp::Trunc => format!("trunc({})", vals[0]),
            MathOp::Min | MathOp::Max => {
                let helper = match (op, res_ty) {
                    (MathOp::Min, Ty::I32) => "ibx_i32_min",
                    (MathOp::Min, Ty::U32) => "ibx_u32_min",
                    (MathOp::Min, Ty::I53) => "ibx_i53_min",
                    (MathOp::Min, _) => "ibx_f64_min",
                    (_, Ty::I32) => "ibx_i32_max",
                    (_, Ty::U32) => "ibx_u32_max",
                    (_, Ty::I53) => "ibx_i53_max",
                    (_, _) => "ibx_f64_max",
                };
                let mut acc = vals[0].clone();
                for v in &vals[1..] {
                    acc = format!("{helper}({acc}, {v})");
                }
                acc
            }
            MathOp::Imul => format!("ibx_i32_mul(ibx_u32_to_i32((uint32_t)({})), ibx_u32_to_i32((uint32_t)({})))", vals[0], vals[1]),
            MathOp::Clz32 => format!("ibx_clz32((uint32_t)({}))", vals[0]),
            MathOp::Fround => format!("(double)(float)({})", vals[0]),
            MathOp::Sin => format!("sin({})", vals[0]),
            MathOp::Cos => format!("cos({})", vals[0]),
            MathOp::Tan => format!("tan({})", vals[0]),
            MathOp::Exp => format!("exp({})", vals[0]),
            MathOp::Log => format!("log({})", vals[0]),
            MathOp::Pow => format!("ibx_f64_pow({}, {})", vals[0], vals[1]),
            MathOp::F64TotalCmp => format!("ibx_f64_total_cmp({}, {})", vals[0], vals[1]),
        }
    }

    pub(crate) fn emit_narrow_spec_i128(&mut self, e: &Expr, val: &str) -> String {
        if !is_spec_i128(e) {
            return val.to_owned();
        }
        match e.ty {
            Ty::I32 => self.emit_checked_cast("int32_t", "ibx_i128_checked_to_i32", val),
            Ty::U32 => self.emit_checked_cast("uint32_t", "ibx_i128_checked_to_u32", val),
            _ => self.emit_checked_cast("int64_t", "ibx_i128_checked_to_i53", val),
        }
    }

    pub(crate) fn emit_impl_ranged_trap(&mut self, var: &str, ty: Ty, range: (i128, i128)) {
        let (lo, hi) = range;
        let (tlo, thi, cast_lo, cast_hi) = match ty {
            Ty::I32 => (-2_147_483_648i128, 2_147_483_647i128, format!("(int32_t)({lo}LL)"), format!("(int32_t)({hi}LL)")),
            Ty::U32 => (0i128, 4_294_967_295i128, format!("(uint32_t)({lo}ULL)"), format!("(uint32_t)({hi}ULL)")),
            Ty::I53 => (-9_007_199_254_740_991i128, 9_007_199_254_740_991i128, format!("INT64_C({lo})"), format!("INT64_C({hi})")),
            _ => {
                self.write_indent();
                self.out.push_str("IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"invalid ranged slab field type\");\n");
                return;
            }
        };
        let mut conds = Vec::with_capacity(2);
        if lo > tlo {
            conds.push(format!("{var} < {cast_lo}"));
        }
        if hi < thi {
            conds.push(format!("{var} > {cast_hi}"));
        }
        if conds.is_empty() {
            return;
        }
        self.write_indent();
        let _ = writeln!(
            self.out,
            "if (IBX_UNLIKELY({})) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"ranged slab field out of bounds\");",
            conds.join(" || ")
        );
    }
}

pub(crate) fn module_uses_alloc(module: &Module) -> bool {
    let mut alloc = false;
    let mut calls = Vec::new();
    for g in &module.globals {
        crate::certify_scan::scan_expr_alloc_calls(&g.init, &mut alloc, &mut calls);
        if alloc {
            return true;
        }
    }
    for f in &module.functions {
        crate::certify_scan::scan_stmts_alloc_calls(&f.body, &mut alloc, &mut calls);
        if alloc {
            return true;
        }
    }
    false
}

pub(crate) fn is_spec_i128(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::I53Bin { spec_exact: true, .. } => true,
        ExprKind::Old(inner) => is_spec_i128(inner),
        ExprKind::RangedCheck {
            expr: inner,
            runtime_checked,
            unchecked,
            ..
        } => (!*runtime_checked || *unchecked) && is_spec_i128(inner),
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => is_spec_i128(then_expr) || is_spec_i128(else_expr),
        _ => false,
    }
}

pub(crate) fn i128_spec_str(e: &Expr, val: &str) -> String {
    if is_spec_i128(e) {
        val.to_owned()
    } else if e.ty == Ty::U32 {
        format!("ibx_i128_u64((uint64_t)(uint32_t)({val}))")
    } else {
        format!("ibx_i128_i64((int64_t)({val}))")
    }
}

fn i64_offset_str(ty: Ty, expr: &str) -> String {
    if ty == Ty::U32 {
        format!("(int64_t)(uint32_t)({expr})")
    } else {
        format!("(int64_t)({expr})")
    }
}

pub(crate) use crate::emit_c_contracts::{write_c_byte_string, write_const_table_elems};
