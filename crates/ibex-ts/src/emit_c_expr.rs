//! Strict ISO C11 expression, binary-op, and math-intrinsic emitter for Ibex TS (`TypedIR -> C11`).
//!
//! Lowers fallible expressions into statement preludes with explicit `uint32_t` status checks
//! (`LLP 0017.003`, zero GNU `({ ... })` statement expressions, strict left-to-right JS order)
//! while keeping certified `T0` unchecked expressions completely inline with zero temporaries.
//!
//! @ref LLP 0017.003#22-decision-option-a-explicit-status-propagation-over-setjmplongjmp — ISO C11 lowering

use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_impl_symbol, c_type};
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
        | ExprKind::StrSlice { .. }
        | ExprKind::StrOp { .. }
        | ExprKind::BinaryRead { .. } => true,
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        } => !*unchecked || expr_may_trap_or_call(buf) || expr_may_trap_or_call(index),
        ExprKind::SlabAtField {
            slab,
            index,
            unchecked,
            ..
        } => {
            !*unchecked
                || e.ty == Ty::StrSlice
                || expr_may_trap_or_call(slab)
                || expr_may_trap_or_call(index)
        }
        ExprKind::SlabRowRev {
            slab,
            index,
            unchecked,
        } => !*unchecked || expr_may_trap_or_call(slab) || expr_may_trap_or_call(index),
        ExprKind::Un { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::Old(arg) => expr_may_trap_or_call(arg),
        ExprKind::Cast { to, arg } => {
            (*to == Ty::I53 && arg.ty == Ty::F64) || expr_may_trap_or_call(arg)
        }
        ExprKind::Bin { left, right, .. } => {
            expr_may_trap_or_call(left) || expr_may_trap_or_call(right)
        }
        ExprKind::IntDiv {
            op,
            left,
            right,
            unchecked,
        } => {
            (!*unchecked
                && matches!(
                    op,
                    IntDivOp::CheckedIdiv
                        | IntDivOp::CheckedImod
                        | IntDivOp::CheckedI53Div
                        | IntDivOp::CheckedI53Mod
                ))
                || expr_may_trap_or_call(left)
                || expr_may_trap_or_call(right)
        }
        ExprKind::I53Bin {
            left,
            right,
            unchecked,
            ..
        } => !*unchecked || expr_may_trap_or_call(left) || expr_may_trap_or_call(right),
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
        ExprKind::Math { args, .. }
        | ExprKind::StructLit { fields: args, .. }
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
            && !matches!(e.ty, Ty::Void | Ty::Error | Ty::Fn(_))
        {
            let tmp = self.fresh("lhs");
            let ty = c_type(&self.module.types, e.ty);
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
                    "NAN".to_owned()
                } else if v.is_infinite() {
                    if *v < 0.0 {
                        "(-INFINITY)".to_owned()
                    } else {
                        "INFINITY".to_owned()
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
            ExprKind::Local(l) => format!("l_{}", l.0),
            ExprKind::Global(g) => format!("g_{}", self.module.globals[g.0 as usize].name),
            ExprKind::Un { op, arg } => {
                let a = self.eval_expr(arg);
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
            } => {
                let l = self.eval_expr_for_lhs(left, &[right]);
                let r = self.eval_expr(right);
                if *unchecked && self.allow_unchecked() {
                    let sym = match op {
                        BinOp::Add => "+",
                        BinOp::Sub => "-",
                        BinOp::Mul => "*",
                        _ => "+",
                    };
                    format!("(({l}) {sym} ({r}))")
                } else {
                    let helper = match op {
                        BinOp::Add => "ibx_i53_add",
                        BinOp::Sub => "ibx_i53_sub",
                        BinOp::Mul => "ibx_i53_mul",
                        _ => "ibx_i53_add",
                    };
                    let res = self.fresh("i53");
                    let st = self.fresh("st");
                    self.write_indent();
                    let _ = writeln!(self.out, "int64_t {res} = 0;");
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
                let l = self.eval_expr_for_lhs(left, &[right]);
                let r = self.eval_expr(right);
                match op {
                    IntDivOp::CheckedIdiv
                    | IntDivOp::CheckedImod
                    | IntDivOp::CheckedI53Div
                    | IntDivOp::CheckedI53Mod => {
                        let is_i53 = matches!(op, IntDivOp::CheckedI53Div | IntDivOp::CheckedI53Mod);
                        let is_div = matches!(op, IntDivOp::CheckedIdiv | IntDivOp::CheckedI53Div);
                        if *unchecked && self.allow_unchecked() {
                            let sym = if is_div { "/" } else { "%" };
                            format!("(({l}) {sym} ({r}))")
                        } else {
                            let (cty, helper) = match (is_i53, is_div) {
                                (false, true) => ("int32_t", "ibx_checked_i32_div"),
                                (false, false) => ("int32_t", "ibx_checked_i32_mod"),
                                (true, true) => ("int64_t", "ibx_checked_i53_div"),
                                (true, false) => ("int64_t", "ibx_checked_i53_mod"),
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
                            let _ = writeln!(
                                self.out,
                                "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};"
                            );
                            res
                        }
                    }
                    IntDivOp::Idiv => format!("ibx_i32_div({l}, {r})"),
                    IntDivOp::Udiv => format!("ibx_u32_div({l}, {r})"),
                    IntDivOp::Imod => format!("ibx_i32_mod({l}, {r})"),
                    IntDivOp::Umod => format!("ibx_u32_mod({l}, {r})"),
                }
            }
            ExprKind::Cast { to, arg } => {
                let a = self.eval_expr(arg);
                match (*to, arg.ty) {
                    (Ty::I32, Ty::F64) => format!("ibx_f64_to_i32({a})"),
                    (Ty::U32, Ty::F64) => format!("ibx_f64_to_u32({a})"),
                    (Ty::I53, Ty::F64) => {
                        let res = self.fresh("i53");
                        let st = self.fresh("st");
                        self.write_indent();
                        let _ = writeln!(self.out, "int64_t {res} = 0;");
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "uint32_t {st} = ibx_f64_to_i53({a}, &{res}, ibx_msg);"
                        );
                        self.write_indent();
                        let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                        res
                    }
                    (Ty::I53, Ty::U32) => format!("(int64_t)(uint32_t)({a})"),
                    (Ty::I53, Ty::I53) => a,
                    (Ty::I53, _) => format!("(int64_t)({a})"),
                    (Ty::I32, Ty::I53) => format!("ibx_u32_to_i32((uint32_t)({a}))"),
                    (Ty::I32, Ty::U32) => format!("ibx_u32_to_i32({a})"),
                    (Ty::I32, Ty::I32) => a,
                    (Ty::I32, _) => format!("ibx_u32_to_i32((uint32_t)({a}))"),
                    (Ty::U32, _) => format!("(uint32_t)({a})"),
                    (Ty::F64, _) => format!("(double)({a})"),
                    _ => a,
                }
            }
            ExprKind::Math { op, args } => self.eval_math(*op, args),
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                if expr_may_trap_or_call(then_expr) || expr_may_trap_or_call(else_expr) {
                    let c = self.eval_expr(cond);
                    let res = self.fresh("tern");
                    let rty = c_type(&self.module.types, e.ty);
                    self.write_indent();
                    let _ = writeln!(self.out, "{rty} {res};");
                    self.write_indent();
                    let _ = writeln!(self.out, "if (({c}) != 0) {{");
                    self.indent += 1;
                    let tv = self.eval_expr(then_expr);
                    self.write_indent();
                    let _ = writeln!(self.out, "{res} = {tv};");
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("} else {\n");
                    self.indent += 1;
                    let ev = self.eval_expr(else_expr);
                    self.write_indent();
                    let _ = writeln!(self.out, "{res} = {ev};");
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                    res
                } else {
                    let c = self.eval_expr(cond);
                    let t = self.eval_expr(then_expr);
                    let f = self.eval_expr(else_expr);
                    format!("(({c}) ? ({t}) : ({f}))")
                }
            }
            ExprKind::Call { callee, args } => {
                let mut evaled = Vec::with_capacity(args.len() + 3);
                for (i, a) in args.iter().enumerate() {
                    let later: Vec<&Expr> = args[i + 1..].iter().collect();
                    evaled.push(self.eval_expr_for_lhs(a, &later));
                }
                let f = self.module.func(*callee);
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
                    let rty = c_type(&self.module.types, f.ret_ty);
                    evaled.push(format!("&{res}"));
                    evaled.push("ibx_msg".to_owned());
                    self.write_indent();
                    let _ = writeln!(self.out, "{rty} {res};");
                    self.write_indent();
                    let _ = writeln!(self.out, "uint32_t {st} = {sym}({});", evaled.join(", "));
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    res
                }
            }
            ExprKind::StructLit { struct_id, fields } => {
                let s = self.module.types.struct_def(*struct_id);
                let mut fvals = Vec::with_capacity(fields.len());
                for (i, f) in fields.iter().enumerate() {
                    let later: Vec<&Expr> = fields[i + 1..].iter().collect();
                    fvals.push(self.eval_expr_for_lhs(f, &later));
                }
                let mut out = format!("(IbxS_{}){{ ", s.name);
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
                    fvals.push(self.eval_expr_for_lhs(f, &later));
                }
                let mut out = format!(
                    "(IbxU_{}){{ .kind = {arm_tag}, .u = {{ .arm_{arm_tag} = {{ ",
                    u.name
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
                    Ty::TypedArray(TaKind::I16 | TaKind::I8) => "(int32_t)",
                    Ty::TypedArray(TaKind::U16 | TaKind::U8) | Ty::BytesView | Ty::StrSlice => {
                        "(uint32_t)"
                    }
                    _ => "",
                };
                let eff_unchecked = *unchecked && self.allow_unchecked();
                if eff_unchecked
                    && let Some(br) = bref
                    && let Some(pname) = self.lookup_ptr_alias(br).map(str::to_owned)
                {
                    let iv = self.eval_expr(index);
                    return format!("{cast_prefix}{pname}[{iv}]");
                }
                let bv = self.eval_expr_for_lhs(buf, &[index]);
                let iv = self.eval_expr(index);
                if eff_unchecked {
                    return format!("{cast_prefix}({bv}).ptr[(uint32_t)({iv})]");
                }
                let idx_tmp = self.fresh("i");
                let res_tmp = self.fresh("el");
                let ity = c_type(&self.module.types, index.ty);
                let rty = c_type(&self.module.types, e.ty);
                self.write_indent();
                let _ = writeln!(self.out, "{ity} {idx_tmp} = {iv};");
                self.write_indent();
                if index.ty == Ty::I32 {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} < 0 || (uint32_t){idx_tmp} >= ({bv}).len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} >= ({bv}).len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
                    );
                }
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "{rty} {res_tmp} = {cast_prefix}({bv}).ptr[(uint32_t){idx_tmp}];"
                );
                res_tmp
            }
            ExprKind::LengthGet { buf } => {
                let b = self.eval_expr(buf);
                format!("({b}).len")
            }
            ExprKind::SlabAtField {
                slab,
                struct_id,
                index,
                field_idx,
                unchecked,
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
                if fdef.ty == Ty::StrSlice {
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
                    let iv = self.eval_expr(index);
                    let idx_tmp = self.fresh("si");
                    let sl_tmp = self.fresh("sl");
                    let res = self.fresh("str");
                    let st = self.fresh("st");
                    let ity = c_type(&self.module.types, index.ty);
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
                if eff_unchecked
                    && let Some(br) = bref
                    && let Some((rname, _, _, _)) = self.lookup_slab_alias(br)
                {
                    let rname = rname.to_owned();
                    let iv = self.eval_expr(index);
                    return format!("{reader}({rname} + (size_t)(uint32_t)({iv}) * {stride}u + {foff}u)");
                }
                let sv = self.eval_expr_for_lhs(slab, &[index]);
                let iv = self.eval_expr(index);
                if eff_unchecked {
                    return format!(
                        "{reader}(({sv}).rows + (size_t)(uint32_t)({iv}) * {stride}u + {foff}u)"
                    );
                }
                let idx_tmp = self.fresh("si");
                let sl_tmp = self.fresh("sl");
                let res = self.fresh("sf");
                let ity = c_type(&self.module.types, index.ty);
                let rty = c_type(&self.module.types, e.ty);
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
                } else {
                    let _ = writeln!(
                        self.out,
                        "if ({idx_tmp} >= {sl_tmp}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"slab index out of bounds\");"
                    );
                }
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "{rty} {res} = {reader}({sl_tmp}.rows + (size_t)(uint32_t){idx_tmp} * {stride}u + {foff}u);"
                );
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
                    let iv = self.eval_expr(index);
                    return format!("ibx_slab_read_u32({dname} + (size_t)(uint32_t)({iv}) * 24u + 8u)");
                }
                let sv = self.eval_expr_for_lhs(slab, &[index]);
                let iv = self.eval_expr(index);
                if eff_unchecked {
                    return format!(
                        "ibx_slab_read_u32(({sv}).dir + (size_t)(uint32_t)({iv}) * 24u + 8u)"
                    );
                }
                let idx_tmp = self.fresh("ri");
                let sl_tmp = self.fresh("sl");
                let res = self.fresh("rev");
                let ity = c_type(&self.module.types, index.ty);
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
                let lv = self.eval_expr(len);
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
                let lv = self.eval_expr(initial_cap);
                let (ty_s, ctor) = match elem {
                    ValueElem::Struct(sid) => {
                        let sname = &self.module.types.struct_def(*sid).name;
                        (format!("IbxVA_{sname}"), format!("ibx_new_va_{sname}"))
                    }
                    ValueElem::Union(uid) => {
                        let uname = &self.module.types.union_def(*uid).name;
                        (format!("IbxVA_U_{uname}"), format!("ibx_new_va_u_{uname}"))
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
                res
            }
            ExprKind::ValueArrayPush { arr, value } => {
                let av = self.eval_expr_for_lhs(arr, &[value]);
                let vv = self.eval_expr(value);
                if let Ty::ValueArray(elem) = arr.ty {
                    let ctor = match elem {
                        ValueElem::Struct(sid) => {
                            let sname = &self.module.types.struct_def(sid).name;
                            format!("ibx_push_va_{sname}")
                        }
                        ValueElem::Union(uid) => {
                            let uname = &self.module.types.union_def(uid).name;
                            format!("ibx_push_va_u_{uname}")
                        }
                    };
                    let res = self.fresh("plen");
                    let st = self.fresh("st");
                    self.write_indent();
                    let _ = writeln!(self.out, "uint32_t {res} = 0u;");
                    self.write_indent();
                    let _ = writeln!(
                        self.out,
                        "uint32_t {st} = {ctor}(&({av}), {vv}, &{res}, ibx_msg);"
                    );
                    self.write_indent();
                    let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
                    res
                } else {
                    "0u".to_owned()
                }
            }
            ExprKind::BytesLit(bytes) => {
                let mut s = String::from("((IbxBytesView){ (const uint8_t *)");
                write_c_byte_string(bytes, &mut s);
                let _ = write!(s, ", {}u }})", bytes.len());
                s
            }
            ExprKind::StrSlice { base, start, end } => {
                let bv = self.eval_expr_for_lhs(base, &[start, end]);
                let sv = self.eval_expr_for_lhs(start, &[end]);
                let ev = self.eval_expr(end);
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
                let ov = self.eval_expr(offset);
                let o64 = i64_offset_str(offset.ty, &ov);
                let res = self.fresh("rd");
                let st = self.fresh("st");
                let rty = c_type(&self.module.types, e.ty);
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
                    self.eval_expr(inner)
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
                let lo_v = self.eval_expr_for_lhs(lo, &[hi]);
                let hi_v = self.eval_expr(hi);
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
        if left.ty == Ty::I32 {
            match op {
                BinOp::Add => return format!("ibx_i32_add({l}, {r})"),
                BinOp::Sub => return format!("ibx_i32_sub({l}, {r})"),
                BinOp::Mul => return format!("ibx_i32_mul({l}, {r})"),
                BinOp::Shl => return format!("ibx_i32_shl({l}, {r})"),
                BinOp::Shr => return format!("ibx_i32_shr({l}, {r})"),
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
        if left.ty == Ty::U32 {
            match op {
                BinOp::Shl => return format!("(({l}) << (({r}) & 31u))"),
                BinOp::Shr => return format!("ibx_i32_shr(ibx_u32_to_i32({l}), ibx_u32_to_i32((uint32_t)({r})))"),
                BinOp::UShr => return format!("ibx_u32_shr({l}, (uint32_t)({r}))"),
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

    fn eval_math(&mut self, op: MathOp, args: &[Expr]) -> String {
        let mut vals = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let later: Vec<&Expr> = args[i + 1..].iter().collect();
            vals.push(self.eval_expr_for_lhs(a, &later));
        }
        match op {
            MathOp::Sqrt => format!("sqrt({})", vals[0]),
            MathOp::Abs => format!("fabs({})", vals[0]),
            MathOp::Floor => format!("floor({})", vals[0]),
            MathOp::Ceil => format!("ceil({})", vals[0]),
            MathOp::Trunc => format!("trunc({})", vals[0]),
            MathOp::Min => format!("ibx_f64_min({}, {})", vals[0], vals[1]),
            MathOp::Max => format!("ibx_f64_max({}, {})", vals[0], vals[1]),
            MathOp::Imul => format!("ibx_i32_mul(ibx_u32_to_i32((uint32_t)({})), ibx_u32_to_i32((uint32_t)({})))", vals[0], vals[1]),
            MathOp::Clz32 => format!("ibx_clz32((uint32_t)({}))", vals[0]),
            MathOp::Fround => format!("(double)(float)({})", vals[0]),
            MathOp::Sin => format!("sin({})", vals[0]),
            MathOp::Cos => format!("cos({})", vals[0]),
            MathOp::Tan => format!("tan({})", vals[0]),
            MathOp::Exp => format!("exp({})", vals[0]),
            MathOp::Log => format!("log({})", vals[0]),
            MathOp::Pow => format!("pow({}, {})", vals[0], vals[1]),
            MathOp::F64TotalCmp => format!("ibx_f64_total_cmp({}, {})", vals[0], vals[1]),
        }
    }

    pub(crate) fn emit_fn_contract_entry(&mut self) {
        // Soundness: `Boundary` checks ONLY exported `requires(...)`; `old(...)` and `ensures(...)`
        // execute ONLY in `ContractMode::Check` (and AFTER leading `requires(...)`)!
        if self.opts.contracts != ContractMode::Check {
            return;
        }
        let mut olds: Vec<(usize, &Expr)> = Vec::new();
        collect_old_exprs_stmts(&self.func.body, &mut olds);
        for (key, inner) in olds {
            if expr_uses_non_param_local(inner, self.func) {
                continue;
            }
            let val = self.eval_expr(inner);
            let snap = self.fresh("old");
            let ty = c_type(&self.module.types, inner.ty);
            self.write_indent();
            let _ = writeln!(self.out, "const {ty} {snap} = {val};");
            self.old_snapshots.push((key, snap));
        }
    }

    pub(crate) fn emit_fn_contract_ensures(&mut self, result_var: Option<&str>) {
        if self.opts.contracts != ContractMode::Check {
            return;
        }
        let prev_res = self.cur_result_var.take();
        self.cur_result_var = result_var.map(str::to_owned);
        for s in &self.func.body {
            if let Stmt::Contract {
                kind: ContractKind::Ensures,
                cond,
                label,
                ..
            } = s
            {
                let c = self.eval_expr(cond);
                let msg = contract_c_msg("ensures failed", label.as_deref());
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY(!({c}))) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"{msg}\");"
                );
            }
        }
        self.cur_result_var = prev_res;
    }

    pub(crate) fn emit_return_with_contracts(&mut self, value: Option<&Expr>) {
        if let Some(v) = value {
            let r_val = self.eval_expr(v);
            let rtmp = self.fresh("ret");
            let rty = c_type(&self.module.types, self.func.ret_ty);
            self.write_indent();
            let _ = writeln!(self.out, "{rty} {rtmp} = {r_val};");
            self.emit_fn_contract_ensures(Some(&rtmp));
            self.write_indent();
            let _ = writeln!(self.out, "*ibx_out = {rtmp};");
        } else {
            self.emit_fn_contract_ensures(None);
        }
        self.write_indent();
        self.out.push_str("return IBX_OK;\n");
    }

    pub(crate) fn emit_contract_stmt(
        &mut self,
        kind: ContractKind,
        cond: &Expr,
        label: Option<&str>,
    ) {
        match self.opts.contracts {
            ContractMode::Erase => return,
            ContractMode::Boundary => {
                if !self.func.exported || kind != ContractKind::Requires {
                    return;
                }
            }
            ContractMode::Check => {
                if kind == ContractKind::Ensures {
                    // Checked at every `return` / fallthrough.
                    return;
                }
            }
        }
        if kind == ContractKind::Decreases {
            let mv = self.eval_expr(cond);
            let mtmp = self.fresh("dec");
            self.write_indent();
            let _ = writeln!(self.out, "int64_t {mtmp} = (int64_t)({mv});");
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if (IBX_UNLIKELY({mtmp} < 0)) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"decreases measure negative\");"
            );
            if let Some((has, prev)) = self.while_measures.last().cloned() {
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY({has} && {mtmp} >= {prev})) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"decreases measure did not decrease\");"
                );
                self.write_indent();
                let _ = writeln!(self.out, "{prev} = {mtmp}; {has} = 1u;");
            }
            return;
        }
        let c = self.eval_expr(cond);
        let pfx = match kind {
            ContractKind::Requires => "requires failed",
            ContractKind::Invariant => "invariant failed",
            ContractKind::Assert => "assert failed",
            ContractKind::Ensures => "ensures failed",
            ContractKind::Decreases => "decreases failed",
        };
        let msg = contract_c_msg(pfx, label);
        self.write_indent();
        let _ = writeln!(
            self.out,
            "if (IBX_UNLIKELY(!({c}))) IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"{msg}\");"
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

fn expr_uses_non_param_local(e: &Expr, func: &Function) -> bool {
    match &e.kind {
        ExprKind::Local(l) => !func.locals[l.0 as usize].is_param,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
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
        } => expr_uses_non_param_local(left, func) || expr_uses_non_param_local(right, func),
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::Old(arg) => expr_uses_non_param_local(arg, func),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            expr_uses_non_param_local(cond, func)
                || expr_uses_non_param_local(then_expr, func)
                || expr_uses_non_param_local(else_expr, func)
        }
        ExprKind::StrSlice { base, start, end } => {
            expr_uses_non_param_local(base, func)
                || expr_uses_non_param_local(start, func)
                || expr_uses_non_param_local(end, func)
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            args.iter().any(|a| expr_uses_non_param_local(a, func))
        }
        _ => false,
    }
}

fn contract_c_msg(pfx: &str, label: Option<&str>) -> String {
    let raw = match label {
        Some(l) if !l.is_empty() => format!("{pfx}: {l}"),
        _ => pfx.to_owned(),
    };
    raw.chars()
        .map(|ch| match ch {
            '"' | '\\' | '\n' | '\r' => ' ',
            c if c.is_ascii_graphic() || c == ' ' => c,
            _ => ' ',
        })
        .collect()
}

fn collect_old_exprs_stmts<'a>(stmts: &'a [Stmt], out: &mut Vec<(usize, &'a Expr)>) {
    for s in stmts {
        match s {
            Stmt::Contract {
                kind: ContractKind::Ensures | ContractKind::Invariant,
                cond,
                ..
            } => collect_old_exprs(cond, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_old_exprs_stmts(then_body, out);
                collect_old_exprs_stmts(else_body, out);
            }
            Stmt::While { body, .. } => collect_old_exprs_stmts(body, out),
            Stmt::ForCounted(cf) => collect_old_exprs_stmts(&cf.body, out),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_old_exprs_stmts(&a.body, out);
                }
                collect_old_exprs_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_old_exprs_stmts(b, out);
                }
                collect_old_exprs_stmts(default_body, out);
            }
            _ => {}
        }
    }
}

fn collect_old_exprs<'a>(e: &'a Expr, out: &mut Vec<(usize, &'a Expr)>) {
    match &e.kind {
        ExprKind::Old(inner) => {
            out.push((std::ptr::from_ref(e) as usize, inner));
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
        } => {
            collect_old_exprs(left, out);
            collect_old_exprs(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg } => collect_old_exprs(arg, out),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_old_exprs(cond, out);
            collect_old_exprs(then_expr, out);
            collect_old_exprs(else_expr, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_old_exprs(lo, out);
            collect_old_exprs(hi, out);
            collect_old_exprs(body, out);
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. } => {
            for a in args {
                collect_old_exprs(a, out);
            }
        }
        _ => {}
    }
}

fn i64_offset_str(ty: Ty, expr: &str) -> String {
    if ty == Ty::U32 {
        format!("(int64_t)(uint32_t)({expr})")
    } else {
        format!("(int64_t)({expr})")
    }
}

pub(crate) fn write_c_byte_string(bytes: &[u8], out: &mut String) {
    out.push('"');
    for &b in bytes {
        let _ = write!(out, "\\x{b:02x}");
    }
    out.push('"');
}

pub(crate) fn write_const_table_elems(data: &ConstTableData, out: &mut String) {
    match data {
        ConstTableData::F64(vals) => {
            if vals.is_empty() {
                out.push_str("0.0");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if v.is_nan() {
                    out.push_str("NAN");
                } else if v.is_infinite() {
                    out.push_str(if *v < 0.0 { "(-INFINITY)" } else { "INFINITY" });
                } else {
                    let s = format!("{v:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        out.push_str(&s);
                    } else {
                        let _ = write!(out, "{s}.0");
                    }
                }
            }
        }
        ConstTableData::F32(vals) => {
            if vals.is_empty() {
                out.push_str("0.0f");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let d = *v as f64;
                if d.is_nan() {
                    out.push_str("NAN");
                } else if d.is_infinite() {
                    out.push_str(if d < 0.0 { "(-INFINITY)" } else { "INFINITY" });
                } else {
                    let s = format!("{d:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        let _ = write!(out, "(float){s}");
                    } else {
                        let _ = write!(out, "(float){s}.0");
                    }
                }
            }
        }
        ConstTableData::I32(vals) => {
            if vals.is_empty() {
                out.push('0');
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                if *v == i32::MIN {
                    out.push_str("(-2147483647 - 1)");
                } else {
                    let _ = write!(out, "{v}");
                }
            }
        }
        ConstTableData::U32(vals) => {
            if vals.is_empty() {
                out.push_str("0u");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{v}u");
            }
        }
        ConstTableData::U8(vals) => {
            if vals.is_empty() {
                out.push_str("0u");
                return;
            }
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{v}u");
            }
        }
    }
}
