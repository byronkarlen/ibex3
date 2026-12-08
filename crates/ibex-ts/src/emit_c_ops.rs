//! C11 binary/math/cast/spec helper emitters (split from `emit_c_expr.rs`).

use std::fmt::Write as _;

use crate::emit_c::{FnCEmitter, c_type};
use crate::emit_c_expr::expr_needs_short_circuit;
use crate::ir::*;
use crate::types::{FixedArrayId, Ty};

impl<'a> FnCEmitter<'a> {
    pub(crate) fn eval_bin(&mut self, op: BinOp, left: &Expr, right: &Expr) -> String {
        // Short-circuit `&&` and `||` when RHS may trap or call!
        if matches!(op, BinOp::And | BinOp::Or) && expr_needs_short_circuit(right) {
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
        if matches!(left.ty, Ty::I64 | Ty::U64)
            && matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor)
        {
            let sym = match op {
                BinOp::BitAnd => "&",
                BinOp::BitOr => "|",
                _ => "^",
            };
            return if left.ty == Ty::I64 {
                format!("ibx_u64_to_i64((uint64_t)({l}) {sym} (uint64_t)({r}))")
            } else {
                format!("((uint64_t)({l}) {sym} (uint64_t)({r}))")
            };
        }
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

    pub(crate) fn emit_checked_cast(&mut self, cty: &str, helper: &str, arg: &str) -> String {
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

    pub(crate) fn eval_math(&mut self, op: MathOp, args: &[Expr], res_ty: Ty) -> String {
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
            Ty::I64 => self.emit_checked_cast("int64_t", "ibx_i128_checked_to_i64", val),
            Ty::U64 => self.emit_checked_cast("uint64_t", "ibx_i128_checked_to_u64", val),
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
    } else if e.ty == Ty::U64 {
        format!("ibx_i128_u64((uint64_t)({val}))")
    } else {
        format!("ibx_i128_i64((int64_t)({val}))")
    }
}

pub(crate) fn i64_offset_str(ty: Ty, expr: &str) -> String {
    if ty == Ty::U32 {
        format!("(int64_t)(uint32_t)({expr})")
    } else {
        format!("(int64_t)({expr})")
    }
}

impl<'a> FnCEmitter<'a> {
    pub(crate) fn emit_fixed_index_get(
        &mut self,
        buf: &Expr,
        index: &Expr,
        elem_ty: Ty,
        fa_len: u16,
        unchecked: bool,
    ) -> String {
        let eff_unchecked = unchecked && self.allow_unchecked();
        let bv = self.eval_expr_for_lhs(buf, &[index]);
        let iv_raw = self.eval_expr(index);
        if eff_unchecked {
            let iv = self.emit_narrow_spec_i128(index, &iv_raw);
            return format!("({bv}).v[(uint32_t)({iv})]");
        }
        let idx_tmp = self.fresh("i");
        let res_tmp = self.fresh("el");
        let is_spec_idx = is_spec_i128(index);
        let ity = if is_spec_idx {
            "IbxI128".to_owned()
        } else {
            c_type(&self.module.types, index.ty, &self.opts.symbol_prefix)
        };
        let rty = c_type(&self.module.types, elem_ty, &self.opts.symbol_prefix);
        self.write_indent();
        let _ = writeln!(self.out, "{ity} {idx_tmp} = {iv_raw};");
        self.write_indent();
        if is_spec_idx {
            let _ = writeln!(
                self.out,
                "if (ibx_i128_cmp({idx_tmp}, ibx_i128_i64(0)) < 0 || ibx_i128_cmp({idx_tmp}, ibx_i128_u64({fa_len}u)) >= 0) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
            );
        } else if index.ty == Ty::I32 {
            let _ = writeln!(
                self.out,
                "if ({idx_tmp} < 0 || (uint32_t){idx_tmp} >= {fa_len}u) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
            );
        } else if index.ty == Ty::I53 {
            let _ = writeln!(
                self.out,
                "if ({idx_tmp} < 0 || (uint64_t){idx_tmp} >= {fa_len}u) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
            );
        } else {
            let _ = writeln!(
                self.out,
                "if ({idx_tmp} >= {fa_len}u) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
            );
        }
        self.write_indent();
        let u32_idx = if is_spec_idx {
            format!("(uint32_t)({idx_tmp}.lo)")
        } else {
            format!("(uint32_t){idx_tmp}")
        };
        let _ = writeln!(self.out, "{rty} {res_tmp} = ({bv}).v[{u32_idx}];");
        res_tmp
    }

    pub(crate) fn emit_fixed_array_lit(&mut self, fa_id: FixedArrayId, elems: &[Expr]) -> String {
        let cname = crate::emit_c_contracts::c_fixed_array_name(fa_id, &self.opts.symbol_prefix);
        let mut vals = Vec::with_capacity(elems.len());
        for (idx, el) in elems.iter().enumerate() {
            let later: Vec<&Expr> = elems[idx + 1..].iter().collect();
            let v = if !later.is_empty() {
                self.eval_expr_for_lhs(el, &later)
            } else {
                self.eval_expr(el)
            };
            vals.push(v);
        }
        let res = self.fresh("fa");
        self.write_indent();
        let _ = writeln!(self.out, "{cname} {res};");
        for (idx, v) in vals.into_iter().enumerate() {
            self.write_indent();
            let _ = writeln!(self.out, "{res}.v[{idx}] = {v};");
        }
        res
    }

    pub(crate) fn emit_fixed_array_repeat(&mut self, fa_id: FixedArrayId, fill: &Expr) -> String {
        let fa = self.module.types.fixed_array_def(fa_id);
        let n = fa.len;
        let cname = crate::emit_c_contracts::c_fixed_array_name(fa_id, &self.opts.symbol_prefix);
        let elem_c = c_type(&self.module.types, fa.elem, &self.opts.symbol_prefix);
        let fv = self.eval_expr(fill);
        let ftmp = self.fresh("fv");
        let res = self.fresh("fa");
        let idx_v = self.fresh("fi");
        self.write_indent();
        let _ = writeln!(self.out, "{elem_c} {ftmp} = {fv};");
        self.write_indent();
        let _ = writeln!(self.out, "{cname} {res};");
        self.write_indent();
        let _ = writeln!(
            self.out,
            "for (uint32_t {idx_v} = 0u; {idx_v} < {n}u; {idx_v}++) {{ {res}.v[{idx_v}] = {ftmp}; }}"
        );
        res
    }

    pub(crate) fn emit_fixed_array_init(
        &mut self,
        fa_id: FixedArrayId,
        iv: LocalId,
        body: &Expr,
    ) -> String {
        let fa = self.module.types.fixed_array_def(fa_id);
        let n = fa.len;
        let cname = crate::emit_c_contracts::c_fixed_array_name(fa_id, &self.opts.symbol_prefix);
        let res = self.fresh("fa");
        self.write_indent();
        let _ = writeln!(self.out, "{cname} {res};");
        self.write_indent();
        let _ = writeln!(self.out, "for (int32_t l_{0} = 0; l_{0} < {n}; l_{0}++) {{", iv.0);
        self.indent += 1;
        let v = self.eval_expr(body);
        self.write_indent();
        let _ = writeln!(self.out, "{res}.v[(uint32_t)l_{}] = {v};", iv.0);
        self.indent -= 1;
        self.write_indent();
        self.out.push_str("}\n");
        res
    }

    pub(crate) fn emit_fixed_array_with(
        &mut self,
        fa_id: FixedArrayId,
        base: &Expr,
        index: &Expr,
        value: &Expr,
        unchecked: bool,
    ) -> String {
        let fa = self.module.types.fixed_array_def(fa_id);
        let n = fa.len;
        let cname = crate::emit_c_contracts::c_fixed_array_name(fa_id, &self.opts.symbol_prefix);
        let bv = self.eval_expr_for_lhs(base, &[index, value]);
        let iv_raw = self.eval_expr_for_lhs(index, &[value]);
        let iv = self.emit_narrow_spec_i128(index, &iv_raw);
        let vv = self.eval_expr(value);
        let idx_t = self.fresh("fi");
        let res = self.fresh("fa");
        self.write_indent();
        let _ = writeln!(self.out, "int64_t {idx_t} = (int64_t)({iv});");
        if !(unchecked && self.allow_unchecked()) {
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if (IBX_UNLIKELY({idx_t} < 0 || {idx_t} >= {n})) {{ if (ibx_msg) *ibx_msg = \"fixedArrayWith index out of bounds\"; return IBX_TRAP_BOUNDS; }}"
            );
        }
        self.write_indent();
        let _ = writeln!(self.out, "{cname} {res} = {bv};");
        self.write_indent();
        let _ = writeln!(self.out, "{res}.v[(uint32_t){idx_t}] = {vv};");
        res
    }

    pub(crate) fn emit_parse_f64(
        &mut self,
        res_ty: Ty,
        buf: &Expr,
        start: &Expr,
        end: &Expr,
        unchecked: bool,
    ) -> String {
        let bv = self.eval_expr_for_lhs(buf, &[start, end]);
        let sv_raw = self.eval_expr_for_lhs(start, &[end]);
        let sv = self.emit_narrow_spec_i128(start, &sv_raw);
        let ev_raw = self.eval_expr(end);
        let ev = self.emit_narrow_spec_i128(end, &ev_raw);
        let s64 = match start.ty {
            Ty::I32 => format!("(int64_t)({sv})"),
            Ty::U32 => format!("(int64_t)(uint64_t)({sv})"),
            _ => format!("(int64_t)({sv})"),
        };
        let e64 = match end.ty {
            Ty::I32 => format!("(int64_t)({ev})"),
            Ty::U32 => format!("(int64_t)(uint64_t)({ev})"),
            _ => format!("(int64_t)({ev})"),
        };
        let cname = c_type(&self.module.types, res_ty, &self.opts.symbol_prefix);
        let res = self.fresh("pf64");
        self.write_indent();
        let _ = writeln!(self.out, "{cname} {res};");
        if unchecked && self.allow_unchecked() {
            self.write_indent();
            let _ = writeln!(
                self.out,
                "ibx_parse_f64_unchecked((const uint8_t *)({bv}).ptr, {s64}, {e64}, &{res}.f_ok, &{res}.f_value, &{res}.f_next);"
            );
        } else {
            let st = self.fresh("st");
            self.write_indent();
            let _ = writeln!(
                self.out,
                "uint32_t {st} = ibx_parse_f64((const uint8_t *)({bv}).ptr, ({bv}).len, {s64}, {e64}, &{res}.f_ok, &{res}.f_value, &{res}.f_next, ibx_msg);"
            );
            self.write_indent();
            let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        }
        res
    }
}


