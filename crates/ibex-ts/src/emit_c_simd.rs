//! Portable fixed-width SIMD (`f32x4`, `i32x4`, `u8x16`) C11/NEON/SSE2/Wasm128/JS emitters (`LLP 0020.013`).
//!
//! Emits `IBX_SIMD_H` strictly on demand (`module_uses_simd`), supporting:
//! - `-DIBX_SIMD_SCALAR=1` (portable `_Alignas(16)` scalar oracle),
//! - `__wasm_simd128__` (`<wasm_simd128.h>`),
//! - `__aarch64__` (`<arm_neon.h>` — strictly 64-bit ARMv8 NEON),
//! - `__SSE2__` (`<emmintrin.h>` — pure SSE2, zero SSE4.1 required),
//! - portable scalar fallback otherwise.

use std::fmt::Write as _;

use crate::emit_c::FnCEmitter;
use crate::ir::*;
use crate::types::{SimdKind, Ty, TypeArena};

/// Detect whether `module` references any SIMD type or op anywhere.
pub(crate) fn module_uses_simd(module: &Module) -> bool {
    if module.types.structs.iter().any(|s| {
        s.fields
            .iter()
            .any(|f| module.types.contains_simd(f.ty))
    }) {
        return true;
    }
    if module
        .globals
        .iter()
        .any(|g| module.types.contains_simd(g.ty) || expr_uses_simd(&g.init))
    {
        return true;
    }
    module.functions.iter().any(|f| {
        module.types.contains_simd(f.ret_ty)
            || f.locals.iter().any(|l| module.types.contains_simd(l.ty))
            || stmts_use_simd(&f.body)
    })
}

/// Detect whether `func` uses `f32x4` anywhere (rejected under `certify("finite")` with `IBX2019`).
pub(crate) fn fn_uses_f32x4(types: &TypeArena, func: &Function) -> bool {
    let has_f32x4_ty = |ty: Ty| ty_contains_f32x4(types, ty);
    if has_f32x4_ty(func.ret_ty) || func.locals.iter().any(|l| has_f32x4_ty(l.ty)) {
        return true;
    }
    stmts_use_f32x4(&func.body)
}

fn ty_contains_f32x4(types: &TypeArena, ty: Ty) -> bool {
    match ty {
        Ty::Simd(SimdKind::F32x4) => true,
        Ty::Struct(sid) => types
            .struct_def(sid)
            .fields
            .iter()
            .any(|f| ty_contains_f32x4(types, f.ty)),
        Ty::Union(uid) => types
            .union_def(uid)
            .arms
            .iter()
            .any(|a| ty_contains_f32x4(types, Ty::Struct(a.struct_id))),
        Ty::FixedArray(fid, _) => ty_contains_f32x4(types, types.fixed_array_def(fid).elem),
        _ => false,
    }
}

fn stmts_use_simd(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::SimdStore { .. } => true,
        Stmt::Let { init: e, .. }
        | Stmt::Assign { value: e, .. }
        | Stmt::ExprStmt { expr: e, .. }
        | Stmt::Fail { code: e, .. }
        | Stmt::Contract { cond: e, .. } => expr_uses_simd(e),
        Stmt::Return { value: Some(e), .. } => expr_uses_simd(e),
        Stmt::IndexAssign { buf, index, value, .. }
        | Stmt::BinaryWrite { buf, offset: index, value, .. }
        | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
            expr_uses_simd(buf) || expr_uses_simd(index) || expr_uses_simd(value)
        }
        Stmt::Print { args, .. } => args.iter().any(expr_uses_simd),
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_uses_simd(cond) || stmts_use_simd(then_body) || stmts_use_simd(else_body)
        }
        Stmt::While { cond, body, .. } => expr_uses_simd(cond) || stmts_use_simd(body),
        Stmt::ForCounted(cf) => {
            expr_uses_simd(&cf.init) || expr_uses_simd(&cf.limit) || stmts_use_simd(&cf.body)
        }
        Stmt::SwitchUnion { arms, default_body, .. } => {
            arms.iter().any(|a| stmts_use_simd(&a.body)) || stmts_use_simd(default_body)
        }
        Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
            expr_uses_simd(scrutinee)
                || arms.iter().any(|(_, b)| stmts_use_simd(b))
                || stmts_use_simd(default_body)
        }
        Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => false,
    })
}

fn expr_uses_simd(e: &Expr) -> bool {
    if matches!(e.ty, Ty::Simd(_)) {
        return true;
    }
    match &e.kind {
        ExprKind::SimdLoad { .. } | ExprKind::SimdOp { .. } => true,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            expr_uses_simd(left) || expr_uses_simd(right)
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
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. } => expr_uses_simd(arg),
        ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. } => {
            expr_uses_simd(a) || expr_uses_simd(b) || expr_uses_simd(c)
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. } => args.iter().any(expr_uses_simd),
        _ => false,
    }
}

fn stmts_use_f32x4(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::SimdStore { kind: SimdKind::F32x4, .. } => true,
        Stmt::SimdStore { buf, index, value, .. } => {
            expr_uses_f32x4(buf) || expr_uses_f32x4(index) || expr_uses_f32x4(value)
        }
        Stmt::Let { init: e, .. }
        | Stmt::Assign { value: e, .. }
        | Stmt::ExprStmt { expr: e, .. }
        | Stmt::Fail { code: e, .. }
        | Stmt::Contract { cond: e, .. } => expr_uses_f32x4(e),
        Stmt::Return { value: Some(e), .. } => expr_uses_f32x4(e),
        Stmt::IndexAssign { buf, index, value, .. }
        | Stmt::BinaryWrite { buf, offset: index, value, .. }
        | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
            expr_uses_f32x4(buf) || expr_uses_f32x4(index) || expr_uses_f32x4(value)
        }
        Stmt::Print { args, .. } => args.iter().any(expr_uses_f32x4),
        Stmt::If { cond, then_body, else_body, .. } => {
            expr_uses_f32x4(cond) || stmts_use_f32x4(then_body) || stmts_use_f32x4(else_body)
        }
        Stmt::While { cond, body, .. } => expr_uses_f32x4(cond) || stmts_use_f32x4(body),
        Stmt::ForCounted(cf) => {
            expr_uses_f32x4(&cf.init) || expr_uses_f32x4(&cf.limit) || stmts_use_f32x4(&cf.body)
        }
        Stmt::SwitchUnion { arms, default_body, .. } => {
            arms.iter().any(|a| stmts_use_f32x4(&a.body)) || stmts_use_f32x4(default_body)
        }
        Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
            expr_uses_f32x4(scrutinee)
                || arms.iter().any(|(_, b)| stmts_use_f32x4(b))
                || stmts_use_f32x4(default_body)
        }
        Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => false,
    })
}

fn expr_uses_f32x4(e: &Expr) -> bool {
    if e.ty == Ty::Simd(SimdKind::F32x4) {
        return true;
    }
    match &e.kind {
        ExprKind::SimdLoad { kind: SimdKind::F32x4, .. } => true,
        ExprKind::SimdOp { op, args } => {
            matches!(
                op,
                SimdOp::F32x4Splat
                    | SimdOp::F32x4Make
                    | SimdOp::F32x4Add
                    | SimdOp::F32x4Sub
                    | SimdOp::F32x4Mul
                    | SimdOp::F32x4Div
                    | SimdOp::F32x4Neg
                    | SimdOp::F32x4Abs
                    | SimdOp::F32x4Sqrt
                    | SimdOp::F32x4Min
                    | SimdOp::F32x4Max
                    | SimdOp::F32x4Sum
                    | SimdOp::F32x4Lane(_)
            ) || args.iter().any(expr_uses_f32x4)
        }
        ExprKind::SimdLoad { buf, index, .. }
        | ExprKind::Bin { left: buf, right: index, .. }
        | ExprKind::I53Bin { left: buf, right: index, .. }
        | ExprKind::IntDiv { left: buf, right: index, .. }
        | ExprKind::Wrap64Bin { left: buf, right: index, .. }
        | ExprKind::IndexGet { buf, index, .. }
        | ExprKind::BinaryRead { buf, offset: index, .. }
        | ExprKind::SlabAtField { slab: buf, index, .. }
        | ExprKind::SlabRowRev { slab: buf, index, .. }
        | ExprKind::ValueArrayPush { arr: buf, value: index } => {
            expr_uses_f32x4(buf) || expr_uses_f32x4(index)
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
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. } => expr_uses_f32x4(arg),
        ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. } => {
            expr_uses_f32x4(a) || expr_uses_f32x4(b) || expr_uses_f32x4(c)
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. } => args.iter().any(expr_uses_f32x4),
        _ => false,
    }
}

impl<'a> FnCEmitter<'a> {
    pub(crate) fn emit_simd_load(
        &mut self,
        kind: SimdKind,
        buf: &Expr,
        index: &Expr,
        unchecked: bool,
    ) -> String {
        let ptr_alias = match buf.kind {
            ExprKind::Local(l) => self
                .ptr_aliases
                .iter()
                .rev()
                .find(|&&(b, _)| b == BufRef::Local(l))
                .map(|(_, p)| p.clone()),
            ExprKind::Global(g) => self
                .ptr_aliases
                .iter()
                .rev()
                .find(|&&(b, _)| b == BufRef::Global(g))
                .map(|(_, p)| p.clone()),
            _ => None,
        };
        let bv = if ptr_alias.is_some() {
            String::new()
        } else {
            self.eval_expr_for_lhs(buf, &[index])
        };
        let iv_raw = self.eval_expr(index);
        let iv = self.emit_narrow_spec_i128(index, &iv_raw);
        let idx64 = match index.ty {
            Ty::I32 => format!("(int64_t)({iv})"),
            Ty::U32 => format!("(int64_t)(uint64_t)({iv})"),
            _ => format!("(int64_t)({iv})"),
        };
        let res = self.fresh("simd");
        let cty = kind.c_type();
        let (fn_chk, fn_unchk) = match kind {
            SimdKind::F32x4 => ("ibx_f32x4_load", "ibx_f32x4_load_unchecked"),
            SimdKind::I32x4 => ("ibx_i32x4_load", "ibx_i32x4_load_unchecked"),
            SimdKind::U8x16 => ("ibx_u8x16_load", "ibx_u8x16_load_unchecked"),
        };
        if unchecked && self.allow_unchecked() {
            let ptr_expr = ptr_alias.unwrap_or_else(|| format!("({bv}).ptr"));
            self.write_indent();
            let _ = writeln!(self.out, "{cty} {res} = {fn_unchk}({ptr_expr}, {idx64});");
        } else {
            let ptr_expr = ptr_alias.unwrap_or_else(|| format!("({bv}).ptr"));
            let len_expr = if bv.is_empty() {
                let bref = match buf.kind {
                    ExprKind::Local(l) => BufRef::Local(l),
                    ExprKind::Global(g) => BufRef::Global(g),
                    _ => unreachable!(),
                };
                format!("{}.len", self.buf_c_expr(bref))
            } else {
                format!("({bv}).len")
            };
            let st = self.fresh("st");
            self.write_indent();
            let _ = writeln!(self.out, "{cty} {res};");
            self.write_indent();
            let _ = writeln!(
                self.out,
                "uint32_t {st} = {fn_chk}({ptr_expr}, {len_expr}, {idx64}, &{res}, ibx_msg);"
            );
            self.write_indent();
            let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        }
        res
    }

    pub(crate) fn emit_simd_store(
        &mut self,
        kind: SimdKind,
        buf: &Expr,
        index: &Expr,
        value: &Expr,
        unchecked: bool,
    ) {
        let ptr_alias = match buf.kind {
            ExprKind::Local(l) => self
                .ptr_aliases
                .iter()
                .rev()
                .find(|&&(b, _)| b == BufRef::Local(l))
                .map(|(_, p)| p.clone()),
            ExprKind::Global(g) => self
                .ptr_aliases
                .iter()
                .rev()
                .find(|&&(b, _)| b == BufRef::Global(g))
                .map(|(_, p)| p.clone()),
            _ => None,
        };
        let bv = if ptr_alias.is_some() {
            String::new()
        } else {
            self.eval_expr_for_lhs(buf, &[index, value])
        };
        let iv_raw = self.eval_expr_for_lhs(index, &[value]);
        let iv = self.emit_narrow_spec_i128(index, &iv_raw);
        let vv = self.eval_expr(value);
        let idx64 = match index.ty {
            Ty::I32 => format!("(int64_t)({iv})"),
            Ty::U32 => format!("(int64_t)(uint64_t)({iv})"),
            _ => format!("(int64_t)({iv})"),
        };
        let (fn_chk, fn_unchk) = match kind {
            SimdKind::F32x4 => ("ibx_f32x4_store", "ibx_f32x4_store_unchecked"),
            SimdKind::I32x4 => ("ibx_i32x4_store", "ibx_i32x4_store_unchecked"),
            SimdKind::U8x16 => ("ibx_u8x16_store", "ibx_u8x16_store_unchecked"),
        };
        if unchecked && self.allow_unchecked() {
            let ptr_expr = ptr_alias.unwrap_or_else(|| format!("({bv}).ptr"));
            self.write_indent();
            let _ = writeln!(self.out, "{fn_unchk}({ptr_expr}, {idx64}, {vv});");
        } else {
            let ptr_expr = ptr_alias.unwrap_or_else(|| format!("({bv}).ptr"));
            let len_expr = if bv.is_empty() {
                let bref = match buf.kind {
                    ExprKind::Local(l) => BufRef::Local(l),
                    ExprKind::Global(g) => BufRef::Global(g),
                    _ => unreachable!(),
                };
                format!("{}.len", self.buf_c_expr(bref))
            } else {
                format!("({bv}).len")
            };
            let st = self.fresh("st");
            self.write_indent();
            let _ = writeln!(
                self.out,
                "uint32_t {st} = {fn_chk}({ptr_expr}, {len_expr}, {idx64}, {vv}, ibx_msg);"
            );
            self.write_indent();
            let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        }
    }

    pub(crate) fn emit_simd_op(&mut self, op: SimdOp, args: &[Expr]) -> String {
        let mut ev = Vec::with_capacity(args.len());
        for (i, a) in args.iter().enumerate() {
            let later: Vec<&Expr> = args[i + 1..].iter().collect();
            let s = if !later.is_empty() {
                self.eval_expr_for_lhs(a, &later)
            } else {
                self.eval_expr(a)
            };
            ev.push(self.emit_narrow_spec_i128(a, &s));
        }
        match op {
            SimdOp::F32x4Splat => format!("ibx_f32x4_splat((float)({}))", ev[0]),
            SimdOp::F32x4Make => format!(
                "ibx_f32x4_make((float)({}), (float)({}), (float)({}), (float)({}))",
                ev[0], ev[1], ev[2], ev[3]
            ),
            SimdOp::F32x4Add => format!("ibx_f32x4_add({}, {})", ev[0], ev[1]),
            SimdOp::F32x4Sub => format!("ibx_f32x4_sub({}, {})", ev[0], ev[1]),
            SimdOp::F32x4Mul => format!("ibx_f32x4_mul({}, {})", ev[0], ev[1]),
            SimdOp::F32x4Div => format!("ibx_f32x4_div({}, {})", ev[0], ev[1]),
            SimdOp::F32x4Neg => format!("ibx_f32x4_neg({})", ev[0]),
            SimdOp::F32x4Abs => format!("ibx_f32x4_abs({})", ev[0]),
            SimdOp::F32x4Sqrt => format!("ibx_f32x4_sqrt({})", ev[0]),
            SimdOp::F32x4Min => format!("ibx_f32x4_min({}, {})", ev[0], ev[1]),
            SimdOp::F32x4Max => format!("ibx_f32x4_max({}, {})", ev[0], ev[1]),
            SimdOp::F32x4Sum => format!("ibx_f32x4_sum({})", ev[0]),
            SimdOp::F32x4Lane(k) => format!("ibx_f32x4_lane({}, {k}u)", ev[0]),

            SimdOp::I32x4Splat => format!("ibx_i32x4_splat((int32_t)({}))", ev[0]),
            SimdOp::I32x4Make => format!(
                "ibx_i32x4_make((int32_t)({}), (int32_t)({}), (int32_t)({}), (int32_t)({}))",
                ev[0], ev[1], ev[2], ev[3]
            ),
            SimdOp::I32x4AddWrap => format!("ibx_i32x4_add_wrap({}, {})", ev[0], ev[1]),
            SimdOp::I32x4SubWrap => format!("ibx_i32x4_sub_wrap({}, {})", ev[0], ev[1]),
            SimdOp::I32x4MulWrap => format!("ibx_i32x4_mul_wrap({}, {})", ev[0], ev[1]),
            SimdOp::I32x4NegWrap => format!("ibx_i32x4_neg_wrap({})", ev[0]),
            SimdOp::I32x4And => format!("ibx_i32x4_and({}, {})", ev[0], ev[1]),
            SimdOp::I32x4Or => format!("ibx_i32x4_or({}, {})", ev[0], ev[1]),
            SimdOp::I32x4Xor => format!("ibx_i32x4_xor({}, {})", ev[0], ev[1]),
            SimdOp::I32x4Min => format!("ibx_i32x4_min({}, {})", ev[0], ev[1]),
            SimdOp::I32x4Max => format!("ibx_i32x4_max({}, {})", ev[0], ev[1]),
            SimdOp::I32x4Eq => format!("ibx_i32x4_eq({}, {})", ev[0], ev[1]),
            SimdOp::I32x4Lt => format!("ibx_i32x4_lt({}, {})", ev[0], ev[1]),
            SimdOp::I32x4Select => format!("ibx_i32x4_select({}, {}, {})", ev[0], ev[1], ev[2]),
            SimdOp::I32x4Lane(k) => format!("ibx_i32x4_lane({}, {k}u)", ev[0]),

            SimdOp::U8x16Splat => format!("ibx_u8x16_splat((uint8_t)({}))", ev[0]),
            SimdOp::U8x16AddWrap => format!("ibx_u8x16_add_wrap({}, {})", ev[0], ev[1]),
            SimdOp::U8x16SubWrap => format!("ibx_u8x16_sub_wrap({}, {})", ev[0], ev[1]),
            SimdOp::U8x16And => format!("ibx_u8x16_and({}, {})", ev[0], ev[1]),
            SimdOp::U8x16Or => format!("ibx_u8x16_or({}, {})", ev[0], ev[1]),
            SimdOp::U8x16Xor => format!("ibx_u8x16_xor({}, {})", ev[0], ev[1]),
            SimdOp::U8x16Eq => format!("ibx_u8x16_eq({}, {})", ev[0], ev[1]),
            SimdOp::U8x16Lt => format!("ibx_u8x16_lt({}, {})", ev[0], ev[1]),
            SimdOp::U8x16Select => format!("ibx_u8x16_select({}, {}, {})", ev[0], ev[1], ev[2]),
            SimdOp::U8x16Lane(k) => format!("ibx_u8x16_lane({}, {k}u)", ev[0]),
            SimdOp::U8x16Bitmask => format!("ibx_u8x16_bitmask({})", ev[0]),
        }
    }
}

/// Complete portable C11/NEON/SSE2/Wasm128 SIMD header (`LLP 0020.013`).
pub(crate) const IBX_SIMD_H: &str = r#"#ifndef IBX_SIMD_DEFINED
#define IBX_SIMD_DEFINED

IBX_INLINE float ibx_f32_canon_s(float x) {
    if (x != x) {
        uint32_t q = 0x7fc00000u;
        float r;
        memcpy(&r, &q, 4u);
        return r;
    }
    return x;
}
IBX_INLINE float ibx_f32_min_s(float a, float b) {
    if (a != a || b != b) {
        uint32_t q = 0x7fc00000u;
        float r;
        memcpy(&r, &q, 4u);
        return r;
    }
    if (a == 0.0f && b == 0.0f) {
        uint32_t ua, ub;
        memcpy(&ua, &a, 4u);
        memcpy(&ub, &b, 4u);
        uint32_t u = ua | ub;
        float r;
        memcpy(&r, &u, 4u);
        return r;
    }
    return a < b ? a : b;
}
IBX_INLINE float ibx_f32_max_s(float a, float b) {
    if (a != a || b != b) {
        uint32_t q = 0x7fc00000u;
        float r;
        memcpy(&r, &q, 4u);
        return r;
    }
    if (a == 0.0f && b == 0.0f) {
        uint32_t ua, ub;
        memcpy(&ua, &a, 4u);
        memcpy(&ub, &b, 4u);
        uint32_t u = ua & ub;
        float r;
        memcpy(&r, &u, 4u);
        return r;
    }
    return a > b ? a : b;
}

#if !defined(IBX_SIMD_SCALAR) && defined(__wasm_simd128__)
#include <wasm_simd128.h>
typedef v128_t ibx_f32x4;
typedef v128_t ibx_i32x4;
typedef v128_t ibx_u8x16;

IBX_INLINE ibx_f32x4 ibx_f32x4_splat(float x) { return wasm_f32x4_splat(x); }
IBX_INLINE ibx_f32x4 ibx_f32x4_make(float a, float b, float c, float d) { return wasm_f32x4_make(a, b, c, d); }
IBX_INLINE ibx_f32x4 ibx_f32x4_load_unchecked(const float *ptr, int64_t idx) { return wasm_v128_load(ptr + (uint64_t)idx); }
IBX_INLINE void ibx_f32x4_store_unchecked(float *ptr, int64_t idx, ibx_f32x4 v) {
    v128_t is_nan = wasm_f32x4_ne(v, v);
    v128_t qnan = wasm_i32x4_splat(0x7fc00000);
    wasm_v128_store(ptr + (uint64_t)idx, wasm_v128_bitselect(qnan, v, is_nan));
}
IBX_INLINE double ibx_f32x4_lane(ibx_f32x4 v, uint32_t lane) {
    float tmp[4]; wasm_v128_store(tmp, v); return (double)ibx_f32_canon_s(tmp[lane]);
}
IBX_INLINE ibx_f32x4 ibx_f32x4_add(ibx_f32x4 a, ibx_f32x4 b) { return wasm_f32x4_add(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_sub(ibx_f32x4 a, ibx_f32x4 b) { return wasm_f32x4_sub(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_mul(ibx_f32x4 a, ibx_f32x4 b) { return wasm_f32x4_mul(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_div(ibx_f32x4 a, ibx_f32x4 b) { return wasm_f32x4_div(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_neg(ibx_f32x4 a) { return wasm_f32x4_neg(a); }
IBX_INLINE ibx_f32x4 ibx_f32x4_abs(ibx_f32x4 a) { return wasm_f32x4_abs(a); }
IBX_INLINE ibx_f32x4 ibx_f32x4_sqrt(ibx_f32x4 a) { return wasm_f32x4_sqrt(a); }
IBX_INLINE ibx_f32x4 ibx_f32x4_min(ibx_f32x4 a, ibx_f32x4 b) { return wasm_f32x4_min(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_max(ibx_f32x4 a, ibx_f32x4 b) { return wasm_f32x4_max(a, b); }
IBX_INLINE double ibx_f32x4_sum(ibx_f32x4 v) {
    float t[4]; wasm_v128_store(t, v);
    float s0 = t[0] + t[1]; float s1 = t[2] + t[3];
    return (double)ibx_f32_canon_s(s0 + s1);
}

IBX_INLINE ibx_i32x4 ibx_i32x4_splat(int32_t x) { return wasm_i32x4_splat(x); }
IBX_INLINE ibx_i32x4 ibx_i32x4_make(int32_t a, int32_t b, int32_t c, int32_t d) { return wasm_i32x4_make(a, b, c, d); }
IBX_INLINE ibx_i32x4 ibx_i32x4_load_unchecked(const int32_t *ptr, int64_t idx) { return wasm_v128_load(ptr + (uint64_t)idx); }
IBX_INLINE void ibx_i32x4_store_unchecked(int32_t *ptr, int64_t idx, ibx_i32x4 v) { wasm_v128_store(ptr + (uint64_t)idx, v); }
IBX_INLINE int32_t ibx_i32x4_lane(ibx_i32x4 v, uint32_t lane) { int32_t t[4]; wasm_v128_store(t, v); return t[lane]; }
IBX_INLINE ibx_i32x4 ibx_i32x4_add_wrap(ibx_i32x4 a, ibx_i32x4 b) { return wasm_i32x4_add(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_sub_wrap(ibx_i32x4 a, ibx_i32x4 b) { return wasm_i32x4_sub(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_mul_wrap(ibx_i32x4 a, ibx_i32x4 b) { return wasm_i32x4_mul(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_neg_wrap(ibx_i32x4 a) { return wasm_i32x4_neg(a); }
IBX_INLINE ibx_i32x4 ibx_i32x4_and(ibx_i32x4 a, ibx_i32x4 b) { return wasm_v128_and(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_or(ibx_i32x4 a, ibx_i32x4 b) { return wasm_v128_or(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_xor(ibx_i32x4 a, ibx_i32x4 b) { return wasm_v128_xor(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_min(ibx_i32x4 a, ibx_i32x4 b) { return wasm_i32x4_min(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_max(ibx_i32x4 a, ibx_i32x4 b) { return wasm_i32x4_max(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_eq(ibx_i32x4 a, ibx_i32x4 b) { return wasm_i32x4_eq(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_lt(ibx_i32x4 a, ibx_i32x4 b) { return wasm_i32x4_lt(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_select(ibx_i32x4 m, ibx_i32x4 a, ibx_i32x4 b) { return wasm_v128_bitselect(a, b, m); }

IBX_INLINE ibx_u8x16 ibx_u8x16_splat(uint8_t x) { return wasm_u8x16_splat(x); }
IBX_INLINE ibx_u8x16 ibx_u8x16_load_unchecked(const uint8_t *ptr, int64_t idx) { return wasm_v128_load(ptr + (uint64_t)idx); }
IBX_INLINE void ibx_u8x16_store_unchecked(uint8_t *ptr, int64_t idx, ibx_u8x16 v) { wasm_v128_store(ptr + (uint64_t)idx, v); }
IBX_INLINE int32_t ibx_u8x16_lane(ibx_u8x16 v, uint32_t lane) { uint8_t t[16]; wasm_v128_store(t, v); return (int32_t)t[lane]; }
IBX_INLINE ibx_u8x16 ibx_u8x16_add_wrap(ibx_u8x16 a, ibx_u8x16 b) { return wasm_i8x16_add(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_sub_wrap(ibx_u8x16 a, ibx_u8x16 b) { return wasm_i8x16_sub(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_and(ibx_u8x16 a, ibx_u8x16 b) { return wasm_v128_and(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_or(ibx_u8x16 a, ibx_u8x16 b) { return wasm_v128_or(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_xor(ibx_u8x16 a, ibx_u8x16 b) { return wasm_v128_xor(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_eq(ibx_u8x16 a, ibx_u8x16 b) { return wasm_i8x16_eq(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_lt(ibx_u8x16 a, ibx_u8x16 b) { return wasm_u8x16_lt(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_select(ibx_u8x16 m, ibx_u8x16 a, ibx_u8x16 b) { return wasm_v128_bitselect(a, b, m); }
IBX_INLINE uint32_t ibx_u8x16_bitmask(ibx_u8x16 v) { return (uint32_t)wasm_i8x16_bitmask(v); }

#elif !defined(IBX_SIMD_SCALAR) && defined(__aarch64__)
#include <arm_neon.h>
typedef float32x4_t ibx_f32x4;
typedef int32x4_t ibx_i32x4;
typedef uint8x16_t ibx_u8x16;

IBX_INLINE ibx_f32x4 ibx_f32x4_splat(float x) { return vdupq_n_f32(x); }
IBX_INLINE ibx_f32x4 ibx_f32x4_make(float a, float b, float c, float d) { float t[4] = { a, b, c, d }; return vld1q_f32(t); }
IBX_INLINE ibx_f32x4 ibx_f32x4_load_unchecked(const float *ptr, int64_t idx) { return vld1q_f32(ptr + (uint64_t)idx); }
IBX_INLINE void ibx_f32x4_store_unchecked(float *ptr, int64_t idx, ibx_f32x4 v) {
    uint32x4_t ok = vceqq_f32(v, v);
    ibx_f32x4 qnan = vreinterpretq_f32_u32(vdupq_n_u32(0x7fc00000u));
    vst1q_f32(ptr + (uint64_t)idx, vbslq_f32(ok, v, qnan));
}
IBX_INLINE double ibx_f32x4_lane(ibx_f32x4 v, uint32_t lane) {
    float t[4]; vst1q_f32(t, v); return (double)ibx_f32_canon_s(t[lane]);
}
IBX_INLINE ibx_f32x4 ibx_f32x4_add(ibx_f32x4 a, ibx_f32x4 b) { return vaddq_f32(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_sub(ibx_f32x4 a, ibx_f32x4 b) { return vsubq_f32(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_mul(ibx_f32x4 a, ibx_f32x4 b) { return vmulq_f32(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_div(ibx_f32x4 a, ibx_f32x4 b) { return vdivq_f32(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_neg(ibx_f32x4 a) { return vnegq_f32(a); }
IBX_INLINE ibx_f32x4 ibx_f32x4_abs(ibx_f32x4 a) { return vabsq_f32(a); }
IBX_INLINE ibx_f32x4 ibx_f32x4_sqrt(ibx_f32x4 a) { return vsqrtq_f32(a); }
IBX_INLINE ibx_f32x4 ibx_f32x4_min(ibx_f32x4 a, ibx_f32x4 b) { return vminq_f32(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_max(ibx_f32x4 a, ibx_f32x4 b) { return vmaxq_f32(a, b); }
IBX_INLINE double ibx_f32x4_sum(ibx_f32x4 v) {
    float t[4]; vst1q_f32(t, v);
    float s0 = t[0] + t[1]; float s1 = t[2] + t[3];
    return (double)ibx_f32_canon_s(s0 + s1);
}

IBX_INLINE ibx_i32x4 ibx_i32x4_splat(int32_t x) { return vdupq_n_s32(x); }
IBX_INLINE ibx_i32x4 ibx_i32x4_make(int32_t a, int32_t b, int32_t c, int32_t d) { int32_t t[4] = { a, b, c, d }; return vld1q_s32(t); }
IBX_INLINE ibx_i32x4 ibx_i32x4_load_unchecked(const int32_t *ptr, int64_t idx) { return vld1q_s32(ptr + (uint64_t)idx); }
IBX_INLINE void ibx_i32x4_store_unchecked(int32_t *ptr, int64_t idx, ibx_i32x4 v) { vst1q_s32(ptr + (uint64_t)idx, v); }
IBX_INLINE int32_t ibx_i32x4_lane(ibx_i32x4 v, uint32_t lane) { int32_t t[4]; vst1q_s32(t, v); return t[lane]; }
IBX_INLINE ibx_i32x4 ibx_i32x4_add_wrap(ibx_i32x4 a, ibx_i32x4 b) {
    return vreinterpretq_s32_u32(vaddq_u32(vreinterpretq_u32_s32(a), vreinterpretq_u32_s32(b)));
}
IBX_INLINE ibx_i32x4 ibx_i32x4_sub_wrap(ibx_i32x4 a, ibx_i32x4 b) {
    return vreinterpretq_s32_u32(vsubq_u32(vreinterpretq_u32_s32(a), vreinterpretq_u32_s32(b)));
}
IBX_INLINE ibx_i32x4 ibx_i32x4_mul_wrap(ibx_i32x4 a, ibx_i32x4 b) {
    return vreinterpretq_s32_u32(vmulq_u32(vreinterpretq_u32_s32(a), vreinterpretq_u32_s32(b)));
}
IBX_INLINE ibx_i32x4 ibx_i32x4_neg_wrap(ibx_i32x4 a) {
    return vreinterpretq_s32_u32(vsubq_u32(vdupq_n_u32(0u), vreinterpretq_u32_s32(a)));
}
IBX_INLINE ibx_i32x4 ibx_i32x4_and(ibx_i32x4 a, ibx_i32x4 b) { return vandq_s32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_or(ibx_i32x4 a, ibx_i32x4 b) { return vorrq_s32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_xor(ibx_i32x4 a, ibx_i32x4 b) { return veorq_s32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_min(ibx_i32x4 a, ibx_i32x4 b) { return vminq_s32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_max(ibx_i32x4 a, ibx_i32x4 b) { return vmaxq_s32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_eq(ibx_i32x4 a, ibx_i32x4 b) { return vreinterpretq_s32_u32(vceqq_s32(a, b)); }
IBX_INLINE ibx_i32x4 ibx_i32x4_lt(ibx_i32x4 a, ibx_i32x4 b) { return vreinterpretq_s32_u32(vcltq_s32(a, b)); }
IBX_INLINE ibx_i32x4 ibx_i32x4_select(ibx_i32x4 m, ibx_i32x4 a, ibx_i32x4 b) {
    return vbslq_s32(vreinterpretq_u32_s32(m), a, b);
}

IBX_INLINE ibx_u8x16 ibx_u8x16_splat(uint8_t x) { return vdupq_n_u8(x); }
IBX_INLINE ibx_u8x16 ibx_u8x16_load_unchecked(const uint8_t *ptr, int64_t idx) { return vld1q_u8(ptr + (uint64_t)idx); }
IBX_INLINE void ibx_u8x16_store_unchecked(uint8_t *ptr, int64_t idx, ibx_u8x16 v) { vst1q_u8(ptr + (uint64_t)idx, v); }
IBX_INLINE int32_t ibx_u8x16_lane(ibx_u8x16 v, uint32_t lane) { uint8_t t[16]; vst1q_u8(t, v); return (int32_t)t[lane]; }
IBX_INLINE ibx_u8x16 ibx_u8x16_add_wrap(ibx_u8x16 a, ibx_u8x16 b) { return vaddq_u8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_sub_wrap(ibx_u8x16 a, ibx_u8x16 b) { return vsubq_u8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_and(ibx_u8x16 a, ibx_u8x16 b) { return vandq_u8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_or(ibx_u8x16 a, ibx_u8x16 b) { return vorrq_u8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_xor(ibx_u8x16 a, ibx_u8x16 b) { return veorq_u8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_eq(ibx_u8x16 a, ibx_u8x16 b) { return vceqq_u8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_lt(ibx_u8x16 a, ibx_u8x16 b) { return vcltq_u8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_select(ibx_u8x16 m, ibx_u8x16 a, ibx_u8x16 b) { return vbslq_u8(m, a, b); }
IBX_INLINE uint32_t ibx_u8x16_bitmask(ibx_u8x16 v) {
    uint8x16_t sign = vreinterpretq_u8_s8(vshrq_n_s8(vreinterpretq_s8_u8(v), 7));
    static const uint8_t weights[16] = { 1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u, 1u, 2u, 4u, 8u, 16u, 32u, 64u, 128u };
    uint8x16_t m = vandq_u8(sign, vld1q_u8(weights));
    return (uint32_t)vaddv_u8(vget_low_u8(m)) | ((uint32_t)vaddv_u8(vget_high_u8(m)) << 8u);
}

#elif !defined(IBX_SIMD_SCALAR) && defined(__SSE2__)
#include <emmintrin.h>
typedef __m128 ibx_f32x4;
typedef __m128i ibx_i32x4;
typedef __m128i ibx_u8x16;

IBX_INLINE ibx_f32x4 ibx_f32x4_splat(float x) { return _mm_set1_ps(x); }
IBX_INLINE ibx_f32x4 ibx_f32x4_make(float a, float b, float c, float d) { return _mm_setr_ps(a, b, c, d); }
IBX_INLINE ibx_f32x4 ibx_f32x4_load_unchecked(const float *ptr, int64_t idx) { return _mm_loadu_ps(ptr + (uint64_t)idx); }
IBX_INLINE void ibx_f32x4_store_unchecked(float *ptr, int64_t idx, ibx_f32x4 v) {
    __m128 is_nan = _mm_cmpunord_ps(v, v);
    __m128 qnan = _mm_castsi128_ps(_mm_set1_epi32(0x7fc00000));
    _mm_storeu_ps(ptr + (uint64_t)idx, _mm_or_ps(_mm_and_ps(is_nan, qnan), _mm_andnot_ps(is_nan, v)));
}
IBX_INLINE double ibx_f32x4_lane(ibx_f32x4 v, uint32_t lane) {
    float t[4]; _mm_storeu_ps(t, v); return (double)ibx_f32_canon_s(t[lane]);
}
IBX_INLINE ibx_f32x4 ibx_f32x4_add(ibx_f32x4 a, ibx_f32x4 b) { return _mm_add_ps(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_sub(ibx_f32x4 a, ibx_f32x4 b) { return _mm_sub_ps(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_mul(ibx_f32x4 a, ibx_f32x4 b) { return _mm_mul_ps(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_div(ibx_f32x4 a, ibx_f32x4 b) { return _mm_div_ps(a, b); }
IBX_INLINE ibx_f32x4 ibx_f32x4_neg(ibx_f32x4 a) { return _mm_xor_ps(a, _mm_set1_ps(-0.0f)); }
IBX_INLINE ibx_f32x4 ibx_f32x4_abs(ibx_f32x4 a) { return _mm_andnot_ps(_mm_set1_ps(-0.0f), a); }
IBX_INLINE ibx_f32x4 ibx_f32x4_sqrt(ibx_f32x4 a) { return _mm_sqrt_ps(a); }
IBX_INLINE ibx_f32x4 ibx_f32x4_min(ibx_f32x4 a, ibx_f32x4 b) {
    __m128 unord = _mm_cmpunord_ps(a, b);
    __m128 qnan = _mm_castsi128_ps(_mm_set1_epi32(0x7fc00000));
    __m128 m = _mm_or_ps(_mm_min_ps(a, b), _mm_min_ps(b, a));
    return _mm_or_ps(_mm_and_ps(unord, qnan), _mm_andnot_ps(unord, m));
}
IBX_INLINE ibx_f32x4 ibx_f32x4_max(ibx_f32x4 a, ibx_f32x4 b) {
    __m128 unord = _mm_cmpunord_ps(a, b);
    __m128 qnan = _mm_castsi128_ps(_mm_set1_epi32(0x7fc00000));
    __m128 m = _mm_and_ps(_mm_max_ps(a, b), _mm_max_ps(b, a));
    return _mm_or_ps(_mm_and_ps(unord, qnan), _mm_andnot_ps(unord, m));
}
IBX_INLINE double ibx_f32x4_sum(ibx_f32x4 v) {
    float t[4]; _mm_storeu_ps(t, v);
    float s0 = t[0] + t[1]; float s1 = t[2] + t[3];
    return (double)ibx_f32_canon_s(s0 + s1);
}

IBX_INLINE ibx_i32x4 ibx_i32x4_splat(int32_t x) { return _mm_set1_epi32(x); }
IBX_INLINE ibx_i32x4 ibx_i32x4_make(int32_t a, int32_t b, int32_t c, int32_t d) { return _mm_setr_epi32(a, b, c, d); }
IBX_INLINE ibx_i32x4 ibx_i32x4_load_unchecked(const int32_t *ptr, int64_t idx) { return _mm_loadu_si128((const __m128i *)(ptr + (uint64_t)idx)); }
IBX_INLINE void ibx_i32x4_store_unchecked(int32_t *ptr, int64_t idx, ibx_i32x4 v) { _mm_storeu_si128((__m128i *)(ptr + (uint64_t)idx), v); }
IBX_INLINE int32_t ibx_i32x4_lane(ibx_i32x4 v, uint32_t lane) { int32_t t[4]; _mm_storeu_si128((__m128i *)t, v); return t[lane]; }
IBX_INLINE ibx_i32x4 ibx_i32x4_add_wrap(ibx_i32x4 a, ibx_i32x4 b) { return _mm_add_epi32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_sub_wrap(ibx_i32x4 a, ibx_i32x4 b) { return _mm_sub_epi32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_mul_wrap(ibx_i32x4 a, ibx_i32x4 b) {
    __m128i p02 = _mm_mul_epu32(a, b);
    __m128i p13 = _mm_mul_epu32(_mm_srli_si128(a, 4), _mm_srli_si128(b, 4));
    return _mm_unpacklo_epi32(_mm_shuffle_epi32(p02, _MM_SHUFFLE(0, 0, 2, 0)),
                              _mm_shuffle_epi32(p13, _MM_SHUFFLE(0, 0, 2, 0)));
}
IBX_INLINE ibx_i32x4 ibx_i32x4_neg_wrap(ibx_i32x4 a) { return _mm_sub_epi32(_mm_setzero_si128(), a); }
IBX_INLINE ibx_i32x4 ibx_i32x4_and(ibx_i32x4 a, ibx_i32x4 b) { return _mm_and_si128(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_or(ibx_i32x4 a, ibx_i32x4 b) { return _mm_or_si128(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_xor(ibx_i32x4 a, ibx_i32x4 b) { return _mm_xor_si128(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_min(ibx_i32x4 a, ibx_i32x4 b) {
    __m128i gt = _mm_cmpgt_epi32(a, b);
    return _mm_or_si128(_mm_and_si128(gt, b), _mm_andnot_si128(gt, a));
}
IBX_INLINE ibx_i32x4 ibx_i32x4_max(ibx_i32x4 a, ibx_i32x4 b) {
    __m128i gt = _mm_cmpgt_epi32(a, b);
    return _mm_or_si128(_mm_and_si128(gt, a), _mm_andnot_si128(gt, b));
}
IBX_INLINE ibx_i32x4 ibx_i32x4_eq(ibx_i32x4 a, ibx_i32x4 b) { return _mm_cmpeq_epi32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_lt(ibx_i32x4 a, ibx_i32x4 b) { return _mm_cmplt_epi32(a, b); }
IBX_INLINE ibx_i32x4 ibx_i32x4_select(ibx_i32x4 m, ibx_i32x4 a, ibx_i32x4 b) {
    return _mm_or_si128(_mm_and_si128(m, a), _mm_andnot_si128(m, b));
}

IBX_INLINE ibx_u8x16 ibx_u8x16_splat(uint8_t x) { return _mm_set1_epi8((char)x); }
IBX_INLINE ibx_u8x16 ibx_u8x16_load_unchecked(const uint8_t *ptr, int64_t idx) { return _mm_loadu_si128((const __m128i *)(ptr + (uint64_t)idx)); }
IBX_INLINE void ibx_u8x16_store_unchecked(uint8_t *ptr, int64_t idx, ibx_u8x16 v) { _mm_storeu_si128((__m128i *)(ptr + (uint64_t)idx), v); }
IBX_INLINE int32_t ibx_u8x16_lane(ibx_u8x16 v, uint32_t lane) { uint8_t t[16]; _mm_storeu_si128((__m128i *)t, v); return (int32_t)t[lane]; }
IBX_INLINE ibx_u8x16 ibx_u8x16_add_wrap(ibx_u8x16 a, ibx_u8x16 b) { return _mm_add_epi8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_sub_wrap(ibx_u8x16 a, ibx_u8x16 b) { return _mm_sub_epi8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_and(ibx_u8x16 a, ibx_u8x16 b) { return _mm_and_si128(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_or(ibx_u8x16 a, ibx_u8x16 b) { return _mm_or_si128(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_xor(ibx_u8x16 a, ibx_u8x16 b) { return _mm_xor_si128(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_eq(ibx_u8x16 a, ibx_u8x16 b) { return _mm_cmpeq_epi8(a, b); }
IBX_INLINE ibx_u8x16 ibx_u8x16_lt(ibx_u8x16 a, ibx_u8x16 b) {
    __m128i bias = _mm_set1_epi8((char)-128);
    return _mm_cmplt_epi8(_mm_xor_si128(a, bias), _mm_xor_si128(b, bias));
}
IBX_INLINE ibx_u8x16 ibx_u8x16_select(ibx_u8x16 m, ibx_u8x16 a, ibx_u8x16 b) {
    return _mm_or_si128(_mm_and_si128(m, a), _mm_andnot_si128(m, b));
}
IBX_INLINE uint32_t ibx_u8x16_bitmask(ibx_u8x16 v) { return (uint32_t)_mm_movemask_epi8(v); }

#else
/* Portable strict ISO C11 _Alignas(16) scalar oracle (-DIBX_SIMD_SCALAR=1 or fallback). */
typedef struct { _Alignas(16) float v[4]; } ibx_f32x4;
typedef struct { _Alignas(16) int32_t v[4]; } ibx_i32x4;
typedef struct { _Alignas(16) uint8_t v[16]; } ibx_u8x16;

IBX_INLINE ibx_f32x4 ibx_f32x4_splat(float x) { ibx_f32x4 r; r.v[0]=x; r.v[1]=x; r.v[2]=x; r.v[3]=x; return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_make(float a, float b, float c, float d) { ibx_f32x4 r; r.v[0]=a; r.v[1]=b; r.v[2]=c; r.v[3]=d; return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_load_unchecked(const float *ptr, int64_t idx) { ibx_f32x4 r; memcpy(r.v, ptr + (uint64_t)idx, 16u); return r; }
IBX_INLINE void ibx_f32x4_store_unchecked(float *ptr, int64_t idx, ibx_f32x4 v) {
    float tmp[4]; for (uint32_t k = 0u; k < 4u; k++) tmp[k] = ibx_f32_canon_s(v.v[k]);
    memcpy(ptr + (uint64_t)idx, tmp, 16u);
}
IBX_INLINE double ibx_f32x4_lane(ibx_f32x4 v, uint32_t lane) { return (double)ibx_f32_canon_s(v.v[lane]); }
IBX_INLINE ibx_f32x4 ibx_f32x4_add(ibx_f32x4 a, ibx_f32x4 b) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=a.v[k]+b.v[k]; return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_sub(ibx_f32x4 a, ibx_f32x4 b) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=a.v[k]-b.v[k]; return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_mul(ibx_f32x4 a, ibx_f32x4 b) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=a.v[k]*b.v[k]; return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_div(ibx_f32x4 a, ibx_f32x4 b) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=a.v[k]/b.v[k]; return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_neg(ibx_f32x4 a) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=-a.v[k]; return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_abs(ibx_f32x4 a) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) { uint32_t u; memcpy(&u, &a.v[k], 4u); u &= 0x7fffffffu; memcpy(&r.v[k], &u, 4u); } return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_sqrt(ibx_f32x4 a) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=(float)sqrt((double)a.v[k]); return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_min(ibx_f32x4 a, ibx_f32x4 b) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_f32_min_s(a.v[k], b.v[k]); return r; }
IBX_INLINE ibx_f32x4 ibx_f32x4_max(ibx_f32x4 a, ibx_f32x4 b) { ibx_f32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_f32_max_s(a.v[k], b.v[k]); return r; }
IBX_INLINE double ibx_f32x4_sum(ibx_f32x4 v) { float s0 = v.v[0] + v.v[1]; float s1 = v.v[2] + v.v[3]; return (double)ibx_f32_canon_s(s0 + s1); }

IBX_INLINE ibx_i32x4 ibx_i32x4_splat(int32_t x) { ibx_i32x4 r; r.v[0]=x; r.v[1]=x; r.v[2]=x; r.v[3]=x; return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_make(int32_t a, int32_t b, int32_t c, int32_t d) { ibx_i32x4 r; r.v[0]=a; r.v[1]=b; r.v[2]=c; r.v[3]=d; return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_load_unchecked(const int32_t *ptr, int64_t idx) { ibx_i32x4 r; memcpy(r.v, ptr + (uint64_t)idx, 16u); return r; }
IBX_INLINE void ibx_i32x4_store_unchecked(int32_t *ptr, int64_t idx, ibx_i32x4 v) { memcpy(ptr + (uint64_t)idx, v.v, 16u); }
IBX_INLINE int32_t ibx_i32x4_lane(ibx_i32x4 v, uint32_t lane) { return v.v[lane]; }
IBX_INLINE ibx_i32x4 ibx_i32x4_add_wrap(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_u32_to_i32((uint32_t)a.v[k]+(uint32_t)b.v[k]); return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_sub_wrap(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_u32_to_i32((uint32_t)a.v[k]-(uint32_t)b.v[k]); return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_mul_wrap(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_u32_to_i32((uint32_t)a.v[k]*(uint32_t)b.v[k]); return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_neg_wrap(ibx_i32x4 a) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_u32_to_i32(0u-(uint32_t)a.v[k]); return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_and(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_u32_to_i32((uint32_t)a.v[k]&(uint32_t)b.v[k]); return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_or(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_u32_to_i32((uint32_t)a.v[k]|(uint32_t)b.v[k]); return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_xor(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=ibx_u32_to_i32((uint32_t)a.v[k]^(uint32_t)b.v[k]); return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_min(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=a.v[k]<b.v[k]?a.v[k]:b.v[k]; return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_max(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=a.v[k]>b.v[k]?a.v[k]:b.v[k]; return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_eq(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=a.v[k]==b.v[k]?-1:0; return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_lt(ibx_i32x4 a, ibx_i32x4 b) { ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) r.v[k]=a.v[k]<b.v[k]?-1:0; return r; }
IBX_INLINE ibx_i32x4 ibx_i32x4_select(ibx_i32x4 m, ibx_i32x4 a, ibx_i32x4 b) {
    ibx_i32x4 r; for (uint32_t k=0u;k<4u;k++) { uint32_t mv=(uint32_t)m.v[k]; r.v[k]=ibx_u32_to_i32((mv&(uint32_t)a.v[k])|((~mv)&(uint32_t)b.v[k])); } return r;
}

IBX_INLINE ibx_u8x16 ibx_u8x16_splat(uint8_t x) { ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=x; return r; }
IBX_INLINE ibx_u8x16 ibx_u8x16_load_unchecked(const uint8_t *ptr, int64_t idx) { ibx_u8x16 r; memcpy(r.v, ptr + (uint64_t)idx, 16u); return r; }
IBX_INLINE void ibx_u8x16_store_unchecked(uint8_t *ptr, int64_t idx, ibx_u8x16 v) { memcpy(ptr + (uint64_t)idx, v.v, 16u); }
IBX_INLINE int32_t ibx_u8x16_lane(ibx_u8x16 v, uint32_t lane) { return (int32_t)v.v[lane]; }
IBX_INLINE ibx_u8x16 ibx_u8x16_add_wrap(ibx_u8x16 a, ibx_u8x16 b) { ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=(uint8_t)(a.v[k]+b.v[k]); return r; }
IBX_INLINE ibx_u8x16 ibx_u8x16_sub_wrap(ibx_u8x16 a, ibx_u8x16 b) { ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=(uint8_t)(a.v[k]-b.v[k]); return r; }
IBX_INLINE ibx_u8x16 ibx_u8x16_and(ibx_u8x16 a, ibx_u8x16 b) { ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=(uint8_t)(a.v[k]&b.v[k]); return r; }
IBX_INLINE ibx_u8x16 ibx_u8x16_or(ibx_u8x16 a, ibx_u8x16 b) { ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=(uint8_t)(a.v[k]|b.v[k]); return r; }
IBX_INLINE ibx_u8x16 ibx_u8x16_xor(ibx_u8x16 a, ibx_u8x16 b) { ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=(uint8_t)(a.v[k]^b.v[k]); return r; }
IBX_INLINE ibx_u8x16 ibx_u8x16_eq(ibx_u8x16 a, ibx_u8x16 b) { ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=a.v[k]==b.v[k]?0xffu:0u; return r; }
IBX_INLINE ibx_u8x16 ibx_u8x16_lt(ibx_u8x16 a, ibx_u8x16 b) { ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=a.v[k]<b.v[k]?0xffu:0u; return r; }
IBX_INLINE ibx_u8x16 ibx_u8x16_select(ibx_u8x16 m, ibx_u8x16 a, ibx_u8x16 b) {
    ibx_u8x16 r; for (uint32_t k=0u;k<16u;k++) r.v[k]=(uint8_t)((m.v[k]&a.v[k])|((uint8_t)(~m.v[k])&b.v[k])); return r;
}
IBX_INLINE uint32_t ibx_u8x16_bitmask(ibx_u8x16 v) {
    uint32_t m = 0u; for (uint32_t k=0u;k<16u;k++) m |= ((uint32_t)(v.v[k] >> 7) << k); return m;
}
#endif

/* Safe bounds-checked SIMD loads & stores (never sign-extend negative idx). */
IBX_INLINE uint32_t ibx_f32x4_load(const float *ptr, uint32_t len, int64_t idx, ibx_f32x4 *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(idx < 0 || (uint64_t)idx + 4u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, "simd load out of bounds");
    *out = ibx_f32x4_load_unchecked(ptr, idx); return IBX_OK;
}
IBX_INLINE uint32_t ibx_f32x4_store(float *ptr, uint32_t len, int64_t idx, ibx_f32x4 v, const char **ibx_msg) {
    if (IBX_UNLIKELY(idx < 0 || (uint64_t)idx + 4u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, "simd store out of bounds");
    ibx_f32x4_store_unchecked(ptr, idx, v); return IBX_OK;
}
IBX_INLINE uint32_t ibx_i32x4_load(const int32_t *ptr, uint32_t len, int64_t idx, ibx_i32x4 *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(idx < 0 || (uint64_t)idx + 4u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, "simd load out of bounds");
    *out = ibx_i32x4_load_unchecked(ptr, idx); return IBX_OK;
}
IBX_INLINE uint32_t ibx_i32x4_store(int32_t *ptr, uint32_t len, int64_t idx, ibx_i32x4 v, const char **ibx_msg) {
    if (IBX_UNLIKELY(idx < 0 || (uint64_t)idx + 4u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, "simd store out of bounds");
    ibx_i32x4_store_unchecked(ptr, idx, v); return IBX_OK;
}
IBX_INLINE uint32_t ibx_u8x16_load(const uint8_t *ptr, uint32_t len, int64_t idx, ibx_u8x16 *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(idx < 0 || (uint64_t)idx + 16u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, "simd load out of bounds");
    *out = ibx_u8x16_load_unchecked(ptr, idx); return IBX_OK;
}
IBX_INLINE uint32_t ibx_u8x16_store(uint8_t *ptr, uint32_t len, int64_t idx, ibx_u8x16 v, const char **ibx_msg) {
    if (IBX_UNLIKELY(idx < 0 || (uint64_t)idx + 16u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, "simd store out of bounds");
    ibx_u8x16_store_unchecked(ptr, idx, v); return IBX_OK;
}
#endif
"#;

/// Emitted JS runtime helpers for portable SIMD (`LLP 0020.013`).
pub(crate) const IBX_SIMD_JS: &str = r#"function __ibxF32x4Splat(x) { const r = new Float32Array(4); r[0] = r[1] = r[2] = r[3] = x; return r; }
function __ibxF32x4Make(a, b, c, d) { const r = new Float32Array(4); r[0] = a; r[1] = b; r[2] = c; r[3] = d; return r; }
function __ibxF32x4Load(buf, idx) { if (idx < 0 || idx + 4 > buf.length) __ibxTrap("simd load out of bounds"); const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = buf[idx + k]; return r; }
function __ibxF32x4Store(buf, idx, v) { if (idx < 0 || idx + 4 > buf.length) __ibxTrap("simd store out of bounds"); for (let k = 0; k < 4; k++) buf[idx + k] = Number.isNaN(v[k]) ? NaN : v[k]; }
function __ibxF32x4Lane(v, k) { const x = v[k]; return Number.isNaN(x) ? NaN : x; }
function __ibxF32x4Add(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] + b[k]; return r; }
function __ibxF32x4Sub(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] - b[k]; return r; }
function __ibxF32x4Mul(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] * b[k]; return r; }
function __ibxF32x4Div(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] / b[k]; return r; }
function __ibxF32x4Neg(a) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = -a[k]; return r; }
function __ibxF32x4Abs(a) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.abs(a[k]); return r; }
function __ibxF32x4Sqrt(a) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.sqrt(a[k]); return r; }
function __ibxF32x4Min(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.min(a[k], b[k]); return r; }
function __ibxF32x4Max(a, b) { const r = new Float32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.max(a[k], b[k]); return r; }
function __ibxF32x4Sum(v) { const s = Math.fround(Math.fround(v[0] + v[1]) + Math.fround(v[2] + v[3])); return Number.isNaN(s) ? NaN : s; }
function __ibxI32x4Splat(x) { const r = new Int32Array(4); r[0] = r[1] = r[2] = r[3] = x | 0; return r; }
function __ibxI32x4Make(a, b, c, d) { const r = new Int32Array(4); r[0] = a | 0; r[1] = b | 0; r[2] = c | 0; r[3] = d | 0; return r; }
function __ibxI32x4Load(buf, idx) { if (idx < 0 || idx + 4 > buf.length) __ibxTrap("simd load out of bounds"); const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = buf[idx + k]; return r; }
function __ibxI32x4Store(buf, idx, v) { if (idx < 0 || idx + 4 > buf.length) __ibxTrap("simd store out of bounds"); for (let k = 0; k < 4; k++) buf[idx + k] = v[k]; }
function __ibxI32x4Lane(v, k) { return v[k] | 0; }
function __ibxI32x4AddWrap(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = (a[k] + b[k]) | 0; return r; }
function __ibxI32x4SubWrap(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = (a[k] - b[k]) | 0; return r; }
function __ibxI32x4MulWrap(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = Math.imul(a[k], b[k]); return r; }
function __ibxI32x4NegWrap(a) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = (-a[k]) | 0; return r; }
function __ibxI32x4And(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] & b[k]; return r; }
function __ibxI32x4Or(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] | b[k]; return r; }
function __ibxI32x4Xor(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] ^ b[k]; return r; }
function __ibxI32x4Min(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] < b[k] ? a[k] : b[k]; return r; }
function __ibxI32x4Max(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] > b[k] ? a[k] : b[k]; return r; }
function __ibxI32x4Eq(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] === b[k] ? -1 : 0; return r; }
function __ibxI32x4Lt(a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = a[k] < b[k] ? -1 : 0; return r; }
function __ibxI32x4Select(m, a, b) { const r = new Int32Array(4); for (let k = 0; k < 4; k++) r[k] = (m[k] & a[k]) | (~m[k] & b[k]); return r; }
function __ibxU8x16Splat(x) { const r = new Uint8Array(16); r.fill(x & 255); return r; }
function __ibxU8x16Load(buf, idx) { if (idx < 0 || idx + 16 > buf.length) __ibxTrap("simd load out of bounds"); const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = buf[idx + k]; return r; }
function __ibxU8x16Store(buf, idx, v) { if (idx < 0 || idx + 16 > buf.length) __ibxTrap("simd store out of bounds"); for (let k = 0; k < 16; k++) buf[idx + k] = v[k]; }
function __ibxU8x16Lane(v, k) { return v[k] | 0; }
function __ibxU8x16AddWrap(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = (a[k] + b[k]) & 255; return r; }
function __ibxU8x16SubWrap(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = (a[k] - b[k]) & 255; return r; }
function __ibxU8x16And(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] & b[k]; return r; }
function __ibxU8x16Or(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] | b[k]; return r; }
function __ibxU8x16Xor(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] ^ b[k]; return r; }
function __ibxU8x16Eq(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] === b[k] ? 255 : 0; return r; }
function __ibxU8x16Lt(a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = a[k] < b[k] ? 255 : 0; return r; }
function __ibxU8x16Select(m, a, b) { const r = new Uint8Array(16); for (let k = 0; k < 16; k++) r[k] = ((m[k] & a[k]) | ((~m[k]) & b[k])) & 255; return r; }
function __ibxU8x16Bitmask(v) { let m = 0; for (let k = 0; k < 16; k++) m |= ((v[k] >>> 7) & 1) << k; return m >>> 0; }
"#;
