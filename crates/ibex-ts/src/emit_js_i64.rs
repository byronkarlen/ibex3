//! Conditional Plain JS helpers & expression emitters for 64-bit integers (`i64`, `u64`)
//! and canonical IEEE-754 float bit-reinterpretation (`LLP 0020.016`).

use std::fmt::Write as _;

use crate::emit_js::JsEmitter;
use crate::ir::{Bit64UnOp, CastMode, Expr, FloatBitsOp, Wrap64Op};
use crate::types::Ty;

#[derive(Default)]
pub(crate) struct UsedI64Helpers {
    pub i64_check: bool,
    pub u64_check: bool,
    pub checked_i64_div: bool,
    pub checked_i64_mod: bool,
    pub checked_u64_div: bool,
    pub checked_u64_mod: bool,
    pub i32_check_bi: bool,
    pub u32_check_bi: bool,
    pub i53_check_bi: bool,
    pub i64_from_f64: bool,
    pub u64_from_f64: bool,
    pub u64_from_num: bool,
    pub narrow_i64: bool,
    pub narrow_u64: bool,
    pub u64_rotl: bool,
    pub u64_rotr: bool,
    pub clz64: bool,
    pub ctz64: bool,
    pub popcnt64: bool,
    pub bin_read_i64: bool,
    pub bin_read_u64: bool,
    pub bin_read_i64_be: bool,
    pub bin_read_u64_be: bool,
    pub bin_write_64: bool,
    pub bin_write_64_be: bool,
    pub f32_to_bits: bool,
    pub f32_from_bits: bool,
    pub f64_to_bits: bool,
    pub f64_from_bits: bool,
    pub f64_hi: bool,
    pub f64_lo: bool,
    pub f64_from_words: bool,
}

impl UsedI64Helpers {
    pub(crate) fn needs_float_conv(&self) -> bool {
        self.f32_to_bits
            || self.f32_from_bits
            || self.f64_to_bits
            || self.f64_from_bits
            || self.f64_hi
            || self.f64_lo
            || self.f64_from_words
    }

    pub(crate) fn needs_trap(&self) -> bool {
        self.i64_check
            || self.u64_check
            || self.checked_i64_div
            || self.checked_i64_mod
            || self.checked_u64_div
            || self.checked_u64_mod
            || self.i32_check_bi
            || self.u32_check_bi
            || self.i53_check_bi
            || self.i64_from_f64
            || self.u64_from_f64
            || self.u64_from_num
            || self.narrow_i64
            || self.narrow_u64
            || self.bin_read_i64
            || self.bin_read_u64
            || self.bin_read_i64_be
            || self.bin_read_u64_be
            || self.bin_write_64
            || self.bin_write_64_be
    }
}

pub(crate) fn emit_js_i64_helpers(u: &UsedI64Helpers, out: &mut String) {
    if u.i64_check {
        out.push_str("function __ibxI64Check(x) { if (x < -9223372036854775808n || x > 9223372036854775807n) __ibxTrap(\"i64 overflow\"); return x; }\n");
    }
    if u.u64_check {
        out.push_str("function __ibxU64Check(x) { if (x < 0n || x > 18446744073709551615n) __ibxTrap(\"u64 overflow\"); return x; }\n");
    }
    if u.checked_i64_div {
        out.push_str("function __ibxCheckedI64Div(a, b) { if (b === 0n) __ibxTrap(\"division by zero\"); if (a === -9223372036854775808n && b === -1n) __ibxTrap(\"signed division overflow\"); return a / b; }\n");
    }
    if u.checked_i64_mod {
        out.push_str("function __ibxCheckedI64Mod(a, b) { if (b === 0n) __ibxTrap(\"modulo by zero\"); if (a === -9223372036854775808n && b === -1n) __ibxTrap(\"signed modulo overflow\"); return a % b; }\n");
    }
    if u.checked_u64_div {
        out.push_str("function __ibxCheckedU64Div(a, b) { if (b === 0n) __ibxTrap(\"division by zero\"); return a / b; }\n");
    }
    if u.checked_u64_mod {
        out.push_str("function __ibxCheckedU64Mod(a, b) { if (b === 0n) __ibxTrap(\"modulo by zero\"); return a % b; }\n");
    }
    if u.i32_check_bi {
        out.push_str("function __ibxI32CheckBi(x) { if (x < -2147483648n || x > 2147483647n) __ibxTrap(\"i32 overflow\"); return Number(x) | 0; }\n");
    }
    if u.u32_check_bi {
        out.push_str("function __ibxU32CheckBi(x) { if (x < 0n || x > 4294967295n) __ibxTrap(\"u32 overflow\"); return Number(x) >>> 0; }\n");
    }
    if u.i53_check_bi {
        out.push_str("function __ibxI53CheckBi(x) { if (x < -9007199254740991n || x > 9007199254740991n) __ibxTrap(\"i53 overflow\"); return Number(x); }\n");
    }
    if u.i64_from_f64 {
        out.push_str("function __ibxI64FromF64(x) { if (!Number.isFinite(x)) __ibxTrap(\"i64 overflow\"); const t = Math.trunc(x); if (t < -9223372036854775808.0 || t >= 9223372036854775808.0) __ibxTrap(\"i64 overflow\"); return BigInt(t); }\n");
    }
    if u.u64_from_f64 {
        out.push_str("function __ibxU64FromF64(x) { if (!Number.isFinite(x)) __ibxTrap(\"u64 overflow\"); const t = Math.trunc(x); if (t < 0.0 || t >= 18446744073709551616.0) __ibxTrap(\"u64 overflow\"); return BigInt(t); }\n");
    }
    if u.u64_from_num {
        out.push_str("function __ibxU64FromNum(x) { if (x < 0) __ibxTrap(\"u64 overflow\"); return BigInt(x); }\n");
    }
    if u.narrow_i64 {
        out.push_str("function __ibxNarrowI64(x) { if (x < -9223372036854775808n || x > 9223372036854775807n) __ibxTrap(\"contract integer overflow\"); return x; }\n");
    }
    if u.narrow_u64 {
        out.push_str("function __ibxNarrowU64(x) { if (x < 0n || x > 18446744073709551615n) __ibxTrap(\"contract integer overflow\"); return x; }\n");
    }
    if u.u64_rotl {
        out.push_str("function __ibxU64Rotl(x, s) { const n = BigInt(s & 63); return n === 0n ? x : BigInt.asUintN(64, (x << n) | (x >> (64n - n))); }\n");
    }
    if u.u64_rotr {
        out.push_str("function __ibxU64Rotr(x, s) { const n = BigInt(s & 63); return n === 0n ? x : BigInt.asUintN(64, (x >> n) | (x << (64n - n))); }\n");
    }
    if u.clz64 {
        out.push_str("function __ibxClz64(x) { const hi = Number((x >> 32n) & 4294967295n) >>> 0; if (hi !== 0) return Math.clz32(hi); const lo = Number(x & 4294967295n) >>> 0; return (32 + Math.clz32(lo)) | 0; }\n");
    }
    if u.ctz64 {
        out.push_str("function __ibxCtz64(x) { if (x === 0n) return 64; const lo = Number(x & 4294967295n) >>> 0; if (lo !== 0) return (31 - Math.clz32((lo & -lo) >>> 0)) | 0; const hi = Number((x >> 32n) & 4294967295n) >>> 0; return (63 - Math.clz32((hi & -hi) >>> 0)) | 0; }\n");
    }
    if u.popcnt64 {
        out.push_str("function __ibxPopcnt64(x) { let lo = Number(x & 4294967295n) >>> 0, hi = Number((x >> 32n) & 4294967295n) >>> 0; lo -= (lo >>> 1) & 1431655765; lo = (lo & 858993459) + ((lo >>> 2) & 858993459); lo = Math.imul((lo + (lo >>> 4)) & 252645135, 16843009) >>> 24; hi -= (hi >>> 1) & 1431655765; hi = (hi & 858993459) + ((hi >>> 2) & 858993459); hi = Math.imul((hi + (hi >>> 4)) & 252645135, 16843009) >>> 24; return (lo + hi) | 0; }\n");
    }
    if u.bin_read_u64 {
        out.push_str("function __ibxReadU64LE(b, o) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary read out of bounds\"); const lo = (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0; const hi = (b[o + 4] | (b[o + 5] << 8) | (b[o + 6] << 16) | (b[o + 7] << 24)) >>> 0; return (BigInt(hi) << 32n) | BigInt(lo); }\n");
    }
    if u.bin_read_i64 {
        out.push_str("function __ibxReadI64LE(b, o) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary read out of bounds\"); const lo = (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0; const hi = (b[o + 4] | (b[o + 5] << 8) | (b[o + 6] << 16) | (b[o + 7] << 24)) >>> 0; return BigInt.asIntN(64, (BigInt(hi) << 32n) | BigInt(lo)); }\n");
    }
    if u.bin_read_u64_be {
        out.push_str("function __ibxReadU64BE(b, o) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary read out of bounds\"); const hi = ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0; const lo = ((b[o + 4] << 24) | (b[o + 5] << 16) | (b[o + 6] << 8) | b[o + 7]) >>> 0; return (BigInt(hi) << 32n) | BigInt(lo); }\n");
    }
    if u.bin_read_i64_be {
        out.push_str("function __ibxReadI64BE(b, o) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary read out of bounds\"); const hi = ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0; const lo = ((b[o + 4] << 24) | (b[o + 5] << 16) | (b[o + 6] << 8) | b[o + 7]) >>> 0; return BigInt.asIntN(64, (BigInt(hi) << 32n) | BigInt(lo)); }\n");
    }
    if u.bin_write_64 {
        out.push_str("function __ibxWrite64LE(b, o, v) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary write out of bounds\"); const lo = Number(v & 4294967295n) >>> 0, hi = Number((v >> 32n) & 4294967295n) >>> 0; b[o] = lo & 255; b[o + 1] = (lo >>> 8) & 255; b[o + 2] = (lo >>> 16) & 255; b[o + 3] = (lo >>> 24) & 255; b[o + 4] = hi & 255; b[o + 5] = (hi >>> 8) & 255; b[o + 6] = (hi >>> 16) & 255; b[o + 7] = (hi >>> 24) & 255; }\n");
    }
    if u.bin_write_64_be {
        out.push_str("function __ibxWrite64BE(b, o, v) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary write out of bounds\"); const lo = Number(v & 4294967295n) >>> 0, hi = Number((v >> 32n) & 4294967295n) >>> 0; b[o] = (hi >>> 24) & 255; b[o + 1] = (hi >>> 16) & 255; b[o + 2] = (hi >>> 8) & 255; b[o + 3] = hi & 255; b[o + 4] = (lo >>> 24) & 255; b[o + 5] = (lo >>> 16) & 255; b[o + 6] = (lo >>> 8) & 255; b[o + 7] = lo & 255; }\n");
    }
    if u.f32_to_bits {
        out.push_str("function __ibxF32ToBits(x) { if (Number.isNaN(x)) return 2143289344; __ibxConvDv.setFloat32(0, x, true); return __ibxConvDv.getUint32(0, true); }\n");
    }
    if u.f32_from_bits {
        out.push_str("function __ibxF32FromBits(b) { __ibxConvDv.setUint32(0, b >>> 0, true); const v = __ibxConvDv.getFloat32(0, true); return Number.isNaN(v) ? NaN : v; }\n");
    }
    if u.f64_to_bits {
        out.push_str("function __ibxF64ToBits(x) { if (Number.isNaN(x)) return 9221120237041090560n; __ibxConvDv.setFloat64(0, x, true); return (BigInt(__ibxConvDv.getUint32(4, true)) << 32n) | BigInt(__ibxConvDv.getUint32(0, true)); }\n");
    }
    if u.f64_from_bits {
        out.push_str("function __ibxF64FromBits(b) { __ibxConvDv.setUint32(0, Number(b & 4294967295n) >>> 0, true); __ibxConvDv.setUint32(4, Number((b >> 32n) & 4294967295n) >>> 0, true); const v = __ibxConvDv.getFloat64(0, true); return Number.isNaN(v) ? NaN : v; }\n");
    }
    if u.f64_hi {
        out.push_str("function __ibxF64Hi(x) { if (Number.isNaN(x)) return 2146959360; __ibxConvDv.setFloat64(0, x, true); return __ibxConvDv.getUint32(4, true); }\n");
    }
    if u.f64_lo {
        out.push_str("function __ibxF64Lo(x) { if (Number.isNaN(x)) return 0; __ibxConvDv.setFloat64(0, x, true); return __ibxConvDv.getUint32(0, true); }\n");
    }
    if u.f64_from_words {
        out.push_str("function __ibxF64FromWords(hi, lo) { __ibxConvDv.setUint32(0, lo >>> 0, true); __ibxConvDv.setUint32(4, hi >>> 0, true); const v = __ibxConvDv.getFloat64(0, true); return Number.isNaN(v) ? NaN : v; }\n");
    }
}

impl<'a> JsEmitter<'a> {
    pub(crate) fn emit_wrap64_bin_js(&mut self, ty: Ty, op: Wrap64Op, left: &Expr, right: &Expr) {
        let is_u64 = ty == Ty::U64;
        let as_fn = if is_u64 { "BigInt.asUintN" } else { "BigInt.asIntN" };
        match op {
            Wrap64Op::Add | Wrap64Op::Sub | Wrap64Op::Mul => {
                let sym = match op {
                    Wrap64Op::Add => "+",
                    Wrap64Op::Sub => "-",
                    _ => "*",
                };
                let _ = write!(self.out, "{as_fn}(64, (");
                self.emit_expr_num(left);
                let _ = write!(self.out, " {sym} ");
                self.emit_expr_num(right);
                self.out.push_str("))");
            }
            Wrap64Op::Shl => {
                let _ = write!(self.out, "{as_fn}(64, (");
                self.emit_expr_num(left);
                self.out.push_str(" << BigInt((");
                self.emit_expr_num(right);
                self.out.push_str(") & 63)))");
            }
            Wrap64Op::Shr => {
                self.out.push('(');
                self.emit_expr_num(left);
                self.out.push_str(" >> BigInt((");
                self.emit_expr_num(right);
                self.out.push_str(") & 63))");
            }
            Wrap64Op::Rotl => {
                self.used.i64.u64_rotl = true;
                self.out.push_str("__ibxU64Rotl(");
                self.emit_expr_num(left);
                self.out.push_str(", ");
                self.emit_expr_num(right);
                self.out.push(')');
            }
            Wrap64Op::Rotr => {
                self.used.i64.u64_rotr = true;
                self.out.push_str("__ibxU64Rotr(");
                self.emit_expr_num(left);
                self.out.push_str(", ");
                self.emit_expr_num(right);
                self.out.push(')');
            }
        }
    }

    pub(crate) fn emit_bit64_un_js(&mut self, ty: Ty, op: Bit64UnOp, arg: &Expr) {
        match op {
            Bit64UnOp::Not => {
                if ty == Ty::U64 {
                    self.out.push('(');
                    self.emit_expr_num(arg);
                    self.out.push_str(" ^ 18446744073709551615n)");
                } else {
                    self.out.push_str("(~");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
            }
            Bit64UnOp::Clz => {
                self.used.i64.clz64 = true;
                self.out.push_str("__ibxClz64(");
                self.emit_expr_num(arg);
                self.out.push(')');
            }
            Bit64UnOp::Ctz => {
                self.used.i64.ctz64 = true;
                self.out.push_str("__ibxCtz64(");
                self.emit_expr_num(arg);
                self.out.push(')');
            }
            Bit64UnOp::Popcnt => {
                self.used.i64.popcnt64 = true;
                self.out.push_str("__ibxPopcnt64(");
                self.emit_expr_num(arg);
                self.out.push(')');
            }
        }
    }

    pub(crate) fn emit_float_bits_js(&mut self, op: FloatBitsOp, args: &[Expr]) {
        let helper = match op {
            FloatBitsOp::F32ToBits => {
                self.used.i64.f32_to_bits = true;
                "__ibxF32ToBits"
            }
            FloatBitsOp::F32FromBits => {
                self.used.i64.f32_from_bits = true;
                "__ibxF32FromBits"
            }
            FloatBitsOp::F64ToBits => {
                self.used.i64.f64_to_bits = true;
                "__ibxF64ToBits"
            }
            FloatBitsOp::F64FromBits => {
                self.used.i64.f64_from_bits = true;
                "__ibxF64FromBits"
            }
            FloatBitsOp::F64Hi => {
                self.used.i64.f64_hi = true;
                "__ibxF64Hi"
            }
            FloatBitsOp::F64Lo => {
                self.used.i64.f64_lo = true;
                "__ibxF64Lo"
            }
            FloatBitsOp::F64FromWords => {
                self.used.i64.f64_from_words = true;
                "__ibxF64FromWords"
            }
        };
        let _ = write!(self.out, "{helper}(");
        for (i, a) in args.iter().enumerate() {
            if i > 0 {
                self.out.push_str(", ");
            }
            self.emit_expr_num(a);
        }
        self.out.push(')');
    }

    /// Emit any cast involving `Ty::I64` or `Ty::U64` on either side (`LLP 0020.016 §2(7)`).
    /// Always converts across JS `number` <-> `BigInt` boundaries even when `unchecked == true`!
    pub(crate) fn emit_i64_cast_js(&mut self, to: Ty, arg: &Expr, mode: CastMode) {
        if let CastMode::Checked { unchecked } = mode {
            if to == arg.ty {
                self.emit_expr_num(arg);
                return;
            }
            if unchecked && self.allow_unchecked() {
                match (to, arg.ty) {
                    (Ty::I32 | Ty::U32 | Ty::I53 | Ty::F64, Ty::I64 | Ty::U64) => {
                        self.out.push_str("Number(");
                        self.emit_expr_num(arg);
                        self.out.push(')');
                        return;
                    }
                    (Ty::I64 | Ty::U64, Ty::I32 | Ty::U32 | Ty::I53) => {
                        self.out.push_str("BigInt(");
                        self.emit_expr_num(arg);
                        self.out.push(')');
                        return;
                    }
                    (Ty::I64, Ty::U64) | (Ty::U64, Ty::I64) => {
                        self.emit_expr_num(arg);
                        return;
                    }
                    _ => {}
                }
            }
            match (to, arg.ty) {
                (Ty::I32, Ty::I64 | Ty::U64) => {
                    self.used.i64.i32_check_bi = true;
                    self.out.push_str("__ibxI32CheckBi(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::U32, Ty::I64 | Ty::U64) => {
                    self.used.i64.u32_check_bi = true;
                    self.out.push_str("__ibxU32CheckBi(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::I53, Ty::I64 | Ty::U64) => {
                    self.used.i64.i53_check_bi = true;
                    self.out.push_str("__ibxI53CheckBi(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::F64, Ty::I64 | Ty::U64) => {
                    self.out.push_str("Number(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::I64, Ty::I32 | Ty::U32 | Ty::I53) => {
                    self.out.push_str("BigInt(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::I64, Ty::Bool) | (Ty::U64, Ty::Bool) => {
                    self.out.push('(');
                    self.emit_expr(arg);
                    self.out.push_str(" ? 1n : 0n)");
                }
                (Ty::I64, Ty::U64) => {
                    self.used.i64.i64_check = true;
                    self.out.push_str("__ibxI64Check(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::I64, Ty::F64) => {
                    self.used.i64.i64_from_f64 = true;
                    self.out.push_str("__ibxI64FromF64(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::U64, Ty::U32) => {
                    self.out.push_str("BigInt(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::U64, Ty::I32 | Ty::I53) => {
                    self.used.i64.u64_from_num = true;
                    self.out.push_str("__ibxU64FromNum(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::U64, Ty::I64) => {
                    self.used.i64.u64_check = true;
                    self.out.push_str("__ibxU64Check(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                (Ty::U64, Ty::F64) => {
                    self.used.i64.u64_from_f64 = true;
                    self.out.push_str("__ibxU64FromF64(");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                _ => self.emit_expr_num(arg),
            }
        } else {
            match (to, arg.ty) {
                (Ty::I32, Ty::I64 | Ty::U64) => {
                    self.out.push_str("(Number(BigInt.asIntN(32, ");
                    self.emit_expr(arg);
                    self.out.push_str(")) | 0)");
                }
                (Ty::U32, Ty::I64 | Ty::U64) => {
                    self.out.push_str("(Number(BigInt.asUintN(32, ");
                    self.emit_expr(arg);
                    self.out.push_str(")) >>> 0)");
                }
                (Ty::F64, Ty::I64 | Ty::U64) => {
                    self.out.push_str("Number(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::I64, Ty::I64) | (Ty::U64, Ty::U64) => self.emit_expr(arg),
                (Ty::I64, Ty::U64) => {
                    self.out.push_str("BigInt.asIntN(64, ");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::U64, Ty::I64) => {
                    self.out.push_str("BigInt.asUintN(64, ");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::I64, Ty::I32 | Ty::U32 | Ty::I53) | (Ty::U64, Ty::U32) => {
                    self.out.push_str("BigInt(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::U64, Ty::I32 | Ty::I53) => {
                    self.out.push_str("BigInt.asUintN(64, BigInt(");
                    self.emit_expr(arg);
                    self.out.push_str("))");
                }
                (Ty::I64 | Ty::U64, Ty::Bool) => {
                    self.out.push('(');
                    self.emit_expr(arg);
                    self.out.push_str(" ? 1n : 0n)");
                }
                _ => self.emit_expr(arg),
            }
        }
    }
}
