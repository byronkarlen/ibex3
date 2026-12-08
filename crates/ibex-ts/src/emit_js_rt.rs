//! Conditional zero-runtime Plain JS helper emitters (`emit_js_rt.rs`, split from `emit_js.rs`).
//!
//! Only helpers actually referenced by a module are emitted (pay-for-what-you-use Brotli budget).
//!
//! @ref LLP 0020#summary — zero-runtime plain browser JS helpers

use std::fmt::Write as _;

use crate::emit_js::{JsEmitter, js_local_name};
use crate::emit_js_i64::{UsedI64Helpers, emit_js_i64_helpers};
use crate::ir::{
    BinOp, BinaryKind, CertReq, ConstTableData, ContractKind, ContractMode, Expr, ExprKind,
    Function, LocalId, Module, Stmt, StrOp,
};
use crate::types::{FnId, SymId, Ty};

#[derive(Default)]
pub(crate) struct UsedHelpers {
    pub i32_check: bool,
    pub u32_check: bool,
    pub checked_idiv: bool,
    pub checked_udiv: bool,
    pub checked_imod: bool,
    pub checked_umod: bool,
    pub checked_i53_div: bool,
    pub checked_i53_mod: bool,
    pub i53_check: bool,
    pub ranged_check: bool,
    pub checked_brand: bool,
    pub clamp: bool,
    pub clamp_unchecked: bool,
    pub va_pop: bool,
    pub narrow_i53: bool,
    pub narrow_i32: bool,
    pub narrow_u32: bool,
    pub f64_total_cmp: bool,
    pub canon_f64: bool,
    pub open_slab: bool,
    pub slab_str: bool,
    pub slab_idx: bool,
    pub trap: bool,
    pub check_disjoint: bool,
    pub subarray: bool,
    pub str_slice: bool,
    pub str_eq: bool,
    pub str_starts_with: bool,
    pub str_contains: bool,
    pub str_contains_fold: bool,
    pub str_compare: bool,
    pub str_hash32: bool,
    pub bin_read_u16: bool,
    pub bin_read_i16: bool,
    pub bin_read_i32: bool,
    pub bin_read_u32: bool,
    pub bin_read_f32: bool,
    pub bin_read_f64: bool,
    pub bin_write_u16: bool,
    pub bin_write_i16: bool,
    pub bin_write_i32: bool,
    pub bin_write_u32: bool,
    pub bin_write_f32: bool,
    pub bin_write_f64: bool,
    pub bin_read_u16_be: bool,
    pub bin_read_i16_be: bool,
    pub bin_read_i32_be: bool,
    pub bin_read_u32_be: bool,
    pub bin_read_f32_be: bool,
    pub fmt_write_bytes: bool,
    pub fmt_write_i32_dec: bool,
    pub fmt_write_u32_dec: bool,
    pub fmt_write_f64_dec: bool,
    pub fmt_write_json_str: bool,
    pub parse_f64: bool,
    pub simd: bool,
    pub bin_read_f64_be: bool,
    pub bin_write_u16_be: bool,
    pub bin_write_i16_be: bool,
    pub bin_write_i32_be: bool,
    pub bin_write_u32_be: bool,
    pub bin_write_f32_be: bool,
    pub bin_write_f64_be: bool,
    pub i64: UsedI64Helpers,
}

impl UsedHelpers {
    fn needs_float_conv(&self) -> bool {
        self.bin_read_f32
            || self.bin_read_f64
            || self.bin_write_f32
            || self.bin_write_f64
            || self.bin_read_f32_be
            || self.bin_read_f64_be
            || self.bin_write_f32_be
            || self.bin_write_f64_be
            || self.f64_total_cmp
            || self.i64.needs_float_conv()
    }

    fn needs_trap(&self) -> bool {
        self.trap
            || self.i32_check
            || self.u32_check
            || self.checked_idiv
            || self.checked_udiv
            || self.checked_imod
            || self.checked_umod
            || self.checked_i53_div
            || self.checked_i53_mod
            || self.i53_check
            || self.ranged_check
            || self.checked_brand
            || self.clamp
            || self.va_pop
            || self.narrow_i53
            || self.narrow_i32
            || self.narrow_u32
            || self.check_disjoint
            || self.subarray
            || self.open_slab
            || self.slab_str
            || self.slab_idx
            || self.str_slice
            || self.str_eq
            || self.str_starts_with
            || self.str_contains
            || self.str_contains_fold
            || self.str_compare
            || self.str_hash32
            || self.bin_read_u16
            || self.bin_read_i16
            || self.bin_read_i32
            || self.bin_read_u32
            || self.bin_read_f32
            || self.bin_read_f64
            || self.bin_write_u16
            || self.bin_write_i16
            || self.bin_write_i32
            || self.bin_write_u32
            || self.bin_write_f32
            || self.bin_write_f64
            || self.bin_read_u16_be
            || self.bin_read_i16_be
            || self.bin_read_i32_be
            || self.bin_read_u32_be
            || self.bin_read_f32_be
            || self.bin_read_f64_be
            || self.bin_write_u16_be
            || self.bin_write_i16_be
            || self.bin_write_i32_be
            || self.bin_write_u32_be
            || self.bin_write_f32_be
            || self.bin_write_f64_be
            || self.i64.needs_trap()
    }
}

pub(crate) fn emit_js_helpers(u: &UsedHelpers, byte_lits: &[Vec<u8>], out: &mut String) {
    if u.needs_trap() {
        out.push_str("function __ibxTrap(m) { throw new RangeError(\"ibex-ts trap: \" + m); }\n");
    }
    if u.canon_f64 {
        out.push_str("const __ibxQNaN64 = new Float64Array(new Uint32Array([0, 0x7ff80000]).buffer)[0];\nfunction __ibxCanonF64(x) { return x !== x ? __ibxQNaN64 : x; }\n");
    }
    if u.check_disjoint {
        out.push_str(
            "function __ibxCheckDisjoint(a, b) { const ab = a instanceof ArrayBuffer ? a : (a._buf || a.buffer), bb = b instanceof ArrayBuffer ? b : (b._buf || b.buffer); if (!ab || ab !== bb) return; const as = a instanceof ArrayBuffer ? 0 : (a._buf ? a._start : a.byteOffset), ae = a instanceof ArrayBuffer ? a.byteLength : (a._buf ? a._end : as + a.byteLength), bs = b instanceof ArrayBuffer ? 0 : (b._buf ? b._start : b.byteOffset), be = b instanceof ArrayBuffer ? b.byteLength : (b._buf ? b._end : bs + b.byteLength); if (as === ae || bs === be) return; if (as < be && bs < ae) __ibxTrap(\"aliased mutable buffer\"); }\n",
        );
    }
    if u.i32_check {
        out.push_str("function __ibxI32Check(x) { if (!Number.isFinite(x)) __ibxTrap(\"i32 overflow\"); const t = Math.trunc(x); if (t < -2147483648 || t > 2147483647) __ibxTrap(\"i32 overflow\"); return t | 0; }\n");
    }
    if u.u32_check {
        out.push_str("function __ibxU32Check(x) { if (!Number.isFinite(x)) __ibxTrap(\"u32 overflow\"); const t = Math.trunc(x); if (t < 0 || t > 4294967295) __ibxTrap(\"u32 overflow\"); return t >>> 0; }\n");
    }
    if u.checked_idiv {
        out.push_str("function __ibxCheckedIdiv(a, b) { if (b === 0) __ibxTrap(\"division by zero\"); if (a === -2147483648 && b === -1) __ibxTrap(\"signed division overflow\"); return (a / b) | 0; }\n");
    }
    if u.checked_udiv {
        out.push_str("function __ibxCheckedUdiv(a, b) { if (b === 0) __ibxTrap(\"division by zero\"); return (a / b) >>> 0; }\n");
    }
    if u.checked_imod {
        out.push_str("function __ibxCheckedImod(a, b) { if (b === 0) __ibxTrap(\"modulo by zero\"); if (a === -2147483648 && b === -1) __ibxTrap(\"signed modulo overflow\"); return (a % b) | 0; }\n");
    }
    if u.checked_umod {
        out.push_str("function __ibxCheckedUmod(a, b) { if (b === 0) __ibxTrap(\"modulo by zero\"); return (a % b) >>> 0; }\n");
    }
    if u.checked_i53_div {
        out.push_str("function __ibxCheckedI53Div(a, b) { if (b === 0) __ibxTrap(\"division by zero\"); const q = (a - (a % b)) / b; return q === 0 ? 0 : q; }\n");
    }
    if u.checked_i53_mod {
        out.push_str("function __ibxCheckedI53Mod(a, b) { if (b === 0) __ibxTrap(\"modulo by zero\"); const r = a % b; return r === 0 ? 0 : r; }\n");
    }
    if u.i53_check {
        out.push_str("function __ibxI53Check(x) { if (!Number.isFinite(x)) __ibxTrap(\"i53 overflow\"); const t = Math.trunc(x); if (t < -9007199254740991 || t > 9007199254740991) __ibxTrap(\"i53 overflow\"); return t === 0 ? 0 : t; }\n");
    }
    if u.ranged_check {
        out.push_str("function __ibxRangedCheck(v, lo, hi) { if (v < lo || v > hi) __ibxTrap(\"ranged slab field out of bounds\"); return v; }\n");
    }
    if u.checked_brand {
        out.push_str("function __ibxCheckedBrand(v, lo, hi) { if (v < lo || v > hi) __ibxTrap(\"ranged brand out of bounds\"); return v; }\n");
    }
    if u.clamp {
        out.push_str("function __ibxClamp(v, lo, hi) { if (!(lo <= hi)) __ibxTrap(\"clamp: invalid bounds\"); return v < lo ? lo : (v > hi ? hi : v); }\n");
    }
    if u.clamp_unchecked {
        out.push_str("function __ibxClampU(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }\n");
    }
    if u.va_pop {
        out.push_str("function __ibxVaPop(a) { if (a.length === 0) __ibxTrap(\"ValueArray pop on empty\"); return a.pop(); }\n");
    }
    if u.narrow_i53 {
        out.push_str("function __ibxNarrowI53(x) { if (x < -9007199254740991n || x > 9007199254740991n) __ibxTrap(\"contract integer overflow\"); return Number(x); }\n");
    }
    if u.narrow_i32 {
        out.push_str("function __ibxNarrowI32(x) { if (x < -2147483648n || x > 2147483647n) __ibxTrap(\"contract integer overflow\"); return Number(x) | 0; }\n");
    }
    if u.narrow_u32 {
        out.push_str("function __ibxNarrowU32(x) { if (x < 0n || x > 4294967295n) __ibxTrap(\"contract integer overflow\"); return Number(x) >>> 0; }\n");
    }
    if u.f64_total_cmp {
        out.push_str("function __ibxF64TotalCmp(a, b) { const na = Number.isNaN(a), nb = Number.isNaN(b); if (na && nb) return 0; if (na) return 1; if (nb) return -1; if (a < b) return -1; if (a > b) return 1; if (a === 0 && b === 0) { const sa = Object.is(a, -0), sb = Object.is(b, -0); return sa === sb ? 0 : (sa ? -1 : 1); } return 0; }\n");
    }
    if u.slab_idx {
        out.push_str("function __ibxSlabIdx(len, i) { if (!(i >= 0 && i < len)) __ibxTrap(\"slab index out of bounds\"); return i; }\n");
    }
    if u.open_slab {
        out.push_str(
            r#"function __ibxOpenSlab(buf, expectedStride) {
  const bytes = buf instanceof Uint8Array ? buf : new Uint8Array(buf);
  if (bytes.byteLength < 64) __ibxTrap("slab too short");
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (bytes[0] !== 73 || bytes[1] !== 66 || bytes[2] !== 83 || bytes[3] !== 76) __ibxTrap("bad slab magic");
  if (dv.getUint32(4, true) !== 1) __ibxTrap("bad slab version");
  const rowCount = dv.getUint32(24, true);
  const stride = dv.getUint32(28, true);
  const flags = dv.getUint32(32, true);
  if ((flags & 2) !== 0 && (flags & 1) === 0) __ibxTrap("slab uses UTF-16 string offsets without ASCII_ONLY");
  if (stride !== expectedStride || (stride & 7) !== 0) __ibxTrap("slab stride mismatch");
  const dirOff = dv.getUint32(36, true);
  const rowsOff = dv.getUint32(40, true);
  const poolOff = dv.getUint32(44, true);
  const poolLen = dv.getUint32(48, true);
  if ((dirOff & 7) !== 0 || (rowsOff & 7) !== 0 || (poolOff & 7) !== 0) __ibxTrap("slab alignment");
  const totalBytes = dv.getUint32(56, true) + dv.getUint32(60, true) * 4294967296;
  if (bytes.byteLength < totalBytes) __ibxTrap("slab truncated");
  const rowsBytes = rowCount * stride;
  if (dirOff < 64 || dirOff + rowCount * 24 > rowsOff || rowsOff + rowsBytes > poolOff || poolOff + poolLen > bytes.byteLength) __ibxTrap("slab bounds");
  let vb = bytes.buffer, vo = bytes.byteOffset;
  if ((vo & 7) !== 0) { const cp = new Uint8Array(bytes.byteLength); cp.set(bytes); vb = cp.buffer; vo = 0; }
  const base = vo + rowsOff;
  return {
    length: rowCount,
    stride,
    _buf: bytes.buffer,
    _start: bytes.byteOffset,
    _end: bytes.byteOffset + bytes.byteLength,
    _f64: new Float64Array(vb, base, rowsBytes >>> 3),
    _i32: new Int32Array(vb, base, rowsBytes >>> 2),
    _u32: new Uint32Array(vb, base, rowsBytes >>> 2),
    _dir: new Uint32Array(vb, vo + dirOff, rowCount * 6),
    _pool: new Uint8Array(vb, vo + poolOff, poolLen),
  };
}
"#,
        );
    }
    if u.slab_str {
        out.push_str(
            "function __ibxSlabStr(u32, pool, idx) { const o = u32[idx], l = u32[idx + 1]; if (!(o + l <= pool.length)) __ibxTrap(\"slab string out of bounds\"); return pool.subarray(o, o + l); }\n",
        );
    }
    if u.subarray {
        out.push_str(
            "function __ibxSubarray(b, s, e) { if (s < 0 || e < s || e > b.length) __ibxTrap(\"slice out of bounds\"); return b.subarray(s, e); }\n",
        );
    }
    if u.str_slice {
        out.push_str(
            "function __ibxStrSlice(b, s, e) { if (s < 0 || e < s || e > b.length) __ibxTrap(\"slice out of bounds\"); return b.subarray(s, e); }\n",
        );
    }
    if u.str_eq || u.str_starts_with || u.str_contains || u.str_contains_fold || u.str_compare || u.str_hash32 {
        out.push_str("let __ibxT;\n");
    }
    if u.str_eq {
        out.push_str(
            "function __ibxStrEq(a, ao, al, b, bo, bl) { if (!(ao + al <= a.length) || !(bo + bl <= b.length)) __ibxTrap(\"slab string out of bounds\"); if (al !== bl) return false; for (let i = 0; i < al; i++) if (a[ao + i] !== b[bo + i]) return false; return true; }\n",
        );
    }
    if u.str_starts_with {
        out.push_str(
            "function __ibxStrStartsWith(s, so, sl, p, po, pl) { if (!(so + sl <= s.length) || !(po + pl <= p.length)) __ibxTrap(\"slab string out of bounds\"); if (sl < pl) return false; for (let i = 0; i < pl; i++) if (s[so + i] !== p[po + i]) return false; return true; }\n",
        );
    }
    if u.str_contains {
        out.push_str(
            "function __ibxStrContains(h, ho, hl, n, no, nl) { if (!(ho + hl <= h.length) || !(no + nl <= n.length)) __ibxTrap(\"slab string out of bounds\"); if (nl === 0) return true; if (nl > hl) return false; const lim = hl - nl, n0 = n[no]; for (let i = 0; i <= lim; i++) { if (h[ho + i] === n0) { let j = 1; while (j < nl && h[ho + i + j] === n[no + j]) j++; if (j === nl) return true; } } return false; }\n",
        );
    }
    if u.str_contains_fold {
        out.push_str(
            "function __ibxStrContainsFold(h, ho, hl, n, no, nl) { if (!(ho + hl <= h.length) || !(no + nl <= n.length)) __ibxTrap(\"slab string out of bounds\"); if (nl === 0) return true; if (nl > hl) return false; const lim = hl - nl; let n0 = n[no]; if (n0 >= 65 && n0 <= 90) n0 += 32; for (let i = 0; i <= lim; i++) { let hc = h[ho + i]; if (hc >= 65 && hc <= 90) hc += 32; if (hc === n0) { let j = 1; while (j < nl) { let a = h[ho + i + j], b = n[no + j]; if (a >= 65 && a <= 90) a += 32; if (b >= 65 && b <= 90) b += 32; if (a !== b) break; j++; } if (j === nl) return true; } } return false; }\n",
        );
    }
    if u.str_compare {
        out.push_str(
            "function __ibxStrCompare(a, ao, al, b, bo, bl) { if (!(ao + al <= a.length) || !(bo + bl <= b.length)) __ibxTrap(\"slab string out of bounds\"); const m = al < bl ? al : bl; for (let i = 0; i < m; i++) { const x = a[ao + i], y = b[bo + i]; if (x !== y) return x < y ? -1 : 1; } return al < bl ? -1 : (al > bl ? 1 : 0); }\n",
        );
    }
    if u.str_hash32 {
        out.push_str(
            "function __ibxStrHash32(s, so, sl) { if (!(so + sl <= s.length)) __ibxTrap(\"slab string out of bounds\"); let h = 2166136261 >>> 0; for (let i = 0; i < sl; i++) { h = Math.imul((h ^ s[so + i]) >>> 0, 16777619) >>> 0; } return h; }\n",
        );
    }
    if u.needs_float_conv() {
        out.push_str(
            "const __ibxConvU8 = new Uint8Array(8); const __ibxConvDv = new DataView(__ibxConvU8.buffer);\n",
        );
    }
    if u.bin_read_u16 {
        out.push_str(
            "function __ibxReadU16LE(b, o) { if (o < 0 || o + 2 > b.length) __ibxTrap(\"binary read out of bounds\"); return (b[o] | (b[o + 1] << 8)) >>> 0; }\n",
        );
    }
    if u.bin_read_i16 {
        out.push_str(
            "function __ibxReadI16LE(b, o) { if (o < 0 || o + 2 > b.length) __ibxTrap(\"binary read out of bounds\"); return ((b[o] | (b[o + 1] << 8)) << 16) >> 16; }\n",
        );
    }
    if u.bin_read_i32 {
        out.push_str(
            "function __ibxReadI32LE(b, o) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary read out of bounds\"); return (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) | 0; }\n",
        );
    }
    if u.bin_read_u32 {
        out.push_str(
            "function __ibxReadU32LE(b, o) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary read out of bounds\"); return (b[o] | (b[o + 1] << 8) | (b[o + 2] << 16) | (b[o + 3] << 24)) >>> 0; }\n",
        );
    }
    if u.bin_read_f32 {
        out.push_str(
            "function __ibxReadF32LE(b, o) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary read out of bounds\"); __ibxConvU8[0] = b[o]; __ibxConvU8[1] = b[o + 1]; __ibxConvU8[2] = b[o + 2]; __ibxConvU8[3] = b[o + 3]; return __ibxConvDv.getFloat32(0, true); }\n",
        );
    }
    if u.bin_read_f64 {
        out.push_str(
            "function __ibxReadF64LE(b, o) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary read out of bounds\"); __ibxConvU8[0] = b[o]; __ibxConvU8[1] = b[o + 1]; __ibxConvU8[2] = b[o + 2]; __ibxConvU8[3] = b[o + 3]; __ibxConvU8[4] = b[o + 4]; __ibxConvU8[5] = b[o + 5]; __ibxConvU8[6] = b[o + 6]; __ibxConvU8[7] = b[o + 7]; return __ibxConvDv.getFloat64(0, true); }\n",
        );
    }
    if u.bin_write_u16 || u.bin_write_i16 {
        out.push_str(
            "function __ibxWrite16LE(b, o, v) { if (o < 0 || o + 2 > b.length) __ibxTrap(\"binary write out of bounds\"); b[o] = v & 255; b[o + 1] = (v >>> 8) & 255; }\n",
        );
    }
    if u.bin_write_i32 || u.bin_write_u32 {
        out.push_str(
            "function __ibxWrite32LE(b, o, v) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary write out of bounds\"); b[o] = v & 255; b[o + 1] = (v >>> 8) & 255; b[o + 2] = (v >>> 16) & 255; b[o + 3] = (v >>> 24) & 255; }\n",
        );
    }
    if u.bin_write_f32 {
        out.push_str(
            "function __ibxWriteF32LE(b, o, v) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary write out of bounds\"); if (Number.isNaN(v)) { b[o] = 0; b[o + 1] = 0; b[o + 2] = 192; b[o + 3] = 127; return; } __ibxConvDv.setFloat32(0, v, true); b[o] = __ibxConvU8[0]; b[o + 1] = __ibxConvU8[1]; b[o + 2] = __ibxConvU8[2]; b[o + 3] = __ibxConvU8[3]; }\n",
        );
    }
    if u.bin_write_f64 {
        out.push_str(
            "function __ibxWriteF64LE(b, o, v) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary write out of bounds\"); if (Number.isNaN(v)) { b[o] = 0; b[o + 1] = 0; b[o + 2] = 0; b[o + 3] = 0; b[o + 4] = 0; b[o + 5] = 0; b[o + 6] = 248; b[o + 7] = 127; return; } __ibxConvDv.setFloat64(0, v, true); b[o] = __ibxConvU8[0]; b[o + 1] = __ibxConvU8[1]; b[o + 2] = __ibxConvU8[2]; b[o + 3] = __ibxConvU8[3]; b[o + 4] = __ibxConvU8[4]; b[o + 5] = __ibxConvU8[5]; b[o + 6] = __ibxConvU8[6]; b[o + 7] = __ibxConvU8[7]; }\n",
        );
    }
    if u.bin_read_u16_be {
        out.push_str("function __ibxReadU16BE(b, o) { if (o < 0 || o + 2 > b.length) __ibxTrap(\"binary read out of bounds\"); return ((b[o] << 8) | b[o + 1]) | 0; }\n");
    }
    if u.bin_read_i16_be {
        out.push_str("function __ibxReadI16BE(b, o) { if (o < 0 || o + 2 > b.length) __ibxTrap(\"binary read out of bounds\"); return (((b[o] << 8) | b[o + 1]) << 16) >> 16; }\n");
    }
    if u.bin_read_i32_be {
        out.push_str("function __ibxReadI32BE(b, o) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary read out of bounds\"); return ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) | 0; }\n");
    }
    if u.bin_read_u32_be {
        out.push_str("function __ibxReadU32BE(b, o) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary read out of bounds\"); return ((b[o] << 24) | (b[o + 1] << 16) | (b[o + 2] << 8) | b[o + 3]) >>> 0; }\n");
    }
    if u.bin_read_f32_be {
        out.push_str("function __ibxReadF32BE(b, o) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary read out of bounds\"); __ibxConvU8[0] = b[o]; __ibxConvU8[1] = b[o + 1]; __ibxConvU8[2] = b[o + 2]; __ibxConvU8[3] = b[o + 3]; return __ibxConvDv.getFloat32(0, false); }\n");
    }
    if u.bin_read_f64_be {
        out.push_str("function __ibxReadF64BE(b, o) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary read out of bounds\"); for (let i = 0; i < 8; i++) __ibxConvU8[i] = b[o + i]; return __ibxConvDv.getFloat64(0, false); }\n");
    }
    if u.bin_write_u16_be || u.bin_write_i16_be {
        out.push_str("function __ibxWrite16BE(b, o, v) { if (o < 0 || o + 2 > b.length) __ibxTrap(\"binary write out of bounds\"); b[o] = (v >>> 8) & 255; b[o + 1] = v & 255; }\n");
    }
    if u.bin_write_i32_be || u.bin_write_u32_be {
        out.push_str("function __ibxWrite32BE(b, o, v) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary write out of bounds\"); b[o] = (v >>> 24) & 255; b[o + 1] = (v >>> 16) & 255; b[o + 2] = (v >>> 8) & 255; b[o + 3] = v & 255; }\n");
    }
    if u.bin_write_f32_be {
        out.push_str("function __ibxWriteF32BE(b, o, v) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary write out of bounds\"); if (Number.isNaN(v)) { b[o] = 127; b[o + 1] = 192; b[o + 2] = 0; b[o + 3] = 0; return; } __ibxConvDv.setFloat32(0, v, false); b[o] = __ibxConvU8[0]; b[o + 1] = __ibxConvU8[1]; b[o + 2] = __ibxConvU8[2]; b[o + 3] = __ibxConvU8[3]; }\n");
    }
    if u.bin_write_f64_be {
        out.push_str("function __ibxWriteF64BE(b, o, v) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary write out of bounds\"); if (Number.isNaN(v)) { b[o] = 127; b[o + 1] = 248; b[o + 2] = 0; b[o + 3] = 0; b[o + 4] = 0; b[o + 5] = 0; b[o + 6] = 0; b[o + 7] = 0; return; } __ibxConvDv.setFloat64(0, v, false); for (let i = 0; i < 8; i++) b[o + i] = __ibxConvU8[i]; }\n");
    }
    if u.fmt_write_bytes {
        out.push_str("function __ibxWriteBytes(b, o, s) { const n = s.length; if (o < 0 || o + n > b.length) __ibxTrap(\"buffer write out of bounds\"); if (b.buffer === s.buffer && b.byteOffset + o > s.byteOffset) { for (let i = n - 1; i >= 0; i--) b[o + i] = s[i]; } else { for (let i = 0; i < n; i++) b[o + i] = s[i]; } return (o + n) | 0; }\n");
    }
    if u.fmt_write_i32_dec {
        out.push_str("function __ibxWriteI32Dec(b, o, v) { const s = String(v | 0); const n = s.length; if (o < 0 || o + n > b.length) __ibxTrap(\"buffer write out of bounds\"); for (let i = 0; i < n; i++) b[o + i] = s.charCodeAt(i); return (o + n) | 0; }\n");
    }
    if u.fmt_write_u32_dec {
        out.push_str("function __ibxWriteU32Dec(b, o, v) { const s = String(v >>> 0); const n = s.length; if (o < 0 || o + n > b.length) __ibxTrap(\"buffer write out of bounds\"); for (let i = 0; i < n; i++) b[o + i] = s.charCodeAt(i); return (o + n) | 0; }\n");
    }
    if u.fmt_write_f64_dec {
        out.push_str("function __ibxWriteF64Dec(b, o, v) { const s = String(v); const n = s.length; if (o < 0 || o + n > b.length) __ibxTrap(\"buffer write out of bounds\"); for (let i = 0; i < n; i++) b[o + i] = s.charCodeAt(i); return (o + n) | 0; }\n");
    }
    if u.fmt_write_json_str {
        out.push_str(crate::emit_c_f64::IBX_WRITE_JSON_STR_JS);
    }
    if u.parse_f64 {
        out.push_str(crate::emit_c_parse_f64::IBX_PARSE_F64_JS);
    }
    if u.simd {
        out.push_str(crate::emit_c_simd::IBX_SIMD_JS);
    }
    emit_js_i64_helpers(&u.i64, out);
    for (idx, bytes) in byte_lits.iter().enumerate() {
        let _ = write!(out, "const __ibxB{idx} = new Uint8Array([");
        for (i, &b) in bytes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let _ = write!(out, "{b}");
        }
        out.push_str("]);\n");
    }
}

pub(crate) fn js_contract_msg(pfx: &str, label: Option<&str>) -> String {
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

pub(crate) fn js_collect_old_stmts<'a>(stmts: &'a [Stmt], out: &mut Vec<(usize, &'a Expr)>) {
    for s in stmts {
        match s {
            Stmt::Contract {
                kind: ContractKind::Ensures | ContractKind::Invariant,
                cond,
                ..
            } => js_collect_old_expr(cond, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                js_collect_old_stmts(then_body, out);
                js_collect_old_stmts(else_body, out);
            }
            Stmt::While { body, .. } => js_collect_old_stmts(body, out),
            Stmt::ForCounted(cf) => js_collect_old_stmts(&cf.body, out),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    js_collect_old_stmts(&a.body, out);
                }
                js_collect_old_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    js_collect_old_stmts(b, out);
                }
                js_collect_old_stmts(default_body, out);
            }
            _ => {}
        }
    }
}

pub(crate) fn js_collect_old_expr<'a>(e: &'a Expr, out: &mut Vec<(usize, &'a Expr)>) {
    match &e.kind {
        ExprKind::Old(inner) => out.push((std::ptr::from_ref(e) as usize, inner)),
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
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
            js_collect_old_expr(left, out);
            js_collect_old_expr(right, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => js_collect_old_expr(arg, out),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        }
        | ExprKind::BufFormatWrite {
            buf: cond,
            offset: then_expr,
            value: else_expr,
            ..
        }
        | ExprKind::ParseF64 {
            buf: cond,
            start: then_expr,
            end: else_expr,
            ..
        }
        | ExprKind::Clamp {
            val: cond,
            lo: then_expr,
            hi: else_expr,
            ..
        } => {
            js_collect_old_expr(cond, out);
            js_collect_old_expr(then_expr, out);
            js_collect_old_expr(else_expr, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            js_collect_old_expr(lo, out);
            js_collect_old_expr(hi, out);
            js_collect_old_expr(body, out);
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                js_collect_old_expr(a, out);
            }
        }
        _ => {}
    }
}

pub(crate) fn emit_js_export_domain_checks(
    module: &Module,
    func: &Function,
    used: &mut UsedHelpers,
    out: &mut String,
) {
    if !func.exported {
        return;
    }
    for &pid in &func.params {
        let l = &func.locals[pid.0 as usize];
        let name = &l.name;
        match l.ty {
            Ty::I32 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {name} !== \"number\" || ({name} | 0) !== {name}) __ibxTrap(\"expected exact i32 for `{name}`\");"
                );
                if let Some((lo, hi)) = l.range {
                    let _ = writeln!(
                        out,
                        "  if ({name} < {lo} || {name} > {hi}) __ibxTrap(\"ranged parameter `{name}` out of bounds [{lo}, {hi}]\");"
                    );
                }
            }
            Ty::U32 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {name} !== \"number\" || ({name} >>> 0) !== {name}) __ibxTrap(\"expected exact u32 for `{name}`\");"
                );
                if let Some((lo, hi)) = l.range {
                    let _ = writeln!(
                        out,
                        "  if ({name} < {lo} || {name} > {hi}) __ibxTrap(\"ranged parameter `{name}` out of bounds [{lo}, {hi}]\");"
                    );
                }
            }
            Ty::I53 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {name} !== \"number\" || !Number.isSafeInteger({name})) __ibxTrap(\"expected exact i53 for `{name}`\");"
                );
                if let Some((lo, hi)) = l.range {
                    let _ = writeln!(
                        out,
                        "  if ({name} < {lo} || {name} > {hi}) __ibxTrap(\"ranged parameter `{name}` out of bounds [{lo}, {hi}]\");"
                    );
                }
            }
            Ty::I64 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {name} !== \"bigint\" || {name} < -9223372036854775808n || {name} > 9223372036854775807n) __ibxTrap(\"expected exact i64 for `{name}`\");"
                );
            }
            Ty::U64 => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {name} !== \"bigint\" || {name} < 0n || {name} > 18446744073709551615n) __ibxTrap(\"expected exact u64 for `{name}`\");"
                );
            }
            Ty::Bool => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if (typeof {name} !== \"boolean\") __ibxTrap(\"expected boolean for `{name}`\");"
                );
            }
            Ty::TypedArray(_) | Ty::BytesView | Ty::StrSlice => {
                used.trap = true;
                let _ = writeln!(
                    out,
                    "  if ({name}.length > 2147483647) __ibxTrap(\"buffer length exceeds i32 max\");"
                );
            }
            Ty::SlabView(sid) => {
                let stride = module.types.struct_def(sid).slab_stride.unwrap_or(8);
                used.open_slab = true;
                let _ = writeln!(
                    out,
                    "  if ({name} instanceof Uint8Array) {name} = __ibxOpenSlab({name}, {stride}); else if ({name} && {name}._ibxRaw instanceof Uint8Array) {name} = __ibxOpenSlab({name}._ibxRaw, {stride});"
                );
            }
            Ty::Struct(sid) => {
                used.trap = true;
                let s = module.types.struct_def(sid);
                let _ = writeln!(
                    out,
                    "  if (typeof {name} !== \"object\" || {name} === null) __ibxTrap(\"expected object for `{name}`\");"
                );
                // Snapshot each POD field once to prevent getter TOCTOU between validation and kernel body.
                let mut snap_fields = Vec::with_capacity(s.fields.len());
                for (fi, fld) in s.fields.iter().enumerate() {
                    let fnm = &fld.name;
                    let tmp = format!("__ibx_p_{name}_{fi}");
                    let _ = writeln!(out, "  const {tmp} = {name}.{fnm};");
                    match fld.ty {
                        Ty::I32 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"number\" || ({tmp} | 0) !== {tmp}) __ibxTrap(\"expected exact i32 for `{name}.{fnm}`\");"
                            );
                        }
                        Ty::U32 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"number\" || ({tmp} >>> 0) !== {tmp}) __ibxTrap(\"expected exact u32 for `{name}.{fnm}`\");"
                            );
                        }
                        Ty::I53 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"number\" || !Number.isSafeInteger({tmp})) __ibxTrap(\"expected exact i53 for `{name}.{fnm}`\");"
                            );
                        }
                        Ty::I64 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"bigint\" || {tmp} < -9223372036854775808n || {tmp} > 9223372036854775807n) __ibxTrap(\"expected exact i64 for `{name}.{fnm}`\");"
                            );
                        }
                        Ty::U64 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"bigint\" || {tmp} < 0n || {tmp} > 18446744073709551615n) __ibxTrap(\"expected exact u64 for `{name}.{fnm}`\");"
                            );
                        }
                        Ty::F64 => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"number\") __ibxTrap(\"expected number for `{name}.{fnm}`\");"
                            );
                        }
                        Ty::Bool => {
                            let _ = writeln!(
                                out,
                                "  if (typeof {tmp} !== \"boolean\") __ibxTrap(\"expected boolean for `{name}.{fnm}`\");"
                            );
                        }
                        _ => {}
                    }
                    if let Some((lo, hi)) = fld.range {
                        let _ = writeln!(
                            out,
                            "  if ({tmp} < {lo} || {tmp} > {hi}) __ibxTrap(\"ranged field `{name}.{fnm}` out of bounds [{lo}, {hi}]\");"
                        );
                    }
                    snap_fields.push(format!("{fnm}: {tmp}"));
                }
                let _ = writeln!(out, "  {name} = {{ {} }};", snap_fields.join(", "));
            }
            _ => {}
        }
    }
}

pub(crate) fn js_expr_uses_non_param_local(e: &Expr, func: &Function) -> bool {
    match &e.kind {
        ExprKind::Local(l) => !func.locals[l.0 as usize].is_param,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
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
        } => js_expr_uses_non_param_local(left, func) || js_expr_uses_non_param_local(right, func),
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => js_expr_uses_non_param_local(arg, func),
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        }
        | ExprKind::BufFormatWrite {
            buf: cond,
            offset: then_expr,
            value: else_expr,
            ..
        }
        | ExprKind::ParseF64 {
            buf: cond,
            start: then_expr,
            end: else_expr,
            ..
        }
        | ExprKind::Clamp {
            val: cond,
            lo: then_expr,
            hi: else_expr,
            ..
        } => {
            js_expr_uses_non_param_local(cond, func)
                || js_expr_uses_non_param_local(then_expr, func)
                || js_expr_uses_non_param_local(else_expr, func)
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            js_expr_uses_non_param_local(base, func)
                || js_expr_uses_non_param_local(start, func)
                || js_expr_uses_non_param_local(end, func)
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::SimdOp { args, .. } => args.iter().any(|a| js_expr_uses_non_param_local(a, func)),
        _ => false,
    }
}

pub(crate) fn empty_js_fn() -> Function {
    Function {
        id: FnId(0),
        name: String::new(),
        sym: SymId(0),
        exported: false,
        params: Vec::new(),
        ret_ty: Ty::Void,
        ret_range: None,
        ret_brand: None,
        body_open_brace_end: 0,
        locals: Vec::new(),
        body: Vec::new(),
        req: CertReq::default(),
        entry_exclusivity_pairs: Vec::new(),
        guaranteed_disjoint_pairs: Vec::new(),
        written_params: Vec::new(),
        unchecked_depends_on_requires: false,
        is_monomorph_clone: false,
        is_synthetic_cb: false,
        source_template_sym: None,
        span: 0,
    }
}

pub(crate) fn js_str_op_helper(op: StrOp, used: &mut UsedHelpers) -> &'static str {
    match op {
        StrOp::Eq => {
            used.str_eq = true;
            "__ibxStrEq"
        }
        StrOp::StartsWith => {
            used.str_starts_with = true;
            "__ibxStrStartsWith"
        }
        StrOp::Contains => {
            used.str_contains = true;
            "__ibxStrContains"
        }
        StrOp::ContainsAsciiFold => {
            used.str_contains_fold = true;
            "__ibxStrContainsFold"
        }
        StrOp::Compare => {
            used.str_compare = true;
            "__ibxStrCompare"
        }
        StrOp::Hash32 => {
            used.str_hash32 = true;
            "__ibxStrHash32"
        }
    }
}

pub(crate) fn js_bin_read_helper(kind: BinaryKind, used: &mut UsedHelpers) -> &'static str {
    match kind {
        BinaryKind::U16 => {
            used.bin_read_u16 = true;
            "__ibxReadU16LE"
        }
        BinaryKind::I16 => {
            used.bin_read_i16 = true;
            "__ibxReadI16LE"
        }
        BinaryKind::I32 => {
            used.bin_read_i32 = true;
            "__ibxReadI32LE"
        }
        BinaryKind::U32 => {
            used.bin_read_u32 = true;
            "__ibxReadU32LE"
        }
        BinaryKind::F32 => {
            used.bin_read_f32 = true;
            "__ibxReadF32LE"
        }
        BinaryKind::F64 => {
            used.bin_read_f64 = true;
            "__ibxReadF64LE"
        }
        BinaryKind::I64 => {
            used.i64.bin_read_i64 = true;
            "__ibxReadI64LE"
        }
        BinaryKind::U64 => {
            used.i64.bin_read_u64 = true;
            "__ibxReadU64LE"
        }
        BinaryKind::U16BE => {
            used.bin_read_u16_be = true;
            "__ibxReadU16BE"
        }
        BinaryKind::I16BE => {
            used.bin_read_i16_be = true;
            "__ibxReadI16BE"
        }
        BinaryKind::I32BE => {
            used.bin_read_i32_be = true;
            "__ibxReadI32BE"
        }
        BinaryKind::U32BE => {
            used.bin_read_u32_be = true;
            "__ibxReadU32BE"
        }
        BinaryKind::F32BE => {
            used.bin_read_f32_be = true;
            "__ibxReadF32BE"
        }
        BinaryKind::F64BE => {
            used.bin_read_f64_be = true;
            "__ibxReadF64BE"
        }
        BinaryKind::I64BE => {
            used.i64.bin_read_i64_be = true;
            "__ibxReadI64BE"
        }
        BinaryKind::U64BE => {
            used.i64.bin_read_u64_be = true;
            "__ibxReadU64BE"
        }
    }
}

pub(crate) fn emit_js_const_table(data: &ConstTableData, out: &mut String) {
    let push_f64 = |v: f64, buf: &mut String| {
        if v.is_nan() {
            buf.push_str("NaN");
        } else if v.is_infinite() {
            buf.push_str(if v < 0.0 { "-Infinity" } else { "Infinity" });
        } else {
            let _ = write!(buf, "{v:?}");
        }
    };
    let _ = write!(out, "new {}([", data.ta_kind().js_name());
    match data {
        ConstTableData::F64(vals) => {
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_f64(*v, out);
            }
        }
        ConstTableData::F32(vals) => {
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                push_f64(*v as f64, out);
            }
        }
        ConstTableData::I32(vals) => {
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{v}");
            }
        }
        ConstTableData::U32(vals) => {
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{v}");
            }
        }
        ConstTableData::U8(vals) => {
            for (i, v) in vals.iter().enumerate() {
                if i > 0 {
                    out.push(',');
                }
                let _ = write!(out, "{v}");
            }
        }
    }
    out.push_str("])");
}

pub(crate) fn is_spec_bigint(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::I53Bin { spec_exact: true, .. } => true,
        ExprKind::Old(inner) => is_spec_bigint(inner),
        ExprKind::RangedCheck {
            expr: inner,
            runtime_checked,
            unchecked,
            ..
        } => (!*runtime_checked || *unchecked) && is_spec_bigint(inner),
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => is_spec_bigint(then_expr) || is_spec_bigint(else_expr),
        _ => false,
    }
}

impl<'a> JsEmitter<'a> {
    pub(crate) fn emit_expr_bigint(&mut self, e: &Expr) {
        if is_spec_bigint(e) || e.ty.is_int64() {
            self.emit_expr(e);
        } else {
            self.out.push_str("BigInt(");
            self.emit_expr(e);
            self.out.push(')');
        }
    }

    pub(crate) fn emit_expr_num(&mut self, e: &Expr) {
        if is_spec_bigint(e) {
            match e.ty {
                Ty::I32 => {
                    self.used.narrow_i32 = true;
                    self.out.push_str("__ibxNarrowI32(");
                }
                Ty::U32 => {
                    self.used.narrow_u32 = true;
                    self.out.push_str("__ibxNarrowU32(");
                }
                Ty::I64 => {
                    self.used.i64.narrow_i64 = true;
                    self.out.push_str("__ibxNarrowI64(");
                }
                Ty::U64 => {
                    self.used.i64.narrow_u64 = true;
                    self.out.push_str("__ibxNarrowU64(");
                }
                _ => {
                    self.used.narrow_i53 = true;
                    self.out.push_str("__ibxNarrowI53(");
                }
            }
            self.emit_expr(e);
            self.out.push(')');
        } else {
            self.emit_expr(e);
        }
    }

    pub(crate) fn emit_bin(&mut self, op: BinOp, left: &Expr, right: &Expr) {
        // String-tagged discriminated union `u.kind === "credit"` / `"credit" !== u.kind`:
        if matches!(op, BinOp::Eq | BinOp::Neq) {
            let cmp = if op == BinOp::Eq { "===" } else { "!==" };
            if let ExprKind::UnionTag { union_id, .. } = left.kind
                && let ExprKind::LitI32(tag) = right.kind
                && let Some(ts) = self.module.types.union_def(union_id).arm_tag_str(tag)
            {
                self.out.push('(');
                self.emit_expr(left);
                let _ = write!(self.out, " {cmp} \"{ts}\")");
                return;
            }
            if let ExprKind::UnionTag { union_id, .. } = right.kind
                && let ExprKind::LitI32(tag) = left.kind
                && let Some(ts) = self.module.types.union_def(union_id).arm_tag_str(tag)
            {
                let _ = write!(self.out, "(\"{ts}\" {cmp} ");
                self.emit_expr(right);
                self.out.push(')');
                return;
            }
        }
        if matches!(
            op,
            BinOp::Eq | BinOp::Neq | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        ) && (is_spec_bigint(left) || is_spec_bigint(right))
        {
            let cmp = match op {
                BinOp::Eq => "===",
                BinOp::Neq => "!==",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                _ => "===",
            };
            self.out.push('(');
            self.emit_expr_bigint(left);
            let _ = write!(self.out, " {cmp} ");
            self.emit_expr_bigint(right);
            self.out.push(')');
            return;
        }
        if left.ty == Ty::I32 {
            match op {
                BinOp::Add => {
                    self.out.push_str("((");
                    self.emit_expr_num(left);
                    self.out.push_str(" + ");
                    self.emit_expr_num(right);
                    self.out.push_str(") | 0)");
                    return;
                }
                BinOp::Sub => {
                    self.out.push_str("((");
                    self.emit_expr_num(left);
                    self.out.push_str(" - ");
                    self.emit_expr_num(right);
                    self.out.push_str(") | 0)");
                    return;
                }
                BinOp::Mul => {
                    self.out.push_str("Math.imul(");
                    self.emit_expr_num(left);
                    self.out.push_str(", ");
                    self.emit_expr_num(right);
                    self.out.push(')');
                    return;
                }
                _ => {}
            }
        }
        if left.ty == Ty::U32 {
            match op {
                BinOp::Add => {
                    self.out.push_str("((");
                    self.emit_expr_num(left);
                    self.out.push_str(" + ");
                    self.emit_expr_num(right);
                    self.out.push_str(") >>> 0)");
                    return;
                }
                BinOp::Sub => {
                    self.out.push_str("((");
                    self.emit_expr_num(left);
                    self.out.push_str(" - ");
                    self.emit_expr_num(right);
                    self.out.push_str(") >>> 0)");
                    return;
                }
                BinOp::Mul => {
                    self.out.push_str("(Math.imul(");
                    self.emit_expr_num(left);
                    self.out.push_str(", ");
                    self.emit_expr_num(right);
                    self.out.push_str(") >>> 0)");
                    return;
                }
                _ => {}
            }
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
            BinOp::UShr => ">>>",
            BinOp::Eq => "===",
            BinOp::Neq => "!==",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        };
        self.out.push('(');
        if matches!(
            op,
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::UShr
        ) {
            self.emit_expr_num(left);
            let _ = write!(self.out, " {sym} ");
            self.emit_expr_num(right);
        } else {
            self.emit_expr(left);
            let _ = write!(self.out, " {sym} ");
            self.emit_expr(right);
        }
        self.out.push(')');
    }

    pub(crate) fn emit_fn_contract_entry(&mut self) {
        if self.opts.contracts != ContractMode::Check {
            return;
        }
        let targets = crate::emit_c_old::collect_old_snapshot_targets(self.func);
        for pid in targets.buf_params {
            self.tmp_id += 1;
            let snap = format!("__old_buf_{}", self.tmp_id);
            let pname = js_local_name(self.func, pid);
            self.write_indent();
            if matches!(self.func.locals[pid.0 as usize].ty, Ty::ValueArray(_)) {
                let _ = writeln!(self.out, "const {snap} = {pname}.map((__x) => ({{ ...__x }}));");
            } else {
                let _ = writeln!(self.out, "const {snap} = {pname}.slice();");
            }
            self.old_buf_snaps.push((pid, snap));
        }
        for pid in targets.val_params {
            self.tmp_id += 1;
            let snap = format!("__old_val_{}", self.tmp_id);
            let pname = js_local_name(self.func, pid);
            self.write_indent();
            if matches!(self.func.locals[pid.0 as usize].ty, Ty::Struct(_) | Ty::Union(_)) {
                let _ = writeln!(self.out, "const {snap} = {{ ...{pname} }};");
            } else {
                let _ = writeln!(self.out, "const {snap} = {pname};");
            }
            self.old_buf_snaps.push((pid, snap));
        }
        let mut olds: Vec<(usize, &Expr)> = Vec::new();
        js_collect_old_stmts(&self.func.body, &mut olds);
        for (key, inner) in olds {
            if inner.ty.is_buffer() || js_expr_uses_non_param_local(inner, self.func) {
                continue;
            }
            self.tmp_id += 1;
            let snap = format!("__old_{}", self.tmp_id);
            self.write_indent();
            let _ = write!(self.out, "const {snap} = ");
            self.emit_expr(inner);
            self.out.push_str(";\n");
            self.old_snapshots.push((key, snap));
        }
    }

    pub(crate) fn emit_va_pop_js(&mut self, arr: &Expr) {
        self.used.va_pop = true;
        self.out.push_str("__ibxVaPop(");
        self.emit_expr(arr);
        self.out.push(')');
    }

    pub(crate) fn emit_va_clear_js(&mut self, arr: &Expr) {
        self.out.push('(');
        self.emit_expr(arr);
        self.out.push_str(".length = 0)");
    }

    pub(crate) fn emit_clamp_js(&mut self, val: &Expr, lo: &Expr, hi: &Expr, unchecked: bool) {
        if unchecked {
            self.used.clamp_unchecked = true;
            self.out.push_str("__ibxClampU(");
        } else {
            self.used.clamp = true;
            self.out.push_str("__ibxClamp(");
        }
        self.emit_expr_num(val);
        self.out.push_str(", ");
        self.emit_expr_num(lo);
        self.out.push_str(", ");
        self.emit_expr_num(hi);
        self.out.push(')');
    }

    pub(crate) fn emit_ranged_check_js(
        &mut self,
        expr: &Expr,
        lo: i128,
        hi: i128,
        runtime_checked: bool,
        unchecked: bool,
    ) {
        if !runtime_checked || unchecked {
            self.emit_expr(expr);
            return;
        }
        self.used.checked_brand = true;
        self.out.push_str("__ibxCheckedBrand(");
        self.emit_expr_num(expr);
        let _ = write!(self.out, ", {lo}, {hi})");
    }

    pub(crate) fn emit_quantifier_js(
        &mut self,
        is_forall: bool,
        var: LocalId,
        lo: &Expr,
        hi: &Expr,
        body: &Expr,
    ) {
        let vname = js_local_name(self.func, var);
        self.out.push_str("((__qlo, __qhi) => { for (let ");
        self.out.push_str(&vname);
        self.out.push_str(" = __qlo; ");
        self.out.push_str(&vname);
        self.out.push_str(" < __qhi; ");
        self.out.push_str(&vname);
        if is_forall {
            self.out.push_str("++) { if (!(");
            self.emit_expr(body);
            self.out.push_str(")) return false; } return true; })(");
        } else {
            self.out.push_str("++) { if (");
            self.emit_expr(body);
            self.out.push_str(") return true; } return false; })(");
        }
        self.emit_expr_num(lo);
        self.out.push_str(", ");
        self.emit_expr_num(hi);
        self.out.push(')');
    }

    pub(crate) fn emit_fn_contract_ensures(&mut self, result_var: Option<&str>) {
        if self.opts.contracts != ContractMode::Check {
            return;
        }
        let prev = self.cur_result_var.take();
        self.cur_result_var = result_var.map(str::to_owned);
        for s in &self.func.body {
            if let Stmt::Contract {
                kind: ContractKind::Ensures,
                cond,
                label,
                ..
            } = s
            {
                self.used.trap = true;
                let tag = format!("[contract:{}:ensures] ensures failed", self.func.name);
                let msg = js_contract_msg(&tag, label.as_deref());
                self.write_indent();
                self.out.push_str("if (!(");
                self.emit_expr(cond);
                let _ = writeln!(self.out, ")) __ibxTrap(\"{msg}\");");
            }
        }
        self.cur_result_var = prev;
    }

    pub(crate) fn emit_contract_stmt(&mut self, kind: ContractKind, cond: &Expr, label: Option<&str>) {
        match self.opts.contracts {
            ContractMode::Erase => return,
            ContractMode::Boundary => {
                if !self.func.exported || kind != ContractKind::Requires {
                    return;
                }
            }
            ContractMode::Check => {
                if kind == ContractKind::Ensures {
                    return;
                }
            }
        }
        self.used.trap = true;
        if kind == ContractKind::Decreases {
            self.tmp_id += 1;
            let mv = format!("__dec_{}", self.tmp_id);
            self.write_indent();
            let _ = write!(self.out, "const {mv} = ");
            self.emit_expr_bigint(cond);
            self.out.push_str(";\n");
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if ({mv} < 0n) __ibxTrap(\"[contract:{}:decreases] decreases measure negative\");",
                self.func.name
            );
            if let Some((has, prev)) = self.while_measures.last().cloned() {
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "if ({has} && {mv} >= {prev}) __ibxTrap(\"[contract:{}:decreases] decreases measure did not decrease\");",
                    self.func.name
                );
                self.write_indent();
                let _ = writeln!(self.out, "{prev} = {mv}; {has} = true;");
            }
            return;
        }
        let (ktag, pfx) = match kind {
            ContractKind::Requires => ("requires", "requires failed"),
            ContractKind::Invariant => ("invariant", "invariant failed"),
            ContractKind::Assert => ("assert", "assert failed"),
            ContractKind::Ensures => ("ensures", "ensures failed"),
            ContractKind::Decreases => ("decreases", "decreases failed"),
        };
        let tagged = format!("[contract:{}:{ktag}] {pfx}", self.func.name);
        let msg = js_contract_msg(&tagged, label);
        self.write_indent();
        self.out.push_str("if (!(");
        self.emit_expr(cond);
        let _ = writeln!(self.out, ")) __ibxTrap(\"{msg}\");");
    }

    pub(crate) fn emit_slab_offset_checked(
        &mut self,
        slab: &Expr,
        index: &Expr,
        unchecked: bool,
        stride_elems: u32,
        offset_elems: u32,
    ) {
        if unchecked && self.allow_unchecked() {
            self.emit_slab_offset(index, stride_elems, offset_elems);
        } else {
            self.used.slab_idx = true;
            if stride_elems != 1 {
                self.out.push('(');
            }
            self.out.push_str("__ibxSlabIdx(");
            self.emit_expr(slab);
            self.out.push_str(".length, ");
            self.emit_expr(index);
            self.out.push(')');
            if stride_elems != 1 {
                let _ = write!(self.out, ") * {stride_elems}");
            }
            if offset_elems != 0 {
                let _ = write!(self.out, " + {offset_elems}");
            }
        }
    }

    pub(crate) fn emit_slab_offset(&mut self, index: &Expr, stride_elems: u32, offset_elems: u32) {
        if stride_elems == 1 {
            self.emit_expr(index);
        } else {
            self.out.push('(');
            self.emit_expr(index);
            let _ = write!(self.out, ") * {stride_elems}");
        }
        if offset_elems != 0 {
            let _ = write!(self.out, " + {offset_elems}");
        }
    }
}
