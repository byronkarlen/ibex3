//! Conditional zero-runtime Plain JS helper emitters (`emit_js_rt.rs`, split from `emit_js.rs`).
//!
//! Only helpers actually referenced by a module are emitted (pay-for-what-you-use Brotli budget).
//!
//! @ref LLP 0017#summary — zero-runtime plain browser JS helpers

use std::fmt::Write as _;

#[derive(Default)]
pub(crate) struct UsedHelpers {
    pub idiv: bool,
    pub udiv: bool,
    pub imod: bool,
    pub umod: bool,
    pub open_slab: bool,
    pub slab_str: bool,
    pub trap: bool,
    pub check_disjoint: bool,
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
}

impl UsedHelpers {
    fn needs_float_conv(&self) -> bool {
        self.bin_read_f32 || self.bin_read_f64 || self.bin_write_f32 || self.bin_write_f64
    }

    fn needs_trap(&self) -> bool {
        self.trap
            || self.check_disjoint
            || self.open_slab
            || self.slab_str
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
    }
}

pub(crate) fn emit_js_helpers(u: &UsedHelpers, byte_lits: &[Vec<u8>], out: &mut String) {
    if u.needs_trap() {
        out.push_str("function __ibxTrap(m) { throw new RangeError(\"ibex-ts trap: \" + m); }\n");
    }
    if u.check_disjoint {
        out.push_str(
            "function __ibxCheckDisjoint(a, b) { const ab = a._buf || a.buffer, bb = b._buf || b.buffer; if (ab !== bb) return; const as = a._buf ? a._start : a.byteOffset, ae = a._buf ? a._end : as + a.byteLength, bs = b._buf ? b._start : b.byteOffset, be = b._buf ? b._end : bs + b.byteLength; if (as < be && bs < ae) __ibxTrap(\"aliased mutable buffer\"); }\n",
        );
    }
    if u.idiv {
        out.push_str("function __ibxIdiv(a, b) { return b === 0 ? 0 : ((a / b) | 0); }\n");
    }
    if u.udiv {
        out.push_str("function __ibxUdiv(a, b) { return b === 0 ? 0 : ((a / b) >>> 0); }\n");
    }
    if u.imod {
        out.push_str("function __ibxImod(a, b) { return b === 0 ? 0 : ((a % b) | 0); }\n");
    }
    if u.umod {
        out.push_str("function __ibxUmod(a, b) { return b === 0 ? 0 : ((a % b) >>> 0); }\n");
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
  const base = bytes.byteOffset + rowsOff;
  return {
    length: rowCount,
    stride,
    _buf: bytes.buffer,
    _start: bytes.byteOffset,
    _end: bytes.byteOffset + bytes.byteLength,
    _f64: new Float64Array(bytes.buffer, base, rowsBytes >>> 3),
    _i32: new Int32Array(bytes.buffer, base, rowsBytes >>> 2),
    _u32: new Uint32Array(bytes.buffer, base, rowsBytes >>> 2),
    _dir: new Uint32Array(bytes.buffer, bytes.byteOffset + dirOff, rowCount * 6),
    _pool: new Uint8Array(bytes.buffer, bytes.byteOffset + poolOff, poolLen),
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
            "function __ibxWriteF32LE(b, o, v) { if (o < 0 || o + 4 > b.length) __ibxTrap(\"binary write out of bounds\"); __ibxConvDv.setFloat32(0, v, true); b[o] = __ibxConvU8[0]; b[o + 1] = __ibxConvU8[1]; b[o + 2] = __ibxConvU8[2]; b[o + 3] = __ibxConvU8[3]; }\n",
        );
    }
    if u.bin_write_f64 {
        out.push_str(
            "function __ibxWriteF64LE(b, o, v) { if (o < 0 || o + 8 > b.length) __ibxTrap(\"binary write out of bounds\"); __ibxConvDv.setFloat64(0, v, true); b[o] = __ibxConvU8[0]; b[o + 1] = __ibxConvU8[1]; b[o + 2] = __ibxConvU8[2]; b[o + 3] = __ibxConvU8[3]; b[o + 4] = __ibxConvU8[4]; b[o + 5] = __ibxConvU8[5]; b[o + 6] = __ibxConvU8[6]; b[o + 7] = __ibxConvU8[7]; }\n",
        );
    }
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
