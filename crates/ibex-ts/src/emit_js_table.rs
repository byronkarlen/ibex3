//! Compact JS / `.ibc` `ConstTable` emission (`LLP 0020.019 §3.1B`).
//!
//! Small tables (`<= 64` raw bytes) emit inline TypedArray literals (`new Uint8Array([...])`).
//! Larger tables (`> 64` raw bytes) emit a pure-JS base64 binary string decoded directly into
//! the target TypedArray with ZERO intermediate boxed JS `Array` allocation, ~1.33x source
//! footprint (staying well inside `ibex-compile`'s 4 MiB source cap), and endian-independent
//! decoding across `ibex-vm` (`.ibc`), browsers, and Node.
//!
//! @ref LLP 0020.019#b-compact-jsibc-binary-encoding-for-consttables-emit_js_rtrs — compact JS/ibc ROM tables

use std::fmt::Write as _;

use crate::emit_js_rt::UsedHelpers;
use crate::ir::ConstTableData;

const B64_THRESHOLD_BYTES: usize = 64;

const B64_ALPHABET: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn encode_base64(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    let mut i = 0;
    while i + 3 <= bytes.len() {
        let b0 = bytes[i] as u32;
        let b1 = bytes[i + 1] as u32;
        let b2 = bytes[i + 2] as u32;
        let v = (b0 << 16) | (b1 << 8) | b2;
        out.push(B64_ALPHABET[((v >> 18) & 63) as usize] as char);
        out.push(B64_ALPHABET[((v >> 12) & 63) as usize] as char);
        out.push(B64_ALPHABET[((v >> 6) & 63) as usize] as char);
        out.push(B64_ALPHABET[(v & 63) as usize] as char);
        i += 3;
    }
    let rem = bytes.len() - i;
    if rem == 1 {
        let b0 = bytes[i] as u32;
        out.push(B64_ALPHABET[((b0 >> 2) & 63) as usize] as char);
        out.push(B64_ALPHABET[((b0 << 4) & 63) as usize] as char);
    } else if rem == 2 {
        let b0 = bytes[i] as u32;
        let b1 = bytes[i + 1] as u32;
        let v = (b0 << 8) | b1;
        out.push(B64_ALPHABET[((v >> 10) & 63) as usize] as char);
        out.push(B64_ALPHABET[((v >> 4) & 63) as usize] as char);
        out.push(B64_ALPHABET[((v << 2) & 63) as usize] as char);
    }
    out
}

pub(crate) fn emit_js_const_table(
    data: &ConstTableData,
    used: &mut UsedHelpers,
    out: &mut String,
) {
    let raw_bytes_len = match data {
        ConstTableData::U8(v) => v.len(),
        ConstTableData::I32(v) => v.len() * 4,
        ConstTableData::U32(v) => v.len() * 4,
        ConstTableData::F32(v) => v.len() * 4,
        ConstTableData::F64(v) => v.len() * 8,
    };
    if raw_bytes_len > B64_THRESHOLD_BYTES {
        used.b64_table = true;
        match data {
            ConstTableData::U8(vals) => {
                let b64 = encode_base64(vals);
                let _ = write!(out, "__ibxB64U8(\"{b64}\", {})", vals.len());
                return;
            }
            ConstTableData::I32(vals) => {
                used.b64_table_i32 = true;
                let mut raw = Vec::with_capacity(vals.len() * 4);
                for &v in vals {
                    raw.extend_from_slice(&v.to_le_bytes());
                }
                let b64 = encode_base64(&raw);
                let _ = write!(out, "__ibxB64I32(\"{b64}\", {})", vals.len());
                return;
            }
            ConstTableData::U32(vals) => {
                used.b64_table_u32 = true;
                let mut raw = Vec::with_capacity(vals.len() * 4);
                for &v in vals {
                    raw.extend_from_slice(&v.to_le_bytes());
                }
                let b64 = encode_base64(&raw);
                let _ = write!(out, "__ibxB64U32(\"{b64}\", {})", vals.len());
                return;
            }
            ConstTableData::F32(vals) => {
                used.b64_table_f32 = true;
                let mut raw = Vec::with_capacity(vals.len() * 4);
                for &v in vals {
                    raw.extend_from_slice(&v.to_bits().to_le_bytes());
                }
                let b64 = encode_base64(&raw);
                let _ = write!(out, "__ibxB64F32(\"{b64}\", {})", vals.len());
                return;
            }
            ConstTableData::F64(vals) => {
                used.b64_table_f64 = true;
                let mut raw = Vec::with_capacity(vals.len() * 8);
                for &v in vals {
                    raw.extend_from_slice(&v.to_bits().to_le_bytes());
                }
                let b64 = encode_base64(&raw);
                let _ = write!(out, "__ibxB64F64(\"{b64}\", {})", vals.len());
                return;
            }
        }
    }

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

pub(crate) fn emit_js_b64_table_helpers(used: &UsedHelpers, out: &mut String) {
    if !used.b64_table {
        return;
    }
    out.push_str(
        "function __ibxB64Val(c) { if (c >= 65 && c <= 90) return c - 65; if (c >= 97 && c <= 122) return c - 71; if (c >= 48 && c <= 57) return c + 4; return c === 43 ? 62 : 63; }\n\
         function __ibxB64U8(s, n) { const out = new Uint8Array(n); let o = 0; let i = 0; const sl = s.length; while (i + 3 < sl) { const v = (__ibxB64Val(s.charCodeAt(i)) << 18) | (__ibxB64Val(s.charCodeAt(i + 1)) << 12) | (__ibxB64Val(s.charCodeAt(i + 2)) << 6) | __ibxB64Val(s.charCodeAt(i + 3)); out[o++] = (v >>> 16) & 255; out[o++] = (v >>> 8) & 255; out[o++] = v & 255; i += 4; } const r = sl - i; if (r === 2) { const v = (__ibxB64Val(s.charCodeAt(i)) << 6) | __ibxB64Val(s.charCodeAt(i + 1)); out[o++] = (v >>> 4) & 255; } else if (r === 3) { const v = (__ibxB64Val(s.charCodeAt(i)) << 12) | (__ibxB64Val(s.charCodeAt(i + 1)) << 6) | __ibxB64Val(s.charCodeAt(i + 2)); out[o++] = (v >>> 10) & 255; out[o++] = (v >>> 2) & 255; } return out; }\n",
    );
    if used.b64_table_i32 {
        out.push_str(
            "function __ibxB64I32(s, n) { const b = __ibxB64U8(s, n * 4); const out = new Int32Array(n); for (let i = 0; i < n; i++) { const p = i * 4; out[i] = (b[p] | (b[p + 1] << 8) | (b[p + 2] << 16) | (b[p + 3] << 24)) | 0; } return out; }\n",
        );
    }
    if used.b64_table_u32 {
        out.push_str(
            "function __ibxB64U32(s, n) { const b = __ibxB64U8(s, n * 4); const out = new Uint32Array(n); for (let i = 0; i < n; i++) { const p = i * 4; out[i] = (b[p] | (b[p + 1] << 8) | (b[p + 2] << 16) | (b[p + 3] << 24)) >>> 0; } return out; }\n",
        );
    }
    if used.b64_table_f32 {
        out.push_str(
            "function __ibxB64F32(s, n) { const b = __ibxB64U8(s, n * 4); const out = new Float32Array(n); for (let i = 0; i < n; i++) { const p = i * 4; __ibxConvU8[0] = b[p]; __ibxConvU8[1] = b[p + 1]; __ibxConvU8[2] = b[p + 2]; __ibxConvU8[3] = b[p + 3]; out[i] = __ibxConvDv.getFloat32(0, true); } return out; }\n",
        );
    }
    if used.b64_table_f64 {
        out.push_str(
            "function __ibxB64F64(s, n) { const b = __ibxB64U8(s, n * 8); const out = new Float64Array(n); for (let i = 0; i < n; i++) { const p = i * 8; __ibxConvU8[0] = b[p]; __ibxConvU8[1] = b[p + 1]; __ibxConvU8[2] = b[p + 2]; __ibxConvU8[3] = b[p + 3]; __ibxConvU8[4] = b[p + 4]; __ibxConvU8[5] = b[p + 5]; __ibxConvU8[6] = b[p + 6]; __ibxConvU8[7] = b[p + 7]; out[i] = __ibxConvDv.getFloat64(0, true); } return out; }\n",
        );
    }
}
