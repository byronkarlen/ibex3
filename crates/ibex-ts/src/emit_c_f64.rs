//! Pure ISO C11 (`-std=c11 -pedantic-errors`), zero-libc, zero-locale shortest-round-trip `f64`
//! formatter (Schubfach — Giulietti 2020) and stateless buffer-formatting runtime helpers
//! (`writeBytes`, `writeI32Dec`, `writeF64Dec`) (`LLP 0020.009 M1.5`).
//!
//! - Zero `<stdio.h>`, `<stdlib.h>`, or `<locale.h>` / `localeconv()` dependencies in embedded C11.
//! - Portable 64x64->128 multiply using 32-bit limbs (zero `__uint128_t` GNU extension).
//! - Exact ECMA-262 `String(x)` parity (`-0.0 -> "0"`, max 25 bytes e.g. `-0.0000010000000000000002`);
//!   `ibx_print_f64` separately preserves `"-0"` for `console.log(-0)` parity.
//!
//! @ref LLP 0020.009#m15-stateless-buffer-formatting-builtins-writebytes-writei32dec-writef64dec

use std::fmt::Write as _;
use std::sync::OnceLock;

/// Minimal base-2^32 unsigned big integer used once to precompute the exact 617-entry
/// Schubfach `G(j) = floor(10^j * 2^(126 - floor_log2_pow10(j))) + 1` table (`j in -292..=324`).
use crate::emit_c_u128::{BigUInt, pow10_big};

fn compute_schubfach_entry(j: i32) -> (u64, u64) {
    let r = (j * 1_741_647) >> 19;
    let shift = 126 - r;
    let val = if j >= 0 {
        let mut p = pow10_big(j as usize);
        if shift >= 0 {
            p.shl(shift as usize);
        } else {
            p.shr((-shift) as usize);
        }
        p.to_u128()
    } else {
        let mut num = BigUInt::from_u32(1);
        num.shl(shift as usize);
        let den = pow10_big((-j) as usize);
        num.div_floor(&den).to_u128()
    };
    let g = val + 1;
    debug_assert!(((1u128 << 126)..(1u128 << 127)).contains(&g));
    ((g >> 64) as u64, g as u64)
}

/// Pure-C11, zero-libc, zero-locale Schubfach `ibx_fmt_f64_buf(double v, char *out)` runtime
/// (and `ibx_write_f64_dec`), cached once per process.
pub(crate) fn ibx_fmt_f64_h() -> &'static str {
    static CELL: OnceLock<String> = OnceLock::new();
    CELL.get_or_init(|| {
        let mut out = String::with_capacity(28 * 1024);
        out.push_str(
            "/* Pure ISO C11 zero-libc zero-locale ECMA-262 shortest-round-trip f64 formatter (Schubfach) */\n",
        );
        out.push_str("IBX_CONST uint64_t ibx_sf_g[617][2] = {\n");
        for j in -292i32..=324i32 {
            let (hi, lo) = compute_schubfach_entry(j);
            let _ = writeln!(out, "    {{ UINT64_C(0x{hi:016x}), UINT64_C(0x{lo:016x}) }},");
        }
        out.push_str("};\n");
        out.push_str(IBX_SCHUBFACH_BODY_C);
        out
    })
}

/// Thin `<stdio.h>` stdout wrapper for `print(f64)` preserving `console.log(-0)` -> `"-0"` parity.
pub(crate) const IBX_PRINT_F64_H: &str = r#"IBX_INLINE void ibx_print_f64(double v) {
    if (v == 0.0 && signbit(v)) { fputs("-0", stdout); return; }
    char tmp[32];
    uint32_t n = ibx_fmt_f64_buf(v, tmp);
    fwrite(tmp, 1, (size_t)n, stdout);
}
"#;

/// Zero-libc pure-C11 stateless formatting helpers for `writeBytes` and `writeI32Dec`.
pub(crate) const IBX_BUF_FORMAT_BASIC_H: &str = r#"IBX_INLINE uint32_t ibx_write_bytes(
    uint8_t *ptr, uint32_t len, int64_t off,
    const uint8_t *src_ptr, uint32_t src_len,
    int32_t *out_next, const char **ibx_msg
) {
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off + (uint64_t)src_len > (uint64_t)len)) {
        IBX_RET_TRAP(IBX_TRAP_BOUNDS, "buffer write out of bounds");
    }
    if (src_len > 0u) {
        memmove(ptr + (uint64_t)off, src_ptr, (size_t)src_len);
    }
    *out_next = (int32_t)((uint64_t)off + (uint64_t)src_len);
    return IBX_OK;
}
IBX_INLINE int32_t ibx_write_bytes_unchecked(
    uint8_t *ptr, int64_t off, const uint8_t *src_ptr, uint32_t src_len
) {
    if (src_len > 0u) {
        memmove(ptr + (uint64_t)off, src_ptr, (size_t)src_len);
    }
    return (int32_t)((uint64_t)off + (uint64_t)src_len);
}
IBX_INLINE uint32_t ibx_fmt_i32_buf(int32_t v, char *out) {
    char rev[16];
    uint32_t rlen = 0u;
    uint32_t mag;
    uint32_t pos = 0u;
    if (v < 0) {
        out[pos++] = '-';
        mag = (uint32_t)(-(int64_t)v);
    } else {
        mag = (uint32_t)v;
    }
    if (mag == 0u) {
        out[pos++] = '0';
        return pos;
    }
    while (mag > 0u) {
        rev[rlen++] = (char)('0' + (mag % 10u));
        mag /= 10u;
    }
    while (rlen > 0u) {
        out[pos++] = rev[--rlen];
    }
    return pos;
}
IBX_INLINE uint32_t ibx_write_i32_dec(
    uint8_t *ptr, uint32_t len, int64_t off, int32_t v,
    int32_t *out_next, const char **ibx_msg
) {
    char tmp[16];
    uint32_t n = ibx_fmt_i32_buf(v, tmp);
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off + (uint64_t)n > (uint64_t)len)) {
        IBX_RET_TRAP(IBX_TRAP_BOUNDS, "buffer write out of bounds");
    }
    memcpy(ptr + (uint64_t)off, tmp, (size_t)n);
    *out_next = (int32_t)((uint64_t)off + (uint64_t)n);
    return IBX_OK;
}
IBX_INLINE int32_t ibx_write_i32_dec_unchecked(uint8_t *ptr, int64_t off, int32_t v) {
    char tmp[16];
    uint32_t n = ibx_fmt_i32_buf(v, tmp);
    memcpy(ptr + (uint64_t)off, tmp, (size_t)n);
    return (int32_t)((uint64_t)off + (uint64_t)n);
}
IBX_INLINE uint32_t ibx_fmt_u32_buf(uint32_t mag, char *out) {
    char rev[16];
    uint32_t rlen = 0u;
    if (mag == 0u) {
        out[0] = '0';
        return 1u;
    }
    while (mag > 0u) {
        rev[rlen++] = (char)('0' + (mag % 10u));
        mag /= 10u;
    }
    uint32_t pos = 0u;
    while (rlen > 0u) {
        out[pos++] = rev[--rlen];
    }
    return pos;
}
IBX_INLINE uint32_t ibx_write_u32_dec(
    uint8_t *ptr, uint32_t len, int64_t off, uint32_t v,
    int32_t *out_next, const char **ibx_msg
) {
    char tmp[16];
    uint32_t n = ibx_fmt_u32_buf(v, tmp);
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off + (uint64_t)n > (uint64_t)len)) {
        IBX_RET_TRAP(IBX_TRAP_BOUNDS, "buffer write out of bounds");
    }
    memcpy(ptr + (uint64_t)off, tmp, (size_t)n);
    *out_next = (int32_t)((uint64_t)off + (uint64_t)n);
    return IBX_OK;
}
IBX_INLINE int32_t ibx_write_u32_dec_unchecked(uint8_t *ptr, int64_t off, uint32_t v) {
    char tmp[16];
    uint32_t n = ibx_fmt_u32_buf(v, tmp);
    memcpy(ptr + (uint64_t)off, tmp, (size_t)n);
    return (int32_t)((uint64_t)off + (uint64_t)n);
}
IBX_INLINE uint64_t ibx_json_str_len(const uint8_t *src, uint32_t src_len) {
    uint64_t need = UINT64_C(2);
    uint32_t i = 0u;
    while (i < src_len) {
        uint8_t b0 = src[i];
        if (b0 < 0x80u) {
            if (b0 == 0x22u || b0 == 0x5cu || b0 == 0x08u || b0 == 0x0cu ||
                b0 == 0x0au || b0 == 0x0du || b0 == 0x09u) {
                need += UINT64_C(2);
            } else if (b0 < 0x20u) {
                need += UINT64_C(6);
            } else {
                need += UINT64_C(1);
            }
            i += 1u;
        } else if (b0 >= 0xc2u && b0 <= 0xdfu) {
            if (i + 1u < src_len && (src[i + 1u] & 0xc0u) == 0x80u) {
                need += UINT64_C(2);
                i += 2u;
            } else {
                need += UINT64_C(3);
                i += 1u;
            }
        } else if (b0 >= 0xe0u && b0 <= 0xefu) {
            uint8_t lo = (b0 == 0xe0u) ? 0xa0u : 0x80u;
            uint8_t hi = (b0 == 0xedu) ? 0x9fu : 0xbfu;
            if (i + 2u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi && (src[i + 2u] & 0xc0u) == 0x80u) {
                need += UINT64_C(3);
                i += 3u;
            } else if (i + 1u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi) {
                need += UINT64_C(3);
                i += 2u;
            } else {
                need += UINT64_C(3);
                i += 1u;
            }
        } else if (b0 >= 0xf0u && b0 <= 0xf4u) {
            uint8_t lo = (b0 == 0xf0u) ? 0x90u : 0x80u;
            uint8_t hi = (b0 == 0xf4u) ? 0x8fu : 0xbfu;
            if (i + 3u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi &&
                (src[i + 2u] & 0xc0u) == 0x80u && (src[i + 3u] & 0xc0u) == 0x80u) {
                need += UINT64_C(4);
                i += 4u;
            } else if (i + 2u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi && (src[i + 2u] & 0xc0u) == 0x80u) {
                need += UINT64_C(3);
                i += 3u;
            } else if (i + 1u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi) {
                need += UINT64_C(3);
                i += 2u;
            } else {
                need += UINT64_C(3);
                i += 1u;
            }
        } else {
            need += UINT64_C(3);
            i += 1u;
        }
    }
    return need;
}
IBX_INLINE int32_t ibx_write_json_str_unchecked(
    uint8_t *ptr, int64_t off, const uint8_t *src, uint32_t src_len
) {
    static const uint8_t hex[16] = {
        '0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f'
    };
    uint64_t p = (uint64_t)off;
    ptr[p++] = 0x22u;
    uint32_t i = 0u;
    while (i < src_len) {
        uint8_t b0 = src[i];
        if (b0 < 0x80u) {
            if (b0 == 0x22u) { ptr[p++] = 0x5cu; ptr[p++] = 0x22u; }
            else if (b0 == 0x5cu) { ptr[p++] = 0x5cu; ptr[p++] = 0x5cu; }
            else if (b0 == 0x08u) { ptr[p++] = 0x5cu; ptr[p++] = 'b'; }
            else if (b0 == 0x0cu) { ptr[p++] = 0x5cu; ptr[p++] = 'f'; }
            else if (b0 == 0x0au) { ptr[p++] = 0x5cu; ptr[p++] = 'n'; }
            else if (b0 == 0x0du) { ptr[p++] = 0x5cu; ptr[p++] = 'r'; }
            else if (b0 == 0x09u) { ptr[p++] = 0x5cu; ptr[p++] = 't'; }
            else if (b0 < 0x20u) {
                ptr[p++] = 0x5cu; ptr[p++] = 'u'; ptr[p++] = '0'; ptr[p++] = '0';
                ptr[p++] = hex[(b0 >> 4) & 0xfu]; ptr[p++] = hex[b0 & 0xfu];
            } else { ptr[p++] = b0; }
            i += 1u;
        } else if (b0 >= 0xc2u && b0 <= 0xdfu) {
            if (i + 1u < src_len && (src[i + 1u] & 0xc0u) == 0x80u) {
                ptr[p++] = b0; ptr[p++] = src[i + 1u]; i += 2u;
            } else {
                ptr[p++] = 0xefu; ptr[p++] = 0xbfu; ptr[p++] = 0xbdu; i += 1u;
            }
        } else if (b0 >= 0xe0u && b0 <= 0xefu) {
            uint8_t lo = (b0 == 0xe0u) ? 0xa0u : 0x80u;
            uint8_t hi = (b0 == 0xedu) ? 0x9fu : 0xbfu;
            if (i + 2u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi && (src[i + 2u] & 0xc0u) == 0x80u) {
                ptr[p++] = b0; ptr[p++] = src[i + 1u]; ptr[p++] = src[i + 2u]; i += 3u;
            } else if (i + 1u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi) {
                ptr[p++] = 0xefu; ptr[p++] = 0xbfu; ptr[p++] = 0xbdu; i += 2u;
            } else {
                ptr[p++] = 0xefu; ptr[p++] = 0xbfu; ptr[p++] = 0xbdu; i += 1u;
            }
        } else if (b0 >= 0xf0u && b0 <= 0xf4u) {
            uint8_t lo = (b0 == 0xf0u) ? 0x90u : 0x80u;
            uint8_t hi = (b0 == 0xf4u) ? 0x8fu : 0xbfu;
            if (i + 3u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi &&
                (src[i + 2u] & 0xc0u) == 0x80u && (src[i + 3u] & 0xc0u) == 0x80u) {
                ptr[p++] = b0; ptr[p++] = src[i + 1u]; ptr[p++] = src[i + 2u]; ptr[p++] = src[i + 3u]; i += 4u;
            } else if (i + 2u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi && (src[i + 2u] & 0xc0u) == 0x80u) {
                ptr[p++] = 0xefu; ptr[p++] = 0xbfu; ptr[p++] = 0xbdu; i += 3u;
            } else if (i + 1u < src_len && src[i + 1u] >= lo && src[i + 1u] <= hi) {
                ptr[p++] = 0xefu; ptr[p++] = 0xbfu; ptr[p++] = 0xbdu; i += 2u;
            } else {
                ptr[p++] = 0xefu; ptr[p++] = 0xbfu; ptr[p++] = 0xbdu; i += 1u;
            }
        } else {
            ptr[p++] = 0xefu; ptr[p++] = 0xbfu; ptr[p++] = 0xbdu; i += 1u;
        }
    }
    ptr[p++] = 0x22u;
    return (int32_t)p;
}
IBX_INLINE uint32_t ibx_write_json_str(
    uint8_t *ptr, uint32_t len, int64_t off,
    const uint8_t *src_ptr, uint32_t src_len,
    int32_t *out_next, const char **ibx_msg
) {
    uint64_t need = ibx_json_str_len(src_ptr, src_len);
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off > (uint64_t)len || need > (uint64_t)len - (uint64_t)off)) {
        IBX_RET_TRAP(IBX_TRAP_BOUNDS, "buffer write out of bounds");
    }
    *out_next = ibx_write_json_str_unchecked(ptr, off, src_ptr, src_len);
    return IBX_OK;
}
"#;

const IBX_SCHUBFACH_BODY_C: &str = r#"IBX_INLINE uint64_t ibx_sf_rop(uint64_t g1, uint64_t g0, uint64_t cp) {
    uint64_t x1, x0, y1, y0;
    ibx_umul128(g0, cp, &x1, &x0);
    ibx_umul128(g1, cp, &y1, &y0);
    uint64_t z0 = y0 + x1;
    uint64_t z1 = y1 + (z0 < y0 ? UINT64_C(1) : UINT64_C(0));
    return (z1 << 1) | (z0 > UINT64_C(1) ? UINT64_C(1) : UINT64_C(0));
}
IBX_INLINE int32_t ibx_sf_floor_log10_pow2(int32_t e) {
    int64_t p = (int64_t)e * INT64_C(315653);
    return (int32_t)(p >= 0 ? (p >> 20) : -((-p + ((INT64_C(1) << 20) - 1)) >> 20));
}
IBX_INLINE int32_t ibx_sf_floor_log10_pow2_43(int32_t e) {
    int64_t p = (int64_t)e * INT64_C(315653) - INT64_C(131008);
    return (int32_t)(p >= 0 ? (p >> 20) : -((-p + ((INT64_C(1) << 20) - 1)) >> 20));
}
IBX_INLINE int32_t ibx_sf_floor_log2_pow10(int32_t e) {
    int64_t p = (int64_t)e * INT64_C(1741647);
    return (int32_t)(p >= 0 ? (p >> 19) : -((-p + ((INT64_C(1) << 19) - 1)) >> 19));
}
IBX_INLINE uint32_t ibx_fmt_f64_buf(double v, char *out) {
    if (isnan(v)) { memcpy(out, "NaN", 3); return 3u; }
    if (isinf(v)) {
        if (v < 0.0) { memcpy(out, "-Infinity", 9); return 9u; }
        memcpy(out, "Infinity", 8); return 8u;
    }
    if (v == 0.0) { out[0] = '0'; return 1u; }
    uint32_t pos = 0u;
    if (v < 0.0) { out[pos++] = '-'; v = -v; }
    uint64_t bits = 0u;
    memcpy(&bits, &v, sizeof(bits));
    uint32_t raw_exp = (uint32_t)((bits >> 52) & UINT64_C(0x7ff));
    uint64_t raw_mant = bits & ((UINT64_C(1) << 52) - UINT64_C(1));
    int32_t q;
    uint64_t c;
    int regular;
    if (raw_exp != 0u) {
        q = (int32_t)raw_exp - 1075;
        c = (UINT64_C(1) << 52) | raw_mant;
        regular = (raw_mant != 0u) || (raw_exp == 1u);
    } else {
        q = -1074;
        c = raw_mant;
        regular = 1;
    }
    uint64_t out_even = ((c & UINT64_C(1)) == 0u) ? UINT64_C(0) : UINT64_C(1);
    uint64_t cb = c << 2;
    uint64_t cbr = cb + UINT64_C(2);
    uint64_t cbl = regular ? (cb - UINT64_C(2)) : (cb - UINT64_C(1));
    int32_t k = regular ? ibx_sf_floor_log10_pow2(q) : ibx_sf_floor_log10_pow2_43(q);
    int32_t h = q + ibx_sf_floor_log2_pow10(-k) + 1;
    uint32_t gidx = (uint32_t)(-k + 292);
    uint64_t g1 = ibx_sf_g[gidx][0];
    uint64_t g0 = ibx_sf_g[gidx][1];
    uint64_t vb = ibx_sf_rop(g1, g0, cb << (uint32_t)h);
    uint64_t vbl = ibx_sf_rop(g1, g0, cbl << (uint32_t)h);
    uint64_t vbr = ibx_sf_rop(g1, g0, cbr << (uint32_t)h);
    uint64_t lower = vbl + out_even;
    uint64_t upper = vbr - out_even;
    uint64_t s = vb >> 2;
    uint64_t chosen = 0u;
    int done = 0;
    if (s >= UINT64_C(10)) {
        uint64_t sp10 = UINT64_C(10) * (s / UINT64_C(10));
        int upin = (lower <= (sp10 << 2));
        int wpin = (((sp10 + UINT64_C(10)) << 2) <= upper);
        if (upin != wpin) {
            chosen = upin ? sp10 : (sp10 + UINT64_C(10));
            done = 1;
        }
    }
    if (!done) {
        int uin = (lower <= (s << 2));
        int win = (((s + UINT64_C(1)) << 2) <= upper);
        if (uin != win) {
            chosen = uin ? s : (s + UINT64_C(1));
        } else {
            uint64_t mid = (s << 2) + UINT64_C(2);
            if (vb < mid || (vb == mid && (s & UINT64_C(1)) == 0u)) {
                chosen = s;
            } else {
                chosen = s + UINT64_C(1);
            }
        }
    }
    while ((chosen % UINT64_C(10)) == 0u) {
        chosen /= UINT64_C(10);
        k += 1;
    }
    char rev[24];
    int32_t dlen = 0;
    while (chosen > 0u) {
        rev[dlen++] = (char)('0' + (chosen % UINT64_C(10)));
        chosen /= UINT64_C(10);
    }
    char digits[24];
    for (int32_t i = 0; i < dlen; i++) {
        digits[i] = rev[dlen - 1 - i];
    }
    int32_t n = dlen + k;
    int32_t exp = n - 1;
    if (dlen <= n && n <= 21) {
        for (int32_t i = 0; i < dlen; i++) out[pos++] = digits[i];
        for (int32_t i = dlen; i < n; i++) out[pos++] = '0';
    } else if (0 < n && n <= 21) {
        for (int32_t i = 0; i < n; i++) out[pos++] = digits[i];
        out[pos++] = '.';
        for (int32_t i = n; i < dlen; i++) out[pos++] = digits[i];
    } else if (-6 < n && n <= 0) {
        out[pos++] = '0';
        out[pos++] = '.';
        for (int32_t i = 0; i < -n; i++) out[pos++] = '0';
        for (int32_t i = 0; i < dlen; i++) out[pos++] = digits[i];
    } else {
        out[pos++] = digits[0];
        if (dlen > 1) {
            out[pos++] = '.';
            for (int32_t i = 1; i < dlen; i++) out[pos++] = digits[i];
        }
        out[pos++] = 'e';
        out[pos++] = exp >= 0 ? '+' : '-';
        int32_t ae = exp >= 0 ? exp : -exp;
        char eb[8];
        int32_t el = 0;
        if (ae == 0) { eb[el++] = '0'; }
        while (ae > 0) { eb[el++] = (char)('0' + (ae % 10)); ae /= 10; }
        while (el > 0) out[pos++] = eb[--el];
    }
    return pos;
}
IBX_INLINE uint32_t ibx_write_f64_dec(
    uint8_t *ptr, uint32_t len, int64_t off, double v,
    int32_t *out_next, const char **ibx_msg
) {
    char tmp[32];
    uint32_t n = ibx_fmt_f64_buf(v, tmp);
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off + (uint64_t)n > (uint64_t)len)) {
        IBX_RET_TRAP(IBX_TRAP_BOUNDS, "buffer write out of bounds");
    }
    memcpy(ptr + (uint64_t)off, tmp, (size_t)n);
    *out_next = (int32_t)((uint64_t)off + (uint64_t)n);
    return IBX_OK;
}
IBX_INLINE int32_t ibx_write_f64_dec_unchecked(uint8_t *ptr, int64_t off, double v) {
    char tmp[32];
    uint32_t n = ibx_fmt_f64_buf(v, tmp);
    memcpy(ptr + (uint64_t)off, tmp, (size_t)n);
    return (int32_t)((uint64_t)off + (uint64_t)n);
}
"#;

/// Detect whether `module` uses `writeBytes`/`writeI32Dec` (`basic`) or `writeF64Dec` (`f64_fmt`).
pub(crate) fn module_uses_buf_format(module: &crate::ir::Module) -> (bool, bool) {
    use crate::ir::{BufFormatKind, Expr, ExprKind, Stmt};
    let mut basic = false;
    let mut f64_fmt = false;
    fn scan_expr(e: &Expr, basic: &mut bool, f64_fmt: &mut bool) {
        match &e.kind {
            ExprKind::BufFormatWrite {
                kind,
                buf,
                offset,
                value,
                ..
            } => {
                match kind {
                    BufFormatKind::Bytes
                    | BufFormatKind::I32Dec
                    | BufFormatKind::U32Dec
                    | BufFormatKind::JsonStr => *basic = true,
                    BufFormatKind::F64Dec => *f64_fmt = true,
                }
                scan_expr(buf, basic, f64_fmt);
                scan_expr(offset, basic, f64_fmt);
                scan_expr(value, basic, f64_fmt);
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::Wrap64Bin { left, right, .. }
            | ExprKind::IndexGet { buf: left, index: right, .. }
            | ExprKind::SlabAtField { slab: left, index: right, .. }
            | ExprKind::SlabRowRev { slab: left, index: right, .. }
            | ExprKind::ValueArrayPush { arr: left, value: right }
            | ExprKind::BinaryRead { buf: left, offset: right, .. }
            | ExprKind::SimdLoad { buf: left, index: right, .. } => {
                scan_expr(left, basic, f64_fmt);
                scan_expr(right, basic, f64_fmt);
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
            | ExprKind::FixedArrayRepeat { fill: arg, .. }
            | ExprKind::FixedArrayInit { body: arg, .. }
            | ExprKind::Old(arg)
            | ExprKind::RangedCheck { expr: arg, .. } => scan_expr(arg, basic, f64_fmt),
            ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
            | ExprKind::StrSlice { base: a, start: b, end: c, .. }
            | ExprKind::Subarray { base: a, start: b, end: c, .. }
            | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
            | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
            | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. }
            | ExprKind::Quantifier { lo: a, hi: b, body: c, .. } => {
                scan_expr(a, basic, f64_fmt);
                scan_expr(b, basic, f64_fmt);
                scan_expr(c, basic, f64_fmt);
            }
            ExprKind::Call { args, .. }
            | ExprKind::CallParam { args, .. }
            | ExprKind::Closure { captures: args, .. }
            | ExprKind::Math { args, .. }
            | ExprKind::FloatBits { args, .. }
            | ExprKind::StrOp { args, .. }
            | ExprKind::StructLit { fields: args, .. }
            | ExprKind::UnionLit { fields: args, .. }
            | ExprKind::FixedArrayLit { elems: args, .. }
            | ExprKind::SimdOp { args, .. } => {
                for a in args {
                    scan_expr(a, basic, f64_fmt);
                }
            }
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
            | ExprKind::ComptimeTable { .. }
            | ExprKind::FnRef(_)
            | ExprKind::ResultVal => {}
        }
    }
    fn scan_stmts(stmts: &[Stmt], basic: &mut bool, f64_fmt: &mut bool) {
        for s in stmts {
            match s {
                Stmt::Let { init: e, .. }
                | Stmt::Assign { value: e, .. }
                | Stmt::ExprStmt { expr: e, .. }
                | Stmt::Return { value: Some(e), .. }
                | Stmt::Fail { code: e, .. } => scan_expr(e, basic, f64_fmt),
                Stmt::IndexAssign { buf: a, index: b, value: c, .. }
                | Stmt::BinaryWrite { buf: a, offset: b, value: c, .. }
                | Stmt::SimdStore { buf: a, index: b, value: c, .. }
                | Stmt::Sha256CompressBlock { state: a, src: b, offset: c, .. } => {
                    scan_expr(a, basic, f64_fmt);
                    scan_expr(b, basic, f64_fmt);
                    scan_expr(c, basic, f64_fmt);
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    scan_expr(cond, basic, f64_fmt);
                    scan_stmts(then_body, basic, f64_fmt);
                    scan_stmts(else_body, basic, f64_fmt);
                }
                Stmt::While { cond, body, .. } => {
                    scan_expr(cond, basic, f64_fmt);
                    scan_stmts(body, basic, f64_fmt);
                }
                Stmt::ForCounted(cf) => {
                    scan_expr(&cf.init, basic, f64_fmt);
                    scan_expr(&cf.limit, basic, f64_fmt);
                    scan_stmts(&cf.body, basic, f64_fmt);
                }
                Stmt::SwitchUnion { arms, default_body, .. } => {
                    for a in arms {
                        scan_stmts(&a.body, basic, f64_fmt);
                    }
                    scan_stmts(default_body, basic, f64_fmt);
                }
                Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                    scan_expr(scrutinee, basic, f64_fmt);
                    for (_, b) in arms {
                        scan_stmts(b, basic, f64_fmt);
                    }
                    scan_stmts(default_body, basic, f64_fmt);
                }
                Stmt::Print { args, .. } => {
                    for a in args {
                        scan_expr(a, basic, f64_fmt);
                    }
                }
                _ => {}
            }
        }
    }
    for f in &module.functions {
        scan_stmts(&f.body, &mut basic, &mut f64_fmt);
    }
    for g in &module.globals {
        scan_expr(&g.init, &mut basic, &mut f64_fmt);
    }
    (basic, f64_fmt)
}

/// Exact RFC 8259 + WHATWG UTF-8 U+FFFD replacement quoted JSON string byte length
/// for compile-time `BytesLit` arguments (`LLP 0020.018 §3.1`).
/// @ref LLP 0020.018#31-verifier--bufformatwrite-core-extensions — exact static JsonStr width
pub(crate) fn json_escaped_byte_len_const(bytes: &[u8]) -> usize {
    let mut len = 2usize;
    let n = bytes.len();
    let mut i = 0usize;
    while i < n {
        let b0 = bytes[i];
        if b0 < 0x80 {
            len += match b0 {
                b'"' | b'\\' | 0x08 | 0x0C | 0x0A | 0x0D | 0x09 => 2,
                0x00..=0x1F => 6,
                _ => 1,
            };
            i += 1;
        } else if (0xC2..=0xDF).contains(&b0) {
            if i + 1 < n && (bytes[i + 1] & 0xC0) == 0x80 {
                len += 2;
                i += 2;
            } else {
                len += 3;
                i += 1;
            }
        } else if (0xE0..=0xEF).contains(&b0) {
            let lo = if b0 == 0xE0 { 0xA0 } else { 0x80 };
            let hi = if b0 == 0xED { 0x9F } else { 0xBF };
            if i + 2 < n && (lo..=hi).contains(&bytes[i + 1]) && (bytes[i + 2] & 0xC0) == 0x80 {
                len += 3;
                i += 3;
            } else if i + 1 < n && (lo..=hi).contains(&bytes[i + 1]) {
                len += 3;
                i += 2;
            } else {
                len += 3;
                i += 1;
            }
        } else if (0xF0..=0xF4).contains(&b0) {
            let lo = if b0 == 0xF0 { 0x90 } else { 0x80 };
            let hi = if b0 == 0xF4 { 0x8F } else { 0xBF };
            if i + 3 < n
                && (lo..=hi).contains(&bytes[i + 1])
                && (bytes[i + 2] & 0xC0) == 0x80
                && (bytes[i + 3] & 0xC0) == 0x80
            {
                len += 4;
                i += 4;
            } else if i + 2 < n && (lo..=hi).contains(&bytes[i + 1]) && (bytes[i + 2] & 0xC0) == 0x80 {
                len += 3;
                i += 3;
            } else if i + 1 < n && (lo..=hi).contains(&bytes[i + 1]) {
                len += 3;
                i += 2;
            } else {
                len += 3;
                i += 1;
            }
        } else {
            len += 3;
            i += 1;
        }
    }
    len
}

/// Pure-JS bit-exact RFC 8259 + WHATWG U+FFFD replacement `__ibxWriteJsonStr` helper
/// (matches `ibx_write_json_str` and `@ibex/prelude` `writeJsonStr` byte-for-byte).
pub(crate) const IBX_WRITE_JSON_STR_JS: &str = r#"function __ibxWriteJsonStr(b, o, s) {
  const n = s.length;
  let need = 2;
  for (let i = 0; i < n; ) {
    const b0 = s[i];
    if (b0 < 0x80) {
      if (b0 === 0x22 || b0 === 0x5c || b0 === 0x08 || b0 === 0x0c || b0 === 0x0a || b0 === 0x0d || b0 === 0x09) need += 2;
      else if (b0 < 0x20) need += 6;
      else need += 1;
      i += 1;
    } else if (b0 >= 0xc2 && b0 <= 0xdf) {
      if (i + 1 < n && (s[i + 1] & 0xc0) === 0x80) { need += 2; i += 2; } else { need += 3; i += 1; }
    } else if (b0 >= 0xe0 && b0 <= 0xef) {
      const lo = b0 === 0xe0 ? 0xa0 : 0x80, hi = b0 === 0xed ? 0x9f : 0xbf;
      if (i + 2 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80) { need += 3; i += 3; }
      else if (i + 1 < n && s[i + 1] >= lo && s[i + 1] <= hi) { need += 3; i += 2; }
      else { need += 3; i += 1; }
    } else if (b0 >= 0xf0 && b0 <= 0xf4) {
      const lo = b0 === 0xf0 ? 0x90 : 0x80, hi = b0 === 0xf4 ? 0x8f : 0xbf;
      if (i + 3 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80 && (s[i + 3] & 0xc0) === 0x80) { need += 4; i += 4; }
      else if (i + 2 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80) { need += 3; i += 3; }
      else if (i + 1 < n && s[i + 1] >= lo && s[i + 1] <= hi) { need += 3; i += 2; }
      else { need += 3; i += 1; }
    } else { need += 3; i += 1; }
  }
  if (!Number.isInteger(o) || o < 0 || o > b.length || need > b.length - o) __ibxTrap("buffer write out of bounds");
  let p = o;
  b[p++] = 0x22;
  for (let i = 0; i < n; ) {
    const b0 = s[i];
    if (b0 < 0x80) {
      if (b0 === 0x22) { b[p++] = 0x5c; b[p++] = 0x22; }
      else if (b0 === 0x5c) { b[p++] = 0x5c; b[p++] = 0x5c; }
      else if (b0 === 0x08) { b[p++] = 0x5c; b[p++] = 98; }
      else if (b0 === 0x0c) { b[p++] = 0x5c; b[p++] = 102; }
      else if (b0 === 0x0a) { b[p++] = 0x5c; b[p++] = 110; }
      else if (b0 === 0x0d) { b[p++] = 0x5c; b[p++] = 114; }
      else if (b0 === 0x09) { b[p++] = 0x5c; b[p++] = 116; }
      else if (b0 < 0x20) {
        b[p++] = 0x5c; b[p++] = 117; b[p++] = 48; b[p++] = 48;
        const hi = (b0 >> 4) & 0xf, lo = b0 & 0xf;
        b[p++] = hi < 10 ? 48 + hi : 87 + hi;
        b[p++] = lo < 10 ? 48 + lo : 87 + lo;
      } else { b[p++] = b0; }
      i += 1;
    } else if (b0 >= 0xc2 && b0 <= 0xdf) {
      if (i + 1 < n && (s[i + 1] & 0xc0) === 0x80) { b[p++] = b0; b[p++] = s[i + 1]; i += 2; }
      else { b[p++] = 0xef; b[p++] = 0xbf; b[p++] = 0xbd; i += 1; }
    } else if (b0 >= 0xe0 && b0 <= 0xef) {
      const lo = b0 === 0xe0 ? 0xa0 : 0x80, hi = b0 === 0xed ? 0x9f : 0xbf;
      if (i + 2 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80) { b[p++] = b0; b[p++] = s[i + 1]; b[p++] = s[i + 2]; i += 3; }
      else if (i + 1 < n && s[i + 1] >= lo && s[i + 1] <= hi) { b[p++] = 0xef; b[p++] = 0xbf; b[p++] = 0xbd; i += 2; }
      else { b[p++] = 0xef; b[p++] = 0xbf; b[p++] = 0xbd; i += 1; }
    } else if (b0 >= 0xf0 && b0 <= 0xf4) {
      const lo = b0 === 0xf0 ? 0x90 : 0x80, hi = b0 === 0xf4 ? 0x8f : 0xbf;
      if (i + 3 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80 && (s[i + 3] & 0xc0) === 0x80) { b[p++] = b0; b[p++] = s[i + 1]; b[p++] = s[i + 2]; b[p++] = s[i + 3]; i += 4; }
      else if (i + 2 < n && s[i + 1] >= lo && s[i + 1] <= hi && (s[i + 2] & 0xc0) === 0x80) { b[p++] = 0xef; b[p++] = 0xbf; b[p++] = 0xbd; i += 3; }
      else if (i + 1 < n && s[i + 1] >= lo && s[i + 1] <= hi) { b[p++] = 0xef; b[p++] = 0xbf; b[p++] = 0xbd; i += 2; }
      else { b[p++] = 0xef; b[p++] = 0xbf; b[p++] = 0xbd; i += 1; }
    } else { b[p++] = 0xef; b[p++] = 0xbf; b[p++] = 0xbd; i += 1; }
  }
  b[p++] = 0x22;
  return p | 0;
}
"#;

/// Emit C11 code for `ExprKind::BufFormatWrite` (extracted from `emit_c_expr.rs` to stay under the
/// 1,500-line file cap).
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_c_buf_format_write(
    out: &mut String,
    indent: &str,
    res: &str,
    st: &str,
    kind: crate::ir::BufFormatKind,
    unchk: bool,
    bv: &str,
    o64: &str,
    vv: &str,
) {
    use crate::ir::BufFormatKind;
    use std::fmt::Write as _;
    match (kind, unchk) {
        (BufFormatKind::Bytes, true) => {
            let _ = writeln!(out, "{indent}int32_t {res} = ibx_write_bytes_unchecked(({bv}).ptr, {o64}, ({vv}).ptr, ({vv}).len);");
        }
        (BufFormatKind::Bytes, false) => {
            let _ = writeln!(out, "{indent}int32_t {res} = 0;");
            let _ = writeln!(out, "{indent}uint32_t {st} = ibx_write_bytes(({bv}).ptr, ({bv}).len, {o64}, ({vv}).ptr, ({vv}).len, &{res}, ibx_msg);");
            let _ = writeln!(out, "{indent}if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        }
        (BufFormatKind::I32Dec, true) => {
            let _ = writeln!(out, "{indent}int32_t {res} = ibx_write_i32_dec_unchecked(({bv}).ptr, {o64}, (int32_t)({vv}));");
        }
        (BufFormatKind::I32Dec, false) => {
            let _ = writeln!(out, "{indent}int32_t {res} = 0;");
            let _ = writeln!(out, "{indent}uint32_t {st} = ibx_write_i32_dec(({bv}).ptr, ({bv}).len, {o64}, (int32_t)({vv}), &{res}, ibx_msg);");
            let _ = writeln!(out, "{indent}if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        }
        (BufFormatKind::U32Dec, true) => {
            let _ = writeln!(out, "{indent}int32_t {res} = ibx_write_u32_dec_unchecked(({bv}).ptr, {o64}, (uint32_t)({vv}));");
        }
        (BufFormatKind::U32Dec, false) => {
            let _ = writeln!(out, "{indent}int32_t {res} = 0;");
            let _ = writeln!(out, "{indent}uint32_t {st} = ibx_write_u32_dec(({bv}).ptr, ({bv}).len, {o64}, (uint32_t)({vv}), &{res}, ibx_msg);");
            let _ = writeln!(out, "{indent}if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        }
        (BufFormatKind::F64Dec, true) => {
            let _ = writeln!(out, "{indent}int32_t {res} = ibx_write_f64_dec_unchecked(({bv}).ptr, {o64}, (double)({vv}));");
        }
        (BufFormatKind::F64Dec, false) => {
            let _ = writeln!(out, "{indent}int32_t {res} = 0;");
            let _ = writeln!(out, "{indent}uint32_t {st} = ibx_write_f64_dec(({bv}).ptr, ({bv}).len, {o64}, (double)({vv}), &{res}, ibx_msg);");
            let _ = writeln!(out, "{indent}if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        }
        (BufFormatKind::JsonStr, true) => {
            let _ = writeln!(out, "{indent}int32_t {res} = ibx_write_json_str_unchecked(({bv}).ptr, {o64}, ({vv}).ptr, ({vv}).len);");
        }
        (BufFormatKind::JsonStr, false) => {
            let _ = writeln!(out, "{indent}int32_t {res} = 0;");
            let _ = writeln!(out, "{indent}uint32_t {st} = ibx_write_json_str(({bv}).ptr, ({bv}).len, {o64}, ({vv}).ptr, ({vv}).len, &{res}, ibx_msg);");
            let _ = writeln!(out, "{indent}if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
        }
    }
}
