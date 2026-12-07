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
struct BigUInt(Vec<u32>);

impl BigUInt {
    fn from_u32(v: u32) -> Self {
        if v == 0 {
            Self(Vec::new())
        } else {
            Self(vec![v])
        }
    }

    fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    fn mul_small(&mut self, m: u32) {
        let mut carry = 0u64;
        for limb in &mut self.0 {
            let p = (*limb as u64) * (m as u64) + carry;
            *limb = p as u32;
            carry = p >> 32;
        }
        if carry != 0 {
            self.0.push(carry as u32);
        }
    }

    fn shl(&mut self, bits: usize) {
        if self.0.is_empty() || bits == 0 {
            return;
        }
        let word_shift = bits / 32;
        let bit_shift = bits % 32;
        if bit_shift != 0 {
            let mut carry = 0u32;
            for limb in &mut self.0 {
                let next_carry = *limb >> (32 - bit_shift);
                *limb = (*limb << bit_shift) | carry;
                carry = next_carry;
            }
            if carry != 0 {
                self.0.push(carry);
            }
        }
        if word_shift != 0 {
            let mut out = vec![0u32; word_shift];
            out.append(&mut self.0);
            self.0 = out;
        }
    }

    fn shr(&mut self, bits: usize) {
        let word_shift = bits / 32;
        if word_shift >= self.0.len() {
            self.0.clear();
            return;
        }
        self.0.drain(..word_shift);
        let bit_shift = bits % 32;
        if bit_shift != 0 {
            let mut carry = 0u32;
            for limb in self.0.iter_mut().rev() {
                let next_carry = *limb << (32 - bit_shift);
                *limb = (*limb >> bit_shift) | carry;
                carry = next_carry;
            }
            self.trim();
        }
    }

    fn cmp_big(&self, other: &Self) -> std::cmp::Ordering {
        let a_len = self.0.len();
        let b_len = other.0.len();
        if a_len != b_len {
            return a_len.cmp(&b_len);
        }
        for i in (0..a_len).rev() {
            if self.0[i] != other.0[i] {
                return self.0[i].cmp(&other.0[i]);
            }
        }
        std::cmp::Ordering::Equal
    }

    fn sub_in_place(&mut self, other: &Self) {
        let mut borrow = 0i64;
        for i in 0..self.0.len() {
            let av = self.0[i] as i64;
            let bv = other.0.get(i).copied().unwrap_or(0) as i64;
            let mut diff = av - bv - borrow;
            if diff < 0 {
                diff += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            self.0[i] = diff as u32;
        }
        self.trim();
    }

    fn bit_len(&self) -> usize {
        match self.0.last() {
            None => 0,
            Some(&top) => (self.0.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
        }
    }

    fn div_floor(&self, denom: &Self) -> Self {
        if self.cmp_big(denom) == std::cmp::Ordering::Less {
            return Self::from_u32(0);
        }
        let mut rem = Self(self.0.clone());
        let shift = rem.bit_len() - denom.bit_len();
        let mut d = Self(denom.0.clone());
        d.shl(shift);
        let mut q = vec![0u32; shift / 32 + 1];
        for bit in (0..=shift).rev() {
            if rem.cmp_big(&d) != std::cmp::Ordering::Less {
                rem.sub_in_place(&d);
                q[bit / 32] |= 1u32 << (bit % 32);
            }
            d.shr(1);
        }
        let mut out = Self(q);
        out.trim();
        out
    }

    fn to_u128(&self) -> u128 {
        let mut v = 0u128;
        for (i, &limb) in self.0.iter().take(4).enumerate() {
            v |= (limb as u128) << (i * 32);
        }
        v
    }
}

fn pow10_big(exp: usize) -> BigUInt {
    let mut x = BigUInt::from_u32(1);
    for _ in 0..exp {
        x.mul_small(10);
    }
    x
}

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
"#;

const IBX_SCHUBFACH_BODY_C: &str = r#"IBX_INLINE void ibx_umul128(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo) {
    uint64_t a0 = (uint32_t)a, a1 = a >> 32;
    uint64_t b0 = (uint32_t)b, b1 = b >> 32;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid1 = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    *lo = (p00 & UINT64_C(0xffffffff)) | (mid1 << 32);
    *hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid1 >> 32);
}
IBX_INLINE uint64_t ibx_sf_rop(uint64_t g1, uint64_t g0, uint64_t cp) {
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
                    BufFormatKind::Bytes | BufFormatKind::I32Dec => *basic = true,
                    BufFormatKind::F64Dec => *f64_fmt = true,
                }
                scan_expr(buf, basic, f64_fmt);
                scan_expr(offset, basic, f64_fmt);
                scan_expr(value, basic, f64_fmt);
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::IndexGet { buf: left, index: right, .. }
            | ExprKind::SlabAtField { slab: left, index: right, .. }
            | ExprKind::SlabRowRev { slab: left, index: right, .. }
            | ExprKind::ValueArrayPush { arr: left, value: right }
            | ExprKind::BinaryRead { buf: left, offset: right, .. } => {
                scan_expr(left, basic, f64_fmt);
                scan_expr(right, basic, f64_fmt);
            }
            ExprKind::Un { arg, .. }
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
            | ExprKind::RangedCheck { expr: arg, .. } => scan_expr(arg, basic, f64_fmt),
            ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
            | ExprKind::StrSlice { base: a, start: b, end: c }
            | ExprKind::Subarray { base: a, start: b, end: c, .. }
            | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
            | ExprKind::Quantifier { lo: a, hi: b, body: c, .. } => {
                scan_expr(a, basic, f64_fmt);
                scan_expr(b, basic, f64_fmt);
                scan_expr(c, basic, f64_fmt);
            }
            ExprKind::Call { args, .. }
            | ExprKind::Math { args, .. }
            | ExprKind::StrOp { args, .. }
            | ExprKind::StructLit { fields: args, .. }
            | ExprKind::UnionLit { fields: args, .. } => {
                for a in args {
                    scan_expr(a, basic, f64_fmt);
                }
            }
            _ => {}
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
                | Stmt::BinaryWrite { buf: a, offset: b, value: c, .. } => {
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
