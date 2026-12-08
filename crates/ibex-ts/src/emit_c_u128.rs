//! Shared arbitrary-precision `BigUInt` table helper and portable 32-bit-limb `ibx_umul128`
//! C11 runtime (zero `__uint128_t`, zero compiler-rt `__multi3`, `-std=c11 -pedantic-errors`
//! and freestanding `wasm32-unknown-unknown -nostdlib` clean).

pub(crate) struct BigUInt(pub(crate) Vec<u32>);

impl BigUInt {
    pub(crate) fn from_u32(v: u32) -> Self {
        if v == 0 {
            Self(Vec::new())
        } else {
            Self(vec![v])
        }
    }

    pub(crate) fn trim(&mut self) {
        while self.0.last() == Some(&0) {
            self.0.pop();
        }
    }

    pub(crate) fn mul_small(&mut self, m: u32) {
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

    pub(crate) fn shl(&mut self, bits: usize) {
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

    pub(crate) fn shr(&mut self, bits: usize) {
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

    pub(crate) fn cmp_big(&self, other: &Self) -> std::cmp::Ordering {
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

    pub(crate) fn sub_in_place(&mut self, other: &Self) {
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

    pub(crate) fn bit_len(&self) -> usize {
        match self.0.last() {
            None => 0,
            Some(&top) => (self.0.len() - 1) * 32 + (32 - top.leading_zeros() as usize),
        }
    }

    pub(crate) fn div_floor(&self, denom: &Self) -> Self {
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

    pub(crate) fn to_u128(&self) -> u128 {
        let mut v = 0u128;
        for (i, &limb) in self.0.iter().take(4).enumerate() {
            v |= (limb as u128) << (i * 32);
        }
        v
    }
}

pub(crate) fn pow10_big(exp: usize) -> BigUInt {
    let mut x = BigUInt::from_u32(1);
    for _ in 0..exp {
        x.mul_small(10);
    }
    x
}


/// Portable 32-bit-limb 64x64->128 unsigned multiplication + safe 64-bit CLZ/CTZ helpers.
/// Emitted once whenever a module uses `writeF64Dec`, `parseF64`, or 64-bit arithmetic.
pub(crate) const IBX_UMUL128_H: &str = r#"#ifndef IBX_UMUL128_DEFINED
#define IBX_UMUL128_DEFINED
IBX_INLINE void ibx_umul128(uint64_t a, uint64_t b, uint64_t *hi, uint64_t *lo) {
    uint64_t a0 = a & UINT64_C(0xffffffff), a1 = a >> 32;
    uint64_t b0 = b & UINT64_C(0xffffffff), b1 = b >> 32;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
#ifdef __wasm32__
    /* Prevent LLVM wasm32 DAGCombiner from re-synthesizing a libcall to __multi3. */
    __asm__("" : "+r"(p00));
#endif
    uint64_t t1 = p10 + (p00 >> 32);
    uint64_t t2 = (t1 & UINT64_C(0xffffffff)) + p01;
    *lo = (p00 & UINT64_C(0xffffffff)) | (t2 << 32);
    *hi = p11 + (t1 >> 32) + (t2 >> 32);
}
IBX_INLINE int32_t ibx_clz64(uint64_t x) {
    if (x == 0u) return 64;
#if defined(__GNUC__) || defined(__clang__)
    return (int32_t)__builtin_clzll(x);
#else
    int32_t n = 0;
    if ((x >> 32) == 0u) { n += 32; x <<= 32; }
    if ((x >> 48) == 0u) { n += 16; x <<= 16; }
    if ((x >> 56) == 0u) { n += 8; x <<= 8; }
    if ((x >> 60) == 0u) { n += 4; x <<= 4; }
    if ((x >> 62) == 0u) { n += 2; x <<= 2; }
    if ((x >> 63) == 0u) { n += 1; }
    return n;
#endif
}
IBX_INLINE int32_t ibx_ctz64(uint64_t x) {
    if (x == 0u) return 64;
#if defined(__GNUC__) || defined(__clang__)
    return (int32_t)__builtin_ctzll(x);
#else
    int32_t n = 0;
    if ((x & UINT64_C(0xffffffff)) == 0u) { n += 32; x >>= 32; }
    if ((x & UINT64_C(0xffff)) == 0u) { n += 16; x >>= 16; }
    if ((x & UINT64_C(0xff)) == 0u) { n += 8; x >>= 8; }
    if ((x & UINT64_C(0xf)) == 0u) { n += 4; x >>= 4; }
    if ((x & UINT64_C(0x3)) == 0u) { n += 2; x >>= 2; }
    if ((x & UINT64_C(0x1)) == 0u) { n += 1; }
    return n;
#endif
}
IBX_INLINE int32_t ibx_popcnt64(uint64_t x) {
#if defined(__GNUC__) || defined(__clang__)
    return (int32_t)__builtin_popcountll(x);
#else
    x = x - ((x >> 1) & UINT64_C(0x5555555555555555));
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2) & UINT64_C(0x3333333333333333));
    x = (x + (x >> 4)) & UINT64_C(0x0f0f0f0f0f0f0f0f);
    return (int32_t)((x * UINT64_C(0x0101010101010101)) >> 56);
#endif
}
#endif
"#;

/// Portable strict ISO C11 64-bit arithmetic, codecs, and canonical IEEE-754 float bit-reinterpretation
/// helpers (`LLP 0020.016`). Zero `__uint128_t`, zero `__multi3`, `-std=c11 -pedantic-errors` &
/// freestanding `wasm32-unknown-unknown -nostdlib` clean.
pub(crate) const IBX_I64_RT_H: &str = r#"#ifndef IBX_I64_RT_DEFINED
#define IBX_I64_RT_DEFINED
IBX_INLINE int64_t ibx_u64_to_i64(uint64_t u) {
    return u < UINT64_C(0x8000000000000000) ? (int64_t)u : (-(int64_t)(~u) - INT64_C(1));
}
IBX_INLINE int64_t ibx_i64_add_wrap(int64_t a, int64_t b) { return ibx_u64_to_i64((uint64_t)a + (uint64_t)b); }
IBX_INLINE int64_t ibx_i64_sub_wrap(int64_t a, int64_t b) { return ibx_u64_to_i64((uint64_t)a - (uint64_t)b); }
IBX_INLINE int64_t ibx_i64_mul_wrap(int64_t a, int64_t b) { return ibx_u64_to_i64((uint64_t)a * (uint64_t)b); }
IBX_INLINE int64_t ibx_i64_shl(int64_t a, uint32_t s) { return ibx_u64_to_i64((uint64_t)a << (s & 63u)); }
IBX_INLINE int64_t ibx_i64_shr(int64_t a, uint32_t s) {
    uint32_t sh = s & 63u;
    if (a >= 0) return (int64_t)((uint64_t)a >> sh);
    return ibx_u64_to_i64(~((~(uint64_t)a) >> sh));
}
IBX_INLINE uint64_t ibx_u64_shl(uint64_t a, uint32_t s) { return a << (s & 63u); }
IBX_INLINE uint64_t ibx_u64_shr(uint64_t a, uint32_t s) { return a >> (s & 63u); }
IBX_INLINE uint64_t ibx_u64_rotl(uint64_t a, uint32_t s) {
    uint32_t sh = s & 63u;
    return sh == 0u ? a : ((a << sh) | (a >> (64u - sh)));
}
IBX_INLINE uint64_t ibx_u64_rotr(uint64_t a, uint32_t s) {
    uint32_t sh = s & 63u;
    return sh == 0u ? a : ((a >> sh) | (a << (64u - sh)));
}
IBX_INLINE uint32_t ibx_checked_i64_add(int64_t a, int64_t b, int64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)))
        IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 overflow");
    *out = ibx_u64_to_i64((uint64_t)a + (uint64_t)b);
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_i64_sub(int64_t a, int64_t b, int64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)))
        IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 overflow");
    *out = ibx_u64_to_i64((uint64_t)a - (uint64_t)b);
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_i64_mul(int64_t a, int64_t b, int64_t *out, const char **ibx_msg) {
    int neg = (a < 0) != (b < 0);
    uint64_t ua = a < 0 ? (UINT64_C(0) - (uint64_t)a) : (uint64_t)a;
    uint64_t ub = b < 0 ? (UINT64_C(0) - (uint64_t)b) : (uint64_t)b;
    uint64_t hi = 0u, lo = 0u;
    ibx_umul128(ua, ub, &hi, &lo);
    if (IBX_UNLIKELY(hi != 0u)) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 overflow");
    if (neg) {
        if (IBX_UNLIKELY(lo > UINT64_C(0x8000000000000000))) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 overflow");
        *out = ibx_u64_to_i64(UINT64_C(0) - lo);
    } else {
        if (IBX_UNLIKELY(lo > UINT64_C(0x7fffffffffffffff))) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 overflow");
        *out = (int64_t)lo;
    }
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_i64_div(int64_t a, int64_t b, int64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(b == 0)) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 division by zero");
    if (IBX_UNLIKELY(a == INT64_MIN && b == -1)) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 division overflow");
    *out = a / b;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_i64_mod(int64_t a, int64_t b, int64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(b == 0)) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 modulo by zero");
    if (IBX_UNLIKELY(a == INT64_MIN && b == -1)) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 modulo overflow");
    *out = a % b;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_add(uint64_t a, uint64_t b, uint64_t *out, const char **ibx_msg) {
    uint64_t r = a + b;
    if (IBX_UNLIKELY(r < a)) IBX_RET_TRAP(IBX_TRAP_ARITH, "u64 overflow");
    *out = r;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_sub(uint64_t a, uint64_t b, uint64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(a < b)) IBX_RET_TRAP(IBX_TRAP_ARITH, "u64 underflow");
    *out = a - b;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_mul(uint64_t a, uint64_t b, uint64_t *out, const char **ibx_msg) {
    uint64_t hi = 0u, lo = 0u;
    ibx_umul128(a, b, &hi, &lo);
    if (IBX_UNLIKELY(hi != 0u)) IBX_RET_TRAP(IBX_TRAP_ARITH, "u64 overflow");
    *out = lo;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_div(uint64_t a, uint64_t b, uint64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(b == 0u)) IBX_RET_TRAP(IBX_TRAP_ARITH, "u64 division by zero");
    *out = a / b;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_mod(uint64_t a, uint64_t b, uint64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(b == 0u)) IBX_RET_TRAP(IBX_TRAP_ARITH, "u64 modulo by zero");
    *out = a % b;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_f64_to_i64(double x, int64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(!isfinite(x))) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 non-finite");
    double t = trunc(x);
    if (IBX_UNLIKELY(t < -9223372036854775808.0 || t >= 9223372036854775808.0))
        IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 overflow");
    *out = (int64_t)t;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_f64_to_u64(double x, uint64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(!isfinite(x))) IBX_RET_TRAP(IBX_TRAP_ARITH, "u64 non-finite");
    double t = trunc(x);
    if (IBX_UNLIKELY(t < 0.0 || t >= 18446744073709551616.0))
        IBX_RET_TRAP(IBX_TRAP_ARITH, "u64 overflow");
    *out = (uint64_t)t;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_i64_to_u64(int64_t x, uint64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(x < 0)) IBX_RET_TRAP(IBX_TRAP_ARITH, "u64 underflow");
    *out = (uint64_t)x;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_to_i64(uint64_t x, int64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(x > UINT64_C(0x7fffffffffffffff))) IBX_RET_TRAP(IBX_TRAP_ARITH, "i64 overflow");
    *out = (int64_t)x;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_to_i32(uint64_t x, int32_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(x > UINT64_C(2147483647))) IBX_RET_TRAP(IBX_TRAP_ARITH, "i32 overflow");
    *out = (int32_t)x;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_to_u32(uint64_t x, uint32_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(x > UINT64_C(4294967295))) IBX_RET_TRAP(IBX_TRAP_ARITH, "u32 overflow");
    *out = (uint32_t)x;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_checked_u64_to_i53(uint64_t x, int64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(x > (uint64_t)IBX_I53_MAX)) IBX_RET_TRAP(IBX_TRAP_ARITH, "i53 overflow");
    *out = (int64_t)x;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_read_u64_le(const uint8_t *p, uint32_t len, int64_t off, uint64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off + 8u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_CODEC, "binary read out of bounds");
    uint64_t u; memcpy(&u, p + (size_t)off, 8u); *out = u; return IBX_OK;
}
IBX_INLINE uint32_t ibx_read_i64_le(const uint8_t *p, uint32_t len, int64_t off, int64_t *out, const char **ibx_msg) {
    uint64_t u = 0u; uint32_t st = ibx_read_u64_le(p, len, off, &u, ibx_msg); if (IBX_UNLIKELY(st != IBX_OK)) return st;
    *out = ibx_u64_to_i64(u); return IBX_OK;
}
IBX_INLINE uint32_t ibx_read_u64_be(const uint8_t *p, uint32_t len, int64_t off, uint64_t *out, const char **ibx_msg) {
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off + 8u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_CODEC, "binary read out of bounds");
    size_t o = (size_t)off;
    *out = ((uint64_t)p[o] << 56u) | ((uint64_t)p[o + 1u] << 48u) | ((uint64_t)p[o + 2u] << 40u) | ((uint64_t)p[o + 3u] << 32u)
         | ((uint64_t)p[o + 4u] << 24u) | ((uint64_t)p[o + 5u] << 16u) | ((uint64_t)p[o + 6u] << 8u) | (uint64_t)p[o + 7u];
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_read_i64_be(const uint8_t *p, uint32_t len, int64_t off, int64_t *out, const char **ibx_msg) {
    uint64_t u = 0u; uint32_t st = ibx_read_u64_be(p, len, off, &u, ibx_msg); if (IBX_UNLIKELY(st != IBX_OK)) return st;
    *out = ibx_u64_to_i64(u); return IBX_OK;
}
IBX_INLINE uint32_t ibx_write_u64_le(uint8_t *p, uint32_t len, int64_t off, uint64_t val, const char **ibx_msg) {
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off + 8u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_CODEC, "binary write out of bounds");
    memcpy(p + (size_t)off, &val, 8u); return IBX_OK;
}
IBX_INLINE uint32_t ibx_write_i64_le(uint8_t *p, uint32_t len, int64_t off, int64_t val, const char **ibx_msg) {
    return ibx_write_u64_le(p, len, off, (uint64_t)val, ibx_msg);
}
IBX_INLINE uint32_t ibx_write_u64_be(uint8_t *p, uint32_t len, int64_t off, uint64_t u, const char **ibx_msg) {
    if (IBX_UNLIKELY(off < 0 || (uint64_t)off + 8u > (uint64_t)len)) IBX_RET_TRAP(IBX_TRAP_CODEC, "binary write out of bounds");
    size_t o = (size_t)off;
    p[o] = (uint8_t)(u >> 56u); p[o + 1u] = (uint8_t)(u >> 48u); p[o + 2u] = (uint8_t)(u >> 40u); p[o + 3u] = (uint8_t)(u >> 32u);
    p[o + 4u] = (uint8_t)(u >> 24u); p[o + 5u] = (uint8_t)(u >> 16u); p[o + 6u] = (uint8_t)(u >> 8u); p[o + 7u] = (uint8_t)u;
    return IBX_OK;
}
IBX_INLINE uint32_t ibx_write_i64_be(uint8_t *p, uint32_t len, int64_t off, int64_t val, const char **ibx_msg) {
    return ibx_write_u64_be(p, len, off, (uint64_t)val, ibx_msg);
}
/* Canonical IEEE-754 float bit-reinterpretation intrinsics (LLP 0020.016 §4). */
IBX_INLINE uint32_t ibx_f32_to_bits(double x) {
    if (isnan(x)) return 0x7fc00000u;
    float f = (float)x;
    uint32_t u = 0u;
    memcpy(&u, &f, 4u);
    return u;
}
IBX_INLINE double ibx_f32_from_bits(uint32_t bits) {
    if ((bits & 0x7f800000u) == 0x7f800000u && (bits & 0x007fffffu) != 0u) return (double)NAN;
    float f = 0.0f;
    memcpy(&f, &bits, 4u);
    return (double)f;
}
IBX_INLINE uint64_t ibx_f64_to_bits(double x) {
    if (isnan(x)) return UINT64_C(0x7ff8000000000000);
    uint64_t u = 0u;
    memcpy(&u, &x, 8u);
    return u;
}
IBX_INLINE double ibx_f64_from_bits(uint64_t bits) {
    if ((bits & UINT64_C(0x7ff0000000000000)) == UINT64_C(0x7ff0000000000000)
        && (bits & UINT64_C(0x000fffffffffffff)) != 0u) return (double)NAN;
    double d = 0.0;
    memcpy(&d, &bits, 8u);
    return d;
}
IBX_INLINE uint32_t ibx_f64_hi(double x) { return (uint32_t)(ibx_f64_to_bits(x) >> 32u); }
IBX_INLINE uint32_t ibx_f64_lo(double x) { return (uint32_t)ibx_f64_to_bits(x); }
IBX_INLINE double ibx_f64_from_words(uint32_t hi, uint32_t lo) {
    return ibx_f64_from_bits(((uint64_t)hi << 32u) | (uint64_t)lo);
}
#endif
"#;
