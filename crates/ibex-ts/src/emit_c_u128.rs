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
