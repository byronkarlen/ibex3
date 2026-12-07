//! Runtime-detected hardware crypto accelerators (ARMv8 AES/PMULL/SHA-256 & x86-64
//! AES-NI/PCLMULQDQ/SHA-NI) for `PureRustCryptoBackend` with automatic portable software fallback.
//!
//! Zero extra Cargo dependencies and zero platform-private APIs — uses only stable `core::arch`
//! intrinsics guarded by `std::arch::is_*_feature_detected!`.

/// Standard FIPS-197 AES S-box for key expansion.
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const AES_SBOX: [u8; 256] = [
    0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
    0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
    0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
    0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
    0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
    0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
    0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
    0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
    0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
    0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
    0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
    0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
    0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
    0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
    0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
    0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16,
];

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const AES_RCON: [u8; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

/// Hardware-accelerated AES encryption key schedule on `aarch64` (`vaeseq_u8`/`vaesmcq_u8`)
/// and `x86_64` (AES-NI `_mm_aesenc_si128`/`_mm_aesenclast_si128`).
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
pub(crate) struct HwAesKey {
    round_keys: [[u8; 16]; 15],
    rounds: usize,
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
impl HwAesKey {
    pub(crate) fn new(key: &[u8]) -> Option<Self> {
        #[cfg(target_arch = "aarch64")]
        if !std::arch::is_aarch64_feature_detected!("aes") {
            return None;
        }
        #[cfg(target_arch = "x86_64")]
        if !std::arch::is_x86_feature_detected!("aes") {
            return None;
        }
        let nk = match key.len() {
            16 => 4,
            24 => 6,
            32 => 8,
            _ => return None,
        };
        let nr = nk + 6;
        let total_words = 4 * (nr + 1);
        let mut w = [[0u8; 4]; 60];
        for i in 0..nk {
            w[i].copy_from_slice(&key[i * 4..(i + 1) * 4]);
        }
        for i in nk..total_words {
            let mut tmp = w[i - 1];
            if i % nk == 0 {
                tmp = [
                    AES_SBOX[tmp[1] as usize] ^ AES_RCON[(i / nk) - 1],
                    AES_SBOX[tmp[2] as usize],
                    AES_SBOX[tmp[3] as usize],
                    AES_SBOX[tmp[0] as usize],
                ];
            } else if nk > 6 && i % nk == 4 {
                tmp = [
                    AES_SBOX[tmp[0] as usize],
                    AES_SBOX[tmp[1] as usize],
                    AES_SBOX[tmp[2] as usize],
                    AES_SBOX[tmp[3] as usize],
                ];
            }
            for j in 0..4 {
                w[i][j] = w[i - nk][j] ^ tmp[j];
            }
        }
        let mut round_keys = [[0u8; 16]; 15];
        for r in 0..=nr {
            for j in 0..4 {
                round_keys[r][j * 4..(j + 1) * 4].copy_from_slice(&w[r * 4 + j]);
            }
        }
        Some(Self {
            round_keys,
            rounds: nr,
        })
    }

    pub(crate) fn encrypt_block(&self, block: &mut [u8; 16]) {
        #[cfg(target_arch = "aarch64")]
        unsafe { self.encrypt_block_arm_hw(block) };
        #[cfg(target_arch = "x86_64")]
        unsafe { self.encrypt_block_x86_hw(block) };
    }

    #[cfg(target_arch = "aarch64")]
    #[target_feature(enable = "aes")]
    unsafe fn encrypt_block_arm_hw(&self, block: &mut [u8; 16]) {
        use core::arch::aarch64::{vaeseq_u8, vaesmcq_u8, veorq_u8, vld1q_u8, vst1q_u8};
        let mut s = unsafe { vld1q_u8(block.as_ptr()) };
        for r in 0..(self.rounds - 1) {
            let rk = unsafe { vld1q_u8(self.round_keys[r].as_ptr()) };
            s = vaesmcq_u8(vaeseq_u8(s, rk));
        }
        let rk_pen = unsafe { vld1q_u8(self.round_keys[self.rounds - 1].as_ptr()) };
        let rk_last = unsafe { vld1q_u8(self.round_keys[self.rounds].as_ptr()) };
        s = veorq_u8(vaeseq_u8(s, rk_pen), rk_last);
        unsafe { vst1q_u8(block.as_mut_ptr(), s) };
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "aes")]
    unsafe fn encrypt_block_x86_hw(&self, block: &mut [u8; 16]) {
        use core::arch::x86_64::{
            __m128i, _mm_aesenc_si128, _mm_aesenclast_si128, _mm_loadu_si128, _mm_storeu_si128,
            _mm_xor_si128,
        };
        let mut s = unsafe { _mm_loadu_si128(block.as_ptr() as *const __m128i) };
        let rk0 = unsafe { _mm_loadu_si128(self.round_keys[0].as_ptr() as *const __m128i) };
        s = _mm_xor_si128(s, rk0);
        for r in 1..self.rounds {
            let rk = unsafe { _mm_loadu_si128(self.round_keys[r].as_ptr() as *const __m128i) };
            s = _mm_aesenc_si128(s, rk);
        }
        let rk_last =
            unsafe { _mm_loadu_si128(self.round_keys[self.rounds].as_ptr() as *const __m128i) };
        s = _mm_aesenclast_si128(s, rk_last);
        unsafe { _mm_storeu_si128(block.as_mut_ptr() as *mut __m128i, s) };
    }

    /// 4-way interleaved AES-CTR (`GCTR`) using ARMv8 AES or x86-64 AES-NI.
    pub(crate) fn gctr(&self, icb: &[u8; 16], input: &[u8], out: &mut [u8]) {
        #[cfg(target_arch = "aarch64")]
        unsafe { self.gctr_arm_hw(icb, input, out) };
        #[cfg(target_arch = "x86_64")]
        unsafe { self.gctr_x86_hw(icb, input, out) };
    }

    #[cfg(target_arch = "aarch64")]
    #[target_feature(enable = "aes")]
    unsafe fn gctr_arm_hw(&self, icb: &[u8; 16], input: &[u8], out: &mut [u8]) {
        use core::arch::aarch64::{vaeseq_u8, vaesmcq_u8, veorq_u8, vld1q_u8, vst1q_u8};
        let nr = self.rounds;
        let mut rks = [unsafe { vld1q_u8(self.round_keys[0].as_ptr()) }; 15];
        for (dst, src) in rks[..=nr].iter_mut().zip(self.round_keys[..=nr].iter()) {
            *dst = unsafe { vld1q_u8(src.as_ptr()) };
        }
        let mut cb = *icb;
        let mut ctr = u32::from_be_bytes([cb[12], cb[13], cb[14], cb[15]]);
        let mut off = 0usize;
        while off + 64 <= input.len() {
            let mut b0 = cb;
            b0[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);
            let mut b1 = cb;
            b1[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);
            let mut b2 = cb;
            b2[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);
            let mut b3 = cb;
            b3[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);

            let (mut s0, mut s1, mut s2, mut s3) = unsafe {
                (
                    vld1q_u8(b0.as_ptr()),
                    vld1q_u8(b1.as_ptr()),
                    vld1q_u8(b2.as_ptr()),
                    vld1q_u8(b3.as_ptr()),
                )
            };
            for &rk in &rks[..(nr - 1)] {
                s0 = vaesmcq_u8(vaeseq_u8(s0, rk));
                s1 = vaesmcq_u8(vaeseq_u8(s1, rk));
                s2 = vaesmcq_u8(vaeseq_u8(s2, rk));
                s3 = vaesmcq_u8(vaeseq_u8(s3, rk));
            }
            let rk_pen = rks[nr - 1];
            let rk_last = rks[nr];
            s0 = veorq_u8(vaeseq_u8(s0, rk_pen), rk_last);
            s1 = veorq_u8(vaeseq_u8(s1, rk_pen), rk_last);
            s2 = veorq_u8(vaeseq_u8(s2, rk_pen), rk_last);
            s3 = veorq_u8(vaeseq_u8(s3, rk_pen), rk_last);

            unsafe {
                let p0 = vld1q_u8(input.as_ptr().add(off));
                let p1 = vld1q_u8(input.as_ptr().add(off + 16));
                let p2 = vld1q_u8(input.as_ptr().add(off + 32));
                let p3 = vld1q_u8(input.as_ptr().add(off + 48));
                vst1q_u8(out.as_mut_ptr().add(off), veorq_u8(p0, s0));
                vst1q_u8(out.as_mut_ptr().add(off + 16), veorq_u8(p1, s1));
                vst1q_u8(out.as_mut_ptr().add(off + 32), veorq_u8(p2, s2));
                vst1q_u8(out.as_mut_ptr().add(off + 48), veorq_u8(p3, s3));
            }
            off += 64;
        }
        for (src, dst) in input[off..].chunks(16).zip(out[off..].chunks_mut(16)) {
            cb[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);
            let mut ks = cb;
            unsafe { self.encrypt_block_arm_hw(&mut ks) };
            for i in 0..src.len() {
                dst[i] = src[i] ^ ks[i];
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "aes")]
    unsafe fn gctr_x86_hw(&self, icb: &[u8; 16], input: &[u8], out: &mut [u8]) {
        use core::arch::x86_64::{
            __m128i, _mm_aesenc_si128, _mm_aesenclast_si128, _mm_loadu_si128, _mm_storeu_si128,
            _mm_xor_si128,
        };
        let nr = self.rounds;
        let rk0 = unsafe { _mm_loadu_si128(self.round_keys[0].as_ptr() as *const __m128i) };
        let mut rks = [rk0; 15];
        for (dst, src) in rks[..=nr].iter_mut().zip(self.round_keys[..=nr].iter()) {
            *dst = unsafe { _mm_loadu_si128(src.as_ptr() as *const __m128i) };
        }
        let mut cb = *icb;
        let mut ctr = u32::from_be_bytes([cb[12], cb[13], cb[14], cb[15]]);
        let mut off = 0usize;
        while off + 64 <= input.len() {
            let mut b0 = cb;
            b0[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);
            let mut b1 = cb;
            b1[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);
            let mut b2 = cb;
            b2[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);
            let mut b3 = cb;
            b3[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);

            let (mut s0, mut s1, mut s2, mut s3) = unsafe {
                (
                    _mm_xor_si128(_mm_loadu_si128(b0.as_ptr() as *const __m128i), rk0),
                    _mm_xor_si128(_mm_loadu_si128(b1.as_ptr() as *const __m128i), rk0),
                    _mm_xor_si128(_mm_loadu_si128(b2.as_ptr() as *const __m128i), rk0),
                    _mm_xor_si128(_mm_loadu_si128(b3.as_ptr() as *const __m128i), rk0),
                )
            };
            for &rk in &rks[1..nr] {
                s0 = _mm_aesenc_si128(s0, rk);
                s1 = _mm_aesenc_si128(s1, rk);
                s2 = _mm_aesenc_si128(s2, rk);
                s3 = _mm_aesenc_si128(s3, rk);
            }
            let rk_last = rks[nr];
            s0 = _mm_aesenclast_si128(s0, rk_last);
            s1 = _mm_aesenclast_si128(s1, rk_last);
            s2 = _mm_aesenclast_si128(s2, rk_last);
            s3 = _mm_aesenclast_si128(s3, rk_last);

            unsafe {
                let p0 = _mm_loadu_si128(input.as_ptr().add(off) as *const __m128i);
                let p1 = _mm_loadu_si128(input.as_ptr().add(off + 16) as *const __m128i);
                let p2 = _mm_loadu_si128(input.as_ptr().add(off + 32) as *const __m128i);
                let p3 = _mm_loadu_si128(input.as_ptr().add(off + 48) as *const __m128i);
                _mm_storeu_si128(out.as_mut_ptr().add(off) as *mut __m128i, _mm_xor_si128(p0, s0));
                _mm_storeu_si128(
                    out.as_mut_ptr().add(off + 16) as *mut __m128i,
                    _mm_xor_si128(p1, s1),
                );
                _mm_storeu_si128(
                    out.as_mut_ptr().add(off + 32) as *mut __m128i,
                    _mm_xor_si128(p2, s2),
                );
                _mm_storeu_si128(
                    out.as_mut_ptr().add(off + 48) as *mut __m128i,
                    _mm_xor_si128(p3, s3),
                );
            }
            off += 64;
        }
        for (src, dst) in input[off..].chunks(16).zip(out[off..].chunks_mut(16)) {
            cb[12..16].copy_from_slice(&ctr.to_be_bytes());
            ctr = ctr.wrapping_add(1);
            let mut ks = cb;
            unsafe { self.encrypt_block_x86_hw(&mut ks) };
            for i in 0..src.len() {
                dst[i] = src[i] ^ ks[i];
            }
        }
    }
}

/// Exact 2-step reflected GF(2^128) reduction mod `x^128 + x^7 + x^2 + x + 1`
/// for a 256-bit polynomial product `(hi, lo)` already shifted left by 1 bit.
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
#[inline(always)]
fn ghash_reduce(hi: u128, lo: u128) -> u128 {
    let lo = lo ^ (lo << 127) ^ (lo << 126) ^ (lo << 121);
    hi ^ lo ^ (lo >> 1) ^ (lo >> 2) ^ (lo >> 7)
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
#[inline]
unsafe fn pmull_gf_mul(a: u128, b: u128) -> u128 {
    use core::arch::aarch64::vmull_p64;
    let a_lo = a as u64;
    let a_hi = (a >> 64) as u64;
    let b_lo = b as u64;
    let b_hi = (b >> 64) as u64;
    let p_hi = vmull_p64(a_hi, b_hi);
    let p_lo = vmull_p64(a_lo, b_lo);
    let p_mid = vmull_p64(a_hi ^ a_lo, b_hi ^ b_lo) ^ p_hi ^ p_lo;
    let raw_lo = p_lo ^ (p_mid << 64);
    let raw_hi = p_hi ^ (p_mid >> 64);
    ghash_reduce((raw_hi << 1) | (raw_lo >> 127), raw_lo << 1)
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "aes")]
unsafe fn ghash_update_pmull(state: &mut u128, h: u128, data: &[u8]) {
    use core::arch::aarch64::vmull_p64;
    let h_lo = h as u64;
    let h_hi = (h >> 64) as u64;
    let h_xor = h_hi ^ h_lo;
    let mut s = *state;
    let mut rest = data;

    // 4-block aggregated Karatsuba GHASH: computes (s ^ X0)*H^4 ^ X1*H^3 ^ X2*H^2 ^ X3*H
    // with ONE GF(2^128) reduction per 64 bytes, breaking the PMULL serial latency chain.
    if rest.len() >= 64 {
        let h2 = unsafe { pmull_gf_mul(h, h) };
        let h3 = unsafe { pmull_gf_mul(h2, h) };
        let h4 = unsafe { pmull_gf_mul(h2, h2) };
        let (h2_lo, h2_hi, h2_xor) = (h2 as u64, (h2 >> 64) as u64, (h2 as u64) ^ ((h2 >> 64) as u64));
        let (h3_lo, h3_hi, h3_xor) = (h3 as u64, (h3 >> 64) as u64, (h3 as u64) ^ ((h3 >> 64) as u64));
        let (h4_lo, h4_hi, h4_xor) = (h4 as u64, (h4 >> 64) as u64, (h4 as u64) ^ ((h4 >> 64) as u64));
        let (quads, tail) = rest.as_chunks::<64>();
        for q in quads {
            let x0 = s ^ u128::from_be_bytes(q[0..16].try_into().unwrap());
            let x1 = u128::from_be_bytes(q[16..32].try_into().unwrap());
            let x2 = u128::from_be_bytes(q[32..48].try_into().unwrap());
            let x3 = u128::from_be_bytes(q[48..64].try_into().unwrap());

            let (x0_lo, x0_hi) = (x0 as u64, (x0 >> 64) as u64);
            let (x1_lo, x1_hi) = (x1 as u64, (x1 >> 64) as u64);
            let (x2_lo, x2_hi) = (x2 as u64, (x2 >> 64) as u64);
            let (x3_lo, x3_hi) = (x3 as u64, (x3 >> 64) as u64);

            let p_hi = vmull_p64(x0_hi, h4_hi)
                ^ vmull_p64(x1_hi, h3_hi)
                ^ vmull_p64(x2_hi, h2_hi)
                ^ vmull_p64(x3_hi, h_hi);
            let p_lo = vmull_p64(x0_lo, h4_lo)
                ^ vmull_p64(x1_lo, h3_lo)
                ^ vmull_p64(x2_lo, h2_lo)
                ^ vmull_p64(x3_lo, h_lo);
            let p_mid = (vmull_p64(x0_hi ^ x0_lo, h4_xor)
                ^ vmull_p64(x1_hi ^ x1_lo, h3_xor)
                ^ vmull_p64(x2_hi ^ x2_lo, h2_xor)
                ^ vmull_p64(x3_hi ^ x3_lo, h_xor))
                ^ p_hi
                ^ p_lo;
            let raw_lo = p_lo ^ (p_mid << 64);
            let raw_hi = p_hi ^ (p_mid >> 64);
            s = ghash_reduce((raw_hi << 1) | (raw_lo >> 127), raw_lo << 1);
        }
        rest = tail;
    }

    let (chunks, rem) = rest.as_chunks::<16>();
    for chunk in chunks {
        let x = s ^ u128::from_be_bytes(*chunk);
        let x_lo = x as u64;
        let x_hi = (x >> 64) as u64;
        let p_hi = vmull_p64(x_hi, h_hi);
        let p_lo = vmull_p64(x_lo, h_lo);
        let p_mid = vmull_p64(x_hi ^ x_lo, h_xor) ^ p_hi ^ p_lo;
        let raw_lo = p_lo ^ (p_mid << 64);
        let raw_hi = p_hi ^ (p_mid >> 64);
        s = ghash_reduce((raw_hi << 1) | (raw_lo >> 127), raw_lo << 1);
    }
    if !rem.is_empty() {
        let mut block = [0u8; 16];
        block[..rem.len()].copy_from_slice(rem);
        let x = s ^ u128::from_be_bytes(block);
        let x_lo = x as u64;
        let x_hi = (x >> 64) as u64;
        let p_hi = vmull_p64(x_hi, h_hi);
        let p_lo = vmull_p64(x_lo, h_lo);
        let p_mid = vmull_p64(x_hi ^ x_lo, h_xor) ^ p_hi ^ p_lo;
        let raw_lo = p_lo ^ (p_mid << 64);
        let raw_hi = p_hi ^ (p_mid >> 64);
        s = ghash_reduce((raw_hi << 1) | (raw_lo >> 127), raw_lo << 1);
    }
    *state = s;
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
#[inline]
unsafe fn pclmul_gf_mul(a: u128, b: u128) -> u128 {
    use core::arch::x86_64::{__m128i, _mm_clmulepi64_si128, _mm_set_epi64x};
    let (a_lo, a_hi) = (a as u64, (a >> 64) as u64);
    let (b_lo, b_hi) = (b as u64, (b >> 64) as u64);
    let av = _mm_set_epi64x(a_hi as i64, a_lo as i64);
    let bv = _mm_set_epi64x(b_hi as i64, b_lo as i64);
    let ax = _mm_set_epi64x(0, (a_hi ^ a_lo) as i64);
    let bx = _mm_set_epi64x(0, (b_hi ^ b_lo) as i64);
    let p_hi: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(av, bv, 0x11)) };
    let p_lo: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(av, bv, 0x00)) };
    let p_mid: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(ax, bx, 0x00)) } ^ p_hi ^ p_lo;
    let raw_lo = p_lo ^ (p_mid << 64);
    let raw_hi = p_hi ^ (p_mid >> 64);
    ghash_reduce((raw_hi << 1) | (raw_lo >> 127), raw_lo << 1)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "pclmulqdq")]
unsafe fn ghash_update_pclmul(state: &mut u128, h: u128, data: &[u8]) {
    use core::arch::x86_64::{__m128i, _mm_clmulepi64_si128, _mm_set_epi64x};
    let h_lo = h as u64;
    let h_hi = (h >> 64) as u64;
    let h_vec = _mm_set_epi64x(h_hi as i64, h_lo as i64);
    let h_xor = _mm_set_epi64x(0, (h_hi ^ h_lo) as i64);
    let mut s = *state;
    let mut rest = data;

    if rest.len() >= 64 {
        let h2 = unsafe { pclmul_gf_mul(h, h) };
        let h3 = unsafe { pclmul_gf_mul(h2, h) };
        let h4 = unsafe { pclmul_gf_mul(h2, h2) };
        let h2_vec = _mm_set_epi64x((h2 >> 64) as i64, h2 as u64 as i64);
        let h2_xor = _mm_set_epi64x(0, ((h2 >> 64) as u64 ^ h2 as u64) as i64);
        let h3_vec = _mm_set_epi64x((h3 >> 64) as i64, h3 as u64 as i64);
        let h3_xor = _mm_set_epi64x(0, ((h3 >> 64) as u64 ^ h3 as u64) as i64);
        let h4_vec = _mm_set_epi64x((h4 >> 64) as i64, h4 as u64 as i64);
        let h4_xor = _mm_set_epi64x(0, ((h4 >> 64) as u64 ^ h4 as u64) as i64);
        let (quads, tail) = rest.as_chunks::<64>();
        for q in quads {
            let x0 = s ^ u128::from_be_bytes(q[0..16].try_into().unwrap());
            let x1 = u128::from_be_bytes(q[16..32].try_into().unwrap());
            let x2 = u128::from_be_bytes(q[32..48].try_into().unwrap());
            let x3 = u128::from_be_bytes(q[48..64].try_into().unwrap());

            let x0_v = _mm_set_epi64x((x0 >> 64) as i64, x0 as u64 as i64);
            let x0_x = _mm_set_epi64x(0, ((x0 >> 64) as u64 ^ x0 as u64) as i64);
            let x1_v = _mm_set_epi64x((x1 >> 64) as i64, x1 as u64 as i64);
            let x1_x = _mm_set_epi64x(0, ((x1 >> 64) as u64 ^ x1 as u64) as i64);
            let x2_v = _mm_set_epi64x((x2 >> 64) as i64, x2 as u64 as i64);
            let x2_x = _mm_set_epi64x(0, ((x2 >> 64) as u64 ^ x2 as u64) as i64);
            let x3_v = _mm_set_epi64x((x3 >> 64) as i64, x3 as u64 as i64);
            let x3_x = _mm_set_epi64x(0, ((x3 >> 64) as u64 ^ x3 as u64) as i64);

            let p_hi: u128 = unsafe {
                core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x0_v, h4_vec, 0x11))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x1_v, h3_vec, 0x11))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x2_v, h2_vec, 0x11))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x3_v, h_vec, 0x11))
            };
            let p_lo: u128 = unsafe {
                core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x0_v, h4_vec, 0x00))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x1_v, h3_vec, 0x00))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x2_v, h2_vec, 0x00))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x3_v, h_vec, 0x00))
            };
            let p_mid: u128 = unsafe {
                (core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x0_x, h4_xor, 0x00))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x1_x, h3_xor, 0x00))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x2_x, h2_xor, 0x00))
                    ^ core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x3_x, h_xor, 0x00)))
                    ^ p_hi
                    ^ p_lo
            };
            let raw_lo = p_lo ^ (p_mid << 64);
            let raw_hi = p_hi ^ (p_mid >> 64);
            s = ghash_reduce((raw_hi << 1) | (raw_lo >> 127), raw_lo << 1);
        }
        rest = tail;
    }

    let (chunks, rem) = rest.as_chunks::<16>();
    for chunk in chunks {
        let x = s ^ u128::from_be_bytes(*chunk);
        let x_lo = x as u64;
        let x_hi = (x >> 64) as u64;
        let x_vec = _mm_set_epi64x(x_hi as i64, x_lo as i64);
        let x_xor = _mm_set_epi64x(0, (x_hi ^ x_lo) as i64);
        let p_hi: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x_vec, h_vec, 0x11)) };
        let p_lo: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x_vec, h_vec, 0x00)) };
        let p_mid: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x_xor, h_xor, 0x00)) } ^ p_hi ^ p_lo;
        let raw_lo = p_lo ^ (p_mid << 64);
        let raw_hi = p_hi ^ (p_mid >> 64);
        s = ghash_reduce((raw_hi << 1) | (raw_lo >> 127), raw_lo << 1);
    }
    if !rem.is_empty() {
        let mut block = [0u8; 16];
        block[..rem.len()].copy_from_slice(rem);
        let x = s ^ u128::from_be_bytes(block);
        let x_lo = x as u64;
        let x_hi = (x >> 64) as u64;
        let x_vec = _mm_set_epi64x(x_hi as i64, x_lo as i64);
        let x_xor = _mm_set_epi64x(0, (x_hi ^ x_lo) as i64);
        let p_hi: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x_vec, h_vec, 0x11)) };
        let p_lo: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x_vec, h_vec, 0x00)) };
        let p_mid: u128 = unsafe { core::mem::transmute::<__m128i, u128>(_mm_clmulepi64_si128(x_xor, h_xor, 0x00)) } ^ p_hi ^ p_lo;
        let raw_lo = p_lo ^ (p_mid << 64);
        let raw_hi = p_hi ^ (p_mid >> 64);
        s = ghash_reduce((raw_hi << 1) | (raw_lo >> 127), raw_lo << 1);
    }
    *state = s;
}

/// Hardware-accelerated GHASH update when PMULL (aarch64) or PCLMULQDQ (x86-64) is detected.
/// Returns `true` if handled in hardware, `false` to fall back to software Shoup-table GHASH.
#[inline]
pub(crate) fn try_ghash_update_hw(state: &mut u128, h: u128, data: &[u8]) -> bool {
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("aes") {
        unsafe { ghash_update_pmull(state, h, data) };
        return true;
    }
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("pclmulqdq") {
        unsafe { ghash_update_pclmul(state, h, data) };
        return true;
    }
    let _ = (state, h, data);
    false
}

/// Hardware-accelerated SHA-256 digest on `aarch64` (`sha2`) or `x86_64` (SHA-NI).
/// Returns `None` on CPUs without hardware SHA-256 so callers fall back to `sha2::Sha256`.
pub(crate) fn try_sha256_hw(data: &[u8]) -> Option<[u8; 32]> {
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("sha2") {
        return Some(unsafe { sha256_aarch64(data) });
    }
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("sha") && std::arch::is_x86_feature_detected!("ssse3") {
        return Some(unsafe { sha256_x86_64(data) });
    }
    let _ = data;
    None
}

/// Hardware-accelerated `HMAC-SHA256` on `aarch64` (`sha2`) or `x86_64` (SHA-NI).
pub(crate) fn try_hmac_sha256_hw(key: &[u8], data: &[u8]) -> Option<[u8; 32]> {
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("sha2") {
        return Some(unsafe { hmac_sha256_aarch64(key, data) });
    }
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("sha") && std::arch::is_x86_feature_detected!("ssse3") {
        return Some(unsafe { hmac_sha256_x86_64(key, data) });
    }
    let _ = (key, data);
    None
}

/// Hardware-accelerated chunked `PBKDF2-HMAC-SHA256` on `aarch64` (`sha2`) or `x86_64` (SHA-NI).
/// Returns `Some(true)` on completion, `Some(false)` if `charge` aborted on fuel exhaustion,
/// or `None` if hardware SHA-256 is unavailable on this CPU.
pub(crate) fn try_pbkdf2_sha256_hw(
    password: &[u8],
    salt: &[u8],
    iterations: u32,
    chunk_iters: u32,
    fuel_per_iter: u64,
    out: &mut [u8],
    charge: &mut dyn FnMut(u64) -> Result<(), ()>,
) -> Option<bool> {
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("sha2") {
        return Some(unsafe {
            pbkdf2_sha256_aarch64(password, salt, iterations, chunk_iters, fuel_per_iter, out, charge)
        });
    }
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("sha") && std::arch::is_x86_feature_detected!("ssse3") {
        return Some(unsafe {
            pbkdf2_sha256_x86_64(password, salt, iterations, chunk_iters, fuel_per_iter, out, charge)
        });
    }
    let _ = (password, salt, iterations, chunk_iters, fuel_per_iter, out, charge);
    None
}

/// Hardware-accelerated `HKDF-SHA256` (RFC 5869 Extract + Expand) on `aarch64` or `x86_64`.
pub(crate) fn try_hkdf_sha256_hw(
    salt: Option<&[u8]>,
    ikm: &[u8],
    info: &[u8],
    out: &mut [u8],
) -> Option<()> {
    #[cfg(target_arch = "aarch64")]
    if std::arch::is_aarch64_feature_detected!("sha2") {
        unsafe { hkdf_sha256_aarch64(salt, ikm, info, out) };
        return Some(());
    }
    #[cfg(target_arch = "x86_64")]
    if std::arch::is_x86_feature_detected!("sha") && std::arch::is_x86_feature_detected!("ssse3") {
        unsafe { hkdf_sha256_x86_64(salt, ikm, info, out) };
        return Some(());
    }
    let _ = (salt, ikm, info, out);
    None
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[cfg(target_arch = "aarch64")]
const SHA256_IV0: [u32; 4] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a];
#[cfg(target_arch = "aarch64")]
const SHA256_IV1: [u32; 4] = [0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
#[inline]
unsafe fn sha256_compress_words(
    s0: &mut core::arch::aarch64::uint32x4_t,
    s1: &mut core::arch::aarch64::uint32x4_t,
    mut m0: core::arch::aarch64::uint32x4_t,
    mut m1: core::arch::aarch64::uint32x4_t,
    mut m2: core::arch::aarch64::uint32x4_t,
    mut m3: core::arch::aarch64::uint32x4_t,
) {
    use core::arch::aarch64::{
        vaddq_u32, vld1q_u32, vsha256h2q_u32, vsha256hq_u32, vsha256su0q_u32, vsha256su1q_u32,
    };
    let mut abcd = *s0;
    let mut efgh = *s1;

    macro_rules! round4 {
        ($k_off:expr, $m:expr) => {{
            let k = unsafe { vld1q_u32(SHA256_K.as_ptr().add($k_off)) };
            let t = vaddq_u32($m, k);
            let prev = abcd;
            abcd = vsha256hq_u32(abcd, efgh, t);
            efgh = vsha256h2q_u32(efgh, prev, t);
        }};
    }
    macro_rules! sched4 {
        ($a:ident, $b:ident, $c:ident, $d:ident) => {{
            $a = vsha256su1q_u32(vsha256su0q_u32($a, $b), $c, $d);
        }};
    }

    round4!(0, m0);
    sched4!(m0, m1, m2, m3);
    round4!(4, m1);
    sched4!(m1, m2, m3, m0);
    round4!(8, m2);
    sched4!(m2, m3, m0, m1);
    round4!(12, m3);
    sched4!(m3, m0, m1, m2);

    round4!(16, m0);
    sched4!(m0, m1, m2, m3);
    round4!(20, m1);
    sched4!(m1, m2, m3, m0);
    round4!(24, m2);
    sched4!(m2, m3, m0, m1);
    round4!(28, m3);
    sched4!(m3, m0, m1, m2);

    round4!(32, m0);
    sched4!(m0, m1, m2, m3);
    round4!(36, m1);
    sched4!(m1, m2, m3, m0);
    round4!(40, m2);
    sched4!(m2, m3, m0, m1);
    round4!(44, m3);
    sched4!(m3, m0, m1, m2);

    round4!(48, m0);
    round4!(52, m1);
    round4!(56, m2);
    round4!(60, m3);

    *s0 = vaddq_u32(*s0, abcd);
    *s1 = vaddq_u32(*s1, efgh);
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
#[inline]
unsafe fn sha256_compress_block(
    s0: &mut core::arch::aarch64::uint32x4_t,
    s1: &mut core::arch::aarch64::uint32x4_t,
    blk: *const u8,
) {
    use core::arch::aarch64::{vld1q_u8, vreinterpretq_u32_u8, vrev32q_u8};
    let m0 = vreinterpretq_u32_u8(vrev32q_u8(unsafe { vld1q_u8(blk) }));
    let m1 = vreinterpretq_u32_u8(vrev32q_u8(unsafe { vld1q_u8(blk.add(16)) }));
    let m2 = vreinterpretq_u32_u8(vrev32q_u8(unsafe { vld1q_u8(blk.add(32)) }));
    let m3 = vreinterpretq_u32_u8(vrev32q_u8(unsafe { vld1q_u8(blk.add(48)) }));
    unsafe { sha256_compress_words(s0, s1, m0, m1, m2, m3) };
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
#[inline]
unsafe fn sha256_state_to_bytes(
    s0: core::arch::aarch64::uint32x4_t,
    s1: core::arch::aarch64::uint32x4_t,
) -> [u8; 32] {
    use core::arch::aarch64::{vreinterpretq_u8_u32, vrev32q_u8, vst1q_u8};
    let mut out = [0u8; 32];
    unsafe {
        vst1q_u8(out.as_mut_ptr(), vrev32q_u8(vreinterpretq_u8_u32(s0)));
        vst1q_u8(out.as_mut_ptr().add(16), vrev32q_u8(vreinterpretq_u8_u32(s1)));
    }
    out
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn sha256_finalize_from_state(
    mut s0: core::arch::aarch64::uint32x4_t,
    mut s1: core::arch::aarch64::uint32x4_t,
    prefix_bytes: u64,
    slices: &[&[u8]],
) -> (core::arch::aarch64::uint32x4_t, core::arch::aarch64::uint32x4_t) {
    let mut buf = [0u8; 64];
    let mut buf_len = 0usize;
    let mut total_bytes = prefix_bytes;
    for &data in slices {
        total_bytes = total_bytes.wrapping_add(data.len() as u64);
        let mut rest = data;
        if buf_len > 0 {
            let take = (64 - buf_len).min(rest.len());
            buf[buf_len..buf_len + take].copy_from_slice(&rest[..take]);
            buf_len += take;
            rest = &rest[take..];
            if buf_len == 64 {
                unsafe { sha256_compress_block(&mut s0, &mut s1, buf.as_ptr()) };
                buf_len = 0;
            }
        }
        let (blocks, rem) = rest.as_chunks::<64>();
        for b in blocks {
            unsafe { sha256_compress_block(&mut s0, &mut s1, b.as_ptr()) };
        }
        if !rem.is_empty() {
            buf[..rem.len()].copy_from_slice(rem);
            buf_len = rem.len();
        }
    }
    let mut pad = [0u8; 128];
    pad[..buf_len].copy_from_slice(&buf[..buf_len]);
    pad[buf_len] = 0x80;
    let pad_blocks = if buf_len < 56 { 1 } else { 2 };
    let bit_len = total_bytes.wrapping_mul(8);
    let len_off = pad_blocks * 64 - 8;
    pad[len_off..len_off + 8].copy_from_slice(&bit_len.to_be_bytes());
    unsafe { sha256_compress_block(&mut s0, &mut s1, pad.as_ptr()) };
    if pad_blocks == 2 {
        unsafe { sha256_compress_block(&mut s0, &mut s1, pad.as_ptr().add(64)) };
    }
    (s0, s1)
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn sha256_aarch64(data: &[u8]) -> [u8; 32] {
    use core::arch::aarch64::vld1q_u32;
    let s0 = unsafe { vld1q_u32(SHA256_IV0.as_ptr()) };
    let s1 = unsafe { vld1q_u32(SHA256_IV1.as_ptr()) };
    let (r0, r1) = unsafe { sha256_finalize_from_state(s0, s1, 0, &[data]) };
    unsafe { sha256_state_to_bytes(r0, r1) }
}

/// Precomputed ARMv8 SHA-256 `(ipad, opad)` midstates for a fixed HMAC key.
#[cfg(target_arch = "aarch64")]
type HmacMidstates = (
    core::arch::aarch64::uint32x4_t,
    core::arch::aarch64::uint32x4_t,
    core::arch::aarch64::uint32x4_t,
    core::arch::aarch64::uint32x4_t,
);

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn hmac_sha256_midstates(key: &[u8]) -> HmacMidstates {
    use core::arch::aarch64::vld1q_u32;
    let mut kblock = [0u8; 64];
    if key.len() <= 64 {
        kblock[..key.len()].copy_from_slice(key);
    } else {
        let h = unsafe { sha256_aarch64(key) };
        kblock[..32].copy_from_slice(&h);
    }
    let mut ipad = [0u8; 64];
    let mut opad = [0u8; 64];
    for i in 0..64 {
        ipad[i] = kblock[i] ^ 0x36;
        opad[i] = kblock[i] ^ 0x5c;
    }
    let iv0 = unsafe { vld1q_u32(SHA256_IV0.as_ptr()) };
    let iv1 = unsafe { vld1q_u32(SHA256_IV1.as_ptr()) };
    let (mut ip0, mut ip1) = (iv0, iv1);
    let (mut op0, mut op1) = (iv0, iv1);
    unsafe {
        sha256_compress_block(&mut ip0, &mut ip1, ipad.as_ptr());
        sha256_compress_block(&mut op0, &mut op1, opad.as_ptr());
    }
    (ip0, ip1, op0, op1)
}

#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const PAD_96B_M2: [u32; 4] = [0x8000_0000, 0, 0, 0];
#[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
const PAD_96B_M3: [u32; 4] = [0, 0, 0, 768];

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn hmac_sha256_with_midstates(
    mid: HmacMidstates,
    slices: &[&[u8]],
) -> (core::arch::aarch64::uint32x4_t, core::arch::aarch64::uint32x4_t) {
    use core::arch::aarch64::vld1q_u32;
    let (ip0, ip1, mut op0, mut op1) = mid;
    let (in0, in1) = unsafe { sha256_finalize_from_state(ip0, ip1, 64, slices) };
    let m2 = unsafe { vld1q_u32(PAD_96B_M2.as_ptr()) };
    let m3 = unsafe { vld1q_u32(PAD_96B_M3.as_ptr()) };
    unsafe { sha256_compress_words(&mut op0, &mut op1, in0, in1, m2, m3) };
    (op0, op1)
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn hmac_sha256_aarch64(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mid = unsafe { hmac_sha256_midstates(key) };
    let (r0, r1) = unsafe { hmac_sha256_with_midstates(mid, &[data]) };
    unsafe { sha256_state_to_bytes(r0, r1) }
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn pbkdf2_sha256_aarch64(
    password: &[u8],
    salt: &[u8],
    iterations: u32,
    chunk_iters: u32,
    fuel_per_iter: u64,
    out: &mut [u8],
    charge: &mut dyn FnMut(u64) -> Result<(), ()>,
) -> bool {
    use core::arch::aarch64::{veorq_u32, vld1q_u32};
    let pwd_cost = ((password.len() / 64) as u64).saturating_add(1);
    if charge(pwd_cost).is_err() {
        return false;
    }
    let mid = unsafe { hmac_sha256_midstates(password) };
    let (ip0, ip1, op0, op1) = mid;
    let m2 = unsafe { vld1q_u32(PAD_96B_M2.as_ptr()) };
    let m3 = unsafe { vld1q_u32(PAD_96B_M3.as_ptr()) };
    let salt_cost = ((salt.len() / 64) as u64).saturating_add(1);

    for (block_idx, chunk_out) in out.chunks_mut(32).enumerate() {
        let block_num = ((block_idx as u32) + 1).to_be_bytes();
        if charge(salt_cost.saturating_add(fuel_per_iter)).is_err() {
            return false;
        }
        let (mut u0, mut u1) = unsafe { hmac_sha256_with_midstates(mid, &[salt, &block_num]) };
        let (mut acc0, mut acc1) = (u0, u1);
        let mut done = 1u32;
        while done < iterations {
            let step_end = done.saturating_add(chunk_iters).min(iterations);
            let step_count = (step_end - done) as u64;
            if charge(step_count.saturating_mul(fuel_per_iter).max(1)).is_err() {
                return false;
            }
            for _ in done..step_end {
                // Inner HMAC-SHA256(password, u) — 1 single HW block compression in registers!
                let (mut in0, mut in1) = (ip0, ip1);
                unsafe { sha256_compress_words(&mut in0, &mut in1, u0, u1, m2, m3) };
                // Outer HMAC-SHA256 — 1 single HW block compression in registers!
                let (mut o0, mut o1) = (op0, op1);
                unsafe { sha256_compress_words(&mut o0, &mut o1, in0, in1, m2, m3) };
                u0 = o0;
                u1 = o1;
                acc0 = veorq_u32(acc0, u0);
                acc1 = veorq_u32(acc1, u1);
            }
            done = step_end;
        }
        let bytes = unsafe { sha256_state_to_bytes(acc0, acc1) };
        chunk_out.copy_from_slice(&bytes[..chunk_out.len()]);
    }
    true
}

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
unsafe fn hkdf_sha256_aarch64(salt: Option<&[u8]>, ikm: &[u8], info: &[u8], out: &mut [u8]) {
    let zero_salt = [0u8; 32];
    let prk = unsafe { hmac_sha256_aarch64(salt.unwrap_or(&zero_salt), ikm) };
    let mid = unsafe { hmac_sha256_midstates(&prk) };
    let mut prev = [0u8; 32];
    let mut has_prev = false;
    let mut ctr = 1u8;
    for chunk in out.chunks_mut(32) {
        let ctr_b = [ctr];
        let (r0, r1) = if has_prev {
            unsafe { hmac_sha256_with_midstates(mid, &[&prev, info, &ctr_b]) }
        } else {
            unsafe { hmac_sha256_with_midstates(mid, &[info, &ctr_b]) }
        };
        prev = unsafe { sha256_state_to_bytes(r0, r1) };
        has_prev = true;
        chunk.copy_from_slice(&prev[..chunk.len()]);
        ctr = ctr.wrapping_add(1);
    }
}

// =========================================================================
// x86-64 SHA-NI (`sha` + `ssse3`) SHA-256 / HMAC / PBKDF2 / HKDF
// =========================================================================

/// SHA-256 IV packed in Intel SHA-NI state layout: `abef = [F, E, B, A]`, `cdgh = [H, G, D, C]`.
#[cfg(target_arch = "x86_64")]
const SHA256_IV_ABEF: [u32; 4] = [0x9b05_688c, 0x510e_527f, 0xbb67_ae85, 0x6a09_e667];
#[cfg(target_arch = "x86_64")]
const SHA256_IV_CDGH: [u32; 4] = [0x5be0_cd19, 0x1f83_d9ab, 0xa54f_f53a, 0x3c6e_f372];

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
#[inline]
unsafe fn sha256_x86_compress_words(
    state_abef: &mut core::arch::x86_64::__m128i,
    state_cdgh: &mut core::arch::x86_64::__m128i,
    mut m0: core::arch::x86_64::__m128i,
    mut m1: core::arch::x86_64::__m128i,
    mut m2: core::arch::x86_64::__m128i,
    mut m3: core::arch::x86_64::__m128i,
) {
    use core::arch::x86_64::{
        __m128i, _mm_add_epi32, _mm_alignr_epi8, _mm_loadu_si128, _mm_sha256msg1_epu32,
        _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32, _mm_shuffle_epi32,
    };
    let mut abef = *state_abef;
    let mut cdgh = *state_cdgh;

    macro_rules! round4 {
        ($k_off:expr, $m:expr) => {{
            let k = unsafe { _mm_loadu_si128(SHA256_K.as_ptr().add($k_off) as *const __m128i) };
            let msg = _mm_add_epi32($m, k);
            cdgh = _mm_sha256rnds2_epu32(cdgh, abef, msg);
            abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(msg, 0x0E));
        }};
    }
    macro_rules! sched4 {
        ($a:ident, $b:ident, $c:ident, $d:ident) => {{
            let t = _mm_add_epi32(_mm_sha256msg1_epu32($a, $b), _mm_alignr_epi8($d, $c, 4));
            $a = _mm_sha256msg2_epu32(t, $d);
        }};
    }

    round4!(0, m0);
    sched4!(m0, m1, m2, m3);
    round4!(4, m1);
    sched4!(m1, m2, m3, m0);
    round4!(8, m2);
    sched4!(m2, m3, m0, m1);
    round4!(12, m3);
    sched4!(m3, m0, m1, m2);

    round4!(16, m0);
    sched4!(m0, m1, m2, m3);
    round4!(20, m1);
    sched4!(m1, m2, m3, m0);
    round4!(24, m2);
    sched4!(m2, m3, m0, m1);
    round4!(28, m3);
    sched4!(m3, m0, m1, m2);

    round4!(32, m0);
    sched4!(m0, m1, m2, m3);
    round4!(36, m1);
    sched4!(m1, m2, m3, m0);
    round4!(40, m2);
    sched4!(m2, m3, m0, m1);
    round4!(44, m3);
    sched4!(m3, m0, m1, m2);

    round4!(48, m0);
    round4!(52, m1);
    round4!(56, m2);
    round4!(60, m3);

    *state_abef = _mm_add_epi32(*state_abef, abef);
    *state_cdgh = _mm_add_epi32(*state_cdgh, cdgh);
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
#[inline]
unsafe fn sha256_x86_compress_block(
    abef: &mut core::arch::x86_64::__m128i,
    cdgh: &mut core::arch::x86_64::__m128i,
    blk: *const u8,
) {
    use core::arch::x86_64::{__m128i, _mm_loadu_si128, _mm_set_epi64x, _mm_shuffle_epi8};
    let shuf = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b_u64 as i64, 0x0405_0607_0001_0203_u64 as i64);
    let m0 = _mm_shuffle_epi8(unsafe { _mm_loadu_si128(blk as *const __m128i) }, shuf);
    let m1 = _mm_shuffle_epi8(unsafe { _mm_loadu_si128(blk.add(16) as *const __m128i) }, shuf);
    let m2 = _mm_shuffle_epi8(unsafe { _mm_loadu_si128(blk.add(32) as *const __m128i) }, shuf);
    let m3 = _mm_shuffle_epi8(unsafe { _mm_loadu_si128(blk.add(48) as *const __m128i) }, shuf);
    unsafe { sha256_x86_compress_words(abef, cdgh, m0, m1, m2, m3) };
}

/// Convert SHA-NI `(abef = [F,E,B,A], cdgh = [H,G,D,C])` to message word order
/// `([A,B,C,D], [E,F,G,H])`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
#[inline]
unsafe fn sha256_x86_state_to_words(
    abef: core::arch::x86_64::__m128i,
    cdgh: core::arch::x86_64::__m128i,
) -> (core::arch::x86_64::__m128i, core::arch::x86_64::__m128i) {
    use core::arch::x86_64::{_mm_shuffle_epi32, _mm_unpackhi_epi64, _mm_unpacklo_epi64};
    let t_abef = _mm_shuffle_epi32(abef, 0xB1); // [E, F, A, B]
    let t_cdgh = _mm_shuffle_epi32(cdgh, 0xB1); // [G, H, C, D]
    let abcd = _mm_unpackhi_epi64(t_abef, t_cdgh); // [A, B, C, D]
    let efgh = _mm_unpacklo_epi64(t_abef, t_cdgh); // [E, F, G, H]
    (abcd, efgh)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
#[inline]
unsafe fn sha256_x86_state_to_bytes(
    abef: core::arch::x86_64::__m128i,
    cdgh: core::arch::x86_64::__m128i,
) -> [u8; 32] {
    use core::arch::x86_64::{__m128i, _mm_set_epi64x, _mm_shuffle_epi8, _mm_storeu_si128};
    let (abcd, efgh) = unsafe { sha256_x86_state_to_words(abef, cdgh) };
    let shuf = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b_u64 as i64, 0x0405_0607_0001_0203_u64 as i64);
    let mut out = [0u8; 32];
    unsafe {
        _mm_storeu_si128(out.as_mut_ptr() as *mut __m128i, _mm_shuffle_epi8(abcd, shuf));
        _mm_storeu_si128(
            out.as_mut_ptr().add(16) as *mut __m128i,
            _mm_shuffle_epi8(efgh, shuf),
        );
    }
    out
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
unsafe fn sha256_x86_finalize_from_state(
    mut abef: core::arch::x86_64::__m128i,
    mut cdgh: core::arch::x86_64::__m128i,
    prefix_bytes: u64,
    slices: &[&[u8]],
) -> (core::arch::x86_64::__m128i, core::arch::x86_64::__m128i) {
    let mut buf = [0u8; 64];
    let mut buf_len = 0usize;
    let mut total_bytes = prefix_bytes;
    for &data in slices {
        total_bytes = total_bytes.wrapping_add(data.len() as u64);
        let mut rest = data;
        if buf_len > 0 {
            let take = (64 - buf_len).min(rest.len());
            buf[buf_len..buf_len + take].copy_from_slice(&rest[..take]);
            buf_len += take;
            rest = &rest[take..];
            if buf_len == 64 {
                unsafe { sha256_x86_compress_block(&mut abef, &mut cdgh, buf.as_ptr()) };
                buf_len = 0;
            }
        }
        let (blocks, rem) = rest.as_chunks::<64>();
        for b in blocks {
            unsafe { sha256_x86_compress_block(&mut abef, &mut cdgh, b.as_ptr()) };
        }
        if !rem.is_empty() {
            buf[..rem.len()].copy_from_slice(rem);
            buf_len = rem.len();
        }
    }
    let mut pad = [0u8; 128];
    pad[..buf_len].copy_from_slice(&buf[..buf_len]);
    pad[buf_len] = 0x80;
    let pad_blocks = if buf_len < 56 { 1 } else { 2 };
    let bit_len = total_bytes.wrapping_mul(8);
    let len_off = pad_blocks * 64 - 8;
    pad[len_off..len_off + 8].copy_from_slice(&bit_len.to_be_bytes());
    unsafe { sha256_x86_compress_block(&mut abef, &mut cdgh, pad.as_ptr()) };
    if pad_blocks == 2 {
        unsafe { sha256_x86_compress_block(&mut abef, &mut cdgh, pad.as_ptr().add(64)) };
    }
    (abef, cdgh)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
unsafe fn sha256_x86_64(data: &[u8]) -> [u8; 32] {
    use core::arch::x86_64::{__m128i, _mm_loadu_si128};
    let abef = unsafe { _mm_loadu_si128(SHA256_IV_ABEF.as_ptr() as *const __m128i) };
    let cdgh = unsafe { _mm_loadu_si128(SHA256_IV_CDGH.as_ptr() as *const __m128i) };
    let (r0, r1) = unsafe { sha256_x86_finalize_from_state(abef, cdgh, 0, &[data]) };
    unsafe { sha256_x86_state_to_bytes(r0, r1) }
}

#[cfg(target_arch = "x86_64")]
type X86HmacMidstates = (
    core::arch::x86_64::__m128i,
    core::arch::x86_64::__m128i,
    core::arch::x86_64::__m128i,
    core::arch::x86_64::__m128i,
);

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
unsafe fn hmac_sha256_x86_midstates(key: &[u8]) -> X86HmacMidstates {
    use core::arch::x86_64::{__m128i, _mm_loadu_si128};
    let mut kblock = [0u8; 64];
    if key.len() <= 64 {
        kblock[..key.len()].copy_from_slice(key);
    } else {
        let h = unsafe { sha256_x86_64(key) };
        kblock[..32].copy_from_slice(&h);
    }
    let mut ipad = [0u8; 64];
    let mut opad = [0u8; 64];
    for i in 0..64 {
        ipad[i] = kblock[i] ^ 0x36;
        opad[i] = kblock[i] ^ 0x5c;
    }
    let iv0 = unsafe { _mm_loadu_si128(SHA256_IV_ABEF.as_ptr() as *const __m128i) };
    let iv1 = unsafe { _mm_loadu_si128(SHA256_IV_CDGH.as_ptr() as *const __m128i) };
    let (mut ip0, mut ip1) = (iv0, iv1);
    let (mut op0, mut op1) = (iv0, iv1);
    unsafe {
        sha256_x86_compress_block(&mut ip0, &mut ip1, ipad.as_ptr());
        sha256_x86_compress_block(&mut op0, &mut op1, opad.as_ptr());
    }
    (ip0, ip1, op0, op1)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
unsafe fn hmac_sha256_x86_with_midstates(
    mid: X86HmacMidstates,
    slices: &[&[u8]],
) -> (core::arch::x86_64::__m128i, core::arch::x86_64::__m128i) {
    use core::arch::x86_64::{__m128i, _mm_loadu_si128};
    let (ip0, ip1, mut op0, mut op1) = mid;
    let (in0, in1) = unsafe { sha256_x86_finalize_from_state(ip0, ip1, 64, slices) };
    let (m0, m1) = unsafe { sha256_x86_state_to_words(in0, in1) };
    let m2 = unsafe { _mm_loadu_si128(PAD_96B_M2.as_ptr() as *const __m128i) };
    let m3 = unsafe { _mm_loadu_si128(PAD_96B_M3.as_ptr() as *const __m128i) };
    unsafe { sha256_x86_compress_words(&mut op0, &mut op1, m0, m1, m2, m3) };
    (op0, op1)
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
unsafe fn hmac_sha256_x86_64(key: &[u8], data: &[u8]) -> [u8; 32] {
    let mid = unsafe { hmac_sha256_x86_midstates(key) };
    let (r0, r1) = unsafe { hmac_sha256_x86_with_midstates(mid, &[data]) };
    unsafe { sha256_x86_state_to_bytes(r0, r1) }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
unsafe fn pbkdf2_sha256_x86_64(
    password: &[u8],
    salt: &[u8],
    iterations: u32,
    chunk_iters: u32,
    fuel_per_iter: u64,
    out: &mut [u8],
    charge: &mut dyn FnMut(u64) -> Result<(), ()>,
) -> bool {
    use core::arch::x86_64::{__m128i, _mm_loadu_si128, _mm_xor_si128};
    let pwd_cost = ((password.len() / 64) as u64).saturating_add(1);
    if charge(pwd_cost).is_err() {
        return false;
    }
    let mid = unsafe { hmac_sha256_x86_midstates(password) };
    let (ip0, ip1, op0, op1) = mid;
    let m2 = unsafe { _mm_loadu_si128(PAD_96B_M2.as_ptr() as *const __m128i) };
    let m3 = unsafe { _mm_loadu_si128(PAD_96B_M3.as_ptr() as *const __m128i) };
    let salt_cost = ((salt.len() / 64) as u64).saturating_add(1);

    for (block_idx, chunk_out) in out.chunks_mut(32).enumerate() {
        let block_num = ((block_idx as u32) + 1).to_be_bytes();
        if charge(salt_cost.saturating_add(fuel_per_iter)).is_err() {
            return false;
        }
        let (mut u0, mut u1) =
            unsafe { hmac_sha256_x86_with_midstates(mid, &[salt, &block_num]) };
        let (mut acc0, mut acc1) = (u0, u1);
        let mut done = 1u32;
        while done < iterations {
            let step_end = done.saturating_add(chunk_iters).min(iterations);
            let step_count = (step_end - done) as u64;
            if charge(step_count.saturating_mul(fuel_per_iter).max(1)).is_err() {
                return false;
            }
            for _ in done..step_end {
                let (um0, um1) = unsafe { sha256_x86_state_to_words(u0, u1) };
                let (mut in0, mut in1) = (ip0, ip1);
                unsafe { sha256_x86_compress_words(&mut in0, &mut in1, um0, um1, m2, m3) };
                let (om0, om1) = unsafe { sha256_x86_state_to_words(in0, in1) };
                let (mut o0, mut o1) = (op0, op1);
                unsafe { sha256_x86_compress_words(&mut o0, &mut o1, om0, om1, m2, m3) };
                u0 = o0;
                u1 = o1;
                acc0 = _mm_xor_si128(acc0, u0);
                acc1 = _mm_xor_si128(acc1, u1);
            }
            done = step_end;
        }
        let bytes = unsafe { sha256_x86_state_to_bytes(acc0, acc1) };
        chunk_out.copy_from_slice(&bytes[..chunk_out.len()]);
    }
    true
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sha,ssse3")]
unsafe fn hkdf_sha256_x86_64(salt: Option<&[u8]>, ikm: &[u8], info: &[u8], out: &mut [u8]) {
    let zero_salt = [0u8; 32];
    let prk = unsafe { hmac_sha256_x86_64(salt.unwrap_or(&zero_salt), ikm) };
    let mid = unsafe { hmac_sha256_x86_midstates(&prk) };
    let mut prev = [0u8; 32];
    let mut has_prev = false;
    let mut ctr = 1u8;
    for chunk in out.chunks_mut(32) {
        let ctr_b = [ctr];
        let (r0, r1) = if has_prev {
            unsafe { hmac_sha256_x86_with_midstates(mid, &[&prev, info, &ctr_b]) }
        } else {
            unsafe { hmac_sha256_x86_with_midstates(mid, &[info, &ctr_b]) }
        };
        prev = unsafe { sha256_x86_state_to_bytes(r0, r1) };
        has_prev = true;
        chunk.copy_from_slice(&prev[..chunk.len()]);
        ctr = ctr.wrapping_add(1);
    }
}
