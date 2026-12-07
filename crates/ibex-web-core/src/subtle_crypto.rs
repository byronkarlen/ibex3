//! Opt-in W3C Web Cryptography API (`crypto.getRandomValues`, `crypto.randomUUID`,
//! `crypto.subtle`) backed by a pluggable [`SubtleCryptoBackend`] with a pure-Rust default
//! (`PureRustCryptoBackend`) implementing SHA-1/256/384/512, HMAC, NIST SP 800-38D AES-GCM,
//! PBKDF2, and HKDF.
//!
//! @ref LLP 0010#layer-2-spec-closed-modular-opt-in-web-core-cratesibex-web-core — opt-in SubtleCrypto tier

use crate::{WEB_SLOT_CORE, def_method, make_dom_exception, run_aot_init};
use aes::cipher::{BlockEncrypt, KeyInit, generic_array::GenericArray};
use aes::{Aes128, Aes192, Aes256};
use hkdf::Hkdf;
use hmac::{Hmac, Mac};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, TypedArrayCell, TypedArrayKind};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::coerce::to_string_val;
use ibex_vm::dataview::try_dataview_parts;
use ibex_vm::object::alloc_object_with_proto;
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
    typed_array_kind_from_u16,
};
use ibex_vm::{Vm, VmError, register_named_external_native};
use sha1::Sha1;
use sha2::{Digest, Sha256, Sha384, Sha512};
use std::sync::Arc;
use subtle::ConstantTimeEq;

const OP_CRYPTO_GET_RANDOM_VALUES: u16 = 1;
const OP_CRYPTO_RANDOM_UUID: u16 = 2;
const OP_CRYPTO_RANDOM_BYTES: u16 = 3;
const OP_SUBTLE_DIGEST: u16 = 4;
const OP_SUBTLE_HMAC_SIGN: u16 = 5;
const OP_SUBTLE_HMAC_VERIFY: u16 = 6;
const OP_SUBTLE_AES_GCM_ENCRYPT: u16 = 7;
const OP_SUBTLE_AES_GCM_DECRYPT: u16 = 8;
const OP_SUBTLE_PBKDF2: u16 = 9;
const OP_SUBTLE_HKDF: u16 = 10;
const HOST_EXT_SLOT_CRYPTO: usize = 3;

const MAX_GET_RANDOM_BYTES: usize = 65_536;
const MAX_DERIVE_BYTES: usize = 16 * 1024 * 1024;
/// Upper bound on total PBKDF2 HMAC evaluations (`iterations * output_blocks`) per call so
/// untrusted JS cannot trigger unbounded CPU hangs with huge iteration counts or output sizes.
pub const MAX_PBKDF2_ITERATIONS: u32 = 1_000_000;
const MAX_PBKDF2_TOTAL_ITERATIONS: u64 = 1_000_000;
const PBKDF2_CHUNK_ITERS: u32 = 4_096;
const PBKDF2_FUEL_PER_ITER: u64 = 4;

static WEB_CRYPTO_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/web_crypto.ibc"));

struct CryptoBackendSlot(Arc<dyn SubtleCryptoBackend>);

fn crypto_mod_id(vm: &mut Vm) -> u16 {
    register_named_external_native(vm, "ibex-web-core/crypto", dispatch)
}

fn backend(vm: &Vm) -> Arc<dyn SubtleCryptoBackend> {
    if let Some(ext) = vm.abort_hooks.host_ext_slot(HOST_EXT_SLOT_CRYPTO)
        && let Ok(slot) = ext.downcast::<CryptoBackendSlot>()
    {
        return Arc::clone(&slot.0);
    }
    Arc::new(PureRustCryptoBackend)
}

/// Set or clear the per-VM [`SubtleCryptoBackend`] (e.g. a platform/FIPS/BoringSSL provider).
/// Passing `None` reverts `vm` to [`PureRustCryptoBackend`].
pub fn set_subtle_crypto_backend(vm: &Vm, custom: Option<Arc<dyn SubtleCryptoBackend>>) {
    vm.abort_hooks.set_host_ext_slot(
        HOST_EXT_SLOT_CRYPTO,
        custom.map(|b| Arc::new(CryptoBackendSlot(b)) as Arc<dyn std::any::Any + Send + Sync>),
    );
}

/// Supported WebCrypto hash algorithms.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum HashAlg {
    Sha1,
    Sha256,
    Sha384,
    Sha512,
}

impl HashAlg {
    pub fn parse(name: &str) -> Result<Self, CryptoError> {
        match name.to_ascii_uppercase().as_str() {
            "SHA-1" => Ok(Self::Sha1),
            "SHA-256" => Ok(Self::Sha256),
            "SHA-384" => Ok(Self::Sha384),
            "SHA-512" => Ok(Self::Sha512),
            _ => Err(CryptoError::NotSupported(format!(
                "Unsupported hash algorithm: '{name}'"
            ))),
        }
    }
}

/// Structured WebCrypto backend error mapped to exact `DOMException` names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CryptoError {
    NotSupported(String),
    Data(String),
    Operation(String),
}

/// Pluggable cryptographic primitive backend for `crypto.subtle`.
pub trait SubtleCryptoBackend: Send + Sync + 'static {
    fn digest(&self, hash: HashAlg, data: &[u8]) -> Result<Vec<u8>, CryptoError>;
    fn hmac_sign(&self, hash: HashAlg, key: &[u8], data: &[u8]) -> Result<Vec<u8>, CryptoError>;
    fn hmac_verify(
        &self,
        hash: HashAlg,
        key: &[u8],
        data: &[u8],
        signature: &[u8],
    ) -> Result<bool, CryptoError>;
    fn aes_gcm_encrypt(
        &self,
        key: &[u8],
        iv: &[u8],
        aad: &[u8],
        plaintext: &[u8],
        tag_bits: u32,
    ) -> Result<Vec<u8>, CryptoError>;
    fn aes_gcm_decrypt(
        &self,
        key: &[u8],
        iv: &[u8],
        aad: &[u8],
        ciphertext_and_tag: &[u8],
        tag_bits: u32,
    ) -> Result<Vec<u8>, CryptoError>;
    fn pbkdf2_derive_bits(
        &self,
        hash: HashAlg,
        password: &[u8],
        salt: &[u8],
        iterations: u32,
        bit_len: usize,
    ) -> Result<Vec<u8>, CryptoError>;
    /// Fuel/interrupt-metered variant of [`Self::pbkdf2_derive_bits`]. Default delegates after
    /// charging the full calibrated work upfront; [`PureRustCryptoBackend`] chunks work every
    /// `PBKDF2_CHUNK_ITERS` iterations so deadline/abort interrupts fire promptly even under
    /// `fuel_budget = u64::MAX`.
    ///
    /// @ref LLP 0016.001#21-fuel-bounded-interruptible-web-core-natives-cratesibex-web-coresrc — chunked metered PBKDF2
    fn pbkdf2_derive_bits_metered(
        &self,
        hash: HashAlg,
        password: &[u8],
        salt: &[u8],
        iterations: u32,
        bit_len: usize,
        charge: &mut dyn FnMut(u64) -> Result<(), ()>,
    ) -> Result<Vec<u8>, CryptoError> {
        let byte_len = bit_len / 8;
        let h_len = hash_byte_len(hash);
        let blocks = byte_len.div_ceil(h_len).max(1) as u64;
        let fuel = blocks
            .saturating_mul(iterations as u64)
            .saturating_mul(PBKDF2_FUEL_PER_ITER)
            .max(1);
        if charge(fuel).is_err() {
            return Err(CryptoError::Operation("aborted".into()));
        }
        self.pbkdf2_derive_bits(hash, password, salt, iterations, bit_len)
    }
    fn hkdf_derive_bits(
        &self,
        hash: HashAlg,
        ikm: &[u8],
        salt: &[u8],
        info: &[u8],
        bit_len: usize,
    ) -> Result<Vec<u8>, CryptoError>;
}

/// Default pure-Rust implementation of [`SubtleCryptoBackend`].
#[derive(Copy, Clone, Debug, Default)]
pub struct PureRustCryptoBackend;

enum AesCipher {
    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    Hw(crate::crypto_hw::HwAesKey),
    Aes128(Aes128),
    Aes192(Aes192),
    Aes256(Aes256),
}

impl AesCipher {
    fn new(key: &[u8]) -> Result<Self, CryptoError> {
        #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
        if let Some(hw) = crate::crypto_hw::HwAesKey::new(key) {
            return Ok(Self::Hw(hw));
        }
        match key.len() {
            16 => Ok(Self::Aes128(
                <Aes128 as KeyInit>::new_from_slice(key).unwrap(),
            )),
            24 => Ok(Self::Aes192(
                <Aes192 as KeyInit>::new_from_slice(key).unwrap(),
            )),
            32 => Ok(Self::Aes256(
                <Aes256 as KeyInit>::new_from_slice(key).unwrap(),
            )),
            _ => Err(CryptoError::Operation(
                "AES-GCM key must be 128, 192, or 256 bits".into(),
            )),
        }
    }

    fn encrypt_block(&self, block: &mut [u8; 16]) {
        #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
        if let Self::Hw(hw) = self {
            hw.encrypt_block(block);
            return;
        }
        let ga = GenericArray::from_mut_slice(block);
        match self {
            #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
            Self::Hw(_) => unreachable!(),
            Self::Aes128(c) => c.encrypt_block(ga),
            Self::Aes192(c) => c.encrypt_block(ga),
            Self::Aes256(c) => c.encrypt_block(ga),
        }
    }

    fn encrypt_blocks_8(&self, blocks: &mut [[u8; 16]; 8]) {
        let mut ga = [GenericArray::default(); 8];
        for (dst, src) in ga.iter_mut().zip(blocks.iter()) {
            dst.copy_from_slice(src);
        }
        match self {
            #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
            Self::Hw(hw) => {
                for b in blocks.iter_mut() {
                    hw.encrypt_block(b);
                }
                return;
            }
            Self::Aes128(c) => c.encrypt_blocks(&mut ga),
            Self::Aes192(c) => c.encrypt_blocks(&mut ga),
            Self::Aes256(c) => c.encrypt_blocks(&mut ga),
        }
        for (dst, src) in blocks.iter_mut().zip(ga.iter()) {
            dst.copy_from_slice(src);
        }
    }
}

const GHASH_R: u128 = 0xe100_0000_0000_0000_0000_0000_0000_0000;

#[inline]
const fn gf128_mul_x1(v: u128) -> u128 {
    (v >> 1) ^ (GHASH_R & 0u128.wrapping_sub(v & 1))
}

const fn build_reduce8_table() -> [u16; 256] {
    let mut t = [0u16; 256];
    let mut i = 0usize;
    while i < 256 {
        let mut v = i as u128;
        let mut b = 0;
        while b < 8 {
            v = gf128_mul_x1(v);
            b += 1;
        }
        t[i] = (v >> 112) as u16;
        i += 1;
    }
    t
}

static GHASH_REDUCE_8: [u16; 256] = build_reduce8_table();

/// Precomputed 8-bit Shoup table for fast GF(2^128) GHASH multiplication (16 steps/block vs 128).
struct GhashTable {
    h_mul: [u128; 256],
}

impl GhashTable {
    fn new(h: u128) -> Self {
        let mut h_mul = [0u128; 256];
        let mut bit = 128usize;
        let mut cur = h;
        while bit > 0 {
            h_mul[bit] = cur;
            cur = gf128_mul_x1(cur);
            bit >>= 1;
        }
        let mut step = 2usize;
        while step < 256 {
            for j in 1..step {
                h_mul[step + j] = h_mul[step] ^ h_mul[j];
            }
            step <<= 1;
        }
        Self { h_mul }
    }

    #[inline]
    fn mul(&self, x: u128) -> u128 {
        let mut z = self.h_mul[(x & 0xff) as usize];
        let mut shift = 8u32;
        while shift < 128 {
            let red = GHASH_REDUCE_8[(z & 0xff) as usize] as u128;
            z = (z >> 8) ^ (red << 112) ^ self.h_mul[((x >> shift) & 0xff) as usize];
            shift += 8;
        }
        z
    }

    fn update(&self, state: &mut u128, data: &[u8]) {
        let (chunks, rem) = data.as_chunks::<16>();
        for chunk in chunks {
            let b = u128::from_be_bytes(*chunk);
            *state = self.mul(*state ^ b);
        }
        if !rem.is_empty() {
            let mut block = [0u8; 16];
            block[..rem.len()].copy_from_slice(rem);
            *state = self.mul(*state ^ u128::from_be_bytes(block));
        }
    }
}

enum GhashKey {
    Hw(u128),
    Soft(Box<GhashTable>),
}

impl GhashKey {
    fn new(h: u128) -> Self {
        let mut probe = 0u128;
        if crate::crypto_hw::try_ghash_update_hw(&mut probe, h, &[]) {
            Self::Hw(h)
        } else {
            Self::Soft(Box::new(GhashTable::new(h)))
        }
    }

    fn update(&self, state: &mut u128, data: &[u8]) {
        match self {
            Self::Hw(h) => {
                let _ = crate::crypto_hw::try_ghash_update_hw(state, *h, data);
            }
            Self::Soft(tbl) => tbl.update(state, data),
        }
    }
}

fn ghash(key: &GhashKey, aad: &[u8], ct: &[u8]) -> [u8; 16] {
    let mut state: u128 = 0;
    key.update(&mut state, aad);
    key.update(&mut state, ct);
    let mut len_block = [0u8; 16];
    len_block[..8].copy_from_slice(&((aad.len() as u64).wrapping_mul(8)).to_be_bytes());
    len_block[8..].copy_from_slice(&((ct.len() as u64).wrapping_mul(8)).to_be_bytes());
    key.update(&mut state, &len_block);
    state.to_be_bytes()
}

fn compute_j0(key: &GhashKey, iv: &[u8]) -> [u8; 16] {
    if iv.len() == 12 {
        let mut j0 = [0u8; 16];
        j0[..12].copy_from_slice(iv);
        j0[15] = 1;
        j0
    } else {
        let mut state: u128 = 0;
        key.update(&mut state, iv);
        let mut len_block = [0u8; 16];
        len_block[8..].copy_from_slice(&((iv.len() as u64).wrapping_mul(8)).to_be_bytes());
        key.update(&mut state, &len_block);
        state.to_be_bytes()
    }
}

#[inline]
fn inc32(cb: &mut [u8; 16]) {
    let c = u32::from_be_bytes([cb[12], cb[13], cb[14], cb[15]]).wrapping_add(1);
    cb[12..16].copy_from_slice(&c.to_be_bytes());
}

fn gctr(cipher: &AesCipher, icb: &[u8; 16], input: &[u8], out: &mut [u8]) {
    #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
    if let AesCipher::Hw(hw) = cipher {
        hw.gctr(icb, input, out);
        return;
    }
    let mut cb = *icb;
    let mut off = 0usize;
    while off + 128 <= input.len() {
        let mut ks = [[0u8; 16]; 8];
        for b in &mut ks {
            *b = cb;
            inc32(&mut cb);
        }
        cipher.encrypt_blocks_8(&mut ks);
        for (bi, k) in ks.iter().enumerate() {
            let s = &input[off + bi * 16..off + (bi + 1) * 16];
            let d = &mut out[off + bi * 16..off + (bi + 1) * 16];
            let a = u128::from_ne_bytes(s.try_into().unwrap());
            let b = u128::from_ne_bytes(*k);
            d.copy_from_slice(&(a ^ b).to_ne_bytes());
        }
        off += 128;
    }
    for (src, dst) in input[off..].chunks(16).zip(out[off..].chunks_mut(16)) {
        let mut ks = cb;
        cipher.encrypt_block(&mut ks);
        for i in 0..src.len() {
            dst[i] = src[i] ^ ks[i];
        }
        inc32(&mut cb);
    }
}

fn validate_gcm_params(iv: &[u8], tag_bits: u32) -> Result<usize, CryptoError> {
    if iv.is_empty() {
        return Err(CryptoError::Operation(
            "AES-GCM IV must not be empty".into(),
        ));
    }
    match tag_bits {
        32 | 64 | 96 | 104 | 112 | 120 | 128 => Ok((tag_bits / 8) as usize),
        _ => Err(CryptoError::Operation(format!(
            "Unsupported AES-GCM tagLength: {tag_bits}"
        ))),
    }
}

fn gcm_setup(key: &[u8], iv: &[u8]) -> Result<(AesCipher, GhashKey, [u8; 16]), CryptoError> {
    let cipher = AesCipher::new(key)?;
    let mut h_bytes = [0u8; 16];
    cipher.encrypt_block(&mut h_bytes);
    let gkey = GhashKey::new(u128::from_be_bytes(h_bytes));
    let j0 = compute_j0(&gkey, iv);
    Ok((cipher, gkey, j0))
}

impl SubtleCryptoBackend for PureRustCryptoBackend {
    fn digest(&self, hash: HashAlg, data: &[u8]) -> Result<Vec<u8>, CryptoError> {
        Ok(match hash {
            HashAlg::Sha1 => Sha1::digest(data).to_vec(),
            HashAlg::Sha256 => {
                if let Some(d) = crate::crypto_hw::try_sha256_hw(data) {
                    d.to_vec()
                } else {
                    Sha256::digest(data).to_vec()
                }
            }
            HashAlg::Sha384 => Sha384::digest(data).to_vec(),
            HashAlg::Sha512 => Sha512::digest(data).to_vec(),
        })
    }

    fn hmac_sign(&self, hash: HashAlg, key: &[u8], data: &[u8]) -> Result<Vec<u8>, CryptoError> {
        macro_rules! run_hmac {
            ($h:ty) => {{
                let mut mac = <Hmac<$h> as Mac>::new_from_slice(key)
                    .map_err(|_| CryptoError::Operation("HMAC key init failed".into()))?;
                mac.update(data);
                Ok(mac.finalize().into_bytes().to_vec())
            }};
        }
        match hash {
            HashAlg::Sha1 => run_hmac!(Sha1),
            HashAlg::Sha256 => {
                if let Some(mac) = crate::crypto_hw::try_hmac_sha256_hw(key, data) {
                    Ok(mac.to_vec())
                } else {
                    run_hmac!(Sha256)
                }
            }
            HashAlg::Sha384 => run_hmac!(Sha384),
            HashAlg::Sha512 => run_hmac!(Sha512),
        }
    }

    fn hmac_verify(
        &self,
        hash: HashAlg,
        key: &[u8],
        data: &[u8],
        signature: &[u8],
    ) -> Result<bool, CryptoError> {
        let expected = self.hmac_sign(hash, key, data)?;
        Ok(bool::from(expected.as_slice().ct_eq(signature)))
    }

    fn aes_gcm_encrypt(
        &self,
        key: &[u8],
        iv: &[u8],
        aad: &[u8],
        plaintext: &[u8],
        tag_bits: u32,
    ) -> Result<Vec<u8>, CryptoError> {
        let tag_len = validate_gcm_params(iv, tag_bits)?;
        let (cipher, tbl, j0) = gcm_setup(key, iv)?;
        let mut icb = j0;
        inc32(&mut icb);
        let pt_len = plaintext.len();
        let mut out = vec![0u8; pt_len + tag_len];
        gctr(&cipher, &icb, plaintext, &mut out[..pt_len]);
        let s = ghash(&tbl, aad, &out[..pt_len]);
        let mut full_tag = [0u8; 16];
        gctr(&cipher, &j0, &s, &mut full_tag);
        out[pt_len..].copy_from_slice(&full_tag[..tag_len]);
        Ok(out)
    }

    fn aes_gcm_decrypt(
        &self,
        key: &[u8],
        iv: &[u8],
        aad: &[u8],
        ciphertext_and_tag: &[u8],
        tag_bits: u32,
    ) -> Result<Vec<u8>, CryptoError> {
        let tag_len = validate_gcm_params(iv, tag_bits)?;
        if ciphertext_and_tag.len() < tag_len {
            return Err(CryptoError::Operation(
                "AES-GCM ciphertext shorter than tag".into(),
            ));
        }
        let (cipher, tbl, j0) = gcm_setup(key, iv)?;
        let (ct, tag) = ciphertext_and_tag.split_at(ciphertext_and_tag.len() - tag_len);
        let s = ghash(&tbl, aad, ct);
        let mut full_tag = [0u8; 16];
        gctr(&cipher, &j0, &s, &mut full_tag);
        if !bool::from(full_tag[..tag_len].ct_eq(tag)) {
            return Err(CryptoError::Operation(
                "AES-GCM authentication failed".into(),
            ));
        }
        let mut icb = j0;
        inc32(&mut icb);
        let mut pt = vec![0u8; ct.len()];
        gctr(&cipher, &icb, ct, &mut pt);
        Ok(pt)
    }

    fn pbkdf2_derive_bits(
        &self,
        hash: HashAlg,
        password: &[u8],
        salt: &[u8],
        iterations: u32,
        bit_len: usize,
    ) -> Result<Vec<u8>, CryptoError> {
        self.pbkdf2_derive_bits_metered(hash, password, salt, iterations, bit_len, &mut |_| Ok(()))
    }

    fn pbkdf2_derive_bits_metered(
        &self,
        hash: HashAlg,
        password: &[u8],
        salt: &[u8],
        iterations: u32,
        bit_len: usize,
        charge: &mut dyn FnMut(u64) -> Result<(), ()>,
    ) -> Result<Vec<u8>, CryptoError> {
        if iterations == 0 {
            return Err(CryptoError::Operation(
                "PBKDF2 iterations must be > 0".into(),
            ));
        }
        if iterations > MAX_PBKDF2_ITERATIONS {
            return Err(CryptoError::Operation(format!(
                "PBKDF2 iterations exceeds maximum ({MAX_PBKDF2_ITERATIONS})"
            )));
        }
        if !bit_len.is_multiple_of(8) {
            return Err(CryptoError::Operation(
                "PBKDF2 length must be a multiple of 8".into(),
            ));
        }
        let byte_len = bit_len / 8;
        if byte_len == 0 {
            return Ok(Vec::new());
        }
        if byte_len > MAX_DERIVE_BYTES {
            return Err(CryptoError::Operation(
                "PBKDF2 output length too large".into(),
            ));
        }
        let hash_len = match hash {
            HashAlg::Sha1 => 20,
            HashAlg::Sha256 => 32,
            HashAlg::Sha384 => 48,
            HashAlg::Sha512 => 64,
        };
        let total_iters = (iterations as u64).saturating_mul(byte_len.div_ceil(hash_len) as u64);
        if total_iters > MAX_PBKDF2_TOTAL_ITERATIONS {
            return Err(CryptoError::Operation(format!(
                "PBKDF2 total work ({total_iters} HMAC rounds) exceeds maximum ({MAX_PBKDF2_TOTAL_ITERATIONS})"
            )));
        }
        let mut out = vec![0u8; byte_len];
        let h_len = hash_byte_len(hash);
        let ok = match hash {
            HashAlg::Sha1 => {
                pbkdf2_chunked::<Hmac<Sha1>>(password, salt, iterations, h_len, &mut out, charge)
            }
            HashAlg::Sha256 => crate::crypto_hw::try_pbkdf2_sha256_hw(
                password,
                salt,
                iterations,
                PBKDF2_CHUNK_ITERS,
                PBKDF2_FUEL_PER_ITER,
                &mut out,
                charge,
            )
            .unwrap_or_else(|| {
                pbkdf2_chunked::<Hmac<Sha256>>(password, salt, iterations, h_len, &mut out, charge)
            }),
            HashAlg::Sha384 => {
                pbkdf2_chunked::<Hmac<Sha384>>(password, salt, iterations, h_len, &mut out, charge)
            }
            HashAlg::Sha512 => {
                pbkdf2_chunked::<Hmac<Sha512>>(password, salt, iterations, h_len, &mut out, charge)
            }
        };
        if !ok {
            return Err(CryptoError::Operation("PBKDF2 execution budget exceeded".into()));
        }
        Ok(out)
    }

    fn hkdf_derive_bits(
        &self,
        hash: HashAlg,
        ikm: &[u8],
        salt: &[u8],
        info: &[u8],
        bit_len: usize,
    ) -> Result<Vec<u8>, CryptoError> {
        if !bit_len.is_multiple_of(8) {
            return Err(CryptoError::Operation(
                "HKDF length must be a multiple of 8".into(),
            ));
        }
        let byte_len = bit_len / 8;
        if byte_len == 0 {
            return Ok(Vec::new());
        }
        let h_len = hash_byte_len(hash);
        if byte_len > MAX_DERIVE_BYTES || byte_len > 255 * h_len {
            return Err(CryptoError::Operation(
                "HKDF output length exceeds maximum".into(),
            ));
        }
        let salt_opt = (!salt.is_empty()).then_some(salt);
        let mut out = vec![0u8; byte_len];
        let res = match hash {
            HashAlg::Sha1 => Hkdf::<Sha1>::new(salt_opt, ikm).expand(info, &mut out),
            HashAlg::Sha256 => {
                if crate::crypto_hw::try_hkdf_sha256_hw(salt_opt, ikm, info, &mut out).is_some() {
                    Ok(())
                } else {
                    Hkdf::<Sha256>::new(salt_opt, ikm).expand(info, &mut out)
                }
            }
            HashAlg::Sha384 => Hkdf::<Sha384>::new(salt_opt, ikm).expand(info, &mut out),
            HashAlg::Sha512 => Hkdf::<Sha512>::new(salt_opt, ikm).expand(info, &mut out),
        };
        res.map_err(|_| CryptoError::Operation("HKDF output length exceeds maximum".into()))?;
        Ok(out)
    }
}

fn dom_err(vm: &mut Vm, name: &str, msg: &str) -> Value {
    make_dom_exception(vm, msg, name).unwrap_or_else(|e| e)
}

fn crypto_err_to_js(vm: &mut Vm, err: CryptoError) -> Value {
    let (name, msg) = match err {
        CryptoError::NotSupported(m) => ("NotSupportedError", m),
        CryptoError::Data(m) => ("DataError", m),
        CryptoError::Operation(m) => ("OperationError", m),
    };
    dom_err(vm, name, &msg)
}

fn alloc_array_buffer(vm: &mut Vm, bytes: Vec<u8>) -> Result<Value, Value> {
    let ab = alloc_array_buffer_from_box(vm, bytes.into_boxed_slice())
        .map_err(|_| vm.make_range_error("out of memory"))?;
    Ok(Value::from_object(ab))
}

fn alloc_u8_array(vm: &mut Vm, bytes: Vec<u8>) -> Result<Value, Value> {
    let len = bytes.len();
    let mut scope = vm.root_scope();
    let ab = alloc_array_buffer_from_box(scope.vm(), bytes.into_boxed_slice())
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_ab = scope.root(Value::from_object(ab));
    let ab_ptr = scope.get_ptr(h_ab);
    let ta = alloc_typed_array_view(scope.vm(), TypedArrayKind::Uint8, ab_ptr, 0, len)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    Ok(Value::from_object(ta))
}

/// Zero-copy borrow of the underlying bytes of a non-detached `TypedArray`, `ArrayBuffer`, or `DataView`.
fn borrow_buffer_source(vm: &Vm, val: Value) -> Result<&[u8], &'static str> {
    let ptr = val
        .as_ptr()
        .filter(|_| val.is_object())
        .ok_or("Expected ArrayBuffer or ArrayBufferView")?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return Err("Detached ArrayBufferView");
            }
            let len = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
            if len == 0 {
                return Ok(&[]);
            }
            unsafe {
                vm.heap.ept.resolve_subslice(
                    ta.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    ta.byte_offset as usize,
                    len,
                )
            }
            .ok_or("Detached ArrayBufferView")
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                return Err("Detached ArrayBuffer");
            }
            let len = ab.header.extra as usize;
            if len == 0 {
                return Ok(&[]);
            }
            unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, len)
            }
            .ok_or("Detached ArrayBuffer")
        }
        Some(CellKind::Object) => {
            let (ab_ptr, off, len) =
                try_dataview_parts(vm, val).ok_or("Expected ArrayBuffer or ArrayBufferView")?;
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell) };
            if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                return Err("Detached DataView");
            }
            if off.saturating_add(len) > ab.header.extra as usize {
                return Err("DataView out of bounds");
            }
            unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, off, len)
            }
            .ok_or("DataView out of bounds")
        }
        _ => Err("Expected ArrayBuffer or ArrayBufferView"),
    }
}

/// Resolve raw `(ptr, len)` for zero-copy crypto input across non-allocating `charge_runtime_fuel`.
fn resolve_buffer_arg(vm: &mut Vm, val: Value) -> Result<(*const u8, usize), Value> {
    match borrow_buffer_source(vm, val) {
        Ok(slice) => Ok((slice.as_ptr(), slice.len())),
        Err(msg) => Err(vm.make_type_error(msg)),
    }
}

fn op_get_random_values(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    let type_mismatch = |vm: &mut Vm| {
        dom_err(
            vm,
            "TypeMismatchError",
            "getRandomValues requires an integer TypedArray",
        )
    };
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err(type_mismatch(vm));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) {
        return Err(type_mismatch(vm));
    }
    let (kind, detached, byte_len, ept_handle, byte_offset) = {
        let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
        (
            typed_array_kind_from_u16(ta.header.aux()),
            is_typed_array_detached(vm, ta),
            ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta),
            ta.ept_handle,
            ta.byte_offset as usize,
        )
    };
    if !matches!(
        kind,
        Some(
            TypedArrayKind::Uint8
                | TypedArrayKind::Int8
                | TypedArrayKind::Uint8Clamped
                | TypedArrayKind::Int16
                | TypedArrayKind::Uint16
                | TypedArrayKind::Int32
                | TypedArrayKind::Uint32
        )
    ) {
        return Err(type_mismatch(vm));
    }
    if detached {
        return Err(vm.make_type_error("Cannot call getRandomValues on a detached TypedArray"));
    }
    if byte_len > MAX_GET_RANDOM_BYTES {
        return Err(dom_err(
            vm,
            "QuotaExceededError",
            "getRandomValues byte length exceeds 65536",
        ));
    }
    if byte_len > 0 {
        let dst_ptr = unsafe {
            vm.heap.ept.resolve_subslice_mut(
                ept_handle,
                ibex_heap::EPT_KIND_BUFFER,
                byte_offset,
                byte_len,
            )
        }
        .map(|s| s.as_mut_ptr());
        if let Some(p) = dst_ptr {
            // SAFETY: `host_crypto_random_bytes` only reads `HostEnv::crypto_rng` and updates
            // `entropy_draws` — it never touches the GC heap or EPT.
            let dst = unsafe { core::slice::from_raw_parts_mut(p, byte_len) };
            vm.host_crypto_random_bytes(dst)
                .map_err(|msg| dom_err(vm, "OperationError", &msg))?;
        }
    }
    Ok(val)
}

fn op_random_uuid(vm: &mut Vm) -> Result<Value, Value> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut b = [0u8; 16];
    vm.host_crypto_random_bytes(&mut b)
        .map_err(|msg| dom_err(vm, "OperationError", &msg))?;
    b[6] = (b[6] & 0x0f) | 0x40;
    b[8] = (b[8] & 0x3f) | 0x80;
    let mut out = [0u8; 36];
    let mut pos = 0usize;
    for (i, &byte) in b.iter().enumerate() {
        if matches!(i, 4 | 6 | 8 | 10) {
            out[pos] = b'-';
            pos += 1;
        }
        out[pos] = HEX[(byte >> 4) as usize];
        out[pos + 1] = HEX[(byte & 0x0f) as usize];
        pos += 2;
    }
    let s = vm
        .alloc_ascii(&out)
        .map_err(|_| vm.make_range_error("out of memory"))?;
    Ok(Value::from_string(s))
}

fn parse_u32_arg(vm: &mut Vm, val: Value, name: &str) -> Result<u32, Value> {
    let Some(n) = val.as_f64() else {
        return Err(dom_err(vm, "OperationError", &format!("Invalid {name}")));
    };
    if !n.is_finite() || n < 0.0 || n > u32::MAX as f64 || n.fract() != 0.0 {
        return Err(dom_err(vm, "OperationError", &format!("Invalid {name}")));
    }
    Ok(n as u32)
}

fn hash_byte_len(hash: HashAlg) -> usize {
    match hash {
        HashAlg::Sha1 => 20,
        HashAlg::Sha256 => 32,
        HashAlg::Sha384 => 48,
        HashAlg::Sha512 => 64,
    }
}

fn pbkdf2_chunked<M>(
    password: &[u8],
    salt: &[u8],
    iterations: u32,
    h_len: usize,
    out: &mut [u8],
    charge: &mut dyn FnMut(u64) -> Result<(), ()>,
) -> bool
where
    M: Mac + KeyInit + Clone,
{
    let pwd_cost = ((password.len() / 64) as u64).saturating_add(1);
    if charge(pwd_cost).is_err() {
        return false;
    }
    let Ok(base_mac) = <M as KeyInit>::new_from_slice(password) else {
        return false;
    };
    let salt_cost = ((salt.len() / 64) as u64).saturating_add(1);
    for (block_idx, chunk_out) in out.chunks_mut(h_len).enumerate() {
        let block_num = (block_idx as u32) + 1;
        // Charge initial HMAC(password, salt || INT(block_num)) including full salt hashing cost.
        if charge(salt_cost.saturating_add(PBKDF2_FUEL_PER_ITER)).is_err() {
            return false;
        }
        let mut mac = base_mac.clone();
        mac.update(salt);
        mac.update(&block_num.to_be_bytes());
        let mut u = mac.finalize().into_bytes();
        let mut acc = u.clone();
        let mut done = 1u32;
        while done < iterations {
            let step_end = (done.saturating_add(PBKDF2_CHUNK_ITERS)).min(iterations);
            let step_count = (step_end - done) as u64;
            if charge(step_count.saturating_mul(PBKDF2_FUEL_PER_ITER).max(1)).is_err() {
                return false;
            }
            for _ in done..step_end {
                let mut m = base_mac.clone();
                m.update(&u);
                u = m.finalize().into_bytes();
                for (a, b) in acc.iter_mut().zip(u.iter()) {
                    *a ^= *b;
                }
            }
            done = step_end;
        }
        chunk_out.copy_from_slice(&acc[..chunk_out.len()]);
    }
    true
}

fn charge_crypto_bytes(vm: &mut Vm, byte_len: usize) -> Result<(), Value> {
    let units = ((byte_len / 16) as u64).saturating_add(32);
    vm.charge_runtime_fuel(units).map_err(|_| Value::UNDEFINED)
}

fn read_hash_arg(vm: &mut Vm, val: Value) -> Result<HashAlg, Value> {
    let s = to_string_val(vm, val)?;
    HashAlg::parse(&s).map_err(|e| crypto_err_to_js(vm, e))
}

pub(crate) fn dispatch(vm: &mut Vm, _this: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    let arg = |i: usize| args.get(i).copied().unwrap_or(Value::UNDEFINED);
    match op {
        OP_CRYPTO_GET_RANDOM_VALUES => op_get_random_values(vm, arg(0)),
        OP_CRYPTO_RANDOM_UUID => op_random_uuid(vm),
        OP_CRYPTO_RANDOM_BYTES => {
            let n = parse_u32_arg(vm, arg(0), "byteLength")? as usize;
            let free_heap = vm.heap.max_heap_bytes.saturating_sub(vm.heap.charged_bytes());
            if n > MAX_DERIVE_BYTES || n > free_heap {
                return Err(dom_err(
                    vm,
                    "OperationError",
                    "Requested key size too large",
                ));
            }
            charge_crypto_bytes(vm, n)?;
            let mut buf = vec![0u8; n];
            if n > 0 {
                vm.host_crypto_random_bytes(&mut buf)
                    .map_err(|msg| dom_err(vm, "OperationError", &msg))?;
            }
            alloc_u8_array(vm, buf)
        }
        OP_SUBTLE_DIGEST => {
            let mut scope = vm.root_scope();
            let h_data = scope.root(arg(1));
            let hash = read_hash_arg(scope.vm(), arg(0))?;
            let d_val = scope.get(h_data);
            let (d_ptr, d_len) = resolve_buffer_arg(scope.vm(), d_val)?;
            charge_crypto_bytes(scope.vm(), d_len)?;
            let data = unsafe { core::slice::from_raw_parts(d_ptr, d_len) };
            let out = backend(scope.vm_ref())
                .digest(hash, data)
                .map_err(|e| crypto_err_to_js(scope.vm(), e))?;
            alloc_array_buffer(scope.vm(), out)
        }
        OP_SUBTLE_HMAC_SIGN => {
            let mut scope = vm.root_scope();
            let h_key = scope.root(arg(1));
            let h_data = scope.root(arg(2));
            let hash = read_hash_arg(scope.vm(), arg(0))?;
            let kv = scope.get(h_key);
            let dv = scope.get(h_data);
            let (k_ptr, k_len) = resolve_buffer_arg(scope.vm(), kv)?;
            let (d_ptr, d_len) = resolve_buffer_arg(scope.vm(), dv)?;
            charge_crypto_bytes(scope.vm(), k_len.saturating_add(d_len))?;
            let key = unsafe { core::slice::from_raw_parts(k_ptr, k_len) };
            let data = unsafe { core::slice::from_raw_parts(d_ptr, d_len) };
            let out = backend(scope.vm_ref())
                .hmac_sign(hash, key, data)
                .map_err(|e| crypto_err_to_js(scope.vm(), e))?;
            alloc_array_buffer(scope.vm(), out)
        }
        OP_SUBTLE_HMAC_VERIFY => {
            let mut scope = vm.root_scope();
            let h_key = scope.root(arg(1));
            let h_sig = scope.root(arg(2));
            let h_data = scope.root(arg(3));
            let hash = read_hash_arg(scope.vm(), arg(0))?;
            let kv = scope.get(h_key);
            let sv = scope.get(h_sig);
            let dv = scope.get(h_data);
            let (k_ptr, k_len) = resolve_buffer_arg(scope.vm(), kv)?;
            let (s_ptr, s_len) = resolve_buffer_arg(scope.vm(), sv)?;
            let (d_ptr, d_len) = resolve_buffer_arg(scope.vm(), dv)?;
            charge_crypto_bytes(scope.vm(), k_len.saturating_add(d_len))?;
            let key = unsafe { core::slice::from_raw_parts(k_ptr, k_len) };
            let sig = unsafe { core::slice::from_raw_parts(s_ptr, s_len) };
            let data = unsafe { core::slice::from_raw_parts(d_ptr, d_len) };
            let ok = backend(scope.vm_ref())
                .hmac_verify(hash, key, data, sig)
                .map_err(|e| crypto_err_to_js(scope.vm(), e))?;
            Ok(Value::from_bool(ok))
        }
        OP_SUBTLE_AES_GCM_ENCRYPT | OP_SUBTLE_AES_GCM_DECRYPT => {
            let tag_bits = parse_u32_arg(vm, arg(4), "tagLength")?;
            let (k_ptr, k_len) = resolve_buffer_arg(vm, arg(0))?;
            let (i_ptr, i_len) = resolve_buffer_arg(vm, arg(1))?;
            let (a_ptr, a_len) = if arg(2).is_undefined() {
                (core::ptr::NonNull::<u8>::dangling().as_ptr().cast_const(), 0usize)
            } else {
                resolve_buffer_arg(vm, arg(2))?
            };
            let (d_ptr, d_len) = resolve_buffer_arg(vm, arg(3))?;
            charge_crypto_bytes(vm, a_len.saturating_add(d_len))?;
            let key = unsafe { core::slice::from_raw_parts(k_ptr, k_len) };
            let iv = unsafe { core::slice::from_raw_parts(i_ptr, i_len) };
            let aad = unsafe { core::slice::from_raw_parts(a_ptr, a_len) };
            let data = unsafe { core::slice::from_raw_parts(d_ptr, d_len) };
            let res = if op == OP_SUBTLE_AES_GCM_ENCRYPT {
                backend(vm).aes_gcm_encrypt(key, iv, aad, data, tag_bits)
            } else {
                backend(vm).aes_gcm_decrypt(key, iv, aad, data, tag_bits)
            };
            let out = res.map_err(|e| crypto_err_to_js(vm, e))?;
            alloc_array_buffer(vm, out)
        }
        OP_SUBTLE_PBKDF2 => {
            let mut scope = vm.root_scope();
            let h_pwd = scope.root(arg(1));
            let h_salt = scope.root(arg(2));
            let hash = read_hash_arg(scope.vm(), arg(0))?;
            let iters = parse_u32_arg(scope.vm(), arg(3), "iterations")?;
            let bits = parse_u32_arg(scope.vm(), arg(4), "length")? as usize;
            let pv = scope.get(h_pwd);
            let sv = scope.get(h_salt);
            let (p_ptr, p_len) = resolve_buffer_arg(scope.vm(), pv)?;
            let (s_ptr, s_len) = resolve_buffer_arg(scope.vm(), sv)?;
            if iters > MAX_PBKDF2_ITERATIONS {
                return Err(dom_err(
                    scope.vm(),
                    "OperationError",
                    &format!("PBKDF2 iterations exceeds maximum ({MAX_PBKDF2_ITERATIONS})"),
                ));
            }
            let byte_len = bits / 8;
            let free_heap = scope
                .vm_ref()
                .heap
                .max_heap_bytes
                .saturating_sub(scope.vm_ref().heap.charged_bytes());
            if byte_len > MAX_DERIVE_BYTES || byte_len > free_heap {
                return Err(dom_err(
                    scope.vm(),
                    "OperationError",
                    "PBKDF2 output length too large",
                ));
            }
            let blocks = byte_len.div_ceil(hash_byte_len(hash)).max(1) as u64;
            let total_iters = (iters as u64).saturating_mul(blocks);
            if total_iters > MAX_PBKDF2_TOTAL_ITERATIONS {
                return Err(dom_err(
                    scope.vm(),
                    "OperationError",
                    &format!(
                        "PBKDF2 total work ({total_iters} HMAC rounds) exceeds maximum ({MAX_PBKDF2_TOTAL_ITERATIONS})"
                    ),
                ));
            }
            charge_crypto_bytes(scope.vm(), p_len.saturating_add(s_len))?;
            let b = backend(scope.vm_ref());
            let pwd = unsafe { core::slice::from_raw_parts(p_ptr, p_len) };
            let salt = unsafe { core::slice::from_raw_parts(s_ptr, s_len) };
            let mut aborted = false;
            let res = b.pbkdf2_derive_bits_metered(hash, pwd, salt, iters, bits, &mut |units| {
                if scope.vm().charge_runtime_fuel(units).is_err() {
                    aborted = true;
                    Err(())
                } else {
                    Ok(())
                }
            });
            if aborted {
                return Err(Value::UNDEFINED);
            }
            let out = res.map_err(|e| crypto_err_to_js(scope.vm(), e))?;
            alloc_array_buffer(scope.vm(), out)
        }
        OP_SUBTLE_HKDF => {
            let mut scope = vm.root_scope();
            let h_ikm = scope.root(arg(1));
            let h_salt = scope.root(arg(2));
            let h_info = scope.root(arg(3));
            let hash = read_hash_arg(scope.vm(), arg(0))?;
            let bits = parse_u32_arg(scope.vm(), arg(4), "length")? as usize;
            let iv = scope.get(h_ikm);
            let sv = scope.get(h_salt);
            let fv = scope.get(h_info);
            let (i_ptr, i_len) = resolve_buffer_arg(scope.vm(), iv)?;
            let (s_ptr, s_len) = resolve_buffer_arg(scope.vm(), sv)?;
            let (f_ptr, f_len) = resolve_buffer_arg(scope.vm(), fv)?;
            let byte_len = bits / 8;
            let free_heap = scope
                .vm_ref()
                .heap
                .max_heap_bytes
                .saturating_sub(scope.vm_ref().heap.charged_bytes());
            if byte_len > MAX_DERIVE_BYTES || byte_len > free_heap {
                return Err(dom_err(
                    scope.vm(),
                    "OperationError",
                    "HKDF output length too large",
                ));
            }
            charge_crypto_bytes(
                scope.vm(),
                i_len
                    .saturating_add(s_len)
                    .saturating_add(f_len)
                    .saturating_add(bits / 8),
            )?;
            let ikm = unsafe { core::slice::from_raw_parts(i_ptr, i_len) };
            let salt = unsafe { core::slice::from_raw_parts(s_ptr, s_len) };
            let info = unsafe { core::slice::from_raw_parts(f_ptr, f_len) };
            let out = backend(scope.vm_ref())
                .hkdf_derive_bits(hash, ikm, salt, info, bits)
                .map_err(|e| crypto_err_to_js(scope.vm(), e))?;
            alloc_array_buffer(scope.vm(), out)
        }
        _ => Ok(Value::UNDEFINED),
    }
}

/// Install W3C Web Cryptography API (`Crypto`, `SubtleCrypto`, `CryptoKey`, `globalThis.crypto`)
/// onto `vm`. Automatically ensures Tier 1 (`core`, including `DOMException`) is installed first.
pub fn install_subtle_crypto(vm: &mut Vm) -> Result<(), VmError> {
    if vm.web_slot(WEB_SLOT_CORE).is_undefined() {
        crate::install(vm)?;
    }
    let mod_id = crypto_mod_id(vm);
    let bridge =
        alloc_object_with_proto(vm, HeapPtr32::NULL, 12).map_err(|_| VmError::OutOfMemory)?;
    let r_b = vm.push_root(Value::from_object(bridge));
    for (name, op) in [
        ("getRandomValues", OP_CRYPTO_GET_RANDOM_VALUES),
        ("randomUUID", OP_CRYPTO_RANDOM_UUID),
        ("randomBytes", OP_CRYPTO_RANDOM_BYTES),
        ("digest", OP_SUBTLE_DIGEST),
        ("hmacSign", OP_SUBTLE_HMAC_SIGN),
        ("hmacVerify", OP_SUBTLE_HMAC_VERIFY),
        ("aesGcmEncrypt", OP_SUBTLE_AES_GCM_ENCRYPT),
        ("aesGcmDecrypt", OP_SUBTLE_AES_GCM_DECRYPT),
        ("pbkdf2", OP_SUBTLE_PBKDF2),
        ("hkdf", OP_SUBTLE_HKDF),
    ] {
        def_method(vm, vm.root_at(r_b).as_ptr().unwrap(), name, mod_id, op)?;
    }
    let b_live = vm.root_at(r_b);
    vm.pop_roots(r_b);
    let _ = run_aot_init(vm, WEB_CRYPTO_IBC, b_live)?;
    vm.sync_state_from_heap();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hex(s: &str) -> Vec<u8> {
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect()
    }
    fn to_hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }

    #[test]
    fn nist_sha_hmac_pbkdf2_hkdf_vectors() {
        let b = PureRustCryptoBackend;
        assert_eq!(
            to_hex(&b.digest(HashAlg::Sha1, b"abc").unwrap()),
            "a9993e364706816aba3e25717850c26c9cd0d89d"
        );
        assert_eq!(
            to_hex(&b.digest(HashAlg::Sha256, b"abc").unwrap()),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(
            to_hex(&b.digest(HashAlg::Sha384, b"abc").unwrap()),
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7"
        );
        assert_eq!(
            to_hex(&b.digest(HashAlg::Sha512, b"abc").unwrap()),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
        );

        let sig = b
            .hmac_sign(HashAlg::Sha256, b"Jefe", b"what do ya want for nothing?")
            .unwrap();
        assert_eq!(
            to_hex(&sig),
            "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
        );
        assert!(
            b.hmac_verify(
                HashAlg::Sha256,
                b"Jefe",
                b"what do ya want for nothing?",
                &sig
            )
            .unwrap()
        );
        let mut bad = sig.clone();
        bad[0] ^= 1;
        assert!(
            !b.hmac_verify(
                HashAlg::Sha256,
                b"Jefe",
                b"what do ya want for nothing?",
                &bad
            )
            .unwrap()
        );

        assert_eq!(
            to_hex(
                &b.pbkdf2_derive_bits(HashAlg::Sha1, b"password", b"salt", 1, 160)
                    .unwrap()
            ),
            "0c60c80f961f0e71f3a9b524af6012062fe037a6"
        );
        assert_eq!(
            to_hex(
                &b.pbkdf2_derive_bits(HashAlg::Sha256, b"password", b"salt", 1, 256)
                    .unwrap()
            ),
            "120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b"
        );

        let okm = b
            .hkdf_derive_bits(
                HashAlg::Sha256,
                &hex("0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b"),
                &hex("000102030405060708090a0b0c"),
                &hex("f0f1f2f3f4f5f6f7f8f9"),
                42 * 8,
            )
            .unwrap();
        assert_eq!(
            to_hex(&okm),
            "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"
        );
    }

    #[test]
    fn nist_aes_gcm_128_256_iv12_iv16_aad_and_tamper() {
        let b = PureRustCryptoBackend;
        let tc1 = b
            .aes_gcm_encrypt(&[0u8; 16], &[0u8; 12], &[], &[], 128)
            .unwrap();
        assert_eq!(to_hex(&tc1), "58e2fccefa7e3061367f1d57a4e7455a");
        assert_eq!(
            b.aes_gcm_decrypt(&[0u8; 16], &[0u8; 12], &[], &tc1, 128)
                .unwrap(),
            b""
        );

        let k128 = hex("feffe9928665731c6d6a8f9467308308");
        let iv12 = hex("cafebabefacedbaddecaf888");
        let aad = hex("feedfacedeadbeeffeedfacedeadbeefabaddad2");
        let pt60 = hex(
            "d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a721c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39",
        );
        let ct4 = b.aes_gcm_encrypt(&k128, &iv12, &aad, &pt60, 128).unwrap();
        assert_eq!(
            to_hex(&ct4),
            "42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e0915bc94fbc3221a5db94fae95ae7121a47"
        );
        assert_eq!(
            b.aes_gcm_decrypt(&k128, &iv12, &aad, &ct4, 128).unwrap(),
            pt60
        );

        let iv16 = hex("9313225df88406e555909c5aff5269aa");
        let pt16 = hex("d9313225f88406e5a55909c5aff5269a");
        let ct16 = b.aes_gcm_encrypt(&k128, &iv16, &aad, &pt16, 128).unwrap();
        assert_eq!(
            to_hex(&ct16),
            "47f4dd689abdbee500ad1ae94a4327c54e4779060a93d5755b09291e246fb1df"
        );
        assert_eq!(
            b.aes_gcm_decrypt(&k128, &iv16, &aad, &ct16, 128).unwrap(),
            pt16
        );

        let k256 = hex("feffe9928665731c6d6a8f9467308308feffe9928665731c6d6a8f9467308308");
        let pt32 = hex("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72");
        let ct256 = b.aes_gcm_encrypt(&k256, &iv12, &aad, &pt32, 128).unwrap();
        assert_eq!(
            to_hex(&ct256),
            "522dc1f099567d07f47f37a32a84427d643a8cdcbfe5c0c97598a2bd2555d1aacf9bffa9bd334d8240c868342b36b506"
        );
        assert_eq!(
            b.aes_gcm_decrypt(&k256, &iv12, &aad, &ct256, 128).unwrap(),
            pt32
        );

        let ct96 = b.aes_gcm_encrypt(&k256, &iv12, &aad, &pt32, 96).unwrap();
        assert_eq!(ct96.len(), pt32.len() + 12);
        assert_eq!(
            b.aes_gcm_decrypt(&k256, &iv12, &aad, &ct96, 96).unwrap(),
            pt32
        );

        let mut tampered = ct256.clone();
        *tampered.last_mut().unwrap() ^= 0x80;
        assert!(
            b.aes_gcm_decrypt(&k256, &iv12, &aad, &tampered, 128)
                .is_err()
        );
        assert!(
            b.aes_gcm_decrypt(&k256, &iv12, b"wrong aad", &ct256, 128)
                .is_err()
        );
    }

    #[test]
    fn hw_crypto_matches_software_reference_bit_for_bit() {
        let mut rng: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next_byte = || -> u8 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            (rng >> 24) as u8
        };

        // 1. Hardware GHASH (PMULL / PCLMULQDQ) vs software Shoup-table GhashTable
        for round in 0..64 {
            let mut h_bytes = [0u8; 16];
            for b in &mut h_bytes {
                *b = next_byte();
            }
            let h = u128::from_be_bytes(h_bytes);
            let tbl = GhashTable::new(h);
            let len = match round % 10 {
                0 => 0,
                1 => 1,
                2 => 15,
                3 => 16,
                4 => 48,
                5 => 63,
                6 => 64,
                7 => 65,
                8 => 128,
                _ => 319,
            };
            let data: Vec<u8> = (0..len).map(|_| next_byte()).collect();
            let init = u128::from_be_bytes(h_bytes) ^ ((round as u128) << 64);
            let mut soft = init;
            tbl.update(&mut soft, &data);
            let mut hw = init;
            if crate::crypto_hw::try_ghash_update_hw(&mut hw, h, &data) {
                assert_eq!(hw, soft, "GHASH mismatch at round={round} len={len}");
            }
        }

        // 2. Hardware SHA-256 vs sha2::Sha256 across every 64-byte padding boundary
        for len in [0usize, 1, 2, 54, 55, 56, 57, 63, 64, 65, 119, 120, 128, 256, 4097] {
            let data: Vec<u8> = (0..len).map(|_| next_byte()).collect();
            let soft = Sha256::digest(&data);
            if let Some(hw) = crate::crypto_hw::try_sha256_hw(&data) {
                assert_eq!(&hw[..], &soft[..], "SHA-256 mismatch at len={len}");
            }
        }

        // 3. Hardware ARMv8 AES / x86-64 AES-NI 128/192/256 GCTR (including 32-bit counter wraparound) vs software `aes`
        #[cfg(any(target_arch = "aarch64", target_arch = "x86_64"))]
        for key_len in [16usize, 24, 32] {
            let key: Vec<u8> = (0..key_len).map(|_| next_byte()).collect();
            let Some(hw_aes) = crate::crypto_hw::HwAesKey::new(&key) else {
                continue;
            };
            let soft_cipher = match key_len {
                16 => AesCipher::Aes128(<Aes128 as KeyInit>::new_from_slice(&key).unwrap()),
                24 => AesCipher::Aes192(<Aes192 as KeyInit>::new_from_slice(&key).unwrap()),
                _ => AesCipher::Aes256(<Aes256 as KeyInit>::new_from_slice(&key).unwrap()),
            };
            // Start counter at 0xFFFF_FFFE to exercise 32-bit inc32 wraparound across 4-way unroll
            let icb: [u8; 16] = [
                1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 0xFF, 0xFF, 0xFF, 0xFE,
            ];
            for len in [0usize, 1, 15, 16, 17, 63, 64, 65, 127, 128, 259] {
                let pt: Vec<u8> = (0..len).map(|_| next_byte()).collect();
                let mut out_hw = vec![0u8; len];
                let mut out_sw = vec![0u8; len];
                hw_aes.gctr(&icb, &pt, &mut out_hw);
                gctr(&soft_cipher, &icb, &pt, &mut out_sw);
                assert_eq!(out_hw, out_sw, "AES-{key_len} GCTR mismatch at len={len}");
            }
        }

        // 4. Hardware HMAC-SHA256, PBKDF2-SHA256, and HKDF-SHA256 vs software crates
        for klen in [0usize, 1, 32, 63, 64, 65, 100] {
            let key: Vec<u8> = (0..klen).map(|_| next_byte()).collect();
            for mlen in [0usize, 1, 55, 56, 64, 129, 512] {
                let msg: Vec<u8> = (0..mlen).map(|_| next_byte()).collect();
                if let Some(hw) = crate::crypto_hw::try_hmac_sha256_hw(&key, &msg) {
                    let mut mac = <Hmac<Sha256> as Mac>::new_from_slice(&key).unwrap();
                    mac.update(&msg);
                    assert_eq!(&hw[..], &mac.finalize().into_bytes()[..], "HMAC k={klen} m={mlen}");
                }
            }
        }
        for (plen, slen, iters, olen) in [
            (0usize, 0usize, 1u32, 16usize),
            (12, 16, 2, 32),
            (72, 64, 17, 48),
            (32, 80, 100, 64),
        ] {
            let pwd: Vec<u8> = (0..plen).map(|_| next_byte()).collect();
            let salt: Vec<u8> = (0..slen).map(|_| next_byte()).collect();
            let mut out_hw = vec![0u8; olen];
            if let Some(ok) = crate::crypto_hw::try_pbkdf2_sha256_hw(
                &pwd, &salt, iters, 8, 1, &mut out_hw, &mut |_| Ok(()),
            ) {
                assert!(ok);
                let mut out_sw = vec![0u8; olen];
                assert!(pbkdf2_chunked::<Hmac<Sha256>>(&pwd, &salt, iters, 32, &mut out_sw, &mut |_| Ok(())));
                assert_eq!(out_hw, out_sw, "PBKDF2 p={plen} s={slen} i={iters} o={olen}");
            }
        }
        for (has_salt, ilen, olen) in [(false, 0usize, 1usize), (true, 16, 32), (true, 70, 96)] {
            let salt_v: Vec<u8> = (0..20).map(|_| next_byte()).collect();
            let salt = has_salt.then_some(salt_v.as_slice());
            let ikm: Vec<u8> = (0..32).map(|_| next_byte()).collect();
            let info: Vec<u8> = (0..ilen).map(|_| next_byte()).collect();
            let mut out_hw = vec![0u8; olen];
            if crate::crypto_hw::try_hkdf_sha256_hw(salt, &ikm, &info, &mut out_hw).is_some() {
                let mut out_sw = vec![0u8; olen];
                Hkdf::<Sha256>::new(salt, &ikm).expand(&info, &mut out_sw).unwrap();
                assert_eq!(out_hw, out_sw, "HKDF salt={has_salt} info={ilen} out={olen}");
            }
        }
    }
}
