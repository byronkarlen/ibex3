//! Feature-gated pure-Rust `node:crypto` host ops (`LLP 0019`).
//!
//! Reuses `sha1`, `sha2`, `hmac`, `pbkdf2`, `hkdf`, and `subtle` already in `Cargo.lock`
//! alongside `ibex-web-core`'s `subtle-crypto` tier.

use super::{alloc_str_val, alloc_u8_array, extract_bytes, throw_io};
use hkdf::Hkdf;
use hmac::{Hmac, Mac};
use ibex_value::Value;
use ibex_vm::Vm;
use ibex_vm::coerce::to_string_val;
use pbkdf2::pbkdf2_hmac;
use sha1::Sha1;
use sha2::{Digest, Sha256, Sha384, Sha512};
use subtle::ConstantTimeEq;

pub const OP_CRYPTO_RANDOM_BYTES: u16 = 60;
pub const OP_CRYPTO_RANDOM_UUID: u16 = 61;
pub const OP_CRYPTO_TIMING_SAFE_EQ: u16 = 62;
pub const OP_CRYPTO_HASH: u16 = 63;
pub const OP_CRYPTO_HMAC: u16 = 64;
pub const OP_CRYPTO_PBKDF2: u16 = 65;
pub const OP_CRYPTO_HKDF: u16 = 66;

fn fill_os_random(buf: &mut [u8]) -> Result<(), String> {
    #[cfg(unix)]
    {
        use std::fs::File;
        use std::io::Read;
        let mut f = File::open("/dev/urandom").map_err(|e| format!("open /dev/urandom: {e}"))?;
        f.read_exact(buf)
            .map_err(|e| format!("read /dev/urandom: {e}"))
    }
    #[cfg(not(unix))]
    {
        let _ = buf;
        Err("OS CSPRNG not implemented for non-unix target yet".to_string())
    }
}

pub fn dispatch_crypto(vm: &mut Vm, args: &[Value], op: u16) -> Result<Value, Value> {
    match op {
        OP_CRYPTO_RANDOM_BYTES => {
            let raw_len = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
            if !raw_len.is_finite() || raw_len < 0.0 || raw_len > (64 * 1024 * 1024) as f64 {
                return Err(throw_io(vm, "randomBytes: size out of range (0..=64 MiB)"));
            }
            let len = raw_len as usize;
            let mut buf = vec![0u8; len];
            fill_os_random(&mut buf).map_err(|e| throw_io(vm, &e))?;
            alloc_u8_array(vm, buf)
        }
        OP_CRYPTO_RANDOM_UUID => {
            let mut b = [0u8; 16];
            fill_os_random(&mut b).map_err(|e| throw_io(vm, &e))?;
            b[6] = (b[6] & 0x0f) | 0x40;
            b[8] = (b[8] & 0x3f) | 0x80;
            let uuid = format!(
                "{:02x}{:02x}{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}-{:02x}{:02x}{:02x}{:02x}{:02x}{:02x}",
                b[0],
                b[1],
                b[2],
                b[3],
                b[4],
                b[5],
                b[6],
                b[7],
                b[8],
                b[9],
                b[10],
                b[11],
                b[12],
                b[13],
                b[14],
                b[15]
            );
            alloc_str_val(vm, &uuid)
        }
        OP_CRYPTO_TIMING_SAFE_EQ => {
            let a = extract_bytes(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let b = extract_bytes(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
            if a.len() != b.len() {
                return Err(throw_io(vm, "timingSafeEqual: length mismatch"));
            }
            Ok(Value::from_bool(bool::from(a.ct_eq(&b))))
        }
        OP_CRYPTO_HASH => {
            let alg = to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let data = extract_bytes(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
            let digest = match alg.to_ascii_lowercase().as_str() {
                "sha1" | "sha-1" => Sha1::digest(&data).to_vec(),
                "sha256" | "sha-256" => Sha256::digest(&data).to_vec(),
                "sha384" | "sha-384" => Sha384::digest(&data).to_vec(),
                "sha512" | "sha-512" => Sha512::digest(&data).to_vec(),
                other => {
                    return Err(throw_io(
                        vm,
                        &format!("unsupported hash algorithm: {other}"),
                    ));
                }
            };
            alloc_u8_array(vm, digest)
        }
        OP_CRYPTO_HMAC => {
            let alg = to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let key = extract_bytes(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
            let data = extract_bytes(vm, args.get(2).copied().unwrap_or(Value::UNDEFINED))?;
            let out = match alg.to_ascii_lowercase().as_str() {
                "sha1" | "sha-1" => {
                    let mut m = Hmac::<Sha1>::new_from_slice(&key)
                        .map_err(|e| throw_io(vm, &format!("hmac: {e}")))?;
                    m.update(&data);
                    m.finalize().into_bytes().to_vec()
                }
                "sha256" | "sha-256" => {
                    let mut m = Hmac::<Sha256>::new_from_slice(&key)
                        .map_err(|e| throw_io(vm, &format!("hmac: {e}")))?;
                    m.update(&data);
                    m.finalize().into_bytes().to_vec()
                }
                "sha384" | "sha-384" => {
                    let mut m = Hmac::<Sha384>::new_from_slice(&key)
                        .map_err(|e| throw_io(vm, &format!("hmac: {e}")))?;
                    m.update(&data);
                    m.finalize().into_bytes().to_vec()
                }
                "sha512" | "sha-512" => {
                    let mut m = Hmac::<Sha512>::new_from_slice(&key)
                        .map_err(|e| throw_io(vm, &format!("hmac: {e}")))?;
                    m.update(&data);
                    m.finalize().into_bytes().to_vec()
                }
                other => {
                    return Err(throw_io(
                        vm,
                        &format!("unsupported hmac algorithm: {other}"),
                    ));
                }
            };
            alloc_u8_array(vm, out)
        }
        OP_CRYPTO_PBKDF2 => {
            const MAX_PBKDF2_ITERS: f64 = 10_000_000.0;
            const MAX_PBKDF2_KEYLEN: f64 = 1024.0 * 1024.0;
            let pass = extract_bytes(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let salt = extract_bytes(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
            let raw_iters = args.get(2).and_then(|v| v.as_f64()).unwrap_or(1.0);
            if !raw_iters.is_finite() || !(1.0..=MAX_PBKDF2_ITERS).contains(&raw_iters) {
                return Err(throw_io(
                    vm,
                    "pbkdf2: iterations out of range (1..=10000000)",
                ));
            }
            let raw_keylen = args.get(3).and_then(|v| v.as_f64()).unwrap_or(32.0);
            if !raw_keylen.is_finite() || !(0.0..=MAX_PBKDF2_KEYLEN).contains(&raw_keylen) {
                return Err(throw_io(vm, "pbkdf2: keylen out of range (0..=1 MiB)"));
            }
            let iters = raw_iters as u32;
            let keylen = raw_keylen as usize;
            let alg = to_string_val(vm, args.get(4).copied().unwrap_or(Value::UNDEFINED))?;
            let mut out = vec![0u8; keylen];
            match alg.to_ascii_lowercase().as_str() {
                "sha1" | "sha-1" => pbkdf2_hmac::<Sha1>(&pass, &salt, iters, &mut out),
                "sha256" | "sha-256" => pbkdf2_hmac::<Sha256>(&pass, &salt, iters, &mut out),
                "sha384" | "sha-384" => pbkdf2_hmac::<Sha384>(&pass, &salt, iters, &mut out),
                "sha512" | "sha-512" => pbkdf2_hmac::<Sha512>(&pass, &salt, iters, &mut out),
                other => return Err(throw_io(vm, &format!("unsupported pbkdf2 digest: {other}"))),
            }
            alloc_u8_array(vm, out)
        }
        OP_CRYPTO_HKDF => {
            let alg = to_string_val(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let ikm = extract_bytes(vm, args.get(1).copied().unwrap_or(Value::UNDEFINED))?;
            let salt = extract_bytes(vm, args.get(2).copied().unwrap_or(Value::UNDEFINED))?;
            let info = extract_bytes(vm, args.get(3).copied().unwrap_or(Value::UNDEFINED))?;
            let alg_lc = alg.to_ascii_lowercase();
            let max_keylen: usize = match alg_lc.as_str() {
                "sha1" | "sha-1" => 255 * 20,
                "sha256" | "sha-256" => 255 * 32,
                "sha384" | "sha-384" => 255 * 48,
                "sha512" | "sha-512" => 255 * 64,
                other => return Err(throw_io(vm, &format!("unsupported hkdf digest: {other}"))),
            };
            let raw_keylen = args.get(4).and_then(|v| v.as_f64()).unwrap_or(32.0);
            if !raw_keylen.is_finite() || raw_keylen < 0.0 || raw_keylen > max_keylen as f64 {
                return Err(throw_io(vm, "hkdf: keylen out of RFC 5869 range"));
            }
            let keylen = raw_keylen as usize;
            let mut out = vec![0u8; keylen];
            let salt_opt = if salt.is_empty() {
                None
            } else {
                Some(salt.as_slice())
            };
            match alg_lc.as_str() {
                "sha1" | "sha-1" => Hkdf::<Sha1>::new(salt_opt, &ikm)
                    .expand(&info, &mut out)
                    .map_err(|_| throw_io(vm, "hkdf expand failed"))?,
                "sha256" | "sha-256" => Hkdf::<Sha256>::new(salt_opt, &ikm)
                    .expand(&info, &mut out)
                    .map_err(|_| throw_io(vm, "hkdf expand failed"))?,
                "sha384" | "sha-384" => Hkdf::<Sha384>::new(salt_opt, &ikm)
                    .expand(&info, &mut out)
                    .map_err(|_| throw_io(vm, "hkdf expand failed"))?,
                "sha512" | "sha-512" => Hkdf::<Sha512>::new(salt_opt, &ikm)
                    .expand(&info, &mut out)
                    .map_err(|_| throw_io(vm, "hkdf expand failed"))?,
                _ => unreachable!(),
            }
            alloc_u8_array(vm, out)
        }
        _ => Ok(Value::UNDEFINED),
    }
}
