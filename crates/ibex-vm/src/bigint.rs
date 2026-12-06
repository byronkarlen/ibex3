//! Arbitrary-precision ES2024 `BigInt` runtime backed by `BigIntCell`.
//!
//! Uses an inline `i64` fast path (`aux == 0`) with zero external allocations, promoting
//! seamlessly to little-endian base-2^32 limbs stored in `Heap::externals` (`FLAG_EXTERNAL`,
//! `aux == 1`) for arbitrary-precision values so GC sweeping and `IBS0` snapshots stay exact.
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — BigInt cell & external limbs

use crate::vm::Vm;
use ibex_heap::{BigIntCell, CellHeader, CellKind, FLAG_EXTERNAL, OutOfMemory};
use ibex_value::{HeapPtr32, Value};
use std::cmp::Ordering;

/// Owned arbitrary-precision signed integer (`neg == false` when `limbs.is_empty()`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BigIntVal {
    pub neg: bool,
    pub limbs: Vec<u32>, // little-endian base 2^32, no trailing zeros
}

impl BigIntVal {
    pub fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    pub fn from_i64(n: i64) -> Self {
        if n == 0 {
            return Self::zero();
        }
        let neg = n < 0;
        let mag = n.unsigned_abs();
        let lo = mag as u32;
        let hi = (mag >> 32) as u32;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        Self { neg, limbs }
    }

    pub fn from_u64(n: u64) -> Self {
        if n == 0 {
            return Self::zero();
        }
        let lo = n as u32;
        let hi = (n >> 32) as u32;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        Self { neg: false, limbs }
    }

    pub fn to_i64_exact(&self) -> Option<i64> {
        if self.limbs.is_empty() {
            return Some(0);
        }
        if self.limbs.len() > 2 {
            return None;
        }
        let lo = self.limbs[0] as u64;
        let hi = self.limbs.get(1).copied().unwrap_or(0) as u64;
        let mag = lo | (hi << 32);
        if !self.neg {
            if mag <= i64::MAX as u64 {
                Some(mag as i64)
            } else {
                None
            }
        } else if mag == (i64::MAX as u64) + 1 {
            Some(i64::MIN)
        } else if mag <= i64::MAX as u64 {
            Some(-(mag as i64))
        } else {
            None
        }
    }

    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }

    pub fn negate(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }

    fn cmp_mag(a: &[u32], b: &[u32]) -> Ordering {
        if a.len() != b.len() {
            return a.len().cmp(&b.len());
        }
        for i in (0..a.len()).rev() {
            if a[i] != b[i] {
                return a[i].cmp(&b[i]);
            }
        }
        Ordering::Equal
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let av = a.get(i).copied().unwrap_or(0) as u64;
            let bv = b.get(i).copied().unwrap_or(0) as u64;
            let s = av + bv + carry;
            out.push(s as u32);
            carry = s >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        out
    }

    /// Precondition: `a >= b` in magnitude.
    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for (i, &av_u) in a.iter().enumerate() {
            let av = av_u as i64;
            let bv = b.get(i).copied().unwrap_or(0) as i64;
            let mut d = av - bv - borrow;
            if d < 0 {
                d += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(d as u32);
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    pub fn add(&self, rhs: &Self) -> Self {
        if self.neg == rhs.neg {
            let mut r = Self {
                neg: self.neg,
                limbs: Self::add_mag(&self.limbs, &rhs.limbs),
            };
            r.normalize();
            r
        } else {
            match Self::cmp_mag(&self.limbs, &rhs.limbs) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => {
                    let mut r = Self {
                        neg: self.neg,
                        limbs: Self::sub_mag(&self.limbs, &rhs.limbs),
                    };
                    r.normalize();
                    r
                }
                Ordering::Less => {
                    let mut r = Self {
                        neg: rhs.neg,
                        limbs: Self::sub_mag(&rhs.limbs, &self.limbs),
                    };
                    r.normalize();
                    r
                }
            }
        }
    }

    pub fn sub(&self, rhs: &Self) -> Self {
        self.add(&rhs.negate())
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::zero();
        }
        let mut out = vec![0u32; self.limbs.len() + rhs.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in rhs.limbs.iter().enumerate() {
                let prod = (a as u64) * (b as u64) + (out[i + j] as u64) + carry;
                out[i + j] = prod as u32;
                carry = prod >> 32;
            }
            out[i + rhs.limbs.len()] = carry as u32;
        }
        let mut r = Self {
            neg: self.neg != rhs.neg,
            limbs: out,
        };
        r.normalize();
        r
    }

    fn bit_len(&self) -> usize {
        let Some(&top) = self.limbs.last() else {
            return 0;
        };
        (self.limbs.len() - 1) * 32 + (32 - top.leading_zeros() as usize)
    }

    fn get_bit(&self, bit: usize) -> bool {
        let w = bit / 32;
        let b = bit % 32;
        self.limbs.get(w).is_some_and(|&v| ((v >> b) & 1) != 0)
    }

    fn set_bit(&mut self, bit: usize) {
        let w = bit / 32;
        let b = bit % 32;
        if w >= self.limbs.len() {
            self.limbs.resize(w + 1, 0);
        }
        self.limbs[w] |= 1u32 << b;
    }

    fn shl1_mag(&mut self) {
        let mut carry = 0u32;
        for limb in &mut self.limbs {
            let next = *limb >> 31;
            *limb = (*limb << 1) | carry;
            carry = next;
        }
        if carry != 0 {
            self.limbs.push(carry);
        }
    }

    /// Truncated division `(quot, rem)` matching JS BigInt `/` and `%`.
    pub fn div_rem(&self, rhs: &Self) -> Result<(Self, Self), &'static str> {
        if rhs.is_zero() {
            return Err("Division by zero");
        }
        if self.is_zero() {
            return Ok((Self::zero(), Self::zero()));
        }
        if let (Some(a), Some(b)) = (self.to_i64_exact(), rhs.to_i64_exact())
            && !(a == i64::MIN && b == -1)
        {
            return Ok((Self::from_i64(a / b), Self::from_i64(a % b)));
        }
        match Self::cmp_mag(&self.limbs, &rhs.limbs) {
            Ordering::Less => return Ok((Self::zero(), self.clone())),
            Ordering::Equal => {
                let q = Self {
                    neg: self.neg != rhs.neg,
                    limbs: vec![1],
                };
                return Ok((q, Self::zero()));
            }
            Ordering::Greater => {}
        }
        let mut q = Self::zero();
        let mut r = Self::zero();
        for bit in (0..self.bit_len()).rev() {
            r.shl1_mag();
            if self.get_bit(bit) {
                if r.limbs.is_empty() {
                    r.limbs.push(1);
                } else {
                    r.limbs[0] |= 1;
                }
            }
            if Self::cmp_mag(&r.limbs, &rhs.limbs) != Ordering::Less {
                r.limbs = Self::sub_mag(&r.limbs, &rhs.limbs);
                q.set_bit(bit);
            }
        }
        q.neg = self.neg != rhs.neg;
        q.normalize();
        r.neg = self.neg;
        r.normalize();
        Ok((q, r))
    }

    pub fn pow(&self, exp: &Self) -> Result<Self, &'static str> {
        if exp.neg {
            return Err("BigInt exponent must be non-negative");
        }
        if exp.is_zero() {
            return Ok(Self::from_i64(1));
        }
        let Some(e) = exp.to_i64_exact() else {
            return Err("BigInt exponent too large");
        };
        if e > 1_000_000 && self.limbs != [1] && !self.is_zero() {
            return Err("BigInt result too large");
        }
        let mut base = self.clone();
        let mut result = Self::from_i64(1);
        let mut n = e as u64;
        while n > 0 {
            if (n & 1) != 0 {
                result = result.mul(&base);
                if result.limbs.len() > 32_768 {
                    return Err("BigInt maximum size exceeded");
                }
            }
            n >>= 1;
            if n > 0 {
                base = base.mul(&base);
                if base.limbs.len() > 32_768 {
                    return Err("BigInt maximum size exceeded");
                }
            }
        }
        Ok(result)
    }

    /// Two's complement representation `(sign_word, words)` of length `len` for bitwise ops.
    fn to_twos_complement(&self, len: usize) -> Vec<u32> {
        let mut out = vec![0u32; len];
        for (i, &w) in self.limbs.iter().enumerate().take(len) {
            out[i] = w;
        }
        if !self.neg {
            return out;
        }
        // Invert + 1
        let mut carry = 1u64;
        for w in &mut out {
            let v = (!*w) as u64 + carry;
            *w = v as u32;
            carry = v >> 32;
        }
        out
    }

    fn from_twos_complement(mut words: Vec<u32>, neg: bool) -> Self {
        if !neg {
            let mut r = Self { neg: false, limbs: words };
            r.normalize();
            return r;
        }
        // Invert + 1 to get magnitude
        let mut carry = 1u64;
        for w in &mut words {
            let v = (!*w) as u64 + carry;
            *w = v as u32;
            carry = v >> 32;
        }
        if carry != 0 {
            words.push(carry as u32);
        }
        let mut r = Self { neg: true, limbs: words };
        r.normalize();
        r
    }

    pub fn bit_and(&self, rhs: &Self) -> Self {
        let len = self.limbs.len().max(rhs.limbs.len()) + 1;
        let a = self.to_twos_complement(len);
        let b = rhs.to_twos_complement(len);
        let words: Vec<u32> = (0..len).map(|i| a[i] & b[i]).collect();
        Self::from_twos_complement(words, self.neg && rhs.neg)
    }

    pub fn bit_or(&self, rhs: &Self) -> Self {
        let len = self.limbs.len().max(rhs.limbs.len()) + 1;
        let a = self.to_twos_complement(len);
        let b = rhs.to_twos_complement(len);
        let words: Vec<u32> = (0..len).map(|i| a[i] | b[i]).collect();
        Self::from_twos_complement(words, self.neg || rhs.neg)
    }

    pub fn bit_xor(&self, rhs: &Self) -> Self {
        let len = self.limbs.len().max(rhs.limbs.len()) + 1;
        let a = self.to_twos_complement(len);
        let b = rhs.to_twos_complement(len);
        let words: Vec<u32> = (0..len).map(|i| a[i] ^ b[i]).collect();
        Self::from_twos_complement(words, self.neg ^ rhs.neg)
    }

    pub fn bit_not(&self) -> Self {
        // ~x === -(x + 1)
        self.add(&Self::from_i64(1)).negate()
    }

    pub fn shl(&self, shift: i64) -> Result<Self, &'static str> {
        if shift < 0 {
            return Ok(self.shr(-shift));
        }
        if self.is_zero() || shift == 0 {
            return Ok(self.clone());
        }
        let s = shift as usize;
        if s > 1_048_576 {
            return Err("BigInt maximum size exceeded");
        }
        let word_shift = s / 32;
        let bit_shift = s % 32;
        let mut out = vec![0u32; word_shift + self.limbs.len() + 1];
        let mut carry = 0u32;
        for (i, &w) in self.limbs.iter().enumerate() {
            if bit_shift == 0 {
                out[i + word_shift] = w;
            } else {
                out[i + word_shift] = (w << bit_shift) | carry;
                carry = w >> (32 - bit_shift);
            }
        }
        if carry != 0 {
            out[word_shift + self.limbs.len()] = carry;
        }
        let mut r = Self {
            neg: self.neg,
            limbs: out,
        };
        r.normalize();
        Ok(r)
    }

    pub fn shr(&self, shift: i64) -> Self {
        if shift < 0 {
            return self.shl(-shift).unwrap_or_else(|_| Self::zero());
        }
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        let s = shift as usize;
        let word_shift = s / 32;
        let bit_shift = s % 32;
        if word_shift >= self.limbs.len() {
            return if self.neg {
                Self::from_i64(-1)
            } else {
                Self::zero()
            };
        }
        // Check if any shifted-out bit was non-zero (for floor rounding of negative numbers).
        let mut had_low_bit = false;
        for &w in &self.limbs[..word_shift] {
            if w != 0 {
                had_low_bit = true;
                break;
            }
        }
        if !had_low_bit && bit_shift > 0 && (self.limbs[word_shift] & ((1u32 << bit_shift) - 1)) != 0 {
            had_low_bit = true;
        }
        let mut out = Vec::with_capacity(self.limbs.len() - word_shift);
        for i in word_shift..self.limbs.len() {
            let lo = self.limbs[i] >> bit_shift;
            let hi = if bit_shift > 0 && i + 1 < self.limbs.len() {
                self.limbs[i + 1] << (32 - bit_shift)
            } else {
                0
            };
            out.push(lo | hi);
        }
        let mut r = Self {
            neg: self.neg,
            limbs: out,
        };
        r.normalize();
        if self.neg && had_low_bit {
            r = r.sub(&Self::from_i64(1));
        }
        r
    }

    pub fn to_radix_string(&self, radix: u32) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        if let Some(n) = self.to_i64_exact()
            && radix == 10
        {
            return n.to_string();
        }
        const DIGITS: &[u8] = b"0123456789abcdefghijklmnopqrstuvwxyz";
        let mut cur = self.limbs.clone();
        let mut chars = Vec::new();
        while !cur.is_empty() {
            let mut rem = 0u64;
            for w in cur.iter_mut().rev() {
                let v = (rem << 32) | (*w as u64);
                *w = (v / radix as u64) as u32;
                rem = v % radix as u64;
            }
            while cur.last() == Some(&0) {
                cur.pop();
            }
            chars.push(DIGITS[rem as usize] as char);
        }
        if self.neg {
            chars.push('-');
        }
        chars.into_iter().rev().collect()
    }

    pub fn parse_str(raw: &str) -> Result<Self, String> {
        let s = raw.trim();
        if s.is_empty() {
            return Ok(Self::zero());
        }
        let (neg, rest) = if let Some(r) = s.strip_prefix('-') {
            (true, r)
        } else if let Some(r) = s.strip_prefix('+') {
            (false, r)
        } else {
            (false, s)
        };
        let (radix, digits) = if let Some(r) = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X")) {
            (16u32, r)
        } else if let Some(r) = rest.strip_prefix("0o").or_else(|| rest.strip_prefix("0O")) {
            (8u32, r)
        } else if let Some(r) = rest.strip_prefix("0b").or_else(|| rest.strip_prefix("0B")) {
            (2u32, r)
        } else {
            (10u32, rest)
        };
        if digits.is_empty() {
            return Err(format!("Cannot convert {raw} to a BigInt"));
        }
        let mut acc = Self::zero();
        let r_big = Self::from_u64(radix as u64);
        for b in digits.bytes() {
            if b == b'_' {
                continue;
            }
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u32,
                b'a'..=b'z' => (b - b'a' + 10) as u32,
                b'A'..=b'Z' => (b - b'A' + 10) as u32,
                _ => return Err(format!("Cannot convert {raw} to a BigInt")),
            };
            if d >= radix {
                return Err(format!("Cannot convert {raw} to a BigInt"));
            }
            acc = acc.mul(&r_big).add(&Self::from_u64(d as u64));
        }
        acc.neg = neg;
        acc.normalize();
        Ok(acc)
    }

    pub fn shr_checked(&self, shift: i64) -> Result<Self, &'static str> {
        if shift < 0 {
            let neg = shift
                .checked_neg()
                .ok_or("BigInt maximum size exceeded")?;
            return self.shl(neg);
        }
        Ok(self.shr(shift))
    }

    pub fn shl_bigint(&self, rhs: &Self) -> Result<Self, &'static str> {
        if let Some(s) = rhs.to_i64_exact() {
            if s == i64::MIN {
                return Ok(if self.neg { Self::from_i64(-1) } else { Self::zero() });
            }
            return self.shl(s);
        }
        if rhs.neg {
            Ok(if self.neg { Self::from_i64(-1) } else { Self::zero() })
        } else if self.is_zero() {
            Ok(Self::zero())
        } else {
            Err("BigInt maximum size exceeded")
        }
    }

    pub fn shr_bigint(&self, rhs: &Self) -> Result<Self, &'static str> {
        if let Some(s) = rhs.to_i64_exact() {
            return self.shr_checked(s);
        }
        if !rhs.neg {
            Ok(if self.neg { Self::from_i64(-1) } else { Self::zero() })
        } else if self.is_zero() {
            Ok(Self::zero())
        } else {
            Err("BigInt maximum size exceeded")
        }
    }

    /// Exact mathematical comparison between an arbitrary-precision `BigIntVal` and an IEEE-754 `f64`.
    /// Returns `None` if `n` is `NaN`.
    pub fn cmp_f64(&self, n: f64) -> Option<Ordering> {
        if n.is_nan() {
            return None;
        }
        if n == f64::INFINITY {
            return Some(Ordering::Less);
        }
        if n == f64::NEG_INFINITY {
            return Some(Ordering::Greater);
        }
        if n == 0.0 {
            return Some(if self.is_zero() {
                Ordering::Equal
            } else if self.neg {
                Ordering::Less
            } else {
                Ordering::Greater
            });
        }
        if self.is_zero() {
            return Some(if n > 0.0 {
                Ordering::Less
            } else {
                Ordering::Greater
            });
        }
        let n_neg = n.is_sign_negative();
        if self.neg != n_neg {
            return Some(if self.neg {
                Ordering::Less
            } else {
                Ordering::Greater
            });
        }
        let bits = n.to_bits();
        let exp_raw = ((bits >> 52) & 0x7ff) as i32;
        let frac = bits & ((1u64 << 52) - 1);
        let mag_ord = if exp_raw == 0 {
            // Subnormal: 0 < |n| < 1 <= |self|
            Ordering::Greater
        } else {
            let unbiased = exp_raw - 1023;
            let mantissa = (1u64 << 52) | frac;
            if unbiased < 0 {
                Ordering::Greater
            } else if unbiased >= 52 {
                let n_mag = Self::from_u64(mantissa)
                    .shl((unbiased - 52) as i64)
                    .expect("f64 shift <= 971");
                Self::cmp_mag(&self.limbs, &n_mag.limbs)
            } else {
                let frac_bits = 52 - unbiased;
                let int_part = mantissa >> frac_bits;
                let rem = mantissa & ((1u64 << frac_bits) - 1);
                let int_bi = Self::from_u64(int_part);
                match Self::cmp_mag(&self.limbs, &int_bi.limbs) {
                    Ordering::Equal if rem != 0 => Ordering::Less,
                    other => other,
                }
            }
        };
        Some(if n_neg { mag_ord.reverse() } else { mag_ord })
    }

    pub fn to_f64(&self) -> f64 {
        if self.is_zero() {
            return 0.0;
        }
        let mut acc = 0.0f64;
        for &w in self.limbs.iter().rev() {
            acc = acc * 4294967296.0 + (w as f64);
        }
        if self.neg { -acc } else { acc }
    }
}

impl Ord for BigIntVal {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => Self::cmp_mag(&self.limbs, &other.limbs),
            (true, true) => Self::cmp_mag(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigIntVal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Allocate a `BigIntCell` on the VM heap (inline `i64` if it fits, else external limb store).
pub fn alloc_bigint(vm: &mut Vm, val: &BigIntVal) -> Result<Value, OutOfMemory> {
    if let Some(i) = val.to_i64_exact() {
        let ptr = vm.alloc_gc(core::mem::size_of::<BigIntCell>())?;
        unsafe {
            let cell = vm.heap.ptr_to_raw(ptr) as *mut BigIntCell;
            (*cell).header = CellHeader::new(CellKind::BigInt, 0, 0, 0);
            (*cell).inline_i64 = i;
            (*cell).ept_handle = 0;
            (*cell).ept_pad = 0;
        }
        return Ok(Value::from_bigint(ptr));
    }
    let mut bytes = Vec::with_capacity(val.limbs.len() * 4);
    for &w in &val.limbs {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    // Allocate and root a placeholder inline `BigIntCell` BEFORE `alloc_external_gc` so a
    // major GC inside `alloc_gc` can never sweep an unrooted external limb store.
    let cell_ptr = vm.alloc_gc(core::mem::size_of::<BigIntCell>())?;
    unsafe {
        let cell = vm.heap.ptr_to_raw(cell_ptr) as *mut BigIntCell;
        (*cell).header = CellHeader::new(CellKind::BigInt, 0, 0, 0);
        (*cell).inline_i64 = 0;
        (*cell).ept_handle = 0;
        (*cell).ept_pad = 0;
    }
    let mut scope = vm.root_scope();
    let h_cell = scope.root(Value::from_bigint(cell_ptr));
    let (ext_id, ept_handle) = scope
        .vm()
        .alloc_external_gc(bytes.into_boxed_slice(), ibex_heap::EPT_KIND_BIGINT)?;
    let ptr = scope.get_ptr(h_cell);
    let sign_bit = if val.neg { 0x8000_0000u32 } else { 0u32 };
    let extra = sign_bit | (val.limbs.len() as u32 & 0x7FFF_FFFF);
    unsafe {
        let cell = scope.vm_ref().heap.ptr_to_raw(ptr) as *mut BigIntCell;
        (*cell).header = CellHeader::new(CellKind::BigInt, FLAG_EXTERNAL, 1, extra);
        (*cell).inline_i64 = ext_id as i64;
        (*cell).ept_handle = ept_handle;
        (*cell).ept_pad = 0;
    }
    Ok(Value::from_bigint(ptr))
}

/// Read a `BigIntVal` from a `BigIntCell` pointer.
pub fn read_bigint(vm: &Vm, ptr: HeapPtr32) -> BigIntVal {
    unsafe {
        let cell = &*(vm.heap.ptr_to_raw(ptr) as *const BigIntCell);
        if cell.header.aux() == 0 {
            return BigIntVal::from_i64(cell.inline_i64);
        }
        let neg = (cell.header.extra & 0x8000_0000) != 0;
        let n = (cell.header.extra & 0x7FFF_FFFF) as usize;
        let raw = vm
            .heap
            .ept
            .resolve_subslice(cell.ept_handle, ibex_heap::EPT_KIND_BIGINT, 0, n.saturating_mul(4))
            .unwrap_or(&[]);
        let mut limbs = Vec::with_capacity(raw.len() / 4);
        for &chunk in raw.as_chunks::<4>().0 {
            limbs.push(u32::from_le_bytes(chunk));
        }
        let mut r = BigIntVal { neg, limbs };
        r.normalize();
        r
    }
}

pub fn bigint_to_string(vm: &Vm, ptr: HeapPtr32, radix: u32) -> String {
    read_bigint(vm, ptr).to_radix_string(radix)
}

pub fn bigint_eq(vm: &Vm, a: HeapPtr32, b: HeapPtr32) -> bool {
    if a == b {
        return true;
    }
    read_bigint(vm, a) == read_bigint(vm, b)
}

pub fn bigint_cmp(vm: &Vm, a: HeapPtr32, b: HeapPtr32) -> Ordering {
    read_bigint(vm, a).cmp(&read_bigint(vm, b))
}

/// Builtin `BigInt(value)`.
pub fn builtin_bigint_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let raw_v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let v = crate::coerce::to_primitive(vm, raw_v, crate::coerce::PrimHint::Number)?;
    let bi = if v.is_bigint() {
        return Ok(v);
    } else if let Some(b) = v.as_bool() {
        BigIntVal::from_i64(if b { 1 } else { 0 })
    } else if let Some(n) = v.as_f64() {
        if !n.is_finite() || n.fract() != 0.0 {
            return Err(vm.make_range_error("The number cannot be converted to a BigInt because it is not an integer"));
        }
        if n.abs() < 9_007_199_254_740_992.0 {
            BigIntVal::from_i64(n as i64)
        } else {
            BigIntVal::parse_str(&format!("{n:.0}")).map_err(|e| vm.make_syntax_error(&e))?
        }
    } else if v.is_string() {
        let s = vm.format_value(v);
        crate::coerce::parse_js_string_to_bigint(&s)
            .ok_or_else(|| vm.make_syntax_error(&format!("Cannot convert {s} to a BigInt")))?
    } else {
        return Err(vm.make_type_error("Cannot convert value to a BigInt"));
    };
    alloc_bigint(vm, &bi).map_err(|_| vm.make_range_error("Out of memory"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bigint_large_arithmetic_and_bitwise() {
        let a = BigIntVal::parse_str("0x1_0000_0000_0000_0000").unwrap(); // 2^64
        let b = BigIntVal::parse_str("123456789012345678901234567890").unwrap();
        let prod = a.mul(&b);
        let (q, r) = prod.div_rem(&a).unwrap();
        assert_eq!(q, b);
        assert!(r.is_zero());

        let p = BigIntVal::from_i64(2).pow(&BigIntVal::from_i64(100)).unwrap();
        assert_eq!(p.to_radix_string(10), "1267650600228229401496703205376");
        assert_eq!(p.shr(100), BigIntVal::from_i64(1));
        assert_eq!(BigIntVal::from_i64(-5).shr(1), BigIntVal::from_i64(-3));
        assert_eq!(BigIntVal::from_i64(-1).bit_and(&BigIntVal::from_i64(0xff)), BigIntVal::from_i64(0xff));
    }
}
