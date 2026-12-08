//! 1-byte ASCII/Latin-1 and 2-byte UTF-16 heap strings, interned property atoms,
//! and SIMD-accelerated ASCII validation/comparison helpers.
//!
//! @ref LLP 0001#3-core-vm-architecture — 1-byte/2-byte strings and SIMD ASCII

use ibex_heap::{
    CellHeader, CellKind, EPT_KIND_STRING, FLAG_EXTERNAL, FLAG_TWO_BYTE, Heap,
    LARGE_PAYLOAD_THRESHOLD, OutOfMemory, RootVisitor, StringExternalCell, StringInlineCell,
    StringSliceCell, string_inline_size,
};
use ibex_value::{HeapPtr32, Value};
use std::collections::HashMap;

/// Fast FNV-1a 32-bit hash matching `ibex_bc::format::fnv1a_str`.
#[inline]
pub fn fnv1a_bytes(bytes: &[u8]) -> u32 {
    let mut h: u32 = 0x811c_9dc5;
    for &b in bytes {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h
}

/// Fast SIMD-accelerated ASCII check (SSE2/AVX2 on x86_64, NEON on aarch64, SWAR fallback).
#[inline]
pub fn is_all_ascii(bytes: &[u8]) -> bool {
    crate::simd::is_ascii_simd(bytes)
}

/// SIMD-accelerated substring search over 1-byte Latin-1 / ASCII buffers.
#[inline]
pub fn find_bytes_index_of(haystack: &[u8], needle: &[u8], from: usize) -> Option<usize> {
    let hlen = haystack.len();
    let nlen = needle.len();
    let start = from.min(hlen);
    if nlen == 0 {
        return Some(start);
    }
    if nlen > hlen || start > hlen - nlen {
        return None;
    }
    let first = needle[0];
    if nlen == 1 {
        return crate::simd::find_byte_simd(&haystack[start..], first).map(|r| start + r);
    }
    let limit = hlen - nlen + 1;
    let mut pos = start;
    while pos < limit {
        let rel = crate::simd::find_byte_simd(&haystack[pos..limit], first)?;
        pos += rel;
        if &haystack[pos..pos + nlen] == needle {
            return Some(pos);
        }
        pos += 1;
    }
    None
}

/// SIMD-accelerated substring search over UTF-16 slices (`&[u16]`).
#[inline]
pub fn find_u16_index_of(haystack: &[u16], needle: &[u16], from: usize) -> Option<usize> {
    let hlen = haystack.len();
    let nlen = needle.len();
    let start = from.min(hlen);
    if nlen == 0 {
        return Some(start);
    }
    if nlen > hlen || start > hlen - nlen {
        return None;
    }
    let first = needle[0];
    if nlen == 1 {
        return crate::simd::find_u16_simd(&haystack[start..], first).map(|r| start + r);
    }
    let limit = hlen - nlen + 1;
    let mut pos = start;
    while pos < limit {
        let rel = crate::simd::find_u16_simd(&haystack[pos..limit], first)?;
        pos += rel;
        if &haystack[pos..pos + nlen] == needle {
            return Some(pos);
        }
        pos += 1;
    }
    None
}

/// Zero-copy SIMD-accelerated `indexOf` / `includes` directly on heap string cells
/// (handles all 1-byte/2-byte combinations in UTF-16 code-unit offsets).
///
/// # Safety
/// Both `haystack` and `needle` must point to valid string cells inside `heap`.
pub unsafe fn heap_string_index_of(
    heap: &Heap,
    haystack: HeapPtr32,
    needle: HeapPtr32,
    from: usize,
) -> Option<usize> {
    let (rh, tb_h, hlen_u32, _) = unsafe { string_parts(heap, haystack) };
    let (rn, tb_n, nlen_u32, _) = unsafe { string_parts(heap, needle) };
    let hlen = hlen_u32 as usize;
    let nlen = nlen_u32 as usize;
    let start = from.min(hlen);
    if nlen == 0 {
        return Some(start);
    }
    if nlen > hlen || start > hlen - nlen {
        return None;
    }
    let limit = hlen - nlen + 1;
    match (tb_h, tb_n) {
        (false, false) => find_bytes_index_of(rh, rn, start),
        (true, true) => {
            let first = u16::from_le_bytes([rn[0], rn[1]]);
            if nlen == 1 {
                return crate::simd::find_u16_le_bytes_simd(&rh[start * 2..], first)
                    .map(|r| start + r);
            }
            let mut pos = start;
            while pos < limit {
                let rel = crate::simd::find_u16_le_bytes_simd(&rh[pos * 2..limit * 2], first)?;
                pos += rel;
                if &rh[pos * 2..(pos + nlen) * 2] == rn {
                    return Some(pos);
                }
                pos += 1;
            }
            None
        }
        (true, false) => {
            let first = rn[0] as u16;
            if nlen == 1 {
                return crate::simd::find_u16_le_bytes_simd(&rh[start * 2..], first)
                    .map(|r| start + r);
            }
            let mut pos = start;
            while pos < limit {
                let rel = crate::simd::find_u16_le_bytes_simd(&rh[pos * 2..limit * 2], first)?;
                pos += rel;
                if crate::simd::equal_u8_u16_le_simd(&rn[1..], &rh[(pos + 1) * 2..(pos + nlen) * 2])
                {
                    return Some(pos);
                }
                pos += 1;
            }
            None
        }
        (false, true) => {
            let first = u16::from_le_bytes([rn[0], rn[1]]);
            if first > 0xFF {
                return None;
            }
            let first_b = first as u8;
            let mut pos = start;
            while pos < limit {
                let rel = crate::simd::find_byte_simd(&rh[pos..limit], first_b)?;
                pos += rel;
                if crate::simd::equal_u8_u16_le_simd(&rh[pos + 1..pos + nlen], &rn[2..nlen * 2]) {
                    return Some(pos);
                }
                pos += 1;
            }
            None
        }
    }
}

/// Read the raw payload slice, `is_two_byte`, `utf16_len`, and `hash` of any heap string cell.
///
/// # Safety
/// `ptr` must point to a valid `StringInline`, `StringExternal`, or `StringSlice` cell inside `heap`.
///
/// @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — EPT-mediated external string resolution
#[inline]
pub unsafe fn string_parts(heap: &Heap, ptr: HeapPtr32) -> (&[u8], bool, u32, u32) {
    let cage_base = heap.cage_base() as *const u8;
    let p = unsafe { cage_base.add(ptr.raw() as usize) };
    let hdr = unsafe { *(p as *const CellHeader) };
    let is_two_byte = (hdr.flags() & FLAG_TWO_BYTE) != 0;
    let utf16_len = hdr.extra;
    match hdr.kind() {
        Some(CellKind::StringInline) => {
            let s = unsafe { &*(p as *const StringInlineCell) };
            let raw = unsafe {
                core::slice::from_raw_parts(
                    p.add(core::mem::size_of::<StringInlineCell>()),
                    s.byte_len as usize,
                )
            };
            (raw, is_two_byte, utf16_len, s.hash)
        }
        Some(CellKind::StringSlice) => {
            let s = unsafe { &*(p as *const StringSliceCell) };
            let pp = unsafe { cage_base.add(s.parent.raw() as usize) };
            let phdr = unsafe { *(pp as *const CellHeader) };
            let raw = if phdr.kind() == Some(CellKind::StringInline) {
                let pi = unsafe { &*(pp as *const StringInlineCell) };
                let start = (s.byte_offset as usize).min(pi.byte_len as usize);
                let end = start
                    .saturating_add(s.byte_len as usize)
                    .min(pi.byte_len as usize);
                unsafe {
                    core::slice::from_raw_parts(
                        pp.add(core::mem::size_of::<StringInlineCell>() + start),
                        end - start,
                    )
                }
            } else {
                let pe = unsafe { &*(pp as *const StringExternalCell) };
                unsafe {
                    heap.ept
                        .resolve_subslice(
                            pe.ept_handle,
                            EPT_KIND_STRING,
                            s.byte_offset as usize,
                            s.byte_len as usize,
                        )
                        .unwrap_or(&[])
                }
            };
            let max_units = if is_two_byte { raw.len() / 2 } else { raw.len() };
            (raw, is_two_byte, utf16_len.min(max_units as u32), s.hash)
        }
        _ => {
            let s = unsafe { &*(p as *const StringExternalCell) };
            let raw = unsafe {
                heap.ept
                    .resolve_subslice(s.ept_handle, EPT_KIND_STRING, 0, s.byte_len as usize)
                    .unwrap_or(&[])
            };
            let max_units = if is_two_byte { raw.len() / 2 } else { raw.len() };
            (raw, is_two_byte, utf16_len.min(max_units as u32), s.hash)
        }
    }
}

pub use crate::string_es2024::{
    decode_utf16_strict, decode_wtf8_to_utf16, encode_utf16_to_wtf8, has_unpaired_surrogate,
};

/// Extract exact UTF-16 code units from any heap string cell without lossy replacement.
///
/// # Safety
/// `ptr` must point to a valid string cell inside `heap`.
pub unsafe fn heap_string_to_utf16_units(heap: &Heap, ptr: HeapPtr32) -> Vec<u16> {
    let (raw, is_two_byte, _, _) = unsafe { string_parts(heap, ptr) };
    if !is_two_byte {
        raw.iter().map(|&b| b as u16).collect()
    } else {
        raw.as_chunks::<2>()
            .0
            .iter()
            .map(|&c| u16::from_le_bytes(c))
            .collect()
    }
}

/// Append a heap string cell onto `out` without an intermediate allocation.
///
/// # Safety
/// `ptr` must point to a valid string cell inside `heap`.
pub unsafe fn push_heap_string(out: &mut String, heap: &Heap, ptr: HeapPtr32) {
    let (raw, is_two_byte, _, _) = unsafe { string_parts(heap, ptr) };
    if !is_two_byte {
        if is_all_ascii(raw) {
            out.push_str(unsafe { core::str::from_utf8_unchecked(raw) });
        } else {
            out.extend(raw.iter().map(|&b| b as char));
        }
        return;
    }
    let units = raw
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&c| u16::from_le_bytes(c));
    out.extend(char::decode_utf16(units).map(|c| c.unwrap_or(char::REPLACEMENT_CHARACTER)));
}

/// Compare a heap string against a UTF-16 code-unit slice in JS lexicographical order.
///
/// # Safety
/// `a` must point to a valid string cell inside `heap`.
pub unsafe fn heap_string_cmp_units(
    heap: &Heap,
    a: HeapPtr32,
    units: &[u16],
) -> core::cmp::Ordering {
    let (raw, two_byte, len, _) = unsafe { string_parts(heap, a) };
    let len = len as usize;
    for (i, &ub) in units.iter().enumerate().take(len) {
        let ua = if two_byte {
            u16::from_le_bytes([raw[i * 2], raw[i * 2 + 1]])
        } else {
            raw[i] as u16
        };
        if ua != ub {
            return ua.cmp(&ub);
        }
    }
    len.cmp(&units.len())
}

/// Convert a heap string cell to an owned Rust `String`.
///
/// # Safety
/// `ptr` must point to a valid string cell inside `heap`.
pub unsafe fn heap_string_to_rust(heap: &Heap, ptr: HeapPtr32) -> String {
    let (raw, is_two_byte, _, _) = unsafe { string_parts(heap, ptr) };
    if !is_two_byte {
        if is_all_ascii(raw) {
            // SAFETY: all bytes < 0x80 are valid UTF-8.
            return unsafe { String::from_utf8_unchecked(raw.to_vec()) };
        }
        // Latin-1 bytes 0..=255 -> UTF-8
        return raw.iter().map(|&b| b as char).collect();
    }
    let units: Vec<u16> = raw
        .as_chunks::<2>()
        .0
        .iter()
        .map(|&c| u16::from_le_bytes(c))
        .collect();
    String::from_utf16_lossy(&units)
}

/// Compare two heap strings for exact JS equality (`===`).
///
/// # Safety
/// Both `a` and `b` must point to valid string cells inside `heap`.
#[inline]
pub unsafe fn heap_strings_equal(heap: &Heap, a: HeapPtr32, b: HeapPtr32) -> bool {
    if a == b {
        return true;
    }
    let (ra, tb_a, len_a, ha) = unsafe { string_parts(heap, a) };
    let (rb, tb_b, len_b, hb) = unsafe { string_parts(heap, b) };
    if len_a != len_b {
        return false;
    }
    if tb_a == tb_b {
        if ha != 0 && hb != 0 && ha != hb {
            return false;
        }
        return ra == rb;
    }
    // Cross 1-byte vs 2-byte comparison
    let (one, two) = if !tb_a { (ra, rb) } else { (rb, ra) };
    crate::simd::equal_u8_u16_le_simd(one, two)
}

/// Lexicographical UTF-16 code-unit ordering for JS `<` / `>` string comparisons.
///
/// # Safety
/// Both `a` and `b` must point to valid string cells inside `heap`.
pub unsafe fn heap_strings_cmp(heap: &Heap, a: HeapPtr32, b: HeapPtr32) -> core::cmp::Ordering {
    if a == b {
        return core::cmp::Ordering::Equal;
    }
    let (ra, tb_a, len_a, _) = unsafe { string_parts(heap, a) };
    let (rb, tb_b, len_b, _) = unsafe { string_parts(heap, b) };
    if !tb_a && !tb_b {
        return ra.cmp(rb);
    }
    let min_len = len_a.min(len_b) as usize;
    for i in 0..min_len {
        let ua = if tb_a {
            u16::from_le_bytes([ra[i * 2], ra[i * 2 + 1]])
        } else {
            ra[i] as u16
        };
        let ub = if tb_b {
            u16::from_le_bytes([rb[i * 2], rb[i * 2 + 1]])
        } else {
            rb[i] as u16
        };
        if ua != ub {
            return ua.cmp(&ub);
        }
    }
    len_a.cmp(&len_b)
}

/// Root wrapper keeping one newly allocated cell pointer rooted across `alloc_external_gc`
/// so major GC can never sweep an unattached external payload or leave a stale `HeapPtr32`.
struct WithOnePtrRoot<'a> {
    inner: &'a mut dyn RootVisitor,
    ptr: HeapPtr32,
}

impl RootVisitor for WithOnePtrRoot<'_> {
    fn visit_roots(&mut self, visitor: &mut dyn ibex_heap::SlotVisitor) {
        self.inner.visit_roots(visitor);
        visitor.visit_ptr(&mut self.ptr);
    }
    fn begin_major_gc(&mut self) {
        self.inner.begin_major_gc();
    }
    fn on_live_native_fn(
        &mut self,
        builtin_id: u32,
        bound_cap: &mut u32,
        visitor: &mut dyn ibex_heap::SlotVisitor,
    ) {
        self.inner.on_live_native_fn(builtin_id, bound_cap, visitor);
    }
    fn on_live_host_cap(&mut self, builtin_id: u32, slot: u32, aux: u16) {
        self.inner.on_live_host_cap(builtin_id, slot, aux);
    }
    fn on_live_object_shape(&mut self, shape_id: u32) {
        self.inner.on_live_object_shape(shape_id);
    }
    fn finish_major_gc(&mut self, commit: bool) {
        self.inner.finish_major_gc(commit);
    }
}

fn alloc_external_string_cell(
    heap: &mut Heap,
    payload: Box<[u8]>,
    extra_flags: u32,
    unit_len: usize,
    byte_len: usize,
    hash: u32,
    roots: &mut dyn RootVisitor,
) -> Result<HeapPtr32, OutOfMemory> {
    let ptr = heap.alloc_gc(core::mem::size_of::<StringExternalCell>(), roots)?;
    unsafe {
        *(heap.ptr_to_raw(ptr) as *mut StringExternalCell) = StringExternalCell {
            header: CellHeader::new(CellKind::StringExternal, 0, 0, 0),
            hash: 0,
            ext_id: 0,
            ept_handle: 0,
            ept_pad: 0,
            byte_len: 0,
            pad: 0,
        };
    }
    let mut rooted = WithOnePtrRoot { inner: roots, ptr };
    let (ext_id, ept_handle) = heap.alloc_external_gc(payload, EPT_KIND_STRING, &mut rooted)?;
    let ptr = rooted.ptr;
    unsafe {
        let cell = heap.ptr_to_raw(ptr) as *mut StringExternalCell;
        (*cell).header = CellHeader::new(
            CellKind::StringExternal,
            FLAG_EXTERNAL | extra_flags,
            0,
            unit_len as u32,
        );
        (*cell).hash = hash;
        (*cell).ext_id = ext_id;
        (*cell).ept_handle = ept_handle;
        (*cell).ept_pad = 0;
        (*cell).byte_len = byte_len as u32;
        (*cell).pad = 0;
    }
    Ok(ptr)
}

/// Allocate a 1-byte ASCII/Latin-1 string taking ownership of `bytes` (zero-copy for external strings >16 KiB!).
pub fn alloc_ascii_owned(
    heap: &mut Heap,
    bytes: Vec<u8>,
    roots: &mut dyn RootVisitor,
) -> Result<HeapPtr32, OutOfMemory> {
    let len = bytes.len();
    if len <= LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
        return alloc_ascii_string(heap, &bytes, roots);
    }
    alloc_external_string_cell(heap, bytes.into_boxed_slice(), 0, len, len, 0, roots)
}

/// Allocate a 1-byte ASCII/Latin-1 string on the heap (inline if <= 16 KiB, external if > 16 KiB).
pub fn alloc_ascii_string(
    heap: &mut Heap,
    bytes: &[u8],
    roots: &mut dyn RootVisitor,
) -> Result<HeapPtr32, OutOfMemory> {
    let len = bytes.len();
    let hash = if len <= 128 { fnv1a_bytes(bytes) } else { 0 };
    if len <= LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
        let sz = string_inline_size(len);
        let ptr = heap.alloc_gc(sz, roots)?;
        unsafe {
            let raw = heap.ptr_to_raw(ptr);
            let cell = raw as *mut StringInlineCell;
            (*cell).header = CellHeader::new(CellKind::StringInline, 0, 0, len as u32);
            (*cell).hash = hash;
            (*cell).byte_len = len as u32;
            core::ptr::copy_nonoverlapping(
                bytes.as_ptr(),
                raw.add(core::mem::size_of::<StringInlineCell>()),
                len,
            );
        }
        Ok(ptr)
    } else {
        alloc_external_string_cell(
            heap,
            bytes.to_vec().into_boxed_slice(),
            0,
            len,
            len,
            hash,
            roots,
        )
    }
}

/// Allocate a Rust `&str` as either 1-byte ASCII or 2-byte UTF-16 string on the heap.
pub fn alloc_rust_string(
    heap: &mut Heap,
    s: &str,
    roots: &mut dyn RootVisitor,
) -> Result<HeapPtr32, OutOfMemory> {
    if is_all_ascii(s.as_bytes()) {
        return alloc_ascii_string(heap, s.as_bytes(), roots);
    }
    let units: Vec<u16> = s.encode_utf16().collect();
    alloc_utf16_string(heap, &units, roots)
}

/// Allocate a 2-byte UTF-16 string on the heap from owned little-endian UTF-16 bytes.
pub fn alloc_utf16_raw_bytes(
    heap: &mut Heap,
    raw_bytes: Vec<u8>,
    roots: &mut dyn RootVisitor,
) -> Result<HeapPtr32, OutOfMemory> {
    let byte_len = raw_bytes.len();
    let unit_len = byte_len / 2;
    let hash = if byte_len <= 256 {
        fnv1a_bytes(&raw_bytes)
    } else {
        0
    };
    if byte_len <= LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
        let sz = string_inline_size(byte_len);
        let ptr = heap.alloc_gc(sz, roots)?;
        unsafe {
            let raw = heap.ptr_to_raw(ptr);
            let cell = raw as *mut StringInlineCell;
            (*cell).header =
                CellHeader::new(CellKind::StringInline, FLAG_TWO_BYTE, 0, unit_len as u32);
            (*cell).hash = hash;
            (*cell).byte_len = byte_len as u32;
            core::ptr::copy_nonoverlapping(
                raw_bytes.as_ptr(),
                raw.add(core::mem::size_of::<StringInlineCell>()),
                byte_len,
            );
        }
        Ok(ptr)
    } else {
        alloc_external_string_cell(
            heap,
            raw_bytes.into_boxed_slice(),
            FLAG_TWO_BYTE,
            unit_len,
            byte_len,
            hash,
            roots,
        )
    }
}

/// Allocate a 2-byte UTF-16 string on the heap.
pub fn alloc_utf16_string(
    heap: &mut Heap,
    units: &[u16],
    roots: &mut dyn RootVisitor,
) -> Result<HeapPtr32, OutOfMemory> {
    let mut raw_bytes = Vec::with_capacity(units.len() * 2);
    for &u in units {
        raw_bytes.extend_from_slice(&u.to_le_bytes());
    }
    alloc_utf16_raw_bytes(heap, raw_bytes, roots)
}

/// Format an `f64` following ECMAScript `Number::toString(x, 10)` rules (ECMA-262 §6.1.6.1.20).
pub fn js_f64_to_string(n: f64) -> String {
    if n.is_nan() {
        return "NaN".to_owned();
    }
    if n == 0.0 {
        return "0".to_owned();
    }
    if n.is_infinite() {
        return if n.is_sign_positive() {
            "Infinity".to_owned()
        } else {
            "-Infinity".to_owned()
        };
    }
    let i = n as i64;
    if (i as f64) == n && i.unsigned_abs() < 1_000_000_000_000_000 {
        return i.to_string();
    }

    // Rust's `{:e}` formats the shortest round-tripping decimal representation
    // with round-half-to-even tie-breaking; apply ECMA-262 exponent thresholds.
    let neg = n.is_sign_negative();
    let abs = n.abs();
    let sci = format!("{abs:e}");
    let (mantissa, exp_str) = sci.split_once('e').expect("scientific format contains 'e'");
    let exp: i32 = exp_str.parse().expect("valid exponent");
    let mut digits = String::with_capacity(24);
    for b in mantissa.bytes() {
        if b != b'.' {
            digits.push(b as char);
        }
    }
    let k = digits.len() as i32;
    let dec_exp = exp + 1;

    let mut out = String::with_capacity(32);
    if neg {
        out.push('-');
    }
    if k <= dec_exp && dec_exp <= 21 {
        out.push_str(&digits);
        for _ in 0..(dec_exp - k) {
            out.push('0');
        }
    } else if dec_exp > 0 && dec_exp <= 21 {
        let split = dec_exp as usize;
        out.push_str(&digits[..split]);
        out.push('.');
        out.push_str(&digits[split..]);
    } else if dec_exp > -6 && dec_exp <= 0 {
        out.push_str("0.");
        for _ in 0..(-dec_exp) {
            out.push('0');
        }
        out.push_str(&digits);
    } else {
        out.push_str(&digits[..1]);
        if k > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push('e');
        if exp >= 0 {
            out.push('+');
        } else {
            out.push('-');
        }
        out.push_str(&exp.unsigned_abs().to_string());
    }
    out
}

/// Parse a string into a JS `f64` (`ToNumber(string)`).
pub fn js_str_to_f64(s: &str) -> f64 {
    let trimmed = s.trim_matches(|c: char| c.is_whitespace() || c == '\u{FEFF}');
    if trimmed.is_empty() {
        return 0.0;
    }
    if trimmed == "Infinity" || trimmed == "+Infinity" {
        return f64::INFINITY;
    }
    if trimmed == "-Infinity" {
        return f64::NEG_INFINITY;
    }
    let parse_radix = |digits: &str, radix: u32| -> f64 {
        if digits.is_empty() {
            return f64::NAN;
        }
        let mut acc = 0.0f64;
        for b in digits.bytes() {
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u32,
                b'a'..=b'f' => (b - b'a' + 10) as u32,
                b'A'..=b'F' => (b - b'A' + 10) as u32,
                _ => return f64::NAN,
            };
            if d >= radix {
                return f64::NAN;
            }
            acc = acc * (radix as f64) + (d as f64);
        }
        acc
    };
    if let Some(hex) = trimmed
        .strip_prefix("0x")
        .or_else(|| trimmed.strip_prefix("0X"))
    {
        return parse_radix(hex, 16);
    }
    if let Some(bin) = trimmed
        .strip_prefix("0b")
        .or_else(|| trimmed.strip_prefix("0B"))
    {
        return parse_radix(bin, 2);
    }
    if let Some(oct) = trimmed
        .strip_prefix("0o")
        .or_else(|| trimmed.strip_prefix("0O"))
    {
        return parse_radix(oct, 8);
    }
    // Reject non-ES2024 Rust f64 spellings like "inf", "INFINITY", "NaN".
    if trimmed
        .bytes()
        .any(|b| b.is_ascii_alphabetic() && b != b'e' && b != b'E')
    {
        return f64::NAN;
    }
    trimmed.parse::<f64>().unwrap_or(f64::NAN)
}

/// Convert any primitive `Value` to JS boolean (`ToBoolean`).
///
/// # Safety
/// If `v` is a string pointer, it must point to a valid string cell inside `cage_base`.
#[inline(always)]
pub unsafe fn value_to_bool(cage_base: *const u8, v: Value) -> bool {
    if v.is_number() {
        let n = v.as_f64_unchecked();
        return n != 0.0 && !n.is_nan();
    }
    if let Some(b) = v.as_bool() {
        return b;
    }
    if v.is_undefined() || v.is_null() || v.is_empty() {
        return false;
    }
    if v.is_string() {
        let ptr = v.as_ptr().unwrap();
        let hdr = unsafe { *(cage_base.add(ptr.raw() as usize) as *const CellHeader) };
        return hdr.extra != 0;
    }
    if v.is_bigint() {
        let ptr = v.as_ptr().unwrap();
        let cell = unsafe { &*(cage_base.add(ptr.raw() as usize) as *const ibex_heap::BigIntCell) };
        return if cell.header.aux() == 0 {
            cell.inline_i64 != 0
        } else {
            (cell.header.extra & 0x7FFF_FFFF) != 0
        };
    }
    // Objects, symbols, host caps are truthy
    true
}

/// Disjoint namespace tag for each entry in [`AtomTable`].
///
/// Guarantees that JS string property keys (even strings containing `\0#` or `\0@`) can never
/// collide with VM-internal slots, JS `Symbol` property keys, or `#private` field atoms.
///
/// @ref LLP 0013.000#21-cratesibex-vm-gate-1-approval-hook-frozen-cap_denied--pooled-prelude-ctor-caps — disjoint internal/symbol atom namespaces
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AtomKind {
    /// Normal JS-visible string property key (stored in `by_name`).
    JsString,
    /// Unforgeable JS `Symbol` property key (stored in `by_symbol`).
    Symbol(ibex_value::SymbolId),
    /// VM-internal named slot (`\0#dv_buf`, `\0@date_ms`, `\0#usp_owner`, etc.; stored in `by_internal`).
    Internal,
    /// Unique unforgeable `#private` field / brand atom (`alloc_private_atom()`, never indexed).
    Private,
}

/// Interned realm atom table (`AtomId = u32`), mapping property names <-> compact IDs.
/// Tracks its heap byte footprint so unbounded property-key creation (e.g. `JSON.parse` unique
/// keys) is charged against `Heap::max_heap_bytes` via `Heap::charge_aux`.
///
/// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — cap-checked AtomTable
#[derive(Clone)]
pub struct AtomTable {
    pub(crate) names: Vec<String>,
    pub(crate) kinds: Vec<AtomKind>,
    /// Public JS-visible string keys ONLY (`AtomKind::JsString`, valid UTF-8).
    pub(crate) by_name: HashMap<String, u32>,
    /// Public JS-visible string keys containing unpaired UTF-16 surrogates (disjoint from `by_name`).
    pub(crate) by_utf16: HashMap<Box<[u16]>, u32>,
    /// Exact UTF-16 code units for atoms containing unpaired surrogates (`names[id]` holds lossy UTF-8 for diagnostics).
    pub(crate) utf16_names: HashMap<u32, Box<[u16]>>,
    /// VM-internal named slot keys ONLY (`AtomKind::Internal`), unreachable from JS string lookup.
    pub(crate) by_internal: HashMap<String, u32>,
    /// JS `Symbol` property keys ONLY (`AtomKind::Symbol`), unreachable from JS string lookup.
    pub(crate) by_symbol: HashMap<ibex_value::SymbolId, u32>,
    /// Cached heap string cells for atoms that have been materialized into JS values.
    /// Visited by GC `RootVisitor`!
    pub cells: Vec<HeapPtr32>,
    /// Estimated total byte footprint of `names` + lookup maps + `cells` overhead.
    pub(crate) allocated_bytes: usize,
    /// Bytes already charged to `Heap::charge_aux`.
    pub(crate) charged_bytes: usize,
    /// Hard upper bound synced from `Heap::max_heap_bytes` (`0` = unbounded before VM attach).
    pub(crate) max_bytes: usize,
    /// Sticky OOM latch set if an infallible `intern()` call hits `max_bytes`.
    pub(crate) oom: bool,
}

impl AtomTable {
    /// Conservative per-atom byte accounting: 2× string bytes (`names` + map key) +
    /// `Vec<String>`/`HashMap` entry/`cells` overhead.
    #[inline]
    pub const fn entry_cost(byte_len: usize) -> usize {
        byte_len.saturating_mul(2).saturating_add(96)
    }

    pub fn new() -> Self {
        Self::with_capacity(128)
    }

    pub fn with_capacity(cap: usize) -> Self {
        Self {
            names: Vec::with_capacity(cap),
            kinds: Vec::with_capacity(cap),
            by_name: HashMap::with_capacity(cap),
            by_utf16: HashMap::new(),
            utf16_names: HashMap::new(),
            by_internal: HashMap::with_capacity(32),
            by_symbol: HashMap::with_capacity(32),
            cells: Vec::with_capacity(cap),
            allocated_bytes: 0,
            charged_bytes: 0,
            max_bytes: 0,
            oom: false,
        }
    }

    #[inline]
    pub fn encode_kind(kind: AtomKind) -> (u8, u32) {
        match kind {
            AtomKind::JsString => (0, 0),
            AtomKind::Symbol(sym) => (1, sym.0),
            AtomKind::Internal => (2, 0),
            AtomKind::Private => (3, 0),
        }
    }

    #[inline]
    pub fn decode_kind(tag: u8, sym_id: u32) -> Option<AtomKind> {
        match tag {
            0 => Some(AtomKind::JsString),
            1 if sym_id <= ibex_value::MAX_SMALL_ID => {
                Some(AtomKind::Symbol(ibex_value::SymbolId(sym_id)))
            }
            2 => Some(AtomKind::Internal),
            3 => Some(AtomKind::Private),
            _ => None,
        }
    }

    /// Push a restored unpaired-surrogate JS string atom preserving exact UTF-16 identity.
    pub(crate) fn push_restored_utf16(
        &mut self,
        units: Box<[u16]>,
        cell: HeapPtr32,
    ) -> Result<(), crate::vm::VmError> {
        if self.by_utf16.contains_key(&units) {
            return Err(crate::vm::VmError::Verify(
                "duplicate IBS0 UTF-16 JsString atom key".into(),
            ));
        }
        let id = self.names.len() as u32;
        let lossy = String::from_utf16_lossy(&units);
        let cost = Self::entry_cost(units.len().saturating_mul(2).saturating_add(lossy.len()));
        self.by_utf16.insert(units.clone(), id);
        self.utf16_names.insert(id, units);
        self.allocated_bytes = self.allocated_bytes.saturating_add(cost);
        self.names.push(lossy);
        self.kinds.push(AtomKind::JsString);
        self.cells.push(cell);
        Ok(())
    }

    /// Push an atom restored from a snapshot, preserving exact index, namespace kind, and accounting.
    /// Rejects duplicate keys in `by_name`, `by_internal`, or `by_symbol`.
    pub(crate) fn push_restored(
        &mut self,
        s: String,
        cell: HeapPtr32,
        kind: AtomKind,
    ) -> Result<(), crate::vm::VmError> {
        let id = self.names.len() as u32;
        match kind {
            AtomKind::JsString => {
                if self.by_name.contains_key(&s) {
                    return Err(crate::vm::VmError::Verify(
                        "duplicate IBS0 JsString atom key".into(),
                    ));
                }
                self.by_name.insert(s.clone(), id);
            }
            AtomKind::Internal => {
                if self.by_internal.contains_key(&s) {
                    return Err(crate::vm::VmError::Verify(
                        "duplicate IBS0 Internal atom key".into(),
                    ));
                }
                self.by_internal.insert(s.clone(), id);
            }
            AtomKind::Symbol(sym) => {
                if self.by_symbol.contains_key(&sym) {
                    return Err(crate::vm::VmError::Verify(
                        "duplicate IBS0 Symbol atom key".into(),
                    ));
                }
                self.by_symbol.insert(sym, id);
            }
            AtomKind::Private => {}
        }
        self.allocated_bytes = self
            .allocated_bytes
            .saturating_add(Self::entry_cost(s.len()));
        self.names.push(s);
        self.kinds.push(kind);
        self.cells.push(cell);
        Ok(())
    }

    /// Allocate a unique, unforgeable private atom never inserted into any lookup map.
    ///
    /// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — O(1) unforgeable private atoms
    /// Fallibly allocate an unforgeable private atom, enforcing `max_bytes` so untrusted JS
    /// cannot grow the Rust atom table past `Heap::max_heap_bytes`.
    pub fn try_alloc_private_atom(&mut self) -> Option<u32> {
        let id = self.names.len() as u32;
        let s = format!("\0#priv:{id}");
        let delta = Self::entry_cost(s.len());
        if self.oom
            || (self.max_bytes > 0 && self.allocated_bytes.saturating_add(delta) > self.max_bytes)
        {
            self.oom = true;
            return None;
        }
        self.allocated_bytes = self.allocated_bytes.saturating_add(delta);
        self.names.push(s);
        self.kinds.push(AtomKind::Private);
        self.cells.push(HeapPtr32::NULL);
        Some(id)
    }

    pub fn alloc_private_atom(&mut self) -> u32 {
        let id = self.names.len() as u32;
        let s = format!("\0#priv:{id}");
        self.allocated_bytes = self
            .allocated_bytes
            .saturating_add(Self::entry_cost(s.len()));
        self.names.push(s);
        self.kinds.push(AtomKind::Private);
        self.cells.push(HeapPtr32::NULL);
        id
    }

    /// Intern a VM-internal named slot (`\0#...` / `\0@...`), completely disjoint from JS string keys.
    pub fn intern_internal(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.by_internal.get(s) {
            return id;
        }
        let delta = Self::entry_cost(s.len());
        if self.oom
            || (self.max_bytes > 0 && self.allocated_bytes.saturating_add(delta) > self.max_bytes)
        {
            self.oom = true;
            return 0;
        }
        let id = self.names.len() as u32;
        self.names.push(s.to_owned());
        self.kinds.push(AtomKind::Internal);
        self.by_internal.insert(s.to_owned(), id);
        self.cells.push(HeapPtr32::NULL);
        self.allocated_bytes = self.allocated_bytes.saturating_add(delta);
        id
    }

    /// Look up a VM-internal named slot without creating it.
    #[inline]
    pub fn lookup_internal(&self, s: &str) -> Option<u32> {
        self.by_internal.get(s).copied()
    }

    /// Intern an unforgeable JS `Symbol` property key, completely disjoint from JS string keys.
    pub fn intern_symbol(&mut self, sym: ibex_value::SymbolId) -> u32 {
        if let Some(&id) = self.by_symbol.get(&sym) {
            return id;
        }
        let s = crate::symbol::symbol_to_prop_key(sym);
        let delta = Self::entry_cost(s.len());
        if self.oom
            || (self.max_bytes > 0 && self.allocated_bytes.saturating_add(delta) > self.max_bytes)
        {
            self.oom = true;
            return 0;
        }
        let id = self.names.len() as u32;
        self.names.push(s);
        self.kinds.push(AtomKind::Symbol(sym));
        self.by_symbol.insert(sym, id);
        self.cells.push(HeapPtr32::NULL);
        self.allocated_bytes = self.allocated_bytes.saturating_add(delta);
        id
    }

    /// Look up an interned `Symbol` property key without creating it.
    #[inline]
    pub fn lookup_symbol(&self, sym: ibex_value::SymbolId) -> Option<u32> {
        self.by_symbol.get(&sym).copied()
    }

    #[inline]
    pub fn kind(&self, id: u32) -> AtomKind {
        self.kinds.get(id as usize).copied().unwrap_or(AtomKind::JsString)
    }

    /// Returns `true` iff `id` is an unforgeable private atom allocated via [`Self::alloc_private_atom`].
    #[inline]
    pub fn is_private_atom(&self, id: u32) -> bool {
        matches!(self.kind(id), AtomKind::Private)
    }

    /// Returns `true` iff `id` is a VM-internal or `#private` slot (never visible to any JS API).
    #[inline]
    pub fn is_internal_atom(&self, id: u32) -> bool {
        matches!(self.kind(id), AtomKind::Internal | AtomKind::Private)
    }

    /// Returns `true` iff `id` is NOT an ordinary JS string key (i.e. Symbol, Internal, or Private).
    #[inline]
    pub fn is_hidden_atom(&self, id: u32) -> bool {
        !matches!(self.kind(id), AtomKind::JsString)
    }

    /// Returns `Some(SymbolId)` iff `id` is an unforgeable JS `Symbol` property key.
    #[inline]
    pub fn symbol_for_atom(&self, id: u32) -> Option<ibex_value::SymbolId> {
        match self.kind(id) {
            AtomKind::Symbol(sym) => Some(sym),
            _ => None,
        }
    }

    #[inline]
    pub fn allocated_bytes(&self) -> usize {
        self.allocated_bytes
    }

    #[inline]
    pub fn is_oom(&self) -> bool {
        self.oom
    }

    #[inline]
    pub fn set_limit(&mut self, max_bytes: usize) {
        self.max_bytes = max_bytes;
    }

    /// Charge any uncharged `AtomTable` growth to `heap` via `Heap::charge_aux`.
    pub fn sync_to_heap(&mut self, heap: &mut Heap) -> Result<(), OutOfMemory> {
        if self.oom {
            return Err(OutOfMemory);
        }
        if self.allocated_bytes > self.charged_bytes {
            let delta = self.allocated_bytes - self.charged_bytes;
            if let Err(e) = heap.charge_aux(delta) {
                self.oom = true;
                return Err(e);
            }
            self.charged_bytes = self.allocated_bytes;
        }
        Ok(())
    }

    /// Fallible, cap-checked JS string atom interning charged directly to `heap.charge_aux(...)`.
    pub fn try_intern(&mut self, heap: &mut Heap, s: &str) -> Result<u32, OutOfMemory> {
        if let Some(&id) = self.by_name.get(s) {
            self.sync_to_heap(heap)?;
            return Ok(id);
        }
        if self.oom {
            return Err(OutOfMemory);
        }
        let delta = Self::entry_cost(s.len());
        let uncharged = self.allocated_bytes.saturating_sub(self.charged_bytes);
        let total_charge = uncharged.saturating_add(delta);
        if let Err(e) = heap.charge_aux(total_charge) {
            self.oom = true;
            return Err(e);
        }
        let id = self.names.len() as u32;
        self.names.push(s.to_owned());
        self.kinds.push(AtomKind::JsString);
        self.by_name.insert(s.to_owned(), id);
        self.cells.push(HeapPtr32::NULL);
        self.allocated_bytes = self.allocated_bytes.saturating_add(delta);
        self.charged_bytes = self.allocated_bytes;
        Ok(id)
    }

    /// Intern a public JS string property key (strictly `AtomKind::JsString`, disjoint from
    /// internal slots and symbols).
    pub fn intern(&mut self, s: &str) -> u32 {
        if let Some(&id) = self.by_name.get(s) {
            return id;
        }
        let delta = Self::entry_cost(s.len());
        if self.oom
            || (self.max_bytes > 0 && self.allocated_bytes.saturating_add(delta) > self.max_bytes)
        {
            self.oom = true;
            return 0;
        }
        let id = self.names.len() as u32;
        self.names.push(s.to_owned());
        self.kinds.push(AtomKind::JsString);
        self.by_name.insert(s.to_owned(), id);
        self.cells.push(HeapPtr32::NULL);
        self.allocated_bytes = self.allocated_bytes.saturating_add(delta);
        id
    }

    /// Exact UTF-16 code units for an unpaired-surrogate atom, or `None` if `get_str(id)` is exact.
    #[inline]
    pub fn get_utf16(&self, id: u32) -> Option<&[u16]> {
        self.utf16_names.get(&id).map(|b| b.as_ref())
    }

    /// Losslessly intern a UTF-16 code-unit slice (using `by_name` when valid UTF-8, else `by_utf16`).
    pub fn intern_utf16(&mut self, units: &[u16]) -> u32 {
        if let Some(s) = decode_utf16_strict(units) {
            return self.intern(&s);
        }
        if let Some(&id) = self.by_utf16.get(units) {
            return id;
        }
        let lossy = String::from_utf16_lossy(units);
        let delta = Self::entry_cost(units.len().saturating_mul(2).saturating_add(lossy.len()));
        if self.oom
            || (self.max_bytes > 0 && self.allocated_bytes.saturating_add(delta) > self.max_bytes)
        {
            self.oom = true;
            return 0;
        }
        let id = self.names.len() as u32;
        let boxed: Box<[u16]> = units.into();
        self.names.push(lossy);
        self.kinds.push(AtomKind::JsString);
        self.by_utf16.insert(boxed.clone(), id);
        self.utf16_names.insert(id, boxed);
        self.cells.push(HeapPtr32::NULL);
        self.allocated_bytes = self.allocated_bytes.saturating_add(delta);
        id
    }

    /// Fallible, cap-checked UTF-16 property key interning charged to `heap.charge_aux(...)`.
    pub fn try_intern_utf16(&mut self, heap: &mut Heap, units: &[u16]) -> Result<u32, OutOfMemory> {
        if let Some(s) = decode_utf16_strict(units) {
            return self.try_intern(heap, &s);
        }
        if let Some(&id) = self.by_utf16.get(units) {
            self.sync_to_heap(heap)?;
            return Ok(id);
        }
        if self.oom {
            return Err(OutOfMemory);
        }
        let lossy = String::from_utf16_lossy(units);
        let delta = Self::entry_cost(units.len().saturating_mul(2).saturating_add(lossy.len()));
        let uncharged = self.allocated_bytes.saturating_sub(self.charged_bytes);
        let total_charge = uncharged.saturating_add(delta);
        if let Err(e) = heap.charge_aux(total_charge) {
            self.oom = true;
            return Err(e);
        }
        let id = self.names.len() as u32;
        let boxed: Box<[u16]> = units.into();
        self.names.push(lossy);
        self.kinds.push(AtomKind::JsString);
        self.by_utf16.insert(boxed.clone(), id);
        self.utf16_names.insert(id, boxed);
        self.cells.push(HeapPtr32::NULL);
        self.allocated_bytes = self.allocated_bytes.saturating_add(delta);
        self.charged_bytes = self.allocated_bytes;
        Ok(id)
    }

    /// Losslessly intern any heap string cell (`1-byte` ASCII/Latin-1 or `2-byte` UTF-16 with surrogates).
    ///
    /// # Safety
    /// `ptr` must point to a valid string cell inside `heap`.
    pub unsafe fn intern_heap_string(&mut self, heap: &Heap, ptr: HeapPtr32) -> u32 {
        let (raw, is_two_byte, _, _) = unsafe { string_parts(heap, ptr) };
        if !is_two_byte {
            if is_all_ascii(raw) {
                let s = unsafe { core::str::from_utf8_unchecked(raw) };
                return self.intern(s);
            }
            let s: String = raw.iter().map(|&b| b as char).collect();
            return self.intern(&s);
        }
        let units: Vec<u16> = raw
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&c| u16::from_le_bytes(c))
            .collect();
        self.intern_utf16(&units)
    }

    #[inline]
    pub fn get_str(&self, id: u32) -> &str {
        &self.names[id as usize]
    }

    pub fn lookup(&self, s: &str) -> Option<u32> {
        self.by_name.get(s).copied()
    }

    /// Fast in-place rewind when `self` was initialized from `tmpl` (atoms are strictly append-only).
    pub(crate) fn rewind_to(&mut self, tmpl: &AtomTable) {
        let target = tmpl.names.len();
        while self.names.len() > target {
            let id = (self.names.len() - 1) as u32;
            if let (Some(name), Some(kind)) = (self.names.pop(), self.kinds.pop()) {
                match kind {
                    AtomKind::JsString => {
                        if let Some(u16s) = self.utf16_names.remove(&id) {
                            self.by_utf16.remove(&u16s);
                        } else {
                            self.by_name.remove(&name);
                        }
                    }
                    AtomKind::Internal => {
                        self.by_internal.remove(&name);
                    }
                    AtomKind::Symbol(sym) => {
                        self.by_symbol.remove(&sym);
                    }
                    AtomKind::Private => {}
                }
            }
        }
        self.cells.clear();
        self.cells.extend_from_slice(&tmpl.cells);
        self.allocated_bytes = tmpl.allocated_bytes;
        self.charged_bytes = 0;
        self.oom = false;
    }
}

impl Default for AtomTable {
    fn default() -> Self {
        Self::new()
    }
}

pub fn js_f64_to_radix_string(n: f64, radix: u32) -> String {
    const DIGITS: &[u8; 36] = b"0123456789abcdefghijklmnopqrstuvwxyz";
    if n.is_nan() {
        return "NaN".to_owned();
    }
    if n.is_infinite() {
        return if n.is_sign_negative() {
            "-Infinity"
        } else {
            "Infinity"
        }
        .to_owned();
    }
    if n == 0.0 {
        return "0".to_owned();
    }
    let neg = n.is_sign_negative();
    let v = n.abs();
    let int_part = v.trunc();
    let frac_part = v - int_part;
    let r = radix as f64;
    let mut int_digits = Vec::new();
    if int_part == 0.0 {
        int_digits.push(b'0');
    } else if int_part <= 9_007_199_254_740_992.0 {
        let mut x = int_part as u64;
        while x > 0 {
            int_digits.push(DIGITS[(x % radix as u64) as usize]);
            x /= radix as u64;
        }
        int_digits.reverse();
    } else {
        let mut x = int_part;
        while x >= 1.0 {
            let q = (x / r).floor();
            let rem = ((x - q * r).round() as isize).clamp(0, radix as isize - 1) as usize;
            int_digits.push(DIGITS[rem]);
            x = q;
        }
        int_digits.reverse();
    }
    let mut out = String::with_capacity(int_digits.len() + 24);
    if neg {
        out.push('-');
    }
    out.push_str(core::str::from_utf8(&int_digits).unwrap_or("0"));
    if frac_part > 0.0 {
        out.push('.');
        let mut f = frac_part;
        for _ in 0..54 {
            f *= r;
            let d = (f.floor() as usize).min(radix as usize - 1);
            out.push(DIGITS[d] as char);
            f -= d as f64;
            if f <= f64::EPSILON {
                break;
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::{Vm, VmConfig};

    #[test]
    fn simd_string_index_of_all_encodings() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let hay_ascii = vm
            .alloc_str("0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ_needle_end")
            .unwrap();
        let r_ha = vm.push_root(Value::from_string(hay_ascii));
        let n_single = vm.alloc_str("Z").unwrap();
        let r_ns = vm.push_root(Value::from_string(n_single));
        let n_multi = vm.alloc_str("_needle_").unwrap();
        let r_nm = vm.push_root(Value::from_string(n_multi));
        let n_empty = vm.alloc_str("").unwrap();
        let r_ne = vm.push_root(Value::from_string(n_empty));
        let n_miss = vm.alloc_str("MISSING").unwrap();
        let r_nmiss = vm.push_root(Value::from_string(n_miss));

        // 2-byte UTF-16 haystack containing ASCII + non-ASCII + surrogate pair
        let hay_u16 = vm
            .alloc_str("prefix_0123456789_café_日本語_0123456789_needle_🚀_end")
            .unwrap();
        let r_hu = vm.push_root(Value::from_string(hay_u16));
        let n_u16 = vm.alloc_str("日本語").unwrap();
        let r_nu = vm.push_root(Value::from_string(n_u16));
        let n_u16_single = vm.alloc_str("語").unwrap();
        let r_nus = vm.push_root(Value::from_string(n_u16_single));
        let n_ascii_in_u16 = vm.alloc_str("needle").unwrap();
        let r_nau = vm.push_root(Value::from_string(n_ascii_in_u16));

        let heap = &vm.heap;
        let p = |idx| vm.root_at(idx).as_ptr().unwrap();
        unsafe {
            assert_eq!(heap_string_index_of(heap, p(r_ha), p(r_ns), 0), Some(61));
            assert_eq!(heap_string_index_of(heap, p(r_ha), p(r_ns), 62), None);
            assert_eq!(heap_string_index_of(heap, p(r_ha), p(r_nm), 0), Some(62));
            assert_eq!(heap_string_index_of(heap, p(r_ha), p(r_ne), 5), Some(5));
            assert_eq!(heap_string_index_of(heap, p(r_ha), p(r_ne), 999), Some(73));
            assert_eq!(heap_string_index_of(heap, p(r_ha), p(r_nmiss), 0), None);
            // 1-byte haystack, 2-byte non-Latin1 needle -> None
            assert_eq!(heap_string_index_of(heap, p(r_ha), p(r_nu), 0), None);
            // 2-byte haystack, 2-byte needle (multi & single)
            assert_eq!(heap_string_index_of(heap, p(r_hu), p(r_nu), 0), Some(23));
            assert_eq!(heap_string_index_of(heap, p(r_hu), p(r_nus), 0), Some(25));
            assert_eq!(heap_string_index_of(heap, p(r_hu), p(r_nu), 24), None);
            // 2-byte haystack, 1-byte ASCII needle
            assert_eq!(heap_string_index_of(heap, p(r_hu), p(r_nau), 0), Some(38));
        }
        vm.pop_roots(r_ha);
    }

    #[test]
    fn ecmascript_number_to_string_formatting_and_keys() {
        // Boundary exponents, signs, and shortest round-tripping values (Issue 8).
        assert_eq!(js_f64_to_string(1e21), "1e+21");
        assert_eq!(js_f64_to_string(-1e21), "-1e+21");
        assert_eq!(js_f64_to_string(1e20), "100000000000000000000");
        assert_eq!(js_f64_to_string(-1e20), "-100000000000000000000");
        assert_eq!(
            js_f64_to_string(9.999_999_999_999_999e20),
            "999999999999999900000"
        );
        assert_eq!(js_f64_to_string(1.23e21), "1.23e+21");
        assert_eq!(js_f64_to_string(1e-7), "1e-7");
        assert_eq!(js_f64_to_string(-1e-7), "-1e-7");
        assert_eq!(js_f64_to_string(1e-6), "0.000001");
        assert_eq!(js_f64_to_string(-1e-6), "-0.000001");
        assert_eq!(js_f64_to_string(1.23e-7), "1.23e-7");
        assert_eq!(js_f64_to_string(1.23e-6), "0.00000123");
        assert_eq!(js_f64_to_string(-0.0), "0");
        assert_eq!(js_f64_to_string(0.0), "0");
        assert_eq!(js_f64_to_string(f64::NAN), "NaN");
        assert_eq!(js_f64_to_string(f64::INFINITY), "Infinity");
        assert_eq!(js_f64_to_string(f64::NEG_INFINITY), "-Infinity");
        assert_eq!(js_f64_to_string(f64::MAX), "1.7976931348623157e+308");
        assert_eq!(js_f64_to_string(f64::from_bits(1)), "5e-324");
        assert_eq!(js_f64_to_string(0.1 + 0.2), "0.30000000000000004");
        assert_eq!(
            js_f64_to_string(9_007_199_254_740_991.0),
            "9007199254740991"
        );

        // Property keys and JSON serialization both inherit ECMAScript formatting.
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let a_big = crate::collections::prop_key_to_atom(&mut vm, Value::from_f64(1e21));
        let a_small = crate::collections::prop_key_to_atom(&mut vm, Value::from_f64(1e-7));
        assert_eq!(vm.roots.atoms.get_str(a_big), "1e+21");
        assert_eq!(vm.roots.atoms.get_str(a_small), "1e-7");
        let j_big = crate::json::json_stringify(&mut vm, Value::from_f64(1e21)).unwrap();
        assert_eq!(vm.format_value(j_big), "1e+21");
        let j_small = crate::json::json_stringify(&mut vm, Value::from_f64(1e-7)).unwrap();
        assert_eq!(vm.format_value(j_small), "1e-7");
    }
}
