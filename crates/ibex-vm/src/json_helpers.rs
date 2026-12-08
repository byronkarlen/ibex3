//! Low-level nursery allocation, SIMD ASCII scanning, and formatting helpers for JSON.

use super::*;

#[inline(always)]
pub(super) fn bytes_eq_short(a: &[u8], b: &[u8]) -> bool {
    let len = a.len();
    if len != b.len() {
        return false;
    }
    let mut pa = a.as_ptr();
    let mut pb = b.as_ptr();
    let mut rem = len;
    unsafe {
        while rem >= 8 {
            if core::ptr::read_unaligned(pa as *const u64)
                != core::ptr::read_unaligned(pb as *const u64)
            {
                return false;
            }
            pa = pa.add(8);
            pb = pb.add(8);
            rem -= 8;
        }
        if rem >= 4 {
            if core::ptr::read_unaligned(pa as *const u32)
                != core::ptr::read_unaligned(pb as *const u32)
            {
                return false;
            }
            pa = pa.add(4);
            pb = pb.add(4);
            rem -= 4;
        }
        while rem > 0 {
            if *pa != *pb {
                return false;
            }
            pa = pa.add(1);
            pb = pb.add(1);
            rem -= 1;
        }
    }
    true
}

/// Fast nursery bump-allocation for ASCII JSON strings (`<= 1024` B) avoiding `Heap::alloc_gc` sync.
///
/// @ref LLP 0007.010#2-nursery-direct-jsonparse-native-getter-pics-and-zero-alloc-url_parser — nursery-direct JSON string & object alloc
#[inline(always)]
pub(super) fn alloc_ascii_nursery_json(vm: &mut Vm, slice: &[u8]) -> Result<HeapPtr32, ibex_heap::OutOfMemory> {
    let len = slice.len();
    if len == 0 && !vm.roots.empty_str.is_null() {
        return Ok(vm.roots.empty_str);
    }
    if len == 1 && !vm.state.ascii_chars.is_null() {
        let b = slice[0];
        if b < 128 {
            let p = unsafe { *vm.state.ascii_chars.add(b as usize) };
            if !p.is_null() {
                return Ok(p);
            }
        }
    }
    if vm.can_nursery_bump() && len <= 1024 {
        let sz = ibex_heap::string_inline_size(len) as u32;
        let off = vm.state.nursery_ptr;
        let next = off.wrapping_add(sz);
        if next <= vm.state.nursery_end {
            vm.state.nursery_ptr = next;
            vm.heap.nursery_ptr = next;
            unsafe {
                let raw = vm.state.cage_base.add(off as usize);
                let cell = raw as *mut ibex_heap::StringInlineCell;
                (*cell).header = ibex_heap::CellHeader::new(
                    ibex_heap::CellKind::StringInline,
                    0,
                    0,
                    len as u32,
                );
                (*cell).hash = 0;
                (*cell).byte_len = len as u32;
                let dst = raw.add(core::mem::size_of::<ibex_heap::StringInlineCell>());
                let src = slice.as_ptr();
                if len <= 32 {
                    let mut i = 0usize;
                    while i + 8 <= len {
                        core::ptr::write_unaligned(
                            dst.add(i) as *mut u64,
                            core::ptr::read_unaligned(src.add(i) as *const u64),
                        );
                        i += 8;
                    }
                    if i + 4 <= len {
                        core::ptr::write_unaligned(
                            dst.add(i) as *mut u32,
                            core::ptr::read_unaligned(src.add(i) as *const u32),
                        );
                        i += 4;
                    }
                    while i < len {
                        *dst.add(i) = *src.add(i);
                        i += 1;
                    }
                } else {
                    core::ptr::copy_nonoverlapping(src, dst, len);
                }
            }
            return Ok(HeapPtr32::new(off));
        }
    }
    vm.alloc_ascii_fast(slice)
}

/// Fast nursery bump-allocation for 8-slot JSON `ObjectCell`s avoiding `Heap::alloc_gc` sync.
#[inline(always)]
pub(super) fn alloc_object_nursery_json(
    vm: &mut Vm,
    proto: HeapPtr32,
    inline_cap: u16,
) -> Result<HeapPtr32, ibex_heap::OutOfMemory> {
    if vm.can_nursery_bump() {
        let sz = ibex_heap::object_size(inline_cap) as u32;
        let off = vm.state.nursery_ptr;
        let next = off.wrapping_add(sz);
        if next <= vm.state.nursery_end {
            vm.state.nursery_ptr = next;
            vm.heap.nursery_ptr = next;
            let root_shape = vm.shapes.root_shape_id();
            unsafe {
                let raw = vm.state.cage_base.add(off as usize);
                let obj = raw as *mut ObjectCell;
                (*obj).header = ibex_heap::CellHeader::new(
                    ibex_heap::CellKind::Object,
                    0,
                    inline_cap,
                    root_shape,
                );
                (*obj).overflow = HeapPtr32::NULL;
                (*obj).proto = proto;
                let slots = core::slice::from_raw_parts_mut(
                    raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue,
                    inline_cap as usize,
                );
                slots.fill(SmallValue::EMPTY);
            }
            return Ok(HeapPtr32::new(off));
        }
    }
    alloc_object_with_proto(vm, proto, inline_cap)
}

#[inline(always)]
pub(super) fn store_inline_slot_deferred(
    vm: &mut Vm,
    obj_root: usize,
    slot: u16,
    val: Value,
) -> Result<(), ibex_heap::OutOfMemory> {
    let sv = match SmallValue::try_pack_inline(val) {
        Ok(s) => s,
        Err(_) => {
            let vroot = vm.push_root(val);
            let s = vm.pack_small_value(val);
            vm.pop_roots(vroot);
            s?
        }
    };
    let cur_obj = vm.root_at(obj_root).as_ptr().unwrap();
    unsafe {
        let slots = object_inline_slots_mut(vm.heap.cage_base(), cur_obj);
        slots[slot as usize] = sv;
    }
    if !vm.heap.is_nursery(cur_obj) {
        vm.heap.write_barrier_sv(cur_obj, sv);
    }
    Ok(())
}

/// Single-pass SIMD scan finding the first JSON special byte (`< 0x20`, `"`, `\`)
/// while simultaneously tracking whether all preceding bytes are 7-bit ASCII (`< 0x80`).
#[inline]
pub(crate) fn scan_json_string_ascii(bytes: &[u8]) -> (usize, bool) {
    #[cfg(target_arch = "x86_64")]
    {
        if bytes.len() >= 16 {
            return unsafe { scan_json_string_ascii_sse2(bytes) };
        }
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        if bytes.len() >= 16 {
            return unsafe { scan_json_string_ascii_neon(bytes) };
        }
    }
    scan_json_string_ascii_scalar(bytes)
}

#[inline]
pub(super) fn scan_json_string_ascii_scalar(bytes: &[u8]) -> (usize, bool) {
    let mut hi: u8 = 0;
    for (i, &b) in bytes.iter().enumerate() {
        if b < 0x20 || b == b'"' || b == b'\\' {
            return (i, (hi & 0x80) == 0);
        }
        hi |= b;
    }
    (bytes.len(), (hi & 0x80) == 0)
}

#[cfg(target_arch = "x86_64")]
#[inline]
unsafe fn scan_json_string_ascii_sse2(bytes: &[u8]) -> (usize, bool) {
    use core::arch::x86_64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    unsafe {
        let v_quote = _mm_set1_epi8(b'"' as i8);
        let v_bslash = _mm_set1_epi8(b'\\' as i8);
        let v_1f = _mm_set1_epi8(0x1f);
        let v_zero = _mm_setzero_si128();
        let mut i = 0usize;
        let mut non_ascii = false;
        while i + 16 <= len {
            let v = _mm_loadu_si128(ptr.add(i) as *const __m128i);
            let lt20 = _mm_andnot_si128(
                _mm_cmpgt_epi8(v, v_1f),
                _mm_cmpgt_epi8(v, _mm_set1_epi8(-1)),
            );
            // Unsigned `< 0x20`: signed byte in `[0, 0x1f]`
            let _ = v_zero;
            let special = _mm_or_si128(
                lt20,
                _mm_or_si128(_mm_cmpeq_epi8(v, v_quote), _mm_cmpeq_epi8(v, v_bslash)),
            );
            let smask = _mm_movemask_epi8(special) as u32;
            let himask = _mm_movemask_epi8(v) as u32;
            if smask != 0 {
                let tz = smask.trailing_zeros();
                let before_mask = (1u32 << tz) - 1;
                return (i + tz as usize, !non_ascii && (himask & before_mask) == 0);
            }
            if himask != 0 {
                non_ascii = true;
            }
            i += 16;
        }
        let (tail_rel, tail_ascii) = scan_json_string_ascii_scalar(&bytes[i..]);
        (i + tail_rel, !non_ascii && tail_ascii)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline]
unsafe fn scan_json_string_ascii_neon(bytes: &[u8]) -> (usize, bool) {
    use core::arch::aarch64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    unsafe {
        let v20 = vdupq_n_u8(0x20);
        let vquote = vdupq_n_u8(b'"');
        let vbslash = vdupq_n_u8(b'\\');
        let mut hi_acc = vdupq_n_u8(0);
        let mut i = 0usize;
        while i + 16 <= len {
            let v = vld1q_u8(ptr.add(i));
            let any = vorrq_u8(
                vcltq_u8(v, v20),
                vorrq_u8(vceqq_u8(v, vquote), vceqq_u8(v, vbslash)),
            );
            if vmaxvq_u8(any) != 0 {
                let nibbles = vshrn_n_u16(vreinterpretq_u16_u8(any), 4);
                let bits = vget_lane_u64(vreinterpret_u64_u8(nibbles), 0);
                let tz = (bits.trailing_zeros() as usize) >> 2;
                let mut ascii = (vmaxvq_u8(hi_acc) & 0x80) == 0;
                if ascii {
                    for k in 0..tz {
                        if (*ptr.add(i + k) & 0x80) != 0 {
                            ascii = false;
                            break;
                        }
                    }
                }
                return (i + tz, ascii);
            }
            hi_acc = vorrq_u8(hi_acc, v);
            i += 16;
        }
        let ascii_prefix = (vmaxvq_u8(hi_acc) & 0x80) == 0;
        let (tail_rel, tail_ascii) = scan_json_string_ascii_scalar(&bytes[i..]);
        (i + tail_rel, ascii_prefix && tail_ascii)
    }
}

#[inline]
pub(crate) fn write_escaped_ascii(out: &mut Vec<u8>, bytes: &[u8]) {
    let first = crate::simd::find_json_special(bytes);
    if first == bytes.len() {
        out.reserve(bytes.len() + 2);
        out.push(b'"');
        out.extend_from_slice(bytes);
        out.push(b'"');
        return;
    }
    const HEX: &[u8; 16] = b"0123456789abcdef";
    out.reserve(bytes.len() + 4);
    out.push(b'"');
    let mut start = 0;
    let mut i = first;
    loop {
        if i > start {
            out.extend_from_slice(&bytes[start..i]);
        }
        if i >= bytes.len() {
            break;
        }
        let b = bytes[i];
        match b {
            b'"' => out.extend_from_slice(b"\\\""),
            b'\\' => out.extend_from_slice(b"\\\\"),
            b'\n' => out.extend_from_slice(b"\\n"),
            b'\r' => out.extend_from_slice(b"\\r"),
            b'\t' => out.extend_from_slice(b"\\t"),
            0x08 => out.extend_from_slice(b"\\b"),
            0x0c => out.extend_from_slice(b"\\f"),
            _ => out.extend_from_slice(&[
                b'\\',
                b'u',
                b'0',
                b'0',
                HEX[(b >> 4) as usize],
                HEX[(b & 0xf) as usize],
            ]),
        }
        start = i + 1;
        if start >= bytes.len() {
            break;
        }
        i = start + crate::simd::find_json_special(&bytes[start..]);
    }
    out.push(b'"');
}

const DIGIT_PAIRS: &[u8; 200] = b"00010203040506070809\
10111213141516171819\
20212223242526272829\
30313233343536373839\
40414243444546474849\
50515253545556575859\
60616263646566676869\
70717273747576777879\
80818283848586878889\
90919293949596979899";

#[inline]
pub(crate) fn write_i64(out: &mut Vec<u8>, n: i64) {
    if n == 0 {
        out.push(b'0');
        return;
    }
    let mut u: u64 = if n < 0 {
        out.push(b'-');
        n.wrapping_neg() as u64
    } else {
        n as u64
    };
    let mut tmp = [0u8; 20];
    let mut i = 20;
    while u >= 100 {
        let d = ((u % 100) * 2) as usize;
        u /= 100;
        i -= 2;
        tmp[i] = DIGIT_PAIRS[d];
        tmp[i + 1] = DIGIT_PAIRS[d + 1];
    }
    if u < 10 {
        i -= 1;
        tmp[i] = b'0' + u as u8;
    } else {
        let d = (u * 2) as usize;
        i -= 2;
        tmp[i] = DIGIT_PAIRS[d];
        tmp[i + 1] = DIGIT_PAIRS[d + 1];
    }
    out.extend_from_slice(&tmp[i..]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::VmConfig;

    #[test]
    fn json_parse_number_fast_path_matches_ieee754_exact() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let cases = [
            "0",
            "-0",
            "0.0",
            "-0.0",
            "1",
            "-1",
            "42",
            "3.14159265358979",
            "-3.14159265358979",
            "3.141592653589793",
            "3.14159265358979323846",
            "0.1",
            "0.2",
            "0.3",
            "0.000000123456789",
            "0.0000000000000000000001",
            "0.00000000000000000000001",
            "999999999999999",
            "-999999999999999",
            "999999999999999.0",
            "9007199254740991",
            "9007199254740992",
            "123456789012345.6",
            "1.000000000000000",
            "1.0000000000000001",
            "123.456789",
            "-0.0001",
            "1e10",
            "-2.5e-7",
            "1.7976931348623157e308",
        ];
        for s in cases {
            let parsed = json_parse(&mut vm, s).unwrap().as_f64().unwrap();
            let expected = s.parse::<f64>().unwrap();
            assert_eq!(parsed.to_bits(), expected.to_bits(), "mismatch for {s}");
        }
    }

    #[test]
    fn json_simd_string_roundtrip_escapes_and_utf8() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let long_ascii = "abcdefghijklmnopqrstuvwxyz0123456789".repeat(4);
        let input = format!(
            r#"{{"long":"{long_ascii}","esc":"hello \"world\" \\ \n\t\r\b\f\u0001 end","utf8":"café 日本語 🚀 {long_ascii}"}}"#
        );
        let val = json_parse(&mut vm, &input).unwrap();
        let out = json_stringify(&mut vm, val).unwrap();
        let out_str = vm.format_value(out);
        let val2 = json_parse(&mut vm, &out_str).unwrap();
        let out2 = json_stringify(&mut vm, val2).unwrap();
        assert_eq!(out_str, vm.format_value(out2));
    }

    #[test]
    fn json_parse_rejects_invalid_utf8_in_key() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let bad_key = b"{\"\xff\xfe\":1}";
        assert!(json_parse_bytes(&mut vm, bad_key).is_err());
    }

    #[test]
    fn scan_json_string_ascii_matches_scalar_all_alignments() {
        let mut buf = [b'x'; 128];
        for align in [0usize, 1, 7, 15, 16] {
            for len in [0usize, 1, 15, 16, 17, 31, 32, 48, 65] {
                let s = &mut buf[align..align + len];
                s.fill(b'a');
                assert_eq!(scan_json_string_ascii(s), (len, true));
                if len > 0 {
                    // Non-ASCII before quote
                    s[len - 1] = b'"';
                    assert_eq!(scan_json_string_ascii(s), (len - 1, true));
                    if len >= 2 {
                        s[0] = 0xC3;
                        assert_eq!(scan_json_string_ascii(s), (len - 1, false));
                        s[0] = b'a';
                    }
                    // Non-ASCII AFTER quote must NOT mark prefix non-ASCII!
                    if len >= 4 {
                        s[len / 2] = b'"';
                        s[len - 1] = 0xFF;
                        assert_eq!(
                            scan_json_string_ascii(s),
                            scan_json_string_ascii_scalar(s),
                            "after-quote non-ascii align={align} len={len}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn json_parse_mixed_array_gc_stress_and_dict_roundtrip() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        // Regression for P0 #1: mixed array containing strings/objects + non-SMI boxed doubles
        // under IBEX_GC_STRESS=1 must trace every previously initialized slot cleanly.
        let mixed_in = r#"["alpha",1.5,{"k":"beta"},-0.5,1700000000123,"gamma",3.25,[1,2.5,"z"]]"#;
        let parsed = json_parse(&mut vm, mixed_in).unwrap();
        let out_s = json_stringify(&mut vm, parsed).unwrap();
        assert_eq!(
            vm.format_value(out_s),
            r#"["alpha",1.5,{"k":"beta"},-0.5,1700000000123,"gamma",3.25,[1,2.5,"z"]]"#
        );
        // Dictionary-mode object (>64 properties) + StringInline <= 4 KiB roundtrip
        let op = vm.roots.intrinsics.object_proto;
        let big = alloc_object_with_proto(&mut vm, op, 8).unwrap();
        let r_big = vm.push_root(Value::from_object(big));
        for i in 0..70 {
            let k = vm.roots.atoms.intern(&format!("k{i}"));
            let bp = vm.root_at(r_big).as_ptr().unwrap();
            put_own_prop_unchecked(&mut vm, bp, k, Value::from_f64(i as f64)).unwrap();
        }
        let big_val = vm.root_at(r_big);
        let s_big = json_stringify(&mut vm, big_val).unwrap();
        let big_out = vm.format_value(s_big);
        assert!(big_out.contains("\"k0\":0") && big_out.contains("\"k69\":69"));
        let small = json_parse(&mut vm, &big_out).unwrap();
        let small_s = json_stringify(&mut vm, small).unwrap();
        assert_eq!(big_out, vm.format_value(small_s));
        // Extreme i64::MIN boundary (-2^63) in write_number_fast must not panic
        let neg_pow63 = Value::from_f64(-9_223_372_036_854_775_808.0);
        let s_min = json_stringify(&mut vm, neg_pow63).unwrap();
        assert!(!vm.format_value(s_min).is_empty());
        vm.pop_roots(r_big);
    }

    #[test]
    fn wave9_stringify_shape_overflow_and_nursery_allocs_under_gc_stress() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        // >32 distinct shapes in one JSON.stringify exercises inline-to-overflow shape cache spill
        let mut items = String::from("[");
        for i in 0..40 {
            if i > 0 {
                items.push(',');
            }
            items.push_str(&format!(r#"{{"s{i}":{i},"v":"ok_{i}"}}"#));
        }
        items.push(']');
        let parsed = json_parse(&mut vm, &items).unwrap();
        let out = json_stringify(&mut vm, parsed).unwrap();
        assert_eq!(vm.format_value(out), items);

        // Exercise alloc_native_fn (empty + non-empty name), alloc_array, and settle_promise
        // under both normal nursery bump-alloc and gc_stress fallback + major GC.
        for stress in [false, true] {
            vm.heap.gc_stress = stress;
            let nf_empty = crate::pic_cache::alloc_native_fn(&mut vm, 0, "", 0).unwrap();
            let nf_named = crate::pic_cache::alloc_native_fn(&mut vm, 0, "cb", 0).unwrap();
            let arr = crate::array::alloc_array(&mut vm, 8, ElementsKind::PackedValues).unwrap();
            let p = crate::promise::alloc_promise(&mut vm).unwrap();
            let r = vm.push_root(Value::from_object(p));
            let _ = vm.push_root(Value::from_object(nf_empty));
            let _ = vm.push_root(Value::from_object(nf_named));
            let _ = vm.push_root(Value::from_object(arr));
            // Trigger both inline-packable (SMI) and boxed-double settlement paths
            let p_live = vm.root_at(r).as_ptr().unwrap();
            crate::promise::settle_promise(&mut vm, p_live, 1, Value::from_f64(42.5)).unwrap();
            let _ = vm.heap.collect_major(&mut vm.roots);
            vm.shapes.bump_proto_epoch();
            vm.sync_state_from_heap();
            vm.pop_roots(r);
        }
    }
}
