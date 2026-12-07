//! ES2024 `%TypedArray%.prototype` methods:
//! `at`, `indexOf`, `lastIndexOf`, `includes`, `join`/`toString`, `copyWithin`, `reverse`,
//! `sort`, `forEach`, `map`, `filter`, `every`, `some`, `find`, `findIndex`, `findLast`,
//! `findLastIndex`, `reduce`, and `reduceRight`.

use crate::builtin_ids::BuiltinId;
use crate::coerce::{to_number, to_string_val};
use crate::string::value_to_bool;
use crate::proxy::is_callable;
use crate::typed_array::{
    is_typed_array_detached, require_typed_array, typed_array_effective_len,
    typed_array_elem_size, typed_array_get_f64, typed_array_get_val, typed_array_set_f64,
    typed_array_set_val,
};
use crate::vm::Vm;
use ibex_heap::{TypedArrayCell, TypedArrayKind};
use ibex_value::{HeapPtr32, Value};
use std::cmp::Ordering;

pub fn dispatch(
    vm: &mut Vm,
    id: BuiltinId,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    match id {
        BuiltinId::TypedArrayAt => ta_at(vm, this_val, args),
        BuiltinId::TypedArrayIndexOf => ta_index_of(vm, this_val, args),
        BuiltinId::TypedArrayLastIndexOf => ta_last_index_of(vm, this_val, args),
        BuiltinId::TypedArrayIncludes => ta_includes(vm, this_val, args),
        BuiltinId::TypedArrayJoin => ta_join(vm, this_val, args),
        BuiltinId::TypedArrayCopyWithin => ta_copy_within(vm, this_val, args),
        BuiltinId::TypedArrayReverse => ta_reverse(vm, this_val),
        BuiltinId::TypedArraySort => ta_sort(vm, this_val, args),
        BuiltinId::TypedArrayForEach => ta_for_each(vm, this_val, args),
        BuiltinId::TypedArrayMap => ta_map(vm, this_val, args),
        BuiltinId::TypedArrayFilter => ta_filter(vm, this_val, args),
        BuiltinId::TypedArrayEvery => ta_every(vm, this_val, args),
        BuiltinId::TypedArraySome => ta_some(vm, this_val, args),
        BuiltinId::TypedArrayFind => ta_find(vm, this_val, args, false, false),
        BuiltinId::TypedArrayFindIndex => ta_find(vm, this_val, args, false, true),
        BuiltinId::TypedArrayFindLast => ta_find(vm, this_val, args, true, false),
        BuiltinId::TypedArrayFindLastIndex => ta_find(vm, this_val, args, true, true),
        BuiltinId::TypedArrayReduce => ta_reduce(vm, this_val, args, false),
        BuiltinId::TypedArrayReduceRight => ta_reduce(vm, this_val, args, true),
        _ => Ok(Value::UNDEFINED),
    }
}

fn is_truthy(vm: &Vm, v: Value) -> bool {
    unsafe { value_to_bool(vm.heap.cage_base(), v) }
}

fn to_int_or_inf(vm: &mut Vm, v: Value) -> Result<f64, Value> {
    let n = to_number(vm, v)?;
    if n.is_nan() || n == 0.0 {
        Ok(0.0)
    } else if n.is_infinite() {
        Ok(n)
    } else {
        Ok(n.trunc())
    }
}

fn get_elem_checked(vm: &mut Vm, ptr: HeapPtr32, idx: usize) -> Result<Value, Value> {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        Ok(Value::UNDEFINED)
    } else {
        typed_array_get_val(vm, ptr, idx)
    }
}

fn ta_at(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "at")?;
    let saved = vm.push_root(this_val);
    let rel = to_int_or_inf(vm, args.first().copied().unwrap_or(Value::UNDEFINED))
        .inspect_err(|_| vm.pop_roots(saved))?;
    let ptr = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    let k = if rel >= 0.0 { rel } else { (len as f64) + rel };
    if k < 0.0 || k >= len as f64 || !k.is_finite() {
        return Ok(Value::UNDEFINED);
    }
    get_elem_checked(vm, ptr, k as usize)
}

fn bigint_exact_u64(vm: &Vm, val: Value, signed: bool) -> Option<u64> {
    let bi = crate::bigint::read_bigint(vm, val.as_ptr()?);
    if bi.limbs.len() > 2 {
        return None;
    }
    let lo = bi.limbs.first().copied().unwrap_or(0) as u64;
    let hi = bi.limbs.get(1).copied().unwrap_or(0) as u64;
    let mag = lo | (hi << 32);
    if !signed {
        if bi.neg && mag != 0 {
            return None;
        }
        Some(mag)
    } else if !bi.neg {
        (mag <= i64::MAX as u64).then_some(mag)
    } else if mag == 0 {
        Some(0)
    } else {
        (mag <= (i64::MIN as u64)).then_some(mag.wrapping_neg())
    }
}

#[derive(Copy, Clone)]
struct SearchRange {
    start: usize,
    end_inclusive: usize,
    reverse: bool,
}

/// Fast raw-memory search for `TypedArray.prototype.{indexOf,lastIndexOf,includes}`.
/// Resolves EPT once and uses NEON/SSE2 SIMD for 1-byte and 2-byte kinds.
fn ta_find_numeric(
    vm: &Vm,
    ptr: HeapPtr32,
    kind: TypedArrayKind,
    len: usize,
    range: SearchRange,
    target: f64,
    same_value_zero: bool,
) -> Option<usize> {
    let SearchRange {
        start,
        end_inclusive,
        reverse,
    } = range;
    if len == 0 || start > end_inclusive || end_inclusive >= len {
        return None;
    }
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    let es = typed_array_elem_size(kind);
    let base = crate::typed_array::ta_resolve_bytes(vm, ta, 0, len * es)?;
    let count = end_inclusive - start + 1;
    match kind {
        TypedArrayKind::Uint8 | TypedArrayKind::Uint8Clamped | TypedArrayKind::Int8 => {
            let needle = if kind == TypedArrayKind::Int8 {
                if !target.is_finite() || target.fract() != 0.0 || !(-128.0..=127.0).contains(&target) {
                    return None;
                }
                (target as i8) as u8
            } else {
                if !target.is_finite() || target.fract() != 0.0 || !(0.0..=255.0).contains(&target) {
                    return None;
                }
                target as u8
            };
            let slice = unsafe { core::slice::from_raw_parts(base.add(start), count) };
            if reverse {
                slice.iter().rposition(|&b| b == needle).map(|i| start + i)
            } else {
                crate::simd::find_byte_simd(slice, needle).map(|i| start + i)
            }
        }
        TypedArrayKind::Int16 | TypedArrayKind::Uint16 => {
            let needle = if kind == TypedArrayKind::Int16 {
                if !target.is_finite() || target.fract() != 0.0 || !(-32768.0..=32767.0).contains(&target) {
                    return None;
                }
                (target as i16) as u16
            } else {
                if !target.is_finite() || target.fract() != 0.0 || !(0.0..=65535.0).contains(&target) {
                    return None;
                }
                target as u16
            };
            let bytes = unsafe { core::slice::from_raw_parts(base.add(start * 2), count * 2) };
            if reverse {
                for i in (0..count).rev() {
                    let v = unsafe { core::ptr::read_unaligned(bytes.as_ptr().add(i * 2) as *const u16) };
                    if v == needle {
                        return Some(start + i);
                    }
                }
                None
            } else {
                crate::simd::find_u16_le_bytes_simd(bytes, needle).map(|i| start + i)
            }
        }
        TypedArrayKind::Int32 | TypedArrayKind::Uint32 => {
            let needle = if kind == TypedArrayKind::Int32 {
                if !target.is_finite()
                    || target.fract() != 0.0
                    || !(i32::MIN as f64..=i32::MAX as f64).contains(&target)
                {
                    return None;
                }
                (target as i32) as u32
            } else {
                if !target.is_finite()
                    || target.fract() != 0.0
                    || !(0.0..=u32::MAX as f64).contains(&target)
                {
                    return None;
                }
                target as u32
            };
            let p = unsafe { base.add(start * 4) };
            if (p as usize).is_multiple_of(core::mem::align_of::<u32>()) {
                let slice = unsafe { core::slice::from_raw_parts(p as *const u32, count) };
                if reverse {
                    slice.iter().rposition(|&x| x == needle).map(|i| start + i)
                } else {
                    slice.iter().position(|&x| x == needle).map(|i| start + i)
                }
            } else if reverse {
                for i in (0..count).rev() {
                    let v = unsafe { core::ptr::read_unaligned(p.add(i * 4) as *const u32) };
                    if v == needle {
                        return Some(start + i);
                    }
                }
                None
            } else {
                for i in 0..count {
                    let v = unsafe { core::ptr::read_unaligned(p.add(i * 4) as *const u32) };
                    if v == needle {
                        return Some(start + i);
                    }
                }
                None
            }
        }
        TypedArrayKind::Float32 => {
            let find_nan = same_value_zero && target.is_nan();
            if !find_nan {
                if target.is_nan() {
                    return None;
                }
                let f = target as f32;
                if (f as f64) != target {
                    return None;
                }
            }
            let f_target = target as f32;
            let p = unsafe { base.add(start * 4) };
            if reverse {
                for i in (0..count).rev() {
                    let v = unsafe { core::ptr::read_unaligned(p.add(i * 4) as *const f32) };
                    if (find_nan && v.is_nan()) || (!find_nan && v == f_target) {
                        return Some(start + i);
                    }
                }
            } else {
                for i in 0..count {
                    let v = unsafe { core::ptr::read_unaligned(p.add(i * 4) as *const f32) };
                    if (find_nan && v.is_nan()) || (!find_nan && v == f_target) {
                        return Some(start + i);
                    }
                }
            }
            None
        }
        TypedArrayKind::Float64 => {
            let find_nan = same_value_zero && target.is_nan();
            if !find_nan && target.is_nan() {
                return None;
            }
            let p = unsafe { base.add(start * 8) };
            if reverse {
                for i in (0..count).rev() {
                    let v = unsafe { core::ptr::read_unaligned(p.add(i * 8) as *const f64) };
                    if (find_nan && v.is_nan()) || (!find_nan && v == target) {
                        return Some(start + i);
                    }
                }
            } else {
                for i in 0..count {
                    let v = unsafe { core::ptr::read_unaligned(p.add(i * 8) as *const f64) };
                    if (find_nan && v.is_nan()) || (!find_nan && v == target) {
                        return Some(start + i);
                    }
                }
            }
            None
        }
        TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64 => None,
    }
}

fn ta_find_bigint(
    vm: &Vm,
    ptr: HeapPtr32,
    kind: TypedArrayKind,
    len: usize,
    range: SearchRange,
    search_val: Value,
) -> Option<usize> {
    let SearchRange {
        start,
        end_inclusive,
        reverse,
    } = range;
    if len == 0 || start > end_inclusive || end_inclusive >= len || !search_val.is_bigint() {
        return None;
    }
    let needle = bigint_exact_u64(vm, search_val, kind == TypedArrayKind::BigInt64)?;
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    let base = crate::typed_array::ta_resolve_bytes(vm, ta, 0, len * 8)?;
    let count = end_inclusive - start + 1;
    let p = unsafe { base.add(start * 8) };
    if reverse {
        for i in (0..count).rev() {
            let v = unsafe { core::ptr::read_unaligned(p.add(i * 8) as *const u64) };
            if v == needle {
                return Some(start + i);
            }
        }
    } else {
        for i in 0..count {
            let v = unsafe { core::ptr::read_unaligned(p.add(i * 8) as *const u64) };
            if v == needle {
                return Some(start + i);
            }
        }
    }
    None
}

fn ta_index_of(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "indexOf")?;
    if len == 0 {
        return Ok(Value::from_f64(-1.0));
    }
    let search = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(this_val);
    let r_search = vm.push_root(search);
    let from = if let Some(&fi) = args.get(1) {
        to_int_or_inf(vm, fi).inspect_err(|_| vm.pop_roots(saved))?
    } else {
        0.0
    };
    let ptr = vm.root_at(saved).as_ptr().unwrap();
    let search_live = vm.root_at(r_search);
    vm.pop_roots(saved);
    if from >= len as f64 {
        return Ok(Value::from_f64(-1.0));
    }
    let start = if from >= 0.0 {
        from as usize
    } else {
        ((len as f64) + from).max(0.0) as usize
    };
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        return Ok(Value::from_f64(-1.0));
    }
    let range = SearchRange {
        start,
        end_inclusive: len - 1,
        reverse: false,
    };
    let found = if matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64) {
        ta_find_bigint(vm, ptr, kind, len, range, search_live)
    } else if let Some(target) = search_live.as_f64() {
        ta_find_numeric(vm, ptr, kind, len, range, target, false)
    } else {
        None
    };
    Ok(Value::from_f64(found.map_or(-1.0, |i| i as f64)))
}

fn ta_last_index_of(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "lastIndexOf")?;
    if len == 0 {
        return Ok(Value::from_f64(-1.0));
    }
    let search = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(this_val);
    let r_search = vm.push_root(search);
    let from = if let Some(&fi) = args.get(1) {
        to_int_or_inf(vm, fi).inspect_err(|_| vm.pop_roots(saved))?
    } else {
        (len as f64) - 1.0
    };
    let ptr = vm.root_at(saved).as_ptr().unwrap();
    let search_live = vm.root_at(r_search);
    vm.pop_roots(saved);
    let k = if from >= 0.0 {
        from.min((len - 1) as f64)
    } else {
        (len as f64) + from
    };
    if k < 0.0 {
        return Ok(Value::from_f64(-1.0));
    }
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        return Ok(Value::from_f64(-1.0));
    }
    let range = SearchRange {
        start: 0,
        end_inclusive: k as usize,
        reverse: true,
    };
    let found = if matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64) {
        ta_find_bigint(vm, ptr, kind, len, range, search_live)
    } else if let Some(target) = search_live.as_f64() {
        ta_find_numeric(vm, ptr, kind, len, range, target, false)
    } else {
        None
    };
    Ok(Value::from_f64(found.map_or(-1.0, |i| i as f64)))
}

fn ta_includes(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "includes")?;
    if len == 0 {
        return Ok(Value::FALSE);
    }
    let search = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(this_val);
    let r_search = vm.push_root(search);
    let from = if let Some(&fi) = args.get(1) {
        to_int_or_inf(vm, fi).inspect_err(|_| vm.pop_roots(saved))?
    } else {
        0.0
    };
    let ptr = vm.root_at(saved).as_ptr().unwrap();
    let search_live = vm.root_at(r_search);
    vm.pop_roots(saved);
    if from >= len as f64 {
        return Ok(Value::FALSE);
    }
    let start = if from >= 0.0 {
        from as usize
    } else {
        ((len as f64) + from).max(0.0) as usize
    };
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(vm, ta) {
        return Ok(Value::FALSE);
    }
    let range = SearchRange {
        start,
        end_inclusive: len - 1,
        reverse: false,
    };
    let found = if matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64) {
        ta_find_bigint(vm, ptr, kind, len, range, search_live)
    } else if let Some(target) = search_live.as_f64() {
        ta_find_numeric(vm, ptr, kind, len, range, target, true)
    } else {
        None
    };
    Ok(Value::from_bool(found.is_some()))
}

#[inline(always)]
fn ta_write_u64(out: &mut Vec<u8>, u: u64) {
    if u <= i64::MAX as u64 {
        crate::json::write_i64(out, u as i64);
    } else {
        crate::json::write_i64(out, (u / 10) as i64);
        out.push(b'0' + (u % 10) as u8);
    }
}

struct TaStackFmt {
    buf: [u8; 40],
    len: usize,
}

impl core::fmt::Write for TaStackFmt {
    #[inline]
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let bytes = s.as_bytes();
        let n = bytes.len().min(self.buf.len() - self.len);
        self.buf[self.len..self.len + n].copy_from_slice(&bytes[..n]);
        self.len += n;
        Ok(())
    }
}

/// Zero-heap-alloc ECMA-262 `Number::toString(n, 10)` directly into an ASCII byte buffer.
#[inline]
fn ta_write_f64(out: &mut Vec<u8>, n: f64) {
    if n.is_nan() {
        out.extend_from_slice(b"NaN");
        return;
    }
    if n == 0.0 {
        out.push(b'0');
        return;
    }
    if n.is_infinite() {
        out.extend_from_slice(if n.is_sign_positive() { b"Infinity" } else { b"-Infinity" });
        return;
    }
    let i = n as i64;
    if (i as f64) == n && i.unsigned_abs() < 1_000_000_000_000_000 {
        crate::json::write_i64(out, i);
        return;
    }
    let neg = n.is_sign_negative();
    let abs = n.abs();
    let mut sf = TaStackFmt { buf: [0u8; 40], len: 0 };
    let _ = core::fmt::write(&mut sf, format_args!("{abs:e}"));
    let sci = &sf.buf[..sf.len];
    let e_pos = sci.iter().position(|&b| b == b'e').unwrap_or(sci.len());
    let (mantissa, exp_bytes) = (&sci[..e_pos], &sci[e_pos + 1..]);
    let (exp_neg, exp_digits) = match exp_bytes.first() {
        Some(b'-') => (true, &exp_bytes[1..]),
        Some(b'+') => (false, &exp_bytes[1..]),
        _ => (false, exp_bytes),
    };
    let mut exp_abs: i32 = 0;
    for &b in exp_digits {
        exp_abs = exp_abs * 10 + (b - b'0') as i32;
    }
    let exp = if exp_neg { -exp_abs } else { exp_abs };
    let mut digits = [0u8; 24];
    let mut k = 0usize;
    for &b in mantissa {
        if b != b'.' {
            digits[k] = b;
            k += 1;
        }
    }
    let (k_i32, dec_exp) = (k as i32, exp + 1);
    if neg {
        out.push(b'-');
    }
    if k_i32 <= dec_exp && dec_exp <= 21 {
        out.extend_from_slice(&digits[..k]);
        out.resize(out.len() + (dec_exp - k_i32) as usize, b'0');
    } else if dec_exp > 0 && dec_exp <= 21 {
        let split = dec_exp as usize;
        out.extend_from_slice(&digits[..split]);
        out.push(b'.');
        out.extend_from_slice(&digits[split..k]);
    } else if dec_exp > -6 && dec_exp <= 0 {
        out.extend_from_slice(b"0.");
        out.resize(out.len() + (-dec_exp) as usize, b'0');
        out.extend_from_slice(&digits[..k]);
    } else {
        out.push(digits[0]);
        if k > 1 {
            out.push(b'.');
            out.extend_from_slice(&digits[1..k]);
        }
        out.push(b'e');
        out.push(if exp >= 0 { b'+' } else { b'-' });
        crate::json::write_i64(out, exp.unsigned_abs() as i64);
    }
}

fn ta_join(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "join")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let sep_owned: Option<String> = match args.first().copied() {
        None => None,
        Some(v) if v.is_undefined() => None,
        Some(v) => Some(to_string_val(scope.vm(), v)?),
    };
    if len == 0 {
        let s = scope
            .vm()
            .get_empty_str()
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        return Ok(Value::from_string(s));
    }
    let sep: &str = sep_owned.as_deref().unwrap_or(",");
    let sep_bytes = sep.as_bytes();
    let ptr = scope.get_ptr(h_this);
    let ta = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    let live_len = len.min(typed_array_effective_len(scope.vm_ref(), ta));
    let es = typed_array_elem_size(kind);
    let per_elem: usize = match kind {
        TypedArrayKind::Uint8 | TypedArrayKind::Uint8Clamped | TypedArrayKind::Int8 => 3,
        TypedArrayKind::Int16 | TypedArrayKind::Uint16 => 5,
        TypedArrayKind::Int32 | TypedArrayKind::Uint32 => 8,
        _ => 12,
    };
    let mut out = Vec::new();
    let est = len.saturating_mul(per_elem.saturating_add(sep_bytes.len()));
    let _ = out.try_reserve(est.min(16 * 1024 * 1024));

    if live_len > 0
        && let Some(base) = crate::typed_array::ta_resolve_bytes(scope.vm_ref(), ta, 0, live_len * es)
    {
        let raw = unsafe { core::slice::from_raw_parts(base, live_len * es) };
        macro_rules! emit_elems {
            ($iter:expr, $writer:expr) => {{
                if sep_bytes.len() == 1 {
                    let sb = sep_bytes[0];
                    for (i, item) in $iter.enumerate() {
                        if i > 0 {
                            out.push(sb);
                        }
                        $writer(&mut out, item);
                    }
                } else {
                    for (i, item) in $iter.enumerate() {
                        if i > 0 {
                            out.extend_from_slice(sep_bytes);
                        }
                        $writer(&mut out, item);
                    }
                }
            }};
        }
        use crate::json::write_i64;
        match kind {
            TypedArrayKind::Uint8 | TypedArrayKind::Uint8Clamped => {
                emit_elems!(raw.iter().map(|&b| b as i64), write_i64);
            }
            TypedArrayKind::Int8 => {
                emit_elems!(raw.iter().map(|&b| b as i8 as i64), write_i64);
            }
            TypedArrayKind::Int16 => emit_elems!(
                raw.as_chunks::<2>().0.iter().map(|&c| i16::from_ne_bytes(c) as i64),
                write_i64
            ),
            TypedArrayKind::Uint16 => emit_elems!(
                raw.as_chunks::<2>().0.iter().map(|&c| u16::from_ne_bytes(c) as i64),
                write_i64
            ),
            TypedArrayKind::Int32 => emit_elems!(
                raw.as_chunks::<4>().0.iter().map(|&c| i32::from_ne_bytes(c) as i64),
                write_i64
            ),
            TypedArrayKind::Uint32 => emit_elems!(
                raw.as_chunks::<4>().0.iter().map(|&c| u32::from_ne_bytes(c) as i64),
                write_i64
            ),
            TypedArrayKind::Float32 => emit_elems!(
                raw.as_chunks::<4>().0.iter().map(|&c| f32::from_ne_bytes(c) as f64),
                ta_write_f64
            ),
            TypedArrayKind::Float64 => emit_elems!(
                raw.as_chunks::<8>().0.iter().map(|&c| f64::from_ne_bytes(c)),
                ta_write_f64
            ),
            TypedArrayKind::BigInt64 => emit_elems!(
                raw.as_chunks::<8>().0.iter().map(|&c| i64::from_ne_bytes(c)),
                write_i64
            ),
            TypedArrayKind::BigUint64 => emit_elems!(
                raw.as_chunks::<8>().0.iter().map(|&c| u64::from_ne_bytes(c)),
                ta_write_u64
            ),
        }
    }
    for i in live_len..len {
        if i > 0 {
            out.extend_from_slice(sep_bytes);
        }
    }
    let s = if sep.is_ascii() {
        scope.vm().alloc_ascii(&out)
    } else {
        // SAFETY: all formatted numeric elements are ASCII and `sep` is valid UTF-8.
        let text = unsafe { core::str::from_utf8_unchecked(&out) };
        scope.vm().alloc_str(text)
    }
    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(Value::from_string(s))
}

fn ta_copy_within(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "copyWithin")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let h_a2 = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
    let a0 = scope.get(h_a0);
    let to = crate::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, len as i64)? as usize;
    let a1 = scope.get(h_a1);
    let from = crate::typed_array_es2024::ta_relative_index(scope.vm(), a1, 0, len as i64)? as usize;
    let a2 = scope.get(h_a2);
    let end =
        crate::typed_array_es2024::ta_relative_index(scope.vm(), a2, len as i64, len as i64)? as usize;
    let ptr = scope.get_ptr(h_this);
    let ta = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(scope.vm_ref(), ta) {
        return Err(scope
            .vm()
            .make_type_error("Cannot perform copyWithin on a detached ArrayBuffer"));
    }
    let count = end.saturating_sub(from).min(len.saturating_sub(to));
    if count > 0 && from != to {
        let es = typed_array_elem_size(kind);
        let max_end = (from.max(to) + count) * es;
        if let Some(base_ptr) = crate::typed_array::ta_resolve_bytes(scope.vm_ref(), ta, 0, max_end)
        {
            unsafe {
                core::ptr::copy(base_ptr.add(from * es), base_ptr.add(to * es), count * es);
            }
        }
    }
    Ok(scope.get(h_this))
}

/// Reverse `len` contiguous `elem_size`-byte elements in-place (works for all 11 TypedArray kinds).
pub(crate) unsafe fn reverse_raw_elements(base: *mut u8, len: usize, elem_size: usize) {
    if len <= 1 {
        return;
    }
    match elem_size {
        1 => unsafe { core::slice::from_raw_parts_mut(base, len) }.reverse(),
        2 => {
            if (base as usize).is_multiple_of(2) {
                unsafe { core::slice::from_raw_parts_mut(base as *mut u16, len) }.reverse();
            } else {
                for i in 0..(len / 2) {
                    let j = len - 1 - i;
                    unsafe {
                        let a = core::ptr::read_unaligned(base.add(i * 2) as *const u16);
                        let b = core::ptr::read_unaligned(base.add(j * 2) as *const u16);
                        core::ptr::write_unaligned(base.add(i * 2) as *mut u16, b);
                        core::ptr::write_unaligned(base.add(j * 2) as *mut u16, a);
                    }
                }
            }
        }
        4 => {
            if (base as usize).is_multiple_of(4) {
                unsafe { core::slice::from_raw_parts_mut(base as *mut u32, len) }.reverse();
            } else {
                for i in 0..(len / 2) {
                    let j = len - 1 - i;
                    unsafe {
                        let a = core::ptr::read_unaligned(base.add(i * 4) as *const u32);
                        let b = core::ptr::read_unaligned(base.add(j * 4) as *const u32);
                        core::ptr::write_unaligned(base.add(i * 4) as *mut u32, b);
                        core::ptr::write_unaligned(base.add(j * 4) as *mut u32, a);
                    }
                }
            }
        }
        8 => {
            if (base as usize).is_multiple_of(8) {
                unsafe { core::slice::from_raw_parts_mut(base as *mut u64, len) }.reverse();
            } else {
                for i in 0..(len / 2) {
                    let j = len - 1 - i;
                    unsafe {
                        let a = core::ptr::read_unaligned(base.add(i * 8) as *const u64);
                        let b = core::ptr::read_unaligned(base.add(j * 8) as *const u64);
                        core::ptr::write_unaligned(base.add(i * 8) as *mut u64, b);
                        core::ptr::write_unaligned(base.add(j * 8) as *mut u64, a);
                    }
                }
            }
        }
        _ => {}
    }
}

fn ta_reverse(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let (ptr, kind, len) = require_typed_array(vm, this_val, "reverse")?;
    if len > 1 {
        let es = typed_array_elem_size(kind);
        let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
        if let Some(base) = crate::typed_array::ta_resolve_bytes(vm, ta, 0, len * es) {
            unsafe { reverse_raw_elements(base, len, es) };
        }
    }
    Ok(this_val)
}

#[inline]
fn compare_f32_ecma(a: f32, b: f32) -> Ordering {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => Ordering::Equal,
        (true, false) => Ordering::Greater,
        (false, true) => Ordering::Less,
        (false, false) => {
            if a < b {
                Ordering::Less
            } else if a > b {
                Ordering::Greater
            } else if a == 0.0 {
                a.is_sign_positive().cmp(&b.is_sign_positive())
            } else {
                Ordering::Equal
            }
        }
    }
}

/// Sort `len` elements of `kind` in-place using ECMA-262 default numeric order (`-0 < +0`, `NaN` last).
pub(crate) unsafe fn sort_typed_array_default(base: *mut u8, len: usize, kind: TypedArrayKind) {
    if len <= 1 {
        return;
    }
    macro_rules! sort_int_slice {
        ($ty:ty) => {{
            if (base as usize).is_multiple_of(core::mem::align_of::<$ty>()) {
                unsafe { core::slice::from_raw_parts_mut(base as *mut $ty, len) }.sort_unstable();
            } else {
                let mut tmp = Vec::with_capacity(len);
                for i in 0..len {
                    tmp.push(unsafe {
                        core::ptr::read_unaligned(base.add(i * core::mem::size_of::<$ty>()) as *const $ty)
                    });
                }
                tmp.sort_unstable();
                for (i, v) in tmp.into_iter().enumerate() {
                    unsafe {
                        core::ptr::write_unaligned(base.add(i * core::mem::size_of::<$ty>()) as *mut $ty, v);
                    }
                }
            }
        }};
    }
    match kind {
        TypedArrayKind::Uint8 | TypedArrayKind::Uint8Clamped => {
            let slice = unsafe { core::slice::from_raw_parts_mut(base, len) };
            if len >= 256 {
                let mut counts = [0usize; 256];
                for &b in slice.iter() {
                    counts[b as usize] += 1;
                }
                let mut off = 0usize;
                for (val, &c) in counts.iter().enumerate() {
                    if c > 0 {
                        slice[off..off + c].fill(val as u8);
                        off += c;
                    }
                }
            } else {
                slice.sort_unstable();
            }
        }
        TypedArrayKind::Int8 => {
            let slice = unsafe { core::slice::from_raw_parts_mut(base as *mut i8, len) };
            if len >= 256 {
                let mut counts = [0usize; 256];
                for &b in slice.iter() {
                    counts[((b as i16) + 128) as usize] += 1;
                }
                let mut off = 0usize;
                for (idx, &c) in counts.iter().enumerate() {
                    if c > 0 {
                        slice[off..off + c].fill((idx as i16 - 128) as i8);
                        off += c;
                    }
                }
            } else {
                slice.sort_unstable();
            }
        }
        TypedArrayKind::Int16 => sort_int_slice!(i16),
        TypedArrayKind::Uint16 => sort_int_slice!(u16),
        TypedArrayKind::Int32 => sort_int_slice!(i32),
        TypedArrayKind::Uint32 => sort_int_slice!(u32),
        TypedArrayKind::BigInt64 => sort_int_slice!(i64),
        TypedArrayKind::BigUint64 => sort_int_slice!(u64),
        TypedArrayKind::Float32 => {
            if (base as usize).is_multiple_of(4) {
                unsafe { core::slice::from_raw_parts_mut(base as *mut f32, len) }
                    .sort_unstable_by(|a, b| compare_f32_ecma(*a, *b));
            } else {
                let mut tmp = Vec::with_capacity(len);
                for i in 0..len {
                    tmp.push(unsafe { core::ptr::read_unaligned(base.add(i * 4) as *const f32) });
                }
                tmp.sort_unstable_by(|a, b| compare_f32_ecma(*a, *b));
                for (i, v) in tmp.into_iter().enumerate() {
                    unsafe { core::ptr::write_unaligned(base.add(i * 4) as *mut f32, v) };
                }
            }
        }
        TypedArrayKind::Float64 => {
            if (base as usize).is_multiple_of(8) {
                unsafe { core::slice::from_raw_parts_mut(base as *mut f64, len) }
                    .sort_unstable_by(|a, b| compare_ta_numeric(*a, *b));
            } else {
                let mut tmp = Vec::with_capacity(len);
                for i in 0..len {
                    tmp.push(unsafe { core::ptr::read_unaligned(base.add(i * 8) as *const f64) });
                }
                tmp.sort_unstable_by(|a, b| compare_ta_numeric(*a, *b));
                for (i, v) in tmp.into_iter().enumerate() {
                    unsafe { core::ptr::write_unaligned(base.add(i * 8) as *mut f64, v) };
                }
            }
        }
    }
}

#[inline]
fn compare_ta_numeric(a: f64, b: f64) -> Ordering {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => Ordering::Equal,
        (true, false) => Ordering::Greater,
        (false, true) => Ordering::Less,
        (false, false) => {
            if a < b {
                Ordering::Less
            } else if a > b {
                Ordering::Greater
            } else if a == 0.0 {
                match (a.is_sign_negative(), b.is_sign_negative()) {
                    (true, false) => Ordering::Less,
                    (false, true) => Ordering::Greater,
                    _ => Ordering::Equal,
                }
            } else {
                Ordering::Equal
            }
        }
    }
}

pub(crate) fn sort_bigint_typed_array(
    vm: &mut Vm,
    src_val: Value,
    dst_val: Value,
    kind: TypedArrayKind,
    len: usize,
    cmp_fn: Value,
) -> Result<Value, Value> {
    let signed = kind == TypedArrayKind::BigInt64;
    let src_ptr = src_val.as_ptr().unwrap();
    let mut vals: Vec<u64> = {
        let ta = unsafe { &*(vm.heap.ptr_to_raw(src_ptr) as *const TypedArrayCell) };
        let eff = len.min(typed_array_effective_len(vm, ta));
        let mut v = Vec::with_capacity(eff);
        for i in 0..eff {
            let u = crate::typed_array::ta_resolve_bytes(vm, ta, i * 8, 8)
                .map(|p| unsafe { core::ptr::read_unaligned(p as *const u64) })
                .unwrap_or(0);
            v.push(u);
        }
        v
    };
    let mut scope = vm.root_scope();
    let h_dst = scope.root(dst_val);
    let h_cmp = scope.root(cmp_fn);
    if cmp_fn.is_undefined() {
        if signed {
            vals.sort_by_key(|&a| a as i64);
        } else {
            vals.sort_unstable();
        }
    } else {
        let n = vals.len();
        let mut buf = vec![0u64; n];
        let mut width = 1usize;
        while width < n {
            let mut start = 0;
            while start < n {
                let mid = (start + width).min(n);
                let end = (start + 2 * width).min(n);
                let (mut l, mut r, mut k) = (start, mid, start);
                while l < mid && r < end {
                    let a_bi = if signed {
                        crate::bigint::BigIntVal::from_i64(vals[l] as i64)
                    } else {
                        crate::bigint::BigIntVal::from_u64(vals[l])
                    };
                    let b_bi = if signed {
                        crate::bigint::BigIntVal::from_i64(vals[r] as i64)
                    } else {
                        crate::bigint::BigIntVal::from_u64(vals[r])
                    };
                    let a_val = crate::bigint::alloc_bigint(scope.vm(), &a_bi)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let h_a = scope.root(a_val);
                    let b_val = crate::bigint::alloc_bigint(scope.vm(), &b_bi)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let a_live = scope.get(h_a);
                    let cmp_live = scope.get(h_cmp);
                    let res = scope.vm().call_value(cmp_live, Value::UNDEFINED, &[a_live, b_val])?;
                    let d = to_number(scope.vm(), res)?;
                    if d.is_nan() || d <= 0.0 {
                        buf[k] = vals[l];
                        l += 1;
                    } else {
                        buf[k] = vals[r];
                        r += 1;
                    }
                    k += 1;
                }
                while l < mid {
                    buf[k] = vals[l];
                    l += 1;
                    k += 1;
                }
                while r < end {
                    buf[k] = vals[r];
                    r += 1;
                    k += 1;
                }
                vals[start..end].copy_from_slice(&buf[start..end]);
                start += 2 * width;
            }
            width *= 2;
        }
    }
    let live_dst = scope.get(h_dst);
    let dst_ptr = live_dst.as_ptr().unwrap();
    let ta = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(dst_ptr) as *const TypedArrayCell) };
    if !is_typed_array_detached(scope.vm_ref(), ta) {
        let eff = vals.len().min(typed_array_effective_len(scope.vm_ref(), ta));
        for (i, &u) in vals.iter().take(eff).enumerate() {
            if let Some(p) = crate::typed_array::ta_resolve_bytes(scope.vm_ref(), ta, i * 8, 8) {
                unsafe { core::ptr::write_unaligned(p as *mut u64, u) };
            }
        }
    }
    Ok(live_dst)
}

fn ta_sort(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let cmp_fn = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !cmp_fn.is_undefined() && !is_callable(vm, cmp_fn) {
        return Err(vm.make_type_error("TypedArray.prototype.sort comparator is not a function"));
    }
    let (ptr, kind, len) = require_typed_array(vm, this_val, "sort")?;
    if cmp_fn.is_undefined() {
        if len > 1 {
            let es = typed_array_elem_size(kind);
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if let Some(base) = crate::typed_array::ta_resolve_bytes(vm, ta, 0, len * es) {
                unsafe { sort_typed_array_default(base, len, kind) };
            }
        }
        return Ok(this_val);
    }
    if matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64) {
        return sort_bigint_typed_array(vm, this_val, this_val, kind, len, cmp_fn);
    }
    let mut vals: Vec<f64> = (0..len).map(|i| typed_array_get_f64(vm, ptr, i)).collect();
    // Stable insertion/merge sort when a JS comparefn is supplied
    let saved = vm.push_root(this_val);
    let r_cmp = vm.push_root(cmp_fn);
    let mut buf = vec![0.0; len];
    let mut width = 1usize;
    while width < len {
        let mut start = 0;
        while start < len {
            let mid = (start + width).min(len);
            let end = (start + 2 * width).min(len);
            let (mut l, mut r, mut k) = (start, mid, start);
            while l < mid && r < end {
                let cmp_live = vm.root_at(r_cmp);
                let res = vm
                    .call_value(
                        cmp_live,
                        Value::UNDEFINED,
                        &[Value::from_f64(vals[l]), Value::from_f64(vals[r])],
                    )
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let d = to_number(vm, res).inspect_err(|_| vm.pop_roots(saved))?;
                if d.is_nan() || d <= 0.0 {
                    buf[k] = vals[l];
                    l += 1;
                } else {
                    buf[k] = vals[r];
                    r += 1;
                }
                k += 1;
            }
            while l < mid {
                buf[k] = vals[l];
                l += 1;
                k += 1;
            }
            while r < end {
                buf[k] = vals[r];
                r += 1;
                k += 1;
            }
            vals[start..end].copy_from_slice(&buf[start..end]);
            start += 2 * width;
        }
        width *= 2;
    }
    let live_this = vm.root_at(saved);
    let ptr_live = live_this.as_ptr().unwrap();
    vm.pop_roots(saved);
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr_live) as *const TypedArrayCell) };
    if !is_typed_array_detached(vm, ta) {
        for (i, v) in vals.into_iter().enumerate() {
            typed_array_set_f64(vm, ptr_live, i, v);
        }
    }
    Ok(live_this)
}

fn require_callback(vm: &mut Vm, args: &[Value], method: &str) -> Result<(Value, Value), Value> {
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, cb) {
        return Err(vm.make_type_error(&format!(
            "TypedArray.prototype.{method} callback is not a function"
        )));
    }
    let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    Ok((cb, this_arg))
}

fn ta_for_each(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "forEach")?;
    let (cb, this_arg) = require_callback(vm, args, "forEach")?;
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let r_this = vm.push_root(this_arg);
    for i in 0..len {
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let ta_val = vm.root_at(saved);
        let cb_live = vm.root_at(r_cb);
        let th_live = vm.root_at(r_this);
        vm.call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])
            .inspect_err(|_| vm.pop_roots(saved))?;
    }
    vm.pop_roots(saved);
    Ok(Value::UNDEFINED)
}

fn ta_map(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "map")?;
    let (cb, this_arg) = require_callback(vm, args, "map")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_cb = scope.root(cb);
    let h_ta = scope.root(this_arg);
    let tv = scope.get(h_this);
    let out = crate::typed_array_es2024::typed_array_species_create(
        scope.vm(),
        tv,
        kind,
        &[Value::from_f64(len as f64)],
        Some(len),
    )?;
    let h_out = scope.root(out);
    for i in 0..len {
        let ta_val = scope.get(h_this);
        let elem = get_elem_checked(scope.vm(), ta_val.as_ptr().unwrap(), i)?;
        let ta_val = scope.get(h_this);
        let cb_live = scope.get(h_cb);
        let th_live = scope.get(h_ta);
        let mapped = scope
            .vm()
            .call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])?;
        let out_ptr = scope.get_ptr(h_out);
        typed_array_set_val(scope.vm(), out_ptr, i, mapped)?;
    }
    Ok(scope.get(h_out))
}

fn ta_filter(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "filter")?;
    let (cb, this_arg) = require_callback(vm, args, "filter")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_cb = scope.root(cb);
    let h_ta = scope.root(this_arg);
    let mut kept = Vec::new();
    for i in 0..len {
        let ta_val = scope.get(h_this);
        let elem = get_elem_checked(scope.vm(), ta_val.as_ptr().unwrap(), i)?;
        let h_el = scope.root(elem);
        let ta_val = scope.get(h_this);
        let cb_live = scope.get(h_cb);
        let th_live = scope.get(h_ta);
        let keep = scope
            .vm()
            .call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])?;
        if is_truthy(scope.vm_ref(), keep) {
            kept.push(h_el);
        }
    }
    let tv = scope.get(h_this);
    let out = crate::typed_array_es2024::typed_array_species_create(
        scope.vm(),
        tv,
        kind,
        &[Value::from_f64(kept.len() as f64)],
        Some(kept.len()),
    )?;
    let h_out = scope.root(out);
    for (i, hv) in kept.into_iter().enumerate() {
        let v = scope.get(hv);
        let out_ptr = scope.get_ptr(h_out);
        typed_array_set_val(scope.vm(), out_ptr, i, v)?;
    }
    Ok(scope.get(h_out))
}

fn ta_every(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "every")?;
    let (cb, this_arg) = require_callback(vm, args, "every")?;
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let r_this = vm.push_root(this_arg);
    for i in 0..len {
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let ta_val = vm.root_at(saved);
        let cb_live = vm.root_at(r_cb);
        let th_live = vm.root_at(r_this);
        let ok = vm
            .call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])
            .inspect_err(|_| vm.pop_roots(saved))?;
        if !is_truthy(vm, ok) {
            vm.pop_roots(saved);
            return Ok(Value::FALSE);
        }
    }
    vm.pop_roots(saved);
    Ok(Value::TRUE)
}

fn ta_some(vm: &mut Vm, this_val: Value, args: &[Value]) -> Result<Value, Value> {
    let (_, _, len) = require_typed_array(vm, this_val, "some")?;
    let (cb, this_arg) = require_callback(vm, args, "some")?;
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let r_this = vm.push_root(this_arg);
    for i in 0..len {
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let ta_val = vm.root_at(saved);
        let cb_live = vm.root_at(r_cb);
        let th_live = vm.root_at(r_this);
        let ok = vm
            .call_value(cb_live, th_live, &[elem, Value::from_f64(i as f64), ta_val])
            .inspect_err(|_| vm.pop_roots(saved))?;
        if is_truthy(vm, ok) {
            vm.pop_roots(saved);
            return Ok(Value::TRUE);
        }
    }
    vm.pop_roots(saved);
    Ok(Value::FALSE)
}

fn ta_find(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
    reverse: bool,
    return_index: bool,
) -> Result<Value, Value> {
    let name = match (reverse, return_index) {
        (false, false) => "find",
        (false, true) => "findIndex",
        (true, false) => "findLast",
        (true, true) => "findLastIndex",
    };
    let (_, _, len) = require_typed_array(vm, this_val, name)?;
    let (cb, this_arg) = require_callback(vm, args, name)?;
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let r_this = vm.push_root(this_arg);
    for step in 0..len {
        let i = if reverse { len - 1 - step } else { step };
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let r_elem = vm.push_root(elem);
        let ta_val = vm.root_at(saved);
        let cb_live = vm.root_at(r_cb);
        let th_live = vm.root_at(r_this);
        let ok = vm
            .call_value(cb_live, th_live, &[vm.root_at(r_elem), Value::from_f64(i as f64), ta_val])
            .inspect_err(|_| vm.pop_roots(saved))?;
        let found_val = vm.root_at(r_elem);
        vm.pop_roots(r_elem);
        if is_truthy(vm, ok) {
            vm.pop_roots(saved);
            return Ok(if return_index {
                Value::from_f64(i as f64)
            } else {
                found_val
            });
        }
    }
    vm.pop_roots(saved);
    Ok(if return_index {
        Value::from_f64(-1.0)
    } else {
        Value::UNDEFINED
    })
}

fn ta_reduce(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
    right: bool,
) -> Result<Value, Value> {
    let name = if right { "reduceRight" } else { "reduce" };
    let (_ptr, _, len) = require_typed_array(vm, this_val, name)?;
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, cb) {
        return Err(vm.make_type_error(&format!(
            "TypedArray.prototype.{name} callback is not a function"
        )));
    }
    let has_init = args.len() >= 2;
    if !has_init && len == 0 {
        return Err(vm.make_type_error("Reduce of empty typed array with no initial value"));
    }
    let saved = vm.push_root(this_val);
    let r_cb = vm.push_root(cb);
    let (init_acc, start_step) = if has_init {
        (args[1], 0usize)
    } else {
        let first_idx = if right { len - 1 } else { 0 };
        let first_v = typed_array_get_val(vm, vm.root_at(saved).as_ptr().unwrap(), first_idx)
            .inspect_err(|_| vm.pop_roots(saved))?;
        (first_v, 1usize)
    };
    let r_acc = vm.push_root(init_acc);
    for step in start_step..len {
        let i = if right { len - 1 - step } else { step };
        let ta_val = vm.root_at(saved);
        let elem = get_elem_checked(vm, ta_val.as_ptr().unwrap(), i)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let ta_val = vm.root_at(saved);
        let acc = vm.root_at(r_acc);
        let cb_live = vm.root_at(r_cb);
        let next = vm
            .call_value(
                cb_live,
                Value::UNDEFINED,
                &[acc, elem, Value::from_f64(i as f64), ta_val],
            )
            .inspect_err(|_| vm.pop_roots(saved))?;
        vm.roots.handles[r_acc] = next;
    }
    let res = vm.root_at(r_acc);
    vm.pop_roots(saved);
    Ok(res)
}

pub const AB_OP_DETACHED: u32 = 1;
pub const AB_OP_RESIZABLE: u32 = 2;
pub const AB_OP_MAX_BYTE_LENGTH: u32 = 3;
pub const AB_OP_RESIZE: u32 = 4;
pub const AB_OP_TRANSFER: u32 = 5;
pub const AB_OP_TRANSFER_FIXED: u32 = 6;

/// Dispatch ES2024 `ArrayBuffer.prototype.{detached,resizable,maxByteLength,resize,transfer,transferToFixedLength}`.
pub fn builtin_array_buffer_proto_op(
    vm: &mut Vm,
    op: u32,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    use crate::typed_array::{
        alloc_array_buffer, alloc_resizable_array_buffer, array_buffer_max_byte_len,
        is_array_buffer_resizable, parse_ta_index,
    };
    use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, EPT_KIND_BUFFER, FLAG_HOST_ARENA};

    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("Method called on non-ArrayBuffer"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::ArrayBuffer) {
        return Err(vm.make_type_error("Method called on non-ArrayBuffer"));
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
    let detached = !vm.heap.ept.is_live(ab.ept_handle, EPT_KIND_BUFFER);
    match op {
        AB_OP_DETACHED => Ok(Value::from_bool(detached)),
        AB_OP_RESIZABLE => Ok(Value::from_bool(is_array_buffer_resizable(ab))),
        AB_OP_MAX_BYTE_LENGTH => Ok(Value::from_f64(array_buffer_max_byte_len(ab) as f64)),
        AB_OP_RESIZE => {
            if (ab.header.flags() & FLAG_HOST_ARENA) != 0 {
                return Err(vm.make_type_error("Cannot resize a host-arena ArrayBuffer"));
            }
            if !is_array_buffer_resizable(ab) {
                return Err(vm.make_type_error("ArrayBuffer is not resizable"));
            }
            let saved = vm.push_root(this_val);
            let new_len = parse_ta_index(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
                "Invalid ArrayBuffer resize length",
            )
            .inspect_err(|_| vm.pop_roots(saved))?;
            let p_live = vm.root_at(saved).as_ptr().unwrap();
            vm.pop_roots(saved);
            let ab_mut = unsafe { &mut *(vm.heap.ptr_to_raw(p_live) as *mut ArrayBufferCell) };
            let Some((ab_dp, ab_ept_len)) = vm.heap.ept.resolve(ab_mut.ept_handle, EPT_KIND_BUFFER)
            else {
                return Err(vm.make_type_error("Cannot resize a detached ArrayBuffer"));
            };
            let max_len = ab_mut.pad as usize;
            if new_len > max_len {
                return Err(vm.make_range_error("ArrayBuffer resize length exceeds maxByteLength"));
            }
            let old_len = (ab_mut.header.extra as usize).min(ab_ept_len);
            if new_len < old_len {
                unsafe {
                    core::ptr::write_bytes(ab_dp.add(new_len), 0, old_len - new_len);
                }
            }
            ab_mut.header.extra = new_len as u32;
            Ok(Value::UNDEFINED)
        }
        AB_OP_TRANSFER | AB_OP_TRANSFER_FIXED => {
            if (ab.header.flags() & FLAG_HOST_ARENA) != 0 {
                return Err(vm.make_type_error("Cannot transfer a host-arena ArrayBuffer"));
            }
            let preserve_resizable = op == AB_OP_TRANSFER;
            let saved = vm.push_root(this_val);
            let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
            let new_len_opt = if arg0.is_undefined() {
                None
            } else {
                Some(
                    parse_ta_index(vm, arg0, "Invalid ArrayBuffer transfer length")
                        .inspect_err(|_| vm.pop_roots(saved))?,
                )
            };
            let p_live = vm.root_at(saved).as_ptr().unwrap();
            let (is_det, old_len, was_resiz, old_max) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(p_live) as *const ArrayBufferCell);
                (
                    !vm.heap.ept.is_live(c.ept_handle, EPT_KIND_BUFFER),
                    c.header.extra as usize,
                    is_array_buffer_resizable(c),
                    c.pad as usize,
                )
            };
            if is_det {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Cannot transfer a detached ArrayBuffer"));
            }
            let new_len = new_len_opt.unwrap_or(old_len);
            let new_ab = if preserve_resizable && was_resiz {
                if new_len > old_max {
                    vm.pop_roots(saved);
                    return Err(vm.make_range_error("Transfer byte length exceeds maxByteLength"));
                }
                alloc_resizable_array_buffer(vm, new_len, old_max)
            } else {
                alloc_array_buffer(vm, new_len)
            }
            .map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let src_ptr = vm.root_at(saved).as_ptr().unwrap();
            vm.pop_roots(saved);
            let copy_len = old_len.min(new_len);
            if copy_len > 0 {
                unsafe {
                    let src_ab = &*(vm.heap.ptr_to_raw(src_ptr) as *const ArrayBufferCell);
                    let dst_ab = &*(vm.heap.ptr_to_raw(new_ab) as *const ArrayBufferCell);
                    if let (Some((sdp, slen)), Some((ddp, dlen))) = (
                        vm.heap.ept.resolve(src_ab.ept_handle, EPT_KIND_BUFFER),
                        vm.heap.ept.resolve(dst_ab.ept_handle, EPT_KIND_BUFFER),
                    ) && copy_len <= slen
                        && copy_len <= dlen
                    {
                        core::ptr::copy_nonoverlapping(sdp, ddp, copy_len);
                    }
                }
            }
            // @ref LLP 0016.004#24-product-path-flag_host_arena-buffer-safety-fix-cratesibex-vmsrctyped_arrayrs-hostrs — propagate detach errors
            if let Err(e) = vm.detach_array_buffer(Value::from_object(src_ptr)) {
                return Err(vm.make_type_error(&format!("Cannot transfer ArrayBuffer: {e}")));
            }
            Ok(Value::from_object(new_ab))
        }
        _ => Ok(Value::UNDEFINED),
    }
}
