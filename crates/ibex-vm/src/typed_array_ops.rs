//! `TypedArray.prototype` & `ArrayBuffer.prototype` operations (`subarray`, `slice`, `set`, `fill`, `toReversed`, `toSorted`, `from`, `of`).

use super::*;

/// `TypedArray.prototype.subarray(begin?, end?)` — returns a new view sharing the same buffer.
pub fn builtin_typed_array_subarray(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("TypedArray.prototype.subarray called on non-TypedArray"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error("TypedArray.prototype.subarray called on non-TypedArray"));
    }
    let Some(kind) = typed_array_kind_from_u16(hdr.aux()) else {
        return Err(vm.make_type_error("Invalid TypedArray kind"));
    };
    let (src_len, src_byte_offset, src_buf) = unsafe {
        let ta = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
        if is_typed_array_detached(vm, ta) {
            (0i64, 0usize, ta.buffer)
        } else {
            (
                typed_array_effective_len(vm, ta) as i64,
                ta.byte_offset as usize,
                ta.buffer,
            )
        }
    };
    let is_auto_len = (hdr.flags() & FLAG_TA_AUTO_LEN) != 0;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_buf = scope.root(Value::from_object(src_buf));
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let a0 = scope.get(h_a0);
    let begin = crate::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, src_len)?;
    let a1 = scope.get(h_a1);
    let end_is_undef = a1.is_undefined();
    let end = crate::typed_array_es2024::ta_relative_index(scope.vm(), a1, src_len, src_len)?;
    let new_len = (end - begin).max(0) as usize;
    let elem_size = typed_array_elem_size(kind);
    let new_byte_offset = src_byte_offset + (begin as usize) * elem_size;
    let tv = scope.get(h_this);
    let bv = scope.get(h_buf);
    if is_auto_len && end_is_undef {
        crate::typed_array_es2024::typed_array_species_create(
            scope.vm(),
            tv,
            kind,
            &[bv, Value::from_f64(new_byte_offset as f64)],
            None,
        )
    } else {
        crate::typed_array_es2024::typed_array_species_create(
            scope.vm(),
            tv,
            kind,
            &[
                bv,
                Value::from_f64(new_byte_offset as f64),
                Value::from_f64(new_len as f64),
            ],
            None,
        )
    }
}

/// `ArrayBuffer.prototype.slice(begin, end)` (ES2024 §25.1.5.3 with `SpeciesConstructor`).
pub fn builtin_array_buffer_slice(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(
            vm.make_type_error("ArrayBuffer.prototype.slice called on incompatible receiver")
        );
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::ArrayBuffer) || (hdr.flags() & FLAG_AB_SHARED) != 0 {
        return Err(
            vm.make_type_error("ArrayBuffer.prototype.slice called on incompatible receiver")
        );
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
    if !vm.heap.ept.is_live(ab.ept_handle, EPT_KIND_BUFFER) {
        return Err(vm.make_type_error("Cannot slice a detached ArrayBuffer"));
    }
    let len = hdr.extra as i64;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let a0 = scope.get(h_a0);
    let first = crate::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, len)?;
    let a1 = scope.get(h_a1);
    let final_idx = crate::typed_array_es2024::ta_relative_index(scope.vm(), a1, len, len)?;
    let new_len = (final_idx - first).max(0) as usize;
    let def_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.array_buffer_ctor);
    let tv = scope.get(h_this);
    let ctor = crate::regexp_es2024::species_constructor(scope.vm(), tv, def_ctor)?;
    let new_val = if ctor == def_ctor {
        let ab = alloc_array_buffer(scope.vm(), new_len)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        Value::from_object(ab)
    } else {
        crate::es2024_wave2::construct_value(scope.vm(), ctor, &[Value::from_f64(new_len as f64)])?
    };
    let h_new = scope.root(new_val);
    let Some(new_ptr) = new_val.as_ptr().filter(|_| new_val.is_object()) else {
        return Err(scope
            .vm()
            .make_type_error("Species constructor did not return an ArrayBuffer"));
    };
    let new_hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(new_ptr) as *const CellHeader) };
    if new_hdr.kind() != Some(CellKind::ArrayBuffer) {
        return Err(scope
            .vm()
            .make_type_error("Species constructor did not return an ArrayBuffer"));
    }
    if new_ptr == scope.get_ptr(h_this) {
        return Err(scope
            .vm()
            .make_type_error("Species constructor returned same ArrayBuffer"));
    }
    if (new_hdr.extra as usize) < new_len {
        return Err(scope
            .vm()
            .make_type_error("Species constructor returned ArrayBuffer too small"));
    }
    let src_ptr = scope.get_ptr(h_this);
    let src_ab = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(src_ptr) as *const ArrayBufferCell) };
    let dst_ab = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(new_ptr) as *const ArrayBufferCell) };
    let (Some((src_dp, src_blen)), Some((dst_dp, dst_blen))) = (
        scope.vm_ref().heap.ept.resolve_buffer_ro(src_ab.ept_handle),
        scope.vm_ref().heap.ept.resolve_buffer_rw(dst_ab.ept_handle),
    ) else {
        return Err(scope
            .vm()
            .make_type_error("Cannot slice a detached ArrayBuffer"));
    };
    if new_len > 0 && (first as usize).saturating_add(new_len) <= src_blen && new_len <= dst_blen {
        unsafe {
            core::ptr::copy(src_dp.add(first as usize), dst_dp, new_len);
        }
    }
    Ok(scope.get(h_new))
}

/// `TypedArray.prototype.set(source, offset = 0)` — supports TypedArrays (including overlapping
/// same-buffer views and cross-type conversions), ordinary Arrays, and array-like objects.
pub fn builtin_typed_array_set(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let Some(dst) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error("TypedArray.prototype.set called on non-TypedArray"));
    };
    let dst_hdr = unsafe { *(vm.heap.ptr_to_raw(dst) as *const CellHeader) };
    if dst_hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error("TypedArray.prototype.set called on non-TypedArray"));
    }
    let Some(dst_kind) = typed_array_kind_from_u16(dst_hdr.aux()) else {
        return Err(vm.make_type_error("Invalid TypedArray kind"));
    };
    let source = args.first().copied().unwrap_or(Value::UNDEFINED);
    let offset_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let saved_set = vm.push_root(this_val);
    let r_src = vm.push_root(source);
    let offset = if offset_arg.is_undefined() {
        0usize
    } else {
        let n =
            crate::coerce::to_number(vm, offset_arg).inspect_err(|_| vm.pop_roots(saved_set))?;
        if n.is_nan() || n == 0.0 || n.trunc() == 0.0 {
            0usize
        } else if !n.is_finite() || n < 0.0 || n.trunc() > (usize::MAX as f64) {
            vm.pop_roots(saved_set);
            return Err(vm.make_range_error("offset is out of bounds"));
        } else {
            n.trunc() as usize
        }
    };
    let dst = vm.root_at(saved_set).as_ptr().unwrap();
    let source = vm.root_at(r_src);
    vm.pop_roots(saved_set);
    if source.is_null() || source.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    let dst_len = unsafe {
        let ta = &*(vm.heap.ptr_to_raw(dst) as *const TypedArrayCell);
        typed_array_effective_len(vm, ta)
    };
    if source.is_object() {
        let src = source.as_ptr().unwrap();
        let src_hdr = unsafe { *(vm.heap.ptr_to_raw(src) as *const CellHeader) };
        match src_hdr.kind() {
            Some(CellKind::TypedArray) => {
                let src_kind =
                    typed_array_kind_from_u16(src_hdr.aux()).unwrap_or(TypedArrayKind::Uint8);
                if crate::typed_array_es2024::is_bigint_ta_kind(dst_kind)
                    != crate::typed_array_es2024::is_bigint_ta_kind(src_kind)
                {
                    return Err(vm.make_type_error(
                        "Cannot mix BigInt and other types, use explicit conversions",
                    ));
                }
                let src_len = unsafe {
                    let ta = &*(vm.heap.ptr_to_raw(src) as *const TypedArrayCell);
                    if is_typed_array_detached(vm, ta) {
                        return Err(vm.make_type_error(
                            "Cannot perform TypedArray.prototype.set on detached buffer",
                        ));
                    }
                    typed_array_effective_len(vm, ta)
                };
                if offset > dst_len || src_len > dst_len - offset {
                    return Err(vm.make_range_error("offset is out of bounds"));
                }
                if src_len == 0 {
                    return Ok(Value::UNDEFINED);
                }
                require_typed_array_writable(vm, dst)?;
                let (s_aux, s_buf, d_aux, d_buf) = unsafe {
                    let s = &*(vm.heap.ptr_to_raw(src) as *const TypedArrayCell);
                    let d = &*(vm.heap.ptr_to_raw(dst) as *const TypedArrayCell);
                    (s.header.aux(), s.buffer, d.header.aux(), d.buffer)
                };
                if s_aux == d_aux {
                    let elem_size = typed_array_elem_size(dst_kind);
                    let nbytes = src_len * elem_size;
                    let s_cell = unsafe { &*(vm.heap.ptr_to_raw(src) as *const TypedArrayCell) };
                    let d_cell = unsafe { &*(vm.heap.ptr_to_raw(dst) as *const TypedArrayCell) };
                    #[cfg(feature = "shared-memory")]
                    let handled_shared = crate::typed_array_shared::ta_shared_set_same_kind(
                        vm, s_cell, d_cell, offset * elem_size, nbytes,
                    );
                    #[cfg(not(feature = "shared-memory"))]
                    let handled_shared = false;
                    if !handled_shared
                        && let (Some(sp), Some(dp)) = (
                            ta_resolve_bytes_ro(vm, s_cell, 0, nbytes),
                            ta_resolve_bytes_rw(vm, d_cell, offset * elem_size, nbytes),
                        )
                    {
                        unsafe { core::ptr::copy(sp, dp, nbytes); }
                    }
                } else if crate::typed_array_es2024::is_bigint_ta_kind(dst_kind) {
                    let mut scope = vm.root_scope();
                    let h_d = scope.root(Value::from_object(dst));
                    let h_s = scope.root(Value::from_object(src));
                    let mut tmp = Vec::with_capacity(src_len);
                    for i in 0..src_len {
                        let sp = scope.get_ptr(h_s);
                        let v = typed_array_get_val(scope.vm(), sp, i)?;
                        tmp.push(scope.root(v));
                    }
                    for (i, hv) in tmp.into_iter().enumerate() {
                        let dp = scope.get_ptr(h_d);
                        let v = scope.get(hv);
                        typed_array_set_val(scope.vm(), dp, offset + i, v)?;
                    }
                } else if s_buf == d_buf {
                    let mut tmp = Vec::with_capacity(src_len);
                    for i in 0..src_len {
                        tmp.push(typed_array_get_f64(vm, src, i));
                    }
                    for (i, n) in tmp.into_iter().enumerate() {
                        typed_array_set_f64(vm, dst, offset + i, n);
                    }
                } else {
                    for i in 0..src_len {
                        let n = typed_array_get_f64(vm, src, i);
                        typed_array_set_f64(vm, dst, offset + i, n);
                    }
                }
                return Ok(Value::UNDEFINED);
            }
            Some(CellKind::Array) => {
                let src_len = array_len(vm, src);
                if offset > dst_len || src_len > dst_len - offset {
                    return Err(vm.make_range_error("offset is out of bounds"));
                }
                let mut scope = vm.root_scope();
                let h_d = scope.root(Value::from_object(dst));
                let h_s = scope.root(Value::from_object(src));
                for i in 0..src_len {
                    let sv = scope.get(h_s);
                    let v = crate::array_generic::elem_get(scope.vm(), sv, i as u64)?;
                    let dp = scope.get_ptr(h_d);
                    typed_array_set_val(scope.vm(), dp, offset + i, v)?;
                }
                return Ok(Value::UNDEFINED);
            }
            _ => {
                let mut scope = vm.root_scope();
                let h_d = scope.root(Value::from_object(dst));
                let h_s = scope.root(source);
                let sv = scope.get(h_s);
                let src_len = crate::array_generic::to_length(scope.vm(), sv)?;
                if (offset as u64) > (dst_len as u64) || src_len > (dst_len - offset) as u64 {
                    return Err(scope.vm().make_range_error("offset is out of bounds"));
                }
                for i in 0..(src_len as usize) {
                    let sv = scope.get(h_s);
                    let v = crate::array_generic::elem_get(scope.vm(), sv, i as u64)?;
                    let dp = scope.get_ptr(h_d);
                    typed_array_set_val(scope.vm(), dp, offset + i, v)?;
                }
                return Ok(Value::UNDEFINED);
            }
        }
    }
    if source.is_string() {
        let s = unsafe { heap_string_to_rust(&vm.heap, source.as_ptr().unwrap()) };
        let units: Vec<u16> = s.encode_utf16().collect();
        let src_len = units.len();
        if offset > dst_len || src_len > dst_len - offset {
            return Err(vm.make_range_error("offset is out of bounds"));
        }
        if src_len > 0 {
            require_typed_array_writable(vm, dst)?;
        }
        let mut scope = vm.root_scope();
        let h_d = scope.root(Value::from_object(dst));
        for (i, u) in units.into_iter().enumerate() {
            let ch = String::from_utf16_lossy(&[u]);
            let sp = scope.vm().alloc_str(&ch).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let dp = scope.get_ptr(h_d);
            typed_array_set_val(scope.vm(), dp, offset + i, Value::from_string(sp))?;
        }
        return Ok(Value::UNDEFINED);
    }
    if offset > dst_len {
        return Err(vm.make_range_error("offset is out of bounds"));
    }
    Ok(Value::UNDEFINED)
}

/// `TypedArray.prototype.fill(value, start?, end?)`.
pub fn builtin_typed_array_fill(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let (_, kind, ta_len) = require_typed_array(vm, this_val, "fill")?;
    let len = ta_len as i64;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_val = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_start = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let h_end = scope.root(args.get(2).copied().unwrap_or(Value::UNDEFINED));
    let raw_val = scope.get(h_val);
    let coerced_val = if crate::typed_array_es2024::is_bigint_ta_kind(kind) {
        let bits = to_bigint_u64(scope.vm(), raw_val)?;
        let bi = if kind == TypedArrayKind::BigInt64 {
            crate::bigint::BigIntVal::from_i64(bits as i64)
        } else {
            crate::bigint::BigIntVal::from_u64(bits)
        };
        crate::bigint::alloc_bigint(scope.vm(), &bi)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?
    } else {
        Value::from_f64(crate::coerce::to_number(scope.vm(), raw_val)?)
    };
    let h_cv = scope.root(coerced_val);
    let s_arg = scope.get(h_start);
    let start = crate::typed_array_es2024::ta_relative_index(scope.vm(), s_arg, 0, len)? as usize;
    let e_arg = scope.get(h_end);
    let end = crate::typed_array_es2024::ta_relative_index(scope.vm(), e_arg, len, len)? as usize;
    let ptr = scope.get_ptr(h_this);
    let ta_check = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if is_typed_array_detached(scope.vm_ref(), ta_check) {
        return Err(scope.vm().make_type_error(
            "Cannot perform TypedArray.prototype.fill on a detached ArrayBuffer",
        ));
    }
    if start < end {
        require_typed_array_writable(scope.vm(), ptr)?;
        if kind == TypedArrayKind::Uint8 {
            let b = to_int32(scope.get(h_cv).as_f64().unwrap_or(0.0)) as u8;
            let ta = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if let Some(dp) = ta_resolve_bytes_rw(scope.vm_ref(), ta, start, end - start) {
                unsafe { core::ptr::write_bytes(dp, b, end - start); }
            } else {
                #[cfg(feature = "shared-memory")]
                crate::typed_array_shared::ta_shared_fill_u8(scope.vm_ref(), ta, start, end - start, b);
            }
        } else {
            for i in start..end {
                let p = scope.get_ptr(h_this);
                let cv = scope.get(h_cv);
                typed_array_set_val(scope.vm(), p, i, cv)?;
            }
        }
    }
    Ok(scope.get(h_this))
}

pub(crate) fn require_typed_array(
    vm: &mut Vm,
    this_val: Value,
    method: &str,
) -> Result<(HeapPtr32, TypedArrayKind, usize), Value> {
    let Some(ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Err(vm.make_type_error(&format!(
            "TypedArray.prototype.{method} called on non-TypedArray"
        )));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::TypedArray) {
        return Err(vm.make_type_error(&format!(
            "TypedArray.prototype.{method} called on non-TypedArray"
        )));
    }
    let Some(kind) = typed_array_kind_from_u16(hdr.aux()) else {
        return Err(vm.make_type_error("Invalid TypedArray kind"));
    };
    let len = unsafe {
        let ta = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
        if is_typed_array_detached(vm, ta) {
            return Err(
                vm.make_type_error("Cannot perform TypedArray operation on a detached ArrayBuffer")
            );
        }
        typed_array_effective_len(vm, ta)
    };
    Ok((ptr, kind, len))
}

/// `TypedArray.prototype.slice(start?, end?)` — returns a newly allocated TypedArray copy.
pub fn builtin_typed_array_slice(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let (_, kind, len) = require_typed_array(vm, this_val, "slice")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_a0 = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_a1 = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let a0 = scope.get(h_a0);
    let begin = crate::typed_array_es2024::ta_relative_index(scope.vm(), a0, 0, len as i64)?;
    let a1 = scope.get(h_a1);
    let end = crate::typed_array_es2024::ta_relative_index(scope.vm(), a1, len as i64, len as i64)?;
    let count = (end - begin).max(0) as usize;
    let tv = scope.get(h_this);
    let out = crate::typed_array_es2024::typed_array_species_create(
        scope.vm(),
        tv,
        kind,
        &[Value::from_f64(count as f64)],
        Some(count),
    )?;
    let h_out = scope.root(out);
    if count > 0 {
        let src_ptr = scope.get_ptr(h_this);
        let ta_check =
            unsafe { &*(scope.vm_ref().heap.ptr_to_raw(src_ptr) as *const TypedArrayCell) };
        if is_typed_array_detached(scope.vm_ref(), ta_check) {
            return Err(scope.vm().make_type_error(
                "Cannot perform TypedArray.prototype.slice on a detached ArrayBuffer",
            ));
        }
        for i in 0..count {
            let sp = scope.get_ptr(h_this);
            let v = typed_array_get_val(scope.vm(), sp, begin as usize + i)?;
            let dp = scope.get_ptr(h_out);
            typed_array_set_val(scope.vm(), dp, i, v)?;
        }
    }
    Ok(scope.get(h_out))
}

/// `TypedArray.prototype.toReversed()` — ES2023 non-mutating reversed TypedArray copy.
pub fn builtin_typed_array_to_reversed(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let (_ptr, kind, len) = require_typed_array(vm, this_val, "toReversed")?;
    let saved = vm.push_root(this_val);
    let out = alloc_typed_array(vm, kind, len).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(out));
    let src_live = vm.root_at(saved).as_ptr().unwrap();
    let dst_live = vm.root_at(r_out).as_ptr().unwrap();
    for i in 0..len {
        let v = typed_array_get_f64(vm, src_live, len - 1 - i);
        typed_array_set_f64(vm, dst_live, i, v);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

pub use crate::typed_array_es2024::builtin_typed_array_with;

/// `TypedArray.prototype.toSorted(compareFn?)` — ES2023 non-mutating numeric or comparator sort.
pub fn builtin_typed_array_to_sorted(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let cmp_fn = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !cmp_fn.is_undefined() && !crate::proxy::is_callable(vm, cmp_fn) {
        return Err(
            vm.make_type_error("The comparison function must be either a function or undefined")
        );
    }
    let (_ptr, kind, len) = require_typed_array(vm, this_val, "toSorted")?;
    if matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64) {
        let mut scope = vm.root_scope();
        let h_src = scope.root(this_val);
        let h_cmp = scope.root(cmp_fn);
        let out = alloc_typed_array(scope.vm(), kind, len)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let src_live = scope.get(h_src);
        let cmp_live = scope.get(h_cmp);
        return crate::typed_array_methods::sort_bigint_typed_array(
            scope.vm(),
            src_live,
            Value::from_object(out),
            kind,
            len,
            cmp_live,
        );
    }
    let saved = vm.push_root(this_val);
    let r_cmp = vm.push_root(cmp_fn);
    let src_live = vm.root_at(saved).as_ptr().unwrap();
    let mut vals: Vec<f64> = (0..len)
        .map(|i| typed_array_get_f64(vm, src_live, i))
        .collect();
    if cmp_fn.is_undefined() {
        // ECMA-262 CompareTypedArrayElements: -0 < +0, NaN sorts last.
        vals.sort_by(|a, b| {
            if a.is_nan() && b.is_nan() {
                core::cmp::Ordering::Equal
            } else if a.is_nan() {
                core::cmp::Ordering::Greater
            } else if b.is_nan() {
                core::cmp::Ordering::Less
            } else if *a == 0.0 && *b == 0.0 {
                a.is_sign_positive().cmp(&b.is_sign_positive())
            } else {
                a.partial_cmp(b).unwrap_or(core::cmp::Ordering::Equal)
            }
        });
    } else {
        for i in 1..vals.len() {
            let mut j = i;
            while j > 0 {
                let cb = vm.root_at(r_cmp);
                let r = vm
                    .call_value(
                        cb,
                        Value::UNDEFINED,
                        &[Value::from_f64(vals[j - 1]), Value::from_f64(vals[j])],
                    )
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let cn = crate::coerce::to_number(vm, r).inspect_err(|_| vm.pop_roots(saved))?;
                if cn > 0.0 {
                    vals.swap(j - 1, j);
                    j -= 1;
                } else {
                    break;
                }
            }
        }
    }
    let out = alloc_typed_array(vm, kind, len).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(out));
    let dst_live = vm.root_at(r_out).as_ptr().unwrap();
    for (i, v) in vals.into_iter().enumerate() {
        typed_array_set_f64(vm, dst_live, i, v);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

/// `TypedArray.from(source, mapFn?, thisArg?)`.
pub fn builtin_typed_array_from(
    vm: &mut Vm,
    kind: TypedArrayKind,
    args: &[Value],
) -> Result<Value, Value> {
    let src = args.first().copied().unwrap_or(Value::UNDEFINED);
    let map_fn = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let this_arg = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    if !map_fn.is_undefined() && !crate::proxy::is_callable(vm, map_fn) {
        return Err(vm.make_type_error("TypedArray.from mapFn is not a function"));
    }
    let saved = vm.push_root(src);
    let r_map = vm.push_root(map_fn);
    let r_this = vm.push_root(this_arg);
    let items: Vec<Value> = if src.is_object() {
        let ptr = src.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array) => {
                let n = array_len(vm, ptr);
                let mut v = Vec::with_capacity(n);
                for i in 0..n {
                    v.push(array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i));
                }
                v
            }
            Some(CellKind::TypedArray) => {
                let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
                let n = typed_array_effective_len(vm, ta);
                let mut v = Vec::with_capacity(n);
                for i in 0..n {
                    v.push(typed_array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i));
                }
                v
            }
            _ => {
                let len_v = get_prop_result(vm, vm.root_at(saved), vm.wk.length, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let n = to_length_usize(value_to_number(vm, len_v));
                let mut v = Vec::with_capacity(n);
                for i in 0..n {
                    let atom = vm.roots.atoms.intern(&i.to_string());
                    let elem = get_prop_result(vm, vm.root_at(saved), atom, None)
                        .inspect_err(|_| vm.pop_roots(saved))?;
                    v.push(elem);
                }
                v
            }
        }
    } else if src.is_string() {
        let s = unsafe { heap_string_to_rust(&vm.heap, src.as_ptr().unwrap()) };
        let mut v = Vec::new();
        for ch in s.chars() {
            let cs = vm.alloc_str(&ch.to_string()).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            v.push(Value::from_string(cs));
        }
        v
    } else {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    };
    let n = items.len();
    let item_base = vm.roots.handles.len();
    for &v in &items {
        vm.push_root(v);
    }
    let ta = alloc_typed_array(vm, kind, n).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(ta));
    for i in 0..n {
        let mut val = vm.root_at(item_base + i);
        let mf = vm.root_at(r_map);
        if !mf.is_undefined() {
            let th = vm.root_at(r_this);
            val = vm
                .call_value(mf, th, &[val, Value::from_f64(i as f64)])
                .inspect_err(|_| vm.pop_roots(saved))?;
        }
        let num = crate::coerce::to_number(vm, val).inspect_err(|_| vm.pop_roots(saved))?;
        typed_array_set_f64(vm, vm.root_at(r_out).as_ptr().unwrap(), i, num);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

/// `TypedArray.of(...items)`.
pub fn builtin_typed_array_of(
    vm: &mut Vm,
    kind: TypedArrayKind,
    args: &[Value],
) -> Result<Value, Value> {
    let saved = vm.roots.handles.len();
    for &v in args {
        vm.push_root(v);
    }
    let ta = alloc_typed_array(vm, kind, args.len()).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(ta));
    for i in 0..args.len() {
        let num = crate::coerce::to_number(vm, vm.root_at(saved + i))
            .inspect_err(|_| vm.pop_roots(saved))?;
        typed_array_set_f64(vm, vm.root_at(r_out).as_ptr().unwrap(), i, num);
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

