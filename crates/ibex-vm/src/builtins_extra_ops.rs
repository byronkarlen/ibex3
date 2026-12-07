//! URI codecs, `eval` / `Function` constructors, `Array.from`, `Object.groupBy`, and `structuredClone`.

use super::*;

pub(super) fn make_uri_error(vm: &mut Vm, msg: &str) -> Value {
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_uri = vm.roots.atoms.intern("URIError");
    let ctor = get_prop_by_atom(vm, g, a_uri);
    let proto = if ctor.is_object() {
        let pv = get_prop_by_atom(vm, ctor, vm.wk.prototype);
        pv.as_ptr()
            .filter(|_| pv.is_object())
            .unwrap_or(vm.roots.intrinsics.error_proto)
    } else {
        vm.roots.intrinsics.error_proto
    };
    vm.make_error_with_proto(proto, "URIError", msg)
}

pub(super) fn percent_encode_utf16(units: &[u16], full_uri: bool) -> Result<String, String> {
    let mut out = String::with_capacity(units.len());
    let mut i = 0usize;
    while i < units.len() {
        let u = units[i];
        if u < 128 {
            let b = u as u8;
            let unescaped = b.is_ascii_alphanumeric()
                || matches!(b, b'-' | b'_' | b'.' | b'!' | b'~' | b'*' | b'\'' | b'(' | b')')
                || (full_uri
                    && matches!(
                        b,
                        b';' | b',' | b'/' | b'?' | b':' | b'@' | b'&' | b'=' | b'+' | b'$' | b'#'
                    ));
            if unescaped {
                out.push(b as char);
            } else {
                out.push_str(&format!("%{b:02X}"));
            }
            i += 1;
            continue;
        }
        let cp: u32 = if (0xDC00..=0xDFFF).contains(&u) {
            return Err("URI malformed".into());
        } else if (0xD800..=0xDBFF).contains(&u) {
            if i + 1 >= units.len() || !(0xDC00..=0xDFFF).contains(&units[i + 1]) {
                return Err("URI malformed".into());
            }
            let hi = u as u32;
            let lo = units[i + 1] as u32;
            i += 2;
            ((hi - 0xD800) << 10) + (lo - 0xDC00) + 0x10000
        } else {
            i += 1;
            u as u32
        };
        let ch = char::from_u32(cp).ok_or_else(|| "URI malformed".to_string())?;
        let mut buf = [0u8; 4];
        for &b in ch.encode_utf8(&mut buf).as_bytes() {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    Ok(out)
}

fn hex_u16(u: u16) -> Option<u8> {
    match u {
        0x30..=0x39 => Some((u - 0x30) as u8),
        0x41..=0x46 => Some((u - 0x41 + 10) as u8),
        0x61..=0x66 => Some((u - 0x61 + 10) as u8),
        _ => None,
    }
}

pub(super) fn percent_decode_utf16(units: &[u16], preserve_reserved: bool) -> Result<Vec<u16>, String> {
    let mut out = Vec::with_capacity(units.len());
    let mut i = 0usize;
    while i < units.len() {
        if units[i] != b'%' as u16 {
            out.push(units[i]);
            i += 1;
            continue;
        }
        if i + 2 >= units.len() {
            return Err("URI malformed".into());
        }
        let b0 = (hex_u16(units[i + 1]).ok_or("URI malformed")? << 4)
            | hex_u16(units[i + 2]).ok_or("URI malformed")?;
        if (b0 & 0x80) == 0 {
            if preserve_reserved
                && matches!(
                    b0,
                    b';' | b',' | b'/' | b'?' | b':' | b'@' | b'&' | b'=' | b'+' | b'$' | b'#'
                )
            {
                out.extend_from_slice(&units[i..i + 3]);
            } else {
                out.push(b0 as u16);
            }
            i += 3;
            continue;
        }
        let n = b0.leading_ones() as usize;
        if !(2..=4).contains(&n) || i + 3 * n > units.len() {
            return Err("URI malformed".into());
        }
        let mut octets = [0u8; 4];
        octets[0] = b0;
        for (k, slot) in octets.iter_mut().enumerate().take(n).skip(1) {
            let off = i + 3 * k;
            if units[off] != b'%' as u16 {
                return Err("URI malformed".into());
            }
            let bk = (hex_u16(units[off + 1]).ok_or("URI malformed")? << 4)
                | hex_u16(units[off + 2]).ok_or("URI malformed")?;
            if (bk & 0xC0) != 0x80 {
                return Err("URI malformed".into());
            }
            *slot = bk;
        }
        let s = core::str::from_utf8(&octets[..n]).map_err(|_| "URI malformed".to_string())?;
        for u in s.encode_utf16() {
            out.push(u);
        }
        i += 3 * n;
    }
    Ok(out)
}

pub(super) fn builtin_eval(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    if vm.locked_down && !vm.allow_eval {
        return Err(vm.make_type_error("eval() is disabled in capability-lockdown mode"));
    }
    let arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !arg.is_string() {
        return Ok(arg);
    }
    let src = vm.format_value(arg);
    if let Some(mut hook) = vm.eval_compiler.take() {
        let res = hook(vm, &src);
        vm.eval_compiler = Some(hook);
        res
    } else {
        Err(vm.make_type_error("eval() requires linking the optional 'eval' compiler feature"))
    }
}

/// Opt-in `Function(...params, body)` / `new Function(...)` gated on `--allow-eval` + `eval` compiler hook.
pub fn builtin_function_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    if !vm.allow_eval {
        return Err(vm.make_type_error("Function constructor is disabled in capability-safe mode"));
    }
    if vm.eval_compiler.is_none() {
        return Err(vm.make_type_error(
            "Function constructor requires linking the optional 'eval' compiler feature",
        ));
    }
    let saved = vm.roots.handles.len();
    for &a in args {
        vm.push_root(a);
    }
    let tmp_name = "__ibex_fn_ctor__";
    let src = if args.is_empty() {
        format!("globalThis.{tmp_name} = (function anonymous(\n) {{\n\n}});")
    } else {
        let mut params = String::new();
        for i in 0..(args.len() - 1) {
            if i > 0 {
                params.push(',');
            }
            match crate::coerce::to_string_val(vm, vm.root_at(saved + i)) {
                Ok(p) => params.push_str(&p),
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            }
        }
        let body = match crate::coerce::to_string_val(vm, vm.root_at(saved + args.len() - 1)) {
            Ok(b) => b,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        format!("globalThis.{tmp_name} = (function anonymous({params}\n) {{\n{body}\n}});")
    };
    vm.pop_roots(saved);

    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let tmp_atom = vm.roots.atoms.intern(tmp_name);
    let had_prev = crate::object::has_prop_by_atom(vm, g, tmp_atom);
    let prev_val = if had_prev {
        crate::object::get_prop_by_atom(vm, g, tmp_atom)
    } else {
        Value::UNDEFINED
    };
    let r_prev = vm.push_root(prev_val);

    let res = if let Some(mut hook) = vm.eval_compiler.take() {
        let r = hook(vm, &src);
        vm.eval_compiler = Some(hook);
        r
    } else {
        vm.pop_roots(r_prev);
        return Err(vm.make_type_error(
            "Function constructor requires linking the optional 'eval' compiler feature",
        ));
    };

    let g2 = Value::from_object(vm.roots.intrinsics.global_obj);
    let out = match res {
        Ok(v) if crate::proxy::is_callable(vm, v) => Ok(v),
        Ok(_) => Ok(crate::object::get_prop_by_atom(vm, g2, tmp_atom)),
        Err(e) => Err(e),
    };
    let is_ok = out.is_ok();
    let r_out = vm.push_root(match out {
        Ok(v) | Err(v) => v,
    });
    let g3 = Value::from_object(vm.roots.intrinsics.global_obj);
    if had_prev {
        let pv = vm.root_at(r_prev);
        let _ = crate::object::put_own_prop_unchecked(vm, g3.as_ptr().unwrap(), tmp_atom, pv);
    } else {
        crate::object::delete_prop_by_atom(vm, g3, tmp_atom);
    }
    let live_out = vm.root_at(r_out);
    vm.pop_roots(r_prev);
    if is_ok { Ok(live_out) } else { Err(live_out) }
}

/// ECMA-262 `Array.from(items, mapFn?, thisArg?)`: consults `[Symbol.iterator]` first
/// (using guarded fast paths only for unmodified intrinsics) and falls back to array-like `length`.
pub fn builtin_array_from(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let items = args.first().copied().unwrap_or(Value::UNDEFINED);
    if items.is_null() || items.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    let map_fn = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let this_arg = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let has_map = !map_fn.is_undefined();
    if has_map && !crate::proxy::is_callable(vm, map_fn) {
        return Err(vm.make_type_error("Array.from mapFn is not a function"));
    }

    let saved = vm.push_root(items);
    let map_root = vm.push_root(map_fn);
    let this_root = vm.push_root(this_arg);

    let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
    let iter_fn = match crate::object::get_prop_result(vm, vm.root_at(saved), a_iter, None) {
        Ok(f) => f,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };

    if !iter_fn.is_undefined() && !iter_fn.is_null() {
        let collected =
            match crate::collections::collect_iterable_with_method(vm, vm.root_at(saved), iter_fn) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
        let elem_base = vm.roots.handles.len();
        for &v in &collected {
            vm.push_root(v);
        }
        let arr = alloc_array(vm, collected.len().max(4), ElementsKind::PackedValues).map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("Out of memory")
        })?;
        let arr_root = vm.push_root(Value::from_object(arr));
        for i in 0..collected.len() {
            let mut v = vm.root_at(elem_base + i);
            if has_map {
                v = match vm.call_value(
                    vm.root_at(map_root),
                    vm.root_at(this_root),
                    &[v, Value::from_f64(i as f64)],
                ) {
                    Ok(m) => m,
                    Err(e) => {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
                };
            }
            if array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), v).is_err() {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        }
        let out = vm.root_at(arr_root);
        vm.pop_roots(saved);
        return Ok(out);
    }

    // Array-like fallback when `[Symbol.iterator]` is undefined or null.
    let len_val = match crate::object::get_prop_result(vm, vm.root_at(saved), vm.wk.length, None) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let len_num = match crate::coerce::to_number(vm, len_val) {
        Ok(n) => n,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let len = if len_num.is_nan() || len_num <= 0.0 {
        0usize
    } else {
        len_num.trunc().min(10_000_000.0) as usize
    };
    let arr = alloc_array(vm, len.clamp(4, 64), ElementsKind::PackedValues).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let arr_root = vm.push_root(Value::from_object(arr));
    for k in 0..len {
        let src = vm.root_at(saved);
        let mut kval = if src.is_object() {
            let ptr = src.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            match hdr.kind() {
                Some(CellKind::Array) => array_get(vm, ptr, k),
                Some(CellKind::TypedArray) => crate::object::typed_array_get(vm, ptr, k),
                _ => {
                    let atom = vm.roots.atoms.intern(&k.to_string());
                    match crate::object::get_prop_result(vm, src, atom, None) {
                        Ok(v) => v,
                        Err(e) => {
                            vm.pop_roots(saved);
                            return Err(e);
                        }
                    }
                }
            }
        } else if src.is_string() {
            let s = unsafe { heap_string_to_rust(&vm.heap, src.as_ptr().unwrap()) };
            if let Some(u) = s.encode_utf16().nth(k) {
                let ch = String::from_utf16_lossy(&[u]);
                match vm.alloc_str(&ch) {
                    Ok(p) => Value::from_string(p),
                    Err(_) => {
                        vm.pop_roots(saved);
                        return Err(vm.make_range_error("Out of memory"));
                    }
                }
            } else {
                Value::UNDEFINED
            }
        } else {
            Value::UNDEFINED
        };
        if has_map {
            kval = match vm.call_value(
                vm.root_at(map_root),
                vm.root_at(this_root),
                &[kval, Value::from_f64(k as f64)],
            ) {
                Ok(m) => m,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
        }
        if array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), kval).is_err() {
            vm.pop_roots(saved);
            return Err(vm.make_range_error("Out of memory"));
        }
    }
    let out = vm.root_at(arr_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// ES2024 `Object.groupBy(items, callbackFn)` -> null-prototype object grouping items by key.
pub(super) fn builtin_object_group_by(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let items_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let cb = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    if !crate::proxy::is_callable(vm, cb) {
        return Err(vm.make_type_error("Object.groupBy callback is not a function"));
    }
    let saved = vm.push_root(cb);
    let collected = collect_iterable(vm, items_arg).inspect_err(|_| vm.pop_roots(saved))?;
    let elem_base = vm.roots.handles.len();
    for &v in &collected {
        vm.push_root(v);
    }
    let out_obj = alloc_object_with_proto(vm, HeapPtr32::NULL, 8).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(out_obj));
    for i in 0..collected.len() {
        let item = vm.root_at(elem_base + i);
        let cb_live = vm.root_at(saved);
        let key_val = vm
            .call_value(cb_live, Value::UNDEFINED, &[item, Value::from_f64(i as f64)])
            .inspect_err(|_| vm.pop_roots(saved))?;
        let atom = if key_val.is_symbol() {
            prop_key_to_atom(vm, key_val)
        } else {
            let ks = crate::coerce::to_string_val(vm, key_val)
                .inspect_err(|_| vm.pop_roots(saved))?;
            vm.roots.atoms.intern(&ks)
        };
        let out_ptr = vm.root_at(r_out).as_ptr().unwrap();
        let shape_id = unsafe { (*(vm.heap.ptr_to_raw(out_ptr) as *const ObjectCell)).header.extra };
        let group_arr = if let Some(desc) = vm.shapes.lookup(shape_id, atom) {
            crate::object::read_own_slot(vm, out_ptr, desc.slot)
        } else {
            let new_arr = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let v_arr = Value::from_object(new_arr);
            let r_arr = vm.push_root(v_arr);
            let out_live = vm.root_at(r_out).as_ptr().unwrap();
            crate::object::put_own_prop_unchecked(vm, out_live, atom, v_arr).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let res_arr = vm.root_at(r_arr);
            vm.pop_roots(r_arr);
            res_arr
        };
        let item_live = vm.root_at(elem_base + i);
        array_push(vm, group_arr.as_ptr().unwrap(), item_live).map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("Out of memory")
        })?;
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

/// Deep structural clone supporting primitives, ArrayBuffer, TypedArrays, DataView, Date, RegExp,
/// Array, plain Objects, and circular references.
pub(super) fn structured_clone_val(
    vm: &mut Vm,
    val: Value,
    seen: &mut Vec<(usize, usize)>,
    depth: usize,
) -> Result<Value, Value> {
    if depth > 256 {
        return Err(vm.make_range_error("structuredClone: maximum nesting depth exceeded"));
    }
    if val.is_symbol() {
        return Err(vm.make_type_error("Symbol cannot be cloned"));
    }
    if !val.is_object() {
        return Ok(val);
    }
    if crate::proxy::is_callable(vm, val) {
        return Err(vm.make_type_error("Function cannot be cloned"));
    }
    let ptr = val.as_ptr().unwrap();
    for &(src_r, dst_r) in seen.iter() {
        if vm.root_at(src_r).as_ptr() == Some(ptr) {
            return Ok(vm.root_at(dst_r));
        }
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            #[cfg(feature = "shared-memory")]
            if (hdr.flags() & ibex_heap::FLAG_AB_SHARED) != 0 {
                let cloned = crate::typed_array_shared::structured_clone_shared_ab(vm, ptr)?;
                return Ok(Value::from_object(cloned));
            }
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayBufferCell) };
            let len = ab.header.extra as usize;
            let Some(bytes) = (unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, len)
                    .map(|s| s.to_vec())
            }) else {
                return Err(vm.make_type_error("Cannot clone detached ArrayBuffer"));
            };
            let new_ab = crate::typed_array::alloc_array_buffer(vm, len)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            if len > 0 {
                let dst_h = unsafe {
                    (*(vm.heap.ptr_to_raw(new_ab) as *const ibex_heap::ArrayBufferCell)).ept_handle
                };
                if let Some(dst) =
                    unsafe { vm.heap.ept.resolve_subslice_mut(dst_h, ibex_heap::EPT_KIND_BUFFER, 0, len) }
                {
                    dst.copy_from_slice(&bytes);
                }
            }
            Ok(Value::from_object(new_ab))
        }
        Some(CellKind::TypedArray) => {
            let Some(kind) = crate::typed_array::typed_array_kind_from_u16(hdr.aux()) else {
                return Err(vm.make_type_error("Cannot clone TypedArray"));
            };
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::TypedArrayCell) };
            if crate::typed_array::is_typed_array_detached(vm, ta) {
                return Err(vm.make_type_error("Cannot clone detached TypedArray"));
            }
            let elem_len = ta.header.extra as usize;
            let byte_off = ta.byte_offset as usize;
            let byte_len = ta.byte_len as usize;
            #[cfg(feature = "shared-memory")]
            if vm.heap.ept.is_shared_buffer(ta.ept_handle) {
                let src_ab = ta.buffer;
                let new_ab = crate::typed_array_shared::structured_clone_shared_ab(vm, src_ab)?;
                let new_ta = crate::typed_array::alloc_typed_array_view(vm, kind, new_ab, byte_off, elem_len)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                return Ok(Value::from_object(new_ta));
            }
            let Some(bytes) = (unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ta.ept_handle, ibex_heap::EPT_KIND_BUFFER, byte_off, byte_len)
                    .map(|s| s.to_vec())
            }) else {
                return Err(vm.make_type_error("Cannot clone detached TypedArray"));
            };
            let new_ta = crate::typed_array::alloc_typed_array(vm, kind, elem_len)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            if byte_len > 0 {
                let dst_h = unsafe {
                    (*(vm.heap.ptr_to_raw(new_ta) as *const ibex_heap::TypedArrayCell)).ept_handle
                };
                if let Some(dst) = unsafe {
                    vm.heap
                        .ept
                        .resolve_subslice_mut(dst_h, ibex_heap::EPT_KIND_BUFFER, 0, byte_len)
                } {
                    dst.copy_from_slice(&bytes);
                }
            }
            Ok(Value::from_object(new_ta))
        }
        Some(CellKind::RegExp) => {
            let re = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell) };
            let pat = unsafe { heap_string_to_rust(&vm.heap, re.source) };
            let fl = crate::regexp::flags_to_string(re.flags);
            crate::regexp_js::alloc_regexp(vm, &pat, &fl)
        }
        Some(CellKind::Array) => {
            let r_src = vm.push_root(val);
            let len = array_len(vm, ptr);
            let out = alloc_array(vm, len.max(4), ElementsKind::HoleyValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            array_set_length(vm, out, len as u32)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r_dst = vm.push_root(Value::from_object(out));
            seen.push((r_src, r_dst));
            for i in 0..len {
                let sp = vm.root_at(r_src).as_ptr().unwrap();
                if array_has(vm, sp, i) {
                    let v = array_get(vm, sp, i);
                    let cloned = structured_clone_val(vm, v, seen, depth + 1)?;
                    crate::array::array_set(vm, vm.root_at(r_dst).as_ptr().unwrap(), i, cloned)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                }
            }
            Ok(vm.root_at(r_dst))
        }
        Some(CellKind::Object) => {
            if let Some((ab_ptr, off, len)) = crate::dataview::try_dataview_parts(vm, val) {
                #[cfg(feature = "shared-memory")]
                if crate::typed_array_shared::is_ab_shared_atomic(vm, ab_ptr) {
                    let new_ab = crate::typed_array_shared::structured_clone_shared_ab(vm, ab_ptr)?;
                    let r_ab = vm.push_root(Value::from_object(new_ab));
                    let ab_live = vm.root_at(r_ab).as_ptr().unwrap();
                    let dv = crate::dataview::alloc_dataview(vm, ab_live, off, len).map_err(|_| {
                        vm.pop_roots(r_ab);
                        vm.make_range_error("Out of memory")
                    })?;
                    vm.pop_roots(r_ab);
                    return Ok(Value::from_object(dv));
                }
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ibex_heap::ArrayBufferCell) };
                let Some(bytes) = (unsafe {
                    vm.heap
                        .ept
                        .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, off, len)
                        .map(|s| s.to_vec())
                }) else {
                    return Err(vm.make_type_error("Cannot clone detached DataView"));
                };
                let new_ab = crate::typed_array::alloc_array_buffer(vm, len)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                if len > 0 {
                    let dst_h = unsafe {
                        (*(vm.heap.ptr_to_raw(new_ab) as *const ibex_heap::ArrayBufferCell)).ept_handle
                    };
                    if let Some(dst) = unsafe {
                        vm.heap
                            .ept
                            .resolve_subslice_mut(dst_h, ibex_heap::EPT_KIND_BUFFER, 0, len)
                    } {
                        dst.copy_from_slice(&bytes);
                    }
                }
                let r_ab = vm.push_root(Value::from_object(new_ab));
                let ab_live = vm.root_at(r_ab).as_ptr().unwrap();
                let dv = crate::dataview::alloc_dataview(vm, ab_live, 0, len)
                    .map_err(|_| {
                        vm.pop_roots(r_ab);
                        vm.make_range_error("Out of memory")
                    })?;
                vm.pop_roots(r_ab);
                return Ok(Value::from_object(dv));
            }
            let proto = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).proto };
            if proto == vm.roots.intrinsics.date_proto {
                let ms = crate::date::dispatch_date_and_locale(vm, BuiltinId::DateGetTime, val, &[])?;
                return crate::date::construct_date_obj(vm, &[ms]);
            }
            let r_src = vm.push_root(val);
            let op = vm.roots.intrinsics.object_proto;
            let dst = alloc_object_with_proto(vm, op, 8)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r_dst = vm.push_root(Value::from_object(dst));
            seen.push((r_src, r_dst));
            let src_live = vm.root_at(r_src).as_ptr().unwrap();
            let shape_id = unsafe { (*(vm.heap.ptr_to_raw(src_live) as *const ObjectCell)).header.extra };
            let keys: Vec<(u32, crate::shape::PropDesc)> = crate::descriptor::order_own_prop_keys(
                &vm.roots.atoms,
                vm.shapes.own_keys_in_order(shape_id),
            )
            .into_iter()
            .filter(|&(a, d)| {
                (d.attrs & crate::shape::PROP_ENUMERABLE) != 0
                    && !vm.roots.atoms.is_hidden_atom(a)
            })
            .collect();
            for (atom, desc) in keys {
                let sv = vm.root_at(r_src);
                let v = crate::descriptor::read_own_prop_value(vm, sv, sv.as_ptr().unwrap(), desc)?;
                let cloned = structured_clone_val(vm, v, seen, depth + 1)?;
                crate::object::put_own_prop_unchecked(
                    vm,
                    vm.root_at(r_dst).as_ptr().unwrap(),
                    atom,
                    cloned,
                )
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            Ok(vm.root_at(r_dst))
        }
        _ => Err(vm.make_type_error("Value cannot be cloned")),
    }
}
