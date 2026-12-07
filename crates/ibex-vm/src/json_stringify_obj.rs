//! Object, array, and general replacer/pretty-print traversal for `JSON.stringify`.

use super::*;

/// Returns `true` iff every prototype on `arr_ptr`'s prototype chain is an ordinary (non-boxed-string)
/// `CellKind::Object`, meaning an index absent from `atoms.by_name` cannot exist on any prototype.
#[inline]
fn array_proto_chain_is_ordinary(vm: &Vm, arr_ptr: HeapPtr32) -> bool {
    let mut cur = unsafe { (*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell)).proto };
    for _ in 0..32 {
        if cur.is_null() {
            return true;
        }
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Object)
            || crate::es2024_ops::boxed_string_indices(vm, Value::from_object(cur)).is_some()
        {
            return false;
        }
        cur = unsafe { (*(raw as *const ObjectCell)).proto };
    }
    false
}

#[inline]
fn read_array_elem_for_json(
    vm: &mut Vm,
    cur_arr_val: Value,
    cur_arr: HeapPtr32,
    cur_has_props: bool,
    idx: usize,
) -> Result<Value, Value> {
    if !cur_has_props
        && let Some(v) = read_own_dense_elem(vm, cur_arr, idx)
    {
        return Ok(v);
    }
    let idx_str = idx.to_string();
    if !cur_has_props && array_proto_chain_is_ordinary(vm, cur_arr) {
        let Some(&a_i) = vm.roots.atoms.by_name.get(idx_str.as_str()) else {
            return Ok(Value::UNDEFINED);
        };
        return crate::object::get_prop_result(vm, cur_arr_val, a_i, None);
    }
    let a_i = vm
        .try_intern_atom(&idx_str)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    crate::object::get_prop_result(vm, cur_arr_val, a_i, None)
}

pub(super) fn stringify_object_fast(
    vm: &mut Vm,
    val: Value,
    out: &mut Vec<u8>,
    ctx: &mut FastStringifyCtx,
) -> Result<bool, Value> {
    if ctx.visiting.len() > 512 {
        return Err(vm.make_range_error("JSON.stringify: maximum nesting depth exceeded"));
    }
    if let Some(prim) = crate::es2024_ops::unbox_primitive(vm, val) {
        if prim.is_number() {
            let n = crate::coerce::to_number(vm, val)?;
            write_number_fast(out, n);
            return Ok(true);
        }
        if prim.is_string() {
            let s = crate::coerce::to_string_val(vm, val)?;
            if !crate::simd::is_ascii_simd(s.as_bytes()) {
                ctx.all_ascii = false;
            }
            write_escaped_ascii(out, s.as_bytes());
            return Ok(true);
        }
        if let Some(b) = prim.as_bool() {
            out.extend_from_slice(if b { b"true" } else { b"false" });
            return Ok(true);
        }
        if prim.is_bigint() {
            return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
        }
    }

    let ptr = val.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Array) => {
            if ctx
                .visiting
                .iter()
                .any(|&r| vm.root_at(r).as_ptr() == Some(ptr))
            {
                return Err(vm.make_type_error("Converting circular structure to JSON"));
            }
            let mut scope = vm.root_scope();
            let h_arr = scope.root(val);
            ctx.visiting.push(h_arr.index());
            let res: Result<bool, Value> = (|| {
                out.push(b'[');
                let len = hdr.extra as usize;
                let ek = (hdr.meta >> 16) as u16;
                let (has_props, storage) = unsafe {
                    let ac = &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ArrayCell);
                    (!ac.props.is_null(), ac.storage)
                };
                let fast_double = if ek == 0 && !has_props && !storage.is_null() {
                    let base = scope.vm_ref().heap.cage_base();
                    let da_len = unsafe {
                        (*(base.add(storage.raw() as usize) as *const DoubleArrayCell)).len as usize
                    };
                    da_len >= len
                } else {
                    false
                };
                if fast_double {
                    let base = scope.vm_ref().heap.cage_base();
                    let data_ptr = unsafe { base.add(storage.raw() as usize + 16) as *const f64 };
                    for i in 0..len {
                        if i > 0 {
                            out.push(b',');
                        }
                        write_number_fast(out, unsafe { *data_ptr.add(i) });
                    }
                } else {
                    for i in 0..len {
                        if i > 0 {
                            out.push(b',');
                        }
                        let cur_arr_val = scope.get_local(h_arr).value();
                        let cur_arr = cur_arr_val.as_ptr().unwrap();
                        let cur_has_props = !unsafe {
                            (*(scope.vm_ref().heap.ptr_to_raw(cur_arr) as *const ArrayCell)).props
                        }
                        .is_null();
                        let elem = read_array_elem_for_json(
                            scope.vm(),
                            cur_arr_val,
                            cur_arr,
                            cur_has_props,
                            i,
                        )?;
                        // Inline primitive elements without recursion
                        if let Some(n) = elem.as_f64() {
                            write_number_fast(out, n);
                            continue;
                        }
                        if elem.is_string() {
                            write_string_fast(
                                scope.vm_ref(),
                                elem.as_ptr().unwrap(),
                                out,
                                &mut ctx.all_ascii,
                            );
                            continue;
                        }
                        if let Some(b) = elem.as_bool() {
                            out.extend_from_slice(if b { b"true" } else { b"false" });
                            continue;
                        }
                        if elem.is_null()
                            || elem.is_undefined()
                            || elem.is_symbol()
                            || elem.is_host_cap()
                        {
                            out.extend_from_slice(b"null");
                            continue;
                        }
                        if !stringify_val_fast(scope.vm(), elem, KeyArg::Index(i), out, ctx)? {
                            out.extend_from_slice(b"null");
                        }
                    }
                }
                out.push(b']');
                Ok(true)
            })();
            ctx.visiting.pop();
            res
        }
        Some(CellKind::Object) => {
            if ctx
                .visiting
                .iter()
                .any(|&r| vm.root_at(r).as_ptr() == Some(ptr))
            {
                return Err(vm.make_type_error("Converting circular structure to JSON"));
            }
            let mut scope = vm.root_scope();
            let h_obj = scope.root(val);
            ctx.visiting.push(h_obj.index());
            let res: Result<bool, Value> = (|| {
                out.push(b'{');
                let shape_id = hdr.extra;
                let cached = ctx.get_or_build_shape(scope.vm_ref(), shape_id);
                match cached {
                    CachedShape::Ready {
                        start,
                        count,
                        all_ascii_keys,
                        ..
                    } => {
                        if !all_ascii_keys {
                            ctx.all_ascii = false;
                        }
                        let start = start as usize;
                        let count = count as usize;
                        let mut first = true;
                        for i in 0..count {
                            let prop = ctx.entries[start + i];
                            let cur_v = scope.get_local(h_obj).value();
                            let cur_p = cur_v.as_ptr().unwrap();
                            let live_shape = unsafe {
                                (*(scope.vm_ref().heap.ptr_to_raw(cur_p) as *const CellHeader))
                                    .extra
                            };
                            let v = if live_shape == shape_id {
                                read_data_slot_direct(scope.vm_ref(), cur_p, prop.slot)
                            } else {
                                crate::object::get_prop_result(scope.vm(), cur_v, prop.atom, None)?
                            };
                            if v.is_undefined() || v.is_symbol() || v.is_host_cap() {
                                continue;
                            }
                            // Inline primitive fast path (zero recursion, zero key slice clone)
                            if let Some(n) = v.as_f64() {
                                if !first {
                                    out.push(b',');
                                }
                                let ps = prop.prefix_off;
                                out.extend_from_slice(&ctx.key_bytes[ps..ps + prop.prefix_len]);
                                write_number_fast(out, n);
                                first = false;
                                continue;
                            }
                            if v.is_string() {
                                if !first {
                                    out.push(b',');
                                }
                                let ps = prop.prefix_off;
                                out.extend_from_slice(&ctx.key_bytes[ps..ps + prop.prefix_len]);
                                write_string_fast(
                                    scope.vm_ref(),
                                    v.as_ptr().unwrap(),
                                    out,
                                    &mut ctx.all_ascii,
                                );
                                first = false;
                                continue;
                            }
                            if let Some(b) = v.as_bool() {
                                if !first {
                                    out.push(b',');
                                }
                                let ps = prop.prefix_off;
                                out.extend_from_slice(&ctx.key_bytes[ps..ps + prop.prefix_len]);
                                out.extend_from_slice(if b { b"true" } else { b"false" });
                                first = false;
                                continue;
                            }
                            if v.is_null() {
                                if !first {
                                    out.push(b',');
                                }
                                let ps = prop.prefix_off;
                                out.extend_from_slice(&ctx.key_bytes[ps..ps + prop.prefix_len]);
                                out.extend_from_slice(b"null");
                                first = false;
                                continue;
                            }
                            // Write borrowed prefix directly into `out` before recursing (callables may have custom `toJSON`)!
                            let prefix_len = out.len();
                            if !first {
                                out.push(b',');
                            }
                            let ps = prop.prefix_off;
                            let pl = prop.prefix_len;
                            out.extend_from_slice(&ctx.key_bytes[ps..ps + pl]);
                            let wrote = stringify_val_fast(scope.vm(), v, KeyArg::Atom(prop.atom), out, ctx)?;
                            if wrote {
                                first = false;
                            } else {
                                out.truncate(prefix_len);
                            }
                        }
                    }
                    CachedShape::Uncacheable | CachedShape::Unknown => {
                        // Dictionary or accessor-bearing shape: preserve snapshot key order,
                        // read live values via descriptor/accessor dispatch (never stale!).
                        let mut keys: VmScratch<(u32, crate::shape::PropDesc)> = VmScratch::new();
                        let loop_res: Result<(), Value> = (|| {
                            let ordered = crate::descriptor::order_own_prop_keys(
                                &scope.vm_ref().roots.atoms,
                                scope.vm_ref().shapes.own_keys_in_order(shape_id),
                            );
                            for (a, d) in ordered {
                                if (d.attrs & PROP_ENUMERABLE) != 0
                                    && !scope.vm_ref().roots.atoms.is_hidden_atom(a)
                                {
                                    keys.try_push(&mut scope.vm().heap, (a, d))
                                        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                                }
                            }
                            let mut first = true;
                            for &(atom, desc) in keys.as_slice() {
                                let cur_v = scope.get_local(h_obj).value();
                                let cur_p = cur_v.as_ptr().unwrap();
                                let live_shape = unsafe {
                                    (*(scope.vm_ref().heap.ptr_to_raw(cur_p) as *const CellHeader))
                                        .extra
                                };
                                let v = if live_shape == shape_id
                                    && (scope.vm_ref().shapes.shapes[shape_id as usize].flags
                                        & SHAPE_FLAG_DICT)
                                        == 0
                                {
                                    crate::descriptor::read_own_prop_value(
                                        scope.vm(),
                                        cur_v,
                                        cur_p,
                                        desc,
                                    )?
                                } else {
                                    crate::object::get_prop_result(scope.vm(), cur_v, atom, None)?
                                };
                                if v.is_undefined() || v.is_symbol() || v.is_host_cap() {
                                    continue;
                                }
                                let prefix_len = out.len();
                                if !first {
                                    out.push(b',');
                                }
                                write_escaped_atom(scope.vm_ref(), atom, out, &mut ctx.all_ascii);
                                out.push(b':');
                                if stringify_val_fast(scope.vm(), v, KeyArg::Atom(atom), out, ctx)? {
                                    first = false;
                                } else {
                                    out.truncate(prefix_len);
                                }
                            }
                            Ok(())
                        })();
                        keys.release(&mut scope.vm().heap);
                        loop_res?;
                    }
                }
                out.push(b'}');
                Ok(true)
            })();
            ctx.visiting.pop();
            res
        }
        Some(CellKind::Closure | CellKind::NativeFn) => Ok(false),
        Some(CellKind::Proxy) => {
            if crate::proxy::is_callable(vm, val) {
                return Ok(false);
            }
            if ctx
                .visiting
                .iter()
                .any(|&r| vm.root_at(r).as_ptr() == Some(ptr))
            {
                return Err(vm.make_type_error("Converting circular structure to JSON"));
            }
            let mut scope = vm.root_scope();
            let h_p = scope.root(val);
            let p_live = scope.get_local(h_p).value();
            let is_arr = crate::es2024_wave2::is_array_es2024(scope.vm(), p_live)?;
            ctx.visiting.push(h_p.index());
            let res: Result<bool, Value> = (|| {
                if is_arr {
                    let p_v = scope.get_local(h_p).value();
                    let len = crate::array_generic::to_length(scope.vm(), p_v)?;
                    out.push(b'[');
                    for i in 0..len {
                        if i > 0 {
                            out.push(b',');
                        }
                        let a_i = scope
                            .vm()
                            .try_intern_atom(&i.to_string())
                            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                        let p_v = scope.get_local(h_p).value();
                        let elem = crate::object::get_prop_result(scope.vm(), p_v, a_i, None)?;
                        if !stringify_val_fast(scope.vm(), elem, KeyArg::Index(i as usize), out, ctx)?
                        {
                            out.extend_from_slice(b"null");
                        }
                    }
                    out.push(b']');
                    Ok(true)
                } else {
                    let p_v = scope.get_local(h_p).value();
                    let ka = crate::es2024_ops::builtin_object_keys_proxy(scope.vm(), p_v, 0)?;
                    let h_keys = scope.root(ka);
                    let klen = crate::array::array_len(scope.vm_ref(), scope.get_ptr(h_keys));
                    out.push(b'{');
                    let mut first = true;
                    for i in 0..klen {
                        let kv =
                            crate::array::array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
                        if !kv.is_string() {
                            continue;
                        }
                        let atom = {
                            let vm_m = scope.vm();
                            unsafe { vm_m.roots.atoms.intern_heap_string(&vm_m.heap, kv.as_ptr().unwrap()) }
                        };
                        let p_v = scope.get_local(h_p).value();
                        let v = crate::object::get_prop_result(scope.vm(), p_v, atom, None)?;
                        let prefix_len = out.len();
                        if !first {
                            out.push(b',');
                        }
                        write_escaped_atom(scope.vm_ref(), atom, out, &mut ctx.all_ascii);
                        out.push(b':');
                        if stringify_val_fast(scope.vm(), v, KeyArg::Atom(atom), out, ctx)? {
                            first = false;
                        } else {
                            out.truncate(prefix_len);
                        }
                    }
                    out.push(b'}');
                    Ok(true)
                }
            })();
            ctx.visiting.pop();
            res
        }
        _ => {
            out.extend_from_slice(b"{}");
            Ok(true)
        }
    }
}

#[inline(always)]
fn read_own_dense_elem(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> Option<Value> {
    let base = vm.heap.cage_base();
    let arr = unsafe { &*(base.add(arr_ptr.raw() as usize) as *const ArrayCell) };
    if idx >= arr.header.extra as usize || arr.storage.is_null() {
        return None;
    }
    let ek = (arr.header.meta >> 16) as u16;
    let st_raw = unsafe { base.add(arr.storage.raw() as usize) };
    if ek == 0 {
        let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
        if idx < da.len as usize {
            return Some(Value::from_f64(unsafe {
                *(st_raw.add(16 + idx * 8) as *const f64)
            }));
        }
    } else if ek == 1 || ek == 2 {
        let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
        if idx < sva.len as usize {
            let sv = unsafe { *(st_raw.add(16 + idx * 4) as *const SmallValue) };
            if sv != SmallValue::EMPTY {
                return Some(vm.unpack_small_value(sv));
            }
        }
    }
    None
}

pub(super) fn stringify_prop_general(
    vm: &mut Vm,
    r_holder: usize,
    key: KeyArg<'_>,
    raw_val: Value,
    ctx: &mut PrettyCtx<'_>,
    out: &mut Vec<u8>,
) -> Result<bool, Value> {
    if ctx.visiting_roots.len() > 512 {
        return Err(vm.make_range_error("JSON.stringify: maximum nesting depth exceeded"));
    }
    let mut val = apply_to_json(vm, raw_val, key, ctx.a_to_json)?;
    if let JsonReplacer::Fn(r_rep) = *ctx.rep {
        let mut scope = vm.root_scope();
        let h_val = scope.root(val);
        let key_s = match key {
            KeyArg::Str(s) => scope.vm().alloc_str(s),
            KeyArg::Atom(a) => scope.vm().get_atom_str_cell(a),
            KeyArg::Index(i) => {
                let mut tmp = Vec::with_capacity(20);
                write_i64(&mut tmp, i as i64);
                scope.vm().alloc_ascii_fast(&tmp)
            }
        }
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
        let rep_fn = scope.vm_ref().root_at(r_rep);
        let holder_live = scope.vm_ref().root_at(r_holder);
        let val_live = scope.get_local(h_val).value();
        val = scope
            .vm()
            .call_value(rep_fn, holder_live, &[Value::from_string(key_s), val_live])?;
    }
    if let Some(n) = val.as_f64() {
        write_number_fast(out, n);
        return Ok(true);
    }
    if val.is_null() {
        out.extend_from_slice(b"null");
        return Ok(true);
    }
    if let Some(b) = val.as_bool() {
        out.extend_from_slice(if b { b"true" } else { b"false" });
        return Ok(true);
    }
    if val.is_string() {
        let ptr = val.as_ptr().unwrap();
        let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, ptr) };
        if !is_tb {
            if crate::simd::is_ascii_simd(raw) {
                write_escaped_ascii(out, raw);
            } else {
                write_escaped_latin1(out, raw);
            }
        } else {
            write_escaped_utf16(out, raw);
        }
        return Ok(true);
    }
    if val.is_bigint() {
        return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
    }
    if !val.is_object() || crate::proxy::is_callable(vm, val) {
        return Ok(false);
    }
    if let Some(prim) = crate::es2024_ops::unbox_primitive(vm, val) {
        if prim.is_number() {
            let n = crate::coerce::to_number(vm, val)?;
            write_number_fast(out, n);
            return Ok(true);
        }
        if prim.is_string() {
            let p = crate::coerce::to_primitive(vm, val, crate::coerce::PrimHint::String)?;
            if p.is_string() {
                let (raw, is_tb, _, _) = unsafe { string_parts(&vm.heap, p.as_ptr().unwrap()) };
                if !is_tb {
                    if crate::simd::is_ascii_simd(raw) { write_escaped_ascii(out, raw); } else { write_escaped_latin1(out, raw); }
                } else {
                    write_escaped_utf16(out, raw);
                }
            } else {
                let s = crate::coerce::to_string_val(vm, p)?;
                write_escaped_ascii(out, s.as_bytes());
            }
            return Ok(true);
        }
        if let Some(b) = prim.as_bool() {
            out.extend_from_slice(if b { b"true" } else { b"false" });
            return Ok(true);
        }
        if prim.is_bigint() {
            return Err(vm.make_type_error("Do not know how to serialize a BigInt"));
        }
    }
    let ptr = val.as_ptr().unwrap();
    for &vr in &ctx.visiting_roots {
        if vm.root_at(vr).as_ptr() == Some(ptr) {
            return Err(vm.make_type_error("Converting circular structure to JSON"));
        }
    }
    let mut scope = vm.root_scope();
    let h_cur = scope.root(val);
    let cur_v = scope.get_local(h_cur).value();
    let is_arr = crate::es2024_wave2::is_array_es2024(scope.vm(), cur_v)?;
    let r_cur = h_cur.index();
    ctx.visiting_roots.push(r_cur);
    let stepback = ctx.indent.clone();
    if !ctx.gap.is_empty() {
        ctx.indent.push_str(&ctx.gap);
    }
    let mut keys: VmScratch<u32> = VmScratch::new();
    let res: Result<bool, Value> = (|| {
        if is_arr {
            let cur_live = scope.get_local(h_cur).value();
            let len = crate::array_generic::to_length(scope.vm(), cur_live)?;
            if len == 0 {
                out.extend_from_slice(b"[]");
                Ok(true)
            } else {
                out.push(b'[');
                for i in 0..len {
                    if i > 0 {
                        out.push(b',');
                    }
                    if !ctx.gap.is_empty() {
                        out.push(b'\n');
                        out.extend_from_slice(ctx.indent.as_bytes());
                    }
                    let k_str = i.to_string();
                    let cur_live = scope.get_local(h_cur).value();
                    let elem = if cur_live.is_object()
                        && let Some(ptr) = cur_live.as_ptr()
                        && unsafe {
                            (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader)).kind()
                        } == Some(CellKind::Array)
                    {
                        let has_props = !unsafe {
                            (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ArrayCell)).props
                        }
                        .is_null();
                        read_array_elem_for_json(scope.vm(), cur_live, ptr, has_props, i as usize)?
                    } else {
                        let a_i = scope
                            .vm()
                            .try_intern_atom(&k_str)
                            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                        crate::object::get_prop_result(scope.vm(), cur_live, a_i, None)?
                    };
                    if !stringify_prop_general(scope.vm(), r_cur, KeyArg::Str(&k_str), elem, ctx, out)? {
                        out.extend_from_slice(b"null");
                    }
                }
                if !ctx.gap.is_empty() {
                    out.push(b'\n');
                    out.extend_from_slice(stepback.as_bytes());
                }
                out.push(b']');
                Ok(true)
            }
        } else {
            let cur_live = scope.get_local(h_cur).value();
            match ctx.rep {
                JsonReplacer::AllowList(list) => {
                    for &a in list.as_slice() {
                        keys.try_push(&mut scope.vm().heap, a)
                            .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                    }
                }
                _ if crate::proxy::is_proxy(scope.vm_ref(), cur_live) => {
                    let ka =
                        crate::es2024_ops::builtin_object_keys_proxy(scope.vm(), cur_live, 0)?;
                    let h_ka = scope.root(ka);
                    let klen = crate::array::array_len(scope.vm_ref(), scope.get_ptr(h_ka));
                    for i in 0..klen {
                        let kv = crate::array::array_get(scope.vm_ref(), scope.get_ptr(h_ka), i);
                        if kv.is_string() {
                            let a = {
                                let v = scope.vm();
                                unsafe { v.roots.atoms.intern_heap_string(&v.heap, kv.as_ptr().unwrap()) }
                            };
                            keys.try_push(&mut scope.vm().heap, a)
                                .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                        }
                    }
                }
                _ => {
                    let ptr_live = cur_live.as_ptr().unwrap();
                    let hdr_live = unsafe {
                        *(scope.vm_ref().heap.ptr_to_raw(ptr_live) as *const CellHeader)
                    };
                    if hdr_live.kind() == Some(CellKind::Object) {
                        let ordered = crate::descriptor::order_own_prop_keys(
                            &scope.vm_ref().roots.atoms,
                            scope.vm_ref().shapes.own_keys_in_order(hdr_live.extra),
                        );
                        for (a, d) in ordered {
                            if (d.attrs & PROP_ENUMERABLE) != 0
                                && !scope.vm_ref().roots.atoms.is_hidden_atom(a)
                            {
                                keys.try_push(&mut scope.vm().heap, a)
                                    .map_err(|_| scope.vm().make_range_error("out of memory"))?;
                            }
                        }
                    }
                }
            }
            let mut partial: Vec<Vec<u8>> = Vec::with_capacity(keys.len());
            for &atom in keys.as_slice() {
                let obj_live = scope.get_local(h_cur).value();
                let v = crate::object::get_prop_result(scope.vm(), obj_live, atom, None)?;
                let mut val_buf = Vec::new();
                if stringify_prop_general(scope.vm(), r_cur, KeyArg::Atom(atom), v, ctx, &mut val_buf)? {
                    let mut entry = Vec::with_capacity(val_buf.len() + 16);
                    let mut dummy_ascii = false;
                    write_escaped_atom(scope.vm_ref(), atom, &mut entry, &mut dummy_ascii);
                    entry.push(b':');
                    if !ctx.gap.is_empty() {
                        entry.push(b' ');
                    }
                    entry.extend_from_slice(&val_buf);
                    partial.push(entry);
                }
            }
            if partial.is_empty() {
                out.extend_from_slice(b"{}");
            } else {
                out.push(b'{');
                for (i, entry) in partial.iter().enumerate() {
                    if i > 0 {
                        out.push(b',');
                    }
                    if !ctx.gap.is_empty() {
                        out.push(b'\n');
                        out.extend_from_slice(ctx.indent.as_bytes());
                    }
                    out.extend_from_slice(entry);
                }
                if !ctx.gap.is_empty() {
                    out.push(b'\n');
                    out.extend_from_slice(stepback.as_bytes());
                }
                out.push(b'}');
            }
            Ok(true)
        }
    })();
    keys.release(&mut scope.vm().heap);
    ctx.indent = stepback;
    ctx.visiting_roots.pop();
    res
}
