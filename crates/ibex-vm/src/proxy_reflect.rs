//! ES2024 Proxy `ownKeys` / `getOwnPropertyDescriptor` traps, `Proxy` constructors, and `Reflect.*`.

use super::*;

/// ES2024 §10.5.11 `[[OwnPropertyKeys]]()`
pub fn proxy_own_keys(vm: &mut Vm, proxy_ptr: HeapPtr32) -> Result<Value, Value> {
    proxy_own_keys_within(vm, proxy_ptr, None)
}

/// `Proxy.[[OwnPropertyKeys]]()`, refusing with `RangeError` a trap result whose length passes
/// `limit`, on this proxy, one it forwards to, or a proxy target whose keys its trap's are
/// checked against, before any key is read or interned. Each key read charges one fuel unit.
pub fn proxy_own_keys_within(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    limit: Option<usize>,
) -> Result<Value, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "ownKeys")? else {
        let tv = scope.get(h_t);
        if is_proxy(scope.vm_ref(), tv) {
            return proxy_own_keys_within(scope.vm(), tv.as_ptr().unwrap(), limit);
        }
        return builtin_reflect(scope.vm(), 6, &[tv]);
    };
    let h_trap = scope.root(trap);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let trap_res = scope.vm().call_value(tr, hv, &[tv])?;
    if !trap_res.is_object() {
        return Err(scope
            .vm()
            .make_type_error("'ownKeys' on proxy: trap returned non-object"));
    }
    let h_tr = scope.root(trap_res);
    let tr_v = scope.get(h_tr);
    let len = crate::array_generic::to_length(scope.vm(), tr_v)? as usize;
    if let Some(max) = limit
        && len > max
    {
        return Err(scope.vm().make_range_error(&format!(
            "'ownKeys' on proxy: trap returned more than {max} keys"
        )));
    }
    // @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — VmScratch + RootScope in proxy_own_keys_within
    let mut seen_atoms: crate::root::VmScratch<u32> =
        crate::root::VmScratch::try_with_capacity(&mut scope.vm().heap, len.min(64))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let mut target_atoms: crate::root::VmScratch<u32> = crate::root::VmScratch::new();
    let res: Result<Value, Value> = (|| {
        let arr = alloc_array(scope.vm(), len.clamp(2, 64), ElementsKind::PackedValues)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_arr = scope.root(Value::from_object(arr));
        for i in 0..len {
            let mut iter_scope = scope.sub_scope();
            iter_scope
                .vm()
                .charge_runtime_fuel(1)
                .map_err(|_| Value::UNDEFINED)?;
            let rv = iter_scope.get_local(h_tr).value();
            let item = crate::array_generic::elem_get(iter_scope.vm(), rv, i as u64)?;
            if !item.is_string() && !item.is_symbol() {
                return Err(iter_scope
                    .vm()
                    .make_type_error("Proxy ownKeys trap returned non-string/symbol key"));
            }
            let h_item = iter_scope.root(item);
            let atom = crate::es2024_wave2::to_property_key_atom(iter_scope.vm(), item)?;
            if seen_atoms.contains(&atom) {
                return Err(iter_scope
                    .vm()
                    .make_type_error("'ownKeys' on proxy: trap returned duplicate entries"));
            }
            seen_atoms
                .try_push(&mut iter_scope.vm().heap, atom)
                .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))?;
            let a = iter_scope.get_ptr(h_arr);
            let item = iter_scope.get_local(h_item).value();
            array_push(iter_scope.vm(), a, item)
                .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))?;
        }

        // Invariant checks against target own keys & extensibility
        let tv = scope.get_local(h_t).value();
        let extensible = target_is_extensible(scope.vm(), tv)?;
        let tv = scope.get_local(h_t).value();
        let target_keys = if is_proxy(scope.vm_ref(), tv) {
            proxy_own_keys_within(scope.vm(), tv.as_ptr().unwrap(), limit)?
        } else {
            builtin_reflect(scope.vm(), 6, &[tv])?
        };
        let h_tk = scope.root(target_keys);
        let tk_len = array_len(scope.vm_ref(), scope.get_ptr(h_tk));
        for i in 0..tk_len {
            let mut iter_scope = scope.sub_scope();
            let kv = array_get(iter_scope.vm_ref(), iter_scope.get_ptr(h_tk), i);
            let h_kv = iter_scope.root(kv);
            let atom = crate::es2024_wave2::to_property_key_atom(iter_scope.vm(), kv)?;
            target_atoms
                .try_push(&mut iter_scope.vm().heap, atom)
                .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))?;
            let tv = iter_scope.get_local(h_t).value();
            let kv = iter_scope.get_local(h_kv).value();
            let td = target_get_own_desc(iter_scope.vm(), tv, kv)?;
            let non_config =
                td.is_object() && !desc_prop_bool(iter_scope.vm(), td, "configurable");
            if (non_config || !extensible) && !seen_atoms.contains(&atom) {
                return Err(iter_scope.vm().make_type_error(
                    "'ownKeys' on proxy: trap result did not include required target property",
                ));
            }
        }
        if !extensible {
            for atom in seen_atoms.as_slice() {
                if !target_atoms.contains(atom) {
                    return Err(scope.vm().make_type_error(
                        "'ownKeys' on proxy: trap returned extra keys for non-extensible target",
                    ));
                }
            }
        }
        Ok(scope.get_local(h_arr).value())
    })();
    target_atoms.release(&mut scope.vm().heap);
    seen_atoms.release(&mut scope.vm().heap);
    res
}

/// Enumerable string keys/values/entries of a `Proxy`, refusing trap results past `limit`.
pub fn proxy_keys_values_entries_within(
    vm: &mut Vm,
    proxy_val: Value,
    mode: u8,
    limit: Option<usize>,
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_p = scope.root(proxy_val);
    let keys = proxy_own_keys_within(scope.vm(), proxy_val.as_ptr().unwrap(), limit)?;
    let h_keys = scope.root(keys);
    let klen = array_len(scope.vm_ref(), keys.as_ptr().unwrap());
    let out = alloc_array(scope.vm(), klen.clamp(4, 64), ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out));
    let a_enum = scope.vm().roots.atoms.intern("enumerable");
    for i in 0..klen {
        let key = array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
        if !key.is_string() {
            continue;
        }
        let h_k = scope.root(key);
        let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key)?;
        let pv = scope.get(h_p);
        let desc = proxy_get_own_prop_desc(scope.vm(), pv.as_ptr().unwrap(), atom)?;
        if !desc.is_object() {
            continue;
        }
        let is_en = crate::object::get_prop_result(scope.vm(), desc, a_enum, None)?;
        if !unsafe { crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), is_en) } {
            continue;
        }
        let item = if mode == 0 {
            scope.get(h_k)
        } else {
            let kv = scope.get(h_k);
            let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), kv)?;
            let pv = scope.get(h_p);
            let val = crate::object::get_prop_result(scope.vm(), pv, atom, None)?;
            if mode == 1 {
                val
            } else {
                let h_v = scope.root(val);
                let pair = alloc_array(scope.vm(), 2, ElementsKind::PackedValues)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let h_pair = scope.root(Value::from_object(pair));
                let kv2 = scope.get(h_k);
                let vv2 = scope.get(h_v);
                let pp = scope.get_ptr(h_pair);
                array_push(scope.vm(), pp, kv2)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let pp = scope.get_ptr(h_pair);
                array_push(scope.vm(), pp, vv2)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                scope.get(h_pair)
            }
        };
        let op = scope.get_ptr(h_out);
        array_push(scope.vm(), op, item)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    Ok(scope.get(h_out))
}

/// ES2024 §10.5.5 `[[GetOwnProperty]](P)`
pub fn proxy_get_own_prop_desc(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    atom: u32,
) -> Result<Value, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let key_v = key_val_from_atom(scope.vm(), atom)?;
    let h_key = scope.root(key_v);
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "getOwnPropertyDescriptor")? else {
        let tv = scope.get(h_t);
        let kv = scope.get(h_key);
        return target_get_own_desc(scope.vm(), tv, kv);
    };
    let h_trap = scope.root(trap);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let res = scope.vm().call_value(tr, hv, &[tv, kv])?;
    if !res.is_undefined() && !res.is_object() {
        return Err(scope
            .vm()
            .make_type_error("Proxy getOwnPropertyDescriptor must return object or undefined"));
    }
    let h_res = scope.root(res);
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let td = target_get_own_desc(scope.vm(), tv, kv)?;
    let h_td = scope.root(td);
    let res = scope.get(h_res);
    if res.is_undefined() {
        let td = scope.get(h_td);
        if td.is_object() {
            if !desc_prop_bool(scope.vm(), td, "configurable") {
                return Err(scope.vm().make_type_error(
                    "'getOwnPropertyDescriptor' on proxy: trap returned undefined for non-configurable property",
                ));
            }
            let tv = scope.get(h_t);
            if !target_is_extensible(scope.vm(), tv)? {
                return Err(scope.vm().make_type_error(
                    "'getOwnPropertyDescriptor' on proxy: trap returned undefined for property of non-extensible target",
                ));
            }
        }
        return Ok(Value::UNDEFINED);
    }
    // Check trap result invariants (ES2024 §10.5.5 steps 14-19)
    let res_config = desc_prop_bool(scope.vm(), res, "configurable");
    let tv = scope.get(h_t);
    let extensible = target_is_extensible(scope.vm(), tv)?;
    let td = scope.get(h_td);
    if td.is_undefined() {
        if !extensible || !res_config {
            return Err(scope.vm().make_type_error(
                "'getOwnPropertyDescriptor' on proxy: trap reported non-configurable or non-extensible property that does not exist on target",
            ));
        }
    } else {
        let t_config = desc_prop_bool(scope.vm(), td, "configurable");
        if !res_config && t_config {
            return Err(scope.vm().make_type_error(
                "'getOwnPropertyDescriptor' on proxy: trap reported non-configurable for configurable target property",
            ));
        }
        if !t_config {
            let res = scope.get(h_res);
            let td = scope.get(h_td);
            check_non_config_desc_compatible(scope.vm(), res, td, "getOwnPropertyDescriptor")?;
            // ES2024 §10.5.5 step 19: non-configurable non-writable resultDesc incompatible with writable targetDesc.
            let res = scope.get(h_res);
            let td = scope.get(h_td);
            let res_is_acc =
                desc_has_prop(scope.vm(), res, "get") || desc_has_prop(scope.vm(), res, "set");
            let t_is_acc =
                desc_has_prop(scope.vm(), td, "get") || desc_has_prop(scope.vm(), td, "set");
            if !res_config
                && !res_is_acc
                && !desc_prop_bool(scope.vm(), res, "writable")
                && !t_is_acc
                && desc_prop_bool(scope.vm(), td, "writable")
            {
                return Err(scope.vm().make_type_error(
                    "'getOwnPropertyDescriptor' on proxy: trap reported non-configurable non-writable for writable target property",
                ));
            }
        }
    }
    Ok(scope.get(h_res))
}

pub fn builtin_proxy_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let t = args.first().copied().unwrap_or(Value::UNDEFINED);
    let h = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let p = alloc_proxy(vm, t, h)?;
    Ok(Value::from_object(p))
}

pub fn builtin_proxy_revocable(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let t = args.first().copied().unwrap_or(Value::UNDEFINED);
    let h = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let p = alloc_proxy(vm, t, h)?;
    let mut scope = vm.root_scope();
    let h_p = scope.root(Value::from_object(p));
    let rev_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let p_live = scope.get_ptr(h_p);
    scope
        .vm()
        .attach_bound_callback(rev_fn, BoundCallback::ProxyRevoke { proxy: p_live });
    let h_rev = scope.root(Value::from_object(rev_fn));
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(scope.vm(), op, 2)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_obj = scope.root(Value::from_object(obj));
    let a_p = scope.vm().roots.atoms.intern("proxy");
    let a_r = scope.vm().roots.atoms.intern("revoke");
    let obj_ptr = scope.get_ptr(h_obj);
    let p_val = scope.get_local(h_p).value();
    put_own_prop_unchecked(scope.vm(), obj_ptr, a_p, p_val)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let obj_ptr = scope.get_ptr(h_obj);
    let rev_val = scope.get_local(h_rev).value();
    put_own_prop_unchecked(scope.vm(), obj_ptr, a_r, rev_val)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get_local(h_obj).value())
}

pub fn prop_key_to_atom(vm: &mut Vm, key: Value) -> u32 {
    if let Some(sym) = key.as_symbol() {
        return vm.roots.atoms.intern_symbol(sym);
    }
    if key.is_string() {
        return unsafe { vm.roots.atoms.intern_heap_string(&vm.heap, key.as_ptr().unwrap()) };
    }
    let s = vm.format_value(key);
    vm.roots.atoms.intern(&s)
}

/// Builtin `Reflect.*` dispatch.
pub fn builtin_reflect(vm: &mut Vm, op: u8, args: &[Value]) -> Result<Value, Value> {
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !target.is_object() {
        return Err(vm.make_type_error("Reflect target must be an object"));
    }
    let key = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => {
            // Reflect.get(target, prop, receiver?)
            let recv = args.get(2).copied().unwrap_or(target);
            if let Some(r) = crate::pic_cache::try_reflect_get_fast_and_cache(vm, target, key, recv) { return r; }
            let mut scope = vm.root_scope();
            let h_t = scope.root(target);
            let h_r = scope.root(recv);
            let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key)?;
            let (tv, rv) = (scope.get(h_t), scope.get(h_r));
            if is_proxy(scope.vm_ref(), tv) {
                return proxy_get(scope.vm(), tv.as_ptr().unwrap(), atom, rv);
            }
            if tv == rv {
                return get_prop_result(scope.vm(), tv, atom, None);
            }
            let h_cur = scope.root(tv);
            for _ in 0..64u32 {
                let cur = scope.get(h_cur);
                if !cur.is_object() { return Ok(Value::UNDEFINED); }
                if is_proxy(scope.vm_ref(), cur) {
                    let r_live = scope.get(h_r);
                    return proxy_get(scope.vm(), cur.as_ptr().unwrap(), atom, r_live);
                }
                match crate::object_fast::fast_own_prop_desc(scope.vm_ref(), cur, atom) {
                    crate::object_fast::FastOwnProp::Absent => {
                        let next_p = prototype_of(scope.vm_ref(), cur);
                        if next_p.is_null() { return Ok(Value::UNDEFINED); }
                        scope.set(h_cur, Value::from_object(next_p));
                        continue;
                    }
                    crate::object_fast::FastOwnProp::Data { val, .. } => return Ok(val),
                    crate::object_fast::FastOwnProp::Accessor { get, .. } => {
                        if get.is_undefined() { return Ok(Value::UNDEFINED); }
                        let r_live = scope.get(h_r);
                        return scope.vm().call_value(get, r_live, &[]);
                    }
                    crate::object_fast::FastOwnProp::Fallback => {}
                }
                let kv = key_val_from_atom(scope.vm(), atom)?;
                let cur = scope.get(h_cur);
                let desc =
                    crate::descriptor::builtin_get_own_property_descriptor(scope.vm(), cur, kv)?;
                if !desc.is_undefined() {
                    let h_d = scope.root(desc);
                    let a_get = scope.vm().roots.atoms.intern("get");
                    let a_val = scope.vm().roots.atoms.intern("value");
                    let d_live = scope.get(h_d);
                    if has_prop_by_atom(scope.vm_ref(), d_live, a_get) {
                        let g = get_prop_result(scope.vm(), d_live, a_get, None)?;
                        if g.is_undefined() { return Ok(Value::UNDEFINED); }
                        let r_live = scope.get(h_r);
                        return scope.vm().call_value(g, r_live, &[]);
                    }
                    let d_live = scope.get(h_d);
                    return get_prop_result(scope.vm(), d_live, a_val, None);
                }
                let next_p = prototype_of(scope.vm_ref(), scope.get(h_cur));
                if next_p.is_null() { return Ok(Value::UNDEFINED); }
                scope.set(h_cur, Value::from_object(next_p));
            }
            Ok(Value::UNDEFINED)
        }
        1 => {
            // Reflect.set(target, prop, value, receiver?) — ES2024 §10.1.9.2 OrdinarySetWithOwnDescriptor
            let val = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            let recv = args.get(3).copied().unwrap_or(target);
            let mut scope = vm.root_scope();
            let h_t = scope.root(target);
            let h_v = scope.root(val);
            let h_r = scope.root(recv);
            let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key)?;
            let tv = scope.get(h_t);
            let vv = scope.get(h_v);
            let rv = scope.get(h_r);
            if is_proxy(scope.vm_ref(), tv) {
                return Ok(Value::from_bool(proxy_set(
                    scope.vm(),
                    tv.as_ptr().unwrap(),
                    atom,
                    vv,
                    rv,
                )?));
            }
            let kv = key_val_from_atom(scope.vm(), atom)?;
            let h_k = scope.root(kv);
            let h_cur = scope.root(scope.get(h_t));
            let mut found_desc = Value::UNDEFINED;
            for _ in 0..64 {
                let cur = scope.get(h_cur);
                if !cur.is_object() {
                    break;
                }
                if is_proxy(scope.vm_ref(), cur) {
                    let v2 = scope.get(h_v);
                    let r2 = scope.get(h_r);
                    return Ok(Value::from_bool(proxy_set(
                        scope.vm(),
                        cur.as_ptr().unwrap(),
                        atom,
                        v2,
                        r2,
                    )?));
                }
                let cur_ptr = cur.as_ptr().unwrap();
                let cur_hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(cur_ptr) as *const CellHeader) };
                if cur_hdr.kind() == Some(CellKind::TypedArray)
                    && let Some(n) = crate::subsystems::canonical_numeric_index_string(scope.vm_ref().roots.atoms.get_str(atom))
                {
                    if cur == scope.get(h_r) {
                        let v2 = scope.get(h_v);
                        match scope.vm_ref().subsystems.typed_array {
                            Some(h) => (h.put_prop)(scope.vm(), cur_ptr, atom, v2)?,
                            None => return Err(scope.vm().make_type_error("TypedArray subsystem not linked")),
                        }
                        return Ok(Value::TRUE);
                    }
                    if scope.vm_ref().ta_valid_index(cur_ptr, n).is_none() { return Ok(Value::TRUE); }
                }
                let k2 = scope.get(h_k);
                let d =
                    crate::descriptor::builtin_get_own_property_descriptor(scope.vm(), cur, k2)?;
                if !d.is_undefined() {
                    found_desc = d;
                    break;
                }
                let cur = scope.get(h_cur);
                let next_p = prototype_of(scope.vm_ref(), cur);
                if next_p.is_null() {
                    break;
                }
                scope.set(h_cur, Value::from_object(next_p));
            }
            let h_fd = scope.root(found_desc);
            if !scope.get(h_fd).is_undefined() {
                let a_get = scope.vm().roots.atoms.intern("get");
                let a_set = scope.vm().roots.atoms.intern("set");
                let a_writ = scope.vm().roots.atoms.intern("writable");
                let fd = scope.get(h_fd);
                if has_prop_by_atom(scope.vm_ref(), fd, a_get)
                    || has_prop_by_atom(scope.vm_ref(), fd, a_set)
                {
                    let setter = get_prop_result(scope.vm(), fd, a_set, None)?;
                    if setter.is_undefined() {
                        return Ok(Value::FALSE);
                    }
                    let r2 = scope.get(h_r);
                    let v2 = scope.get(h_v);
                    let _ = scope.vm().call_value(setter, r2, &[v2])?;
                    return Ok(Value::TRUE);
                }
                let fd = scope.get(h_fd);
                let w = get_prop_result(scope.vm(), fd, a_writ, None)?;
                if !unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), w) } {
                    return Ok(Value::FALSE);
                }
            }
            let rv = scope.get(h_r);
            if !rv.is_object() {
                return Ok(Value::FALSE);
            }
            let kv = scope.get(h_k);
            let existing =
                crate::descriptor::builtin_get_own_property_descriptor(scope.vm(), rv, kv)?;
            let h_ex = scope.root(existing);
            let op = scope.vm_ref().roots.intrinsics.object_proto;
            let def_d = crate::object::alloc_object_with_proto(scope.vm(), op, 4)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_dd = scope.root(Value::from_object(def_d));
            let a_val = scope.vm().roots.atoms.intern("value");
            let dp = scope.get_ptr(h_dd);
            let vv = scope.get(h_v);
            let _ = crate::object::put_own_prop_unchecked(scope.vm(), dp, a_val, vv);
            let ex = scope.get(h_ex);
            if !ex.is_undefined() {
                let a_get = scope.vm().roots.atoms.intern("get");
                let a_set = scope.vm().roots.atoms.intern("set");
                let a_writ = scope.vm().roots.atoms.intern("writable");
                let ex = scope.get(h_ex);
                if has_prop_by_atom(scope.vm_ref(), ex, a_get)
                    || has_prop_by_atom(scope.vm_ref(), ex, a_set)
                {
                    return Ok(Value::FALSE);
                }
                let ex = scope.get(h_ex);
                let w = get_prop_result(scope.vm(), ex, a_writ, None)?;
                if !unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), w) } {
                    return Ok(Value::FALSE);
                }
            } else {
                let a_w = scope.vm().roots.atoms.intern("writable");
                let a_e = scope.vm().roots.atoms.intern("enumerable");
                let a_c = scope.vm().roots.atoms.intern("configurable");
                let dp = scope.get_ptr(h_dd);
                let _ = crate::object::put_own_prop_unchecked(scope.vm(), dp, a_w, Value::TRUE);
                let dp = scope.get_ptr(h_dd);
                let _ = crate::object::put_own_prop_unchecked(scope.vm(), dp, a_e, Value::TRUE);
                let dp = scope.get_ptr(h_dd);
                let _ = crate::object::put_own_prop_unchecked(scope.vm(), dp, a_c, Value::TRUE);
            }
            let rv = scope.get(h_r);
            let kv = scope.get(h_k);
            let dv = scope.get(h_dd);
            if is_proxy(scope.vm_ref(), rv) {
                return Ok(Value::from_bool(proxy_define_property(
                    scope.vm(),
                    rv.as_ptr().unwrap(),
                    kv,
                    dv,
                )?));
            }
            match crate::descriptor::builtin_define_property(scope.vm(), rv, kv, dv) {
                Ok(_) => Ok(Value::TRUE),
                Err(_) => {
                    scope.vm().state.exception = Value::UNDEFINED;
                    scope.vm().roots.pending_exception = Value::UNDEFINED;
                    Ok(Value::FALSE)
                }
            }
        }
        2 => {
            // Reflect.has(target, prop)
            let mut scope = vm.root_scope();
            let h_t = scope.root(target);
            let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key)?;
            let tv = scope.get(h_t);
            Ok(Value::from_bool(crate::object_es2024::has_prop_result(
                scope.vm(),
                tv,
                atom,
            )?))
        }
        3 => {
            // Reflect.deleteProperty(target, prop)
            let mut scope = vm.root_scope();
            let h_t = scope.root(target);
            let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key)?;
            let tv = scope.get(h_t);
            if is_proxy(scope.vm_ref(), tv) {
                return Ok(Value::from_bool(proxy_delete(
                    scope.vm(),
                    tv.as_ptr().unwrap(),
                    atom,
                )?));
            }
            let deleted = delete_prop_by_atom(scope.vm(), tv, atom);
            if scope.vm().sync_shapes_gc().is_err() {
                return Err(Value::UNDEFINED);
            }
            Ok(Value::from_bool(deleted))
        }
        4 => {
            // Reflect.apply(target, thisArg, argList)
            let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let list = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            let mut scope = vm.root_scope();
            let h_t = scope.root(target);
            let h_this = scope.root(this_arg);
            let call_args = crate::builtins::create_list_from_array_like(scope.vm(), list)?;
            let t_live = scope.get_local(h_t).value();
            let this_live = scope.get_local(h_this).value();
            scope.vm().call_value(t_live, this_live, &call_args)
        }
        5 => {
            // Reflect.getPrototypeOf(target)
            if is_proxy(vm, target) {
                return proxy_get_proto(vm, target.as_ptr().unwrap());
            }
            let p = prototype_of(vm, target);
            Ok(if p.is_null() {
                Value::NULL
            } else {
                Value::from_object(p)
            })
        }
        6 => {
            // Reflect.ownKeys(target) — own string keys (indices asc, then insertion) + own symbols
            if is_proxy(vm, target) {
                return proxy_own_keys(vm, target.as_ptr().unwrap());
            }
            let mut scope = vm.root_scope();
            let h_t = scope.root(target);
            let names = crate::descriptor::collect_own_property_names(scope.vm(), target);
            let arr = alloc_array(scope.vm(), names.len().max(4), ElementsKind::PackedValues)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_arr = scope.root(Value::from_object(arr));
            for name in names {
                let sp = name
                    .to_str_cell(scope.vm())
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let a = scope.get_ptr(h_arr);
                array_push(scope.vm(), a, Value::from_string(sp))
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            }
            let ptr = scope.get_ptr(h_t);
            let props_ptr = crate::object_es2024::aux_props_of(scope.vm_ref(), ptr);
            if !props_ptr.is_null() {
                let ps = unsafe {
                    (*(scope.vm_ref().heap.ptr_to_raw(props_ptr) as *const ibex_heap::ObjectCell))
                        .header
                        .extra
                };
                let props = scope.vm_ref().shapes.own_keys_in_order(ps);
                for (atom, _) in props {
                    if let Some(sym) = scope.vm_ref().roots.atoms.symbol_for_atom(atom) {
                        let a = scope.get_ptr(h_arr);
                        array_push(scope.vm(), a, Value::from_symbol(sym))
                            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    }
                }
            }
            Ok(scope.get_local(h_arr).value())
        }
        7 => crate::es2024_ops::builtin_reflect_construct(vm, args),
        _ => Ok(Value::UNDEFINED),
    }
}
