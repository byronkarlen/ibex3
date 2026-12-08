//! ES2024 `Map`, `Set`, `WeakMap`, `WeakSet` constructors, methods, and iterable collection helpers.

use super::*;

#[inline]
pub(crate) fn is_intrinsic_native(vm: &Vm, val: Value, expected: BuiltinId) -> bool {
    if let Some(p) = val.as_ptr()
        && val.is_object()
    {
        let nf = unsafe { &*(vm.heap.ptr_to_raw(p) as *const ibex_heap::NativeFnCell) };
        return nf.header.kind() == Some(CellKind::NativeFn)
            && nf.header.extra == expected as u32
            && nf.bound_cap == 0;
    }
    false
}

/// Collect all values from any JS iterable after consulting `[Symbol.iterator]` (own or inherited),
/// only taking direct storage fast paths when the resolved iterator method is the unmodified intrinsic.
pub fn collect_iterable(vm: &mut Vm, iterable: Value) -> Result<Vec<Value>, Value> {
    if iterable.is_null() || iterable.is_undefined() {
        return Err(vm.make_type_error("Value is not iterable"));
    }
    let saved = vm.push_root(iterable);
    let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
    let iter_fn = match get_prop_result(vm, vm.root_at(saved), a_iter, None) {
        Ok(f) => f,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let res = collect_iterable_with_method(vm, vm.root_at(saved), iter_fn);
    vm.pop_roots(saved);
    res
}

/// Collect values given an already-resolved `[Symbol.iterator]` property `iter_fn`.
pub fn collect_iterable_with_method(
    vm: &mut Vm,
    iterable: Value,
    iter_fn: Value,
) -> Result<Vec<Value>, Value> {
    if !crate::proxy::is_callable(vm, iter_fn) {
        return Err(vm.make_type_error("Value is not iterable"));
    }
    let saved = vm.push_root(iterable);
    let fn_root = vm.push_root(iter_fn);
    let live = vm.root_at(saved);

    if live.is_string() && is_intrinsic_native(vm, iter_fn, BuiltinId::StringIterator) {
        let s = unsafe { heap_string_to_rust(&vm.heap, live.as_ptr().unwrap()) };
        let out_base = vm.roots.handles.len();
        let mut count = 0usize;
        for ch in s.chars() {
            let mut buf = [0u8; 4];
            let p = vm.alloc_str(ch.encode_utf8(&mut buf)).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            vm.push_root(Value::from_string(p));
            count += 1;
        }
        let res: Vec<Value> = (0..count).map(|i| vm.root_at(out_base + i)).collect();
        vm.pop_roots(saved);
        return Ok(res);
    }

    if live.is_object() {
        let ptr = live.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array)
                if is_intrinsic_native(vm, iter_fn, BuiltinId::ArrayValues)
                    && crate::iter_ops::array_iter_next_is_default(vm) =>
            {
                let len = array_len(vm, ptr);
                let mut res = Vec::with_capacity(len);
                for i in 0..len {
                    res.push(array_get(vm, ptr, i));
                }
                vm.pop_roots(saved);
                return Ok(res);
            }
            Some(CellKind::TypedArray)
                if is_intrinsic_native(vm, iter_fn, BuiltinId::ArrayValues) =>
            {
                let len = unsafe {
                    (*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell))
                        .header
                        .extra as usize
                };
                let mut res = Vec::with_capacity(len);
                for i in 0..len {
                    res.push(typed_array_get(vm, ptr, i));
                }
                vm.pop_roots(saved);
                return Ok(res);
            }
            Some(CellKind::Set) if is_intrinsic_native(vm, iter_fn, BuiltinId::SetValues) => {
                let entries =
                    unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).entries };
                let mut res = Vec::new();
                if !entries.is_null() {
                    let raw = vm.heap.ptr_to_raw(entries);
                    let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                    let slots = unsafe {
                        core::slice::from_raw_parts(
                            raw.add(core::mem::size_of::<SmallValueArrayCell>())
                                as *const SmallValue,
                            len,
                        )
                    };
                    for &s in slots {
                        if s != SmallValue::EMPTY {
                            res.push(vm.unpack_small_value(s));
                        }
                    }
                }
                vm.pop_roots(saved);
                return Ok(res);
            }
            Some(CellKind::Map) if is_intrinsic_native(vm, iter_fn, BuiltinId::MapEntries) => {
                let entries =
                    unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).entries };
                let mut pairs = Vec::new();
                if !entries.is_null() {
                    let raw = vm.heap.ptr_to_raw(entries);
                    let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                    let slots = unsafe {
                        core::slice::from_raw_parts(
                            raw.add(core::mem::size_of::<SmallValueArrayCell>())
                                as *const SmallValue,
                            len,
                        )
                    };
                    let mut i = 0;
                    while i + 2 <= len {
                        if slots[i] != SmallValue::EMPTY {
                            pairs.push((
                                vm.unpack_small_value(slots[i]),
                                vm.unpack_small_value(slots[i + 1]),
                            ));
                        }
                        i += 2;
                    }
                }
                let base_r = vm.roots.handles.len();
                for &(k, v) in &pairs {
                    vm.push_root(k);
                    vm.push_root(v);
                }
                let out_base = vm.roots.handles.len();
                for idx in 0..pairs.len() {
                    let pair = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("Out of memory")
                    })?;
                    let pr = vm.push_root(Value::from_object(pair));
                    if array_push(
                        vm,
                        vm.root_at(pr).as_ptr().unwrap(),
                        vm.root_at(base_r + idx * 2),
                    )
                    .is_err()
                        || array_push(
                            vm,
                            vm.root_at(pr).as_ptr().unwrap(),
                            vm.root_at(base_r + idx * 2 + 1),
                        )
                        .is_err()
                    {
                        vm.pop_roots(saved);
                        return Err(vm.make_range_error("Out of memory"));
                    }
                }
                let res: Vec<Value> = (0..pairs.len()).map(|i| vm.root_at(out_base + i)).collect();
                vm.pop_roots(saved);
                return Ok(res);
            }
            _ => {}
        }
    }

    // Generic protocol: invoke `[Symbol.iterator]()` then `.next()` loop!
    let iter_obj = match vm.call_value(vm.root_at(fn_root), vm.root_at(saved), &[]) {
        Ok(o) => o,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    if !iter_obj.is_object() {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("Iterator result is not an object"));
    }
    let iter_root = vm.push_root(iter_obj);
    let a_next = vm.roots.atoms.intern("next");
    let next_fn = match get_prop_result(vm, vm.root_at(iter_root), a_next, None) {
        Ok(f) => f,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let next_root = vm.push_root(next_fn);
    let a_done = vm.roots.atoms.intern("done");
    let a_val = vm.roots.atoms.intern("value");
    let out_base = vm.roots.handles.len();
    let mut count = 0usize;
    for _ in 0..1_000_000 {
        let step = match vm.call_value(vm.root_at(next_root), vm.root_at(iter_root), &[]) {
            Ok(s) => s,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        if !step.is_object() {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("Iterator result is not an object"));
        }
        let sr = vm.push_root(step);
        let done_v = match get_prop_result(vm, vm.root_at(sr), a_done, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let is_done = unsafe { value_to_bool(vm.heap.cage_base(), done_v) };
        if is_done {
            vm.pop_roots(sr);
            break;
        }
        let val = match get_prop_result(vm, vm.root_at(sr), a_val, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        vm.pop_roots(sr);
        vm.push_root(val);
        count += 1;
    }
    let res: Vec<Value> = (0..count).map(|i| vm.root_at(out_base + i)).collect();
    vm.pop_roots(saved);
    Ok(res)
}

// =============================================================================
// Map / Set / WeakMap / WeakSet / Symbol Builtins
// =============================================================================

/// ES2024 §24.1.1.2 `AddEntriesFromIterable` / Set/WeakSet iterable population with `IteratorClose`.
fn populate_collection_es2024(
    vm: &mut Vm,
    coll: Value,
    init: Value,
    is_map: bool,
) -> Result<(), Value> {
    let mut scope = vm.root_scope();
    let h_coll = scope.root(coll);
    let h_init = scope.root(init);
    let a_adder = scope
        .vm()
        .roots
        .atoms
        .intern(if is_map { "set" } else { "add" });
    let adder = get_prop_result(scope.vm(), coll, a_adder, None)?;
    if !crate::proxy::is_callable(scope.vm_ref(), adder) {
        return Err(scope.vm().make_type_error(if is_map {
            "Map.prototype.set is not callable"
        } else {
            "Set.prototype.add is not callable"
        }));
    }
    let h_adder = scope.root(adder);
    if is_map {
        crate::fast_paths_w18::warm_map_set_slot(scope.vm(), a_adder);
    } else {
        crate::fast_paths_w18::warm_set_add_slot(scope.vm(), a_adder);
    }

    let a_sym_iter = scope.vm().roots.atoms.intern_symbol(SYM_ITERATOR);
    let iv = scope.get(h_init);
    let iter_method = get_prop_result(scope.vm(), iv, a_sym_iter, None)?;
    if !crate::proxy::is_callable(scope.vm_ref(), iter_method) {
        return Err(scope.vm().make_type_error("Object is not iterable"));
    }
    let iv = scope.get(h_init);
    let iter_obj = scope.vm().call_value(iter_method, iv, &[])?;
    if !iter_obj.is_object() {
        return Err(scope
            .vm()
            .make_type_error("Iterator result is not an object"));
    }
    let h_iter = scope.root(iter_obj);
    let a_next = scope.vm().roots.atoms.intern("next");
    let next_fn = get_prop_result(scope.vm(), iter_obj, a_next, None)?;
    let h_next = scope.root(next_fn);
    let a_done = scope.vm().roots.atoms.intern("done");
    let a_val = scope.vm().roots.atoms.intern("value");
    let a0 = scope.vm().roots.atoms.intern("0");
    let a1 = scope.vm().roots.atoms.intern("1");
    let a_ret = scope.vm().roots.atoms.intern("return");

    let mut steps = 0usize;
    loop {
        if (steps & 1023) == 1023 {
            scope
                .vm()
                .charge_runtime_fuel(1024)
                .map_err(|_| Value::UNDEFINED)?;
        }
        steps += 1;
        let nf = scope.get(h_next);
        let it = scope.get(h_iter);
        let step = scope.vm().call_value(nf, it, &[])?;
        if !step.is_object() {
            return Err(scope
                .vm()
                .make_type_error("Iterator result is not an object"));
        }
        let h_step = scope.root(step);
        let done_v = get_prop_result(scope.vm(), step, a_done, None)?;
        if unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), done_v) } {
            break;
        }
        let sv = scope.get(h_step);
        let item = get_prop_result(scope.vm(), sv, a_val, None)?;
        let h_item = scope.root(item);

        let body_res: Result<(), Value> = if is_map {
            (|| {
                let entry = scope.get(h_item);
                if !entry.is_object() {
                    return Err(scope
                        .vm()
                        .make_type_error("Iterator value is not an entry object"));
                }
                let k = get_prop_result(scope.vm(), entry, a0, None)?;
                let h_k = scope.root(k);
                let entry = scope.get(h_item);
                let v = get_prop_result(scope.vm(), entry, a1, None)?;
                let h_v = scope.root(v);
                let af = scope.get(h_adder);
                let cv = scope.get(h_coll);
                let kv = scope.get(h_k);
                let vv = scope.get(h_v);
                let _ = scope.vm().call_value(af, cv, &[kv, vv])?;
                Ok(())
            })()
        } else {
            let af = scope.get(h_adder);
            let cv = scope.get(h_coll);
            let iv2 = scope.get(h_item);
            scope.vm().call_value(af, cv, &[iv2]).map(|_| ())
        };

        if let Err(err) = body_res {
            let h_err = scope.root(err);
            let it = scope.get(h_iter);
            scope.vm().state.exception = Value::UNDEFINED;
            scope.vm().roots.pending_exception = Value::UNDEFINED;
            if let Ok(ret_fn) = get_prop_result(scope.vm(), it, a_ret, None)
                && !ret_fn.is_undefined()
                && !ret_fn.is_null()
            {
                let it2 = scope.get(h_iter);
                let _ = scope.vm().call_value(ret_fn, it2, &[]);
                scope.vm().state.exception = Value::UNDEFINED;
                scope.vm().roots.pending_exception = Value::UNDEFINED;
            }
            return Err(scope.get(h_err));
        }
    }
    Ok(())
}

pub fn builtin_map_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let init_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(init_arg);
    let mp = vm.roots.intrinsics.map_proto;
    let m = alloc_collection(vm, CellKind::Map, mp).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let m_root = vm.push_root(Value::from_object(m));
    let init = vm.root_at(saved);
    if !init.is_undefined() && !init.is_null() {
        let mv = vm.root_at(m_root);
        populate_collection_es2024(vm, mv, init, true).inspect_err(|_| vm.pop_roots(saved))?;
    }
    let out = vm.root_at(m_root);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_set_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let init_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(init_arg);
    let sp = vm.roots.intrinsics.set_proto;
    let s = alloc_collection(vm, CellKind::Set, sp).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let s_root = vm.push_root(Value::from_object(s));
    let init = vm.root_at(saved);
    if !init.is_undefined() && !init.is_null() {
        let sv = vm.root_at(s_root);
        populate_collection_es2024(vm, sv, init, false).inspect_err(|_| vm.pop_roots(saved))?;
    }
    let out = vm.root_at(s_root);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_weakmap_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let init_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(init_arg);
    let wp = vm.roots.intrinsics.weakmap_proto;
    let wm = alloc_collection(vm, CellKind::WeakMap, wp).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let wm_root = vm.push_root(Value::from_object(wm));
    let init = vm.root_at(saved);
    if !init.is_undefined() && !init.is_null() {
        let wmv = vm.root_at(wm_root);
        populate_collection_es2024(vm, wmv, init, true).inspect_err(|_| vm.pop_roots(saved))?;
    }
    let out = vm.root_at(wm_root);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_weakset_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let init_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(init_arg);
    let wp = vm.roots.intrinsics.weakset_proto;
    let ws = alloc_collection(vm, CellKind::WeakSet, wp).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let ws_root = vm.push_root(Value::from_object(ws));
    let init = vm.root_at(saved);
    if !init.is_undefined() && !init.is_null() {
        let wsv = vm.root_at(ws_root);
        populate_collection_es2024(vm, wsv, init, false).inspect_err(|_| vm.pop_roots(saved))?;
    }
    let out = vm.root_at(ws_root);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_map_method(
    vm: &mut Vm,
    this: Value,
    args: &[Value],
    op: u8,
) -> Result<Value, Value> {
    let Some(ptr) = check_collection_kind(vm, this, CellKind::Map) else {
        return Err(vm.make_type_error("Map method called on non-Map"));
    };
    let k = args.first().copied().unwrap_or(Value::UNDEFINED);
    let v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => Ok(crate::collection_hash::map_get_refresh(vm, ptr, k).unwrap_or(Value::UNDEFINED)),
        1 => {
            let saved = vm.push_root(this);
            map_set(vm, ptr, k, v, false).map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        2 => Ok(Value::from_bool(crate::collection_hash::map_get_refresh(vm, ptr, k).is_some())),
        3 => Ok(Value::from_bool(map_delete(vm, ptr, k))),
        4 => {
            collection_clear(vm, ptr);
            Ok(Value::UNDEFINED)
        }
        5 => {
            // forEach(cb, thisArg)
            let cb = k;
            if !crate::proxy::is_callable(vm, cb) {
                return Err(vm.make_type_error("Map.prototype.forEach callback is not a function"));
            }
            let this_arg = v;
            let saved = vm.push_root(this);
            vm.push_root(cb);
            vm.push_root(this_arg);
            let mut idx = 0usize;
            let mut last_epoch =
                unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).clear_epoch };
            loop {
                let col = vm.root_at(saved).as_ptr().unwrap();
                let (entries, cur_epoch) = unsafe {
                    let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                    (c.entries, c.clear_epoch)
                };
                if cur_epoch != last_epoch {
                    idx = 0;
                    last_epoch = cur_epoch;
                }
                if entries.is_null() {
                    break;
                }
                let raw = vm.heap.ptr_to_raw(entries);
                let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                if idx + 2 > len {
                    break;
                }
                let (sk, sv) = unsafe {
                    let s =
                        raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue;
                    (*s.add(idx), *s.add(idx + 1))
                };
                idx += 2;
                if sk != SmallValue::EMPTY {
                    let kv = vm.unpack_small_value(sk);
                    let vv = vm.unpack_small_value(sv);
                    vm.call_value(
                        vm.root_at(saved + 1),
                        vm.root_at(saved + 2),
                        &[vv, kv, vm.root_at(saved)],
                    )?;
                }
            }
            vm.pop_roots(saved);
            Ok(Value::UNDEFINED)
        }
        6 => make_iterator_obj(vm, IterKind::MapKeys, this)
            .map_err(|_| vm.make_range_error("Out of memory")),
        7 => make_iterator_obj(vm, IterKind::MapValues, this)
            .map_err(|_| vm.make_range_error("Out of memory")),
        8 => make_iterator_obj(vm, IterKind::MapEntries, this)
            .map_err(|_| vm.make_range_error("Out of memory")),
        _ => Ok(Value::UNDEFINED),
    }
}

pub fn builtin_set_method(
    vm: &mut Vm,
    this: Value,
    args: &[Value],
    op: u8,
) -> Result<Value, Value> {
    let Some(ptr) = check_collection_kind(vm, this, CellKind::Set) else {
        return Err(vm.make_type_error("Set method called on non-Set"));
    };
    let k = args.first().copied().unwrap_or(Value::UNDEFINED);
    let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => {
            let saved = vm.push_root(this);
            set_add(vm, ptr, k, false).map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        1 => Ok(Value::from_bool(crate::collection_hash::set_has_refresh(vm, ptr, k))),
        2 => Ok(Value::from_bool(set_delete(vm, ptr, k))),
        3 => {
            collection_clear(vm, ptr);
            Ok(Value::UNDEFINED)
        }
        4 => {
            // forEach(cb, thisArg)
            let saved = vm.push_root(this);
            vm.push_root(k);
            vm.push_root(this_arg);
            let mut idx = 0usize;
            let mut last_epoch =
                unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell)).clear_epoch };
            loop {
                let col = vm.root_at(saved).as_ptr().unwrap();
                let (entries, cur_epoch) = unsafe {
                    let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                    (c.entries, c.clear_epoch)
                };
                if cur_epoch != last_epoch {
                    idx = 0;
                    last_epoch = cur_epoch;
                }
                if entries.is_null() {
                    break;
                }
                let raw = vm.heap.ptr_to_raw(entries);
                let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
                if idx >= len {
                    break;
                }
                let sv = unsafe {
                    *(raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                        .add(idx)
                };
                idx += 1;
                if sv != SmallValue::EMPTY {
                    let vv = vm.unpack_small_value(sv);
                    vm.call_value(
                        vm.root_at(saved + 1),
                        vm.root_at(saved + 2),
                        &[vv, vv, vm.root_at(saved)],
                    )?;
                }
            }
            vm.pop_roots(saved);
            Ok(Value::UNDEFINED)
        }
        5 => make_iterator_obj(vm, IterKind::SetValues, this)
            .map_err(|_| vm.make_range_error("Out of memory")),
        6 => make_iterator_obj(vm, IterKind::SetEntries, this)
            .map_err(|_| vm.make_range_error("Out of memory")),
        _ => Ok(Value::UNDEFINED),
    }
}

pub fn builtin_weakmap_method(
    vm: &mut Vm,
    this: Value,
    args: &[Value],
    op: u8,
) -> Result<Value, Value> {
    let Some(ptr) = check_collection_kind(vm, this, CellKind::WeakMap) else {
        return Err(vm.make_type_error("WeakMap method called on non-WeakMap"));
    };
    let k = args.first().copied().unwrap_or(Value::UNDEFINED);
    let v = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => Ok(if can_be_held_weakly(vm, k) {
            crate::collection_hash::map_get_refresh(vm, ptr, k).unwrap_or(Value::UNDEFINED)
        } else {
            Value::UNDEFINED
        }),
        1 => {
            if !can_be_held_weakly(vm, k) {
                return Err(vm.make_type_error("Invalid value used as weak map key"));
            }
            let saved = vm.push_root(this);
            map_set(vm, ptr, k, v, true).map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        2 => Ok(Value::from_bool(
            can_be_held_weakly(vm, k) && crate::collection_hash::map_get_refresh(vm, ptr, k).is_some(),
        )),
        3 => Ok(Value::from_bool(
            can_be_held_weakly(vm, k) && map_delete(vm, ptr, k),
        )),
        _ => Ok(Value::UNDEFINED),
    }
}

pub fn builtin_weakset_method(
    vm: &mut Vm,
    this: Value,
    args: &[Value],
    op: u8,
) -> Result<Value, Value> {
    let Some(ptr) = check_collection_kind(vm, this, CellKind::WeakSet) else {
        return Err(vm.make_type_error("WeakSet method called on non-WeakSet"));
    };
    let k = args.first().copied().unwrap_or(Value::UNDEFINED);
    match op {
        0 => {
            if !can_be_held_weakly(vm, k) {
                return Err(vm.make_type_error("Invalid value used in weak set"));
            }
            let saved = vm.push_root(this);
            set_add(vm, ptr, k, true).map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(out)
        }
        1 => Ok(Value::from_bool(
            can_be_held_weakly(vm, k) && set_has(vm, ptr, k),
        )),
        2 => Ok(Value::from_bool(
            can_be_held_weakly(vm, k) && set_delete(vm, ptr, k),
        )),
        _ => Ok(Value::UNDEFINED),
    }
}

