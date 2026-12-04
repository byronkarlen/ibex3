//! ES2024 `Proxy`, `Proxy.revocable`, and `Reflect.*` runtime implementation.
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — Proxy & Reflect

use crate::builtins::BuiltinId;
use crate::collections::{
    PRIVATE_KEY_PREFIX, parse_symbol_prop_key, same_value, symbol_to_prop_key,
};
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_push, delete_prop_by_atom,
    get_prop_by_atom, has_prop_by_atom, is_object_frozen, prototype_of, put_own_prop_unchecked,
    put_prop_with_ic, read_own_slot,
};
use crate::string::value_to_bool;
use crate::vm::{BoundCallback, Vm};
use ibex_heap::{CellHeader, CellKind, ElementsKind, ProxyCell};
use ibex_value::{HeapPtr32, Value};

// =============================================================================
// Proxy & Reflect (checked exclusively on slow paths; 0% overhead on normal PICs)
// =============================================================================

#[inline]
pub fn is_proxy(vm: &Vm, val: Value) -> bool {
    if let Some(p) = val.as_ptr()
        && val.is_object()
    {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
        return hdr.kind() == Some(CellKind::Proxy);
    }
    false
}

/// Unified ECMAScript `IsCallable` check: true for `Closure`, `NativeFn`, and callable `Proxy`
/// (including revoked proxies whose original target was callable; safely handles nested proxies).
#[inline]
pub fn is_callable(vm: &Vm, val: Value) -> bool {
    let mut cur = val;
    for _ in 0..64 {
        let Some(p) = cur.as_ptr() else {
            return false;
        };
        if !cur.is_object() {
            return false;
        }
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Closure | CellKind::NativeFn) => return true,
            Some(CellKind::Proxy) => {
                if hdr.aux() != 0 {
                    return true;
                }
                let cell = unsafe { &*(vm.heap.ptr_to_raw(p) as *const ProxyCell) };
                if cell.header.extra != 0 || cell.target.is_null() {
                    return false;
                }
                cur = Value::from_object(cell.target);
            }
            _ => return false,
        }
    }
    false
}

pub fn alloc_proxy(vm: &mut Vm, target: Value, handler: Value) -> Result<HeapPtr32, Value> {
    if !target.is_object() || !handler.is_object() {
        return Err(vm.make_type_error("Cannot create proxy with a non-object as target or handler"));
    }
    let callable_flag = u16::from(is_callable(vm, target));
    let saved = vm.push_root(target);
    vm.push_root(handler);
    let ptr = vm
        .alloc_gc(core::mem::size_of::<ProxyCell>())
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let t_live = vm.root_at(saved).as_ptr().unwrap();
    let h_live = vm.root_at(saved + 1).as_ptr().unwrap();
    vm.pop_roots(saved);
    unsafe {
        let cell = vm.heap.ptr_to_raw(ptr) as *mut ProxyCell;
        (*cell).header = CellHeader::new(CellKind::Proxy, 0, callable_flag, 0);
        (*cell).target = t_live;
        (*cell).handler = h_live;
    }
    Ok(ptr)
}

fn proxy_parts(vm: &mut Vm, proxy_ptr: HeapPtr32) -> Result<(HeapPtr32, HeapPtr32), Value> {
    let (revoked, target, handler) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(proxy_ptr) as *const ProxyCell);
        (c.header.extra, c.target, c.handler)
    };
    if revoked != 0 || target.is_null() || handler.is_null() {
        return Err(vm.make_type_error("Cannot perform operation on a proxy that has been revoked"));
    }
    Ok((target, handler))
}

fn key_val_from_atom(vm: &mut Vm, atom: u32) -> Result<Value, Value> {
    let name = vm.roots.atoms.get_str(atom).to_string();
    if let Some(sym) = parse_symbol_prop_key(&name) {
        return Ok(Value::from_symbol(sym));
    }
    let p = vm.alloc_str(&name).map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(p))
}

pub fn proxy_get(vm: &mut Vm, proxy_ptr: HeapPtr32, atom: u32, receiver: Value) -> Result<Value, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    vm.push_root(receiver);
    let a_get = vm.roots.atoms.intern("get");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_get);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        vm.pop_roots(saved);
        return Ok(get_prop_by_atom(vm, t, atom));
    }
    let tr = vm.push_root(trap);
    let key_v = key_val_from_atom(vm, atom)?;
    let res = vm.call_value(
        vm.root_at(tr),
        vm.root_at(saved + 1),
        &[vm.root_at(saved), key_v, vm.root_at(saved + 2)],
    )?;
    vm.pop_roots(saved);
    Ok(res)
}

pub fn proxy_set(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    atom: u32,
    val: Value,
    receiver: Value,
) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    vm.push_root(val);
    vm.push_root(receiver);
    let a_set = vm.roots.atoms.intern("set");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_set);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        let v = vm.root_at(saved + 2);
        vm.pop_roots(saved);
        return match put_prop_with_ic(vm, t, atom, v, None) {
            Ok(()) => Ok(true),
            Err(e) => Err(e),
        };
    }
    let tr = vm.push_root(trap);
    let key_v = key_val_from_atom(vm, atom)?;
    let res = vm.call_value(
        vm.root_at(tr),
        vm.root_at(saved + 1),
        &[vm.root_at(saved), key_v, vm.root_at(saved + 2), vm.root_at(saved + 3)],
    )?;
    let ok = unsafe { value_to_bool(vm.heap.cage_base(), res) };
    // Enforce frozen invariant on target!
    let t_ptr = vm.root_at(saved).as_ptr().unwrap();
    if ok && is_object_frozen(vm, t_ptr) {
        let existing = get_prop_by_atom(vm, vm.root_at(saved), atom);
        if !same_value(vm, existing, vm.root_at(saved + 2)) {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("'set' on proxy: trap returned truish for non-writable frozen property"));
        }
    }
    vm.pop_roots(saved);
    Ok(ok)
}

pub fn proxy_has(vm: &mut Vm, proxy_ptr: HeapPtr32, atom: u32) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    let a_has = vm.roots.atoms.intern("has");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_has);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        vm.pop_roots(saved);
        return Ok(has_prop_by_atom(vm, t, atom));
    }
    let tr = vm.push_root(trap);
    let key_v = key_val_from_atom(vm, atom)?;
    let res = vm.call_value(vm.root_at(tr), vm.root_at(saved + 1), &[vm.root_at(saved), key_v])?;
    let ok = unsafe { value_to_bool(vm.heap.cage_base(), res) };
    vm.pop_roots(saved);
    Ok(ok)
}

pub fn proxy_delete(vm: &mut Vm, proxy_ptr: HeapPtr32, atom: u32) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    let a_del = vm.roots.atoms.intern("deleteProperty");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_del);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        vm.pop_roots(saved);
        return Ok(delete_prop_by_atom(vm, t, atom));
    }
    let tr = vm.push_root(trap);
    let key_v = key_val_from_atom(vm, atom)?;
    let res = vm.call_value(vm.root_at(tr), vm.root_at(saved + 1), &[vm.root_at(saved), key_v])?;
    let ok = unsafe { value_to_bool(vm.heap.cage_base(), res) };
    let t_ptr = vm.root_at(saved).as_ptr().unwrap();
    if ok && is_object_frozen(vm, t_ptr) && has_prop_by_atom(vm, vm.root_at(saved), atom) {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("'deleteProperty' on proxy: trap returned truish for non-configurable property"));
    }
    vm.pop_roots(saved);
    Ok(ok)
}

pub fn proxy_apply(vm: &mut Vm, proxy_ptr: HeapPtr32, this_arg: Value, args: &[Value]) -> Result<Value, Value> {
    if !is_callable(vm, Value::from_object(proxy_ptr)) {
        return Err(vm.make_type_error("value is not a function"));
    }
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let saved = vm.push_root(Value::from_object(target));
    vm.push_root(Value::from_object(handler));
    vm.push_root(this_arg);
    let args_base = vm.roots.handles.len();
    for &a in args {
        vm.push_root(a);
    }
    let a_apply = vm.roots.atoms.intern("apply");
    let trap = get_prop_by_atom(vm, vm.root_at(saved + 1), a_apply);
    if trap.is_undefined() || trap.is_null() {
        let t = vm.root_at(saved);
        let th = vm.root_at(saved + 2);
        let live_args: Vec<Value> = (0..args.len()).map(|i| vm.root_at(args_base + i)).collect();
        vm.pop_roots(saved);
        return vm.call_value(t, th, &live_args);
    }
    let tr = vm.push_root(trap);
    let arr = alloc_array(vm, args.len(), ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let ar = vm.push_root(Value::from_object(arr));
    for i in 0..args.len() {
        array_push(vm, vm.root_at(ar).as_ptr().unwrap(), vm.root_at(args_base + i))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    }
    let res = vm.call_value(
        vm.root_at(tr),
        vm.root_at(saved + 1),
        &[vm.root_at(saved), vm.root_at(saved + 2), vm.root_at(ar)],
    )?;
    vm.pop_roots(saved);
    Ok(res)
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
    let saved = vm.push_root(Value::from_object(p));
    let rev_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "revoke", u32::MAX)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let p_live = vm.root_at(saved).as_ptr().unwrap();
    vm.attach_bound_callback(rev_fn, BoundCallback::ProxyRevoke { proxy: p_live });
    let rr = vm.push_root(Value::from_object(rev_fn));
    let op = vm.roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(vm, op, 2).map_err(|_| vm.make_range_error("Out of memory"))?;
    let or = vm.push_root(Value::from_object(obj));
    let a_p = vm.roots.atoms.intern("proxy");
    let a_r = vm.roots.atoms.intern("revoke");
    put_own_prop_unchecked(vm, vm.root_at(or).as_ptr().unwrap(), a_p, vm.root_at(saved))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(or).as_ptr().unwrap(), a_r, vm.root_at(rr))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(or);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn prop_key_to_atom(vm: &mut Vm, key: Value) -> u32 {
    if let Some(sym) = key.as_symbol() {
        return vm.roots.atoms.intern(&symbol_to_prop_key(sym));
    }
    if key.is_string() {
        let (raw, is_two_byte, _, _) =
            unsafe { crate::string::string_parts(vm.heap.cage_base(), key.as_ptr().unwrap()) };
        if !is_two_byte && crate::string::is_all_ascii(raw) {
            let s = unsafe { core::str::from_utf8_unchecked(raw) };
            return vm.roots.atoms.intern(s);
        }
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
            let atom = prop_key_to_atom(vm, key);
            if is_proxy(vm, target) {
                let recv = args.get(2).copied().unwrap_or(target);
                return proxy_get(vm, target.as_ptr().unwrap(), atom, recv);
            }
            crate::object::get_prop_result(vm, target, atom, None)
        }
        1 => {
            // Reflect.set(target, prop, value, receiver?)
            let val = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            let atom = prop_key_to_atom(vm, key);
            if is_proxy(vm, target) {
                let recv = args.get(3).copied().unwrap_or(target);
                return Ok(Value::from_bool(proxy_set(vm, target.as_ptr().unwrap(), atom, val, recv)?));
            }
            let ptr = target.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() == Some(CellKind::TypedArray) {
                if let Ok(idx) = vm.roots.atoms.get_str(atom).parse::<usize>() {
                    if idx < hdr.extra as usize {
                        crate::typed_array::typed_array_set(vm, ptr, idx, val);
                    }
                    return Ok(Value::TRUE);
                }
            }
            Ok(Value::from_bool(put_prop_with_ic(vm, target, atom, val, None).is_ok()))
        }
        2 => {
            // Reflect.has(target, prop)
            let atom = prop_key_to_atom(vm, key);
            if is_proxy(vm, target) {
                return Ok(Value::from_bool(proxy_has(vm, target.as_ptr().unwrap(), atom)?));
            }
            Ok(Value::from_bool(has_prop_by_atom(vm, target, atom)))
        }
        3 => {
            // Reflect.deleteProperty(target, prop)
            let atom = prop_key_to_atom(vm, key);
            if is_proxy(vm, target) {
                return Ok(Value::from_bool(proxy_delete(vm, target.as_ptr().unwrap(), atom)?));
            }
            Ok(Value::from_bool(delete_prop_by_atom(vm, target, atom)))
        }
        4 => {
            // Reflect.apply(target, thisArg, argList)
            let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let list = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            let saved = vm.push_root(target);
            vm.push_root(this_arg);
            let call_args = match crate::builtins::create_list_from_array_like(vm, list) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            let t_live = vm.root_at(saved);
            let this_live = vm.root_at(saved + 1);
            vm.pop_roots(saved);
            vm.call_value(t_live, this_live, &call_args)
        }
        5 => {
            // Reflect.getPrototypeOf(target)
            let p = prototype_of(vm, target);
            Ok(if p.is_null() {
                Value::NULL
            } else {
                Value::from_object(p)
            })
        }
        6 => {
            // Reflect.ownKeys(target) — own string keys (indices asc, then insertion) + own symbols
            let saved = vm.push_root(target);
            let names = crate::descriptor::collect_own_property_names(vm, target);
            let arr = alloc_array(vm, names.len().max(4), ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let ar = vm.push_root(Value::from_object(arr));
            for name in names {
                let sp = vm
                    .alloc_str(&name)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                array_push(vm, vm.root_at(ar).as_ptr().unwrap(), Value::from_string(sp))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            let ptr = vm.root_at(saved).as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() == Some(CellKind::Object) {
                let props = vm.shapes.own_keys_in_order(hdr.extra);
                for (atom, _) in props {
                    let name = vm.roots.atoms.get_str(atom);
                    if name.starts_with(PRIVATE_KEY_PREFIX) {
                        continue;
                    }
                    if let Some(sym) = parse_symbol_prop_key(name) {
                        array_push(
                            vm,
                            vm.root_at(ar).as_ptr().unwrap(),
                            Value::from_symbol(sym),
                        )
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                    }
                }
            }
            let _ = read_own_slot;
            let out = vm.root_at(ar);
            vm.pop_roots(saved);
            Ok(out)
        }
        7 => crate::es2024_ops::builtin_reflect_construct(vm, args),
        _ => Ok(Value::UNDEFINED),
    }
}
