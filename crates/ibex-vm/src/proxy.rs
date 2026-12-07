//! ES2024 `Proxy`, `Proxy.revocable`, and `Reflect.*` runtime implementation.
//!
//! Covers all 13 ECMAScript Proxy internal-method traps (`get`, `set`, `has`, `deleteProperty`,
//! `apply`, `construct`, `ownKeys`, `getOwnPropertyDescriptor`, `defineProperty`,
//! `getPrototypeOf`, `setPrototypeOf`, `isExtensible`, `preventExtensions`) with ES2024
//! invariant enforcement. Checked exclusively on slow paths; 0% overhead on normal PICs.
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — Proxy & Reflect

use crate::array::{array_get, array_len};
use crate::builtins::BuiltinId;
use crate::collections::same_value;
use crate::descriptor::{is_object_extensible, prevent_extensions};
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_push, delete_prop_by_atom,
    get_prop_by_atom, get_prop_result, has_prop_by_atom, prototype_of, put_own_prop_unchecked,
    set_prototype_of,
};
use crate::string::value_to_bool;
use crate::vm::{BoundCallback, Vm};
use ibex_heap::{CellHeader, CellKind, ElementsKind, ProxyCell};
use ibex_value::{HeapPtr32, Value};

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
            Some(CellKind::Object) if p == vm.roots.intrinsics.function_proto => return true,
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
        return Err(
            vm.make_type_error("Cannot create proxy with a non-object as target or handler")
        );
    }
    let callable_flag = u16::from(is_callable(vm, target));
    let mut scope = vm.root_scope();
    let h_t = scope.root(target);
    let h_h = scope.root(handler);
    let ptr = scope
        .vm()
        .alloc_gc(core::mem::size_of::<ProxyCell>())
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let t_live = scope.get_ptr(h_t);
    let h_live = scope.get_ptr(h_h);
    unsafe {
        let cell = scope.vm_ref().heap.ptr_to_raw(ptr) as *mut ProxyCell;
        (*cell).header = CellHeader::new(CellKind::Proxy, 0, callable_flag, 0);
        (*cell).target = t_live;
        (*cell).handler = h_live;
    }
    Ok(ptr)
}

pub(super) fn proxy_parts(vm: &mut Vm, proxy_ptr: HeapPtr32) -> Result<(HeapPtr32, HeapPtr32), Value> {
    let (revoked, target, handler) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(proxy_ptr) as *const ProxyCell);
        (c.header.extra, c.target, c.handler)
    };
    if revoked != 0 || target.is_null() || handler.is_null() {
        return Err(vm.make_type_error("Cannot perform operation on a proxy that has been revoked"));
    }
    Ok((target, handler))
}

/// ES2024 `GetMethod(handler, trapName)`: propagates getter throws and throws TypeError if non-callable.
pub(super) fn get_trap_atom(vm: &mut Vm, handler: Value, atom: u32, name: &str) -> Result<Option<Value>, Value> {
    let trap = get_prop_result(vm, handler, atom, None)?;
    if trap.is_undefined() || trap.is_null() {
        return Ok(None);
    }
    if !is_callable(vm, trap) {
        return Err(vm.make_type_error(&format!("Proxy '{name}' trap is not a function")));
    }
    Ok(Some(trap))
}

pub(super) fn get_trap(vm: &mut Vm, handler: Value, name: &str) -> Result<Option<Value>, Value> {
    let a = vm.roots.atoms.intern(name);
    get_trap_atom(vm, handler, a, name)
}

pub(crate) fn key_val_from_atom(vm: &mut Vm, atom: u32) -> Result<Value, Value> {
    if let Some(sym) = vm.roots.atoms.symbol_for_atom(atom) {
        return Ok(Value::from_symbol(sym));
    }
    let p = vm
        .get_atom_str_cell(atom)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(p))
}

pub(super) fn target_is_extensible(vm: &mut Vm, target: Value) -> Result<bool, Value> {
    if is_proxy(vm, target) {
        return proxy_is_extensible(vm, target.as_ptr().unwrap());
    }
    Ok(is_object_extensible(vm, target.as_ptr().unwrap()))
}

pub(super) fn target_get_proto(vm: &mut Vm, target: Value) -> Result<Value, Value> {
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

pub(super) fn target_get_own_desc(vm: &mut Vm, target: Value, key_val: Value) -> Result<Value, Value> {
    crate::descriptor::builtin_get_own_property_descriptor(vm, target, key_val)
}

pub(super) fn desc_prop_bool(vm: &mut Vm, desc: Value, name: &str) -> bool {
    let a = vm.roots.atoms.intern(name);
    let v = get_prop_by_atom(vm, desc, a);
    unsafe { value_to_bool(vm.heap.cage_base(), v) }
}

pub(super) fn desc_has_prop(vm: &mut Vm, desc: Value, name: &str) -> bool {
    let a = vm.roots.atoms.intern(name);
    has_prop_by_atom(vm, desc, a)
}

/// ES2024 §10.5.8 `[[Get]](P, Receiver)`
pub fn proxy_get(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    atom: u32,
    receiver: Value,
) -> Result<Value, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let h_r = scope.root(receiver);
    let h_val = scope.get(h_h);
    let a_get = scope.vm_ref().wk.get;
    let Some(trap) = get_trap_atom(scope.vm(), h_val, a_get, "get")? else {
        let t = scope.get(h_t);
        let r = scope.get(h_r);
        if is_proxy(scope.vm_ref(), t) {
            return proxy_get(scope.vm(), t.as_ptr().unwrap(), atom, r);
        }
        let kv = key_val_from_atom(scope.vm(), atom)?;
        let t = scope.get(h_t);
        let r = scope.get(h_r);
        return builtin_reflect(scope.vm(), 0, &[t, kv, r]);
    };
    let h_trap = scope.root(trap);
    let hv_cache = scope.get(h_h);
    crate::object_fast::record_proxy_get_handler_shape(scope.vm(), hv_cache, trap);
    let key_v = key_val_from_atom(scope.vm(), atom)?;
    let h_key = scope.root(key_v);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let rv = scope.get(h_r);
    let res = scope.vm().call_value(tr, hv, &[tv, kv, rv])?;
    let h_res = scope.root(res);
    // Invariant checks against target own property descriptor (zero-alloc fast path for Object/Array).
    let (tv, rv_res) = (scope.get(h_t), scope.get(h_res));
    if crate::object_fast::check_proxy_get_fast(scope.vm(), tv, atom, rv_res)? {
        return Ok(scope.get(h_res));
    }
    let kv = scope.get(h_key);
    let td = target_get_own_desc(scope.vm(), tv, kv)?;
    if td.is_object() {
        let h_td = scope.root(td);
        let configurable = desc_prop_bool(scope.vm(), td, "configurable");
        if !configurable {
            let td = scope.get(h_td);
            let is_acc =
                desc_has_prop(scope.vm(), td, "get") || desc_has_prop(scope.vm(), td, "set");
            if !is_acc {
                let writable = desc_prop_bool(scope.vm(), td, "writable");
                if !writable {
                    let a_val = scope.vm().roots.atoms.intern("value");
                    let tval = get_prop_by_atom(scope.vm(), td, a_val);
                    let r = scope.get(h_res);
                    if !same_value(scope.vm_ref(), r, tval) {
                        return Err(scope.vm().make_type_error(
                            "'get' on proxy: property is read-only and non-configurable",
                        ));
                    }
                }
            } else {
                let a_get = scope.vm().roots.atoms.intern("get");
                let tget = get_prop_by_atom(scope.vm(), td, a_get);
                if tget.is_undefined() && !scope.get(h_res).is_undefined() {
                    return Err(scope.vm().make_type_error(
                        "'get' on proxy: non-configurable accessor has undefined getter",
                    ));
                }
            }
        }
    }
    Ok(scope.get(h_res))
}

/// ES2024 §10.5.9 `[[Set]](P, V, Receiver)`
pub fn proxy_set(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    atom: u32,
    val: Value,
    receiver: Value,
) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let h_v = scope.root(val);
    let h_r = scope.root(receiver);
    let hv = scope.get(h_h);
    let a_set = scope.vm_ref().wk.set;
    let Some(trap) = get_trap_atom(scope.vm(), hv, a_set, "set")? else {
        let tv = scope.get(h_t);
        let vv = scope.get(h_v);
        let rv = scope.get(h_r);
        if is_proxy(scope.vm_ref(), tv) {
            return proxy_set(scope.vm(), tv.as_ptr().unwrap(), atom, vv, rv);
        }
        let kv = key_val_from_atom(scope.vm(), atom)?;
        let tv = scope.get(h_t);
        let vv = scope.get(h_v);
        let rv = scope.get(h_r);
        let ok = builtin_reflect(scope.vm(), 1, &[tv, kv, vv, rv])?;
        return Ok(ok.as_bool().unwrap_or(false));
    };
    let h_trap = scope.root(trap);
    let hv_cache = scope.get(h_h);
    crate::fast_paths_w21::record_proxy_set_handler_shape(scope.vm(), hv_cache, trap);
    let key_v = key_val_from_atom(scope.vm(), atom)?;
    let h_key = scope.root(key_v);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let vv = scope.get(h_v);
    let rv = scope.get(h_r);
    let res = scope.vm().call_value(tr, hv, &[tv, kv, vv, rv])?;
    let ok = unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), res) };
    if !ok {
        return Ok(false);
    }
    let (tv, kv, vv_chk) = (scope.get(h_t), scope.get(h_key), scope.get(h_v));
    verify_proxy_set_invariants(scope.vm(), tv, atom, kv, vv_chk)?;
    Ok(true)
}

/// ES2024 §10.5.9 steps 11–12 post-trap invariant check for `Proxy [[Set]]`.
pub(crate) fn verify_proxy_set_invariants(
    vm: &mut Vm,
    target: Value,
    atom: u32,
    key: Value,
    val: Value,
) -> Result<(), Value> {
    let mut scope = vm.root_scope();
    let h_t = scope.root(target);
    let h_k = scope.root(key);
    let h_v = scope.root(val);
    if crate::object_fast::check_proxy_set_fast(scope.vm(), target, atom, val)? {
        return Ok(());
    }
    let (tv, kv) = (scope.get(h_t), scope.get(h_k));
    let td = target_get_own_desc(scope.vm(), tv, kv)?;
    if td.is_object() {
        let h_td = scope.root(td);
        if !desc_prop_bool(scope.vm(), td, "configurable") {
            let td = scope.get(h_td);
            let is_acc = desc_has_prop(scope.vm(), td, "get") || desc_has_prop(scope.vm(), td, "set");
            if !is_acc {
                if !desc_prop_bool(scope.vm(), td, "writable") {
                    let a_val = scope.vm().roots.atoms.intern("value");
                    let tval = get_prop_by_atom(scope.vm(), td, a_val);
                    let vv = scope.get(h_v);
                    if !same_value(scope.vm_ref(), vv, tval) {
                        return Err(scope.vm().make_type_error(
                            "'set' on proxy: trap returned truish for non-writable non-configurable property",
                        ));
                    }
                }
            } else {
                let a_set = scope.vm().roots.atoms.intern("set");
                if get_prop_by_atom(scope.vm(), td, a_set).is_undefined() {
                    return Err(scope.vm().make_type_error(
                        "'set' on proxy: trap returned truish for non-configurable accessor with undefined setter",
                    ));
                }
            }
        }
    }
    Ok(())
}

/// ES2024 §10.5.7 `[[HasProperty]](P)`
pub fn proxy_has(vm: &mut Vm, proxy_ptr: HeapPtr32, atom: u32) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "has")? else {
        let tv = scope.get(h_t);
        if is_proxy(scope.vm_ref(), tv) {
            return proxy_has(scope.vm(), tv.as_ptr().unwrap(), atom);
        }
        return Ok(has_prop_by_atom(scope.vm(), tv, atom));
    };
    let h_trap = scope.root(trap);
    let key_v = key_val_from_atom(scope.vm(), atom)?;
    let h_key = scope.root(key_v);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let res = scope.vm().call_value(tr, hv, &[tv, kv])?;
    let ok = unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), res) };
    if !ok {
        let tv = scope.get(h_t);
        let kv = scope.get(h_key);
        let td = target_get_own_desc(scope.vm(), tv, kv)?;
        if td.is_object() {
            let configurable = desc_prop_bool(scope.vm(), td, "configurable");
            if !configurable {
                return Err(scope.vm().make_type_error(
                    "'has' on proxy: trap returned falsish for non-configurable property",
                ));
            }
            let tv = scope.get(h_t);
            if !target_is_extensible(scope.vm(), tv)? {
                return Err(scope.vm().make_type_error(
                    "'has' on proxy: trap returned falsish for own property of non-extensible target",
                ));
            }
        }
    }
    Ok(ok)
}

/// ES2024 §10.5.10 `[[Delete]](P)`
pub fn proxy_delete(vm: &mut Vm, proxy_ptr: HeapPtr32, atom: u32) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "deleteProperty")? else {
        let tv = scope.get(h_t);
        if is_proxy(scope.vm_ref(), tv) {
            return proxy_delete(scope.vm(), tv.as_ptr().unwrap(), atom);
        }
        return Ok(delete_prop_by_atom(scope.vm(), tv, atom));
    };
    let h_trap = scope.root(trap);
    let key_v = key_val_from_atom(scope.vm(), atom)?;
    let h_key = scope.root(key_v);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let res = scope.vm().call_value(tr, hv, &[tv, kv])?;
    let ok = unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), res) };
    if !ok {
        return Ok(false);
    }
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let td = target_get_own_desc(scope.vm(), tv, kv)?;
    if td.is_object() {
        let configurable = desc_prop_bool(scope.vm(), td, "configurable");
        if !configurable {
            return Err(scope.vm().make_type_error(
                "'deleteProperty' on proxy: trap returned truish for non-configurable property",
            ));
        }
        let tv = scope.get(h_t);
        if !target_is_extensible(scope.vm(), tv)? {
            return Err(scope.vm().make_type_error(
                "'deleteProperty' on proxy: trap returned truish for own property of non-extensible target",
            ));
        }
    }
    Ok(true)
}

/// ES2024 §10.5.12 `[[Call]](thisArgument, argumentsList)`
pub fn proxy_apply(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    this_arg: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if !is_callable(vm, Value::from_object(proxy_ptr)) {
        return Err(vm.make_type_error("value is not a function"));
    }
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let h_this = scope.root(this_arg);
    let h_args = scope.root_slice(args);
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "apply")? else {
        let tv = scope.get(h_t);
        let th = scope.get(h_this);
        let live_args = scope.slice_to_vec(h_args);
        return scope.vm().call_value(tv, th, &live_args);
    };
    let h_trap = scope.root(trap);
    let arr = alloc_array(scope.vm(), args.len().max(2), ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_arr = scope.root(Value::from_object(arr));
    for i in 0..scope.slice_len(h_args) {
        let a = scope.get_ptr(h_arr);
        let v = scope.slice_get(h_args, i);
        array_push(scope.vm(), a, v).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let th = scope.get(h_this);
    let av = scope.get(h_arr);
    scope.vm().call_value(tr, hv, &[tv, th, av])
}

/// ES2024 §10.5.13 `[[Construct]](argumentsList, newTarget)`
pub fn proxy_construct(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    args: &[Value],
    new_target: Value,
) -> Result<Value, Value> {
    if !crate::es2024_ops::is_constructor(vm, Value::from_object(proxy_ptr)) {
        return Err(vm.make_type_error("Proxy target is not a constructor"));
    }
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let h_nt = scope.root(new_target);
    let h_args = scope.root_slice(args);
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "construct")? else {
        let arr = alloc_array(scope.vm(), args.len().max(2), ElementsKind::PackedValues)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_arr = scope.root(Value::from_object(arr));
        for i in 0..scope.slice_len(h_args) {
            let a = scope.get_ptr(h_arr);
            let v = scope.slice_get(h_args, i);
            array_push(scope.vm(), a, v)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        }
        let tv = scope.get(h_t);
        let av = scope.get(h_arr);
        let nt = scope.get(h_nt);
        return crate::es2024_ops::builtin_reflect_construct(scope.vm(), &[tv, av, nt]);
    };
    let h_trap = scope.root(trap);
    let arr = alloc_array(scope.vm(), args.len().max(2), ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_arr = scope.root(Value::from_object(arr));
    for i in 0..scope.slice_len(h_args) {
        let a = scope.get_ptr(h_arr);
        let v = scope.slice_get(h_args, i);
        array_push(scope.vm(), a, v).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let av = scope.get(h_arr);
    let nt = scope.get(h_nt);
    let res = scope.vm().call_value(tr, hv, &[tv, av, nt])?;
    if !res.is_object() {
        return Err(scope
            .vm()
            .make_type_error("'construct' on proxy: trap returned non-object"));
    }
    Ok(res)
}

/// ES2024 §10.5.1 `[[GetPrototypeOf]]()`
pub fn proxy_get_proto(vm: &mut Vm, proxy_ptr: HeapPtr32) -> Result<Value, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "getPrototypeOf")? else {
        let tv = scope.get(h_t);
        return target_get_proto(scope.vm(), tv);
    };
    let h_trap = scope.root(trap);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let res = scope.vm().call_value(tr, hv, &[tv])?;
    if !res.is_object() && !res.is_null() {
        return Err(scope
            .vm()
            .make_type_error("'getPrototypeOf' on proxy: trap returned neither object nor null"));
    }
    let h_res = scope.root(res);
    let tv = scope.get(h_t);
    if !target_is_extensible(scope.vm(), tv)? {
        let tv = scope.get(h_t);
        let tp = target_get_proto(scope.vm(), tv)?;
        let rv = scope.get(h_res);
        if !same_value(scope.vm_ref(), rv, tp) {
            return Err(scope.vm().make_type_error(
                "'getPrototypeOf' on proxy: proxy target is non-extensible and trap did not return its actual prototype",
            ));
        }
    }
    Ok(scope.get(h_res))
}

/// ES2024 §10.5.2 `[[SetPrototypeOf]](V)`
pub fn proxy_set_proto(vm: &mut Vm, proxy_ptr: HeapPtr32, proto: Value) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let h_p = scope.root(proto);
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "setPrototypeOf")? else {
        let tv = scope.get(h_t);
        let pv = scope.get(h_p);
        if is_proxy(scope.vm_ref(), tv) {
            return proxy_set_proto(scope.vm(), tv.as_ptr().unwrap(), pv);
        }
        let p_ptr = if pv.is_null() {
            HeapPtr32::NULL
        } else {
            pv.as_ptr().unwrap()
        };
        return Ok(set_prototype_of(scope.vm(), tv.as_ptr().unwrap(), p_ptr).is_ok());
    };
    let h_trap = scope.root(trap);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let pv = scope.get(h_p);
    let res = scope.vm().call_value(tr, hv, &[tv, pv])?;
    let ok = unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), res) };
    if !ok {
        return Ok(false);
    }
    let tv = scope.get(h_t);
    if !target_is_extensible(scope.vm(), tv)? {
        let tv = scope.get(h_t);
        let tp = target_get_proto(scope.vm(), tv)?;
        let pv = scope.get(h_p);
        if !same_value(scope.vm_ref(), pv, tp) {
            return Err(scope.vm().make_type_error(
                "'setPrototypeOf' on proxy: trap returned truish for setting a new prototype on non-extensible target",
            ));
        }
    }
    Ok(true)
}

/// ES2024 §10.5.3 `[[IsExtensible]]()`
pub fn proxy_is_extensible(vm: &mut Vm, proxy_ptr: HeapPtr32) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "isExtensible")? else {
        let tv = scope.get(h_t);
        return target_is_extensible(scope.vm(), tv);
    };
    let h_trap = scope.root(trap);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let res = scope.vm().call_value(tr, hv, &[tv])?;
    let ok = unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), res) };
    let tv = scope.get(h_t);
    let target_ext = target_is_extensible(scope.vm(), tv)?;
    if ok != target_ext {
        return Err(scope.vm().make_type_error(
            "'isExtensible' on proxy: trap result does not reflect extensibility of proxy target",
        ));
    }
    Ok(ok)
}

/// ES2024 §10.5.4 `[[PreventExtensions]]()`
pub fn proxy_prevent_extensions(vm: &mut Vm, proxy_ptr: HeapPtr32) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "preventExtensions")? else {
        let tv = scope.get(h_t);
        if is_proxy(scope.vm_ref(), tv) {
            return proxy_prevent_extensions(scope.vm(), tv.as_ptr().unwrap());
        }
        prevent_extensions(scope.vm(), tv.as_ptr().unwrap());
        return Ok(true);
    };
    let h_trap = scope.root(trap);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let res = scope.vm().call_value(tr, hv, &[tv])?;
    let ok = unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), res) };
    if ok {
        let tv = scope.get(h_t);
        if target_is_extensible(scope.vm(), tv)? {
            return Err(scope.vm().make_type_error(
                "'preventExtensions' on proxy: trap returned truish but proxy target is extensible",
            ));
        }
    }
    Ok(ok)
}

/// ES2024 `ValidateAndApplyPropertyDescriptor` compatibility check for Proxy invariants
/// (`[[DefineOwnProperty]]` §10.5.6 and `[[GetOwnProperty]]` §10.5.5) when `targetDesc` is non-configurable.
pub(super) fn check_non_config_desc_compatible(
    vm: &mut Vm,
    desc: Value,
    td: Value,
    trap_name: &str,
) -> Result<(), Value> {
    let mut scope = vm.root_scope();
    let h_d = scope.root(desc);
    let h_td = scope.root(td);
    let dv = scope.get(h_d);
    if desc_has_prop(scope.vm(), dv, "configurable") && desc_prop_bool(scope.vm(), dv, "configurable")
    {
        return Err(scope.vm().make_type_error(&format!(
            "'{trap_name}' on proxy: incompatible configurable descriptor for non-configurable property"
        )));
    }
    let dv = scope.get(h_d);
    let tdv = scope.get(h_td);
    if desc_has_prop(scope.vm(), dv, "enumerable")
        && desc_prop_bool(scope.vm(), dv, "enumerable")
            != desc_prop_bool(scope.vm(), tdv, "enumerable")
    {
        return Err(scope.vm().make_type_error(&format!(
            "'{trap_name}' on proxy: incompatible enumerable descriptor for non-configurable property"
        )));
    }
    let dv = scope.get(h_d);
    let tdv = scope.get(h_td);
    let d_is_acc = desc_has_prop(scope.vm(), dv, "get") || desc_has_prop(scope.vm(), dv, "set");
    let d_is_data =
        desc_has_prop(scope.vm(), dv, "value") || desc_has_prop(scope.vm(), dv, "writable");
    let t_is_acc = desc_has_prop(scope.vm(), tdv, "get") || desc_has_prop(scope.vm(), tdv, "set");
    if (d_is_acc || d_is_data) && (d_is_acc != t_is_acc) {
        return Err(scope.vm().make_type_error(&format!(
            "'{trap_name}' on proxy: accessor/data kind mismatch for non-configurable property"
        )));
    }
    if !t_is_acc {
        let tdv = scope.get(h_td);
        let t_writable = desc_prop_bool(scope.vm(), tdv, "writable");
        if !t_writable {
            let dv = scope.get(h_d);
            if desc_has_prop(scope.vm(), dv, "writable")
                && desc_prop_bool(scope.vm(), dv, "writable")
            {
                return Err(scope.vm().make_type_error(&format!(
                    "'{trap_name}' on proxy: incompatible writable descriptor for non-configurable property"
                )));
            }
            let dv = scope.get(h_d);
            if desc_has_prop(scope.vm(), dv, "value") {
                let a_val = scope.vm().roots.atoms.intern("value");
                let d_val = get_prop_by_atom(scope.vm(), dv, a_val);
                let tdv = scope.get(h_td);
                let t_val = get_prop_by_atom(scope.vm(), tdv, a_val);
                if !same_value(scope.vm_ref(), d_val, t_val) {
                    return Err(scope.vm().make_type_error(&format!(
                        "'{trap_name}' on proxy: incompatible value for non-writable non-configurable property"
                    )));
                }
            }
        }
    } else {
        let dv = scope.get(h_d);
        if desc_has_prop(scope.vm(), dv, "get") {
            let a_get = scope.vm().roots.atoms.intern("get");
            let d_get = get_prop_by_atom(scope.vm(), dv, a_get);
            let tdv = scope.get(h_td);
            let t_get = get_prop_by_atom(scope.vm(), tdv, a_get);
            if !same_value(scope.vm_ref(), d_get, t_get) {
                return Err(scope.vm().make_type_error(&format!(
                    "'{trap_name}' on proxy: incompatible getter for non-configurable accessor"
                )));
            }
        }
        let dv = scope.get(h_d);
        if desc_has_prop(scope.vm(), dv, "set") {
            let a_set = scope.vm().roots.atoms.intern("set");
            let d_set = get_prop_by_atom(scope.vm(), dv, a_set);
            let tdv = scope.get(h_td);
            let t_set = get_prop_by_atom(scope.vm(), tdv, a_set);
            if !same_value(scope.vm_ref(), d_set, t_set) {
                return Err(scope.vm().make_type_error(&format!(
                    "'{trap_name}' on proxy: incompatible setter for non-configurable accessor"
                )));
            }
        }
    }
    Ok(())
}

/// ES2024 §10.5.6 `[[DefineOwnProperty]](P, Desc)`
pub fn proxy_define_property(
    vm: &mut Vm,
    proxy_ptr: HeapPtr32,
    key: Value,
    desc: Value,
) -> Result<bool, Value> {
    let (target, handler) = proxy_parts(vm, proxy_ptr)?;
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value::from_object(target));
    let h_h = scope.root(Value::from_object(handler));
    let h_desc = scope.root(desc);
    let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key)?;
    let key_v = key_val_from_atom(scope.vm(), atom)?;
    let h_key = scope.root(key_v);
    let hv = scope.get(h_h);
    let Some(trap) = get_trap(scope.vm(), hv, "defineProperty")? else {
        let tv = scope.get(h_t);
        let kv = scope.get(h_key);
        let dv = scope.get(h_desc);
        if is_proxy(scope.vm_ref(), tv) {
            return proxy_define_property(scope.vm(), tv.as_ptr().unwrap(), kv, dv);
        }
        return Ok(crate::descriptor::builtin_define_property(scope.vm(), tv, kv, dv).is_ok());
    };
    let h_trap = scope.root(trap);
    let tr = scope.get(h_trap);
    let hv = scope.get(h_h);
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let dv = scope.get(h_desc);
    let res = scope.vm().call_value(tr, hv, &[tv, kv, dv])?;
    let ok = unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), res) };
    if !ok {
        return Ok(false);
    }
    let tv = scope.get(h_t);
    let kv = scope.get(h_key);
    let td = target_get_own_desc(scope.vm(), tv, kv)?;
    let h_td = scope.root(td);
    let tv = scope.get(h_t);
    let extensible = target_is_extensible(scope.vm(), tv)?;
    let dv = scope.get(h_desc);
    let setting_non_config = desc_has_prop(scope.vm(), dv, "configurable")
        && !desc_prop_bool(scope.vm(), dv, "configurable");
    let td = scope.get(h_td);
    if td.is_undefined() {
        if !extensible {
            return Err(scope.vm().make_type_error(
                "'defineProperty' on proxy: trap returned truish for adding property to non-extensible target",
            ));
        }
        if setting_non_config {
            return Err(scope.vm().make_type_error(
                "'defineProperty' on proxy: trap returned truish for defining non-configurable property that does not exist on target",
            ));
        }
    } else {
        let t_config = desc_prop_bool(scope.vm(), td, "configurable");
        if setting_non_config && t_config {
            return Err(scope.vm().make_type_error(
                "'defineProperty' on proxy: trap returned truish for defining non-configurable property that is configurable on target",
            ));
        }
        if !t_config {
            let dv = scope.get(h_desc);
            let td = scope.get(h_td);
            check_non_config_desc_compatible(scope.vm(), dv, td, "defineProperty")?;
            // ES2024 §10.5.6 step 16.c: non-configurable writable target cannot be redefined
            // with `writable: false` unless `configurable: false` was also explicitly requested.
            let dv = scope.get(h_desc);
            let td = scope.get(h_td);
            let t_is_acc =
                desc_has_prop(scope.vm(), td, "get") || desc_has_prop(scope.vm(), td, "set");
            if !setting_non_config
                && !t_is_acc
                && desc_prop_bool(scope.vm(), td, "writable")
                && desc_has_prop(scope.vm(), dv, "writable")
                && !desc_prop_bool(scope.vm(), dv, "writable")
            {
                return Err(scope.vm().make_type_error(
                    "'defineProperty' on proxy: trap returned truish for setting non-writable on non-configurable writable target property",
                ));
            }
        }
    }
    Ok(true)
}


#[path = "proxy_reflect.rs"]
mod proxy_reflect;
pub use proxy_reflect::{
    builtin_proxy_ctor, builtin_proxy_revocable, builtin_reflect, prop_key_to_atom,
    proxy_get_own_prop_desc, proxy_keys_values_entries_within, proxy_own_keys,
    proxy_own_keys_within,
};
