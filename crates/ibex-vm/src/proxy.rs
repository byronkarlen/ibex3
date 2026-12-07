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

/// ES2024 `GetMethod(handler, trapName)`: propagates getter throws and throws TypeError if non-callable.
fn get_trap_atom(vm: &mut Vm, handler: Value, atom: u32, name: &str) -> Result<Option<Value>, Value> {
    let trap = get_prop_result(vm, handler, atom, None)?;
    if trap.is_undefined() || trap.is_null() {
        return Ok(None);
    }
    if !is_callable(vm, trap) {
        return Err(vm.make_type_error(&format!("Proxy '{name}' trap is not a function")));
    }
    Ok(Some(trap))
}

fn get_trap(vm: &mut Vm, handler: Value, name: &str) -> Result<Option<Value>, Value> {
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

fn target_is_extensible(vm: &mut Vm, target: Value) -> Result<bool, Value> {
    if is_proxy(vm, target) {
        return proxy_is_extensible(vm, target.as_ptr().unwrap());
    }
    Ok(is_object_extensible(vm, target.as_ptr().unwrap()))
}

fn target_get_proto(vm: &mut Vm, target: Value) -> Result<Value, Value> {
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

fn target_get_own_desc(vm: &mut Vm, target: Value, key_val: Value) -> Result<Value, Value> {
    crate::descriptor::builtin_get_own_property_descriptor(vm, target, key_val)
}

fn desc_prop_bool(vm: &mut Vm, desc: Value, name: &str) -> bool {
    let a = vm.roots.atoms.intern(name);
    let v = get_prop_by_atom(vm, desc, a);
    unsafe { value_to_bool(vm.heap.cage_base(), v) }
}

fn desc_has_prop(vm: &mut Vm, desc: Value, name: &str) -> bool {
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
fn check_non_config_desc_compatible(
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
                    && let Some(n) = crate::typed_array_es2024::canonical_numeric_index_string(scope.vm_ref().roots.atoms.get_str(atom))
                {
                    if cur == scope.get(h_r) {
                        let v2 = scope.get(h_v);
                        crate::typed_array_es2024::ta_put_prop(scope.vm(), cur_ptr, atom, v2)?;
                        return Ok(Value::TRUE);
                    }
                    if crate::typed_array_es2024::valid_ta_index(scope.vm_ref(), cur_ptr, n).is_none() { return Ok(Value::TRUE); }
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
            Ok(Value::from_bool(delete_prop_by_atom(scope.vm(), tv, atom)))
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
