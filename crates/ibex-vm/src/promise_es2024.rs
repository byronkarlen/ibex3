//! Spec-exact ES2024 `Promise` capability, combinators (`all`, `race`, `allSettled`, `any`),
//! `resolve`, `reject`, `withResolvers`, and `Promise.prototype.{then, catch, finally}`.

use crate::array::{alloc_array, array_get, array_push, array_set};
use crate::builtins::BuiltinId;
use crate::collections::SYM_ITERATOR;
use crate::object::{
    alloc_native_fn, alloc_object_with_proto, get_prop_result, put_own_prop_unchecked,
};
use crate::promise::{alloc_promise, is_promise, make_resolver_pair, perform_promise_then};
use crate::proxy::is_callable;
use crate::string::value_to_bool;
use crate::vm::{BoundCallback, Vm};
use ibex_heap::ElementsKind;
use ibex_value::{HeapPtr32, Value};

pub struct PromiseCap {
    pub promise: Value,
    pub resolve: Value,
    pub reject: Value,
}

fn alloc_bound_helper(
    vm: &mut Vm,
    target_bid: BuiltinId,
    this_arg: Value,
    preset_args: &[Value],
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_arg);
    let h_preset = scope.root_slice(preset_args);
    let target = alloc_native_fn(scope.vm(), target_bid as u32, "", 0)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_tgt = scope.root(Value::from_object(target));
    let wrapper = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_wrap = scope.root(Value::from_object(wrapper));
    let tv = scope.get(h_tgt);
    let th = scope.get(h_this);
    let pa = scope.slice_to_vec(h_preset);
    let wp = scope.get_ptr(h_wrap);
    scope.vm().attach_bound_callback(
        wp,
        BoundCallback::BoundFn {
            target: tv,
            this_arg: th,
            preset_args: pa,
        },
    );
    let spec_len = match target_bid {
        BuiltinId::PromiseCapExecutor => 2.0,
        BuiltinId::PromiseFinallyHandler | BuiltinId::PromiseCombCallback => 1.0,
        _ => 0.0,
    };
    let wp = scope.get_ptr(h_wrap);
    let _ = crate::es2024_wave::def_attrs_oom(
        scope.vm(),
        wp,
        "length",
        Value::from_f64(spec_len),
        false,
        false,
        true,
    );
    Ok(scope.get(h_wrap))
}

fn require_array_ptr(vm: &mut Vm, val: Value) -> Result<HeapPtr32, Value> {
    if let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::CellHeader) };
        if hdr.kind() == Some(ibex_heap::CellKind::Array) {
            return Ok(ptr);
        }
    }
    Err(vm.make_type_error("Invalid internal promise state"))
}

/// Internal `GetCapabilitiesExecutor` (`this` = 2-element capture array `[resolve, reject]`).
pub fn builtin_promise_cap_executor(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let arr_ptr = require_array_ptr(vm, this_val)?;
    let cur0 = array_get(vm, arr_ptr, 0);
    let cur1 = array_get(vm, arr_ptr, 1);
    if !cur0.is_undefined() || !cur1.is_undefined() {
        return Err(vm.make_type_error("Promise capability executor already called"));
    }
    let res = args.first().copied().unwrap_or(Value::UNDEFINED);
    let rej = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_arr = scope.root(this_val);
    let h_res = scope.root(res);
    let h_rej = scope.root(rej);
    let ap = scope.get_ptr(h_arr);
    let rv = scope.get(h_res);
    array_set(scope.vm(), ap, 0, rv).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ap = scope.get_ptr(h_arr);
    let rjv = scope.get(h_rej);
    array_set(scope.vm(), ap, 1, rjv).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(Value::UNDEFINED)
}

/// ES2024 §27.2.1.5 `NewPromiseCapability(C)`.
pub fn new_promise_capability(vm: &mut Vm, ctor: Value) -> Result<PromiseCap, Value> {
    if !crate::es2024_ops::is_constructor(vm, ctor) {
        return Err(vm.make_type_error("Promise constructor is not a constructor"));
    }
    let default_ctor = Value::from_object(vm.roots.intrinsics.promise_ctor);
    if ctor == default_ctor {
        let mut scope = vm.root_scope();
        let p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_p = scope.root(Value::from_object(p));
        let (res, rej) = make_resolver_pair(scope.vm(), p)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        return Ok(PromiseCap {
            promise: scope.get(h_p),
            resolve: res,
            reject: rej,
        });
    }
    let mut scope = vm.root_scope();
    let h_ctor = scope.root(ctor);
    let cap_arr = alloc_array(scope.vm(), 2, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_arr = scope.root(Value::from_object(cap_arr));
    let ap = scope.get_ptr(h_arr);
    array_set(scope.vm(), ap, 0, Value::UNDEFINED)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ap = scope.get_ptr(h_arr);
    array_set(scope.vm(), ap, 1, Value::UNDEFINED)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let arr_v = scope.get(h_arr);
    let exec = alloc_bound_helper(scope.vm(), BuiltinId::PromiseCapExecutor, arr_v, &[])?;
    let h_exec = scope.root(exec);
    let c = scope.get(h_ctor);
    let ex = scope.get(h_exec);
    let promise = crate::es2024_wave2::construct_value(scope.vm(), c, &[ex])?;
    let h_p = scope.root(promise);
    let ap = scope.get_ptr(h_arr);
    let resolve = array_get(scope.vm_ref(), ap, 0);
    let reject = array_get(scope.vm_ref(), ap, 1);
    if !is_callable(scope.vm_ref(), resolve) || !is_callable(scope.vm_ref(), reject) {
        return Err(scope
            .vm()
            .make_type_error("Promise resolve or reject function is not callable"));
    }
    Ok(PromiseCap {
        promise: scope.get(h_p),
        resolve,
        reject,
    })
}

/// Fast check: `val` is a plain `PromiseCell` with unmodified prototype and no own properties.
#[inline(always)]
fn is_plain_promise_cell(vm: &Vm, val: Value) -> bool {
    if !is_promise(vm, val) {
        return false;
    }
    let ptr = val.as_ptr().unwrap();
    unsafe {
        let c = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::PromiseCell);
        c.proto == vm.roots.intrinsics.promise_proto && c.props.is_null()
    }
}

/// Fast check: `val` is a plain `ObjectCell` or `ArrayCell` guaranteed to have no `.then`
/// property on itself or its prototype chain (zero allocations, zero JS invocations).
///
/// @ref LLP 0007.017#25-dense-array-higher-order-methods-faster-objectrest--async--await-microtask-fast-path-fast_pathsrs-array_genericrs-iter_opsrs-promise_es2024rs-promisers-dispatch_fast_extrac — non-thenable plain object/array check
#[inline]
pub(crate) fn is_non_thenable_plain_object(vm: &Vm, val: Value) -> bool {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return false;
    };
    let cage = vm.heap.cage_base();
    let hdr = unsafe { *(cage.add(ptr.raw() as usize) as *const ibex_heap::CellHeader) };
    let then_atom = vm.wk.then;
    let op = vm.roots.intrinsics.object_proto;
    match hdr.kind() {
        Some(ibex_heap::CellKind::Object) => {
            let cell = unsafe { &*(cage.add(ptr.raw() as usize) as *const ibex_heap::ObjectCell) };
            if cell.proto != op && !cell.proto.is_null() {
                return false;
            }
            if vm.shapes.lookup(cell.header.extra, then_atom).is_some() {
                return false;
            }
            if !cell.proto.is_null() {
                let op_c =
                    unsafe { &*(cage.add(op.raw() as usize) as *const ibex_heap::ObjectCell) };
                if !op_c.proto.is_null()
                    || vm.shapes.lookup(op_c.header.extra, then_atom).is_some()
                {
                    return false;
                }
            }
            true
        }
        Some(ibex_heap::CellKind::Array) => {
            let arr = unsafe { &*(cage.add(ptr.raw() as usize) as *const ibex_heap::ArrayCell) };
            let ap = vm.roots.intrinsics.array_proto;
            if arr.proto != ap || !arr.props.is_null() {
                return false;
            }
            let ap_c = unsafe { &*(cage.add(ap.raw() as usize) as *const ibex_heap::ObjectCell) };
            if ap_c.proto != op || vm.shapes.lookup(ap_c.header.extra, then_atom).is_some() {
                return false;
            }
            let op_c = unsafe { &*(cage.add(op.raw() as usize) as *const ibex_heap::ObjectCell) };
            op_c.proto.is_null() && vm.shapes.lookup(op_c.header.extra, then_atom).is_none()
        }
        _ => false,
    }
}

/// Cached wrapper around [`is_non_thenable_plain_object`]: records verified non-dict plain
/// `ObjectCell` shapes in `by_val_get` under sentinel key `0xFFFF_FFFD` (`PIC_ABSENT`) for C fast paths.
///
/// @ref LLP 0007.022#21-pure-c-promiseresolve-boundcallback160--plain-object-awaitpromisethen572-callbacksrs-promisers-promise_es2024rs-dispatch_fast_w16c-dispatch_fast_w18c — non-thenable plain object shape sentinel
#[inline]
pub(crate) fn is_non_thenable_plain_object_and_cache(vm: &mut Vm, val: Value) -> bool {
    if !is_non_thenable_plain_object(vm, val) {
        return false;
    }
    if let Some(ptr) = val.as_ptr() {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::CellHeader) };
        if hdr.kind() == Some(ibex_heap::CellKind::Object)
            && hdr.extra != 0
            && !vm.shapes.is_dict(hdr.extra)
        {
            crate::pic_cache::record_by_val_get_raw(
                vm,
                hdr.extra,
                0xFFFF_FFFD,
                crate::abi::PIC_ABSENT << 24,
                0,
            );
        }
    }
    true
}

/// Allocate a freshly fulfilled `PromiseCell` for a known-non-thenable value
/// without creating resolver closures or invoking JS callbacks.
#[inline]
fn alloc_fulfilled_promise_fast(vm: &mut Vm, val: Value) -> Result<HeapPtr32, Value> {
    if let Ok(sv) = ibex_value::SmallValue::try_pack_inline(val) {
        let mut scope = vm.root_scope();
        let h_v = scope.root(val);
        let p =
            alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let v_live = scope.get(h_v);
        let sv_live = ibex_value::SmallValue::try_pack_inline(v_live).unwrap_or(sv);
        let vm_mut = scope.vm();
        unsafe {
            let cell = vm_mut.heap.ptr_to_raw(p) as *mut ibex_heap::PromiseCell;
            (*cell).header = ibex_heap::CellHeader::new(
                ibex_heap::CellKind::Promise,
                0,
                crate::promise::PROMISE_FULFILLED,
                0,
            );
            (*cell).result = sv_live;
        }
        if !vm_mut.heap.is_nursery(p) {
            vm_mut.heap.write_barrier_sv(p, sv_live);
        }
        return Ok(p);
    }
    let mut scope = vm.root_scope();
    let h_v = scope.root(val);
    let p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_p = scope.root(Value::from_object(p));
    let v_live = scope.get(h_v);
    let p_live = scope.get_ptr(h_p);
    crate::promise::settle_promise(scope.vm(), p_live, crate::promise::PROMISE_FULFILLED, v_live)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get_ptr(h_p))
}

/// ES2024 §27.2.4.7.1 `PromiseResolve(C, x)`.
///
/// @ref LLP 0007.010#3-fast-promiseresolve-promiseall-and-o1-enqueue_microtask-aux_budgetrs-shapers-object_fastrs-promise_es2024rs — direct primitive & plain-Promise Promise.resolve
pub fn builtin_promise_resolve_es2024(
    vm: &mut Vm,
    ctor: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if !ctor.is_object() {
        return Err(vm.make_type_error("Promise.resolve called on non-object"));
    }
    let x = args.first().copied().unwrap_or(Value::UNDEFINED);
    let default_ctor = Value::from_object(vm.roots.intrinsics.promise_ctor);
    if ctor == default_ctor {
        if !x.is_object() || is_non_thenable_plain_object(vm, x) {
            let p = alloc_fulfilled_promise_fast(vm, x)?;
            return Ok(Value::from_object(p));
        }
        if is_plain_promise_cell(vm, x) && crate::object_fast::is_promise_combinator_clean(vm) {
            return Ok(x);
        }
    }
    let mut scope = vm.root_scope();
    let h_c = scope.root(ctor);
    let h_x = scope.root(x);
    if is_promise(scope.vm_ref(), x) {
        let a_ctor = scope.vm().roots.atoms.intern("constructor");
        let xc = get_prop_result(scope.vm(), x, a_ctor, None)?;
        if xc == scope.get(h_c) {
            return Ok(scope.get(h_x));
        }
    }
    let c = scope.get(h_c);
    let cap = new_promise_capability(scope.vm(), c)?;
    let h_p = scope.root(cap.promise);
    let xv = scope.get(h_x);
    scope.vm().call_value(cap.resolve, Value::UNDEFINED, &[xv])?;
    Ok(scope.get(h_p))
}

/// ES2024 §27.2.4.6 `Promise.reject(r)`.
pub fn builtin_promise_reject_es2024(
    vm: &mut Vm,
    ctor: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if !ctor.is_object() {
        return Err(vm.make_type_error("Promise.reject called on non-object"));
    }
    let reason = args.first().copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_r = scope.root(reason);
    let cap = new_promise_capability(scope.vm(), ctor)?;
    let h_p = scope.root(cap.promise);
    let rv = scope.get(h_r);
    scope.vm().call_value(cap.reject, Value::UNDEFINED, &[rv])?;
    Ok(scope.get(h_p))
}

/// ES2024 §27.2.4.8 `Promise.withResolvers()`.
pub fn builtin_promise_with_resolvers_es2024(vm: &mut Vm, ctor: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let cap = new_promise_capability(scope.vm(), ctor)?;
    let h_p = scope.root(cap.promise);
    let h_res = scope.root(cap.resolve);
    let h_rej = scope.root(cap.reject);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(scope.vm(), op, 4)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_obj = scope.root(Value::from_object(obj));
    let a_p = scope.vm().roots.atoms.intern("promise");
    let a_res = scope.vm().roots.atoms.intern("resolve");
    let a_rej = scope.vm().roots.atoms.intern("reject");
    let ptr = scope.get_ptr(h_obj);
    let pv = scope.get(h_p);
    put_own_prop_unchecked(scope.vm(), ptr, a_p, pv)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ptr = scope.get_ptr(h_obj);
    let r1 = scope.get(h_res);
    put_own_prop_unchecked(scope.vm(), ptr, a_res, r1)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ptr = scope.get_ptr(h_obj);
    let r2 = scope.get(h_rej);
    put_own_prop_unchecked(scope.vm(), ptr, a_rej, r2)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_obj))
}

/// ES2024 §27.2.5.4 `Promise.prototype.then(onFulfilled, onRejected)` with `SpeciesConstructor`.
pub fn builtin_promise_then_es2024(
    vm: &mut Vm,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if !is_promise(vm, this) {
        return Err(vm.make_type_error("Promise.prototype.then called on non-Promise"));
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this);
    let h_f = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_r = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let default_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.promise_ctor);
    let c = if is_plain_promise_cell(scope.vm_ref(), this)
        && crate::object_fast::is_promise_combinator_clean(scope.vm())
    {
        default_ctor
    } else {
        crate::regexp_es2024::species_constructor(scope.vm(), this, default_ctor)?
    };
    if c == default_ctor {
        let child =
            alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_child = scope.root(Value::from_object(child));
        let p_live = scope.get_ptr(h_this);
        let f_live = scope.get(h_f);
        let r_live = scope.get(h_r);
        perform_promise_then(scope.vm(), p_live, f_live, r_live, child)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        return Ok(scope.get(h_child));
    }
    let cap = new_promise_capability(scope.vm(), c)?;
    let h_p = scope.root(cap.promise);
    let h_res = scope.root(cap.resolve);
    let h_rej = scope.root(cap.reject);
    // Bridge via internal child promise whose reactions forward to custom capability.
    let bridge =
        alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_br = scope.root(Value::from_object(bridge));
    let p_live = scope.get_ptr(h_this);
    let f_live = scope.get(h_f);
    let r_live = scope.get(h_r);
    perform_promise_then(scope.vm(), p_live, f_live, r_live, bridge)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let br_ptr = scope.get_ptr(h_br);
    let rv = scope.get(h_res);
    let rjv = scope.get(h_rej);
    perform_promise_then(scope.vm(), br_ptr, rv, rjv, HeapPtr32::NULL)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_p))
}

/// ES2024 §27.2.5.1 `Promise.prototype.catch(onRejected)` (generic).
pub fn builtin_promise_catch_es2024(
    vm: &mut Vm,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let on_r = args.first().copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_this = scope.root(this);
    let h_r = scope.root(on_r);
    let a_then = scope.vm().roots.atoms.intern("then");
    let then_fn = get_prop_result(scope.vm(), this, a_then, None)?;
    let t = scope.get(h_this);
    let r = scope.get(h_r);
    scope.vm().call_value(then_fn, t, &[Value::UNDEFINED, r])
}

/// ES2024 §27.2.5.3 `Promise.prototype.finally(onFinally)` (generic + `SpeciesConstructor`).
pub fn builtin_promise_finally_es2024(
    vm: &mut Vm,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("Promise.prototype.finally called on non-object"));
    }
    let on_fin = args.first().copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_this = scope.root(this);
    let h_fin = scope.root(on_fin);
    let default_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.promise_ctor);
    let c = crate::regexp_es2024::species_constructor(scope.vm(), this, default_ctor)?;
    let h_c = scope.root(c);
    let (then_fin, catch_fin) = if !is_callable(scope.vm_ref(), scope.get(h_fin)) {
        (scope.get(h_fin), scope.get(h_fin))
    } else {
        let cv = scope.get(h_c);
        let fv = scope.get(h_fin);
        let tf = alloc_bound_helper(
            scope.vm(),
            BuiltinId::PromiseFinallyHandler,
            Value::UNDEFINED,
            &[cv, fv, Value::FALSE],
        )?;
        let h_tf = scope.root(tf);
        let cv = scope.get(h_c);
        let fv = scope.get(h_fin);
        let cf = alloc_bound_helper(
            scope.vm(),
            BuiltinId::PromiseFinallyHandler,
            Value::UNDEFINED,
            &[cv, fv, Value::TRUE],
        )?;
        (scope.get(h_tf), cf)
    };
    let h_tf = scope.root(then_fin);
    let h_cf = scope.root(catch_fin);
    let t = scope.get(h_this);
    let a_then = scope.vm().roots.atoms.intern("then");
    let then_fn = get_prop_result(scope.vm(), t, a_then, None)?;
    let t = scope.get(h_this);
    let tf = scope.get(h_tf);
    let cf = scope.get(h_cf);
    scope.vm().call_value(then_fn, t, &[tf, cf])
}

/// Internal `ThenFinally` / `CatchFinally` handler (`args = [C, onFinally, isReject, valueOrReason]`).
pub fn builtin_promise_finally_handler(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let c = args.first().copied().unwrap_or(Value::UNDEFINED);
    let on_fin = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let is_reject = args.get(2).copied().unwrap_or(Value::FALSE) == Value::TRUE;
    let val = args.get(3).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_c = scope.root(c);
    let h_val = scope.root(val);
    let res = scope.vm().call_value(on_fin, Value::UNDEFINED, &[])?;
    let cv = scope.get(h_c);
    let p = builtin_promise_resolve_es2024(scope.vm(), cv, &[res])?;
    let h_p = scope.root(p);
    let thunk_cap = if is_reject { 2u32 } else { 1u32 };
    let thunk_fn = alloc_native_fn(scope.vm(), BuiltinId::PromiseFinally as u32, "", thunk_cap)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_thunk = scope.root(Value::from_object(thunk_fn));
    let cont = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let th_v = scope.get(h_thunk);
    let vv = scope.get(h_val);
    scope.vm().attach_bound_callback(
        cont,
        BoundCallback::BoundFn {
            target: th_v,
            this_arg: vv,
            preset_args: Vec::new(),
        },
    );
    let h_cont = scope.root(Value::from_object(cont));
    let pv = scope.get(h_p);
    let a_then = scope.vm().roots.atoms.intern("then");
    let then_fn = get_prop_result(scope.vm(), pv, a_then, None)?;
    let pv = scope.get(h_p);
    let cv_fn = scope.get(h_cont);
    scope.vm().call_value(then_fn, pv, &[cv_fn])
}

fn make_aggregate_error(vm: &mut Vm, errors: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_errs = scope.root(errors);
    let g = Value::from_object(scope.vm_ref().roots.intrinsics.global_obj);
    let a_ae = scope.vm().roots.atoms.intern("AggregateError");
    let ctor = get_prop_result(scope.vm(), g, a_ae, None)?;
    let msg = scope
        .vm()
        .alloc_ascii(b"All promises were rejected")
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ev = scope.get(h_errs);
    crate::es2024_wave2::construct_value(scope.vm(), ctor, &[ev, Value::from_string(msg)])
}

/// Internal combinator step callback:
/// `this` = shared state array `[remaining_f64, values_arr, cap_resolve, cap_reject, kind_f64]`
/// `args` = `[index_f64, is_reject_bool, called_box_arr, settled_val]`
pub fn builtin_promise_comb_callback(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let index = args
        .first()
        .and_then(|v| v.as_f64())
        .unwrap_or(0.0) as usize;
    let is_reject = args.get(1).copied().unwrap_or(Value::FALSE) == Value::TRUE;
    let called_box = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let val = args.get(3).copied().unwrap_or(Value::UNDEFINED);

    // Per-element alreadyCalled guard
    let _ = require_array_ptr(vm, this_val)?;
    let cb_ptr = require_array_ptr(vm, called_box)?;
    if array_get(vm, cb_ptr, 0) == Value::TRUE {
        return Ok(Value::UNDEFINED);
    }
    let mut scope = vm.root_scope();
    let h_state = scope.root(this_val);
    let h_box = scope.root(called_box);
    let h_val = scope.root(val);
    let bp = scope.get_ptr(h_box);
    array_set(scope.vm(), bp, 0, Value::TRUE)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;

    let sp = scope.get_ptr(h_state);
    let kind = array_get(scope.vm_ref(), sp, 4)
        .as_f64()
        .unwrap_or(0.0) as u8;
    let values_arr = array_get(scope.vm_ref(), sp, 1);
    let _ = require_array_ptr(scope.vm(), values_arr)?;
    let h_vals = scope.root(values_arr);
    let val_live = scope.get(h_val);

    let entry = if kind == 2 {
        // allSettled: { status: "fulfilled"|"rejected", value|reason }
        let op = scope.vm_ref().roots.intrinsics.object_proto;
        let obj = alloc_object_with_proto(scope.vm(), op, 2)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_o = scope.root(Value::from_object(obj));
        let status_s = scope
            .vm()
            .alloc_ascii(if is_reject { b"rejected" } else { b"fulfilled" })
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let a_status = scope.vm().roots.atoms.intern("status");
        let a_field = scope
            .vm()
            .roots
            .atoms
            .intern(if is_reject { "reason" } else { "value" });
        let op_ptr = scope.get_ptr(h_o);
        put_own_prop_unchecked(scope.vm(), op_ptr, a_status, Value::from_string(status_s))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let op_ptr = scope.get_ptr(h_o);
        let vv = scope.get(h_val);
        put_own_prop_unchecked(scope.vm(), op_ptr, a_field, vv)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        scope.get(h_o)
    } else {
        val_live
    };

    let vp = scope.get_ptr(h_vals);
    array_set(scope.vm(), vp, index, entry)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;

    let sp = scope.get_ptr(h_state);
    let rem = array_get(scope.vm_ref(), sp, 0).as_f64().unwrap_or(1.0) - 1.0;
    array_set(scope.vm(), sp, 0, Value::from_f64(rem))
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;

    if rem == 0.0 {
        let sp = scope.get_ptr(h_state);
        let cap_res = array_get(scope.vm_ref(), sp, 2);
        let cap_rej = array_get(scope.vm_ref(), sp, 3);
        let vals = scope.get(h_vals);
        if kind == 3 {
            let err = make_aggregate_error(scope.vm(), vals)?;
            let _ = scope.vm().call_value(cap_rej, Value::UNDEFINED, &[err])?;
        } else {
            let _ = scope.vm().call_value(cap_res, Value::UNDEFINED, &[vals])?;
        }
    }
    Ok(Value::UNDEFINED)
}

fn close_iterator_best_effort(vm: &mut Vm, iter_obj: Value) {
    let mut scope = vm.root_scope();
    let h_it = scope.root(iter_obj);
    let a_ret = scope.vm().roots.atoms.intern("return");
    if let Ok(ret_fn) = get_prop_result(scope.vm(), iter_obj, a_ret, None)
        && !ret_fn.is_undefined()
        && !ret_fn.is_null()
        && is_callable(scope.vm_ref(), ret_fn)
    {
        let it = scope.get(h_it);
        let _ = scope.vm().call_value(ret_fn, it, &[]);
    }
}

fn clear_vm_throw(vm: &mut Vm) {
    if vm.state.status == crate::abi::DISPATCH_THROW {
        vm.state.status = crate::abi::DISPATCH_OK;
        vm.state.exception = Value::UNDEFINED;
        vm.roots.pending_exception = Value::UNDEFINED;
    }
}

/// Sound ES2024 fast path for `Promise.all(array)` when `Promise`, `Promise.prototype`, and
/// `Array.prototype[Symbol.iterator]` are unmodified and every array element is either a plain
/// `PromiseCell` or a non-object primitive (guaranteed non-thenable).
///
/// @ref LLP 0007.010#3-fast-promiseresolve-promiseall-and-o1-enqueue_microtask-aux_budgetrs-shapers-object_fastrs-promise_es2024rs — sound Promise.all plain-array fast path
fn try_fast_promise_all_array(vm: &mut Vm, iterable: Value) -> Result<Option<Value>, Value> {
    if !iterable.is_object() {
        return Ok(None);
    }
    let arr_ptr = iterable.as_ptr().unwrap();
    let len = unsafe {
        let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ibex_heap::ArrayCell);
        if arr.header.kind() != Some(ibex_heap::CellKind::Array)
            || arr.proto != vm.roots.intrinsics.array_proto
            || !arr.props.is_null()
        {
            return Ok(None);
        }
        let ek = arr.header.aux();
        if ek != ElementsKind::PackedValues as u16 && ek != ElementsKind::PackedDouble as u16 {
            return Ok(None);
        }
        arr.header.extra as usize
    };
    if len == 0 {
        let empty = alloc_array(vm, 0, ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let p = alloc_fulfilled_promise_fast(vm, Value::from_object(empty))?;
        return Ok(Some(Value::from_object(p)));
    }
    // Check all elements before allocating: bail cleanly if any element is a non-Promise object
    // (potential thenable) or custom Promise subclass.
    let mut items = Vec::with_capacity(len);
    for i in 0..len {
        let v = array_get(vm, arr_ptr, i);
        if v.is_object() && !is_plain_promise_cell(vm, v) {
            return Ok(None);
        }
        items.push(v);
    }

    let mut scope = vm.root_scope();
    let h_items = scope.root_slice(&items);
    let out_p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out_p));
    let results_arr = alloc_array(scope.vm(), len, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_arr = scope.root(Value::from_object(results_arr));
    for i in 0..len {
        let ap = scope.get_ptr(h_arr);
        array_set(scope.vm(), ap, i, Value::UNDEFINED)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    let counter_pin = scope.vm().pin_combinator_remaining(len as u32);
    let settled_pin = scope.vm().pin_promise_settled(false);

    // One shared reject handler suffices for all elements in Promise.all!
    let rej_fn_res = (|| -> Result<Value, Value> {
        let rej_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let out_live = scope.get_ptr(h_out);
        let arr_live = scope.get_ptr(h_arr);
        let cid = scope.vm_ref().pinned_counter(counter_pin);
        let sid = scope.vm_ref().pinned_settled(settled_pin);
        scope.vm().attach_bound_callback(
            rej_fn,
            BoundCallback::PromiseCombStep {
                kind: 0,
                is_reject: true,
                index: 0,
                out_promise: out_live,
                results_arr: arr_live,
                counter_id: cid,
                settled_id: sid,
            },
        );
        Ok(Value::from_object(rej_fn))
    })();
    let rej_fn_v = match rej_fn_res {
        Ok(v) => v,
        Err(e) => {
            scope.vm().unpin_settled(settled_pin);
            scope.vm().unpin_counter(counter_pin);
            return Err(e);
        }
    };
    let h_rej = scope.root(rej_fn_v);

    let loop_res: Result<(), Value> = (|| {
        for i in 0..len {
            let mut iter_scope = scope.sub_scope();
            let item = iter_scope.slice_get(h_items, i);
            let p_ptr = if item.is_object() {
                item.as_ptr().unwrap()
            } else {
                alloc_fulfilled_promise_fast(iter_scope.vm(), item)?
            };
            let h_p = iter_scope.root(Value::from_object(p_ptr));
            let ful_fn = alloc_native_fn(iter_scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
                .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))?;
            let out_live = iter_scope.get_ptr(h_out);
            let arr_live = iter_scope.get_ptr(h_arr);
            let cid = iter_scope.vm_ref().pinned_counter(counter_pin);
            let sid = iter_scope.vm_ref().pinned_settled(settled_pin);
            iter_scope.vm().attach_bound_callback(
                ful_fn,
                BoundCallback::PromiseCombStep {
                    kind: 0,
                    is_reject: false,
                    index: i as u32,
                    out_promise: out_live,
                    results_arr: arr_live,
                    counter_id: cid,
                    settled_id: sid,
                },
            );
            let p_live = iter_scope.get_ptr(h_p);
            let rej_live = iter_scope.get(h_rej);
            perform_promise_then(
                iter_scope.vm(),
                p_live,
                Value::from_object(ful_fn),
                rej_live,
                HeapPtr32::NULL,
            )
            .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))?;
        }
        Ok(())
    })();

    scope.vm().unpin_settled(settled_pin);
    scope.vm().unpin_counter(counter_pin);
    loop_res?;
    Ok(Some(scope.get(h_out)))
}

/// ES2024 §27.2.4.1–5 `Promise.{all, race, allSettled, any}` (kind: 0=all, 1=race, 2=allSettled, 3=any).
pub fn builtin_promise_combinator_es2024(
    vm: &mut Vm,
    ctor: Value,
    kind: u8,
    args: &[Value],
) -> Result<Value, Value> {
    if !ctor.is_object() {
        return Err(vm.make_type_error("Promise combinator called on non-object"));
    }
    let iterable = args.first().copied().unwrap_or(Value::UNDEFINED);
    if kind == 0
        && ctor == Value::from_object(vm.roots.intrinsics.promise_ctor)
        && crate::object_fast::is_promise_combinator_clean(vm)
        && let Some(fast_p) = try_fast_promise_all_array(vm, iterable)?
    {
        return Ok(fast_p);
    }
    let mut scope = vm.root_scope();
    let h_ctor = scope.root(ctor);
    let h_iter_arg = scope.root(iterable);

    // Step 2: NewPromiseCapability(C) (abrupt throws synchronously)
    let cap = new_promise_capability(scope.vm(), ctor)?;
    let h_prom = scope.root(cap.promise);
    let h_cap_res = scope.root(cap.resolve);
    let h_cap_rej = scope.root(cap.reject);

    // Macro-like helper: IfAbruptRejectPromise
    macro_rules! reject_on_err {
        ($expr:expr) => {
            match $expr {
                Ok(v) => v,
                Err(reason) => {
                    clear_vm_throw(scope.vm());
                    let rej = scope.get(h_cap_rej);
                    let _ = scope.vm().call_value(rej, Value::UNDEFINED, &[reason]);
                    clear_vm_throw(scope.vm());
                    return Ok(scope.get(h_prom));
                }
            }
        };
    }

    // Step 3: GetPromiseResolve(C) — looked up ONCE before iterating!
    let c = scope.get(h_ctor);
    let a_resolve = scope.vm().roots.atoms.intern("resolve");
    let promise_resolve = reject_on_err!(get_prop_result(scope.vm(), c, a_resolve, None));
    if !is_callable(scope.vm_ref(), promise_resolve) {
        let err = scope
            .vm()
            .make_type_error("Promise resolve is not a function");
        let rej = scope.get(h_cap_rej);
        let _ = scope.vm().call_value(rej, Value::UNDEFINED, &[err]);
        return Ok(scope.get(h_prom));
    }
    let h_pr = scope.root(promise_resolve);

    // Step 4: GetIterator(iterable)
    let it_arg = scope.get(h_iter_arg);
    if it_arg.is_null() || it_arg.is_undefined() {
        let err = scope.vm().make_type_error("iterable is not iterable");
        let rej = scope.get(h_cap_rej);
        let _ = scope.vm().call_value(rej, Value::UNDEFINED, &[err]);
        return Ok(scope.get(h_prom));
    }
    let a_sym_iter = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(SYM_ITERATOR);
    let iter_method = reject_on_err!(get_prop_result(scope.vm(), it_arg, a_sym_iter, None));
    if !is_callable(scope.vm_ref(), iter_method) {
        let err = scope.vm().make_type_error("Symbol.iterator is not a function");
        let rej = scope.get(h_cap_rej);
        let _ = scope.vm().call_value(rej, Value::UNDEFINED, &[err]);
        return Ok(scope.get(h_prom));
    }
    let it_arg = scope.get(h_iter_arg);
    let iter_obj = reject_on_err!(scope.vm().call_value(iter_method, it_arg, &[]));
    if !iter_obj.is_object() {
        let err = scope.vm().make_type_error("Iterator result is not an object");
        let rej = scope.get(h_cap_rej);
        let _ = scope.vm().call_value(rej, Value::UNDEFINED, &[err]);
        return Ok(scope.get(h_prom));
    }
    let h_iter = scope.root(iter_obj);
    let a_next = scope.vm().roots.atoms.intern("next");
    let next_fn = reject_on_err!(get_prop_result(scope.vm(), iter_obj, a_next, None));
    let h_next = scope.root(next_fn);

    let values_arr = alloc_array(scope.vm(), 4, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_vals = scope.root(Value::from_object(values_arr));

    // Shared state: [remaining (starts at 1), values_arr, cap_res, cap_rej, kind]
    let state_arr = alloc_array(scope.vm(), 5, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_state = scope.root(Value::from_object(state_arr));
    let sp = scope.get_ptr(h_state);
    let _ = array_set(scope.vm(), sp, 0, Value::from_f64(1.0));
    let sp = scope.get_ptr(h_state);
    let vv = scope.get(h_vals);
    let _ = array_set(scope.vm(), sp, 1, vv);
    let sp = scope.get_ptr(h_state);
    let r1 = scope.get(h_cap_res);
    let _ = array_set(scope.vm(), sp, 2, r1);
    let sp = scope.get_ptr(h_state);
    let r2 = scope.get(h_cap_rej);
    let _ = array_set(scope.vm(), sp, 3, r2);
    let sp = scope.get_ptr(h_state);
    let _ = array_set(scope.vm(), sp, 4, Value::from_f64(kind as f64));

    let a_done = scope.vm().roots.atoms.intern("done");
    let a_value = scope.vm().roots.atoms.intern("value");
    let a_then = scope.vm().roots.atoms.intern("then");
    let mut index: usize = 0;

    loop {
        if (index & 1023) == 1023 {
            scope.vm().charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
        }
        let nfn = scope.get(h_next);
        let it = scope.get(h_iter);
        let step = reject_on_err!(scope.vm().call_value(nfn, it, &[]));
        if !step.is_object() {
            let err = scope.vm().make_type_error("Iterator step result is not an object");
            let rej = scope.get(h_cap_rej);
            let _ = scope.vm().call_value(rej, Value::UNDEFINED, &[err]);
            return Ok(scope.get(h_prom));
        }
        let h_step = scope.root(step);
        let done_v = reject_on_err!(get_prop_result(scope.vm(), step, a_done, None));
        if unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), done_v) } {
            break;
        }
        let step_v = scope.get(h_step);
        let next_val = reject_on_err!(get_prop_result(scope.vm(), step_v, a_value, None));
        let h_nv = scope.root(next_val);

        // From here on, abrupt completion closes the iterator AND rejects cap!
        let step_res: Result<(), Value> = (|| {
            if kind != 1 {
                let vp = scope.get_ptr(h_vals);
                array_push(scope.vm(), vp, Value::UNDEFINED)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            }
            let pr = scope.get(h_pr);
            let c = scope.get(h_ctor);
            let nv = scope.get(h_nv);
            let next_promise = scope.vm().call_value(pr, c, &[nv])?;
            let h_np = scope.root(next_promise);

            let (on_ful, on_rej) = match kind {
                1 => (scope.get(h_cap_res), scope.get(h_cap_rej)),
                0 => {
                    let cbox = alloc_array(scope.vm(), 1, ElementsKind::PackedValues)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let h_cb = scope.root(Value::from_object(cbox));
                    let cp = scope.get_ptr(h_cb);
                    let _ = array_set(scope.vm(), cp, 0, Value::FALSE);
                    let st = scope.get(h_state);
                    let cbv = scope.get(h_cb);
                    let f = alloc_bound_helper(
                        scope.vm(),
                        BuiltinId::PromiseCombCallback,
                        st,
                        &[Value::from_f64(index as f64), Value::FALSE, cbv],
                    )?;
                    (f, scope.get(h_cap_rej))
                }
                2 => {
                    let cbox = alloc_array(scope.vm(), 1, ElementsKind::PackedValues)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let h_cb = scope.root(Value::from_object(cbox));
                    let cp = scope.get_ptr(h_cb);
                    let _ = array_set(scope.vm(), cp, 0, Value::FALSE);
                    let st = scope.get(h_state);
                    let cbv = scope.get(h_cb);
                    let f = alloc_bound_helper(
                        scope.vm(),
                        BuiltinId::PromiseCombCallback,
                        st,
                        &[Value::from_f64(index as f64), Value::FALSE, cbv],
                    )?;
                    let h_f = scope.root(f);
                    let st = scope.get(h_state);
                    let cbv = scope.get(h_cb);
                    let r = alloc_bound_helper(
                        scope.vm(),
                        BuiltinId::PromiseCombCallback,
                        st,
                        &[Value::from_f64(index as f64), Value::TRUE, cbv],
                    )?;
                    (scope.get(h_f), r)
                }
                _ => {
                    // any
                    let cbox = alloc_array(scope.vm(), 1, ElementsKind::PackedValues)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let h_cb = scope.root(Value::from_object(cbox));
                    let cp = scope.get_ptr(h_cb);
                    let _ = array_set(scope.vm(), cp, 0, Value::FALSE);
                    let st = scope.get(h_state);
                    let cbv = scope.get(h_cb);
                    let r = alloc_bound_helper(
                        scope.vm(),
                        BuiltinId::PromiseCombCallback,
                        st,
                        &[Value::from_f64(index as f64), Value::TRUE, cbv],
                    )?;
                    (scope.get(h_cap_res), r)
                }
            };
            let h_of = scope.root(on_ful);
            let h_or = scope.root(on_rej);
            if kind != 1 {
                let sp = scope.get_ptr(h_state);
                let rem = array_get(scope.vm_ref(), sp, 0).as_f64().unwrap_or(1.0) + 1.0;
                array_set(scope.vm(), sp, 0, Value::from_f64(rem))
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            }
            let np = scope.get(h_np);
            let then_fn = get_prop_result(scope.vm(), np, a_then, None)?;
            let np = scope.get(h_np);
            let ofv = scope.get(h_of);
            let orv = scope.get(h_or);
            let _ = scope.vm().call_value(then_fn, np, &[ofv, orv])?;
            Ok(())
        })();

        if let Err(reason) = step_res {
            clear_vm_throw(scope.vm());
            let it = scope.get(h_iter);
            close_iterator_best_effort(scope.vm(), it);
            clear_vm_throw(scope.vm());
            let rej = scope.get(h_cap_rej);
            let _ = scope.vm().call_value(rej, Value::UNDEFINED, &[reason]);
            clear_vm_throw(scope.vm());
            return Ok(scope.get(h_prom));
        }
        index += 1;
    }

    if kind != 1 {
        let sp = scope.get_ptr(h_state);
        let rem = array_get(scope.vm_ref(), sp, 0).as_f64().unwrap_or(1.0) - 1.0;
        array_set(scope.vm(), sp, 0, Value::from_f64(rem))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        if rem == 0.0 {
            let vals = scope.get(h_vals);
            if kind == 3 {
                let err = reject_on_err!(make_aggregate_error(scope.vm(), vals));
                let rej = scope.get(h_cap_rej);
                let _ = reject_on_err!(scope.vm().call_value(rej, Value::UNDEFINED, &[err]));
            } else {
                let res = scope.get(h_cap_res);
                let _ = reject_on_err!(scope.vm().call_value(res, Value::UNDEFINED, &[vals]));
            }
        }
    }
    Ok(scope.get(h_prom))
}

/// Builtin 572 (`AwaitPromiseThen`):
/// - `argc == 3` (`(val, on_fulfilled, on_rejected)`): ES2024 §6.2.3.1 `Await` —
///   resolves `val` with intrinsic `PromiseResolve(%Promise%, val)` and attaches
///   `(on_fulfilled, on_rejected)` via `PerformPromiseThen(p, f, r, undefined)` without
///   invoking `SpeciesConstructor` or allocating an unused child Promise.
/// - `argc == 2` (`(val, done)`): ES2024 §27.1.4.4 `AsyncFromSyncIteratorContinuation` —
///   resolves `val` with intrinsic `PromiseResolve(%Promise%, val)` and chains
///   `AsyncFromSyncFulfill(done)` onto a fresh result Promise returned to the caller.
pub fn builtin_await_promise_then(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    // @ref LLP 0007.017#25-dense-array-higher-order-methods-faster-objectrest--async--await-microtask-fast-path-fast_pathsrs-array_genericrs-iter_opsrs-promise_es2024rs-promisers-dispatch_fast_extrac — direct microtask enqueue for non-thenables & plain Promises
    if args.len() == 2 {
        let val = args[0];
        let done = unsafe { value_to_bool(vm.heap.cage_base(), args[1]) };
        let mut scope = vm.root_scope();
        let h_val = scope.root(val);
        let out_p =
            alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_out = scope.root(Value::from_object(out_p));
        let v_live = scope.get(h_val);
        if !v_live.is_object() || is_non_thenable_plain_object(scope.vm_ref(), v_live) {
            let on_ful = alloc_native_fn(
                scope.vm(),
                BuiltinId::AsyncFromSyncFulfill as u32,
                "",
                if done { 1 } else { 0 },
            )
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let v_now = scope.get(h_val);
            let out_ptr = scope.get_ptr(h_out);
            scope
                .vm()
                .enqueue_microtask(crate::vm::MicrotaskJob {
                    callback: Value::from_object(on_ful),
                    arg: v_now,
                    child: out_ptr,
                    is_reject: false,
                })
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            return Ok(scope.get(h_out));
        }
        let promise_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.promise_ctor);
        match builtin_promise_resolve_es2024(scope.vm(), promise_ctor, &[v_live]) {
            Ok(wrapper) => {
                if !is_promise(scope.vm_ref(), wrapper) {
                    return Err(scope
                        .vm()
                        .make_type_error("AsyncFromSyncIteratorContinuation expected Promise"));
                }
                let h_wrap = scope.root(wrapper);
                let on_ful = alloc_native_fn(
                    scope.vm(),
                    BuiltinId::AsyncFromSyncFulfill as u32,
                    "",
                    if done { 1 } else { 0 },
                )
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let h_of = scope.root(Value::from_object(on_ful));
                let wrap_ptr = scope.get_ptr(h_wrap);
                let of_val = scope.get(h_of);
                let out_ptr = scope.get_ptr(h_out);
                perform_promise_then(scope.vm(), wrap_ptr, of_val, Value::UNDEFINED, out_ptr)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                return Ok(scope.get(h_out));
            }
            Err(exc) => {
                if scope.vm_ref().state.status == crate::abi::DISPATCH_BUDGET
                    || scope.vm_ref().state.status == crate::abi::DISPATCH_OOM
                {
                    return Err(exc);
                }
                clear_vm_throw(scope.vm());
                let h_exc = scope.root(exc);
                let out_ptr = scope.get_ptr(h_out);
                let exc_live = scope.get(h_exc);
                crate::promise::settle_promise(
                    scope.vm(),
                    out_ptr,
                    crate::promise::PROMISE_REJECTED,
                    exc_live,
                )
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                return Ok(scope.get(h_out));
            }
        }
    }
    let val = args.first().copied().unwrap_or(Value::UNDEFINED);
    let on_ful = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let on_rej = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    if !val.is_object() || is_non_thenable_plain_object_and_cache(vm, val) {
        let cb = if is_callable(vm, on_ful) {
            on_ful
        } else {
            Value::UNDEFINED
        };
        vm.enqueue_microtask(crate::vm::MicrotaskJob {
            callback: cb,
            arg: val,
            child: HeapPtr32::NULL,
            is_reject: false,
        })
        .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::UNDEFINED);
    }
    if is_plain_promise_cell(vm, val) && crate::object_fast::is_promise_combinator_clean(vm) {
        let p_ptr = val.as_ptr().unwrap();
        let (state, result_sv) = unsafe {
            let c = &*(vm.heap.ptr_to_raw(p_ptr) as *const ibex_heap::PromiseCell);
            (c.header.aux(), c.result)
        };
        if state != crate::promise::PROMISE_PENDING {
            let res_val = vm.unpack_small_value(result_sv);
            let is_reject = state == crate::promise::PROMISE_REJECTED;
            if is_reject {
                vm.clear_unhandled_rejection(p_ptr);
            }
            let raw_cb = if is_reject { on_rej } else { on_ful };
            let cb = if is_callable(vm, raw_cb) {
                raw_cb
            } else {
                Value::UNDEFINED
            };
            vm.enqueue_microtask(crate::vm::MicrotaskJob {
                callback: cb,
                arg: res_val,
                child: HeapPtr32::NULL,
                is_reject,
            })
            .map_err(|_| vm.make_range_error("Out of memory"))?;
            return Ok(Value::UNDEFINED);
        }
        perform_promise_then(vm, p_ptr, on_ful, on_rej, HeapPtr32::NULL)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::UNDEFINED);
    }
    let mut scope = vm.root_scope();
    let h_val = scope.root(val);
    let h_f = scope.root(on_ful);
    let h_r = scope.root(on_rej);
    let promise_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.promise_ctor);
    let v_live = scope.get(h_val);
    let p = builtin_promise_resolve_es2024(scope.vm(), promise_ctor, &[v_live])?;
    if !is_promise(scope.vm_ref(), p) {
        return Err(scope.vm().make_type_error("Await expected Promise"));
    }
    let h_p = scope.root(p);
    let p_ptr = scope.get_ptr(h_p);
    let f_live = scope.get(h_f);
    let r_live = scope.get(h_r);
    perform_promise_then(scope.vm(), p_ptr, f_live, r_live, HeapPtr32::NULL)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(Value::UNDEFINED)
}

/// Internal fulfillment handler for ES2024 §27.1.4.4 `AsyncFromSyncIteratorContinuation`
/// (`bound_cap != 0` encodes `done = true`).
pub fn builtin_async_from_sync_fulfill(
    vm: &mut Vm,
    args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    let val = args.first().copied().unwrap_or(Value::UNDEFINED);
    crate::iter_ops::make_iter_result_obj(vm, val, bound_cap != 0)
}
