//! ES2024 `Promise` state machine and fuel-metered FIFO microtask queue.
//!
//! All queued microtasks and resolver bindings live inside `VmRoots` so moving GC
//! relocates every pointer accurately, and reaction attachment fires write barriers.
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — Promise cell & microtask queue

use crate::builtins::BuiltinId;
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_len, array_set,
    get_prop_by_atom, put_own_prop_unchecked,
};
use crate::vm::{BoundCallback, MicrotaskJob, Vm, VmError};
use ibex_heap::{
    CellHeader, CellKind, ElementsKind, OutOfMemory, PromiseCell, SmallValueArrayCell, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

pub const PROMISE_PENDING: u16 = 0;
pub const PROMISE_FULFILLED: u16 = 1;
pub const PROMISE_REJECTED: u16 = 2;

/// Allocate a new pending `PromiseCell`.
pub fn alloc_promise(vm: &mut Vm) -> Result<HeapPtr32, OutOfMemory> {
    let ptr = vm.alloc_gc(core::mem::size_of::<PromiseCell>())?;
    let proto = vm.roots.intrinsics.promise_proto;
    unsafe {
        let cell = vm.heap.ptr_to_raw(ptr) as *mut PromiseCell;
        (*cell).header = CellHeader::new(CellKind::Promise, 0, PROMISE_PENDING, 0);
        (*cell).proto = proto;
        (*cell).result = SmallValue::UNDEFINED;
        (*cell).reactions = HeapPtr32::NULL;
        (*cell).pad = 0;
    }
    Ok(ptr)
}

#[inline]
pub fn is_promise(vm: &Vm, val: Value) -> bool {
    if let Some(p) = val.as_ptr()
        && val.is_object()
    {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
        return hdr.kind() == Some(CellKind::Promise);
    }
    false
}

fn is_callable(vm: &Vm, val: Value) -> bool {
    if let Some(p) = val.as_ptr()
        && val.is_object()
    {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
        return matches!(hdr.kind(), Some(CellKind::Closure | CellKind::NativeFn));
    }
    false
}

/// Create a `(resolve, reject)` pair sharing a single one-shot `settled` flag.
pub fn make_resolver_pair(vm: &mut Vm, promise: HeapPtr32) -> Result<(Value, Value), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(promise));
    let settled_id = vm.roots.promise_settled.len() as u32;
    vm.roots.promise_settled.push(false);

    let p1 = vm.root_at(saved).as_ptr().unwrap();
    let res_cb_id = vm.register_bound_callback(BoundCallback::PromiseResolve {
        promise: p1,
        settled_id,
    });
    let res_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "resolve", res_cb_id)?;
    let res_root = vm.push_root(Value::from_object(res_fn));

    let p2 = vm.root_at(saved).as_ptr().unwrap();
    let rej_cb_id = vm.register_bound_callback(BoundCallback::PromiseReject {
        promise: p2,
        settled_id,
    });
    let rej_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "reject", rej_cb_id)?;

    let r1 = vm.root_at(res_root);
    let r2 = Value::from_object(rej_fn);
    vm.pop_roots(saved);
    Ok((r1, r2))
}

/// Fulfill or reject a pending `Promise` and enqueue all attached reactions as microtasks.
pub fn settle_promise(
    vm: &mut Vm,
    promise: HeapPtr32,
    state: u16,
    val: Value,
) -> Result<(), OutOfMemory> {
    let cur_state = unsafe { (*(vm.heap.ptr_to_raw(promise) as *const PromiseCell)).header.aux() };
    if cur_state != PROMISE_PENDING {
        return Ok(());
    }

    let saved = vm.roots.handles.len();
    vm.push_root(Value::from_object(promise));
    vm.push_root(val);
    let sv = vm.pack_small_value(val)?;
    let p_live = vm.root_at(saved).as_ptr().unwrap();
    let val_live = vm.root_at(saved + 1);

    let reactions_ptr = unsafe {
        let cell = vm.heap.ptr_to_raw(p_live) as *mut PromiseCell;
        (*cell).header = CellHeader::new(CellKind::Promise, 0, state, 0);
        (*cell).result = sv;
        let r = (*cell).reactions;
        (*cell).reactions = HeapPtr32::NULL;
        r
    };
    vm.heap.write_barrier_sv(p_live, sv);

    if !reactions_ptr.is_null() {
        let raw = vm.heap.ptr_to_raw(reactions_ptr);
        let len = unsafe { (*(raw as *const SmallValueArrayCell)).len as usize };
        let slots = unsafe {
            core::slice::from_raw_parts(
                raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                len,
            )
        };
        let mut i = 0;
        while i + 3 <= len {
            let on_ful = vm.unpack_small_value(slots[i]);
            let on_rej = vm.unpack_small_value(slots[i + 1]);
            let child = slots[i + 2].as_ptr().unwrap_or(HeapPtr32::NULL);
            let is_reject = state == PROMISE_REJECTED;
            let cb = if is_reject { on_rej } else { on_ful };
            vm.roots.microtasks.push_back(MicrotaskJob {
                callback: cb,
                arg: val_live,
                child,
                is_reject,
            });
            i += 3;
        }
    }
    vm.pop_roots(saved);
    Ok(())
}

/// Resolve a Promise (adopting a passed Promise / thenable if applicable).
pub fn resolve_promise(vm: &mut Vm, promise: HeapPtr32, val: Value) -> Result<(), OutOfMemory> {
    if val.as_ptr() == Some(promise) && val.is_object() {
        let err = vm.make_type_error("Chaining cycle detected for promise");
        return settle_promise(vm, promise, PROMISE_REJECTED, err);
    }
    if is_promise(vm, val) {
        let saved = vm.push_root(Value::from_object(promise));
        vm.push_root(val);
        let p_live = vm.root_at(saved).as_ptr().unwrap();
        let (res_fn, rej_fn) = make_resolver_pair(vm, p_live)?;
        let inner_ptr = vm.root_at(saved + 1).as_ptr().unwrap();
        perform_promise_then(vm, inner_ptr, res_fn, rej_fn, HeapPtr32::NULL)?;
        vm.pop_roots(saved);
        return Ok(());
    }
    // Check for thenable object (`.then` callable)
    if val.is_object() {
        let saved = vm.push_root(Value::from_object(promise));
        vm.push_root(val);
        let then_atom = vm.roots.atoms.intern("then");
        let then_fn = get_prop_by_atom(vm, val, then_atom);
        if is_callable(vm, then_fn) {
            vm.push_root(then_fn);
            let p_live = vm.root_at(saved).as_ptr().unwrap();
            let (res_fn, rej_fn) = make_resolver_pair(vm, p_live)?;
            let v_live = vm.root_at(saved + 1);
            let tf_live = vm.root_at(saved + 2);
            if let Err(err) = vm.call_value(tf_live, v_live, &[res_fn, rej_fn]) {
                let p2 = vm.root_at(saved).as_ptr().unwrap();
                settle_promise(vm, p2, PROMISE_REJECTED, err)?;
            }
            vm.pop_roots(saved);
            return Ok(());
        }
        let p_live = vm.root_at(saved).as_ptr().unwrap();
        let v_live = vm.root_at(saved + 1);
        vm.pop_roots(saved);
        return settle_promise(vm, p_live, PROMISE_FULFILLED, v_live);
    }
    settle_promise(vm, promise, PROMISE_FULFILLED, val)
}

/// Attach a reaction triple `[onFulfilled, onRejected, child]` to `promise`.
pub fn perform_promise_then(
    vm: &mut Vm,
    promise: HeapPtr32,
    on_fulfilled: Value,
    on_rejected: Value,
    child: HeapPtr32,
) -> Result<(), OutOfMemory> {
    let saved = vm.roots.handles.len();
    vm.push_root(Value::from_object(promise));
    let on_f = if is_callable(vm, on_fulfilled) {
        on_fulfilled
    } else {
        Value::UNDEFINED
    };
    let on_r = if is_callable(vm, on_rejected) {
        on_rejected
    } else {
        Value::UNDEFINED
    };
    vm.push_root(on_f);
    vm.push_root(on_r);
    if !child.is_null() {
        vm.push_root(Value::from_object(child));
    }

    let p_live = vm.root_at(saved).as_ptr().unwrap();
    let (state, result_sv, reactions_ptr) = unsafe {
        let cell = &*(vm.heap.ptr_to_raw(p_live) as *const PromiseCell);
        (cell.header.aux(), cell.result, cell.reactions)
    };

    if state != PROMISE_PENDING {
        let res_val = vm.unpack_small_value(result_sv);
        let is_reject = state == PROMISE_REJECTED;
        let cb = if is_reject {
            vm.root_at(saved + 2)
        } else {
            vm.root_at(saved + 1)
        };
        let child_live = if !child.is_null() {
            vm.root_at(saved + 3).as_ptr().unwrap()
        } else {
            HeapPtr32::NULL
        };
        vm.roots.microtasks.push_back(MicrotaskJob {
            callback: cb,
            arg: res_val,
            child: child_live,
            is_reject,
        });
        vm.pop_roots(saved);
        return Ok(());
    }

    // Append [on_f, on_r, child] to promise.reactions SmallValueArray (growing if needed).
    let (old_len, old_cap) = if reactions_ptr.is_null() {
        (0u32, 0u32)
    } else {
        unsafe {
            let arr = &*(vm.heap.ptr_to_raw(reactions_ptr) as *const SmallValueArrayCell);
            (arr.len, arr.header.extra)
        }
    };
    let need = old_len + 3;
    let arr_ptr = if need <= old_cap {
        reactions_ptr
    } else {
        let new_cap = (old_cap * 2).max(6).max(need);
        let new_arr = vm.alloc_gc(sv_array_size(new_cap))?;
        let p_cur = vm.root_at(saved).as_ptr().unwrap();
        let old_r = unsafe { (*(vm.heap.ptr_to_raw(p_cur) as *const PromiseCell)).reactions };
        unsafe {
            let dst = vm.heap.ptr_to_raw(new_arr) as *mut SmallValueArrayCell;
            (*dst).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, new_cap);
            (*dst).len = old_len;
            (*dst).pad = 0;
            if !old_r.is_null() && old_len > 0 {
                let src = vm.heap.ptr_to_raw(old_r);
                core::ptr::copy_nonoverlapping(
                    src.add(core::mem::size_of::<SmallValueArrayCell>()),
                    (dst as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>()),
                    (old_len as usize) * 4,
                );
            }
            let cell = vm.heap.ptr_to_raw(p_cur) as *mut PromiseCell;
            (*cell).reactions = new_arr;
        }
        vm.heap.write_barrier_ptr(p_cur, new_arr);
        new_arr
    };

    let arr_root = vm.push_root(Value::from_cell(arr_ptr));
    let sv_f = vm.pack_small_value(vm.root_at(saved + 1))?;
    let sv_r = vm.pack_small_value(vm.root_at(saved + 2))?;
    let child_live = if !child.is_null() {
        SmallValue::from_object(vm.root_at(saved + 3).as_ptr().unwrap())
    } else {
        SmallValue::UNDEFINED
    };
    let arr_live = vm.root_at(arr_root).as_ptr().unwrap();
    unsafe {
        let dst = vm.heap.ptr_to_raw(arr_live) as *mut SmallValueArrayCell;
        let idx = (*dst).len as usize;
        let slots = (dst as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        *slots.add(idx) = sv_f;
        *slots.add(idx + 1) = sv_r;
        *slots.add(idx + 2) = child_live;
        (*dst).len = (idx + 3) as u32;
    }
    vm.heap.write_barrier_sv(arr_live, sv_f);
    vm.heap.write_barrier_sv(arr_live, sv_r);
    vm.heap.write_barrier_sv(arr_live, child_live);
    vm.pop_roots(saved);
    Ok(())
}

/// Drain the realm's FIFO microtask queue while cooperatively consuming VM fuel.
pub fn drain_microtasks(vm: &mut Vm) -> Result<(), VmError> {
    while let Some(job) = vm.roots.microtasks.pop_front() {
        if vm.state.fuel_remaining != u32::MAX {
            if vm.state.fuel_remaining == 0 {
                return Err(VmError::BudgetExceeded);
            }
            vm.state.fuel_remaining -= 1;
        }
        let saved = vm.roots.handles.len();
        vm.push_root(job.callback);
        vm.push_root(job.arg);
        if !job.child.is_null() {
            vm.push_root(Value::from_object(job.child));
        }

        let cb = vm.root_at(saved);
        let arg = vm.root_at(saved + 1);
        if is_callable(vm, cb) {
            let res = vm.call_value(cb, Value::UNDEFINED, &[arg]);
            if !job.child.is_null() {
                let child_live = vm.root_at(saved + 2).as_ptr().unwrap();
                match res {
                    Ok(v) => resolve_promise(vm, child_live, v).map_err(|_| VmError::OutOfMemory)?,
                    Err(e) => settle_promise(vm, child_live, PROMISE_REJECTED, e)
                        .map_err(|_| VmError::OutOfMemory)?,
                }
            }
        } else if !job.child.is_null() {
            let child_live = vm.root_at(saved + 2).as_ptr().unwrap();
            if job.is_reject {
                settle_promise(vm, child_live, PROMISE_REJECTED, arg)
                    .map_err(|_| VmError::OutOfMemory)?;
            } else {
                resolve_promise(vm, child_live, arg).map_err(|_| VmError::OutOfMemory)?;
            }
        }
        vm.pop_roots(saved);
    }
    Ok(())
}

/// `new Promise(executor)`
pub fn builtin_promise_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let executor = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, executor) {
        return Err(vm.make_type_error("Promise resolver is not a function"));
    }
    let saved = vm.push_root(executor);
    let p = alloc_promise(vm).map_err(|_| vm.make_range_error("Out of memory"))?;
    let p_root = vm.push_root(Value::from_object(p));
    let (res_fn, rej_fn) = make_resolver_pair(vm, p).map_err(|_| vm.make_range_error("Out of memory"))?;
    let exec_live = vm.root_at(saved);
    if let Err(err) = vm.call_value(exec_live, Value::UNDEFINED, &[res_fn, rej_fn]) {
        let p_live = vm.root_at(p_root).as_ptr().unwrap();
        let _ = settle_promise(vm, p_live, PROMISE_REJECTED, err);
    }
    let out = vm.root_at(p_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// `Promise.resolve(val)`
pub fn builtin_promise_resolve(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let val = args.first().copied().unwrap_or(Value::UNDEFINED);
    if is_promise(vm, val) {
        return Ok(val);
    }
    let saved = vm.push_root(val);
    let p = alloc_promise(vm).map_err(|_| vm.make_range_error("Out of memory"))?;
    let p_root = vm.push_root(Value::from_object(p));
    let v_live = vm.root_at(saved);
    resolve_promise(vm, p, v_live).map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(p_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// `Promise.reject(reason)`
pub fn builtin_promise_reject(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let reason = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(reason);
    let p = alloc_promise(vm).map_err(|_| vm.make_range_error("Out of memory"))?;
    let p_root = vm.push_root(Value::from_object(p));
    let r_live = vm.root_at(saved);
    settle_promise(vm, p, PROMISE_REJECTED, r_live).map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(p_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// `Promise.prototype.then(onFulfilled, onRejected)`
pub fn builtin_promise_then(vm: &mut Vm, this: Value, args: &[Value]) -> Result<Value, Value> {
    if !is_promise(vm, this) {
        return Err(vm.make_type_error("Promise.prototype.then called on non-Promise"));
    }
    let saved = vm.push_root(this);
    let on_f = args.first().copied().unwrap_or(Value::UNDEFINED);
    let on_r = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    vm.push_root(on_f);
    vm.push_root(on_r);
    let child = alloc_promise(vm).map_err(|_| vm.make_range_error("Out of memory"))?;
    let child_root = vm.push_root(Value::from_object(child));

    let p_live = vm.root_at(saved).as_ptr().unwrap();
    let f_live = vm.root_at(saved + 1);
    let r_live = vm.root_at(saved + 2);
    perform_promise_then(vm, p_live, f_live, r_live, child)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(child_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// `Promise.prototype.catch(onRejected)`
pub fn builtin_promise_catch(vm: &mut Vm, this: Value, args: &[Value]) -> Result<Value, Value> {
    let on_r = args.first().copied().unwrap_or(Value::UNDEFINED);
    builtin_promise_then(vm, this, &[Value::UNDEFINED, on_r])
}

/// `Promise.prototype.finally(onFinally)`
pub fn builtin_promise_finally(vm: &mut Vm, this: Value, args: &[Value]) -> Result<Value, Value> {
    let on_fin = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, on_fin) {
        return builtin_promise_then(vm, this, &[on_fin, on_fin]);
    }
    let saved = vm.push_root(this);
    vm.push_root(on_fin);
    let f_id = vm.register_bound_callback(BoundCallback::PromiseFinally {
        on_finally: on_fin,
        is_reject: false,
    });
    let f_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "", f_id)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let f_root = vm.push_root(Value::from_object(f_fn));
    let on_fin2 = vm.root_at(saved + 1);
    let r_id = vm.register_bound_callback(BoundCallback::PromiseFinally {
        on_finally: on_fin2,
        is_reject: true,
    });
    let r_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "", r_id)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let t_live = vm.root_at(saved);
    let f_live = vm.root_at(f_root);
    let res = builtin_promise_then(vm, t_live, &[f_live, Value::from_object(r_fn)])?;
    vm.pop_roots(saved);
    Ok(res)
}

/// `Promise.all` / `Promise.allSettled` / `Promise.race` / `Promise.any`.
pub fn builtin_promise_combinator(vm: &mut Vm, kind: u8, args: &[Value]) -> Result<Value, Value> {
    // kind: 0 = all, 1 = race, 2 = allSettled, 3 = any
    let items = crate::collections::collect_iterable(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
    let saved = vm.roots.handles.len();
    for &it in &items {
        vm.push_root(it);
    }
    let count = items.len();
    let out_p = alloc_promise(vm).map_err(|_| vm.make_range_error("Out of memory"))?;
    let out_root = vm.push_root(Value::from_object(out_p));

    if count == 0 {
        match kind {
            0 | 2 => {
                let empty = alloc_array(vm, 0, ElementsKind::PackedValues)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                let p_live = vm.root_at(out_root).as_ptr().unwrap();
                settle_promise(vm, p_live, PROMISE_FULFILLED, Value::from_object(empty))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            3 => {
                let err = vm.make_type_error("All promises were rejected");
                let p_live = vm.root_at(out_root).as_ptr().unwrap();
                settle_promise(vm, p_live, PROMISE_REJECTED, err)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            _ => {} // race([]) stays pending forever per spec
        }
        let res = vm.root_at(out_root);
        vm.pop_roots(saved);
        return Ok(res);
    }

    if kind == 1 {
        // Promise.race
        let (res_fn, rej_fn) = make_resolver_pair(vm, vm.root_at(out_root).as_ptr().unwrap())
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let rf_root = vm.push_root(res_fn);
        let rj_root = vm.push_root(rej_fn);
        for i in 0..count {
            let item = vm.root_at(saved + i);
            let p_val = builtin_promise_resolve(vm, &[item])?;
            let p_ptr = p_val.as_ptr().unwrap();
            perform_promise_then(vm, p_ptr, vm.root_at(rf_root), vm.root_at(rj_root), HeapPtr32::NULL)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
        }
        let res = vm.root_at(out_root);
        vm.pop_roots(saved);
        return Ok(res);
    }

    // Promise.all / allSettled / any
    let results_arr = alloc_array(vm, count, ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let res_arr_root = vm.push_root(Value::from_object(results_arr));
    for i in 0..count {
        array_set(vm, vm.root_at(res_arr_root).as_ptr().unwrap(), i, Value::UNDEFINED)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    }
    let counter_id = vm.roots.combinator_remaining.len() as u32;
    vm.roots.combinator_remaining.push(count as u32);
    let settled_id = vm.roots.promise_settled.len() as u32;
    vm.roots.promise_settled.push(false);

    for i in 0..count {
        let item = vm.root_at(saved + i);
        let p_val = builtin_promise_resolve(vm, &[item])?;
        let p_root = vm.push_root(p_val);

        let out_live = vm.root_at(out_root).as_ptr().unwrap();
        let arr_live = vm.root_at(res_arr_root).as_ptr().unwrap();
        let ful_id = vm.register_bound_callback(BoundCallback::PromiseCombStep {
            kind,
            is_reject: false,
            index: i as u32,
            out_promise: out_live,
            results_arr: arr_live,
            counter_id,
            settled_id,
        });
        let ful_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "", ful_id)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let ful_root = vm.push_root(Value::from_object(ful_fn));

        let out_live = vm.root_at(out_root).as_ptr().unwrap();
        let arr_live = vm.root_at(res_arr_root).as_ptr().unwrap();
        let rej_id = vm.register_bound_callback(BoundCallback::PromiseCombStep {
            kind,
            is_reject: true,
            index: i as u32,
            out_promise: out_live,
            results_arr: arr_live,
            counter_id,
            settled_id,
        });
        let rej_fn = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "", rej_id)
            .map_err(|_| vm.make_range_error("Out of memory"))?;

        let p_ptr = vm.root_at(p_root).as_ptr().unwrap();
        perform_promise_then(vm, p_ptr, vm.root_at(ful_root), Value::from_object(rej_fn), HeapPtr32::NULL)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        vm.pop_roots(p_root);
    }

    let res = vm.root_at(out_root);
    vm.pop_roots(saved);
    Ok(res)
}

/// `Promise.withResolvers()` (ES2024!)
pub fn builtin_promise_with_resolvers(vm: &mut Vm) -> Result<Value, Value> {
    let saved = vm.roots.handles.len();
    let p = alloc_promise(vm).map_err(|_| vm.make_range_error("Out of memory"))?;
    let p_root = vm.push_root(Value::from_object(p));
    let (res_fn, rej_fn) = make_resolver_pair(vm, p).map_err(|_| vm.make_range_error("Out of memory"))?;
    let r1 = vm.push_root(res_fn);
    let r2 = vm.push_root(rej_fn);
    let op = vm.roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(vm, op, 4).map_err(|_| vm.make_range_error("Out of memory"))?;
    let o_root = vm.push_root(Value::from_object(obj));
    let a_p = vm.roots.atoms.intern("promise");
    let a_res = vm.roots.atoms.intern("resolve");
    let a_rej = vm.roots.atoms.intern("reject");
    put_own_prop_unchecked(vm, vm.root_at(o_root).as_ptr().unwrap(), a_p, vm.root_at(p_root))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(o_root).as_ptr().unwrap(), a_res, vm.root_at(r1))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(o_root).as_ptr().unwrap(), a_rej, vm.root_at(r2))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(o_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// `queueMicrotask(callback)`
pub fn builtin_queue_microtask(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, cb) {
        return Err(vm.make_type_error("queueMicrotask argument must be a function"));
    }
    vm.roots.microtasks.push_back(MicrotaskJob {
        callback: cb,
        arg: Value::UNDEFINED,
        child: HeapPtr32::NULL,
        is_reject: false,
    });
    Ok(Value::UNDEFINED)
}

/// Execute a `PromiseCombStep` bound callback (used by `all`/`allSettled`/`any`).
#[allow(clippy::too_many_arguments)]
pub fn invoke_comb_step(
    vm: &mut Vm,
    kind: u8,
    is_reject: bool,
    index: u32,
    out_promise: HeapPtr32,
    results_arr: HeapPtr32,
    counter_id: u32,
    settled_id: u32,
    val: Value,
) -> Result<Value, Value> {
    if vm.roots.promise_settled[settled_id as usize] {
        return Ok(Value::UNDEFINED);
    }
    let saved = vm.push_root(Value::from_object(out_promise));
    vm.push_root(Value::from_object(results_arr));
    vm.push_root(val);

    match kind {
        0 => {
            // Promise.all
            if is_reject {
                vm.roots.promise_settled[settled_id as usize] = true;
                let p = vm.root_at(saved).as_ptr().unwrap();
                settle_promise(vm, p, PROMISE_REJECTED, val)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            } else {
                let arr = vm.root_at(saved + 1).as_ptr().unwrap();
                array_set(vm, arr, index as usize, val).map_err(|_| vm.make_range_error("Out of memory"))?;
                vm.roots.combinator_remaining[counter_id as usize] -= 1;
                if vm.roots.combinator_remaining[counter_id as usize] == 0 {
                    vm.roots.promise_settled[settled_id as usize] = true;
                    let p = vm.root_at(saved).as_ptr().unwrap();
                    let a = vm.root_at(saved + 1);
                    settle_promise(vm, p, PROMISE_FULFILLED, a)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                }
            }
        }
        2 => {
            // Promise.allSettled
            let op = vm.roots.intrinsics.object_proto;
            let entry = alloc_object_with_proto(vm, op, 2)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let e_root = vm.push_root(Value::from_object(entry));
            let a_status = vm.roots.atoms.intern("status");
            let status_s = vm
                .alloc_str(if is_reject { "rejected" } else { "fulfilled" })
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            put_own_prop_unchecked(vm, vm.root_at(e_root).as_ptr().unwrap(), a_status, Value::from_string(status_s))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let a_field = vm.roots.atoms.intern(if is_reject { "reason" } else { "value" });
            put_own_prop_unchecked(vm, vm.root_at(e_root).as_ptr().unwrap(), a_field, vm.root_at(saved + 2))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let arr = vm.root_at(saved + 1).as_ptr().unwrap();
            array_set(vm, arr, index as usize, vm.root_at(e_root))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            vm.roots.combinator_remaining[counter_id as usize] -= 1;
            if vm.roots.combinator_remaining[counter_id as usize] == 0 {
                vm.roots.promise_settled[settled_id as usize] = true;
                let p = vm.root_at(saved).as_ptr().unwrap();
                let a = vm.root_at(saved + 1);
                settle_promise(vm, p, PROMISE_FULFILLED, a)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
        }
        3 => {
            // Promise.any
            if !is_reject {
                vm.roots.promise_settled[settled_id as usize] = true;
                let p = vm.root_at(saved).as_ptr().unwrap();
                resolve_promise(vm, p, val).map_err(|_| vm.make_range_error("Out of memory"))?;
            } else {
                let arr = vm.root_at(saved + 1).as_ptr().unwrap();
                array_set(vm, arr, index as usize, val).map_err(|_| vm.make_range_error("Out of memory"))?;
                vm.roots.combinator_remaining[counter_id as usize] -= 1;
                if vm.roots.combinator_remaining[counter_id as usize] == 0 {
                    vm.roots.promise_settled[settled_id as usize] = true;
                    let err = vm.make_type_error("All promises were rejected");
                    let p = vm.root_at(saved).as_ptr().unwrap();
                    settle_promise(vm, p, PROMISE_REJECTED, err)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                }
            }
        }
        _ => {}
    }
    let _ = (array_get, array_len);
    vm.pop_roots(saved);
    Ok(Value::UNDEFINED)
}
