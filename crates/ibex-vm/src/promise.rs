//! ES2024 `Promise` state machine and fuel-metered FIFO microtask queue.
//!
//! All queued microtasks and resolver bindings live inside `VmRoots` so moving GC
//! relocates every pointer accurately, and reaction attachment fires write barriers.
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — Promise cell & microtask queue

use crate::abi::{DISPATCH_BUDGET, DISPATCH_OK, DISPATCH_OOM, DISPATCH_THROW};
use crate::builtins::BuiltinId;
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_len, array_set,
    get_prop_by_atom, put_own_prop_unchecked,
};
use crate::vm::{BoundCallback, MicrotaskJob, RunOutcome, Vm, VmError};
use ibex_heap::{
    CellHeader, CellKind, ElementsKind, OutOfMemory, PromiseCell, SmallValueArrayCell, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

#[inline]
fn clear_throw_status(vm: &mut Vm) {
    vm.state.status = DISPATCH_OK;
    vm.state.exception = Value::UNDEFINED;
    vm.roots.pending_exception = Value::UNDEFINED;
    vm.last_throw_frames.clear();
}

/// Outcome of a pausable microtask-drain pass (`drain_microtasks_stepped`).
pub(crate) enum DrainStepOutcome {
    Done,
    PausedQueue,
    PausedFrame(HeapPtr32),
}

pub const PROMISE_PENDING: u16 = 0;
pub const PROMISE_FULFILLED: u16 = 1;
pub const PROMISE_REJECTED: u16 = 2;

/// Allocate a new pending `PromiseCell` (fast nursery bump path avoids full VmState sync).
#[inline]
pub fn alloc_promise(vm: &mut Vm) -> Result<HeapPtr32, OutOfMemory> {
    let sz = core::mem::size_of::<PromiseCell>() as u32;
    let ptr = if !vm.heap.gc_stress && !vm.heap.is_poisoned() && vm.state.nursery_ptr + sz <= vm.state.nursery_end {
        let off = vm.state.nursery_ptr;
        vm.state.nursery_ptr = off + sz;
        vm.heap.nursery_ptr = off + sz;
        HeapPtr32::new(off)
    } else {
        vm.alloc_gc(sz as usize)?
    };
    let proto = vm.roots.intrinsics.promise_proto;
    unsafe {
        let cell = vm.heap.cage_base().add(ptr.raw() as usize) as *mut PromiseCell;
        (*cell).header = CellHeader::new(CellKind::Promise, 0, PROMISE_PENDING, 0);
        (*cell).proto = proto;
        (*cell).result = SmallValue::UNDEFINED;
        (*cell).reactions = HeapPtr32::NULL;
        (*cell).props = HeapPtr32::NULL;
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

use crate::proxy::is_callable;

/// Create a `(resolve, reject)` pair sharing a single one-shot `settled` flag.
///
/// @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — RootScope eliminates ?-return leaks
pub fn make_resolver_pair(vm: &mut Vm, promise: HeapPtr32) -> Result<(Value, Value), OutOfMemory> {
    let mut scope = vm.root_scope();
    let h_p = scope.root(Value::from_object(promise));
    let res_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)?;
    let h_res = scope.root(Value::from_object(res_fn));
    let rej_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)?;

    let p_live = scope.get_ptr(h_p);
    let res_live = scope.get_ptr(h_res);
    let vm = scope.vm();
    let settled_id = vm.roots.promise_settled.len() as u32;
    vm.roots.promise_settled.push(false);
    vm.attach_bound_callback(
        res_live,
        BoundCallback::PromiseResolve {
            promise: p_live,
            settled_id,
        },
    );
    vm.attach_bound_callback(
        rej_fn,
        BoundCallback::PromiseReject {
            promise: p_live,
            settled_id,
        },
    );

    Ok((scope.get(h_res), Value::from_object(rej_fn)))
}

/// Fulfill or reject a pending `Promise` and enqueue all attached reactions as microtasks.
pub fn settle_promise(
    vm: &mut Vm,
    promise: HeapPtr32,
    state: u16,
    val: Value,
) -> Result<(), OutOfMemory> {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(promise) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Promise) || hdr.aux() != PROMISE_PENDING {
        return Ok(());
    }

    let (p_live, val_live, sv) = if let Ok(sv) = SmallValue::try_pack_inline(val) {
        (promise, val, sv)
    } else {
        let mut scope = vm.root_scope();
        let (h_p, h_val) = (scope.root(Value::from_object(promise)), scope.root(val));
        let sv = scope.vm().pack_small_value(val)?;
        (scope.get_ptr(h_p), scope.get(h_val), sv)
    };

    let reactions_ptr = unsafe {
        let cell = vm.heap.ptr_to_raw(p_live) as *mut PromiseCell;
        (*cell).header = CellHeader::new(CellKind::Promise, 0, state, 0);
        (*cell).result = sv;
        let r = (*cell).reactions;
        (*cell).reactions = HeapPtr32::NULL;
        r
    };
    if !vm.heap.is_nursery(p_live) {
        vm.heap.write_barrier_sv(p_live, sv);
    }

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
            vm.enqueue_microtask(MicrotaskJob {
                callback: cb,
                arg: val_live,
                child,
                is_reject,
            })?;
            i += 3;
        }
    } else if state == PROMISE_REJECTED {
        vm.record_unhandled_rejection(p_live);
    }
    Ok(())
}

/// Resolve a Promise (adopting a passed Promise / thenable if applicable).
pub fn resolve_promise(vm: &mut Vm, promise: HeapPtr32, val: Value) -> Result<(), OutOfMemory> {
    if val.as_ptr() == Some(promise) && val.is_object() {
        let mut scope = vm.root_scope();
        let h_p = scope.root(Value::from_object(promise));
        let err = scope.vm().make_type_error("Chaining cycle detected for promise");
        let p_live = scope.get_ptr(h_p);
        return settle_promise(scope.vm(), p_live, PROMISE_REJECTED, err);
    }
    if is_promise(vm, val) {
        let p_ptr = val.as_ptr().unwrap();
        let (has_own_props, proto_ok) = unsafe {
            let pc = &*(vm.heap.ptr_to_raw(p_ptr) as *const PromiseCell);
            (!pc.props.is_null(), pc.proto == vm.roots.intrinsics.promise_proto)
        };
        if proto_ok && !has_own_props && crate::object_fast::is_promise_then_clean(vm) {
            // Adopt `inner` directly via `child = promise` (0 NativeFnCells / BoundCallbacks!).
            return perform_promise_then(vm, p_ptr, Value::UNDEFINED, Value::UNDEFINED, promise);
        }
    }
    // Check for thenable object (`.then` callable): read property during resolution,
    // enqueue the invocation as a PromiseResolveThenableJob (never invoke inline!).
    if val.is_object() {
        let mut scope = vm.root_scope();
        let h_p = scope.root(Value::from_object(promise));
        let h_val = scope.root(val);
        let then_atom = scope.vm_ref().wk.then;
        let then_fn = get_prop_by_atom(scope.vm(), val, then_atom);
        if scope.vm_ref().state.status == DISPATCH_THROW {
            let exc = scope.vm_ref().state.exception;
            clear_throw_status(scope.vm());
            let p_live = scope.get_ptr(h_p);
            return settle_promise(scope.vm(), p_live, PROMISE_REJECTED, exc);
        }
        if is_callable(scope.vm_ref(), then_fn) {
            let h_then = scope.root(then_fn);
            let p_live = scope.get_ptr(h_p);
            let (res_fn, rej_fn) = make_resolver_pair(scope.vm(), p_live)?;
            let h_res = scope.root(res_fn);
            let h_rej = scope.root(rej_fn);
            let helper_fn = alloc_native_fn(scope.vm(), BuiltinId::PromiseResolve as u32, "", 1)?;
            let h_helper = scope.root(Value::from_object(helper_fn));
            let job_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)?;
            let h_live = scope.get(h_helper);
            let v_live = scope.get(h_val);
            let tf_live = scope.get(h_then);
            let res_live = scope.get(h_res);
            let rej_live = scope.get(h_rej);
            let vm = scope.vm();
            vm.attach_bound_callback(
                job_fn,
                BoundCallback::BoundFn {
                    target: h_live,
                    this_arg: v_live,
                    preset_args: vec![tf_live, res_live, rej_live],
                },
            );
            vm.enqueue_microtask(MicrotaskJob {
                callback: Value::from_object(job_fn),
                arg: Value::UNDEFINED,
                child: HeapPtr32::NULL,
                is_reject: false,
            })?;
            return Ok(());
        }
        let p_live = scope.get_ptr(h_p);
        let v_live = scope.get(h_val);
        return settle_promise(scope.vm(), p_live, PROMISE_FULFILLED, v_live);
    }
    settle_promise(vm, promise, PROMISE_FULFILLED, val)
}

/// Execute a queued `PromiseResolveThenableJob(thenable, thenFn, resolve, reject)`.
pub fn invoke_resolve_thenable_job(
    vm: &mut Vm,
    thenable: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let then_fn = args.first().copied().unwrap_or(Value::UNDEFINED);
    let res_fn = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let rej_fn = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_rej = scope.root(rej_fn);
    if let Err(err) = scope.vm().call_value(then_fn, thenable, &[res_fn, rej_fn]) {
        if scope.vm_ref().state.status == DISPATCH_BUDGET || scope.vm_ref().state.status == DISPATCH_OOM {
            return Err(err);
        }
        if scope.vm_ref().state.status == DISPATCH_THROW {
            clear_throw_status(scope.vm());
        }
        let rej_live = scope.get(h_rej);
        let _ = scope.vm().call_value(rej_live, Value::UNDEFINED, &[err]);
    }
    Ok(Value::UNDEFINED)
}

/// Attach a reaction triple `[onFulfilled, onRejected, child]` to `promise`.
pub fn perform_promise_then(
    vm: &mut Vm,
    promise: HeapPtr32,
    on_fulfilled: Value,
    on_rejected: Value,
    child: HeapPtr32,
) -> Result<(), OutOfMemory> {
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
    let mut scope = vm.root_scope();
    let h_p = scope.root(Value::from_object(promise));
    let h_f = scope.root(on_f);
    let h_r = scope.root(on_r);
    let h_child = (!child.is_null()).then(|| scope.root(Value::from_object(child)));

    let p_live = scope.get_ptr(h_p);
    let (state, result_sv, reactions_ptr) = unsafe {
        let cell = &*(scope.vm_ref().heap.ptr_to_raw(p_live) as *const PromiseCell);
        (cell.header.aux(), cell.result, cell.reactions)
    };

    if state != PROMISE_PENDING {
        let res_val = scope.vm_ref().unpack_small_value(result_sv);
        let is_reject = state == PROMISE_REJECTED;
        if is_reject {
            scope.vm().clear_unhandled_rejection(p_live);
        }
        let cb = if is_reject { scope.get(h_r) } else { scope.get(h_f) };
        let child_live = h_child.map_or(HeapPtr32::NULL, |h| scope.get_ptr(h));
        scope.vm().enqueue_microtask(MicrotaskJob {
            callback: cb,
            arg: res_val,
            child: child_live,
            is_reject,
        })?;
        return Ok(());
    }

    // Append [on_f, on_r, child] to promise.reactions SmallValueArray (growing if needed).
    let (old_len, old_cap) = if reactions_ptr.is_null() {
        (0u32, 0u32)
    } else {
        unsafe {
            let arr = &*(scope.vm_ref().heap.ptr_to_raw(reactions_ptr) as *const SmallValueArrayCell);
            (arr.len, arr.header.extra)
        }
    };
    let need = old_len + 3;
    let arr_ptr = if need <= old_cap {
        reactions_ptr
    } else {
        let new_cap = (old_cap * 2).max(6).max(need);
        let sz = sv_array_size(new_cap);
        let vm = scope.vm();
        let new_arr = if !vm.heap.gc_stress && !vm.heap.is_poisoned() && new_cap <= 256
            && vm.state.nursery_ptr.checked_add(sz as u32).is_some_and(|n| n <= vm.state.nursery_end)
        {
            let off = vm.state.nursery_ptr;
            vm.state.nursery_ptr = off + sz as u32;
            vm.heap.nursery_ptr = off + sz as u32;
            HeapPtr32::new(off)
        } else {
            vm.alloc_gc(sz)?
        };
        let p_cur = scope.get_ptr(h_p);
        let vm = scope.vm();
        let old_r = unsafe { (*(vm.heap.ptr_to_raw(p_cur) as *const PromiseCell)).reactions };
        unsafe {
            let dst_raw = vm.state.cage_base.add(new_arr.raw() as usize);
            let dst = dst_raw as *mut SmallValueArrayCell;
            (*dst).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, new_cap);
            (*dst).len = old_len;
            (*dst).pad = 0;
            let dst_slots = core::slice::from_raw_parts_mut(
                dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                new_cap as usize,
            );
            if !old_r.is_null() && old_len > 0 {
                let src = vm.heap.ptr_to_raw(old_r);
                core::ptr::copy_nonoverlapping(
                    src.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                    dst_slots.as_mut_ptr(),
                    old_len as usize,
                );
            }
            dst_slots[old_len as usize..].fill(SmallValue::EMPTY);
            let cell = vm.heap.ptr_to_raw(p_cur) as *mut PromiseCell;
            (*cell).reactions = new_arr;
        }
        if !old_r.is_null() && old_len > 0 && !vm.heap.is_nursery(new_arr) {
            vm.heap.remember_container(new_arr);
        }
        vm.heap.write_barrier_ptr(p_cur, new_arr);
        new_arr
    };

    // @ref LLP 0007.011#24-nursery-bump-alloc-for-nativefncell-arraycell--promise-reactions-pic_cachers-arrayrs-promisers — inline reaction pack + nursery barrier skip
    let h_arr = scope.root(Value::from_cell(arr_ptr));
    let (fv, rv) = (scope.get(h_f), scope.get(h_r));
    let sv_f = if let Ok(s) = SmallValue::try_pack_inline(fv) { s } else { scope.vm().pack_small_value(fv)? };
    let sv_r = if let Ok(s) = SmallValue::try_pack_inline(rv) { s } else { scope.vm().pack_small_value(rv)? };
    let child_live = h_child.map_or(SmallValue::UNDEFINED, |h| SmallValue::from_object(scope.get_ptr(h)));
    let arr_live = scope.get_ptr(h_arr);
    let vm = scope.vm();
    unsafe {
        let dst = vm.heap.ptr_to_raw(arr_live) as *mut SmallValueArrayCell;
        let idx = (*dst).len as usize;
        let slots = (dst as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        *slots.add(idx) = sv_f;
        *slots.add(idx + 1) = sv_r;
        *slots.add(idx + 2) = child_live;
        (*dst).len = (idx + 3) as u32;
    }
    if !vm.heap.is_nursery(arr_live) {
        vm.heap.write_barrier_sv(arr_live, sv_f);
        vm.heap.write_barrier_sv(arr_live, sv_r);
        vm.heap.write_barrier_sv(arr_live, child_live);
    }
    Ok(())
}

/// Drain the realm's FIFO microtask queue while cooperatively consuming VM fuel.
pub fn drain_microtasks(vm: &mut Vm) -> Result<(), VmError> {
    match drain_microtasks_stepped(vm, false) {
        Ok(DrainStepOutcome::Done) => Ok(()),
        Ok(DrainStepOutcome::PausedQueue | DrainStepOutcome::PausedFrame(_))
        | Err(VmError::BudgetExceeded) => {
            vm.roots.microtasks.clear();
            Err(VmError::BudgetExceeded)
        }
        Err(e) => Err(e),
    }
}

fn is_js_invoking_native_job(vm: &Vm, cb: Value) -> bool {
    let Some(ptr) = cb.as_ptr() else {
        return false;
    };
    if !cb.is_object() {
        return false;
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::NativeFn) || hdr.extra != BuiltinId::BoundCallback as u32 {
        return false;
    }
    let cap = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::NativeFnCell)).bound_cap };
    matches!(
        vm.roots.bound_callbacks.get(cap as usize),
        Some(BoundCallback::PromiseFinally { .. } | BoundCallback::BoundFn { .. })
    )
}

/// Resumable microtask queue drainer used by `run_module_stepped` / `resume_with_fuel`.
/// Never drops a queued job on fuel exhaustion; pauses cleanly before dequeueing or
/// mid-execution inside a JS microtask closure.
pub(crate) fn drain_microtasks_stepped(
    vm: &mut Vm,
    allow_pause: bool,
) -> Result<DrainStepOutcome, VmError> {
    while !vm.roots.microtasks.is_empty() {
        if allow_pause && vm.pause_pending {
            vm.pause_pending = false;
            return Ok(DrainStepOutcome::PausedQueue);
        }
        let need_extra = allow_pause
            && vm.roots.microtasks.front().is_some_and(|j| is_js_invoking_native_job(vm, j.callback));
        let min_fuel = if need_extra { 2 } else { 1 };
        if vm.state.fuel_remaining_u64 < min_fuel {
            return if allow_pause {
                Ok(DrainStepOutcome::PausedQueue)
            } else {
                Err(VmError::BudgetExceeded)
            };
        }
        vm.charge_fuel(1)?;
        let job = vm.roots.microtasks.pop_front().unwrap();
        let mut scope = vm.root_scope();
        let h_cb = scope.root(job.callback);
        let h_arg = scope.root(job.arg);
        let h_child = (!job.child.is_null()).then(|| scope.root(Value::from_object(job.child)));

        let cb = scope.get(h_cb);
        let arg = scope.get(h_arg);
        if is_callable(scope.vm_ref(), cb) {
            let cb_ptr = cb.as_ptr().unwrap();
            let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(cb_ptr) as *const CellHeader) };
            if hdr.kind() == Some(CellKind::Closure) {
                let (fn_id, mod_id) = unsafe {
                    let cl = &*(scope.vm_ref().heap.ptr_to_raw(cb_ptr) as *const ibex_heap::ClosureCell);
                    (cl.header.extra, cl.module_id)
                };
                let code_ptr = scope.vm().ensure_verified_in(mod_id, fn_id)?;
                match scope.vm().enter_closure_inner(
                    mod_id,
                    fn_id,
                    code_ptr,
                    cb,
                    Value::UNDEFINED,
                    &[arg],
                    allow_pause,
                ) {
                    Ok(RunOutcome::OutOfFuel) => {
                        let child_live = h_child.map_or(HeapPtr32::NULL, |h| scope.get_ptr(h));
                        return Ok(DrainStepOutcome::PausedFrame(child_live));
                    }
                    Ok(RunOutcome::Completed(v)) => {
                        if let Some(hc) = h_child {
                            let child_live = scope.get_ptr(hc);
                            resolve_promise(scope.vm(), child_live, v).map_err(|_| VmError::OutOfMemory)?;
                        }
                    }
                    Err(VmError::Thrown(msg)) => {
                        let exc = scope.vm_ref().roots.pending_exception;
                        clear_throw_status(scope.vm());
                        if let Some(hc) = h_child {
                            let child_live = scope.get_ptr(hc);
                            settle_promise(scope.vm(), child_live, PROMISE_REJECTED, exc)
                                .map_err(|_| VmError::OutOfMemory)?;
                        } else {
                            scope.vm().roots.pending_exception = exc;
                            return Err(VmError::Thrown(msg));
                        }
                    }
                    Err(e) => return Err(e),
                }
            } else {
                if allow_pause {
                    scope.vm().nested_rust_depth += 1;
                }
                let res = scope.vm().call_value(cb, Value::UNDEFINED, &[arg]);
                if allow_pause {
                    scope.vm().nested_rust_depth -= 1;
                }
                if scope.vm_ref().overdraw_exceeded || scope.vm_ref().state.status == DISPATCH_BUDGET {
                    scope.vm().state.status = DISPATCH_OK;
                    scope.vm().overdraw_exceeded = false;
                    return Err(VmError::BudgetExceeded);
                }
                match res {
                    Ok(v) => {
                        if let Some(hc) = h_child {
                            let child_live = scope.get_ptr(hc);
                            resolve_promise(scope.vm(), child_live, v).map_err(|_| VmError::OutOfMemory)?;
                        }
                    }
                    Err(e) => {
                        if scope.vm_ref().state.status == DISPATCH_THROW {
                            clear_throw_status(scope.vm());
                        }
                        if let Some(hc) = h_child {
                            let child_live = scope.get_ptr(hc);
                            settle_promise(scope.vm(), child_live, PROMISE_REJECTED, e)
                                .map_err(|_| VmError::OutOfMemory)?;
                        } else {
                            scope.vm().roots.pending_exception = e;
                            let msg = scope.vm().format_thrown(e);
                            return Err(VmError::Thrown(msg));
                        }
                    }
                }
            }
        } else if let Some(hc) = h_child {
            let child_live = scope.get_ptr(hc);
            if job.is_reject {
                settle_promise(scope.vm(), child_live, PROMISE_REJECTED, arg)
                    .map_err(|_| VmError::OutOfMemory)?;
            } else {
                resolve_promise(scope.vm(), child_live, arg).map_err(|_| VmError::OutOfMemory)?;
            }
        }
    }
    if allow_pause && vm.pause_pending {
        vm.pause_pending = false;
        return Ok(DrainStepOutcome::PausedQueue);
    }
    Ok(DrainStepOutcome::Done)
}

/// `new Promise(executor)`
pub fn builtin_promise_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let executor = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, executor) {
        return Err(vm.make_type_error("Promise resolver is not a function"));
    }
    let mut scope = vm.root_scope();
    let h_exec = scope.root(executor);
    let p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_p = scope.root(Value::from_object(p));
    let (res_fn, rej_fn) =
        make_resolver_pair(scope.vm(), p).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_res = scope.root(res_fn);
    let h_rej = scope.root(rej_fn);
    let exec_live = scope.get(h_exec);
    let res_live = scope.get(h_res);
    let rej_live = scope.get(h_rej);
    if let Err(err) = scope.vm().call_value(exec_live, Value::UNDEFINED, &[res_live, rej_live]) {
        if scope.vm_ref().state.status == DISPATCH_BUDGET || scope.vm_ref().state.status == DISPATCH_OOM {
            let is_budget =
                scope.vm_ref().state.status == DISPATCH_BUDGET && scope.vm_ref().roots.active_frames > 0;
            return if is_budget {
                Ok(Value::UNDEFINED)
            } else {
                Err(err)
            };
        }
        if scope.vm_ref().state.status == DISPATCH_THROW {
            clear_throw_status(scope.vm());
        }
        // Pass thrown error to the executor's original reject function so a prior
        // `resolve(...)` (even to a still-pending Promise) keeps ownership!
        let rej_now = scope.get(h_rej);
        let _ = scope.vm().call_value(rej_now, Value::UNDEFINED, &[err]);
    }
    Ok(scope.get(h_p))
}

/// `Promise.resolve(val)`
pub fn builtin_promise_resolve(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let val = args.first().copied().unwrap_or(Value::UNDEFINED);
    if is_promise(vm, val) {
        return Ok(val);
    }
    if !val.is_object() {
        let mut scope = vm.root_scope();
        let h_val = scope.root(val);
        let p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_p = scope.root(Value::from_object(p));
        let vv = scope.get(h_val);
        let sv = scope.vm().pack_small_value(vv).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let p_live = scope.get_ptr(h_p);
        unsafe {
            let cell = scope.vm_ref().heap.ptr_to_raw(p_live) as *mut PromiseCell;
            (*cell).header = CellHeader::new(CellKind::Promise, 0, PROMISE_FULFILLED, 0);
            (*cell).result = sv;
        }
        scope.vm().heap.write_barrier_sv(p_live, sv);
        return Ok(Value::from_object(p_live));
    }
    let mut scope = vm.root_scope();
    let h_val = scope.root(val);
    let p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_p = scope.root(Value::from_object(p));
    let v_live = scope.get(h_val);
    resolve_promise(scope.vm(), p, v_live).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_p))
}

/// `Promise.reject(reason)`
pub fn builtin_promise_reject(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let reason = args.first().copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_reason = scope.root(reason);
    let p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_p = scope.root(Value::from_object(p));
    let r_live = scope.get(h_reason);
    settle_promise(scope.vm(), p, PROMISE_REJECTED, r_live)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_p))
}

/// `Promise.prototype.then(onFulfilled, onRejected)`
pub fn builtin_promise_then(vm: &mut Vm, this: Value, args: &[Value]) -> Result<Value, Value> {
    if !is_promise(vm, this) {
        return Err(vm.make_type_error("Promise.prototype.then called on non-Promise"));
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this);
    let h_f = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_r = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let child = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_child = scope.root(Value::from_object(child));

    let p_live = scope.get_ptr(h_this);
    let f_live = scope.get(h_f);
    let r_live = scope.get(h_r);
    perform_promise_then(scope.vm(), p_live, f_live, r_live, child)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_child))
}

/// `Promise.prototype.catch(onRejected)`
pub fn builtin_promise_catch(vm: &mut Vm, this: Value, args: &[Value]) -> Result<Value, Value> {
    let on_r = args.first().copied().unwrap_or(Value::UNDEFINED);
    builtin_promise_then(vm, this, &[Value::UNDEFINED, on_r])
}

/// `Promise.prototype.finally(onFinally)` (plus internal valueThunk/thrower continuations).
pub fn builtin_promise_finally(
    vm: &mut Vm,
    this: Value,
    args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    if bound_cap == 1 {
        return Ok(this);
    }
    if bound_cap == 2 {
        return Err(this);
    }
    let on_fin = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, on_fin) {
        return builtin_promise_then(vm, this, &[on_fin, on_fin]);
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this);
    let h_fin = scope.root(on_fin);
    let f_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let fin_live = scope.get(h_fin);
    scope.vm().attach_bound_callback(
        f_fn,
        BoundCallback::PromiseFinally {
            on_finally: fin_live,
            is_reject: false,
        },
    );
    let h_f = scope.root(Value::from_object(f_fn));
    let r_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let fin_live = scope.get(h_fin);
    scope.vm().attach_bound_callback(
        r_fn,
        BoundCallback::PromiseFinally {
            on_finally: fin_live,
            is_reject: true,
        },
    );
    let t_live = scope.get(h_this);
    let f_live = scope.get(h_f);
    builtin_promise_then(scope.vm(), t_live, &[f_live, Value::from_object(r_fn)])
}

/// Intercept `BoundCallback::PromiseFinally` to adopt and await the cleanup result per ECMA-262 §27.2.5.3.
pub fn try_invoke_promise_finally_cb(
    vm: &mut Vm,
    cb_id: u32,
    args: &[Value],
) -> Option<Result<Value, Value>> {
    let (on_finally, is_reject) = match vm.roots.bound_callbacks.get(cb_id as usize) {
        Some(BoundCallback::PromiseFinally {
            on_finally,
            is_reject,
        }) => (*on_finally, *is_reject),
        _ => return None,
    };
    let val = args.first().copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_val = scope.root(val);
    let _h_fin = scope.root(on_finally);

    let cleanup_res = match scope.vm().call_value(on_finally, Value::UNDEFINED, &[]) {
        Ok(v) => v,
        Err(e) => return Some(Err(e)),
    };
    let cleanup_promise = match builtin_promise_resolve(scope.vm(), &[cleanup_res]) {
        Ok(p) => p,
        Err(e) => return Some(Err(e)),
    };
    let h_p = scope.root(cleanup_promise);

    let thunk_cap = if is_reject { 2u32 } else { 1u32 };
    let thunk_fn = match alloc_native_fn(scope.vm(), BuiltinId::PromiseFinally as u32, "", thunk_cap) {
        Ok(f) => f,
        Err(_) => return Some(Err(scope.vm().make_range_error("Out of memory"))),
    };
    let h_thunk = scope.root(Value::from_object(thunk_fn));
    let cont_fn = match alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX) {
        Ok(f) => f,
        Err(_) => return Some(Err(scope.vm().make_range_error("Out of memory"))),
    };
    let thunk_live = scope.get(h_thunk);
    let val_live = scope.get(h_val);
    scope.vm().attach_bound_callback(
        cont_fn,
        BoundCallback::BoundFn {
            target: thunk_live,
            this_arg: val_live,
            preset_args: Vec::new(),
        },
    );
    let p_live = scope.get(h_p);
    Some(builtin_promise_then(scope.vm(), p_live, &[Value::from_object(cont_fn)]))
}

/// `Promise.all` / `Promise.allSettled` / `Promise.race` / `Promise.any`.
pub fn builtin_promise_combinator(
    vm: &mut Vm,
    this_val: Value,
    kind: u8,
    args: &[Value],
) -> Result<Value, Value> {
    // kind: 0 = all, 1 = race, 2 = allSettled, 3 = any
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let iterable = args.first().copied().unwrap_or(Value::UNDEFINED);
    let h_iter = scope.root(iterable);

    let is_default_promise =
        this_val == Value::from_object(scope.vm_ref().roots.intrinsics.promise_ctor);
    let out_p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out_p));

    // Per ES2024 27.2.4.1–7: abrupt completions during GetIterator/IteratorStep/IteratorValue
    // MUST reject the returned promise (`IfAbruptRejectPromise`), never throw synchronously.
    let iter_v = scope.get(h_iter);
    let items = match crate::collections::collect_iterable(scope.vm(), iter_v) {
        Ok(v) => v,
        Err(reason) => {
            let p_live = scope.get_ptr(h_out);
            settle_promise(scope.vm(), p_live, PROMISE_REJECTED, reason)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            return Ok(scope.get(h_out));
        }
    };
    let h_items = scope.root_slice(&items);
    let count = scope.slice_len(h_items);

    if !is_default_promise && count > 0 && kind == 2 {
        // Generic `Promise.allSettled.call(C, iterable)` calls `C.resolve(item).then(onFul, onRej)`.
        let a_resolve = scope.vm().roots.atoms.intern("resolve");
        let a_then = scope.vm().roots.atoms.intern("then");
        let this_v = scope.get(h_this);
        let resolve_fn = crate::object::get_prop_result(scope.vm(), this_v, a_resolve, None)?;
        let h_res_fn = scope.root(resolve_fn);
        let results_arr = alloc_array(scope.vm(), count, ElementsKind::PackedValues)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_arr = scope.root(Value::from_object(results_arr));
        let counter_pin = scope.vm().pin_combinator_remaining(count as u32);
        let settled_pin = scope.vm().pin_promise_settled(false);
        for i in 0..count {
            let item = scope.slice_get(h_items, i);
            let res_fn_v = scope.get(h_res_fn);
            let this_v = scope.get(h_this);
            let next_p = scope.vm().call_value(res_fn_v, this_v, &[item])?;
            let h_np = scope.root(next_p);
            let ful_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_ful = scope.root(Value::from_object(ful_fn));
            let rej_fn = alloc_native_fn(scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_rej = scope.root(Value::from_object(rej_fn));
            let np_v = scope.get(h_np);
            let then_fn = crate::object::get_prop_result(scope.vm(), np_v, a_then, None)?;
            if is_callable(scope.vm_ref(), then_fn) {
                let np_v = scope.get(h_np);
                let ful_v = scope.get(h_ful);
                let rej_v = scope.get(h_rej);
                let _ = scope.vm().call_value(then_fn, np_v, &[ful_v, rej_v])?;
            }
        }
        scope.vm().unpin_settled(settled_pin);
        scope.vm().unpin_counter(counter_pin);
        let _ = h_arr;
        return Ok(scope.get(h_out));
    }

    if count == 0 {
        match kind {
            0 | 2 => {
                let empty = alloc_array(scope.vm(), 0, ElementsKind::PackedValues)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let p_live = scope.get_ptr(h_out);
                settle_promise(scope.vm(), p_live, PROMISE_FULFILLED, Value::from_object(empty))
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            }
            3 => {
                let err = scope.vm().make_type_error("All promises were rejected");
                let p_live = scope.get_ptr(h_out);
                settle_promise(scope.vm(), p_live, PROMISE_REJECTED, err)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            }
            _ => {} // race([]) stays pending forever per spec
        }
        return Ok(scope.get(h_out));
    }

    if kind == 1 {
        // Promise.race
        let out_ptr = scope.get_ptr(h_out);
        let (res_fn, rej_fn) = make_resolver_pair(scope.vm(), out_ptr)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_rf = scope.root(res_fn);
        let h_rj = scope.root(rej_fn);
        for i in 0..count {
            let item = scope.slice_get(h_items, i);
            let p_val = builtin_promise_resolve(scope.vm(), &[item])?;
            let p_ptr = p_val.as_ptr().unwrap();
            let rf = scope.get(h_rf);
            let rj = scope.get(h_rj);
            perform_promise_then(scope.vm(), p_ptr, rf, rj, HeapPtr32::NULL)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        }
        return Ok(scope.get(h_out));
    }

    // Promise.all / allSettled / any
    let results_arr = alloc_array(scope.vm(), count, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_arr = scope.root(Value::from_object(results_arr));
    for i in 0..count {
        let arr_ptr = scope.get_ptr(h_arr);
        array_set(scope.vm(), arr_ptr, i, Value::UNDEFINED)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    let counter_pin = scope.vm().pin_combinator_remaining(count as u32);
    let settled_pin = scope.vm().pin_promise_settled(false);

    let loop_res: Result<(), Value> = (|| {
        for i in 0..count {
            let mut iter_scope = scope.sub_scope();
            let item = iter_scope.slice_get(h_items, i);
            let p_val = builtin_promise_resolve(iter_scope.vm(), &[item])?;
            let h_p = iter_scope.root(p_val);

            let ful_fn = alloc_native_fn(iter_scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
                .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))?;
            let out_live = iter_scope.get_ptr(h_out);
            let arr_live = iter_scope.get_ptr(h_arr);
            let cid = iter_scope.vm_ref().pinned_counter(counter_pin);
            let sid = iter_scope.vm_ref().pinned_settled(settled_pin);
            iter_scope.vm().attach_bound_callback(
                ful_fn,
                BoundCallback::PromiseCombStep {
                    kind,
                    is_reject: false,
                    index: i as u32,
                    out_promise: out_live,
                    results_arr: arr_live,
                    counter_id: cid,
                    settled_id: sid,
                },
            );
            let h_ful = iter_scope.root(Value::from_object(ful_fn));

            let rej_fn = alloc_native_fn(iter_scope.vm(), BuiltinId::BoundCallback as u32, "", u32::MAX)
                .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))?;
            let out_live = iter_scope.get_ptr(h_out);
            let arr_live = iter_scope.get_ptr(h_arr);
            let cid = iter_scope.vm_ref().pinned_counter(counter_pin);
            let sid = iter_scope.vm_ref().pinned_settled(settled_pin);
            iter_scope.vm().attach_bound_callback(
                rej_fn,
                BoundCallback::PromiseCombStep {
                    kind,
                    is_reject: true,
                    index: i as u32,
                    out_promise: out_live,
                    results_arr: arr_live,
                    counter_id: cid,
                    settled_id: sid,
                },
            );

            let p_ptr = iter_scope.get_ptr(h_p);
            let ful_v = iter_scope.get(h_ful);
            perform_promise_then(
                iter_scope.vm(),
                p_ptr,
                ful_v,
                Value::from_object(rej_fn),
                HeapPtr32::NULL,
            )
            .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))?;
        }
        Ok(())
    })();

    scope.vm().unpin_settled(settled_pin);
    scope.vm().unpin_counter(counter_pin);
    loop_res?;
    Ok(scope.get(h_out))
}

/// `Promise.withResolvers()` (ES2024!)
pub fn builtin_promise_with_resolvers(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    if !this_val.is_object() {
        return Err(vm.make_type_error("Promise.withResolvers called on non-object"));
    }
    let mut scope = vm.root_scope();
    let p = alloc_promise(scope.vm()).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_p = scope.root(Value::from_object(p));
    let (res_fn, rej_fn) =
        make_resolver_pair(scope.vm(), p).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_r1 = scope.root(res_fn);
    let h_r2 = scope.root(rej_fn);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(scope.vm(), op, 4)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_obj = scope.root(Value::from_object(obj));
    let a_p = scope.vm().roots.atoms.intern("promise");
    let a_res = scope.vm().roots.atoms.intern("resolve");
    let a_rej = scope.vm().roots.atoms.intern("reject");
    let o_ptr = scope.get_ptr(h_obj);
    let pv = scope.get(h_p);
    put_own_prop_unchecked(scope.vm(), o_ptr, a_p, pv)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let o_ptr = scope.get_ptr(h_obj);
    let r1v = scope.get(h_r1);
    put_own_prop_unchecked(scope.vm(), o_ptr, a_res, r1v)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let o_ptr = scope.get_ptr(h_obj);
    let r2v = scope.get(h_r2);
    put_own_prop_unchecked(scope.vm(), o_ptr, a_rej, r2v)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_obj))
}

/// `queueMicrotask(callback)`
pub fn builtin_queue_microtask(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !is_callable(vm, cb) {
        return Err(vm.make_type_error("queueMicrotask argument must be a function"));
    }
    vm.enqueue_microtask(MicrotaskJob {
        callback: cb,
        arg: Value::UNDEFINED,
        child: HeapPtr32::NULL,
        is_reject: false,
    })
    .map_err(|_| vm.make_range_error("Out of memory"))?;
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
    let mut scope = vm.root_scope();
    let h_out = scope.root(Value::from_object(out_promise));
    let h_arr = scope.root(Value::from_object(results_arr));
    let h_val = scope.root(val);

    match kind {
        0 => {
            // Promise.all
            if is_reject {
                scope.vm().roots.promise_settled[settled_id as usize] = true;
                let p = scope.get_ptr(h_out);
                let v = scope.get(h_val);
                settle_promise(scope.vm(), p, PROMISE_REJECTED, v)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            } else {
                // Decrement counter & mark settled BEFORE allocating in array_set (safe across major GC).
                scope.vm().roots.combinator_remaining[counter_id as usize] -= 1;
                let done = scope.vm_ref().roots.combinator_remaining[counter_id as usize] == 0;
                if done {
                    scope.vm().roots.promise_settled[settled_id as usize] = true;
                }
                let arr = scope.get_ptr(h_arr);
                let v = scope.get(h_val);
                array_set(scope.vm(), arr, index as usize, v)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                if done {
                    let (p, a) = (scope.get_ptr(h_out), scope.get(h_arr));
                    let res = if crate::object_fast::is_promise_combinator_clean(scope.vm()) {
                        settle_promise(scope.vm(), p, PROMISE_FULFILLED, a)
                    } else {
                        resolve_promise(scope.vm(), p, a)
                    };
                    res.map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                }
            }
        }
        2 => {
            // Promise.allSettled
            scope.vm().roots.combinator_remaining[counter_id as usize] -= 1;
            let done = scope.vm_ref().roots.combinator_remaining[counter_id as usize] == 0;
            if done {
                scope.vm().roots.promise_settled[settled_id as usize] = true;
            }
            let op = scope.vm_ref().roots.intrinsics.object_proto;
            let entry = alloc_object_with_proto(scope.vm(), op, 2)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_entry = scope.root(Value::from_object(entry));
            let a_status = scope.vm().roots.atoms.intern("status");
            let status_s = scope
                .vm()
                .alloc_str(if is_reject { "rejected" } else { "fulfilled" })
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let e_ptr = scope.get_ptr(h_entry);
            put_own_prop_unchecked(scope.vm(), e_ptr, a_status, Value::from_string(status_s))
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let a_field = scope.vm().roots.atoms.intern(if is_reject { "reason" } else { "value" });
            let e_ptr = scope.get_ptr(h_entry);
            let v = scope.get(h_val);
            put_own_prop_unchecked(scope.vm(), e_ptr, a_field, v)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let arr = scope.get_ptr(h_arr);
            let ev = scope.get(h_entry);
            array_set(scope.vm(), arr, index as usize, ev)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            if done {
                let p = scope.get_ptr(h_out);
                let a = scope.get(h_arr);
                settle_promise(scope.vm(), p, PROMISE_FULFILLED, a)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            }
        }
        3 => {
            // Promise.any
            if !is_reject {
                scope.vm().roots.promise_settled[settled_id as usize] = true;
                let p = scope.get_ptr(h_out);
                let v = scope.get(h_val);
                resolve_promise(scope.vm(), p, v)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            } else {
                scope.vm().roots.combinator_remaining[counter_id as usize] -= 1;
                let done = scope.vm_ref().roots.combinator_remaining[counter_id as usize] == 0;
                if done {
                    scope.vm().roots.promise_settled[settled_id as usize] = true;
                }
                let arr = scope.get_ptr(h_arr);
                let v = scope.get(h_val);
                array_set(scope.vm(), arr, index as usize, v)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                if done {
                    let err = scope.vm().make_type_error("All promises were rejected");
                    let p = scope.get_ptr(h_out);
                    settle_promise(scope.vm(), p, PROMISE_REJECTED, err)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                }
            }
        }
        _ => {}
    }
    let _ = (array_get, array_len);
    Ok(Value::UNDEFINED)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::VmConfig;
    use ibex_bc::{Emitter, FuncBuild, ModuleBuilder, Opcode};

    fn promise_state_and_val(vm: &Vm, p: Value) -> (u16, Value) {
        let ptr = p.as_ptr().unwrap();
        let (st, sv) = unsafe {
            let cell = &*(vm.heap.ptr_to_raw(ptr) as *const PromiseCell);
            (cell.header.aux(), cell.result)
        };
        (st, vm.unpack_small_value(sv))
    }

    #[test]
    fn promise_thenable_enqueues_async_and_preserves_one_shot() {
        // Build a module with a thenable `{ then(res, rej) { order = order + "T"; res(3); res(99); rej(88); throw 77; } }`.
        let mut mb = ModuleBuilder::new();
        let s_main = mb.intern_string("main");
        let s_then_name = mb.intern_string("then");
        let s_then = s_then_name as u16;
        let s_order = mb.intern_string("order") as u16;
        let s_out_order = mb.intern_string("outOrder") as u16;
        let s_out_val = mb.intern_string("outVal") as u16;
        let s_t = mb.intern_string("T");
        let s_s = mb.intern_string("S");
        let s_empty = mb.intern_string("");
        let s_promise = mb.intern_string("Promise") as u16;
        let s_resolve = mb.intern_string("resolve") as u16;
        let s_on_ful = mb.intern_string("onFul");

        // fn#0: then(res, rej)
        let mut e_then = Emitter::new();
        e_then.emit_u8_u16_u8(Opcode::GetGlobalById, 2, s_order, 0);
        e_then.emit_u8_u32(Opcode::LoadStr, 3, s_t);
        e_then.emit_u8_u8_u8(Opcode::Add, 2, 2, 3);
        e_then.emit_u8_u16_u8(Opcode::PutGlobalById, 2, s_order, 1);
        e_then.emit_u8_i32(Opcode::LoadI32, 3, 3);
        e_then.emit_u8_u8_u8(Opcode::Call1, 4, 0, 3); // res(3)
        e_then.emit_u8_i32(Opcode::LoadI32, 3, 99);
        e_then.emit_u8_u8_u8(Opcode::Call1, 4, 0, 3); // res(99) — ignored!
        e_then.emit_u8_i32(Opcode::LoadI32, 3, 88);
        e_then.emit_u8_u8_u8(Opcode::Call1, 4, 1, 3); // rej(88) — ignored!
        e_then.emit_u8_i32(Opcode::LoadI32, 3, 77);
        e_then.emit_u8(Opcode::Throw, 3); // throw 77 — ignored because already resolved!
        let f_then = mb.add_function(FuncBuild {
            name_str: s_then_name,
            num_regs: 5,
            num_params: 2,
            num_ics: 2,
            num_upvalues: 0,
            flags: 0,
            code: e_then.finish(),
            handlers: vec![],
        });

        // fn#1: onFul(v) { outOrder = order; outVal = v; }
        let mut e_ful = Emitter::new();
        e_ful.emit_u8_u16_u8(Opcode::GetGlobalById, 1, s_order, 0);
        e_ful.emit_u8_u16_u8(Opcode::PutGlobalById, 1, s_out_order, 1);
        e_ful.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_out_val, 2);
        e_ful.emit_u8(Opcode::LoadUndef, 0);
        e_ful.emit_u8(Opcode::Ret, 0);
        let f_ful = mb.add_function(FuncBuild {
            name_str: s_on_ful,
            num_regs: 2,
            num_params: 1,
            num_ics: 3,
            num_upvalues: 0,
            flags: 0,
            code: e_ful.finish(),
            handlers: vec![],
        });

        // main: order = ""; t = { then: f_then }; Promise.resolve(t).then(f_ful); order += "S";
        let mut em = Emitter::new();
        em.emit_u8_u32(Opcode::LoadStr, 0, s_empty);
        em.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_order, 0);
        em.emit_u8_u8(Opcode::NewObject, 1, 2);
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, f_then, 0);
        em.emit_u8_u8_u16_u8(Opcode::PutById, 1, 2, s_then, 1);
        // r3 = Promise, Call base=4: [r4=Promise.resolve, r5=Promise, r6=t] -> r7
        em.emit_u8_u16_u8(Opcode::GetGlobalById, 5, s_promise, 2);
        em.emit_u8_u8_u16_u8(Opcode::GetById, 4, 5, s_resolve, 3);
        em.emit_u8_u8(Opcode::Mov, 6, 1);
        em.emit_u8_u8_u8(Opcode::Call, 7, 4, 1);
        // Call base=4: [r4=r7.then, r5=r7, r6=f_ful] -> r8
        em.emit_u8_u8(Opcode::Mov, 5, 7);
        em.emit_u8_u8_u16_u8(Opcode::GetById, 4, 5, s_then, 4);
        em.emit_u8_u16_u8(Opcode::NewClosure, 6, f_ful, 0);
        em.emit_u8_u8_u8(Opcode::Call, 8, 4, 1);
        em.emit_u8_u16_u8(Opcode::GetGlobalById, 0, s_order, 5);
        em.emit_u8_u32(Opcode::LoadStr, 2, s_s);
        em.emit_u8_u8_u8(Opcode::Add, 0, 0, 2);
        em.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_order, 6);
        em.emit_u8(Opcode::LoadUndef, 0);
        em.emit_u8(Opcode::Ret, 0);
        let f_main = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 9,
            num_params: 0,
            num_ics: 7,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![],
        });
        mb.set_entry(f_main as u32);

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        vm.run_module(mb.finish()).unwrap();
        let out_order = vm.get_global("outOrder");
        assert_eq!(vm.format_value(out_order), "ST");
        assert_eq!(vm.get_global("outVal").as_f64(), Some(3.0));
    }

    #[test]
    fn promise_executor_throw_consumed_and_respects_prior_resolve() {
        let mut mb = ModuleBuilder::new();
        let s_main = mb.intern_string("main");
        let s_exec1 = mb.intern_string("exec1");
        let s_exec2 = mb.intern_string("exec2");
        let s_cb = mb.intern_string("cb");
        let s_promise = mb.intern_string("Promise") as u16;
        let s_catch = mb.intern_string("catch") as u16;
        let s_then = mb.intern_string("then") as u16;
        let s_wr = mb.intern_string("withResolvers") as u16;
        let s_p = mb.intern_string("promise") as u16;
        let s_res = mb.intern_string("resolve") as u16;
        let s_caught = mb.intern_string("caught") as u16;
        let s_ok = mb.intern_string("ok") as u16;
        let s_err = mb.intern_string("err") as u16;
        let s_r = mb.intern_string("r") as u16;

        // fn#0: () => { throw 9; }
        let mut e0 = Emitter::new();
        e0.emit_u8_i32(Opcode::LoadI32, 0, 9);
        e0.emit_u8(Opcode::Throw, 0);
        let f_throw = mb.add_function(FuncBuild {
            name_str: s_exec1,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e0.finish(),
            handlers: vec![],
        });

        // fn#1: (e) => { globalThis.caught = e; }
        let mut e1 = Emitter::new();
        e1.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_caught, 0);
        e1.emit_u8(Opcode::LoadUndef, 0);
        e1.emit_u8(Opcode::Ret, 0);
        let f_catch = mb.add_function(FuncBuild {
            name_str: s_cb,
            num_regs: 2,
            num_params: 1,
            num_ics: 1,
            num_upvalues: 0,
            flags: 0,
            code: e1.finish(),
            handlers: vec![],
        });

        // fn#2: (resolve) => { resolve(r.promise); throw 9; }
        let mut e2 = Emitter::new();
        e2.emit_u8_u16_u8(Opcode::GetGlobalById, 2, s_r, 0);
        e2.emit_u8_u8_u16_u8(Opcode::GetById, 3, 2, s_p, 1);
        e2.emit_u8_u8_u8(Opcode::Call1, 4, 0, 3);
        e2.emit_u8_i32(Opcode::LoadI32, 3, 9);
        e2.emit_u8(Opcode::Throw, 3);
        let f_res_then_throw = mb.add_function(FuncBuild {
            name_str: s_exec2,
            num_regs: 5,
            num_params: 1,
            num_ics: 2,
            num_upvalues: 0,
            flags: 0,
            code: e2.finish(),
            handlers: vec![],
        });

        // fn#3: (v) => { globalThis.ok = v; }
        let mut e3 = Emitter::new();
        e3.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_ok, 0);
        e3.emit_u8(Opcode::LoadUndef, 0);
        e3.emit_u8(Opcode::Ret, 0);
        let f_ok = mb.add_function(FuncBuild {
            name_str: s_cb,
            num_regs: 2,
            num_params: 1,
            num_ics: 1,
            num_upvalues: 0,
            flags: 0,
            code: e3.finish(),
            handlers: vec![],
        });

        // fn#4: (e) => { globalThis.err = e; }
        let mut e4 = Emitter::new();
        e4.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_err, 0);
        e4.emit_u8(Opcode::LoadUndef, 0);
        e4.emit_u8(Opcode::Ret, 0);
        let f_err = mb.add_function(FuncBuild {
            name_str: s_cb,
            num_regs: 2,
            num_params: 1,
            num_ics: 1,
            num_upvalues: 0,
            flags: 0,
            code: e4.finish(),
            handlers: vec![],
        });

        // entry:
        //   new Promise(f_throw).catch(f_catch);
        //   r = Promise.withResolvers();
        //   out = new Promise(f_res_then_throw);
        //   out.then(f_ok, f_err);
        //   r.resolve(7);
        let mut em = Emitter::new();
        em.emit_u8_u16_u8(Opcode::GetGlobalById, 0, s_promise, 0);
        em.emit_u8(Opcode::LoadUndef, 1);
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, f_throw, 0);
        em.emit_u8_u8_u8(Opcode::Construct, 3, 0, 1); // r3 = new Promise(f_throw)
        // r3.catch(f_catch): base=10 [r10=r3.catch, r11=r3, r12=f_catch]
        em.emit_u8_u8_u16_u8(Opcode::GetById, 10, 3, s_catch, 1);
        em.emit_u8_u8(Opcode::Mov, 11, 3);
        em.emit_u8_u16_u8(Opcode::NewClosure, 12, f_catch, 0);
        em.emit_u8_u8_u8(Opcode::Call, 5, 10, 1);

        // r6 = Promise.withResolvers()
        em.emit_u8_u8_u16_u8(Opcode::CallProp0, 6, 0, s_wr, 2);
        em.emit_u8_u16_u8(Opcode::PutGlobalById, 6, s_r, 3);
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, f_res_then_throw, 0);
        em.emit_u8_u8_u8(Opcode::Construct, 7, 0, 1); // r7 = new Promise(f_res_then_throw)
        em.emit_u8_u16_u8(Opcode::NewClosure, 8, f_ok, 0);
        em.emit_u8_u16_u8(Opcode::NewClosure, 9, f_err, 0);
        // r7.then(f_ok, f_err): base=10 [r10=r7.then, r11=r7, r12=f_ok, r13=f_err]
        em.emit_u8_u8_u16_u8(Opcode::GetById, 10, 7, s_then, 4);
        em.emit_u8_u8(Opcode::Mov, 11, 7);
        em.emit_u8_u8(Opcode::Mov, 12, 8);
        em.emit_u8_u8(Opcode::Mov, 13, 9);
        em.emit_u8_u8_u8(Opcode::Call, 14, 10, 2);
        // r.resolve(7): base=10 [r10=r.resolve, r11=r, r12=7]
        em.emit_u8_u8_u16_u8(Opcode::GetById, 10, 6, s_res, 5);
        em.emit_u8_u8(Opcode::Mov, 11, 6);
        em.emit_u8_i32(Opcode::LoadI32, 12, 7);
        em.emit_u8_u8_u8(Opcode::Call, 14, 10, 1);
        em.emit_u8(Opcode::LoadUndef, 0);
        em.emit_u8(Opcode::Ret, 0);
        let f_main = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 16,
            num_params: 0,
            num_ics: 6,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![],
        });
        mb.set_entry(f_main as u32);

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        vm.run_module(mb.finish()).unwrap();
        assert_eq!(vm.get_global("caught").as_f64(), Some(9.0));
        assert_eq!(vm.get_global("ok").as_f64(), Some(7.0));
        assert_eq!(vm.get_global("err"), Value::UNDEFINED);
    }

    #[test]
    fn promise_finally_awaits_and_adopts_cleanup_result() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let make_return_fn = |vm: &mut Vm, ret: Value| -> Value {
            let saved = vm.push_root(ret);
            let thunk = alloc_native_fn(vm, BuiltinId::PromiseFinally as u32, "", 1).unwrap();
            let ret_live = vm.root_at(saved);
            let cb_id = vm.register_bound_callback(BoundCallback::BoundFn {
                target: Value::from_object(thunk),
                this_arg: ret_live,
                preset_args: Vec::new(),
            });
            let f = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "", cb_id).unwrap();
            vm.pop_roots(saved);
            Value::from_object(f)
        };

        // 1. Fulfilled original + rejected cleanup -> rejects with cleanup error!
        let p_orig = builtin_promise_resolve(&mut vm, &[Value::from_f64(2.0)]).unwrap();
        let r_po = vm.push_root(p_orig);
        let cleanup_err = Value::from_string(vm.alloc_str("cleanup").unwrap());
        let p_clean_rej = builtin_promise_reject(&mut vm, &[cleanup_err]).unwrap();
        let fin_fn = make_return_fn(&mut vm, p_clean_rej);
        let po_v = vm.root_at(r_po);
        let out1 = builtin_promise_finally(&mut vm, po_v, &[fin_fn], 0).unwrap();
        let r_out1 = vm.push_root(out1);
        vm.drain_microtasks().unwrap();
        let (st1, v1) = promise_state_and_val(&vm, vm.root_at(r_out1));
        assert_eq!(st1, PROMISE_REJECTED);
        assert_eq!(vm.format_value(v1), "cleanup");
        vm.pop_roots(r_po);

        // 2. Fulfilled original + pending cleanup -> waits, then preserves original 2.
        let pctor = Value::from_object(vm.roots.intrinsics.promise_ctor);
        let wr_ok = builtin_promise_with_resolvers(&mut vm, pctor).unwrap();
        let r_wr = vm.push_root(wr_ok);
        let a_p = vm.roots.atoms.intern("promise");
        let a_res = vm.roots.atoms.intern("resolve");
        let a_rej = vm.roots.atoms.intern("reject");
        let wr_v = vm.root_at(r_wr);
        let pend_p = get_prop_by_atom(&mut vm, wr_v, a_p);
        let fin_wait = make_return_fn(&mut vm, pend_p);
        let r_fw = vm.push_root(fin_wait);
        let p_val = builtin_promise_resolve(&mut vm, &[Value::from_f64(2.0)]).unwrap();
        let fw_v = vm.root_at(r_fw);
        let out2 = builtin_promise_finally(&mut vm, p_val, &[fw_v], 0).unwrap();
        let r_out2 = vm.push_root(out2);
        vm.drain_microtasks().unwrap();
        assert_eq!(promise_state_and_val(&vm, vm.root_at(r_out2)).0, PROMISE_PENDING);
        let wr_v = vm.root_at(r_wr);
        let res_fn = get_prop_by_atom(&mut vm, wr_v, a_res);
        vm.call_value(res_fn, Value::UNDEFINED, &[Value::from_f64(999.0)])
            .unwrap();
        vm.drain_microtasks().unwrap();
        let (st2, v2) = promise_state_and_val(&vm, vm.root_at(r_out2));
        assert_eq!(st2, PROMISE_FULFILLED);
        assert_eq!(v2.as_f64(), Some(2.0));
        vm.pop_roots(r_wr);

        // 3. Rejected original + pending cleanup resolving -> waits, then rejects with original reason!
        let pctor = Value::from_object(vm.roots.intrinsics.promise_ctor);
        let wr_r1 = builtin_promise_with_resolvers(&mut vm, pctor).unwrap();
        let r_wr1 = vm.push_root(wr_r1);
        let wr1_v = vm.root_at(r_wr1);
        let pend_r1 = get_prop_by_atom(&mut vm, wr1_v, a_p);
        let fin_r1 = make_return_fn(&mut vm, pend_r1);
        let r_fr1 = vm.push_root(fin_r1);
        let orig_err = Value::from_string(vm.alloc_str("orig_err").unwrap());
        let p_rej = builtin_promise_reject(&mut vm, &[orig_err]).unwrap();
        let fr1_v = vm.root_at(r_fr1);
        let out3 = builtin_promise_finally(&mut vm, p_rej, &[fr1_v], 0).unwrap();
        let r_out3 = vm.push_root(out3);
        vm.drain_microtasks().unwrap();
        assert_eq!(promise_state_and_val(&vm, vm.root_at(r_out3)).0, PROMISE_PENDING);
        let wr1_v = vm.root_at(r_wr1);
        let res_r1 = get_prop_by_atom(&mut vm, wr1_v, a_res);
        vm.call_value(res_r1, Value::UNDEFINED, &[Value::from_f64(1.0)]).unwrap();
        vm.drain_microtasks().unwrap();
        let (st3, v3) = promise_state_and_val(&vm, vm.root_at(r_out3));
        assert_eq!(st3, PROMISE_REJECTED);
        assert_eq!(vm.format_value(v3), "orig_err");
        vm.pop_roots(r_wr1);

        // 4. Rejected original + pending cleanup rejecting -> waits, then rejects with cleanup reason!
        let pctor = Value::from_object(vm.roots.intrinsics.promise_ctor);
        let wr_r2 = builtin_promise_with_resolvers(&mut vm, pctor).unwrap();
        let r_wr2 = vm.push_root(wr_r2);
        let wr2_v = vm.root_at(r_wr2);
        let pend_r2 = get_prop_by_atom(&mut vm, wr2_v, a_p);
        let fin_r2 = make_return_fn(&mut vm, pend_r2);
        let r_fr2 = vm.push_root(fin_r2);
        let orig_err2 = Value::from_string(vm.alloc_str("orig_err2").unwrap());
        let p_rej2 = builtin_promise_reject(&mut vm, &[orig_err2]).unwrap();
        let fr2_v = vm.root_at(r_fr2);
        let out4 = builtin_promise_finally(&mut vm, p_rej2, &[fr2_v], 0).unwrap();
        let r_out4 = vm.push_root(out4);
        vm.drain_microtasks().unwrap();
        assert_eq!(promise_state_and_val(&vm, vm.root_at(r_out4)).0, PROMISE_PENDING);
        let clean_err2 = Value::from_string(vm.alloc_str("cleanup_err2").unwrap());
        let wr2_v = vm.root_at(r_wr2);
        let rej_r2 = get_prop_by_atom(&mut vm, wr2_v, a_rej);
        vm.call_value(rej_r2, Value::UNDEFINED, &[clean_err2]).unwrap();
        vm.drain_microtasks().unwrap();
        let (st4, v4) = promise_state_and_val(&vm, vm.root_at(r_out4));
        assert_eq!(st4, PROMISE_REJECTED);
        assert_eq!(vm.format_value(v4), "cleanup_err2");
        vm.pop_roots(r_wr2);
    }
}
