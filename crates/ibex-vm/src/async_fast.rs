//! Fast non-reentrant leaf builtins for `async`/`await` (`LLP 0020.004`) and hole-safe
//! packed `Array.prototype.map`.
//!
//! @ref LLP 0020.004#2-settled-design-post-5-seat-panel — leaf async builtins & hole-safe packed Array.map

use crate::abi::{DISPATCH_BUDGET, DISPATCH_OOM};
use crate::array::{alloc_array, array_len};
use crate::array_generic::{charge_loop_fuel, elem_get, elem_has};
use crate::promise::{
    PROMISE_FULFILLED, PROMISE_PENDING, PROMISE_REJECTED, alloc_promise, perform_promise_then,
    resolve_promise, settle_promise,
};
use crate::vm::{MicrotaskJob, Vm};
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, DoubleArrayCell, ElementsKind, ObjectCell, PromiseCell,
    SmallValueArrayCell,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

/// Check if an ordinary `ObjectCell` is guaranteed to have NO `.then` property anywhere
/// on itself or its prototype chain (zero JS execution, zero GC).
#[inline]
fn is_plain_obj_without_then(vm: &Vm, val: Value, ptr: HeapPtr32) -> bool {
    if crate::es2024_ops::boxed_string_indices(vm, val).is_some() {
        return false;
    }
    let then_atom = vm.wk.then;
    let mut cur = ptr;
    let mut hops = 0u32;
    while !cur.is_null() {
        hops += 1;
        if hops > 16 {
            return false;
        }
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Object) {
            return false;
        }
        if vm.shapes.lookup(hdr.extra, then_atom).is_some() {
            return false;
        }
        cur = unsafe { (*(raw as *const ObjectCell)).proto };
    }
    true
}

/// `BuiltinId::AsyncAllocPromise` (`571`): allocate a pending `PromiseCell` with zero closures.
pub fn builtin_async_alloc_promise(vm: &mut Vm) -> Result<Value, Value> {
    let p = alloc_promise(vm).map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_object(p))
}

/// `BuiltinId::AsyncResolveTryFast` (`572`): settle an async function's result `PromiseCell`.
/// Handles primitives, clean native Promises, and provably non-thenable plain objects directly
/// without allocating `BoundCallback` resolver pairs; delegates custom thenables to `resolve_promise`.
pub fn builtin_async_resolve_try_fast(
    vm: &mut Vm,
    promise_val: Value,
    val: Value,
) -> Result<Value, Value> {
    let Some(p_ptr) = promise_val.as_ptr().filter(|_| promise_val.is_object()) else {
        return Ok(Value::UNDEFINED);
    };
    let phdr = unsafe { *(vm.heap.ptr_to_raw(p_ptr) as *const CellHeader) };
    if phdr.kind() != Some(CellKind::Promise) || phdr.aux() != PROMISE_PENDING {
        return Ok(Value::UNDEFINED);
    }
    if !val.is_object() {
        settle_promise(vm, p_ptr, PROMISE_FULFILLED, val)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::UNDEFINED);
    }
    let v_ptr = val.as_ptr().unwrap();
    if v_ptr != p_ptr {
        let vhdr = unsafe { *(vm.heap.ptr_to_raw(v_ptr) as *const CellHeader) };
        if vhdr.kind() == Some(CellKind::Object) && is_plain_obj_without_then(vm, val, v_ptr) {
            settle_promise(vm, p_ptr, PROMISE_FULFILLED, val)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            return Ok(Value::UNDEFINED);
        }
    }
    resolve_promise(vm, p_ptr, val).map_err(|_| vm.make_range_error("Out of memory"))?;
    if vm.state.status == DISPATCH_BUDGET || vm.state.status == DISPATCH_OOM {
        return Err(Value::UNDEFINED);
    }
    Ok(Value::UNDEFINED)
}

/// `BuiltinId::AsyncReject` (`573`): reject an async function's result `PromiseCell` directly.
pub fn builtin_async_reject(
    vm: &mut Vm,
    promise_val: Value,
    reason: Value,
) -> Result<Value, Value> {
    if let Some(p_ptr) = promise_val.as_ptr().filter(|_| promise_val.is_object()) {
        let phdr = unsafe { *(vm.heap.ptr_to_raw(p_ptr) as *const CellHeader) };
        if phdr.kind() == Some(CellKind::Promise) && phdr.aux() == PROMISE_PENDING {
            settle_promise(vm, p_ptr, PROMISE_REJECTED, reason)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
        }
    }
    Ok(Value::UNDEFINED)
}

/// `BuiltinId::AsyncAwaitTryFast` (`574`): non-reentrant leaf ES2024 `Await(val)` fast path.
///
/// - Primitive or provably non-thenable plain object: directly enqueues a single fulfillment
///   microtask (`PromiseResolve(%Promise%, val)` + `PerformPromiseThen`, exact 1-tick order,
///   zero intermediate `PromiseCell` allocated).
/// - Clean native `PromiseCell` (`props == null && proto == promise_proto && is_promise_ctor_clean`):
///   directly attaches `(on_fulfilled, on_rejected)` via `perform_promise_then` (exact ES2024
///   `PromiseResolve` adoption without calling `globalThis.Promise` or `Promise.prototype.then`).
/// - Returns `Value::FALSE` for subclasses, custom `.constructor`, custom thenables, or Proxies
///   so the JS trampoline runs the full `Promise.resolve(val).then(f, r)` inside `try/catch`.
pub fn builtin_async_await_try_fast(
    vm: &mut Vm,
    val: Value,
    on_fulfilled: Value,
    on_rejected: Value,
) -> Result<Value, Value> {
    if !val.is_object() {
        vm.enqueue_microtask(MicrotaskJob {
            callback: on_fulfilled,
            arg: val,
            child: HeapPtr32::NULL,
            is_reject: false,
        })
        .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::TRUE);
    }
    let ptr = val.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Promise) => {
            let (has_props, proto_ok) = unsafe {
                let pc = &*(vm.heap.ptr_to_raw(ptr) as *const PromiseCell);
                (!pc.props.is_null(), pc.proto == vm.roots.intrinsics.promise_proto)
            };
            if !has_props && proto_ok && crate::ic_cache::is_promise_ctor_clean(vm) {
                perform_promise_then(vm, ptr, on_fulfilled, on_rejected, HeapPtr32::NULL)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                return Ok(Value::TRUE);
            }
            Ok(Value::FALSE)
        }
        Some(CellKind::Object) if is_plain_obj_without_then(vm, val, ptr) => {
            vm.enqueue_microtask(MicrotaskJob {
                callback: on_fulfilled,
                arg: val,
                child: HeapPtr32::NULL,
                is_reject: false,
            })
            .map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::TRUE)
        }
        _ => Ok(Value::FALSE),
    }
}

/// Hole-safe fast path for `Array.prototype.map` on clean native `ArrayCell`s.
///
/// Pre-allocates the output `SmallValueArrayCell` filled with `SmallValue::EMPTY` (preserving
/// holes automatically when skipped), reads packed elements directly without `elem_has`/`elem_get`
/// boxing, reloads GC-rooted handles after every `call_value`, and falls back to `elem_has`/
/// `elem_get` on holes or callback-induced mutations.
pub(crate) fn fast_array_map(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Option<Value>, Value> {
    let Some(arr_ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Ok(None);
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(arr_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array) {
        return Ok(None);
    }
    let (props, proto) = unsafe {
        let a = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        (a.props, a.proto)
    };
    if !props.is_null() || proto != vm.roots.intrinsics.array_proto {
        return Ok(None);
    }
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !crate::proxy::is_callable(vm, cb) {
        return Ok(None);
    }
    if !crate::ic_cache::is_array_species_clean(vm) {
        return Ok(None);
    }
    let len = array_len(vm, arr_ptr);
    if len > (1 << 24) {
        return Ok(None);
    }

    let mut scope = vm.root_scope();
    let h_arr = scope.root(this_val);
    let h_cb = scope.root(cb);
    let h_this_arg = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));

    let out_arr = alloc_array(scope.vm(), len, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    if len > 0 {
        unsafe {
            let ac = scope.vm_ref().heap.ptr_to_raw(out_arr) as *mut ArrayCell;
            (*ac).header.extra = len as u32;
            let st = (*ac).storage;
            let sva = scope.vm_ref().heap.ptr_to_raw(st) as *mut SmallValueArrayCell;
            (*sva).len = len as u32;
        }
    }
    let h_out = scope.root(Value::from_object(out_arr));
    let mut saw_hole = false;

    for i in 0..len {
        charge_loop_fuel(scope.vm(), i as u64)?;
        let arr_live = scope.get(h_arr);
        let aptr = arr_live.as_ptr().unwrap();
        let fast_elem: Option<Value> = unsafe {
            let cage = scope.vm_ref().heap.cage_base();
            let ac = &*(cage.add(aptr.raw() as usize) as *const ArrayCell);
            let cur_len = ac.header.extra as usize;
            if i < cur_len && ac.props.is_null() && !ac.storage.is_null() {
                let ek = ac.header.aux();
                let st_raw = cage.add(ac.storage.raw() as usize);
                if ek == 0 {
                    let da = &*(st_raw as *const DoubleArrayCell);
                    if i < da.len as usize {
                        let d = *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64)
                            .add(i);
                        Some(Value::from_f64(d))
                    } else {
                        None
                    }
                } else if ek == 1 || ek == 2 {
                    let sva = &*(st_raw as *const SmallValueArrayCell);
                    if i < sva.len as usize {
                        let sv = *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>())
                            as *const SmallValue)
                            .add(i);
                        if sv != SmallValue::EMPTY {
                            Some(scope.vm_ref().unpack_small_value(sv))
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        };

        let elem = match fast_elem {
            Some(v) => v,
            None => {
                if !elem_has(scope.vm(), arr_live, i as u64)? {
                    // Preserve hole (`SmallValue::EMPTY` already in `out_arr[i]`).
                    saw_hole = true;
                    continue;
                }
                let arr_live = scope.get(h_arr);
                elem_get(scope.vm(), arr_live, i as u64)?
            }
        };

        let cb_live = scope.get(h_cb);
        let this_arg = scope.get(h_this_arg);
        let arr_live = scope.get(h_arr);
        let r = scope
            .vm()
            .call_value(cb_live, this_arg, &[elem, Value::from_f64(i as f64), arr_live])?;

        let sv = scope
            .vm()
            .pack_small_value(r)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let out_ptr = scope.get_ptr(h_out);
        let vm_mut = scope.vm();
        let st_ptr = unsafe {
            let ac = &*(vm_mut.heap.ptr_to_raw(out_ptr) as *const ArrayCell);
            let st = ac.storage;
            let slot_ptr = (vm_mut.heap.ptr_to_raw(st)
                .add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue)
                .add(i);
            *slot_ptr = sv;
            st
        };
        vm_mut.heap.write_barrier_sv(st_ptr, sv);
    }

    if saw_hole {
        let out_ptr = scope.get_ptr(h_out);
        unsafe {
            let ac = scope.vm_ref().heap.ptr_to_raw(out_ptr) as *mut ArrayCell;
            let meta = (*ac).header.meta & 0xffff;
            (*ac).header.meta = meta | ((ElementsKind::HoleyValues as u32) << 16);
        }
    }

    Ok(Some(scope.get(h_out)))
}

/// Read element `i` directly from a plain `ArrayCell` storage when `i < cur_len && props == null`.
/// Returns `None` on holes, OOB, or mutated `props` so callers can fall back to ES2024 `elem_has`/`elem_get`.
#[inline(always)]
unsafe fn read_packed_elem_live(vm: &Vm, aptr: HeapPtr32, i: usize) -> Option<Value> {
    unsafe {
        let cage = vm.heap.cage_base();
        let ac = &*(cage.add(aptr.raw() as usize) as *const ArrayCell);
        let cur_len = ac.header.extra as usize;
        if i < cur_len && ac.props.is_null() && !ac.storage.is_null() {
            let ek = ac.header.aux();
            let st_raw = cage.add(ac.storage.raw() as usize);
            if ek == 0 {
                let da = &*(st_raw as *const DoubleArrayCell);
                if i < da.len as usize {
                    let d = *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64)
                        .add(i);
                    return Some(Value::from_f64(d));
                }
            } else if ek == 1 || ek == 2 {
                let sva = &*(st_raw as *const SmallValueArrayCell);
                if i < sva.len as usize {
                    let sv = *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>())
                        as *const SmallValue)
                        .add(i);
                    if sv != SmallValue::EMPTY {
                        return Some(vm.unpack_small_value(sv));
                    }
                }
            }
        }
        None
    }
}

/// Fast packed-array `Array.prototype.filter` / `some` / `every` / `find` / `findIndex` / `forEach`
/// (`LLP 0021.002`). Preserves exact ES2024 species, hole, mutation, GC-rooting, and fuel semantics.
///
/// @ref LLP 0021.002#2-settled-design-post-5-seat-panel — packed array iterators
pub(crate) fn fast_array_iter_op(
    vm: &mut Vm,
    op: crate::array_generic::IterOp,
    this_val: Value,
    args: &[Value],
) -> Result<Option<Value>, Value> {
    use crate::array_generic::IterOp;
    if !matches!(
        op,
        IterOp::Filter | IterOp::Some | IterOp::Every | IterOp::Find | IterOp::FindIndex | IterOp::ForEach
    ) {
        return Ok(None);
    }
    let Some(arr_ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Ok(None);
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(arr_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array) {
        return Ok(None);
    }
    let (props, proto) = unsafe {
        let a = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        (a.props, a.proto)
    };
    if !props.is_null() || proto != vm.roots.intrinsics.array_proto {
        return Ok(None);
    }
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !crate::proxy::is_callable(vm, cb) {
        return Ok(None);
    }
    if op == IterOp::Filter && !crate::ic_cache::is_array_species_clean(vm) {
        return Ok(None);
    }
    let len = array_len(vm, arr_ptr);
    if len > (1 << 24) {
        return Ok(None);
    }

    let mut scope = vm.root_scope();
    let h_arr = scope.root(this_val);
    let h_cb = scope.root(cb);
    let h_this_arg = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let h_elem = scope.root(Value::UNDEFINED);
    let h_out = if op == IterOp::Filter {
        let out_arr = alloc_array(scope.vm(), 0, ElementsKind::PackedValues)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        Some(scope.root(Value::from_object(out_arr)))
    } else {
        None
    };

    let skip_holes = matches!(op, IterOp::Filter | IterOp::Some | IterOp::Every | IterOp::ForEach);
    for i in 0..len {
        charge_loop_fuel(scope.vm(), i as u64)?;
        let arr_live = scope.get(h_arr);
        let aptr = arr_live.as_ptr().unwrap();
        let elem = match unsafe { read_packed_elem_live(scope.vm_ref(), aptr, i) } {
            Some(v) => v,
            None => {
                if skip_holes {
                    if !elem_has(scope.vm(), arr_live, i as u64)? {
                        continue;
                    }
                    let arr_live = scope.get(h_arr);
                    elem_get(scope.vm(), arr_live, i as u64)?
                } else {
                    let clean_hole = {
                        let vm_r = scope.vm_ref();
                        let ac = unsafe { &*(vm_r.heap.ptr_to_raw(aptr) as *const ArrayCell) };
                        vm_r.state.array_proto_clean_epoch == vm_r.shapes.proto_epoch
                            && ac.props.is_null()
                            && ac.proto == vm_r.roots.intrinsics.array_proto
                    };
                    if clean_hole {
                        Value::UNDEFINED
                    } else {
                        elem_get(scope.vm(), arr_live, i as u64)?
                    }
                }
            }
        };
        scope.set(h_elem, elem);
        let cb_live = scope.get(h_cb);
        let this_arg = scope.get(h_this_arg);
        let arr_live = scope.get(h_arr);
        let r = scope
            .vm()
            .call_value(cb_live, this_arg, &[elem, Value::from_f64(i as f64), arr_live])?;
        let truthy = unsafe { crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), r) };
        match op {
            IterOp::Filter if truthy => {
                let elem_live = scope.get(h_elem);
                let out_ptr = scope.get_ptr(h_out.unwrap());
                crate::array::array_push(scope.vm(), out_ptr, elem_live)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            }
            IterOp::Some if truthy => return Ok(Some(Value::TRUE)),
            IterOp::Every if !truthy => return Ok(Some(Value::FALSE)),
            IterOp::Find if truthy => return Ok(Some(scope.get(h_elem))),
            IterOp::FindIndex if truthy => return Ok(Some(Value::from_f64(i as f64))),
            _ => {}
        }
    }
    Ok(Some(match op {
        IterOp::Filter => scope.get(h_out.unwrap()),
        IterOp::Some => Value::FALSE,
        IterOp::Every => Value::TRUE,
        IterOp::FindIndex => Value::from_f64(-1.0),
        IterOp::Find | IterOp::ForEach => Value::UNDEFINED,
        _ => unreachable!(),
    }))
}

/// Fast packed-array `Array.prototype.reduce` (left-to-right; `LLP 0021.002`).
pub(crate) fn fast_array_reduce(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Option<Value>, Value> {
    let Some(arr_ptr) = this_val.as_ptr().filter(|_| this_val.is_object()) else {
        return Ok(None);
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(arr_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array) {
        return Ok(None);
    }
    let (props, proto) = unsafe {
        let a = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        (a.props, a.proto)
    };
    if !props.is_null() || proto != vm.roots.intrinsics.array_proto {
        return Ok(None);
    }
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !crate::proxy::is_callable(vm, cb) {
        return Ok(None);
    }
    let len = array_len(vm, arr_ptr);
    if len > (1 << 24) {
        return Ok(None);
    }

    let has_init = args.len() >= 2;
    let mut scope = vm.root_scope();
    let h_arr = scope.root(this_val);
    let h_cb = scope.root(cb);
    let h_init = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));

    let mut k = 0usize;
    let mut step = 0u64;
    let init_acc = if has_init {
        scope.get(h_init)
    } else {
        let mut found = None;
        while k < len {
            charge_loop_fuel(scope.vm(), step)?;
            step += 1;
            let idx = k;
            k += 1;
            let arr_live = scope.get(h_arr);
            let aptr = arr_live.as_ptr().unwrap();
            if let Some(v) = unsafe { read_packed_elem_live(scope.vm_ref(), aptr, idx) } {
                found = Some(v);
                break;
            }
            if elem_has(scope.vm(), arr_live, idx as u64)? {
                let arr_live = scope.get(h_arr);
                found = Some(elem_get(scope.vm(), arr_live, idx as u64)?);
                break;
            }
        }
        match found {
            Some(v) => v,
            None => {
                return Err(scope
                    .vm()
                    .make_type_error("Reduce of empty array with no initial value"));
            }
        }
    };
    let h_acc = scope.root(init_acc);
    while k < len {
        charge_loop_fuel(scope.vm(), step)?;
        step += 1;
        let idx = k;
        k += 1;
        let arr_live = scope.get(h_arr);
        let aptr = arr_live.as_ptr().unwrap();
        let elem = match unsafe { read_packed_elem_live(scope.vm_ref(), aptr, idx) } {
            Some(v) => v,
            None => {
                if !elem_has(scope.vm(), arr_live, idx as u64)? {
                    continue;
                }
                let arr_live = scope.get(h_arr);
                elem_get(scope.vm(), arr_live, idx as u64)?
            }
        };
        let cb_live = scope.get(h_cb);
        let acc_live = scope.get(h_acc);
        let arr_live = scope.get(h_arr);
        let r = scope.vm().call_value(
            cb_live,
            Value::UNDEFINED,
            &[acc_live, elem, Value::from_f64(idx as f64), arr_live],
        )?;
        scope.set(h_acc, r);
    }
    Ok(Some(scope.get(h_acc)))
}

/// Read raw `SmallValue` slot `slot` from an `ObjectCell` (inline or overflow).
#[inline(always)]
unsafe fn read_obj_slot_raw(cage: *const u8, ptr: HeapPtr32, icap: u32, slot: u32) -> SmallValue {
    unsafe {
        let raw = cage.add(ptr.raw() as usize);
        if slot < icap {
            *(raw.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue).add(slot as usize)
        } else {
            let ov = (*(raw as *const ObjectCell)).overflow;
            if ov.is_null() {
                SmallValue::EMPTY
            } else {
                *(cage
                    .add(ov.raw() as usize)
                    .add(core::mem::size_of::<SmallValueArrayCell>())
                    as *const SmallValue)
                    .add((slot - icap) as usize)
            }
        }
    }
}

/// Cached shape-transition fast path for `BuiltinId::ObjectRest` (`LLP 0021.002`).
///
/// @ref LLP 0021.002#2-settled-design-post-5-seat-panel — 64-entry ObjectRest shape-plan cache
pub(crate) fn try_fast_object_rest_cached(
    vm: &mut Vm,
    src_root: usize,
    sh: u32,
    excl_atoms: &[u32],
) -> Result<Option<Value>, Value> {
    if excl_atoms.len() > 4 || vm.shapes.is_dict(sh) || vm.shapes.has_accessor(sh) {
        return Ok(None);
    }
    let mut h = sh.wrapping_mul(2654435761);
    for &a in excl_atoms {
        h = h.wrapping_mul(16777619) ^ a;
    }
    let idx = ((h ^ (h >> 16)) as usize) & (crate::ic_cache::OBJ_REST_CACHE_LEN - 1);
    let mut entry = vm.ext_caches.object_rest_cache[idx];
    let hit = entry.src_shape == sh
        && entry.excl_len as usize == excl_atoms.len()
        && entry.excl_atoms[..excl_atoms.len()] == *excl_atoms;

    if !hit {
        let (has_boxed, has_syms, kept) = {
            let ec = vm.shapes.get_or_build_enum_cache(sh, &vm.roots.atoms);
            if ec.has_boxed_prim || !ec.sym_keys.is_empty() {
                return Ok(None);
            }
            let mut k = [(0u32, 0u16); 24];
            let mut n = 0usize;
            for &(atom, slot) in ec.str_keys.iter() {
                if excl_atoms.contains(&atom) {
                    continue;
                }
                if n >= 24 || slot > u16::MAX as u32 {
                    return Ok(None);
                }
                k[n] = (atom, slot as u16);
                n += 1;
            }
            (false, false, (k, n))
        };
        let _ = (has_boxed, has_syms);
        let (k_arr, kept_len) = kept;
        let mut dst_shape = vm.state.empty_shape_id;
        let mut kept_slots = [0u16; 24];
        let mut max_kept_slot = 0u16;
        for i in 0..kept_len {
            let (atom, src_slot) = k_arr[i];
            let Some((next_sh, dst_slot)) =
                vm.shapes.transition_add(dst_shape, atom, crate::shape::PROP_DEFAULT)
            else {
                return Ok(None);
            };
            if dst_slot as usize != i {
                return Ok(None);
            }
            dst_shape = next_sh;
            kept_slots[i] = src_slot;
            if src_slot > max_kept_slot {
                max_kept_slot = src_slot;
            }
        }
        let mut excl_buf = [0u32; 4];
        excl_buf[..excl_atoms.len()].copy_from_slice(excl_atoms);
        entry = crate::ic_cache::ObjRestCacheEntry {
            src_shape: sh,
            dst_shape,
            excl_len: excl_atoms.len() as u8,
            kept_len: kept_len as u8,
            max_kept_slot,
            excl_atoms: excl_buf,
            kept_slots,
        };
        vm.ext_caches.object_rest_cache[idx] = entry;
    }

    let kept_len = entry.kept_len as usize;
    let cap = kept_len.clamp(4, 24) as u16;
    let op = vm.roots.intrinsics.object_proto;
    let dst = crate::object::alloc_object_with_proto(vm, op, cap)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let src_live = vm.root_at(src_root).as_ptr().unwrap();
    let dst_old = !vm.heap.is_nursery(dst);
    unsafe {
        let cage = vm.heap.cage_base();
        let src_icap = (*(cage.add(src_live.raw() as usize) as *const CellHeader)).aux() as u32;
        let dst_raw = cage.add(dst.raw() as usize);
        let dst_inline = dst_raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue;
        if kept_len > 0 && (entry.max_kept_slot as u32) < src_icap {
            let src_inline =
                cage.add(src_live.raw() as usize).add(core::mem::size_of::<ObjectCell>())
                    as *const SmallValue;
            for i in 0..kept_len {
                *dst_inline.add(i) = *src_inline.add(entry.kept_slots[i] as usize);
            }
        } else {
            for i in 0..kept_len {
                *dst_inline.add(i) =
                    read_obj_slot_raw(cage, src_live, src_icap, entry.kept_slots[i] as u32);
            }
        }
        (*(dst_raw as *mut ObjectCell)).header.extra = entry.dst_shape;
    }
    if dst_old {
        vm.heap.remember_container(dst);
    }
    Ok(Some(Value::from_object(dst)))
}

/// Bulk `copy_nonoverlapping` fast path for `BuiltinId::ArrayAppendIterable` when `src` is a
/// verified fast array (`builtin_is_fast_array(vm, &[src]) == true`; `LLP 0021.002`).
///
/// @ref LLP 0021.002#2-settled-design-post-5-seat-panel — bulk array spread copy
pub(crate) fn try_fast_array_append_bulk(
    vm: &mut Vm,
    dst_root: usize,
    src_root: usize,
) -> Result<bool, Value> {
    let dst_ptr = vm.root_at(dst_root).as_ptr().unwrap();
    let src_ptr = vm.root_at(src_root).as_ptr().unwrap();
    let (dst_ek, dst_len, dst_cap, dst_st_len, dst_ok) = unsafe {
        let cage = vm.heap.cage_base();
        let dc = &*(cage.add(dst_ptr.raw() as usize) as *const ArrayCell);
        let ok = dc.header.kind() == Some(CellKind::Array)
            && !dc.header.is_frozen_cell()
            && dc.props.is_null()
            && !dc.storage.is_null();
        if !ok {
            (0u16, 0usize, 0usize, 0usize, false)
        } else {
            let ek = dc.header.aux();
            let st_raw = cage.add(dc.storage.raw() as usize);
            let cap = (*(st_raw as *const CellHeader)).extra as usize;
            let st_len = if ek == 0 {
                (*(st_raw as *const DoubleArrayCell)).len as usize
            } else {
                (*(st_raw as *const SmallValueArrayCell)).len as usize
            };
            (ek, dc.header.extra as usize, cap, st_len, ek <= 1 && st_len == dc.header.extra as usize)
        }
    };
    if !dst_ok {
        return Ok(false);
    }
    let (src_ek, src_len, src_ok) = unsafe {
        let cage = vm.heap.cage_base();
        let sc = &*(cage.add(src_ptr.raw() as usize) as *const ArrayCell);
        let ek = sc.header.aux();
        let slen = sc.header.extra as usize;
        if slen == 0 {
            return Ok(true);
        }
        let ek_compat = ek == dst_ek || (dst_ek == 0 && dst_len == 0 && ek == 1);
        if !ek_compat || sc.storage.is_null() {
            (ek, slen, false)
        } else {
            let st_raw = cage.add(sc.storage.raw() as usize);
            if ek == 0 {
                let da_len = (*(st_raw as *const DoubleArrayCell)).len as usize;
                (ek, slen, slen <= da_len)
            } else {
                let sv_len = (*(st_raw as *const SmallValueArrayCell)).len as usize;
                if slen > sv_len {
                    (ek, slen, false)
                } else {
                    let elems = core::slice::from_raw_parts(
                        st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                        slen,
                    );
                    (ek, slen, !elems.contains(&SmallValue::EMPTY))
                }
            }
        }
    };
    let _ = dst_st_len;
    if !src_ok {
        return Ok(false);
    }
    let Some(new_len) = dst_len.checked_add(src_len) else {
        return Ok(false);
    };
    if new_len > (1 << 26) {
        return Ok(false);
    }
    if dst_ek == 0 && src_ek == 1 {
        // Empty PackedDouble target (`[]` from OP_NEW_ARRAY) receiving PackedValues source (`[...objs]`):
        // allocate exact-sized SmallValueArrayCell and copy directly!
        let new_cap = src_len.next_power_of_two().max(4) as u32;
        let new_st = vm
            .alloc_gc(ibex_heap::sv_array_size(new_cap))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let dst_live = vm.root_at(dst_root).as_ptr().unwrap();
        let src_live = vm.root_at(src_root).as_ptr().unwrap();
        let new_st_old = !vm.heap.is_nursery(new_st);
        unsafe {
            let cage = vm.heap.cage_base();
            let src_st = (*(cage.add(src_live.raw() as usize) as *const ArrayCell)).storage;
            let nraw = cage.add(new_st.raw() as usize);
            let ncell = nraw as *mut SmallValueArrayCell;
            (*ncell).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, new_cap);
            (*ncell).len = src_len as u32;
            (*ncell).pad = 0;
            let dst_elems = nraw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
            core::ptr::copy_nonoverlapping(
                cage.add(src_st.raw() as usize)
                    .add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                dst_elems,
                src_len,
            );
            for i in src_len..new_cap as usize {
                *dst_elems.add(i) = SmallValue::EMPTY;
            }
            let dc = &mut *(cage.add(dst_live.raw() as usize) as *mut ArrayCell);
            dc.header.meta = (dc.header.meta & 0xffff) | ((ElementsKind::PackedValues as u32) << 16);
            dc.header.extra = src_len as u32;
            dc.storage = new_st;
        }
        vm.heap.write_barrier_ptr(dst_live, new_st);
        if new_st_old {
            vm.heap.remember_container(new_st);
        }
        return Ok(true);
    }
    if new_len > dst_cap {
        let new_cap = new_len.next_power_of_two().max(4) as u32;
        if dst_ek == 0 {
            let new_st = vm
                .alloc_gc(ibex_heap::double_array_size(new_cap))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let dst_live = vm.root_at(dst_root).as_ptr().unwrap();
            unsafe {
                let cage = vm.heap.cage_base();
                let dc = &mut *(cage.add(dst_live.raw() as usize) as *mut ArrayCell);
                let old_st = dc.storage;
                let nraw = cage.add(new_st.raw() as usize);
                let ncell = nraw as *mut DoubleArrayCell;
                (*ncell).header = CellHeader::new(CellKind::DoubleArray, 0, 0, new_cap);
                (*ncell).len = dst_len as u32;
                (*ncell).pad = 0;
                if dst_len > 0 {
                    core::ptr::copy_nonoverlapping(
                        cage.add(old_st.raw() as usize)
                            .add(core::mem::size_of::<DoubleArrayCell>()) as *const f64,
                        nraw.add(core::mem::size_of::<DoubleArrayCell>()) as *mut f64,
                        dst_len,
                    );
                }
                dc.storage = new_st;
            }
            vm.heap.write_barrier_ptr(dst_live, new_st);
        } else {
            let new_st = vm
                .alloc_gc(ibex_heap::sv_array_size(new_cap))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let dst_live = vm.root_at(dst_root).as_ptr().unwrap();
            let new_st_old = !vm.heap.is_nursery(new_st);
            unsafe {
                let cage = vm.heap.cage_base();
                let dc = &mut *(cage.add(dst_live.raw() as usize) as *mut ArrayCell);
                let old_st = dc.storage;
                let nraw = cage.add(new_st.raw() as usize);
                let ncell = nraw as *mut SmallValueArrayCell;
                (*ncell).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, new_cap);
                (*ncell).len = dst_len as u32;
                (*ncell).pad = 0;
                let dst_elems = nraw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
                if dst_len > 0 {
                    core::ptr::copy_nonoverlapping(
                        cage.add(old_st.raw() as usize)
                            .add(core::mem::size_of::<SmallValueArrayCell>())
                            as *const SmallValue,
                        dst_elems,
                        dst_len,
                    );
                }
                for i in dst_len..new_cap as usize {
                    *dst_elems.add(i) = SmallValue::EMPTY;
                }
                dc.storage = new_st;
            }
            vm.heap.write_barrier_ptr(dst_live, new_st);
            if new_st_old {
                vm.heap.remember_container(new_st);
            }
        }
    }

    // Copy snapshot `src[0..src_len]` -> `dst[dst_len..new_len]` (safe even for self-spread `dst == src`).
    let dst_live = vm.root_at(dst_root).as_ptr().unwrap();
    let src_live = vm.root_at(src_root).as_ptr().unwrap();
    let dst_st = unsafe {
        let cage = vm.heap.cage_base();
        let dst_st = (*(cage.add(dst_live.raw() as usize) as *const ArrayCell)).storage;
        let src_st = (*(cage.add(src_live.raw() as usize) as *const ArrayCell)).storage;
        if dst_ek == 0 {
            let s_ptr = cage
                .add(src_st.raw() as usize)
                .add(core::mem::size_of::<DoubleArrayCell>()) as *const f64;
            let d_ptr = (cage
                .add(dst_st.raw() as usize)
                .add(core::mem::size_of::<DoubleArrayCell>()) as *mut f64)
                .add(dst_len);
            core::ptr::copy(s_ptr, d_ptr, src_len);
            (*(cage.add(dst_st.raw() as usize) as *mut DoubleArrayCell)).len = new_len as u32;
        } else {
            let s_ptr = cage
                .add(src_st.raw() as usize)
                .add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue;
            let d_ptr = (cage
                .add(dst_st.raw() as usize)
                .add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue)
                .add(dst_len);
            core::ptr::copy(s_ptr, d_ptr, src_len);
            (*(cage.add(dst_st.raw() as usize) as *mut SmallValueArrayCell)).len = new_len as u32;
        }
        (*(cage.add(dst_live.raw() as usize) as *mut ArrayCell)).header.extra = new_len as u32;
        dst_st
    };
    if dst_ek != 0 && !vm.heap.is_nursery(dst_st) {
        vm.heap.remember_container(dst_st);
    }
    Ok(true)
}
