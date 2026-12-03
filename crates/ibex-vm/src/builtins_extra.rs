//! Extended ES2024 standard library builtins (`Object.*`, `Array.prototype.*`,
//! `String.prototype.*`, `Function.prototype.bind`, `Date`, `Math.*`, URI codecs,
//! `structuredClone`, `BoundCallback` dispatch, and optional `feature = "eval"`).
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — ES2024 builtins
//! @ref LLP 0003#4-link-by-use-capability-scoped-eval-feature--eval — optional eval

use crate::builtins::BuiltinId;
use crate::collections::{
    PRIVATE_KEY_PREFIX, SYM_ITERATOR, collect_iterable, make_iterator_obj, parse_symbol_prop_key,
    prop_key_to_atom, same_value, step_iterator, symbol_to_prop_key,
};
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_has, array_len,
    array_push, array_set_length, get_prop_by_atom, prototype_of,
    put_prop_with_ic, set_prototype_of, to_int32, value_to_number,
};
use crate::promise::{
    PROMISE_REJECTED, builtin_promise_resolve, invoke_comb_step, resolve_promise, settle_promise,
};
use crate::regexp_js::{is_regexp, string_replace_regexp};
use crate::string::{heap_string_to_rust, value_to_bool};
use crate::vm::{BoundCallback, IterKind, Vm};
use ibex_heap::{CellHeader, CellKind, ElementsKind, ObjectCell, ProxyCell, TypedArrayKind};
use ibex_value::{HeapPtr32, Value};

/// Invoke a `BoundCallback` registered on `vm.roots.bound_callbacks`.
pub fn invoke_bound_callback(
    vm: &mut Vm,
    cb_id: u32,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let cb = vm
        .roots
        .bound_callbacks
        .get(cb_id as usize)
        .cloned()
        .ok_or_else(|| vm.make_type_error("Invalid internal callback"))?;
    match cb {
        BoundCallback::PromiseResolve { promise, settled_id } => {
            if vm.roots.promise_settled[settled_id as usize] {
                return Ok(Value::UNDEFINED);
            }
            vm.roots.promise_settled[settled_id as usize] = true;
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            resolve_promise(vm, promise, val).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::UNDEFINED)
        }
        BoundCallback::PromiseReject { promise, settled_id } => {
            if vm.roots.promise_settled[settled_id as usize] {
                return Ok(Value::UNDEFINED);
            }
            vm.roots.promise_settled[settled_id as usize] = true;
            let reason = args.first().copied().unwrap_or(Value::UNDEFINED);
            settle_promise(vm, promise, PROMISE_REJECTED, reason)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::UNDEFINED)
        }
        BoundCallback::PromiseFinally { on_finally, is_reject } => {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let saved = vm.push_root(val);
            let _ = vm.call_value(on_finally, Value::UNDEFINED, &[])?;
            let orig = vm.root_at(saved);
            vm.pop_roots(saved);
            if is_reject { Err(orig) } else { Ok(orig) }
        }
        BoundCallback::PromiseCombStep {
            kind,
            is_reject,
            index,
            out_promise,
            results_arr,
            counter_id,
            settled_id,
        } => {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            invoke_comb_step(
                vm,
                kind,
                is_reject,
                index,
                out_promise,
                results_arr,
                counter_id,
                settled_id,
                val,
            )
        }
        BoundCallback::BoundFn {
            target,
            this_arg,
            preset_args,
        } => {
            let mut full_args = Vec::with_capacity(preset_args.len() + args.len());
            full_args.extend_from_slice(&preset_args);
            full_args.extend_from_slice(args);
            let _ = this;
            vm.call_value(target, this_arg, &full_args)
        }
        BoundCallback::ProxyRevoke { proxy } => {
            unsafe {
                let c = vm.heap.ptr_to_raw(proxy) as *mut ProxyCell;
                (*c).header.extra = 1;
                (*c).target = HeapPtr32::NULL;
                (*c).handler = HeapPtr32::NULL;
            }
            Ok(Value::UNDEFINED)
        }
        BoundCallback::IteratorNext { .. } => step_iterator(vm, cb_id),
    }
}

/// Dispatch all extended ES2024 builtins (IDs >= 200).
pub fn call_builtin_extra(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    match id {
        BuiltinId::ReturnThis => Ok(this),
        BuiltinId::ObjectIs => {
            let a = args.first().copied().unwrap_or(Value::UNDEFINED);
            let b = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            Ok(Value::from_bool(same_value(vm, a, b)))
        }
        BuiltinId::ObjectSetProto => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            let proto = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            if !obj.is_object() {
                return Err(vm.make_type_error("Object.setPrototypeOf called on non-object"));
            }
            let new_proto = if proto.is_null() {
                HeapPtr32::NULL
            } else if proto.is_object() {
                proto.as_ptr().unwrap()
            } else {
                return Err(vm.make_type_error("Object prototype may only be an Object or null"));
            };
            set_prototype_of(vm, obj.as_ptr().unwrap(), new_proto)?;
            Ok(obj)
        }
        BuiltinId::ObjectDefineProp => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            let key = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let desc = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            crate::descriptor::builtin_define_property(vm, obj, key, desc)
        }
        BuiltinId::ObjectGetOwnPropDesc => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            let key = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            crate::descriptor::builtin_get_own_property_descriptor(vm, obj, key)
        }
        BuiltinId::ObjectGetOwnPropNames => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            let saved = vm.push_root(obj);
            let names = crate::descriptor::collect_own_property_names(vm, obj);
            let arr = alloc_array(vm, names.len(), ElementsKind::PackedValues).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let ar = vm.push_root(Value::from_object(arr));
            for name in names {
                let sp = vm.alloc_str(&name).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
                array_push(vm, vm.root_at(ar).as_ptr().unwrap(), Value::from_string(sp)).map_err(
                    |_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("Out of memory")
                    },
                )?;
            }
            let out = vm.root_at(ar);
            vm.pop_roots(saved);
            Ok(out)
        }
        BuiltinId::ObjectGetOwnPropSymbols => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            let saved = vm.push_root(obj);
            let arr = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let ar = vm.push_root(Value::from_object(arr));
            let obj_live = vm.root_at(saved);
            if obj_live.is_object() {
                let ptr = obj_live.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Object) {
                    let props = vm.shapes.own_keys_in_order(hdr.extra);
                    for (atom, _) in props {
                        let name = vm.roots.atoms.get_str(atom).to_string();
                        if let Some(sym) = parse_symbol_prop_key(&name) {
                            array_push(vm, vm.root_at(ar).as_ptr().unwrap(), Value::from_symbol(sym))
                                .map_err(|_| {
                                    vm.pop_roots(saved);
                                    vm.make_range_error("Out of memory")
                                })?;
                        }
                    }
                }
            }
            let out = vm.root_at(ar);
            vm.pop_roots(saved);
            Ok(out)
        }
        BuiltinId::ObjectFromEntries => {
            let items = collect_iterable(vm, args.first().copied().unwrap_or(Value::UNDEFINED))?;
            let saved = vm.roots.handles.len();
            for &it in &items {
                vm.push_root(it);
            }
            let op = vm.roots.intrinsics.object_proto;
            let obj = alloc_object_with_proto(vm, op, items.len().min(32) as u16)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let or = vm.push_root(Value::from_object(obj));
            for i in 0..items.len() {
                let entry = vm.root_at(saved + i);
                if !entry.is_object() {
                    vm.pop_roots(saved);
                    return Err(vm.make_type_error("Iterator value is not an entry object"));
                }
                let p = entry.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
                let (k, v) = if hdr.kind() == Some(CellKind::Array) {
                    (array_get(vm, p, 0), array_get(vm, p, 1))
                } else {
                    let a0 = vm.roots.atoms.intern("0");
                    let a1 = vm.roots.atoms.intern("1");
                    (get_prop_by_atom(vm, entry, a0), get_prop_by_atom(vm, entry, a1))
                };
                let atom = prop_key_to_atom(vm, k);
                put_prop_with_ic(vm, vm.root_at(or), atom, v, None)?;
            }
            let out = vm.root_at(or);
            vm.pop_roots(saved);
            Ok(out)
        }
        BuiltinId::ObjectSeal => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            if obj.is_object() {
                crate::descriptor::seal_object(vm, obj.as_ptr().unwrap());
            }
            Ok(obj)
        }
        BuiltinId::ObjectIsSealed => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            if obj.is_object() {
                Ok(Value::from_bool(crate::descriptor::is_object_sealed(
                    vm,
                    obj.as_ptr().unwrap(),
                )))
            } else {
                Ok(Value::TRUE)
            }
        }
        BuiltinId::ObjectPreventExtensions => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            if obj.is_object() {
                crate::descriptor::prevent_extensions(vm, obj.as_ptr().unwrap());
            }
            Ok(obj)
        }
        BuiltinId::ObjectIsExtensible => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            if obj.is_object() {
                Ok(Value::from_bool(crate::descriptor::is_object_extensible(
                    vm,
                    obj.as_ptr().unwrap(),
                )))
            } else {
                Ok(Value::FALSE)
            }
        }
        BuiltinId::FunctionBind => {
            if !crate::proxy::is_callable(vm, this) {
                return Err(vm.make_type_error("Bind must be called on a function"));
            }
            let this_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let preset_len = args.len().saturating_sub(1);
            let saved = vm.push_root(this);
            vm.push_root(this_arg);
            let pbase = vm.roots.handles.len();
            for &pa in args.iter().skip(1) {
                vm.push_root(pa);
            }
            let f = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "bound", u32::MAX)
                .map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            let live_preset: Vec<Value> = (0..preset_len).map(|i| vm.root_at(pbase + i)).collect();
            vm.attach_bound_callback(
                f,
                BoundCallback::BoundFn {
                    target: vm.root_at(saved),
                    this_arg: vm.root_at(saved + 1),
                    preset_args: live_preset,
                },
            );
            vm.pop_roots(saved);
            Ok(Value::from_object(f))
        }
        // Array extensions
        BuiltinId::ArrayOf => {
            let saved = vm.roots.handles.len();
            for &a in args {
                vm.push_root(a);
            }
            let arr = alloc_array(vm, args.len(), ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let ar = vm.push_root(Value::from_object(arr));
            for i in 0..args.len() {
                array_push(vm, vm.root_at(ar).as_ptr().unwrap(), vm.root_at(saved + i))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            let out = vm.root_at(ar);
            vm.pop_roots(saved);
            Ok(out)
        }
        BuiltinId::ArrayUnshift => {
            let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
                return Ok(Value::from_f64(0.0));
            };
            let saved = vm.push_root(this);
            let old_len = array_len(vm, ptr);
            let mut old_elems = Vec::with_capacity(old_len);
            for i in 0..old_len {
                let v = array_get(vm, ptr, i);
                vm.push_root(v);
                old_elems.push(v);
            }
            let arg_base = vm.roots.handles.len();
            for &a in args {
                vm.push_root(a);
            }
            let new_len = old_len + args.len();
            array_set_length(vm, vm.root_at(saved).as_ptr().unwrap(), 0);
            for i in 0..args.len() {
                array_push(vm, vm.root_at(saved).as_ptr().unwrap(), vm.root_at(arg_base + i))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            for i in 0..old_elems.len() {
                array_push(vm, vm.root_at(saved).as_ptr().unwrap(), vm.root_at(saved + 1 + i))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            vm.pop_roots(saved);
            Ok(Value::from_f64(new_len as f64))
        }
        BuiltinId::ArraySplice => {
            let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
                return Err(vm.make_type_error("Array.prototype.splice called on non-array"));
            };
            let len = array_len(vm, ptr) as i64;
            let raw_start = args.first().map(|&v| value_to_number(vm, v) as i64).unwrap_or(0);
            let start = if raw_start < 0 {
                (len + raw_start).max(0)
            } else {
                raw_start.min(len)
            } as usize;
            let del_count = if args.len() < 2 {
                (len as usize).saturating_sub(start)
            } else {
                let d = value_to_number(vm, args[1]) as i64;
                d.clamp(0, (len as usize - start) as i64) as usize
            };
            let saved = vm.push_root(this);
            let elems_base = vm.roots.handles.len();
            for i in 0..len as usize {
                let v = array_get(vm, ptr, i);
                vm.push_root(v);
            }
            let ins_base = vm.roots.handles.len();
            let ins_count = args.len().saturating_sub(2);
            for &a in args.iter().skip(2) {
                vm.push_root(a);
            }
            let removed = alloc_array(vm, del_count, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let rem_root = vm.push_root(Value::from_object(removed));
            for i in start..start + del_count {
                array_push(vm, vm.root_at(rem_root).as_ptr().unwrap(), vm.root_at(elems_base + i))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            array_set_length(vm, vm.root_at(saved).as_ptr().unwrap(), 0);
            for i in 0..start {
                array_push(vm, vm.root_at(saved).as_ptr().unwrap(), vm.root_at(elems_base + i))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            for i in 0..ins_count {
                array_push(vm, vm.root_at(saved).as_ptr().unwrap(), vm.root_at(ins_base + i))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            for i in (start + del_count)..(len as usize) {
                array_push(vm, vm.root_at(saved).as_ptr().unwrap(), vm.root_at(elems_base + i))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            let out = vm.root_at(rem_root);
            vm.pop_roots(saved);
            Ok(out)
        }
        BuiltinId::ArrayFlat => {
            let depth = args
                .first()
                .map(|&v| {
                    if v.is_undefined() {
                        1i32
                    } else {
                        let n = value_to_number(vm, v);
                        if n.is_infinite() && n > 0.0 {
                            64
                        } else {
                            (n as i32).max(0)
                        }
                    }
                })
                .unwrap_or(1);
            let saved = vm.push_root(this);
            let out_arr = alloc_array(vm, 4, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let out_root = vm.push_root(Value::from_object(out_arr));
            flatten_into(vm, vm.root_at(saved), out_root, depth)?;
            let out = vm.root_at(out_root);
            vm.pop_roots(saved);
            Ok(out)
        }
        BuiltinId::ArrayFlatMap => {
            let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
            let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
                return Err(vm.make_type_error("flatMap called on non-array"));
            };
            if !crate::proxy::is_callable(vm, cb) {
                return Err(vm.make_type_error("callback is not a function"));
            }
            let len = array_len(vm, ptr);
            let saved = vm.push_root(this);
            vm.push_root(cb);
            vm.push_root(this_arg);
            let out_arr = alloc_array(vm, len, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let out_root = vm.push_root(Value::from_object(out_arr));
            for i in 0..len {
                let p = vm.root_at(saved).as_ptr().unwrap();
                if !array_has(vm, p, i) {
                    continue;
                }
                let elem = array_get(vm, p, i);
                let mapped = vm.call_value(
                    vm.root_at(saved + 1),
                    vm.root_at(saved + 2),
                    &[elem, Value::from_f64(i as f64), vm.root_at(saved)],
                )?;
                flatten_into(vm, mapped, out_root, 1)?;
            }
            let out = vm.root_at(out_root);
            vm.pop_roots(saved);
            Ok(out)
        }
        BuiltinId::ArrayFindIndex | BuiltinId::ArrayFindLast | BuiltinId::ArrayFindLastIndex => {
            let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
            let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
                return Ok(if id == BuiltinId::ArrayFindLast {
                    Value::UNDEFINED
                } else {
                    Value::from_f64(-1.0)
                });
            };
            if !crate::proxy::is_callable(vm, cb) {
                return Err(vm.make_type_error("callback is not a function"));
            }
            let len = array_len(vm, ptr);
            let saved = vm.push_root(this);
            vm.push_root(cb);
            vm.push_root(this_arg);
            let reverse = matches!(id, BuiltinId::ArrayFindLast | BuiltinId::ArrayFindLastIndex);
            for step in 0..len {
                let i = if reverse { len - 1 - step } else { step };
                let elem = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i);
                let er = vm.push_root(elem);
                let r = vm.call_value(
                    vm.root_at(saved + 1),
                    vm.root_at(saved + 2),
                    &[elem, Value::from_f64(i as f64), vm.root_at(saved)],
                )?;
                let hit = unsafe { value_to_bool(vm.heap.cage_base(), r) };
                if hit {
                    let res = if id == BuiltinId::ArrayFindLast {
                        vm.root_at(er)
                    } else {
                        Value::from_f64(i as f64)
                    };
                    vm.pop_roots(saved);
                    return Ok(res);
                }
                vm.pop_roots(er);
            }
            vm.pop_roots(saved);
            Ok(if id == BuiltinId::ArrayFindLast {
                Value::UNDEFINED
            } else {
                Value::from_f64(-1.0)
            })
        }
        BuiltinId::ArrayAt => {
            let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
                return Ok(Value::UNDEFINED);
            };
            let len = array_len(vm, ptr) as i64;
            let idx = args.first().map(|&v| value_to_number(vm, v) as i64).unwrap_or(0);
            let k = if idx < 0 { len + idx } else { idx };
            if k < 0 || k >= len {
                Ok(Value::UNDEFINED)
            } else {
                Ok(array_get(vm, ptr, k as usize))
            }
        }
        BuiltinId::ArrayToReversed => {
            let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
                return Err(vm.make_type_error("toReversed called on non-array"));
            };
            let len = array_len(vm, ptr);
            let saved = vm.push_root(this);
            let out = alloc_array(vm, len, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let or = vm.push_root(Value::from_object(out));
            for i in (0..len).rev() {
                let v = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i);
                array_push(vm, vm.root_at(or).as_ptr().unwrap(), v)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            let res = vm.root_at(or);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ArrayToSorted => {
            // Clone then sort via Array.prototype.sort (rooting comparator args across clone alloc!)
            let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
                return Err(vm.make_type_error("toSorted called on non-array"));
            };
            let len = array_len(vm, ptr);
            let saved = vm.push_root(this);
            let arg_base = vm.roots.handles.len();
            for &a in args {
                vm.push_root(a);
            }
            let out = alloc_array(vm, len, ElementsKind::PackedValues).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let or = vm.push_root(Value::from_object(out));
            for i in 0..len {
                let v = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i);
                array_push(vm, vm.root_at(or).as_ptr().unwrap(), v).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            }
            let cloned = vm.root_at(or);
            let live_args: Vec<Value> = (0..args.len()).map(|i| vm.root_at(arg_base + i)).collect();
            let res = crate::builtins::call_builtin(vm, BuiltinId::ArraySort, cloned, &live_args, 0);
            vm.pop_roots(saved);
            res
        }
        BuiltinId::ArrayReduceRight => {
            let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
            let Some(ptr) = this.as_ptr().filter(|_| this.is_object()) else {
                return Err(vm.make_type_error("reduceRight called on non-array"));
            };
            if !crate::proxy::is_callable(vm, cb) {
                return Err(vm.make_type_error("callback is not a function"));
            }
            let len = array_len(vm, ptr);
            let saved = vm.push_root(this);
            vm.push_root(cb);
            let (mut acc, mut idx) = if args.len() >= 2 {
                (args[1], len as i64 - 1)
            } else {
                let mut found = None;
                for i in (0..len).rev() {
                    if array_has(vm, ptr, i) {
                        found = Some((array_get(vm, ptr, i), i as i64 - 1));
                        break;
                    }
                }
                match found {
                    Some(pair) => pair,
                    None => {
                        vm.pop_roots(saved);
                        return Err(vm.make_type_error("Reduce of empty array with no initial value"));
                    }
                }
            };
            let acc_r = vm.push_root(acc);
            while idx >= 0 {
                let p = vm.root_at(saved).as_ptr().unwrap();
                if !array_has(vm, p, idx as usize) {
                    idx -= 1;
                    continue;
                }
                let elem = array_get(vm, p, idx as usize);
                let cur_acc = vm.root_at(acc_r);
                acc = vm.call_value(
                    vm.root_at(saved + 1),
                    Value::UNDEFINED,
                    &[cur_acc, elem, Value::from_f64(idx as f64), vm.root_at(saved)],
                )?;
                vm.roots.handles[acc_r] = acc;
                idx -= 1;
            }
            let out = vm.root_at(acc_r);
            vm.pop_roots(saved);
            Ok(out)
        }
        BuiltinId::ArrayValues => {
            make_iterator_obj(vm, IterKind::ArrayValues, this).map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::ArrayKeys => {
            make_iterator_obj(vm, IterKind::ArrayKeys, this).map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::ArrayEntries => {
            make_iterator_obj(vm, IterKind::ArrayEntries, this).map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::ArrayCopyWithin => crate::array::builtin_array_copy_within(vm, this, args),
        // String extensions
        BuiltinId::StringLastIndexOf => {
            let s = vm.format_value(this);
            let needle = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
            let res = s.rfind(&needle).map(|b| s[..b].encode_utf16().count() as f64).unwrap_or(-1.0);
            Ok(Value::from_f64(res))
        }
        BuiltinId::StringPadStart | BuiltinId::StringPadEnd => {
            let s = vm.format_value(this);
            let target_len = args
                .first()
                .map(|&v| value_to_number(vm, v).max(0.0) as usize)
                .unwrap_or(0);
            let pad_str = match args.get(1) {
                Some(&v) if !v.is_undefined() => vm.format_value(v),
                _ => " ".to_string(),
            };
            let cur_len = s.chars().count();
            if target_len <= cur_len || pad_str.is_empty() {
                let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("Out of memory"))?;
                return Ok(Value::from_string(p));
            }
            let need = target_len - cur_len;
            let pad_chars: Vec<char> = pad_str.chars().collect();
            let mut pad = String::with_capacity(need);
            for i in 0..need {
                pad.push(pad_chars[i % pad_chars.len()]);
            }
            let out = if id == BuiltinId::StringPadStart {
                format!("{pad}{s}")
            } else {
                format!("{s}{pad}")
            };
            let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::StringTrimStart => {
            let s = vm.format_value(this);
            let p = vm.alloc_str(s.trim_start()).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::StringTrimEnd => {
            let s = vm.format_value(this);
            let p = vm.alloc_str(s.trim_end()).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::StringAt => {
            let s = vm.format_value(this);
            let units: Vec<u16> = s.encode_utf16().collect();
            let idx = args.first().map(|&v| value_to_number(vm, v) as i64).unwrap_or(0);
            let k = if idx < 0 { units.len() as i64 + idx } else { idx };
            if k < 0 || k >= units.len() as i64 {
                Ok(Value::UNDEFINED)
            } else {
                let ch = String::from_utf16_lossy(&[units[k as usize]]);
                let p = vm.alloc_str(&ch).map_err(|_| vm.make_range_error("Out of memory"))?;
                Ok(Value::from_string(p))
            }
        }
        BuiltinId::StringReplaceAll => {
            let search = args.first().copied().unwrap_or(Value::UNDEFINED);
            let repl = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            if is_regexp(vm, search) {
                return string_replace_regexp(vm, this, search, repl, true);
            }
            let s = vm.format_value(this);
            let pat = vm.format_value(search);
            let rep = vm.format_value(repl);
            let out = if pat.is_empty() {
                let mut res = String::new();
                res.push_str(&rep);
                for ch in s.chars() {
                    res.push(ch);
                    res.push_str(&rep);
                }
                res
            } else {
                s.replace(&pat, &rep)
            };
            let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::StringConcat => {
            let mut out = vm.format_value(this);
            for &a in args {
                out.push_str(&vm.format_value(a));
            }
            let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::StringCodePointAt => {
            let s = vm.format_value(this);
            let idx = args.first().map(|&v| value_to_number(vm, v) as isize).unwrap_or(0);
            if idx < 0 {
                return Ok(Value::UNDEFINED);
            }
            let mut u16_pos = 0usize;
            for ch in s.chars() {
                if u16_pos == idx as usize {
                    return Ok(Value::from_f64(ch as u32 as f64));
                }
                u16_pos += ch.len_utf16();
            }
            Ok(Value::UNDEFINED)
        }
        BuiltinId::StringFromCodePoint => {
            let mut out = String::with_capacity(args.len());
            for &a in args {
                let n = value_to_number(vm, a);
                if !n.is_finite() || n.fract() != 0.0 || !(0.0..=0x10FFFF as f64).contains(&n) {
                    return Err(vm.make_range_error("Invalid code point"));
                }
                if let Some(ch) = char::from_u32(n as u32) {
                    out.push(ch);
                }
            }
            let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::StringIterator => {
            let sp = if this.is_string() {
                this
            } else {
                let s = vm.format_value(this);
                Value::from_string(vm.alloc_str(&s).map_err(|_| vm.make_range_error("Out of memory"))?)
            };
            make_iterator_obj(vm, IterKind::StringChars, sp).map_err(|_| vm.make_range_error("Out of memory"))
        }
        // Extended Math
        BuiltinId::MathTan => Ok(Value::from_f64(value_to_number(vm, args.first().copied().unwrap_or(Value::NAN)).tan())),
        BuiltinId::MathAsin => Ok(Value::from_f64(value_to_number(vm, args.first().copied().unwrap_or(Value::NAN)).asin())),
        BuiltinId::MathAcos => Ok(Value::from_f64(value_to_number(vm, args.first().copied().unwrap_or(Value::NAN)).acos())),
        BuiltinId::MathAtan => Ok(Value::from_f64(value_to_number(vm, args.first().copied().unwrap_or(Value::NAN)).atan())),
        BuiltinId::MathAtan2 => {
            let y = value_to_number(vm, args.first().copied().unwrap_or(Value::NAN));
            let x = value_to_number(vm, args.get(1).copied().unwrap_or(Value::NAN));
            Ok(Value::from_f64(y.atan2(x)))
        }
        BuiltinId::MathLog2 => Ok(Value::from_f64(value_to_number(vm, args.first().copied().unwrap_or(Value::NAN)).log2())),
        BuiltinId::MathLog10 => Ok(Value::from_f64(value_to_number(vm, args.first().copied().unwrap_or(Value::NAN)).log10())),
        BuiltinId::MathCbrt => Ok(Value::from_f64(value_to_number(vm, args.first().copied().unwrap_or(Value::NAN)).cbrt())),
        BuiltinId::MathSign => {
            let x = value_to_number(vm, args.first().copied().unwrap_or(Value::NAN));
            let r = if x.is_nan() || x == 0.0 { x } else if x > 0.0 { 1.0 } else { -1.0 };
            Ok(Value::from_f64(r))
        }
        BuiltinId::MathHypot => {
            let mut sum = 0.0f64;
            for &a in args {
                let x = value_to_number(vm, a);
                sum += x * x;
            }
            Ok(Value::from_f64(sum.sqrt()))
        }
        // Complete Date constructor, static methods, UTC/local getters/setters, & ES-262 locale fallbacks
        BuiltinId::DateCtor
        | BuiltinId::DateGetTime
        | BuiltinId::DateToISOString
        | BuiltinId::DateUtc
        | BuiltinId::DateParse
        | BuiltinId::DateGetUtcFullYear
        | BuiltinId::DateGetUtcMonth
        | BuiltinId::DateGetUtcDate
        | BuiltinId::DateGetUtcDay
        | BuiltinId::DateGetUtcHours
        | BuiltinId::DateGetUtcMinutes
        | BuiltinId::DateGetUtcSeconds
        | BuiltinId::DateGetUtcMilliseconds
        | BuiltinId::DateGetFullYear
        | BuiltinId::DateGetMonth
        | BuiltinId::DateGetDate
        | BuiltinId::DateGetDay
        | BuiltinId::DateGetHours
        | BuiltinId::DateGetMinutes
        | BuiltinId::DateGetSeconds
        | BuiltinId::DateGetMilliseconds
        | BuiltinId::DateGetTimezoneOffset
        | BuiltinId::DateSetTime
        | BuiltinId::DateSetUtcMilliseconds
        | BuiltinId::DateSetUtcSeconds
        | BuiltinId::DateSetUtcMinutes
        | BuiltinId::DateSetUtcHours
        | BuiltinId::DateSetUtcDate
        | BuiltinId::DateSetUtcMonth
        | BuiltinId::DateSetUtcFullYear
        | BuiltinId::DateSetMilliseconds
        | BuiltinId::DateSetSeconds
        | BuiltinId::DateSetMinutes
        | BuiltinId::DateSetHours
        | BuiltinId::DateSetDate
        | BuiltinId::DateSetMonth
        | BuiltinId::DateSetFullYear
        | BuiltinId::DateToUtcString
        | BuiltinId::DateToDateString
        | BuiltinId::DateToTimeString
        | BuiltinId::DateToString
        | BuiltinId::DateToJson
        | BuiltinId::DateToLocaleString
        | BuiltinId::DateToLocaleDateString
        | BuiltinId::DateToLocaleTimeString
        | BuiltinId::StringLocaleCompare
        | BuiltinId::NumberToLocaleString
        | BuiltinId::ArrayToLocaleString => {
            crate::date::dispatch_date_and_locale(vm, id, this, args)
        }
        #[cfg(feature = "intl")]
        BuiltinId::IntlGetCanonicalLocales
        | BuiltinId::IntlNumberFormatCtor
        | BuiltinId::IntlNumberFormatFormat
        | BuiltinId::IntlNumberFormatResolvedOptions
        | BuiltinId::IntlDateTimeFormatCtor
        | BuiltinId::IntlDateTimeFormatFormat
        | BuiltinId::IntlDateTimeFormatResolvedOptions => {
            crate::intl_bridge::dispatch_intl(vm, id, this, args)
        }
        // URI encoding / decoding
        BuiltinId::EncodeURIComponent => {
            let s = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
            let enc = percent_encode(&s, false);
            let p = vm.alloc_str(&enc).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::EncodeURI => {
            let s = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
            let enc = percent_encode(&s, true);
            let p = vm.alloc_str(&enc).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::DecodeURIComponent | BuiltinId::DecodeURI => {
            let s = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
            let dec = percent_decode(&s).map_err(|e| {
                let g = Value::from_object(vm.roots.intrinsics.global_obj);
                let a_uri = vm.roots.atoms.intern("URIError");
                let ctor = get_prop_by_atom(vm, g, a_uri);
                let proto = if ctor.is_object() {
                    let pv = get_prop_by_atom(vm, ctor, vm.wk.prototype);
                    pv.as_ptr()
                        .filter(|_| pv.is_object())
                        .unwrap_or(vm.roots.intrinsics.error_proto)
                } else {
                    vm.roots.intrinsics.error_proto
                };
                vm.make_error_with_proto(proto, "URIError", &e)
            })?;
            let p = vm.alloc_str(&dec).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        // Additional TypedArray constructors
        BuiltinId::Int8ArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Int8, args),
        BuiltinId::Uint8ClampedArrayCtor => {
            crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Uint8Clamped, args)
        }
        BuiltinId::Int16ArrayCtor => {
            crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Int16, args)
        }
        BuiltinId::Uint16ArrayCtor => {
            crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Uint16, args)
        }
        BuiltinId::Uint32ArrayCtor => {
            crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Uint32, args)
        }
        BuiltinId::Float32ArrayCtor => {
            crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Float32, args)
        }
        BuiltinId::ArrayBufferIsView => {
            let v = args.first().copied().unwrap_or(Value::UNDEFINED);
            let is_view = (v.is_object()
                && unsafe { (*(vm.heap.ptr_to_raw(v.as_ptr().unwrap()) as *const CellHeader)).kind() }
                    == Some(CellKind::TypedArray))
                || crate::dataview::is_dataview(vm, v);
            Ok(Value::from_bool(is_view))
        }
        BuiltinId::StructuredClone => {
            let v = args.first().copied().unwrap_or(Value::UNDEFINED);
            let mut seen: Vec<(usize, usize)> = Vec::new();
            let saved = vm.roots.handles.len();
            let res = structured_clone_val(vm, v, &mut seen, 0);
            vm.pop_roots(saved);
            res
        }
        BuiltinId::ObjectGroupBy => builtin_object_group_by(vm, args),
        BuiltinId::ArrayToSpliced => crate::array::builtin_array_to_spliced(vm, this, args),
        BuiltinId::ArrayWith => crate::array::builtin_array_with(vm, this, args),
        BuiltinId::TypedArrayToSorted => {
            crate::typed_array::builtin_typed_array_to_sorted(vm, this, args)
        }
        BuiltinId::TypedArrayToReversed => {
            crate::typed_array::builtin_typed_array_to_reversed(vm, this)
        }
        BuiltinId::TypedArrayWith => crate::typed_array::builtin_typed_array_with(vm, this, args),
        BuiltinId::TypedArraySlice => crate::typed_array::builtin_typed_array_slice(vm, this, args),
        BuiltinId::DataViewCtor
        | BuiltinId::DataViewGetBuffer
        | BuiltinId::DataViewGetByteLength
        | BuiltinId::DataViewGetByteOffset
        | BuiltinId::DataViewGetInt8
        | BuiltinId::DataViewGetUint8
        | BuiltinId::DataViewGetInt16
        | BuiltinId::DataViewGetUint16
        | BuiltinId::DataViewGetInt32
        | BuiltinId::DataViewGetUint32
        | BuiltinId::DataViewGetFloat32
        | BuiltinId::DataViewGetFloat64
        | BuiltinId::DataViewGetBigInt64
        | BuiltinId::DataViewGetBigUint64
        | BuiltinId::DataViewSetInt8
        | BuiltinId::DataViewSetUint8
        | BuiltinId::DataViewSetInt16
        | BuiltinId::DataViewSetUint16
        | BuiltinId::DataViewSetInt32
        | BuiltinId::DataViewSetUint32
        | BuiltinId::DataViewSetFloat32
        | BuiltinId::DataViewSetFloat64
        | BuiltinId::DataViewSetBigInt64
        | BuiltinId::DataViewSetBigUint64 => {
            crate::dataview::dispatch_dataview(vm, id, this, args)
        }
        BuiltinId::Eval => builtin_eval(vm, args),
        _ => {
            let _ = (
                to_int32,
                prototype_of,
                builtin_promise_resolve,
                SYM_ITERATOR,
                symbol_to_prop_key,
                PRIVATE_KEY_PREFIX,
                core::mem::size_of::<ObjectCell>(),
            );
            Ok(Value::UNDEFINED)
        }
    }
}

fn flatten_into(vm: &mut Vm, val: Value, out_root: usize, depth: i32) -> Result<(), Value> {
    if depth > 0 && val.is_object() {
        let ptr = val.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Array) {
            let saved = vm.push_root(val);
            let len = array_len(vm, ptr);
            for i in 0..len {
                let p = vm.root_at(saved).as_ptr().unwrap();
                if !array_has(vm, p, i) {
                    continue;
                }
                let elem = array_get(vm, p, i);
                flatten_into(vm, elem, out_root, depth - 1)?;
            }
            vm.pop_roots(saved);
            return Ok(());
        }
    }
    array_push(vm, vm.root_at(out_root).as_ptr().unwrap(), val)
        .map(|_| ())
        .map_err(|_| vm.make_range_error("Out of memory"))
}

fn percent_encode(s: &str, full_uri: bool) -> String {
    let mut out = String::with_capacity(s.len());
    for b in s.bytes() {
        let unescaped = b.is_ascii_alphanumeric()
            || matches!(b, b'-' | b'_' | b'.' | b'!' | b'~' | b'*' | b'\'' | b'(' | b')')
            || (full_uri && matches!(b, b';' | b',' | b'/' | b'?' | b':' | b'@' | b'&' | b'=' | b'+' | b'$' | b'#'));
        if unescaped {
            out.push(b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

fn percent_decode(s: &str) -> Result<String, String> {
    let bytes = s.as_bytes();
    let mut raw = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%' {
            if i + 2 >= bytes.len() {
                return Err("URI malformed".into());
            }
            let h1 = (bytes[i + 1] as char).to_digit(16).ok_or("URI malformed")?;
            let h2 = (bytes[i + 2] as char).to_digit(16).ok_or("URI malformed")?;
            raw.push(((h1 << 4) | h2) as u8);
            i += 3;
        } else {
            raw.push(bytes[i]);
            i += 1;
        }
    }
    String::from_utf8(raw).map_err(|_| "URI malformed".into())
}

fn builtin_eval(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    if vm.locked_down && !vm.allow_eval {
        return Err(vm.make_type_error("eval() is disabled in capability-lockdown mode"));
    }
    let arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !arg.is_string() {
        return Ok(arg);
    }
    let src = vm.format_value(arg);
    if let Some(mut hook) = vm.eval_compiler.take() {
        let res = hook(vm, &src);
        vm.eval_compiler = Some(hook);
        res
    } else {
        Err(vm.make_type_error("eval() requires linking the optional 'eval' compiler feature"))
    }
}

/// Opt-in `Function(...params, body)` / `new Function(...)` gated on `--allow-eval` + `eval` compiler hook.
pub fn builtin_function_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    if !vm.allow_eval {
        return Err(vm.make_type_error("Function constructor is disabled in capability-safe mode"));
    }
    if vm.eval_compiler.is_none() {
        return Err(vm.make_type_error(
            "Function constructor requires linking the optional 'eval' compiler feature",
        ));
    }
    let saved = vm.roots.handles.len();
    for &a in args {
        vm.push_root(a);
    }
    let tmp_name = "__ibex_fn_ctor__";
    let src = if args.is_empty() {
        format!("globalThis.{tmp_name} = (function anonymous(\n) {{\n\n}});")
    } else {
        let mut params = String::new();
        for i in 0..(args.len() - 1) {
            if i > 0 {
                params.push(',');
            }
            match crate::coerce::to_string_val(vm, vm.root_at(saved + i)) {
                Ok(p) => params.push_str(&p),
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            }
        }
        let body = match crate::coerce::to_string_val(vm, vm.root_at(saved + args.len() - 1)) {
            Ok(b) => b,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        format!("globalThis.{tmp_name} = (function anonymous({params}\n) {{\n{body}\n}});")
    };
    vm.pop_roots(saved);

    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let tmp_atom = vm.roots.atoms.intern(tmp_name);
    let had_prev = crate::object::has_prop_by_atom(vm, g, tmp_atom);
    let prev_val = if had_prev {
        crate::object::get_prop_by_atom(vm, g, tmp_atom)
    } else {
        Value::UNDEFINED
    };
    let r_prev = vm.push_root(prev_val);

    let res = if let Some(mut hook) = vm.eval_compiler.take() {
        let r = hook(vm, &src);
        vm.eval_compiler = Some(hook);
        r
    } else {
        vm.pop_roots(r_prev);
        return Err(vm.make_type_error(
            "Function constructor requires linking the optional 'eval' compiler feature",
        ));
    };

    let g2 = Value::from_object(vm.roots.intrinsics.global_obj);
    let out = match res {
        Ok(v) if crate::proxy::is_callable(vm, v) => Ok(v),
        Ok(_) => Ok(crate::object::get_prop_by_atom(vm, g2, tmp_atom)),
        Err(e) => Err(e),
    };
    let is_ok = out.is_ok();
    let r_out = vm.push_root(match out {
        Ok(v) | Err(v) => v,
    });
    let g3 = Value::from_object(vm.roots.intrinsics.global_obj);
    if had_prev {
        let pv = vm.root_at(r_prev);
        let _ = crate::object::put_own_prop_unchecked(vm, g3.as_ptr().unwrap(), tmp_atom, pv);
    } else {
        crate::object::delete_prop_by_atom(vm, g3, tmp_atom);
    }
    let live_out = vm.root_at(r_out);
    vm.pop_roots(r_prev);
    if is_ok { Ok(live_out) } else { Err(live_out) }
}

/// ECMA-262 `Array.from(items, mapFn?, thisArg?)`: consults `[Symbol.iterator]` first
/// (using guarded fast paths only for unmodified intrinsics) and falls back to array-like `length`.
pub fn builtin_array_from(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let items = args.first().copied().unwrap_or(Value::UNDEFINED);
    if items.is_null() || items.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    let map_fn = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let this_arg = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let has_map = !map_fn.is_undefined();
    if has_map && !crate::proxy::is_callable(vm, map_fn) {
        return Err(vm.make_type_error("Array.from mapFn is not a function"));
    }

    let saved = vm.push_root(items);
    let map_root = vm.push_root(map_fn);
    let this_root = vm.push_root(this_arg);

    let a_iter = vm.roots.atoms.intern(&symbol_to_prop_key(SYM_ITERATOR));
    let iter_fn = match crate::object::get_prop_result(vm, vm.root_at(saved), a_iter, None) {
        Ok(f) => f,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };

    if !iter_fn.is_undefined() && !iter_fn.is_null() {
        let collected =
            match crate::collections::collect_iterable_with_method(vm, vm.root_at(saved), iter_fn) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
        let elem_base = vm.roots.handles.len();
        for &v in &collected {
            vm.push_root(v);
        }
        let arr = alloc_array(vm, collected.len().max(4), ElementsKind::PackedValues).map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("Out of memory")
        })?;
        let arr_root = vm.push_root(Value::from_object(arr));
        for i in 0..collected.len() {
            let mut v = vm.root_at(elem_base + i);
            if has_map {
                v = match vm.call_value(
                    vm.root_at(map_root),
                    vm.root_at(this_root),
                    &[v, Value::from_f64(i as f64)],
                ) {
                    Ok(m) => m,
                    Err(e) => {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
                };
            }
            if array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), v).is_err() {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        }
        let out = vm.root_at(arr_root);
        vm.pop_roots(saved);
        return Ok(out);
    }

    // Array-like fallback when `[Symbol.iterator]` is undefined or null.
    let len_val = match crate::object::get_prop_result(vm, vm.root_at(saved), vm.wk.length, None) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let len_num = match crate::coerce::to_number(vm, len_val) {
        Ok(n) => n,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let len = if len_num.is_nan() || len_num <= 0.0 {
        0usize
    } else {
        len_num.trunc().min(10_000_000.0) as usize
    };
    let arr = alloc_array(vm, len.clamp(4, 64), ElementsKind::PackedValues).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let arr_root = vm.push_root(Value::from_object(arr));
    for k in 0..len {
        let src = vm.root_at(saved);
        let mut kval = if src.is_object() {
            let ptr = src.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            match hdr.kind() {
                Some(CellKind::Array) => array_get(vm, ptr, k),
                Some(CellKind::TypedArray) => crate::object::typed_array_get(vm, ptr, k),
                _ => {
                    let atom = vm.roots.atoms.intern(&k.to_string());
                    match crate::object::get_prop_result(vm, src, atom, None) {
                        Ok(v) => v,
                        Err(e) => {
                            vm.pop_roots(saved);
                            return Err(e);
                        }
                    }
                }
            }
        } else if src.is_string() {
            let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), src.as_ptr().unwrap()) };
            if let Some(u) = s.encode_utf16().nth(k) {
                let ch = String::from_utf16_lossy(&[u]);
                match vm.alloc_str(&ch) {
                    Ok(p) => Value::from_string(p),
                    Err(_) => {
                        vm.pop_roots(saved);
                        return Err(vm.make_range_error("Out of memory"));
                    }
                }
            } else {
                Value::UNDEFINED
            }
        } else {
            Value::UNDEFINED
        };
        if has_map {
            kval = match vm.call_value(
                vm.root_at(map_root),
                vm.root_at(this_root),
                &[kval, Value::from_f64(k as f64)],
            ) {
                Ok(m) => m,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
        }
        if array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), kval).is_err() {
            vm.pop_roots(saved);
            return Err(vm.make_range_error("Out of memory"));
        }
    }
    let out = vm.root_at(arr_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// ES2024 `Object.groupBy(items, callbackFn)` -> null-prototype object grouping items by key.
fn builtin_object_group_by(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let items_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
    let cb = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    if !crate::proxy::is_callable(vm, cb) {
        return Err(vm.make_type_error("Object.groupBy callback is not a function"));
    }
    let saved = vm.push_root(cb);
    let collected = collect_iterable(vm, items_arg).inspect_err(|_| vm.pop_roots(saved))?;
    let elem_base = vm.roots.handles.len();
    for &v in &collected {
        vm.push_root(v);
    }
    let out_obj = alloc_object_with_proto(vm, HeapPtr32::NULL, 8).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_out = vm.push_root(Value::from_object(out_obj));
    for i in 0..collected.len() {
        let item = vm.root_at(elem_base + i);
        let cb_live = vm.root_at(saved);
        let key_val = vm
            .call_value(cb_live, Value::UNDEFINED, &[item, Value::from_f64(i as f64)])
            .inspect_err(|_| vm.pop_roots(saved))?;
        let atom = if key_val.is_symbol() {
            prop_key_to_atom(vm, key_val)
        } else {
            let ks = crate::coerce::to_string_val(vm, key_val)
                .inspect_err(|_| vm.pop_roots(saved))?;
            vm.roots.atoms.intern(&ks)
        };
        let out_ptr = vm.root_at(r_out).as_ptr().unwrap();
        let shape_id = unsafe { (*(vm.heap.ptr_to_raw(out_ptr) as *const ObjectCell)).header.extra };
        let group_arr = if let Some(desc) = vm.shapes.lookup(shape_id, atom) {
            crate::object::read_own_slot(vm, out_ptr, desc.slot)
        } else {
            let new_arr = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let v_arr = Value::from_object(new_arr);
            let r_arr = vm.push_root(v_arr);
            let out_live = vm.root_at(r_out).as_ptr().unwrap();
            crate::object::put_own_prop_unchecked(vm, out_live, atom, v_arr).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let res_arr = vm.root_at(r_arr);
            vm.pop_roots(r_arr);
            res_arr
        };
        let item_live = vm.root_at(elem_base + i);
        array_push(vm, group_arr.as_ptr().unwrap(), item_live).map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("Out of memory")
        })?;
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}

/// Deep structural clone supporting primitives, ArrayBuffer, TypedArrays, DataView, Date, RegExp,
/// Array, plain Objects, and circular references.
fn structured_clone_val(
    vm: &mut Vm,
    val: Value,
    seen: &mut Vec<(usize, usize)>,
    depth: usize,
) -> Result<Value, Value> {
    if depth > 256 {
        return Err(vm.make_range_error("structuredClone: maximum nesting depth exceeded"));
    }
    if val.is_symbol() {
        return Err(vm.make_type_error("Symbol cannot be cloned"));
    }
    if !val.is_object() {
        return Ok(val);
    }
    if crate::proxy::is_callable(vm, val) {
        return Err(vm.make_type_error("Function cannot be cloned"));
    }
    let ptr = val.as_ptr().unwrap();
    for &(src_r, dst_r) in seen.iter() {
        if vm.root_at(src_r).as_ptr() == Some(ptr) {
            return Ok(vm.root_at(dst_r));
        }
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayBufferCell) };
            if ab.data_ptr.is_null() {
                return Err(vm.make_type_error("Cannot clone detached ArrayBuffer"));
            }
            let len = ab.header.extra as usize;
            let bytes = unsafe { core::slice::from_raw_parts(ab.data_ptr, len) }.to_vec();
            let new_ab = crate::typed_array::alloc_array_buffer(vm, len)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            if len > 0 {
                let dst = unsafe {
                    (*(vm.heap.ptr_to_raw(new_ab) as *const ibex_heap::ArrayBufferCell)).data_ptr
                };
                unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, len) };
            }
            Ok(Value::from_object(new_ab))
        }
        Some(CellKind::TypedArray) => {
            let Some(kind) = crate::typed_array::typed_array_kind_from_u16(hdr.aux()) else {
                return Err(vm.make_type_error("Cannot clone TypedArray"));
            };
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::TypedArrayCell) };
            if crate::typed_array::is_typed_array_detached(vm, ta) {
                return Err(vm.make_type_error("Cannot clone detached TypedArray"));
            }
            let elem_len = ta.header.extra as usize;
            let byte_len = ta.byte_len as usize;
            let bytes = unsafe { core::slice::from_raw_parts(ta.data_ptr, byte_len) }.to_vec();
            let new_ta = crate::typed_array::alloc_typed_array(vm, kind, elem_len)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            if byte_len > 0 {
                let dst = unsafe {
                    (*(vm.heap.ptr_to_raw(new_ta) as *const ibex_heap::TypedArrayCell)).data_ptr
                };
                unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, byte_len) };
            }
            Ok(Value::from_object(new_ta))
        }
        Some(CellKind::RegExp) => {
            let re = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell) };
            let pat = unsafe { heap_string_to_rust(vm.heap.cage_base(), re.source) };
            let fl = crate::regexp::flags_to_string(re.flags);
            crate::regexp_js::alloc_regexp(vm, &pat, &fl)
        }
        Some(CellKind::Array) => {
            let r_src = vm.push_root(val);
            let len = array_len(vm, ptr);
            let out = alloc_array(vm, len.max(4), ElementsKind::HoleyValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            array_set_length(vm, out, len as u32);
            let r_dst = vm.push_root(Value::from_object(out));
            seen.push((r_src, r_dst));
            for i in 0..len {
                let sp = vm.root_at(r_src).as_ptr().unwrap();
                if array_has(vm, sp, i) {
                    let v = array_get(vm, sp, i);
                    let cloned = structured_clone_val(vm, v, seen, depth + 1)?;
                    crate::array::array_set(vm, vm.root_at(r_dst).as_ptr().unwrap(), i, cloned)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                }
            }
            Ok(vm.root_at(r_dst))
        }
        Some(CellKind::Object) => {
            if let Some((ab_ptr, off, len)) = crate::dataview::try_dataview_parts(vm, val) {
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ibex_heap::ArrayBufferCell) };
                if ab.data_ptr.is_null() {
                    return Err(vm.make_type_error("Cannot clone detached DataView"));
                }
                let bytes = unsafe { core::slice::from_raw_parts(ab.data_ptr.add(off), len) }.to_vec();
                let new_ab = crate::typed_array::alloc_array_buffer(vm, len)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                if len > 0 {
                    let dst = unsafe {
                        (*(vm.heap.ptr_to_raw(new_ab) as *const ibex_heap::ArrayBufferCell)).data_ptr
                    };
                    unsafe { core::ptr::copy_nonoverlapping(bytes.as_ptr(), dst, len) };
                }
                let dv = crate::dataview::alloc_dataview(vm, new_ab, 0, len)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                return Ok(Value::from_object(dv));
            }
            let proto = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).proto };
            if proto == vm.roots.intrinsics.date_proto {
                let ms = crate::date::dispatch_date_and_locale(vm, BuiltinId::DateGetTime, val, &[])?;
                return crate::date::dispatch_date_and_locale(vm, BuiltinId::DateCtor, Value::UNDEFINED, &[ms]);
            }
            let r_src = vm.push_root(val);
            let op = vm.roots.intrinsics.object_proto;
            let dst = alloc_object_with_proto(vm, op, 8)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r_dst = vm.push_root(Value::from_object(dst));
            seen.push((r_src, r_dst));
            let shape_id = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
            let keys: Vec<(u32, crate::shape::PropDesc)> = crate::descriptor::order_own_prop_keys(
                &vm.roots.atoms,
                vm.shapes.own_keys_in_order(shape_id),
            )
            .into_iter()
            .filter(|&(a, d)| {
                (d.attrs & crate::shape::PROP_ENUMERABLE) != 0
                    && !crate::collections::is_hidden_prop_key(vm.roots.atoms.get_str(a))
            })
            .collect();
            for (atom, desc) in keys {
                let sv = vm.root_at(r_src);
                let v = crate::descriptor::read_own_prop_value(vm, sv, sv.as_ptr().unwrap(), desc)?;
                let cloned = structured_clone_val(vm, v, seen, depth + 1)?;
                crate::object::put_own_prop_unchecked(
                    vm,
                    vm.root_at(r_dst).as_ptr().unwrap(),
                    atom,
                    cloned,
                )
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            Ok(vm.root_at(r_dst))
        }
        _ => Err(vm.make_type_error("Value cannot be cloned")),
    }
}
