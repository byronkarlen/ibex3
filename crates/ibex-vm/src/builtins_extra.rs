//! Extended ES2024 standard library builtins (`Object.*`, `Array.prototype.*`,
//! `String.prototype.*`, `Function.prototype.bind`, `Date`, `Math.*`, URI codecs,
//! `structuredClone`, `BoundCallback` dispatch, and optional `feature = "eval"`).
//!
//! @ref LLP 0003#1-gc-cell-extensions-ibex-heap--ibex-vm — ES2024 builtins
//! @ref LLP 0003#4-link-by-use-capability-scoped-eval-feature--eval — optional eval

use crate::builtins::BuiltinId;
use crate::collections::{
    PRIVATE_KEY_PREFIX, SYM_ITERATOR, collect_iterable, make_iterator_obj,
    prop_key_to_atom, same_value, step_iterator, symbol_to_prop_key,
};
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_has, array_len,
    array_push, array_set_length, get_prop_by_atom, get_prop_result, prototype_of,
    set_prototype_of, to_int32, value_to_number,
};
use crate::promise::{
    PROMISE_REJECTED, builtin_promise_resolve, invoke_comb_step, resolve_promise, settle_promise,
};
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
    let _ = this;
    // @ref LLP 0007.018#25-async-promise-resolver-fast-path-promise_es2024rs-promisers-builtinsrs-dispatch_fast_w16c — zero-clone fast dispatch for PromiseResolve/PromiseReject
    match vm.roots.bound_callbacks.get(cb_id as usize) {
        Some(&BoundCallback::PromiseResolve { promise, settled_id }) => {
            let p_hdr = unsafe { *(vm.heap.ptr_to_raw(promise) as *const ibex_heap::CellHeader) };
            if vm.roots.promise_settled[settled_id as usize] || p_hdr.aux() != crate::promise::PROMISE_PENDING {
                return Ok(Value::UNDEFINED);
            }
            vm.roots.promise_settled[settled_id as usize] = true;
            unsafe { (*(vm.heap.ptr_to_raw(promise) as *mut ibex_heap::CellHeader)).meta |= 0x2000; }
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            resolve_promise(vm, promise, val).map_err(|_| vm.make_range_error("Out of memory"))?;
            return Ok(Value::UNDEFINED);
        }
        Some(&BoundCallback::PromiseReject { promise, settled_id }) => {
            let p_hdr = unsafe { *(vm.heap.ptr_to_raw(promise) as *const ibex_heap::CellHeader) };
            if vm.roots.promise_settled[settled_id as usize] || p_hdr.aux() != crate::promise::PROMISE_PENDING {
                return Ok(Value::UNDEFINED);
            }
            vm.roots.promise_settled[settled_id as usize] = true;
            unsafe { (*(vm.heap.ptr_to_raw(promise) as *mut ibex_heap::CellHeader)).meta |= 0x2000; }
            let reason = args.first().copied().unwrap_or(Value::UNDEFINED);
            settle_promise(vm, promise, PROMISE_REJECTED, reason)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            return Ok(Value::UNDEFINED);
        }
        Some(BoundCallback::BoundFn { target, this_arg, preset_args }) => {
            let (target, this_arg, total) = (*target, *this_arg, preset_args.len() + args.len());
            if total <= 8 {
                let mut buf = [Value::UNDEFINED; 8];
                buf[..preset_args.len()].copy_from_slice(preset_args);
                buf[preset_args.len()..total].copy_from_slice(args);
                return vm.call_value(target, this_arg, &buf[..total]);
            }
            let mut full_args = Vec::with_capacity(total);
            full_args.extend_from_slice(preset_args);
            full_args.extend_from_slice(args);
            return vm.call_value(target, this_arg, &full_args);
        }
        _ => {}
    }
    let cb = vm
        .roots
        .bound_callbacks
        .get(cb_id as usize)
        .cloned()
        .ok_or_else(|| vm.make_type_error("Invalid internal callback"))?;
    match cb {
        BoundCallback::PromiseFinally { on_finally, is_reject } => {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let saved = vm.push_root(val);
            let _ = vm.call_value(on_finally, Value::UNDEFINED, &[])?;
            let orig = vm.root_at(saved);
            vm.pop_roots(saved);
            if is_reject { Err(orig) } else { Ok(orig) }
        }
        BoundCallback::PromiseCombStep {
            kind, is_reject, index, out_promise, results_arr, counter_id, settled_id,
        } => {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            invoke_comb_step(vm, kind, is_reject, index, out_promise, results_arr, counter_id, settled_id, val)
        }
        BoundCallback::PromiseResolve { .. }
        | BoundCallback::PromiseReject { .. }
        | BoundCallback::BoundFn { .. } => unreachable!(),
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
            if obj.is_null() || obj.is_undefined() {
                return Err(vm.make_type_error("Object.setPrototypeOf called on null or undefined"));
            }
            if !proto.is_null() && !proto.is_object() {
                return Err(vm.make_type_error("Object prototype may only be an Object or null"));
            }
            if !obj.is_object() {
                return Ok(obj);
            }
            if crate::proxy::is_proxy(vm, obj) {
                if !crate::proxy::proxy_set_proto(vm, obj.as_ptr().unwrap(), proto)? {
                    return Err(vm.make_type_error("Proxy 'setPrototypeOf' trap returned falsish"));
                }
                return Ok(obj);
            }
            let new_proto = if proto.is_null() {
                HeapPtr32::NULL
            } else {
                proto.as_ptr().unwrap()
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
            if obj.is_null() || obj.is_undefined() {
                return Err(vm.make_type_error("Cannot convert undefined or null to object"));
            }
            if crate::proxy::is_proxy(vm, obj) {
                let keys = crate::proxy::proxy_own_keys(vm, obj.as_ptr().unwrap())?;
                let saved = vm.push_root(keys);
                let out = alloc_array(vm, 4, ElementsKind::PackedValues)
                    .map_err(|_| { vm.pop_roots(saved); vm.make_range_error("Out of memory") })?;
                let ar = vm.push_root(Value::from_object(out));
                let klen = array_len(vm, vm.root_at(saved).as_ptr().unwrap());
                for i in 0..klen {
                    let k = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i);
                    if k.is_string() {
                        array_push(vm, vm.root_at(ar).as_ptr().unwrap(), k)
                            .map_err(|_| { vm.pop_roots(saved); vm.make_range_error("Out of memory") })?;
                    }
                }
                let res = vm.root_at(ar);
                vm.pop_roots(saved);
                return Ok(res);
            }
            let saved = vm.push_root(obj);
            let names = crate::descriptor::collect_own_property_names(vm, obj);
            let arr = alloc_array(vm, names.len(), ElementsKind::PackedValues).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let ar = vm.push_root(Value::from_object(arr));
            for name in names {
                let sp = name.to_str_cell(vm).map_err(|_| {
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
            if obj.is_null() || obj.is_undefined() {
                return Err(vm.make_type_error("Cannot convert undefined or null to object"));
            }
            if crate::proxy::is_proxy(vm, obj) {
                let keys = crate::proxy::proxy_own_keys(vm, obj.as_ptr().unwrap())?;
                let saved = vm.push_root(keys);
                let out = alloc_array(vm, 4, ElementsKind::PackedValues)
                    .map_err(|_| { vm.pop_roots(saved); vm.make_range_error("Out of memory") })?;
                let ar = vm.push_root(Value::from_object(out));
                let klen = array_len(vm, vm.root_at(saved).as_ptr().unwrap());
                for i in 0..klen {
                    let k = array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i);
                    if k.is_symbol() {
                        array_push(vm, vm.root_at(ar).as_ptr().unwrap(), k)
                            .map_err(|_| { vm.pop_roots(saved); vm.make_range_error("Out of memory") })?;
                    }
                }
                let res = vm.root_at(ar);
                vm.pop_roots(saved);
                return Ok(res);
            }
            let saved = vm.push_root(obj);
            let arr = alloc_array(vm, 4, ElementsKind::PackedValues).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let ar = vm.push_root(Value::from_object(arr));
            let obj_live = vm.root_at(saved);
            if obj_live.is_object() {
                let ptr = obj_live.as_ptr().unwrap();
                let props_ptr = crate::object_es2024::aux_props_of(vm, ptr);
                if !props_ptr.is_null() {
                    let ps = unsafe { (*(vm.heap.ptr_to_raw(props_ptr) as *const ibex_heap::ObjectCell)).header.extra };
                    let props = vm.shapes.own_keys_in_order(ps);
                    for (atom, _) in props {
                        if let Some(sym) = vm.roots.atoms.symbol_for_atom(atom) {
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
            crate::object_es2024::builtin_object_from_entries(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )
        }
        BuiltinId::ObjectSeal => crate::object_es2024::set_integrity_level(
            vm,
            args.first().copied().unwrap_or(Value::UNDEFINED),
            false,
        ),
        BuiltinId::ObjectIsSealed => Ok(Value::from_bool(
            crate::object_es2024::test_integrity_level(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
                false,
            )?,
        )),
        BuiltinId::ObjectPreventExtensions => crate::object_es2024::builtin_prevent_extensions_es2024(
            vm,
            args.first().copied().unwrap_or(Value::UNDEFINED),
        ),
        BuiltinId::ObjectIsExtensible => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            if obj.is_object() {
                if crate::proxy::is_proxy(vm, obj) {
                    return Ok(Value::from_bool(crate::proxy::proxy_is_extensible(
                        vm,
                        obj.as_ptr().unwrap(),
                    )?));
                }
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
            // ES2024 §20.2.3.2: compute bound .length and .name
            let len_key_s = vm.alloc_ascii(b"length").map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let has_own_len =
                crate::descriptor::has_own_property(vm, vm.root_at(saved), Value::from_string(len_key_s));
            let bound_len: f64 = if has_own_len {
                let lv = get_prop_result(vm, vm.root_at(saved), vm.wk.length, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                if let Some(n) = lv.as_f64() {
                    if n.is_infinite() && n > 0.0 {
                        f64::INFINITY
                    } else if n.is_infinite() && n < 0.0 {
                        0.0
                    } else {
                        let i = if n.is_nan() { 0.0 } else { n.trunc() };
                        (i - preset_len as f64).max(0.0)
                    }
                } else {
                    0.0
                }
            } else {
                0.0
            };
            let name_v = get_prop_result(vm, vm.root_at(saved), vm.wk.name, None)
                .inspect_err(|_| vm.pop_roots(saved))?;
            let bound_name = if name_v.is_string() {
                let ns = unsafe { heap_string_to_rust(&vm.heap, name_v.as_ptr().unwrap()) };
                format!("bound {ns}")
            } else {
                "bound ".to_owned()
            };
            let f = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, &bound_name, u32::MAX)
                .map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            let r_f = vm.push_root(Value::from_object(f));
            let live_preset: Vec<Value> = (0..preset_len).map(|i| vm.root_at(pbase + i)).collect();
            vm.attach_bound_callback(
                vm.root_at(r_f).as_ptr().unwrap(),
                BoundCallback::BoundFn {
                    target: vm.root_at(saved),
                    this_arg: vm.root_at(saved + 1),
                    preset_args: live_preset,
                },
            );
            let fp = vm.root_at(r_f).as_ptr().unwrap();
            let _ = crate::es2024_wave::def_attrs_oom(
                vm,
                fp,
                "length",
                Value::from_f64(bound_len),
                false,
                false,
                true,
            );
            let out = vm.root_at(r_f);
            vm.pop_roots(saved);
            Ok(out)
        }
        // Array extensions
        BuiltinId::ArrayOf => crate::es2024_wave2::builtin_array_of(vm, this, args),
        BuiltinId::ArrayUnshift => crate::array_generic::builtin_array_unshift(vm, this, args),
        BuiltinId::ArraySplice => crate::array_generic::builtin_array_splice(vm, this, args),
        BuiltinId::ArrayFlat => crate::es2024_wave2::builtin_array_flat(vm, this, args),
        BuiltinId::ArrayFlatMap => crate::es2024_wave2::builtin_array_flat_map(vm, this, args),
        BuiltinId::ArrayFindIndex => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::FindIndex,
            this,
            args,
        ),
        BuiltinId::ArrayFindLast => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::FindLast,
            this,
            args,
        ),
        BuiltinId::ArrayFindLastIndex => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::FindLastIndex,
            this,
            args,
        ),
        BuiltinId::ArrayAt => crate::array_generic::builtin_array_at(vm, this, args),
        BuiltinId::ArrayToReversed => crate::array_generic::builtin_array_to_reversed(vm, this),
        BuiltinId::ArrayToSorted => crate::array_generic::builtin_array_to_sorted(vm, this, args),
        BuiltinId::ArrayReduceRight => {
            crate::array_generic::builtin_array_reduce(vm, true, this, args)
        }
        BuiltinId::ArrayValues => {
            let obj = crate::es2024_ops::to_object(vm, this)?;
            make_iterator_obj(vm, IterKind::ArrayValues, obj).map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::ArrayKeys => {
            let obj = crate::es2024_ops::to_object(vm, this)?;
            make_iterator_obj(vm, IterKind::ArrayKeys, obj).map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::ArrayEntries => {
            let obj = crate::es2024_ops::to_object(vm, this)?;
            make_iterator_obj(vm, IterKind::ArrayEntries, obj).map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::ArrayCopyWithin => crate::array::builtin_array_copy_within(vm, this, args),
        // String extensions
        BuiltinId::StringLastIndexOf => {
            crate::string_es2024::builtin_string_last_index_of(vm, this, args)
        }
        BuiltinId::StringPadStart => crate::string_es2024::builtin_string_pad(vm, true, this, args),
        BuiltinId::StringPadEnd => crate::string_es2024::builtin_string_pad(vm, false, this, args),
        BuiltinId::StringTrimStart => {
            crate::string_es2024::builtin_string_trim_end_or_start(vm, true, this)
        }
        BuiltinId::StringTrimEnd => {
            crate::string_es2024::builtin_string_trim_end_or_start(vm, false, this)
        }
        BuiltinId::StringAt => crate::string_es2024::builtin_string_at(vm, this, args),
        BuiltinId::StringReplaceAll => {
            crate::string_es2024::builtin_string_replace_all(vm, this, args)
        }
        BuiltinId::StringConcat => crate::string_es2024::builtin_string_concat(vm, this, args),
        BuiltinId::StringCodePointAt => {
            crate::string_es2024::builtin_string_code_point_at(vm, this, args)
        }
        BuiltinId::StringFromCodePoint => {
            crate::string_es2024::builtin_string_from_code_point(vm, args)
        }
        BuiltinId::StringIterator => crate::string_es2024::builtin_string_iterator(vm, this),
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
            let mut scope = vm.root_scope();
            let h_args = scope.root_slice(args);
            let len = scope.slice_len(h_args);
            let mut vals = Vec::with_capacity(len);
            for i in 0..len {
                let a = scope.slice_get(h_args, i);
                vals.push(crate::coerce::to_number(scope.vm(), a)?);
            }
            let mut has_inf = false;
            let mut has_nan = false;
            let mut max_abs = 0.0f64;
            for &x in &vals {
                if x.is_infinite() {
                    has_inf = true;
                } else if x.is_nan() {
                    has_nan = true;
                } else {
                    let ax = x.abs();
                    if ax > max_abs {
                        max_abs = ax;
                    }
                }
            }
            if has_inf {
                return Ok(Value::from_f64(f64::INFINITY));
            }
            if has_nan {
                return Ok(Value::from_f64(f64::NAN));
            }
            if max_abs == 0.0 {
                return Ok(Value::from_f64(0.0));
            }
            let mut sum = 0.0f64;
            for x in vals {
                let r = x / max_abs;
                sum += r * r;
            }
            Ok(Value::from_f64(max_abs * sum.sqrt()))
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
        BuiltinId::EncodeURIComponent | BuiltinId::EncodeURI => {
            let units = crate::string_es2024::value_to_utf16_units(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )?;
            let full_uri = id == BuiltinId::EncodeURI;
            let enc = percent_encode_utf16(&units, full_uri).map_err(|e| make_uri_error(vm, &e))?;
            let p = vm.alloc_str(&enc).map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::DecodeURIComponent | BuiltinId::DecodeURI => {
            let units = crate::string_es2024::value_to_utf16_units(
                vm,
                args.first().copied().unwrap_or(Value::UNDEFINED),
            )?;
            let preserve_reserved = id == BuiltinId::DecodeURI;
            let dec =
                percent_decode_utf16(&units, preserve_reserved).map_err(|e| make_uri_error(vm, &e))?;
            let p = crate::string_es2024::alloc_utf16_units(vm, &dec)?;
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
        BuiltinId::BigInt64ArrayCtor => {
            crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::BigInt64, args)
        }
        BuiltinId::BigUint64ArrayCtor => {
            crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::BigUint64, args)
        }
        BuiltinId::SymbolToPrimitiveFn => {
            if this.is_symbol() {
                return Ok(this);
            }
            if let Some(prim) = crate::es2024_ops::unbox_primitive(vm, this)
                && prim.is_symbol()
            {
                return Ok(prim);
            }
            Err(vm.make_type_error("Symbol.prototype[Symbol.toPrimitive] requires a Symbol"))
        }
        BuiltinId::TypedArrayToStringTag => {
            if !this.is_object() {
                return Ok(Value::UNDEFINED);
            }
            let ptr = this.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() != Some(CellKind::TypedArray) {
                return Ok(Value::UNDEFINED);
            }
            let name = match hdr.aux() {
                0 => "Uint8Array",
                1 => "Int8Array",
                2 => "Uint8ClampedArray",
                3 => "Int16Array",
                4 => "Uint16Array",
                5 => "Int32Array",
                6 => "Uint32Array",
                7 => "Float32Array",
                8 => "Float64Array",
                9 => "BigInt64Array",
                10 => "BigUint64Array",
                _ => return Ok(Value::UNDEFINED),
            };
            let s = vm.alloc_ascii(name.as_bytes()).map_err(|_| vm.make_range_error("OOM"))?;
            Ok(Value::from_string(s))
        }
        BuiltinId::RegExpFlagsGetter => {
            if !this.is_object() {
                return Err(vm.make_type_error("RegExp.prototype.flags requires an object"));
            }
            if crate::regexp_js::is_regexp(vm, this) && crate::object_fast::is_regexp_proto_clean(vm) {
                let c = unsafe { &*(vm.heap.ptr_to_raw(this.as_ptr().unwrap()) as *const ibex_heap::RegExpCell) };
                if c.proto == vm.roots.intrinsics.regexp_proto && c.props.is_null() {
                    let fs = crate::regexp::flags_to_string(c.flags);
                    let s = vm.alloc_ascii(fs.as_bytes()).map_err(|_| vm.make_range_error("OOM"))?;
                    return Ok(Value::from_string(s));
                }
            }
            let saved = vm.push_root(this);
            let mut out = String::new();
            for (prop, ch) in [
                ("hasIndices", 'd'),
                ("global", 'g'),
                ("ignoreCase", 'i'),
                ("multiline", 'm'),
                ("dotAll", 's'),
                ("unicode", 'u'),
                ("unicodeSets", 'v'),
                ("sticky", 'y'),
            ] {
                let a = vm.roots.atoms.intern(prop);
                let v = get_prop_result(vm, vm.root_at(saved), a, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                if unsafe { value_to_bool(vm.heap.cage_base(), v) } {
                    out.push(ch);
                }
            }
            vm.pop_roots(saved);
            let s = vm.alloc_ascii(out.as_bytes()).map_err(|_| vm.make_range_error("OOM"))?;
            Ok(Value::from_string(s))
        }
        BuiltinId::RegExpSymbolMatch => {
            let s_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            crate::regexp_es2024::builtin_regexp_symbol_match(vm, this, s_arg)
        }
        BuiltinId::RegExpSymbolMatchAll => {
            let s_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            crate::regexp_es2024::builtin_regexp_symbol_match_all(vm, this, s_arg)
        }
        BuiltinId::RegExpSymbolReplace => {
            let s_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let repl = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            crate::regexp_es2024::builtin_regexp_symbol_replace(vm, this, s_arg, repl)
        }
        BuiltinId::RegExpSymbolSearch => {
            let s_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            crate::regexp_es2024::builtin_regexp_symbol_search(vm, this, s_arg)
        }
        BuiltinId::RegExpSymbolSplit => {
            let s_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let lim = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            crate::regexp_es2024::builtin_regexp_symbol_split(vm, this, s_arg, lim)
        }
        BuiltinId::RegExpStringIterNext => {
            crate::regexp_es2024::builtin_regexp_string_iter_next(vm, this)
        }
        BuiltinId::PromiseCapExecutor => {
            crate::promise_es2024::builtin_promise_cap_executor(vm, this, args)
        }
        BuiltinId::PromiseFinallyHandler => {
            crate::promise_es2024::builtin_promise_finally_handler(vm, args)
        }
        BuiltinId::PromiseCombCallback => {
            crate::promise_es2024::builtin_promise_comb_callback(vm, this, args)
        }
        BuiltinId::TypedArrayToLocaleString => {
            crate::typed_array_es2024::builtin_typed_array_to_locale_string(vm, this, args)
        }
        BuiltinId::ReturnThisSpecies => Ok(this),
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
        BuiltinId::ObjectProtoIsPrototypeOf
        | BuiltinId::ObjectProtoToLocaleString
        | BuiltinId::MathAcosh
        | BuiltinId::MathAsinh
        | BuiltinId::MathAtanh
        | BuiltinId::MathCosh
        | BuiltinId::MathExpm1
        | BuiltinId::MathFround
        | BuiltinId::MathLog1p
        | BuiltinId::MathSinh
        | BuiltinId::MathTanh
        | BuiltinId::NumberToExponential
        | BuiltinId::NumberToPrecision
        | BuiltinId::BigIntAsIntN
        | BuiltinId::BigIntAsUintN
        | BuiltinId::BigIntValueOf
        | BuiltinId::BigIntToLocaleString
        | BuiltinId::ReflectDefineProperty
        | BuiltinId::ReflectGetOwnPropertyDescriptor
        | BuiltinId::ReflectIsExtensible
        | BuiltinId::ReflectPreventExtensions
        | BuiltinId::ReflectSetPrototypeOf
        | BuiltinId::StringRaw
        | BuiltinId::StringIsWellFormed
        | BuiltinId::StringToWellFormed
        | BuiltinId::MapGroupBy
        | BuiltinId::AggregateErrorCtor
        | BuiltinId::SymbolValueOf
        | BuiltinId::SymbolDescriptionGetter
        | BuiltinId::ArrayBufferByteLengthGetter
        | BuiltinId::MapSizeGetter
        | BuiltinId::SetSizeGetter
        | BuiltinId::RegExpSourceGetter
        | BuiltinId::RegExpGlobalGetter
        | BuiltinId::RegExpIgnoreCaseGetter
        | BuiltinId::RegExpMultilineGetter
        | BuiltinId::RegExpDotAllGetter
        | BuiltinId::RegExpStickyGetter
        | BuiltinId::RegExpUnicodeGetter
        | BuiltinId::RegExpHasIndicesGetter
        | BuiltinId::DateToPrimitive
        | BuiltinId::FunctionHasInstance
        | BuiltinId::AsyncIteratorReturnThis
        | BuiltinId::GeneratorProtoMethod
        | BuiltinId::AsyncGeneratorProtoMethod
        | BuiltinId::ToPropertyKey
        | BuiltinId::BigIntStep
        | BuiltinId::ForInKeys => {
            crate::es2024_wave::dispatch_wave(vm, id, this, args)
        }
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


#[path = "builtins_extra_ops.rs"]
mod builtins_extra_ops;
use builtins_extra_ops::{
    builtin_eval, builtin_object_group_by, make_uri_error, percent_decode_utf16,
    percent_encode_utf16, structured_clone_val,
};
pub use builtins_extra_ops::{builtin_array_from, builtin_function_ctor};
