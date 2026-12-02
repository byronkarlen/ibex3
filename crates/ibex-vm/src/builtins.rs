//! Builtin standard library intrinsics and capability-safe `globalThis` bootstrap.
//!
//! @ref LLP 0001#3-core-vm-architecture — Phase 1 builtins
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — capability-free globalThis & HostCap

use crate::json::{json_parse, json_stringify};
use crate::object::{
    alloc_array, alloc_array_buffer, alloc_native_fn, alloc_object_with_proto,
    array_get, array_len, array_pop, array_push, array_set, array_set_length, freeze_object,
    get_prop_by_atom, is_object_frozen, prototype_of, read_own_slot, to_int32, value_to_number,
};
use crate::string::{heap_string_to_rust, js_f64_to_string, js_str_to_f64, value_to_bool};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind, ObjectCell, OutOfMemory, TypedArrayKind};
use ibex_value::{HeapPtr32, HostCap, Value};

pub use crate::builtin_ids::BuiltinId;

pub fn call_builtin(
    vm: &mut Vm,
    id: BuiltinId,
    this_val: Value,
    args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let arg1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);

    match id {
        BuiltinId::Noop => Ok(Value::UNDEFINED),
        BuiltinId::Print => {
            let mut out = String::new();
            for (i, &a) in args.iter().enumerate() {
                if i > 0 {
                    out.push(' ');
                }
                out.push_str(&vm.format_value(a));
            }
            if let Some(ref mut sink) = vm.print_sink {
                sink(&out);
            } else {
                println!("{out}");
            }
            Ok(Value::UNDEFINED)
        }
        BuiltinId::NowMs | BuiltinId::DateNow => {
            let ms = vm.start_instant.elapsed().as_secs_f64() * 1000.0;
            Ok(Value::from_f64(ms))
        }
        BuiltinId::ParseInt => {
            let s = vm.format_value(arg0);
            let radix = if arg1.is_undefined() {
                10
            } else {
                to_int32(value_to_number(vm, arg1)) as u32
            };
            let trimmed = s.trim();
            if !(2..=36).contains(&radix) {
                return Ok(Value::NAN);
            }
            let (neg, rest) = if let Some(r) = trimmed.strip_prefix('-') {
                (true, r)
            } else if let Some(r) = trimmed.strip_prefix('+') {
                (false, r)
            } else {
                (false, trimmed)
            };
            let digits: String = rest
                .chars()
                .take_while(|c| c.is_digit(radix))
                .collect();
            if digits.is_empty() {
                return Ok(Value::NAN);
            }
            let val = i64::from_str_radix(&digits, radix).unwrap_or(0) as f64;
            Ok(Value::from_f64(if neg { -val } else { val }))
        }
        BuiltinId::ParseFloat => {
            let s = vm.format_value(arg0);
            Ok(Value::from_f64(js_str_to_f64(&s)))
        }
        BuiltinId::GlobalIsNaN => Ok(Value::from_bool(value_to_number(vm, arg0).is_nan())),
        BuiltinId::GlobalIsFinite => Ok(Value::from_bool(value_to_number(vm, arg0).is_finite())),
        BuiltinId::InvokeHostCap => {
            let cap = HostCap(bound_cap);
            let Some(mut handler) = vm.host_cap_handler.take() else {
                return Err(vm.make_type_error("no host capability handler registered"));
            };
            let res = handler(vm, cap, args);
            vm.host_cap_handler = Some(handler);
            res
        }

        // Object builtins
        BuiltinId::ObjectCtor => {
            if arg0.is_object() {
                return Ok(arg0);
            }
            let obj = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 4)
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::from_object(obj))
        }
        BuiltinId::ObjectKeys | BuiltinId::ObjectValues | BuiltinId::ObjectEntries => {
            let arr = alloc_array(vm, 4, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("out of memory"))?;
            let saved = vm.push_root(Value::from_object(arr));
            if arg0.is_object() {
                let ptr = arg0.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Object) {
                    let keys = vm.shapes.own_keys_in_order(hdr.extra);
                    vm.push_root(arg0);
                    for (atom, desc) in keys {
                        if (desc.attrs & crate::shape::PROP_ENUMERABLE) == 0
                            || crate::collections::is_hidden_prop_key(vm.roots.atoms.get_str(atom))
                        {
                            continue;
                        }
                        let obj_live = vm.root_at(saved + 1).as_ptr().unwrap();
                        let val = read_own_slot(vm, obj_live, desc.slot);
                        let item = match id {
                            BuiltinId::ObjectKeys => {
                                let name = vm.roots.atoms.get_str(atom).to_owned();
                                let sp = vm.alloc_str(&name).map_err(|_| vm.make_range_error("oom"))?;
                                Value::from_string(sp)
                            }
                            BuiltinId::ObjectValues => val,
                            _ => {
                                let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                                    .map_err(|_| vm.make_range_error("oom"))?;
                                let ps = vm.push_root(Value::from_object(pair));
                                vm.push_root(val);
                                let name = vm.roots.atoms.get_str(atom).to_owned();
                                let sp = vm.alloc_str(&name).map_err(|_| vm.make_range_error("oom"))?;
                                let p_live = vm.root_at(ps).as_ptr().unwrap();
                                let v_live = vm.root_at(ps + 1);
                                let _ = array_push(vm, p_live, Value::from_string(sp));
                                let p_live = vm.root_at(ps).as_ptr().unwrap();
                                let _ = array_push(vm, p_live, v_live);
                                let out_pair = vm.root_at(ps);
                                vm.pop_roots(ps);
                                out_pair
                            }
                        };
                        let arr_live = vm.root_at(saved).as_ptr().unwrap();
                        let _ = array_push(vm, arr_live, item);
                    }
                }
            }
            let res = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ObjectAssign => {
            if !arg0.is_object() {
                return Err(vm.make_type_error("Object.assign target must be an object"));
            }
            let saved = vm.push_root(arg0);
            for &src in &args[1..] {
                if !src.is_object() {
                    continue;
                }
                let src_idx = vm.push_root(src);
                let sp = src.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(sp) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Object) {
                    let keys = vm.shapes.own_keys_in_order(hdr.extra);
                    for (atom, desc) in keys {
                        if (desc.attrs & crate::shape::PROP_ENUMERABLE) == 0
                            || crate::collections::is_hidden_prop_key(vm.roots.atoms.get_str(atom))
                        {
                            continue;
                        }
                        let src_live = vm.root_at(src_idx).as_ptr().unwrap();
                        let v = read_own_slot(vm, src_live, desc.slot);
                        let tgt_live = vm.root_at(saved);
                        crate::object::put_prop_with_ic(vm, tgt_live, atom, v, None)?;
                    }
                }
                vm.pop_roots(src_idx);
            }
            let res = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ObjectCreate => {
            let proto = if arg0.is_object() {
                arg0.as_ptr().unwrap()
            } else {
                HeapPtr32::NULL
            };
            let obj = alloc_object_with_proto(vm, proto, 4)
                .map_err(|_| vm.make_range_error("out of memory"))?;
            Ok(Value::from_object(obj))
        }
        BuiltinId::ObjectFreeze => {
            if arg0.is_object() {
                freeze_object(vm, arg0.as_ptr().unwrap());
            }
            Ok(arg0)
        }
        BuiltinId::ObjectIsFrozen => {
            if arg0.is_object() {
                Ok(Value::from_bool(is_object_frozen(vm, arg0.as_ptr().unwrap())))
            } else {
                Ok(Value::TRUE)
            }
        }
        BuiltinId::ObjectGetProto => {
            let p = prototype_of(vm, arg0);
            Ok(if p.is_null() { Value::NULL } else { Value::from_object(p) })
        }
        BuiltinId::ObjectHasOwn => {
            let key = vm.format_value(arg1);
            let atom = vm.roots.atoms.intern(&key);
            if arg0.is_object() {
                let ptr = arg0.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Object) {
                    return Ok(Value::from_bool(vm.shapes.lookup(hdr.extra, atom).is_some()));
                }
            }
            Ok(Value::FALSE)
        }
        BuiltinId::ObjectProtoHasOwn => {
            let key = vm.format_value(arg0);
            let atom = vm.roots.atoms.intern(&key);
            if this_val.is_object() {
                let ptr = this_val.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Object) {
                    return Ok(Value::from_bool(vm.shapes.lookup(hdr.extra, atom).is_some()));
                }
            }
            Ok(Value::FALSE)
        }
        BuiltinId::ObjectProtoToString => {
            let tag = if this_val.is_undefined() {
                "[object Undefined]"
            } else if this_val.is_null() {
                "[object Null]"
            } else if this_val.is_number() {
                "[object Number]"
            } else if this_val.is_string() {
                "[object String]"
            } else if this_val.is_bool() {
                "[object Boolean]"
            } else if this_val.is_object() {
                let hdr = unsafe { *(vm.heap.ptr_to_raw(this_val.as_ptr().unwrap()) as *const CellHeader) };
                match hdr.kind() {
                    Some(CellKind::Array) => "[object Array]",
                    Some(CellKind::Closure | CellKind::NativeFn) => "[object Function]",
                    _ => "[object Object]",
                }
            } else {
                "[object Object]"
            };
            let s = vm.alloc_str(tag).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(s))
        }

        // Array builtins
        BuiltinId::ArrayCtor => {
            if args.len() == 1 && arg0.is_number() {
                let n = arg0.as_f64_unchecked();
                if n >= 0.0 && (n as u32 as f64) == n {
                    let arr = alloc_array(vm, n as usize, ElementsKind::HoleyValues)
                        .map_err(|_| vm.make_range_error("oom"))?;
                    array_set_length(vm, arr, n as u32);
                    return Ok(Value::from_object(arr));
                }
                return Err(vm.make_range_error("Invalid array length"));
            }
            let saved = vm.roots.handles.len();
            for &v in args {
                vm.push_root(v);
            }
            let arr = alloc_array(vm, args.len(), ElementsKind::PackedDouble).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("oom")
            })?;
            let arr_slot = vm.push_root(Value::from_object(arr));
            for i in 0..args.len() {
                let a = vm.root_at(arr_slot).as_ptr().unwrap();
                let v = vm.root_at(saved + i);
                if array_push(vm, a, v).is_err() {
                    vm.pop_roots(saved);
                    return Err(vm.make_range_error("oom"));
                }
            }
            let res = vm.root_at(arr_slot);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ArrayIsArray => {
            let is_arr = arg0.is_object()
                && unsafe { *(vm.heap.ptr_to_raw(arg0.as_ptr().unwrap()) as *const CellHeader) }
                    .kind()
                    == Some(CellKind::Array);
            Ok(Value::from_bool(is_arr))
        }
        BuiltinId::ArrayFrom => {
            let saved = vm.push_root(arg0);
            let arr = alloc_array(vm, 4, ElementsKind::PackedDouble).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("oom")
            })?;
            let arr_slot = vm.push_root(Value::from_object(arr));
            let src = vm.root_at(saved);
            if src.is_object() {
                let ptr = src.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Array) {
                    let len = array_len(vm, ptr);
                    for i in 0..len {
                        let src_live = vm.root_at(saved).as_ptr().unwrap();
                        let v = array_get(vm, src_live, i);
                        let a_live = vm.root_at(arr_slot).as_ptr().unwrap();
                        let _ = array_push(vm, a_live, v);
                    }
                }
            }
            let res = vm.root_at(arr_slot);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ArrayPush => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("Array.prototype.push called on non-object"));
            }
            let saved = vm.push_root(this_val);
            let mut new_len = array_len(vm, this_val.as_ptr().unwrap());
            for &v in args {
                let a = vm.root_at(saved).as_ptr().unwrap();
                new_len = array_push(vm, a, v).map_err(|_| vm.make_range_error("oom"))?;
            }
            vm.pop_roots(saved);
            Ok(Value::from_f64(new_len as f64))
        }
        BuiltinId::ArrayPop => {
            if !this_val.is_object() {
                return Ok(Value::UNDEFINED);
            }
            Ok(array_pop(vm, this_val.as_ptr().unwrap()))
        }
        BuiltinId::ArrayShift => {
            if !this_val.is_object() {
                return Ok(Value::UNDEFINED);
            }
            let ptr = this_val.as_ptr().unwrap();
            let len = array_len(vm, ptr);
            if len == 0 {
                return Ok(Value::UNDEFINED);
            }
            let first = array_get(vm, ptr, 0);
            let saved = vm.push_root(this_val);
            vm.push_root(first);
            for i in 1..len {
                let p = vm.root_at(saved).as_ptr().unwrap();
                let v = array_get(vm, p, i);
                let _ = array_set(vm, p, i - 1, v);
            }
            let p = vm.root_at(saved).as_ptr().unwrap();
            array_set_length(vm, p, (len - 1) as u32);
            let res = vm.root_at(saved + 1);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ArraySlice => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("slice on non-object"));
            }
            let ptr = this_val.as_ptr().unwrap();
            let len = array_len(vm, ptr) as i64;
            let start = if arg0.is_undefined() {
                0
            } else {
                let s = to_int32(value_to_number(vm, arg0)) as i64;
                if s < 0 { (len + s).max(0) } else { s.min(len) }
            };
            let end = if arg1.is_undefined() {
                len
            } else {
                let e = to_int32(value_to_number(vm, arg1)) as i64;
                if e < 0 { (len + e).max(0) } else { e.min(len) }
            };
            let count = (end - start).max(0) as usize;
            let saved = vm.push_root(this_val);
            let out = alloc_array(vm, count, ElementsKind::PackedDouble)
                .map_err(|_| vm.make_range_error("oom"))?;
            vm.push_root(Value::from_object(out));
            for i in 0..count {
                let src = vm.root_at(saved).as_ptr().unwrap();
                let v = array_get(vm, src, (start as usize) + i);
                let dst = vm.root_at(saved + 1).as_ptr().unwrap();
                let _ = array_push(vm, dst, v);
            }
            let res = vm.root_at(saved + 1);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ArrayJoin => {
            let sep = if arg0.is_undefined() {
                ",".to_owned()
            } else {
                vm.format_value(arg0)
            };
            if !this_val.is_object() {
                let s = vm.alloc_str("").map_err(|_| vm.make_range_error("oom"))?;
                return Ok(Value::from_string(s));
            }
            let ptr = this_val.as_ptr().unwrap();
            let len = array_len(vm, ptr);
            let mut out = String::new();
            for i in 0..len {
                if i > 0 {
                    out.push_str(&sep);
                }
                let v = array_get(vm, ptr, i);
                if !v.is_undefined() && !v.is_null() {
                    out.push_str(&vm.format_value(v));
                }
            }
            let sp = vm.alloc_str(&out).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::ArrayIndexOf | BuiltinId::ArrayIncludes => {
            if !this_val.is_object() {
                return Ok(if id == BuiltinId::ArrayIncludes {
                    Value::FALSE
                } else {
                    Value::from_f64(-1.0)
                });
            }
            let ptr = this_val.as_ptr().unwrap();
            let len = array_len(vm, ptr);
            for i in 0..len {
                let v = array_get(vm, ptr, i);
                let eq = if id == BuiltinId::ArrayIncludes && arg0.is_number() && v.is_number() {
                    let a = arg0.as_f64_unchecked();
                    let b = v.as_f64_unchecked();
                    a == b || (a.is_nan() && b.is_nan())
                } else {
                    crate::object::js_strict_eq(vm, v, arg0)
                };
                if eq {
                    return Ok(if id == BuiltinId::ArrayIncludes {
                        Value::TRUE
                    } else {
                        Value::from_f64(i as f64)
                    });
                }
            }
            Ok(if id == BuiltinId::ArrayIncludes {
                Value::FALSE
            } else {
                Value::from_f64(-1.0)
            })
        }
        BuiltinId::ArrayMap
        | BuiltinId::ArrayFilter
        | BuiltinId::ArrayForEach
        | BuiltinId::ArraySome
        | BuiltinId::ArrayEvery
        | BuiltinId::ArrayFind => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("array method on non-object"));
            }
            let saved = vm.push_root(this_val);
            vm.push_root(arg0); // callback
            let len = array_len(vm, this_val.as_ptr().unwrap());
            let out_idx = if matches!(id, BuiltinId::ArrayMap | BuiltinId::ArrayFilter) {
                let out = alloc_array(vm, len, ElementsKind::PackedDouble)
                    .map_err(|_| vm.make_range_error("oom"))?;
                Some(vm.push_root(Value::from_object(out)))
            } else {
                None
            };
            for i in 0..len {
                let arr_live = vm.root_at(saved);
                let cb_live = vm.root_at(saved + 1);
                let elem = array_get(vm, arr_live.as_ptr().unwrap(), i);
                let elem_root = vm.push_root(elem);
                let cb_res = vm.call_value(cb_live, Value::UNDEFINED, &[elem, Value::from_f64(i as f64), arr_live]);
                let elem_live = vm.root_at(elem_root);
                vm.pop_roots(elem_root);
                let r = match cb_res {
                    Ok(v) => v,
                    Err(e) => {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
                };
                let truthy = unsafe { value_to_bool(vm.heap.cage_base(), r) };
                match id {
                    BuiltinId::ArrayMap => {
                        let o = vm.root_at(out_idx.unwrap()).as_ptr().unwrap();
                        let _ = array_push(vm, o, r);
                    }
                    BuiltinId::ArrayFilter if truthy => {
                        let o = vm.root_at(out_idx.unwrap()).as_ptr().unwrap();
                        let _ = array_push(vm, o, elem_live);
                    }
                    BuiltinId::ArraySome if truthy => {
                        vm.pop_roots(saved);
                        return Ok(Value::TRUE);
                    }
                    BuiltinId::ArrayEvery if !truthy => {
                        vm.pop_roots(saved);
                        return Ok(Value::FALSE);
                    }
                    BuiltinId::ArrayFind if truthy => {
                        vm.pop_roots(saved);
                        return Ok(elem_live);
                    }
                    _ => {}
                }
            }
            let res = match id {
                BuiltinId::ArrayMap | BuiltinId::ArrayFilter => vm.root_at(out_idx.unwrap()),
                BuiltinId::ArraySome => Value::FALSE,
                BuiltinId::ArrayEvery => Value::TRUE,
                _ => Value::UNDEFINED,
            };
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ArrayReduce => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("reduce on non-object"));
            }
            let len = array_len(vm, this_val.as_ptr().unwrap());
            let saved = vm.push_root(this_val);
            vm.push_root(arg0); // cb
            let (mut start_i, init_acc) = if args.len() >= 2 {
                (0, arg1)
            } else if len > 0 {
                (1, array_get(vm, this_val.as_ptr().unwrap(), 0))
            } else {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Reduce of empty array with no initial value"));
            };
            let acc_idx = vm.push_root(init_acc);
            while start_i < len {
                let arr_live = vm.root_at(saved);
                let cb_live = vm.root_at(saved + 1);
                let acc_live = vm.root_at(acc_idx);
                let elem = array_get(vm, arr_live.as_ptr().unwrap(), start_i);
                let r = match vm.call_value(
                    cb_live,
                    Value::UNDEFINED,
                    &[acc_live, elem, Value::from_f64(start_i as f64), arr_live],
                ) {
                    Ok(v) => v,
                    Err(e) => {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
                };
                vm.set_root(acc_idx, r);
                start_i += 1;
            }
            let res = vm.root_at(acc_idx);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ArrayConcat => {
            let saved = vm.push_root(this_val);
            let out = alloc_array(vm, 8, ElementsKind::PackedDouble)
                .map_err(|_| vm.make_range_error("oom"))?;
            let out_idx = vm.push_root(Value::from_object(out));
            let mut items = Vec::with_capacity(1 + args.len());
            items.push(this_val);
            items.extend_from_slice(args);
            for item in items {
                let item_idx = vm.push_root(item);
                let is_arr = item.is_object()
                    && unsafe { *(vm.heap.ptr_to_raw(item.as_ptr().unwrap()) as *const CellHeader) }
                        .kind()
                        == Some(CellKind::Array);
                if is_arr {
                    let len = array_len(vm, item.as_ptr().unwrap());
                    for i in 0..len {
                        let src = vm.root_at(item_idx).as_ptr().unwrap();
                        let v = array_get(vm, src, i);
                        let o = vm.root_at(out_idx).as_ptr().unwrap();
                        let _ = array_push(vm, o, v);
                    }
                } else {
                    let v = vm.root_at(item_idx);
                    let o = vm.root_at(out_idx).as_ptr().unwrap();
                    let _ = array_push(vm, o, v);
                }
                vm.pop_roots(item_idx);
            }
            let res = vm.root_at(out_idx);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::ArrayReverse => {
            if this_val.is_object() {
                let ptr = this_val.as_ptr().unwrap();
                let len = array_len(vm, ptr);
                let saved = vm.push_root(this_val);
                for i in 0..(len / 2) {
                    let p = vm.root_at(saved).as_ptr().unwrap();
                    let a = array_get(vm, p, i);
                    let b = array_get(vm, p, len - 1 - i);
                    let r_a = vm.push_root(a);
                    let _ = array_set(vm, p, i, b);
                    let p2 = vm.root_at(saved).as_ptr().unwrap();
                    let a_live = vm.root_at(r_a);
                    let _ = array_set(vm, p2, len - 1 - i, a_live);
                    vm.pop_roots(r_a);
                }
                let res = vm.root_at(saved);
                vm.pop_roots(saved);
                return Ok(res);
            }
            Ok(this_val)
        }
        BuiltinId::ArrayFill => {
            if this_val.is_object() {
                let ptr = this_val.as_ptr().unwrap();
                let len = array_len(vm, ptr);
                let saved = vm.push_root(this_val);
                vm.push_root(arg0);
                for i in 0..len {
                    let p = vm.root_at(saved).as_ptr().unwrap();
                    let v = vm.root_at(saved + 1);
                    let _ = array_set(vm, p, i, v);
                }
                let res = vm.root_at(saved);
                vm.pop_roots(saved);
                return Ok(res);
            }
            Ok(this_val)
        }
        BuiltinId::ArraySort => {
            if this_val.is_object() {
                let ptr = this_val.as_ptr().unwrap();
                let len = array_len(vm, ptr);
                let mut vals: Vec<Value> = (0..len).map(|i| array_get(vm, ptr, i)).collect();
                if arg0.is_undefined() {
                    let mut keyed: Vec<(String, Value)> =
                        vals.into_iter().map(|v| (vm.format_value(v), v)).collect();
                    keyed.sort_by(|a, b| a.0.cmp(&b.0));
                    vals = keyed.into_iter().map(|(_, v)| v).collect();
                } else {
                    // Insertion sort using JS comparator callback (safe with re-entrant calls!)
                    let saved = vm.push_root(this_val);
                    vm.push_root(arg0);
                    let mut arr_roots = Vec::with_capacity(len);
                    for v in &vals {
                        arr_roots.push(vm.push_root(*v));
                    }
                    for i in 1..len {
                        let mut j = i;
                        while j > 0 {
                            let a = vm.root_at(arr_roots[j - 1]);
                            let b = vm.root_at(arr_roots[j]);
                            let cb = vm.root_at(saved + 1);
                            let cmp = vm.call_value(cb, Value::UNDEFINED, &[a, b])?;
                            if value_to_number(vm, cmp) > 0.0 {
                                let a2 = vm.root_at(arr_roots[j - 1]);
                                let b2 = vm.root_at(arr_roots[j]);
                                vm.set_root(arr_roots[j - 1], b2);
                                vm.set_root(arr_roots[j], a2);
                                j -= 1;
                            } else {
                                break;
                            }
                        }
                    }
                    for (i, &root_idx) in arr_roots.iter().enumerate().take(len) {
                        let p = vm.root_at(saved).as_ptr().unwrap();
                        let v = vm.root_at(root_idx);
                        let _ = array_set(vm, p, i, v);
                    }
                    let res = vm.root_at(saved);
                    vm.pop_roots(saved);
                    return Ok(res);
                }
                let saved = vm.push_root(this_val);
                for (i, v) in vals.into_iter().enumerate() {
                    let p = vm.root_at(saved).as_ptr().unwrap();
                    let _ = array_set(vm, p, i, v);
                }
                let res = vm.root_at(saved);
                vm.pop_roots(saved);
                return Ok(res);
            }
            Ok(this_val)
        }

        // String builtins
        BuiltinId::StringCtor => {
            let s = if args.is_empty() {
                String::new()
            } else {
                vm.format_value(arg0)
            };
            let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::StringFromCharCode => {
            let units: Vec<u16> = args
                .iter()
                .map(|&a| to_int32(value_to_number(vm, a)) as u16)
                .collect();
            let s = String::from_utf16_lossy(&units);
            let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::StringSlice | BuiltinId::StringSubstring => {
            let s = vm.format_value(this_val);
            let units: Vec<u16> = s.encode_utf16().collect();
            let len = units.len() as i64;
            let (mut a, b) = if id == BuiltinId::StringSlice {
                let s0 = if arg0.is_undefined() {
                    0
                } else {
                    let v = to_int32(value_to_number(vm, arg0)) as i64;
                    if v < 0 { (len + v).max(0) } else { v.min(len) }
                };
                let e0 = if arg1.is_undefined() {
                    len
                } else {
                    let v = to_int32(value_to_number(vm, arg1)) as i64;
                    if v < 0 { (len + v).max(0) } else { v.min(len) }
                };
                (s0, e0)
            } else {
                let s0 = if arg0.is_undefined() {
                    0
                } else {
                    (to_int32(value_to_number(vm, arg0)) as i64).clamp(0, len)
                };
                let e0 = if arg1.is_undefined() {
                    len
                } else {
                    (to_int32(value_to_number(vm, arg1)) as i64).clamp(0, len)
                };
                if s0 > e0 { (e0, s0) } else { (s0, e0) }
            };
            if a > b {
                a = b;
            }
            let sub = String::from_utf16_lossy(&units[a as usize..b as usize]);
            let sp = vm.alloc_str(&sub).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::StringIndexOf => {
            let from = if arg1.is_undefined() {
                0usize
            } else {
                let n = value_to_number(vm, arg1);
                if n.is_nan() || n <= 0.0 {
                    0
                } else if n >= usize::MAX as f64 {
                    usize::MAX
                } else {
                    n as usize
                }
            };
            if this_val.is_string() && arg0.is_string() {
                let idx = unsafe {
                    crate::string::heap_string_index_of(
                        vm.heap.cage_base(),
                        this_val.as_ptr().unwrap(),
                        arg0.as_ptr().unwrap(),
                        from,
                    )
                };
                return Ok(Value::from_f64(idx.map(|i| i as f64).unwrap_or(-1.0)));
            }
            let s = vm.format_value(this_val);
            let needle = vm.format_value(arg0);
            if crate::simd::is_ascii_simd(s.as_bytes())
                && crate::simd::is_ascii_simd(needle.as_bytes())
            {
                let idx = crate::string::find_bytes_index_of(s.as_bytes(), needle.as_bytes(), from);
                return Ok(Value::from_f64(idx.map(|i| i as f64).unwrap_or(-1.0)));
            }
            let su: Vec<u16> = s.encode_utf16().collect();
            let nu: Vec<u16> = needle.encode_utf16().collect();
            let idx = crate::string::find_u16_index_of(&su, &nu, from);
            Ok(Value::from_f64(idx.map(|i| i as f64).unwrap_or(-1.0)))
        }
        BuiltinId::StringIncludes => {
            let from = if arg1.is_undefined() {
                0usize
            } else {
                let n = value_to_number(vm, arg1);
                if n.is_nan() || n <= 0.0 {
                    0
                } else if n >= usize::MAX as f64 {
                    usize::MAX
                } else {
                    n as usize
                }
            };
            if this_val.is_string() && arg0.is_string() {
                let hit = unsafe {
                    crate::string::heap_string_index_of(
                        vm.heap.cage_base(),
                        this_val.as_ptr().unwrap(),
                        arg0.as_ptr().unwrap(),
                        from,
                    )
                }
                .is_some();
                return Ok(Value::from_bool(hit));
            }
            let s = vm.format_value(this_val);
            let needle = vm.format_value(arg0);
            if crate::simd::is_ascii_simd(s.as_bytes())
                && crate::simd::is_ascii_simd(needle.as_bytes())
            {
                return Ok(Value::from_bool(
                    crate::string::find_bytes_index_of(s.as_bytes(), needle.as_bytes(), from)
                        .is_some(),
                ));
            }
            let su: Vec<u16> = s.encode_utf16().collect();
            let nu: Vec<u16> = needle.encode_utf16().collect();
            Ok(Value::from_bool(
                crate::string::find_u16_index_of(&su, &nu, from).is_some(),
            ))
        }
        BuiltinId::StringStartsWith => {
            let s = vm.format_value(this_val);
            let needle = vm.format_value(arg0);
            Ok(Value::from_bool(s.starts_with(&needle)))
        }
        BuiltinId::StringEndsWith => {
            let s = vm.format_value(this_val);
            let needle = vm.format_value(arg0);
            Ok(Value::from_bool(s.ends_with(&needle)))
        }
        BuiltinId::StringSplit => {
            if crate::regexp_js::is_regexp(vm, arg0) {
                return crate::regexp_js::string_split_regexp(vm, this_val, arg0, arg1);
            }
            let s = vm.format_value(this_val);
            let sep = vm.format_value(arg0);
            let parts: Vec<&str> = if arg0.is_undefined() {
                vec![s.as_str()]
            } else if sep.is_empty() {
                s.split("").filter(|p| !p.is_empty()).collect()
            } else {
                s.split(&sep).collect()
            };
            let arr = alloc_array(vm, parts.len(), ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("oom"))?;
            let saved = vm.push_root(Value::from_object(arr));
            for part in parts {
                let sp = vm.alloc_str(part).map_err(|_| vm.make_range_error("oom"))?;
                let a = vm.root_at(saved).as_ptr().unwrap();
                let _ = array_push(vm, a, Value::from_string(sp));
            }
            let res = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(res)
        }
        BuiltinId::StringTrim => {
            let s = vm.format_value(this_val);
            let sp = vm.alloc_str(s.trim()).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::StringToLower => {
            let s = vm.format_value(this_val).to_lowercase();
            let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::StringToUpper => {
            let s = vm.format_value(this_val).to_uppercase();
            let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::StringCharAt => {
            let s = vm.format_value(this_val);
            let idx = to_int32(value_to_number(vm, arg0));
            let ch = if idx >= 0 {
                s.encode_utf16()
                    .nth(idx as usize)
                    .map(|u| String::from_utf16_lossy(&[u]))
                    .unwrap_or_default()
            } else {
                String::new()
            };
            let sp = vm.alloc_str(&ch).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::StringCharCodeAt => {
            let s = vm.format_value(this_val);
            let idx = to_int32(value_to_number(vm, arg0));
            if idx < 0 {
                return Ok(Value::NAN);
            }
            match s.encode_utf16().nth(idx as usize) {
                Some(u) => Ok(Value::from_f64(u as f64)),
                None => Ok(Value::NAN),
            }
        }
        BuiltinId::StringRepeat => {
            let s = vm.format_value(this_val);
            let count = to_int32(value_to_number(vm, arg0));
            if count < 0 {
                return Err(vm.make_range_error("Invalid count value"));
            }
            let repeated = s.repeat(count as usize);
            let sp = vm.alloc_str(&repeated).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::StringReplace => {
            if crate::regexp_js::is_regexp(vm, arg0) {
                return crate::regexp_js::string_replace_regexp(vm, this_val, arg0, arg1, false);
            }
            let s = vm.format_value(this_val);
            let from = vm.format_value(arg0);
            let to = vm.format_value(arg1);
            let res = s.replacen(&from, &to, 1);
            let sp = vm.alloc_str(&res).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }

        // Number & Boolean
        BuiltinId::NumberCtor => {
            let n = if args.is_empty() {
                0.0
            } else {
                value_to_number(vm, arg0)
            };
            Ok(Value::from_f64(n))
        }
        BuiltinId::NumberIsNaN => Ok(Value::from_bool(arg0.as_f64().is_some_and(|n| n.is_nan()))),
        BuiltinId::NumberIsFinite => {
            Ok(Value::from_bool(arg0.as_f64().is_some_and(|n| n.is_finite())))
        }
        BuiltinId::NumberIsInteger => Ok(Value::from_bool(
            arg0.as_f64().is_some_and(|n| n.is_finite() && n.trunc() == n),
        )),
        BuiltinId::NumberToFixed => {
            let n = value_to_number(vm, this_val);
            let d = if arg0.is_undefined() {
                0usize
            } else {
                to_int32(value_to_number(vm, arg0)).clamp(0, 20) as usize
            };
            let s = format!("{n:.d$}");
            let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::NumberToString => {
            let n = value_to_number(vm, this_val);
            let s = js_f64_to_string(n);
            let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::BooleanCtor => {
            let b = unsafe { value_to_bool(vm.heap.cage_base(), arg0) };
            Ok(Value::from_bool(b))
        }

        // Math
        BuiltinId::MathAbs => Ok(Value::from_f64(value_to_number(vm, arg0).abs())),
        BuiltinId::MathFloor => Ok(Value::from_f64(value_to_number(vm, arg0).floor())),
        BuiltinId::MathCeil => Ok(Value::from_f64(value_to_number(vm, arg0).ceil())),
        BuiltinId::MathRound => Ok(Value::from_f64((value_to_number(vm, arg0) + 0.5).floor())),
        BuiltinId::MathTrunc => Ok(Value::from_f64(value_to_number(vm, arg0).trunc())),
        BuiltinId::MathSqrt => Ok(Value::from_f64(value_to_number(vm, arg0).sqrt())),
        BuiltinId::MathPow => {
            Ok(Value::from_f64(value_to_number(vm, arg0).powf(value_to_number(vm, arg1))))
        }
        BuiltinId::MathSin => Ok(Value::from_f64(value_to_number(vm, arg0).sin())),
        BuiltinId::MathCos => Ok(Value::from_f64(value_to_number(vm, arg0).cos())),
        BuiltinId::MathLog => Ok(Value::from_f64(value_to_number(vm, arg0).ln())),
        BuiltinId::MathExp => Ok(Value::from_f64(value_to_number(vm, arg0).exp())),
        BuiltinId::MathImul => {
            let a = to_int32(value_to_number(vm, arg0));
            let b = to_int32(value_to_number(vm, arg1));
            Ok(Value::from_i32(a.wrapping_mul(b)))
        }
        BuiltinId::MathClz32 => {
            let a = to_int32(value_to_number(vm, arg0)) as u32;
            Ok(Value::from_f64(a.leading_zeros() as f64))
        }
        BuiltinId::MathRandom => {
            // xorshift64*
            let mut x = vm.rng_state;
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            vm.rng_state = x;
            let r = ((x.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 11) as f64) * (1.0 / 9007199254740992.0);
            Ok(Value::from_f64(r))
        }
        BuiltinId::MathMin => {
            let mut m = f64::INFINITY;
            for &a in args {
                let n = value_to_number(vm, a);
                if n.is_nan() {
                    return Ok(Value::NAN);
                }
                if n < m {
                    m = n;
                }
            }
            Ok(Value::from_f64(m))
        }
        BuiltinId::MathMax => {
            let mut m = f64::NEG_INFINITY;
            for &a in args {
                let n = value_to_number(vm, a);
                if n.is_nan() {
                    return Ok(Value::NAN);
                }
                if n > m {
                    m = n;
                }
            }
            Ok(Value::from_f64(m))
        }

        // JSON
        BuiltinId::JsonParse => {
            if arg0.is_string() {
                let ptr = arg0.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::StringExternal)
                    && (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) == 0
                {
                    // Pinned external 1-byte string: root arg0 and parse zero-copy!
                    let saved = vm.push_root(arg0);
                    let (data_ptr, byte_len) = unsafe {
                        let s = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::StringExternalCell);
                        (s.data_ptr, s.byte_len as usize)
                    };
                    let bytes = unsafe { core::slice::from_raw_parts(data_ptr, byte_len) };
                    let res = crate::json::json_parse_bytes(vm, bytes);
                    vm.pop_roots(saved);
                    return res;
                }
                let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), ptr) };
                return json_parse(vm, &s);
            }
            let s = vm.format_value(arg0);
            json_parse(vm, &s)
        }
        BuiltinId::JsonStringify => json_stringify(vm, arg0),

        // Errors
        BuiltinId::ErrorCtor
        | BuiltinId::TypeErrorCtor
        | BuiltinId::RangeErrorCtor
        | BuiltinId::ReferenceErrorCtor
        | BuiltinId::SyntaxErrorCtor => {
            let (proto, name) = match id {
                BuiltinId::TypeErrorCtor => (vm.roots.intrinsics.type_error_proto, "TypeError"),
                BuiltinId::RangeErrorCtor => (vm.roots.intrinsics.range_error_proto, "RangeError"),
                BuiltinId::ReferenceErrorCtor => {
                    (vm.roots.intrinsics.reference_error_proto, "ReferenceError")
                }
                BuiltinId::SyntaxErrorCtor => (vm.roots.intrinsics.syntax_error_proto, "SyntaxError"),
                _ => (vm.roots.intrinsics.error_proto, "Error"),
            };
            let msg = if arg0.is_undefined() {
                String::new()
            } else {
                vm.format_value(arg0)
            };
            Ok(vm.make_error_with_proto(proto, name, &msg))
        }

        // Function
        BuiltinId::FunctionCtor => {
            // Capability security: runtime Function() constructor is disabled unless eval feature is enabled!
            Err(vm.make_type_error("Function constructor is disabled in capability-safe mode"))
        }
        BuiltinId::FunctionCall => {
            let rest = if args.len() > 1 { &args[1..] } else { &[] };
            vm.call_value(this_val, arg0, rest)
        }
        BuiltinId::FunctionApply => {
            let mut call_args = Vec::new();
            if arg1.is_object() {
                let ptr = arg1.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Array) {
                    let len = array_len(vm, ptr);
                    for i in 0..len {
                        call_args.push(array_get(vm, ptr, i));
                    }
                }
            }
            vm.call_value(this_val, arg0, &call_args)
        }

        // ArrayBuffer & TypedArrays
        BuiltinId::ArrayBufferCtor => {
            let len = to_int32(value_to_number(vm, arg0)).max(0) as usize;
            let ab = alloc_array_buffer(vm, len).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_object(ab))
        }
        BuiltinId::Uint8ArrayCtor | BuiltinId::Int32ArrayCtor | BuiltinId::Float64ArrayCtor => {
            let kind = match id {
                BuiltinId::Int32ArrayCtor => TypedArrayKind::Int32,
                BuiltinId::Float64ArrayCtor => TypedArrayKind::Float64,
                _ => TypedArrayKind::Uint8,
            };
            crate::builtins_extra::alloc_ta_from_arg(vm, kind, args)
        }
        BuiltinId::TypedArrayFill => {
            if this_val.is_object() {
                let ptr = this_val.as_ptr().unwrap();
                let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::TypedArrayCell) };
                let len = ta.header.extra as usize;
                let v = to_int32(value_to_number(vm, arg0)) as u8;
                if ta.header.aux() == (TypedArrayKind::Uint8 as u16) {
                    unsafe { core::ptr::write_bytes(ta.data_ptr, v, len) };
                } else {
                    for i in 0..len {
                        crate::object::typed_array_set(vm, ptr, i, arg0);
                    }
                }
            }
            Ok(this_val)
        }
        BuiltinId::TypedArraySubarray => Ok(this_val),
        BuiltinId::TypedArraySet => {
            if this_val.is_object() && arg0.is_object() {
                let dst = this_val.as_ptr().unwrap();
                let src = arg0.as_ptr().unwrap();
                let offset = if arg1.is_undefined() {
                    0usize
                } else {
                    to_int32(value_to_number(vm, arg1)).max(0) as usize
                };
                let src_hdr = unsafe { *(vm.heap.ptr_to_raw(src) as *const CellHeader) };
                if src_hdr.kind() == Some(CellKind::TypedArray) {
                    let s = unsafe { &*(vm.heap.ptr_to_raw(src) as *const ibex_heap::TypedArrayCell) };
                    let d = unsafe { &*(vm.heap.ptr_to_raw(dst) as *const ibex_heap::TypedArrayCell) };
                    if s.header.aux() == d.header.aux() && s.header.aux() == (TypedArrayKind::Uint8 as u16) {
                        let n = (s.header.extra as usize).min((d.header.extra as usize).saturating_sub(offset));
                        unsafe { core::ptr::copy(s.data_ptr, d.data_ptr.add(offset), n) };
                    }
                }
            }
            Ok(Value::UNDEFINED)
        }
        BuiltinId::BoundCallback => {
            if let Some(res) = crate::promise::try_invoke_promise_finally_cb(vm, bound_cap, args) {
                res
            } else {
                crate::builtins_extra::invoke_bound_callback(vm, bound_cap, this_val, args)
            }
        }
        BuiltinId::RegExpCtor => crate::regexp_js::builtin_regexp_ctor(vm, args),
        BuiltinId::RegExpExec => crate::regexp_js::builtin_regexp_exec(vm, this_val, args),
        BuiltinId::RegExpTest => crate::regexp_js::builtin_regexp_test(vm, this_val, args),
        BuiltinId::RegExpToString => crate::regexp_js::builtin_regexp_to_string(vm, this_val),
        BuiltinId::StringMatch => crate::regexp_js::string_match_regexp(vm, this_val, arg0),
        BuiltinId::StringMatchAll => {
            if bound_cap == 1 {
                crate::regexp_js::regexp_match_all_iter_next(vm, this_val)
            } else {
                crate::regexp_js::string_match_all_regexp(vm, this_val, arg0)
            }
        }
        BuiltinId::StringSearch => crate::regexp_js::string_search_regexp(vm, this_val, arg0),
        BuiltinId::BigIntCtor => crate::bigint::builtin_bigint_ctor(vm, args),
        BuiltinId::BigIntToString => {
            if !this_val.is_bigint() {
                return Err(vm.make_type_error("BigInt.prototype.toString requires a BigInt"));
            }
            let radix = if arg0.is_undefined() {
                10
            } else {
                to_int32(value_to_number(vm, arg0)) as u32
            };
            if !(2..=36).contains(&radix) {
                return Err(vm.make_range_error("toString() radix must be between 2 and 36"));
            }
            let s = crate::bigint::bigint_to_string(vm, this_val.as_ptr().unwrap(), radix);
            let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::PromiseCtor => crate::promise::builtin_promise_ctor(vm, args),
        BuiltinId::PromiseResolve => {
            if bound_cap == 1 {
                crate::promise::invoke_resolve_thenable_job(vm, this_val, args)
            } else {
                crate::promise::builtin_promise_resolve(vm, args)
            }
        }
        BuiltinId::PromiseReject => crate::promise::builtin_promise_reject(vm, args),
        BuiltinId::PromiseAll => crate::promise::builtin_promise_combinator(vm, 0, args),
        BuiltinId::PromiseRace => crate::promise::builtin_promise_combinator(vm, 1, args),
        BuiltinId::PromiseAllSettled => crate::promise::builtin_promise_combinator(vm, 2, args),
        BuiltinId::PromiseAny => crate::promise::builtin_promise_combinator(vm, 3, args),
        BuiltinId::PromiseWithResolvers => crate::promise::builtin_promise_with_resolvers(vm),
        BuiltinId::PromiseThen => crate::promise::builtin_promise_then(vm, this_val, args),
        BuiltinId::PromiseCatch => crate::promise::builtin_promise_catch(vm, this_val, args),
        BuiltinId::PromiseFinally => {
            crate::promise::builtin_promise_finally(vm, this_val, args, bound_cap)
        }
        BuiltinId::QueueMicrotask => crate::promise::builtin_queue_microtask(vm, args),
        BuiltinId::MapCtor => crate::collections::builtin_map_ctor(vm, args),
        BuiltinId::MapGet => crate::collections::builtin_map_method(vm, this_val, args, 0),
        BuiltinId::MapSet => crate::collections::builtin_map_method(vm, this_val, args, 1),
        BuiltinId::MapHas => crate::collections::builtin_map_method(vm, this_val, args, 2),
        BuiltinId::MapDelete => crate::collections::builtin_map_method(vm, this_val, args, 3),
        BuiltinId::MapClear => crate::collections::builtin_map_method(vm, this_val, args, 4),
        BuiltinId::MapForEach => crate::collections::builtin_map_method(vm, this_val, args, 5),
        BuiltinId::MapKeys => crate::collections::builtin_map_method(vm, this_val, args, 6),
        BuiltinId::MapValues => crate::collections::builtin_map_method(vm, this_val, args, 7),
        BuiltinId::MapEntries => crate::collections::builtin_map_method(vm, this_val, args, 8),
        BuiltinId::SetCtor => crate::collections::builtin_set_ctor(vm, args),
        BuiltinId::SetAdd => crate::collections::builtin_set_method(vm, this_val, args, 0),
        BuiltinId::SetHas => crate::collections::builtin_set_method(vm, this_val, args, 1),
        BuiltinId::SetDelete => crate::collections::builtin_set_method(vm, this_val, args, 2),
        BuiltinId::SetClear => crate::collections::builtin_set_method(vm, this_val, args, 3),
        BuiltinId::SetForEach => crate::collections::builtin_set_method(vm, this_val, args, 4),
        BuiltinId::SetValues => crate::collections::builtin_set_method(vm, this_val, args, 5),
        BuiltinId::SetEntries => crate::collections::builtin_set_method(vm, this_val, args, 6),
        BuiltinId::WeakMapCtor => crate::collections::builtin_weakmap_ctor(vm, args),
        BuiltinId::WeakMapGet => crate::collections::builtin_weakmap_method(vm, this_val, args, 0),
        BuiltinId::WeakMapSet => crate::collections::builtin_weakmap_method(vm, this_val, args, 1),
        BuiltinId::WeakMapHas => crate::collections::builtin_weakmap_method(vm, this_val, args, 2),
        BuiltinId::WeakMapDelete => crate::collections::builtin_weakmap_method(vm, this_val, args, 3),
        BuiltinId::WeakSetCtor => crate::collections::builtin_weakset_ctor(vm, args),
        BuiltinId::WeakSetAdd => crate::collections::builtin_weakset_method(vm, this_val, args, 0),
        BuiltinId::WeakSetHas => crate::collections::builtin_weakset_method(vm, this_val, args, 1),
        BuiltinId::WeakSetDelete => crate::collections::builtin_weakset_method(vm, this_val, args, 2),
        BuiltinId::SymbolCtor => crate::collections::builtin_symbol_ctor(vm, args),
        BuiltinId::SymbolFor => crate::collections::builtin_symbol_for(vm, args),
        BuiltinId::SymbolKeyFor => crate::collections::builtin_symbol_key_for(vm, args),
        BuiltinId::SymbolToString => {
            let s = vm.format_value(this_val);
            let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::ProxyCtor => crate::collections::builtin_proxy_ctor(vm, args),
        BuiltinId::ProxyRevocable => crate::collections::builtin_proxy_revocable(vm, args),
        BuiltinId::ReflectGet => crate::collections::builtin_reflect(vm, 0, args),
        BuiltinId::ReflectSet => crate::collections::builtin_reflect(vm, 1, args),
        BuiltinId::ReflectHas => crate::collections::builtin_reflect(vm, 2, args),
        BuiltinId::ReflectDelete => crate::collections::builtin_reflect(vm, 3, args),
        BuiltinId::ReflectApply => crate::collections::builtin_reflect(vm, 4, args),
        BuiltinId::ReflectGetProto => crate::collections::builtin_reflect(vm, 5, args),
        BuiltinId::ReflectOwnKeys => crate::collections::builtin_reflect(vm, 6, args),
        other => crate::builtins_extra::call_builtin_extra(vm, other, this_val, args),
    }
}

/// Helper to create a callable `NativeFn` bound to a `HostCap` for host-capability injection.
pub fn make_host_cap_fn(vm: &mut Vm, name: &str, cap: HostCap) -> Result<Value, OutOfMemory> {
    let ptr = alloc_native_fn(vm, BuiltinId::InvokeHostCap as u32, name, cap.0)?;
    Ok(Value::from_object(ptr))
}

#[allow(dead_code)]
fn _keep_imports_used(_: ObjectCell, _: fn(&mut Vm, Value, u32) -> Value) {
    let _ = get_prop_by_atom;
}
