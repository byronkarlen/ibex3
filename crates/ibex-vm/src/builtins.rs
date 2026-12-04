//! Builtin standard library intrinsics and capability-safe `globalThis` bootstrap.
//!
//! @ref LLP 0001#3-core-vm-architecture — Phase 1 builtins
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — capability-free globalThis & HostCap

use crate::json::{json_parse, json_parse_with_reviver, json_stringify_full};
use crate::object::{
    alloc_array, alloc_array_buffer, alloc_native_fn, alloc_object_with_proto, array_delete,
    array_get, array_has, array_len, array_pop, array_push, array_set, array_set_length,
    freeze_object, get_prop_by_atom, is_object_frozen, prototype_of, to_int32, value_to_number,
};
use crate::string::{heap_string_to_rust, js_f64_to_string, js_str_to_f64, value_to_bool};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind, ObjectCell, OutOfMemory, TypedArrayKind};
use ibex_value::{HeapPtr32, HostCap, Value};
use std::sync::{OnceLock, RwLock};

pub use crate::builtin_ids::BuiltinId;

/// Opt-in external native function dispatcher registered by extension crates (e.g. `ibex-web-core`)
/// so `ibex-vm` stays zero-dependency and adds 0 bytes when unused.
pub type ExternalNativeFn = fn(&mut Vm, Value, &[Value], u16) -> Result<Value, Value>;

fn external_native_registry() -> &'static RwLock<Vec<ExternalNativeFn>> {
    static REG: OnceLock<RwLock<Vec<ExternalNativeFn>>> = OnceLock::new();
    REG.get_or_init(|| RwLock::new(Vec::new()))
}

/// Register a stateless external native dispatcher function and return its `u16` module ID.
/// Idempotent: registering the same function pointer again returns its existing ID.
pub fn register_external_native(f: ExternalNativeFn) -> u16 {
    let mut reg = external_native_registry().write().unwrap();
    if let Some(pos) = reg.iter().position(|&existing| existing as usize == f as usize) {
        return pos as u16;
    }
    let id = reg.len();
    assert!(id < u16::MAX as usize, "too many external native dispatchers registered");
    reg.push(f);
    id as u16
}

/// Allocate a `NativeFnCell` backed by a registered [`ExternalNativeFn`] dispatcher and `op_id`.
pub fn alloc_external_native_fn(
    vm: &mut Vm,
    name: &str,
    mod_id: u16,
    op_id: u16,
) -> Result<HeapPtr32, OutOfMemory> {
    let packed = ((mod_id as u32) << 16) | (op_id as u32);
    alloc_native_fn(vm, BuiltinId::InvokeExternalNative as u32, name, packed)
}

/// Out-of-line helper so the 4 KiB uninitialized stack buffer never enlarges `call_builtin`'s frame.
#[inline(never)]
fn parse_inline_ascii_json(vm: &mut Vm, ptr: HeapPtr32) -> Result<Value, Value> {
    let (raw_ptr, byte_len) = unsafe {
        let base = vm.heap.ptr_to_raw(ptr);
        let cell = &*(base as *const ibex_heap::StringInlineCell);
        (
            base.add(core::mem::size_of::<ibex_heap::StringInlineCell>()),
            cell.byte_len as usize,
        )
    };
    if byte_len <= 4096 {
        let mut stack_buf = core::mem::MaybeUninit::<[u8; 4096]>::uninit();
        let bytes = unsafe {
            let dst = stack_buf.as_mut_ptr() as *mut u8;
            core::ptr::copy_nonoverlapping(raw_ptr, dst, byte_len);
            core::slice::from_raw_parts(dst, byte_len)
        };
        crate::json::json_parse_bytes(vm, bytes)
    } else {
        let mut owned = vec![0u8; byte_len];
        unsafe {
            core::ptr::copy_nonoverlapping(raw_ptr, owned.as_mut_ptr(), byte_len);
        }
        crate::json::json_parse_bytes(vm, &owned)
    }
}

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
        BuiltinId::NowMs => {
            let ms = match vm.host_env.clock {
                crate::host::HostClock::System => vm.start_instant.elapsed().as_secs_f64() * 1000.0,
                _ => vm.host_env.clock.now_ms() as f64,
            };
            Ok(Value::from_f64(ms))
        }
        BuiltinId::DateNow => Ok(Value::from_f64(vm.host_env.clock.now_ms() as f64)),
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
        BuiltinId::GlobalIsNaN => Ok(Value::from_bool(crate::coerce::to_number(vm, arg0)?.is_nan())),
        BuiltinId::GlobalIsFinite => Ok(Value::from_bool(crate::coerce::to_number(vm, arg0)?.is_finite())),
        BuiltinId::InvokeHostCap => {
            let cap = HostCap(bound_cap);
            let Some(mut handler) = vm.host_cap_handler.take() else {
                return Err(vm.make_type_error("no host capability handler registered"));
            };
            let res = handler(vm, cap, args);
            vm.host_cap_handler = Some(handler);
            res
        }
        BuiltinId::InvokeExternalNative => {
            let mod_id = (bound_cap >> 16) as usize;
            let op_id = (bound_cap & 0xFFFF) as u16;
            let func = {
                let reg = external_native_registry().read().unwrap();
                reg.get(mod_id).copied()
            };
            match func {
                Some(f) => f(vm, this_val, args, op_id),
                None => Err(vm.make_type_error("unregistered external native function")),
            }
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
        BuiltinId::ObjectKeys => crate::descriptor::builtin_object_keys_values_entries(vm, arg0, 0),
        BuiltinId::ObjectValues => {
            crate::descriptor::builtin_object_keys_values_entries(vm, arg0, 1)
        }
        BuiltinId::ObjectEntries => {
            crate::descriptor::builtin_object_keys_values_entries(vm, arg0, 2)
        }
        BuiltinId::ObjectAssign => {
            if !arg0.is_object() {
                return Err(vm.make_type_error("Object.assign target must be an object"));
            }
            let mut scope = vm.root_scope();
            let h_tgt = scope.root(arg0);
            let h_srcs = scope.root_slice(&args[1..]);
            for si in 0..scope.slice_len(h_srcs) {
                let src = scope.slice_get(h_srcs, si);
                if !src.is_object() {
                    continue;
                }
                let sp = src.as_ptr().unwrap();
                let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(sp) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Object) {
                    let keys = crate::descriptor::order_own_prop_keys(
                        &scope.vm_ref().roots.atoms,
                        scope.vm_ref().shapes.own_keys_in_order(hdr.extra),
                    );
                    for (atom, desc) in keys {
                        if (desc.attrs & crate::shape::PROP_ENUMERABLE) == 0
                            || crate::collections::is_hidden_prop_key(
                                scope.vm_ref().roots.atoms.get_str(atom),
                            )
                        {
                            continue;
                        }
                        let src_v = scope.slice_get(h_srcs, si);
                        let src_live = src_v.as_ptr().unwrap();
                        let v = crate::descriptor::read_own_prop_value(
                            scope.vm(),
                            src_v,
                            src_live,
                            desc,
                        )?;
                        let tgt_live = scope.get(h_tgt);
                        crate::object::put_prop_with_ic(scope.vm(), tgt_live, atom, v, None)?;
                    }
                } else if hdr.kind() == Some(CellKind::Array) {
                    let len = array_len(scope.vm_ref(), sp);
                    for i in 0..len {
                        let src_live = scope.slice_get(h_srcs, si).as_ptr().unwrap();
                        if !array_has(scope.vm_ref(), src_live, i) {
                            continue;
                        }
                        let v = array_get(scope.vm_ref(), src_live, i);
                        let atom = scope.vm().roots.atoms.intern(&i.to_string());
                        let tgt_live = scope.get(h_tgt);
                        crate::object::put_prop_with_ic(scope.vm(), tgt_live, atom, v, None)?;
                    }
                }
            }
            Ok(scope.get(h_tgt))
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
        BuiltinId::ObjectHasOwn => Ok(Value::from_bool(crate::descriptor::has_own_property(
            vm, arg0, arg1,
        ))),
        BuiltinId::ObjectProtoHasOwn => Ok(Value::from_bool(crate::descriptor::has_own_property(
            vm, this_val, arg0,
        ))),
        BuiltinId::ObjectProtoToString => {
            if this_val.is_object() {
                let tag_atom = vm.roots.atoms.intern(
                    &crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_STRING_TAG),
                );
                let tag_v = get_prop_by_atom(vm, this_val, tag_atom);
                if tag_v.is_string() {
                    let custom = unsafe {
                        heap_string_to_rust(vm.heap.cage_base(), tag_v.as_ptr().unwrap())
                    };
                    let formatted = format!("[object {custom}]");
                    let s = vm.alloc_str(&formatted).map_err(|_| vm.make_range_error("oom"))?;
                    return Ok(Value::from_string(s));
                }
            }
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
                if crate::proxy::is_callable(vm, this_val) {
                    "[object Function]"
                } else if hdr.kind() == Some(CellKind::Array) {
                    "[object Array]"
                } else {
                    "[object Object]"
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
                    let arr = alloc_array(vm, (n as usize).min(64), ElementsKind::HoleyValues)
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
        BuiltinId::ArrayFrom => crate::builtins_extra::builtin_array_from(vm, args),
        BuiltinId::ArrayPush => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("Array.prototype.push called on non-object"));
            }
            let saved = vm.push_root(this_val);
            let arg_base = vm.roots.handles.len();
            for &v in args {
                vm.push_root(v);
            }
            let mut new_len = array_len(vm, vm.root_at(saved).as_ptr().unwrap());
            for i in 0..args.len() {
                let a = vm.root_at(saved).as_ptr().unwrap();
                let v = vm.root_at(arg_base + i);
                new_len = array_push(vm, a, v).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("oom")
                })?;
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
                if array_has(vm, p, i) {
                    let v = array_get(vm, p, i);
                    let _ = array_set(vm, p, i - 1, v);
                } else {
                    let _ = array_delete(vm, p, i - 1);
                }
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
            let out = alloc_array(vm, count, ElementsKind::HoleyValues)
                .map_err(|_| vm.make_range_error("oom"))?;
            array_set_length(vm, out, count as u32);
            vm.push_root(Value::from_object(out));
            for i in 0..count {
                let src = vm.root_at(saved).as_ptr().unwrap();
                let src_i = (start as usize) + i;
                if array_has(vm, src, src_i) {
                    let v = array_get(vm, src, src_i);
                    let dst = vm.root_at(saved + 1).as_ptr().unwrap();
                    let _ = array_set(vm, dst, i, v);
                }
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
                if id == BuiltinId::ArrayIndexOf && !array_has(vm, ptr, i) {
                    continue;
                }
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
        // @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — RootScope in re-entrant array callbacks
        BuiltinId::ArrayMap
        | BuiltinId::ArrayFilter
        | BuiltinId::ArrayForEach
        | BuiltinId::ArraySome
        | BuiltinId::ArrayEvery
        | BuiltinId::ArrayFind => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("array method on non-object"));
            }
            if !crate::proxy::is_callable(vm, arg0) {
                return Err(vm.make_type_error("callback is not a function"));
            }
            let len = array_len(vm, this_val.as_ptr().unwrap());
            let mut scope = vm.root_scope();
            let h_arr = scope.root(this_val);
            let h_cb = scope.root(arg0);
            let h_this_arg = scope.root(arg1);
            let h_out = if id == BuiltinId::ArrayMap {
                let out = alloc_array(scope.vm(), len.min(64), ElementsKind::HoleyValues)
                    .map_err(|_| scope.vm().make_range_error("oom"))?;
                array_set_length(scope.vm(), out, len as u32);
                Some(scope.root(Value::from_object(out)))
            } else if id == BuiltinId::ArrayFilter {
                let out = alloc_array(scope.vm(), len.min(64), ElementsKind::PackedValues)
                    .map_err(|_| scope.vm().make_range_error("oom"))?;
                Some(scope.root(Value::from_object(out)))
            } else {
                None
            };
            let skip_holes = id != BuiltinId::ArrayFind;
            for i in 0..len {
                let mut iter = scope.sub_scope();
                let arr_live = iter.get(h_arr);
                if skip_holes && !array_has(iter.vm_ref(), arr_live.as_ptr().unwrap(), i) {
                    continue;
                }
                let cb_live = iter.get(h_cb);
                let this_arg = iter.get(h_this_arg);
                let elem = array_get(iter.vm_ref(), arr_live.as_ptr().unwrap(), i);
                let h_elem = iter.root(elem);
                let r = iter
                    .vm()
                    .call_value(cb_live, this_arg, &[elem, Value::from_f64(i as f64), arr_live])?;
                let elem_live = iter.get(h_elem);
                let truthy = unsafe { value_to_bool(iter.vm_ref().heap.cage_base(), r) };
                match id {
                    BuiltinId::ArrayMap => {
                        let o = iter.get_ptr(h_out.unwrap());
                        let _ = array_set(iter.vm(), o, i, r);
                    }
                    BuiltinId::ArrayFilter if truthy => {
                        let o = iter.get_ptr(h_out.unwrap());
                        let _ = array_push(iter.vm(), o, elem_live);
                    }
                    BuiltinId::ArraySome if truthy => return Ok(Value::TRUE),
                    BuiltinId::ArrayEvery if !truthy => return Ok(Value::FALSE),
                    BuiltinId::ArrayFind if truthy => return Ok(elem_live),
                    _ => {}
                }
            }
            let res = match id {
                BuiltinId::ArrayMap | BuiltinId::ArrayFilter => scope.get(h_out.unwrap()),
                BuiltinId::ArraySome => Value::FALSE,
                BuiltinId::ArrayEvery => Value::TRUE,
                _ => Value::UNDEFINED,
            };
            Ok(res)
        }
        BuiltinId::ArrayReduce => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("reduce on non-object"));
            }
            if !crate::proxy::is_callable(vm, arg0) {
                return Err(vm.make_type_error("callback is not a function"));
            }
            let len = array_len(vm, this_val.as_ptr().unwrap());
            let mut scope = vm.root_scope();
            let h_arr = scope.root(this_val);
            let h_cb = scope.root(arg0);
            let (mut start_i, init_acc) = if args.len() >= 2 {
                (0, arg1)
            } else {
                let p = scope.get_ptr(h_arr);
                let mut found = None;
                for i in 0..len {
                    if array_has(scope.vm_ref(), p, i) {
                        found = Some((i + 1, array_get(scope.vm_ref(), p, i)));
                        break;
                    }
                }
                match found {
                    Some(pair) => pair,
                    None => {
                        return Err(scope
                            .vm()
                            .make_type_error("Reduce of empty array with no initial value"));
                    }
                }
            };
            let h_acc = scope.root(init_acc);
            while start_i < len {
                let arr_live = scope.get(h_arr);
                if !array_has(scope.vm_ref(), arr_live.as_ptr().unwrap(), start_i) {
                    start_i += 1;
                    continue;
                }
                let cb_live = scope.get(h_cb);
                let acc_live = scope.get(h_acc);
                let elem = array_get(scope.vm_ref(), arr_live.as_ptr().unwrap(), start_i);
                let r = scope.vm().call_value(
                    cb_live,
                    Value::UNDEFINED,
                    &[acc_live, elem, Value::from_f64(start_i as f64), arr_live],
                )?;
                scope.set(h_acc, r);
                start_i += 1;
            }
            Ok(scope.get(h_acc))
        }
        BuiltinId::ArrayConcat => {
            let saved = vm.push_root(this_val);
            for &a in args {
                vm.push_root(a);
            }
            let item_count = 1 + args.len();
            let out = alloc_array(vm, 8, ElementsKind::PackedDouble).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("oom")
            })?;
            let out_idx = vm.push_root(Value::from_object(out));
            let mut out_len = 0usize;
            for item_i in 0..item_count {
                let item = vm.root_at(saved + item_i);
                let is_arr = item.is_object()
                    && unsafe { *(vm.heap.ptr_to_raw(item.as_ptr().unwrap()) as *const CellHeader) }
                        .kind()
                        == Some(CellKind::Array);
                if is_arr {
                    let len = array_len(vm, item.as_ptr().unwrap());
                    for i in 0..len {
                        let src = vm.root_at(saved + item_i).as_ptr().unwrap();
                        if array_has(vm, src, i) {
                            let v = array_get(vm, src, i);
                            let o = vm.root_at(out_idx).as_ptr().unwrap();
                            let _ = array_set(vm, o, out_len, v);
                        } else {
                            let o = vm.root_at(out_idx).as_ptr().unwrap();
                            array_set_length(vm, o, (out_len + 1) as u32);
                        }
                        out_len += 1;
                    }
                } else {
                    let v = vm.root_at(saved + item_i);
                    let o = vm.root_at(out_idx).as_ptr().unwrap();
                    let _ = array_set(vm, o, out_len, v);
                    out_len += 1;
                }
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
                    let j = len - 1 - i;
                    let p = vm.root_at(saved).as_ptr().unwrap();
                    let has_a = array_has(vm, p, i);
                    let has_b = array_has(vm, p, j);
                    let a = if has_a { array_get(vm, p, i) } else { Value::UNDEFINED };
                    let b = if has_b { array_get(vm, p, j) } else { Value::UNDEFINED };
                    let r_a = vm.push_root(a);
                    if has_b {
                        let _ = array_set(vm, p, i, b);
                    } else {
                        let _ = array_delete(vm, p, i);
                    }
                    let p2 = vm.root_at(saved).as_ptr().unwrap();
                    let a_live = vm.root_at(r_a);
                    if has_a {
                        let _ = array_set(vm, p2, j, a_live);
                    } else {
                        let _ = array_delete(vm, p2, j);
                    }
                    vm.pop_roots(r_a);
                }
                let res = vm.root_at(saved);
                vm.pop_roots(saved);
                return Ok(res);
            }
            Ok(this_val)
        }
        BuiltinId::ArrayFill => crate::array::builtin_array_fill(vm, this_val, args),
        BuiltinId::ArraySort => {
            if !arg0.is_undefined() && !crate::proxy::is_callable(vm, arg0) {
                return Err(vm.make_type_error("The comparison function must be either a function or undefined"));
            }
            if this_val.is_object() {
                let ptr = this_val.as_ptr().unwrap();
                let len = array_len(vm, ptr);
                if len <= 1 {
                    return Ok(this_val);
                }
                let saved = vm.push_root(this_val);
                vm.push_root(arg0);
                let root_base = vm.roots.handles.len();
                for i in 0..len {
                    let v = array_get(vm, ptr, i);
                    vm.push_root(v);
                }
                if arg0.is_undefined() {
                    let mut keyed: Vec<(String, usize)> = (0..len)
                        .map(|i| {
                            let r = root_base + i;
                            let v = vm.root_at(r);
                            (vm.format_value(v), r)
                        })
                        .collect();
                    keyed.sort_by(|a, b| a.0.cmp(&b.0));
                    for (i, (_, r)) in keyed.into_iter().enumerate() {
                        let p = vm.root_at(saved).as_ptr().unwrap();
                        let v = vm.root_at(r);
                        let _ = array_set(vm, p, i, v);
                    }
                } else {
                    // O(N log N) stable bottom-up merge sort (zero-alloc insertion sort for <= 16).
                    let cmp_roots = |vm: &mut Vm, ra: usize, rb: usize| -> Result<f64, Value> {
                        let a = vm.root_at(ra);
                        let b = vm.root_at(rb);
                        let cb = vm.root_at(saved + 1);
                        let cmp = vm.call_value(cb, Value::UNDEFINED, &[a, b])?;
                        crate::coerce::to_number(vm, cmp)
                    };
                    let sort_res: Result<(), Value> = (|| {
                        if len <= 16 {
                            let mut order = [0usize; 16];
                            for (i, slot) in order.iter_mut().enumerate().take(len) {
                                *slot = root_base + i;
                            }
                            for i in 1..len {
                                let key = order[i];
                                let mut j = i;
                                while j > 0 && cmp_roots(vm, order[j - 1], key)? > 0.0 {
                                    order[j] = order[j - 1];
                                    j -= 1;
                                }
                                order[j] = key;
                            }
                            for (i, &root_idx) in order.iter().enumerate().take(len) {
                                let p = vm.root_at(saved).as_ptr().unwrap();
                                let v = vm.root_at(root_idx);
                                let _ = array_set(vm, p, i, v);
                            }
                            return Ok(());
                        }
                        let mut order: Vec<usize> = (root_base..root_base + len).collect();
                        let mut scratch = vec![0usize; len];
                        let mut width = 1usize;
                        while width < len {
                            let mut left = 0usize;
                            while left < len {
                                let mid = (left + width).min(len);
                                let right = (left + 2 * width).min(len);
                                let (mut i, mut j, mut k) = (left, mid, left);
                                while i < mid && j < right {
                                    if cmp_roots(vm, order[i], order[j])? <= 0.0 {
                                        scratch[k] = order[i];
                                        i += 1;
                                    } else {
                                        scratch[k] = order[j];
                                        j += 1;
                                    }
                                    k += 1;
                                }
                                while i < mid {
                                    scratch[k] = order[i];
                                    i += 1;
                                    k += 1;
                                }
                                while j < right {
                                    scratch[k] = order[j];
                                    j += 1;
                                    k += 1;
                                }
                                order[left..right].copy_from_slice(&scratch[left..right]);
                                left += 2 * width;
                            }
                            width *= 2;
                        }
                        for (i, root_idx) in order.into_iter().enumerate() {
                            let p = vm.root_at(saved).as_ptr().unwrap();
                            let v = vm.root_at(root_idx);
                            let _ = array_set(vm, p, i, v);
                        }
                        Ok(())
                    })();
                    if let Err(e) = sort_res {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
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
        BuiltinId::StringSlice => crate::string_ops::string_slice(vm, this_val, arg0, arg1, true),
        BuiltinId::StringSubstring => {
            crate::string_ops::string_slice(vm, this_val, arg0, arg1, false)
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
            crate::string_ops::string_starts_with(vm, this_val, arg0, arg1)
        }
        BuiltinId::StringEndsWith => crate::string_ops::string_ends_with(vm, this_val, arg0, arg1),
        BuiltinId::StringSplit => {
            if this_val.is_null() || this_val.is_undefined() {
                return Err(vm.make_type_error("String.prototype.split called on null or undefined"));
            }
            if crate::regexp_js::is_regexp(vm, arg0) {
                let saved = vm.push_root(this_val);
                let r_sep = vm.push_root(arg0);
                let lim_val = if arg1.is_undefined() {
                    Value::UNDEFINED
                } else {
                    let n = crate::coerce::to_number(vm, arg1)
                        .inspect_err(|_| vm.pop_roots(saved))?;
                    Value::from_f64((to_int32(n) as u32) as f64)
                };
                let t_live = vm.root_at(saved);
                let sep_live = vm.root_at(r_sep);
                vm.pop_roots(saved);
                return crate::regexp_js::string_split_regexp(vm, t_live, sep_live, lim_val);
            }
            let saved = vm.push_root(this_val);
            let r_sep = vm.push_root(arg0);
            let r_lim = vm.push_root(arg1);
            let s = crate::coerce::to_string_val(vm, vm.root_at(saved))
                .inspect_err(|_| vm.pop_roots(saved))?;
            let lim_arg = vm.root_at(r_lim);
            let limit: usize = if lim_arg.is_undefined() {
                u32::MAX as usize
            } else {
                let n = crate::coerce::to_number(vm, lim_arg)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                (to_int32(n) as u32) as usize
            };
            let sep_arg = vm.root_at(r_sep);
            let sep_is_undef = sep_arg.is_undefined();
            let sep = if sep_is_undef {
                String::new()
            } else {
                crate::coerce::to_string_val(vm, sep_arg).inspect_err(|_| vm.pop_roots(saved))?
            };
            vm.pop_roots(saved);
            if limit == 0 {
                let arr = alloc_array(vm, 0, ElementsKind::PackedValues)
                    .map_err(|_| vm.make_range_error("oom"))?;
                return Ok(Value::from_object(arr));
            }
            let parts: Vec<String> = if sep_is_undef {
                vec![s]
            } else if sep.is_empty() {
                let units: Vec<u16> = s.encode_utf16().take(limit).collect();
                units
                    .into_iter()
                    .map(|u| String::from_utf16_lossy(&[u]))
                    .collect()
            } else {
                s.split(&sep).take(limit).map(|p| p.to_owned()).collect()
            };
            let arr = alloc_array(vm, parts.len().max(4), ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("oom"))?;
            let arr_saved = vm.push_root(Value::from_object(arr));
            for part in parts {
                let sp = vm.alloc_str(&part).map_err(|_| {
                    vm.pop_roots(arr_saved);
                    vm.make_range_error("oom")
                })?;
                let a = vm.root_at(arr_saved).as_ptr().unwrap();
                let _ = array_push(vm, a, Value::from_string(sp));
            }
            let res = vm.root_at(arr_saved);
            vm.pop_roots(arr_saved);
            Ok(res)
        }
        BuiltinId::StringTrim => crate::string_ops::string_trim(vm, this_val),
        BuiltinId::StringToLower => crate::string_ops::string_to_lower(vm, this_val),
        BuiltinId::StringToUpper => crate::string_ops::string_to_upper(vm, this_val),
        BuiltinId::StringCharAt => crate::string_ops::string_char_at(vm, this_val, arg0),
        BuiltinId::StringCharCodeAt => crate::string_ops::string_char_code_at(vm, this_val, arg0),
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
            } else if arg0.is_bigint() {
                crate::bigint::read_bigint(vm, arg0.as_ptr().unwrap()).to_f64()
            } else {
                crate::coerce::to_number(vm, arg0)?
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
        BuiltinId::NumberIsSafeInteger => Ok(Value::from_bool(
            arg0.as_f64()
                .is_some_and(|n| n.is_finite() && n.trunc() == n && n.abs() <= 9_007_199_254_740_991.0),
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
            let radix = if arg0.is_undefined() {
                10u32
            } else {
                let r = crate::coerce::to_number(vm, arg0)?;
                if r.is_nan() || r.is_infinite() {
                    return Err(vm.make_range_error("toString() radix must be between 2 and 36"));
                }
                let ri = r.trunc();
                if !(2.0..=36.0).contains(&ri) {
                    return Err(vm.make_range_error("toString() radix must be between 2 and 36"));
                }
                ri as u32
            };
            let s = if radix == 10 {
                js_f64_to_string(n)
            } else {
                js_f64_to_radix_string(n, radix)
            };
            let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
            Ok(Value::from_string(sp))
        }
        BuiltinId::BooleanCtor => {
            let b = unsafe { value_to_bool(vm.heap.cage_base(), arg0) };
            Ok(Value::from_bool(b))
        }

        // Math
        BuiltinId::MathAbs => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.abs())),
        BuiltinId::MathFloor => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.floor())),
        BuiltinId::MathCeil => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.ceil())),
        BuiltinId::MathRound => Ok(Value::from_f64((crate::coerce::to_number(vm, arg0)? + 0.5).floor())),
        BuiltinId::MathTrunc => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.trunc())),
        BuiltinId::MathSqrt => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.sqrt())),
        BuiltinId::MathPow => {
            let saved = vm.push_root(arg1);
            let a = crate::coerce::to_number(vm, arg0);
            let b_val = vm.root_at(saved);
            vm.pop_roots(saved);
            let a = a?;
            let b = crate::coerce::to_number(vm, b_val)?;
            Ok(Value::from_f64(a.powf(b)))
        }
        BuiltinId::MathSin => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.sin())),
        BuiltinId::MathCos => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.cos())),
        BuiltinId::MathLog => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.ln())),
        BuiltinId::MathExp => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.exp())),
        BuiltinId::MathImul => {
            let saved = vm.push_root(arg1);
            let a_res = crate::coerce::to_number(vm, arg0);
            let b_val = vm.root_at(saved);
            vm.pop_roots(saved);
            let a = to_int32(a_res?);
            let b = to_int32(crate::coerce::to_number(vm, b_val)?);
            Ok(Value::from_i32(a.wrapping_mul(b)))
        }
        BuiltinId::MathClz32 => {
            let a = to_int32(crate::coerce::to_number(vm, arg0)?) as u32;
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
        BuiltinId::MathMin | BuiltinId::MathMax => {
            let is_min = id == BuiltinId::MathMin;
            let saved = vm.roots.handles.len();
            for &a in args {
                vm.push_root(a);
            }
            let mut m = if is_min { f64::INFINITY } else { f64::NEG_INFINITY };
            let mut saw_nan = false;
            for i in 0..args.len() {
                let n = match crate::coerce::to_number(vm, vm.root_at(saved + i)) {
                    Ok(v) => v,
                    Err(e) => {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
                };
                if n.is_nan() {
                    saw_nan = true;
                } else if !saw_nan
                    && ((is_min && (n < m || (n == 0.0 && m == 0.0 && n.is_sign_negative())))
                        || (!is_min && (n > m || (n == 0.0 && m == 0.0 && n.is_sign_positive()))))
                {
                    m = n;
                }
            }
            vm.pop_roots(saved);
            Ok(if saw_nan { Value::NAN } else { Value::from_f64(m) })
        }

        // JSON
        BuiltinId::JsonParse => {
            let r_rev = vm.push_root(arg1);
            let parsed = if arg0.is_string() {
                let ptr = arg0.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::StringExternal)
                    && (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) == 0
                {
                    let r_s = vm.push_root(arg0);
                    let (data_ptr, byte_len) = unsafe {
                        let s = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::StringExternalCell);
                        (s.data_ptr, s.byte_len as usize)
                    };
                    let bytes = unsafe { core::slice::from_raw_parts(data_ptr, byte_len) };
                    let res = crate::json::json_parse_bytes(vm, bytes);
                    vm.pop_roots(r_s);
                    res
                } else if hdr.kind() == Some(CellKind::StringInline)
                    && (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) == 0
                {
                    parse_inline_ascii_json(vm, ptr)
                } else {
                    let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), ptr) };
                    json_parse(vm, &s)
                }
            } else {
                let s = vm.format_value(arg0);
                json_parse(vm, &s)
            };
            let rev_live = vm.root_at(r_rev);
            vm.pop_roots(r_rev);
            let val = parsed?;
            if rev_live.is_undefined() {
                Ok(val)
            } else {
                json_parse_with_reviver(vm, val, rev_live)
            }
        }
        BuiltinId::JsonStringify => {
            let arg2 = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            json_stringify_full(vm, arg0, arg1, arg2)
        }

        // Errors
        BuiltinId::ErrorCtor
        | BuiltinId::TypeErrorCtor
        | BuiltinId::RangeErrorCtor
        | BuiltinId::ReferenceErrorCtor
        | BuiltinId::SyntaxErrorCtor
        | BuiltinId::EvalErrorCtor
        | BuiltinId::URIErrorCtor => {
            let (proto, name) = match id {
                BuiltinId::TypeErrorCtor => (vm.roots.intrinsics.type_error_proto, "TypeError"),
                BuiltinId::RangeErrorCtor => (vm.roots.intrinsics.range_error_proto, "RangeError"),
                BuiltinId::ReferenceErrorCtor => {
                    (vm.roots.intrinsics.reference_error_proto, "ReferenceError")
                }
                BuiltinId::SyntaxErrorCtor => (vm.roots.intrinsics.syntax_error_proto, "SyntaxError"),
                BuiltinId::EvalErrorCtor | BuiltinId::URIErrorCtor => {
                    let err_name = if id == BuiltinId::EvalErrorCtor {
                        "EvalError"
                    } else {
                        "URIError"
                    };
                    let g = Value::from_object(vm.roots.intrinsics.global_obj);
                    let a_ctor = vm.roots.atoms.intern(err_name);
                    let ctor_v = get_prop_by_atom(vm, g, a_ctor);
                    let p = if ctor_v.is_object() {
                        let pv = get_prop_by_atom(vm, ctor_v, vm.wk.prototype);
                        pv.as_ptr()
                            .filter(|_| pv.is_object())
                            .unwrap_or(vm.roots.intrinsics.error_proto)
                    } else {
                        vm.roots.intrinsics.error_proto
                    };
                    (p, err_name)
                }
                _ => (vm.roots.intrinsics.error_proto, "Error"),
            };
            let msg = if arg0.is_undefined() {
                String::new()
            } else {
                vm.format_value(arg0)
            };
            Ok(vm.make_error_with_proto(proto, name, &msg))
        }
        BuiltinId::ErrorCaptureStackTrace => {
            crate::stack_trace::builtin_error_capture_stack_trace(vm, args)
        }
        BuiltinId::ErrorToString => crate::stack_trace::builtin_error_to_string(vm, this_val),

        // Function
        BuiltinId::FunctionCtor => crate::builtins_extra::builtin_function_ctor(vm, args),
        BuiltinId::FunctionCall => {
            let rest = if args.len() > 1 { &args[1..] } else { &[] };
            vm.call_value(this_val, arg0, rest)
        }
        BuiltinId::FunctionApply => {
            if arg1.is_object() {
                let ptr = arg1.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Array) {
                    let len = array_len(vm, ptr);
                    if len <= 8 {
                        let mut buf = [Value::UNDEFINED; 8];
                        for (i, slot) in buf.iter_mut().enumerate().take(len) {
                            *slot = array_get(vm, ptr, i);
                        }
                        return vm.call_value(this_val, arg0, &buf[..len]);
                    }
                    let mut call_args = Vec::with_capacity(len);
                    for i in 0..len {
                        call_args.push(array_get(vm, ptr, i));
                    }
                    return vm.call_value(this_val, arg0, &call_args);
                }
            }
            vm.call_value(this_val, arg0, &[])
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
            crate::typed_array::alloc_ta_from_arg(vm, kind, args)
        }
        BuiltinId::TypedArrayFill => {
            crate::typed_array::builtin_typed_array_fill(vm, this_val, args)
        }
        BuiltinId::TypedArraySubarray => {
            crate::typed_array::builtin_typed_array_subarray(vm, this_val, args)
        }
        BuiltinId::TypedArraySet => crate::typed_array::builtin_typed_array_set(vm, this_val, args),
        BuiltinId::TypedArrayFrom => {
            let kind = crate::typed_array::typed_array_kind_from_u16(bound_cap as u16)
                .unwrap_or(TypedArrayKind::Uint8);
            crate::typed_array::builtin_typed_array_from(vm, kind, args)
        }
        BuiltinId::TypedArrayOf => {
            let kind = crate::typed_array::typed_array_kind_from_u16(bound_cap as u16)
                .unwrap_or(TypedArrayKind::Uint8);
            crate::typed_array::builtin_typed_array_of(vm, kind, args)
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
        BuiltinId::WeakRefCtor => crate::weakref::builtin_weakref_ctor(vm, args),
        BuiltinId::WeakRefDeref => crate::weakref::builtin_weakref_deref(vm, this_val),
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
        BuiltinId::PrivateBrandNew => crate::modules_rt::builtin_private_brand_new(vm),
        BuiltinId::PrivateBrandInit => crate::modules_rt::builtin_private_brand_init(vm, args),
        BuiltinId::PrivateBrandGet => crate::modules_rt::builtin_private_brand_get(vm, args),
        BuiltinId::PrivateBrandHas => crate::modules_rt::builtin_private_brand_has(vm, args),
        BuiltinId::InternalThrowTypeError => {
            crate::modules_rt::builtin_internal_throw_type_error(vm, args)
        }
        BuiltinId::HostCapResolve => crate::modules_rt::builtin_host_cap_resolve(vm, args),
        BuiltinId::InternalBytesFromHex => {
            crate::modules_rt::builtin_internal_bytes_from_hex(vm, args)
        }
        BuiltinId::ObjectRest => crate::iter_ops::builtin_object_rest(vm, args),
        BuiltinId::IsFastArray => Ok(crate::iter_ops::builtin_is_fast_array(vm, args)),
        BuiltinId::IteratorNext => crate::iter_ops::step_iterator_obj(vm, this_val),
        BuiltinId::RegExpLitTest => crate::iter_ops::builtin_regexp_lit_test(vm, args),
        BuiltinId::ArrayAppendIterable => crate::iter_ops::builtin_array_append_iterable(vm, args),
        other => crate::builtins_extra::call_builtin_extra(vm, other, this_val, args),
    }
}

/// Helper to create a callable `NativeFn` bound to a `HostCap` for host-capability injection.
pub fn make_host_cap_fn(vm: &mut Vm, name: &str, cap: HostCap) -> Result<Value, OutOfMemory> {
    let ptr = alloc_native_fn(vm, BuiltinId::InvokeHostCap as u32, name, cap.0)?;
    Ok(Value::from_object(ptr))
}

fn js_f64_to_radix_string(n: f64, radix: u32) -> String {
    const DIGITS: &[u8; 36] = b"0123456789abcdefghijklmnopqrstuvwxyz";
    if n.is_nan() { return "NaN".to_owned(); }
    if n.is_infinite() { return if n.is_sign_negative() { "-Infinity" } else { "Infinity" }.to_owned(); }
    if n == 0.0 { return "0".to_owned(); }
    let neg = n.is_sign_negative();
    let v = n.abs();
    let int_part = v.trunc();
    let frac_part = v - int_part;
    let r = radix as f64;
    let mut int_digits = Vec::new();
    if int_part == 0.0 {
        int_digits.push(b'0');
    } else if int_part <= 9_007_199_254_740_992.0 {
        let mut x = int_part as u64;
        while x > 0 {
            int_digits.push(DIGITS[(x % radix as u64) as usize]);
            x /= radix as u64;
        }
        int_digits.reverse();
    } else {
        let mut x = int_part;
        while x >= 1.0 {
            let q = (x / r).floor();
            let rem = ((x - q * r).round() as isize).clamp(0, radix as isize - 1) as usize;
            int_digits.push(DIGITS[rem]);
            x = q;
        }
        int_digits.reverse();
    }
    let mut out = String::with_capacity(int_digits.len() + 24);
    if neg { out.push('-'); }
    out.push_str(core::str::from_utf8(&int_digits).unwrap_or("0"));
    if frac_part > 0.0 {
        out.push('.');
        let mut f = frac_part;
        for _ in 0..54 {
            f *= r;
            let d = (f.floor() as usize).min(radix as usize - 1);
            out.push(DIGITS[d] as char);
            f -= d as f64;
            if f <= f64::EPSILON { break; }
        }
    }
    out
}

#[allow(dead_code)]
fn _keep_imports_used(_: ObjectCell, _: fn(&mut Vm, Value, u32) -> Value) {
    let _ = get_prop_by_atom;
}
