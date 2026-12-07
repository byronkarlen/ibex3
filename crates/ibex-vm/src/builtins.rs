//! Builtin standard library intrinsics and capability-safe `globalThis` bootstrap.
//!
//! @ref LLP 0001#3-core-vm-architecture — Phase 1 builtins
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — capability-free globalThis & HostCap

use crate::json::{json_parse, json_parse_with_reviver, json_stringify_full};
use crate::object::{
    alloc_array, alloc_array_buffer, alloc_native_fn, alloc_object_with_proto, array_get,
    array_len, array_push, array_set_length, get_prop_by_atom, prototype_of, to_int32,
    value_to_number,
};
use crate::string::{heap_string_to_rust, value_to_bool};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind, ObjectCell, OutOfMemory, TypedArrayKind};
use ibex_value::{HeapPtr32, HostCap, Value};

pub use crate::builtin_ids::BuiltinId;
pub use crate::host::{
    alloc_external_native_fn, alloc_external_native_method, register_external_native,
    register_named_external_native,
};

/// Opt-in external native function dispatcher registered by extension crates (e.g. `ibex-web-core`)
/// so `ibex-vm` stays zero-dependency and adds 0 bytes when unused.
pub type ExternalNativeFn = fn(&mut Vm, Value, &[Value], u16) -> Result<Value, Value>;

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
        if crate::simd::is_ascii_simd(bytes) {
            crate::json::json_parse_bytes(vm, bytes)
        } else {
            let s: String = bytes.iter().map(|&b| b as char).collect();
            crate::json::json_parse_bytes(vm, s.as_bytes())
        }
    } else {
        let mut owned = vec![0u8; byte_len];
        unsafe {
            core::ptr::copy_nonoverlapping(raw_ptr, owned.as_mut_ptr(), byte_len);
        }
        if crate::simd::is_ascii_simd(&owned) {
            crate::json::json_parse_bytes(vm, &owned)
        } else {
            let s: String = owned.iter().map(|&b| b as char).collect();
            crate::json::json_parse_bytes(vm, s.as_bytes())
        }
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
        BuiltinId::Print => crate::console::dispatch_print_or_console(vm, args, bound_cap),
        BuiltinId::NowMs => {
            let ms = match vm.host_env.clock {
                crate::host::HostClock::System => vm.start_instant.elapsed().as_secs_f64() * 1000.0,
                _ => vm.host_env.clock.now_ms() as f64,
            };
            Ok(Value::from_f64(ms))
        }
        BuiltinId::DateNow => Ok(Value::from_f64(vm.host_env.clock.now_ms() as f64)),
        BuiltinId::ParseInt => crate::es2024_wave2::builtin_parse_int(vm, arg0, arg1),
        BuiltinId::ParseFloat => crate::es2024_wave::builtin_parse_float(vm, arg0),
        BuiltinId::GlobalIsNaN => Ok(Value::from_bool(
            crate::coerce::to_number(vm, arg0)?.is_nan(),
        )),
        BuiltinId::GlobalIsFinite => Ok(Value::from_bool(
            crate::coerce::to_number(vm, arg0)?.is_finite(),
        )),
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
            let op_id = (bound_cap & 0x7FFF) as u16;
            match crate::host::lookup_external_native(vm, mod_id) {
                Some(f) => f(vm, this_val, args, op_id),
                None => Err(vm.make_type_error("unregistered external native function")),
            }
        }

        // Object builtins
        BuiltinId::ObjectCtor => {
            if arg0.is_object() {
                return Ok(arg0);
            }
            if !arg0.is_undefined() && !arg0.is_null() {
                return crate::es2024_ops::box_primitive(vm, arg0);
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
        BuiltinId::ObjectAssign => crate::es2024_wave2::builtin_object_assign(vm, args),
        BuiltinId::ObjectCreate => crate::es2024_ops::builtin_object_create(vm, arg0, arg1),
        BuiltinId::ObjectFreeze => crate::object_es2024::set_integrity_level(vm, arg0, true),
        BuiltinId::ObjectIsFrozen => Ok(Value::from_bool(
            crate::object_es2024::test_integrity_level(vm, arg0, true)?,
        )),
        BuiltinId::ObjectGetProto => {
            if arg0.is_null() || arg0.is_undefined() {
                return Err(vm.make_type_error("Cannot convert undefined or null to object"));
            }
            if crate::proxy::is_proxy(vm, arg0) {
                return crate::proxy::proxy_get_proto(vm, arg0.as_ptr().unwrap());
            }
            let p = prototype_of(vm, arg0);
            Ok(if p.is_null() {
                Value::NULL
            } else {
                Value::from_object(p)
            })
        }
        BuiltinId::ObjectHasOwn | BuiltinId::ObjectProtoHasOwn => {
            let (raw_obj, raw_key) = if id == BuiltinId::ObjectHasOwn {
                (arg0, arg1)
            } else {
                (this_val, arg0)
            };
            // Ultra-fast zero-alloc path for plain ObjectCell + string/primitive key + by_val_get fill.
            if raw_obj.is_object() && !raw_key.is_object() {
                let ptr = raw_obj.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Object) {
                    let sh = hdr.extra;
                    let atom = crate::es2024_wave2::to_property_key_atom(vm, raw_key)?;
                    if let Some(desc) = vm.shapes.lookup(sh, atom) {
                        if raw_key.is_string()
                            && !vm.shapes.is_dict(sh)
                            && (desc.attrs & crate::shape::PROP_ACCESSOR) == 0
                            && desc.slot <= 0x00ff_ffff
                        {
                            let key_ptr = raw_key.as_ptr().unwrap();
                            crate::pic_cache::record_by_val_get(
                                vm,
                                sh,
                                key_ptr,
                                (crate::abi::PIC_OWN_INLINE << 24) | desc.slot,
                                0,
                            );
                        }
                        return Ok(Value::TRUE);
                    }
                    let is_boxed_idx = !vm.roots.atoms.is_hidden_atom(atom)
                        && vm
                            .roots
                            .atoms
                            .get_str(atom)
                            .as_bytes()
                            .first()
                            .is_some_and(u8::is_ascii_digit)
                        && crate::es2024_ops::boxed_string_indices(vm, raw_obj).is_some();
                    if !is_boxed_idx {
                        if raw_key.is_string() && !vm.shapes.is_dict(sh) {
                            let proto = unsafe {
                                (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ObjectCell)).proto
                            };
                            let proto_absent = proto.is_null()
                                || (proto == vm.roots.intrinsics.object_proto && {
                                    let op_sh = unsafe {
                                        (*(vm.heap.ptr_to_raw(proto)
                                            as *const ibex_heap::ObjectCell))
                                            .header
                                            .extra
                                    };
                                    let op_pr = unsafe {
                                        (*(vm.heap.ptr_to_raw(proto)
                                            as *const ibex_heap::ObjectCell))
                                            .proto
                                    };
                                    op_pr.is_null() && vm.shapes.lookup(op_sh, atom).is_none()
                                });
                            if proto_absent {
                                let key_ptr = raw_key.as_ptr().unwrap();
                                crate::pic_cache::record_by_val_get(
                                    vm,
                                    sh,
                                    key_ptr,
                                    crate::abi::PIC_ABSENT << 24,
                                    0,
                                );
                            }
                        }
                        return Ok(Value::FALSE);
                    }
                }
            }
            let mut scope = vm.root_scope();
            let h_raw_obj = scope.root(raw_obj);
            let obj = if id == BuiltinId::ObjectHasOwn {
                let ro = scope.get(h_raw_obj);
                crate::es2024_ops::to_object(scope.vm(), ro)?
            } else {
                Value::UNDEFINED
            };
            let h_obj = scope.root(obj);
            let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), raw_key)?;
            let ov = if id == BuiltinId::ObjectHasOwn {
                scope.get(h_obj)
            } else {
                let tv = scope.get(h_raw_obj);
                let o = crate::es2024_ops::to_object(scope.vm(), tv)?;
                scope.set(h_obj, o);
                o
            };
            if crate::proxy::is_proxy(scope.vm_ref(), ov) {
                let d =
                    crate::proxy::proxy_get_own_prop_desc(scope.vm(), ov.as_ptr().unwrap(), atom)?;
                return Ok(Value::from_bool(!d.is_undefined()));
            }
            let k_val = if let Some(sym) = scope.vm_ref().roots.atoms.symbol_for_atom(atom) {
                Value::from_symbol(sym)
            } else {
                Value::from_string(
                    scope
                        .vm()
                        .get_atom_str_cell(atom)
                        .map_err(|_| scope.vm().make_range_error("oom"))?,
                )
            };
            let ov = scope.get(h_obj);
            Ok(Value::from_bool(crate::descriptor::has_own_property(
                scope.vm(),
                ov,
                k_val,
            )))
        }
        BuiltinId::ObjectProtoToString => {
            crate::object_es2024::builtin_object_proto_to_string(vm, this_val)
        }
        BuiltinId::ObjectProtoValueOf => crate::es2024_ops::to_object(vm, this_val),
        BuiltinId::TypedArrayValues => {
            let _ = crate::typed_array::require_typed_array(vm, this_val, "values")?;
            crate::iter_ops::make_iterator_obj(vm, crate::vm::IterKind::ArrayValues, this_val)
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::TypedArrayKeys => {
            let _ = crate::typed_array::require_typed_array(vm, this_val, "keys")?;
            crate::iter_ops::make_iterator_obj(vm, crate::vm::IterKind::ArrayKeys, this_val)
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::TypedArrayEntries => {
            let _ = crate::typed_array::require_typed_array(vm, this_val, "entries")?;
            crate::iter_ops::make_iterator_obj(vm, crate::vm::IterKind::ArrayEntries, this_val)
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::SetFunctionName => crate::object_es2024::builtin_set_function_name(
            vm,
            arg0,
            arg1,
            args.get(2).copied().unwrap_or(Value::UNDEFINED),
        ),
        BuiltinId::ArrayToString => {
            let mut scope = vm.root_scope();
            let obj = crate::es2024_ops::to_object(scope.vm(), this_val)?;
            let h_obj = scope.root(obj);
            let a_join = scope.vm().roots.atoms.intern("join");
            let func = crate::object::get_prop_result(scope.vm(), obj, a_join, None)?;
            let ov = scope.get(h_obj);
            if crate::proxy::is_callable(scope.vm_ref(), func) {
                scope.vm().call_value(func, ov, &[])
            } else {
                crate::object_es2024::builtin_object_proto_to_string(scope.vm(), ov)
            }
        }
        BuiltinId::CacheTemplateObject => {
            crate::object_es2024::builtin_cache_template_object(vm, arg0, args.get(1).copied())
        }

        // Array builtins
        BuiltinId::ArrayCtor => {
            if args.len() == 1 && arg0.is_number() {
                let n = arg0.as_f64_unchecked();
                if n >= 0.0 && (n as u32 as f64) == n {
                    let arr = alloc_array(vm, (n as usize).min(64), ElementsKind::HoleyValues)
                        .map_err(|_| vm.make_range_error("oom"))?;
                    array_set_length(vm, arr, n as u32).map_err(|_| vm.make_range_error("oom"))?;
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
        BuiltinId::ArrayIsArray => Ok(Value::from_bool(crate::es2024_wave2::is_array_es2024(
            vm, arg0,
        )?)),
        BuiltinId::ArrayFrom => crate::es2024_wave2::builtin_array_from_es2024(vm, this_val, args),
        BuiltinId::ArrayPush => crate::array_generic::builtin_array_push(vm, this_val, args),
        BuiltinId::ArrayPop => crate::array_generic::builtin_array_pop(vm, this_val),
        BuiltinId::ArrayShift => crate::array_generic::builtin_array_shift(vm, this_val),
        BuiltinId::ArraySlice => crate::array_generic::builtin_array_slice(vm, this_val, args),
        BuiltinId::ArrayJoin => crate::array_generic::builtin_array_join(vm, this_val, args),
        BuiltinId::ArrayIndexOf => {
            crate::array_generic::builtin_array_index_of_or_includes(vm, false, this_val, args)
        }
        BuiltinId::ArrayIncludes => {
            crate::array_generic::builtin_array_index_of_or_includes(vm, true, this_val, args)
        }
        // @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — RootScope in re-entrant array callbacks
        BuiltinId::ArrayMap => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::Map,
            this_val,
            args,
        ),
        BuiltinId::ArrayFilter => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::Filter,
            this_val,
            args,
        ),
        BuiltinId::ArrayForEach => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::ForEach,
            this_val,
            args,
        ),
        BuiltinId::ArraySome => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::Some,
            this_val,
            args,
        ),
        BuiltinId::ArrayEvery => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::Every,
            this_val,
            args,
        ),
        BuiltinId::ArrayFind => crate::array_generic::builtin_array_iter(
            vm,
            crate::array_generic::IterOp::Find,
            this_val,
            args,
        ),
        BuiltinId::ArrayReduce => {
            crate::array_generic::builtin_array_reduce(vm, false, this_val, args)
        }
        BuiltinId::ArrayConcat => crate::es2024_wave2::builtin_array_concat(vm, this_val, args),
        BuiltinId::ArrayReverse => crate::array_generic::builtin_array_reverse(vm, this_val),
        BuiltinId::ArrayFill => crate::array::builtin_array_fill(vm, this_val, args),
        BuiltinId::ArraySort => crate::array_generic::builtin_array_sort(vm, this_val, args),

        // String builtins
        BuiltinId::StringCtor => crate::string_es2024::builtin_string_ctor(vm, args),
        BuiltinId::StringFromCharCode => {
            crate::string_es2024::builtin_string_from_char_code(vm, args)
        }
        BuiltinId::StringSlice => crate::string_ops::string_slice(vm, this_val, arg0, arg1, true),
        BuiltinId::StringSubstring => {
            crate::string_ops::string_slice(vm, this_val, arg0, arg1, false)
        }
        BuiltinId::StringSubstr => crate::string_ops::string_substr(vm, this_val, arg0, arg1),
        BuiltinId::StringIndexOf => {
            crate::string_es2024::builtin_string_index_of(vm, this_val, arg0, arg1)
        }
        BuiltinId::StringIncludes => {
            crate::string_es2024::builtin_string_includes(vm, this_val, arg0, arg1)
        }
        BuiltinId::StringStartsWith => {
            crate::string_ops::string_starts_with(vm, this_val, arg0, arg1)
        }
        BuiltinId::StringEndsWith => crate::string_ops::string_ends_with(vm, this_val, arg0, arg1),
        BuiltinId::StringSplit => {
            crate::regexp_es2024::builtin_string_split(vm, this_val, arg0, arg1)
        }
        BuiltinId::StringTrim => crate::string_ops::string_trim(vm, this_val),
        BuiltinId::StringToLower => crate::string_ops::string_to_lower(vm, this_val),
        BuiltinId::StringToUpper => crate::string_ops::string_to_upper(vm, this_val),
        BuiltinId::StringCharAt => crate::string_ops::string_char_at(vm, this_val, arg0),
        BuiltinId::StringCharCodeAt => crate::string_ops::string_char_code_at(vm, this_val, arg0),
        BuiltinId::StringRepeat => crate::string_es2024::builtin_string_repeat(vm, this_val, arg0),
        BuiltinId::StringReplace => {
            crate::string_es2024::builtin_string_replace(vm, this_val, args)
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
        BuiltinId::NumberIsFinite => Ok(Value::from_bool(
            arg0.as_f64().is_some_and(|n| n.is_finite()),
        )),
        BuiltinId::NumberIsInteger => Ok(Value::from_bool(
            arg0.as_f64()
                .is_some_and(|n| n.is_finite() && n.trunc() == n),
        )),
        BuiltinId::NumberIsSafeInteger => Ok(Value::from_bool(arg0.as_f64().is_some_and(|n| {
            n.is_finite() && n.trunc() == n && n.abs() <= 9_007_199_254_740_991.0
        }))),
        BuiltinId::NumberToFixed => {
            crate::es2024_wave2::builtin_number_to_fixed(vm, this_val, arg0)
        }
        BuiltinId::NumberToString => {
            crate::es2024_wave2::builtin_number_to_string(vm, this_val, arg0)
        }
        BuiltinId::BooleanCtor => {
            let b = unsafe { value_to_bool(vm.heap.cage_base(), arg0) };
            Ok(Value::from_bool(b))
        }

        // Math
        BuiltinId::MathAbs => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.abs())),
        BuiltinId::MathFloor => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.floor())),
        BuiltinId::MathCeil => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.ceil())),
        BuiltinId::MathRound => {
            let x = crate::coerce::to_number(vm, arg0)?;
            let r = if x.is_nan()
                || x.is_infinite()
                || x == 0.0
                || x.abs() >= 4_503_599_627_370_496.0
            {
                x
            } else if x > 0.0 && x < 0.5 {
                0.0
            } else if (-0.5..0.0).contains(&x) {
                -0.0
            } else {
                let f = x.floor();
                if x - f >= 0.5 { f + 1.0 } else { f }
            };
            Ok(Value::from_f64(r))
        }
        BuiltinId::MathTrunc => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.trunc())),
        BuiltinId::MathSqrt => Ok(Value::from_f64(crate::coerce::to_number(vm, arg0)?.sqrt())),
        BuiltinId::MathPow => {
            let saved = vm.push_root(arg1);
            let a = crate::coerce::to_number(vm, arg0);
            let b_val = vm.root_at(saved);
            vm.pop_roots(saved);
            let a = a?;
            let b = crate::coerce::to_number(vm, b_val)?;
            let r = if b.is_nan() {
                f64::NAN
            } else if b == 0.0 {
                1.0
            } else if a.abs() == 1.0 && b.is_infinite() {
                f64::NAN
            } else {
                a.powf(b)
            };
            Ok(Value::from_f64(r))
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
            let r =
                ((x.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 11) as f64) * (1.0 / 9007199254740992.0);
            Ok(Value::from_f64(r))
        }
        BuiltinId::MathMin | BuiltinId::MathMax => {
            let is_min = id == BuiltinId::MathMin;
            let saved = vm.roots.handles.len();
            for &a in args {
                vm.push_root(a);
            }
            let mut m = if is_min {
                f64::INFINITY
            } else {
                f64::NEG_INFINITY
            };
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
            Ok(if saw_nan {
                Value::NAN
            } else {
                Value::from_f64(m)
            })
        }

        // JSON
        BuiltinId::JsonParse => {
            let r_rev = vm.push_root(arg1);
            let src_val = if arg0.is_string() {
                arg0
            } else {
                let prim = if arg0.is_object() {
                    crate::coerce::to_primitive(vm, arg0, crate::coerce::PrimHint::String)
                        .inspect_err(|_| vm.pop_roots(r_rev))?
                } else {
                    arg0
                };
                if prim.is_symbol() {
                    vm.pop_roots(r_rev);
                    return Err(vm.make_type_error("Cannot convert a Symbol value to a string"));
                }
                prim
            };
            let parsed = if src_val.is_string() {
                let ptr = src_val.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::StringExternal)
                    && (hdr.flags() & (ibex_heap::FLAG_TWO_BYTE | ibex_heap::FLAG_HOST_ARENA)) == 0
                {
                    let r_s = vm.push_root(src_val);
                    let (ept_handle, byte_len) = unsafe {
                        let s = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::StringExternalCell);
                        (s.ept_handle, s.byte_len as usize)
                    };
                    let (data_ptr, copy_len) = vm
                        .heap
                        .ept
                        .resolve(ept_handle, ibex_heap::EPT_KIND_STRING)
                        .map(|(p, l)| (p, byte_len.min(l)))
                        .unwrap_or((core::ptr::NonNull::dangling().as_ptr(), 0));
                    let bytes = unsafe { core::slice::from_raw_parts(data_ptr, copy_len) };
                    let res = if crate::simd::is_ascii_simd(bytes) {
                        crate::json::json_parse_bytes(vm, bytes)
                    } else {
                        let s: String = bytes.iter().map(|&b| b as char).collect();
                        crate::json::json_parse_bytes(vm, s.as_bytes())
                    };
                    vm.pop_roots(r_s);
                    res
                } else if hdr.kind() == Some(CellKind::StringInline)
                    && (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) == 0
                {
                    parse_inline_ascii_json(vm, ptr)
                } else if (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) != 0 {
                    let units = unsafe { crate::string::heap_string_to_utf16_units(&vm.heap, ptr) };
                    if crate::string::has_unpaired_surrogate(&units) {
                        crate::json::json_parse_utf16(vm, &units)
                    } else {
                        let s = unsafe { heap_string_to_rust(&vm.heap, ptr) };
                        json_parse(vm, &s)
                    }
                } else {
                    let s = unsafe { heap_string_to_rust(&vm.heap, ptr) };
                    json_parse(vm, &s)
                }
            } else {
                let s = vm.format_value(src_val);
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
        | BuiltinId::URIErrorCtor => crate::es2024_wave::builtin_error_ctor(vm, id, args),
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
            if !crate::proxy::is_callable(vm, this_val) {
                return Err(vm.make_type_error("Function.prototype.apply called on non-callable"));
            }
            if arg1.is_undefined() || arg1.is_null() {
                return vm.call_value(this_val, arg0, &[]);
            }
            if !arg1.is_object() {
                return Err(vm.make_type_error("CreateListFromArrayLike called on non-object"));
            }
            let ptr = arg1.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() == Some(CellKind::Array)
                && (hdr.meta & ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS) == 0
                && (hdr.aux() == ElementsKind::PackedDouble as u16
                    || hdr.aux() == ElementsKind::PackedValues as u16)
                && unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props.is_null() }
            {
                let len = apply_arg_count(vm, array_len(vm, ptr) as u64)?;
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
            let saved = vm.push_root(this_val);
            vm.push_root(arg0);
            let call_args = match create_list_from_array_like(vm, arg1) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            let fn_live = vm.root_at(saved);
            let this_live = vm.root_at(saved + 1);
            vm.pop_roots(saved);
            vm.call_value(fn_live, this_live, &call_args)
        }

        // ArrayBuffer & TypedArrays
        BuiltinId::ArrayBufferCtor => {
            let mut scope = vm.root_scope();
            let h_a1 = scope.root(arg1);
            let byte_len = crate::typed_array::parse_ta_index(
                scope.vm(),
                arg0,
                "Invalid array buffer length",
            )?;
            let opts = scope.get(h_a1);
            if opts.is_object() {
                let a_max = scope.vm().roots.atoms.intern("maxByteLength");
                let max_v = crate::object::get_prop_result(scope.vm(), opts, a_max, None)?;
                if !max_v.is_undefined() {
                    let max_len = crate::typed_array::parse_ta_index(
                        scope.vm(),
                        max_v,
                        "Invalid maxByteLength",
                    )?;
                    if byte_len > max_len {
                        return Err(scope
                            .vm()
                            .make_range_error("ArrayBuffer byteLength exceeds maxByteLength"));
                    }
                    let ab = crate::typed_array::alloc_resizable_array_buffer(
                        scope.vm(),
                        byte_len,
                        max_len,
                    )
                    .map_err(|_| scope.vm().make_range_error("oom"))?;
                    return Ok(Value::from_object(ab));
                }
            }
            let ab = alloc_array_buffer(scope.vm(), byte_len)
                .map_err(|_| scope.vm().make_range_error("oom"))?;
            Ok(Value::from_object(ab))
        }
        BuiltinId::ArrayBufferProtoOp => {
            crate::typed_array::builtin_array_buffer_proto_op(vm, bound_cap, this_val, args)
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
            crate::typed_array_es2024::builtin_typed_array_from_es2024(vm, this_val, args)
        }
        BuiltinId::TypedArrayOf => {
            crate::typed_array_es2024::builtin_typed_array_of_es2024(vm, this_val, args)
        }
        BuiltinId::TypedArrayAt
        | BuiltinId::TypedArrayIndexOf
        | BuiltinId::TypedArrayLastIndexOf
        | BuiltinId::TypedArrayIncludes
        | BuiltinId::TypedArrayJoin
        | BuiltinId::TypedArrayCopyWithin
        | BuiltinId::TypedArrayReverse
        | BuiltinId::TypedArraySort
        | BuiltinId::TypedArrayForEach
        | BuiltinId::TypedArrayMap
        | BuiltinId::TypedArrayFilter
        | BuiltinId::TypedArrayEvery
        | BuiltinId::TypedArraySome
        | BuiltinId::TypedArrayFind
        | BuiltinId::TypedArrayFindIndex
        | BuiltinId::TypedArrayFindLast
        | BuiltinId::TypedArrayFindLastIndex
        | BuiltinId::TypedArrayReduce
        | BuiltinId::TypedArrayReduceRight => {
            crate::typed_array_methods::dispatch(vm, id, this_val, args)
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
        BuiltinId::StringMatch => crate::regexp_es2024::builtin_string_match(vm, this_val, arg0),
        BuiltinId::StringMatchAll => {
            if bound_cap == 1 {
                crate::regexp_es2024::builtin_regexp_string_iter_next(vm, this_val)
            } else {
                crate::regexp_es2024::builtin_string_match_all(vm, this_val, arg0)
            }
        }
        BuiltinId::ArrayLastIndexOf => {
            crate::array_generic::array_last_index_of(vm, this_val, args)
        }
        BuiltinId::StringSearch => crate::regexp_es2024::builtin_string_search(vm, this_val, arg0),
        BuiltinId::BigIntCtor => crate::bigint::builtin_bigint_ctor(vm, args),
        BuiltinId::BigIntToString => {
            crate::es2024_wave::builtin_bigint_to_string(vm, this_val, arg0)
        }
        BuiltinId::PromiseCtor => crate::promise::builtin_promise_ctor(vm, args),
        BuiltinId::PromiseResolve => {
            if bound_cap == 1 {
                crate::promise::invoke_resolve_thenable_job(vm, this_val, args)
            } else {
                crate::promise_es2024::builtin_promise_resolve_es2024(vm, this_val, args)
            }
        }
        BuiltinId::PromiseReject => {
            crate::promise_es2024::builtin_promise_reject_es2024(vm, this_val, args)
        }
        BuiltinId::PromiseAll => {
            crate::promise_es2024::builtin_promise_combinator_es2024(vm, this_val, 0, args)
        }
        BuiltinId::PromiseRace => {
            crate::promise_es2024::builtin_promise_combinator_es2024(vm, this_val, 1, args)
        }
        BuiltinId::PromiseAllSettled => {
            crate::promise_es2024::builtin_promise_combinator_es2024(vm, this_val, 2, args)
        }
        BuiltinId::PromiseAny => {
            crate::promise_es2024::builtin_promise_combinator_es2024(vm, this_val, 3, args)
        }
        BuiltinId::PromiseWithResolvers => {
            crate::promise_es2024::builtin_promise_with_resolvers_es2024(vm, this_val)
        }
        BuiltinId::PromiseThen => {
            crate::promise_es2024::builtin_promise_then_es2024(vm, this_val, args)
        }
        BuiltinId::PromiseCatch => {
            crate::promise_es2024::builtin_promise_catch_es2024(vm, this_val, args)
        }
        BuiltinId::PromiseFinally => {
            if bound_cap != 0 {
                crate::promise::builtin_promise_finally(vm, this_val, args, bound_cap)
            } else {
                crate::promise_es2024::builtin_promise_finally_es2024(vm, this_val, args)
            }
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
        BuiltinId::WeakMapDelete => {
            crate::collections::builtin_weakmap_method(vm, this_val, args, 3)
        }
        BuiltinId::WeakSetCtor => crate::collections::builtin_weakset_ctor(vm, args),
        BuiltinId::WeakSetAdd => crate::collections::builtin_weakset_method(vm, this_val, args, 0),
        BuiltinId::WeakSetHas => crate::collections::builtin_weakset_method(vm, this_val, args, 1),
        BuiltinId::WeakSetDelete => {
            crate::collections::builtin_weakset_method(vm, this_val, args, 2)
        }
        BuiltinId::WeakRefCtor => crate::weakref::builtin_weakref_ctor(vm, args),
        BuiltinId::WeakRefDeref => crate::weakref::builtin_weakref_deref(vm, this_val),
        BuiltinId::SymbolCtor => crate::collections::builtin_symbol_ctor(vm, args),
        BuiltinId::SymbolFor => crate::collections::builtin_symbol_for(vm, args),
        BuiltinId::SymbolKeyFor => crate::collections::builtin_symbol_key_for(vm, args),
        BuiltinId::SymbolToString => {
            crate::object_es2024::builtin_symbol_proto_to_string(vm, this_val)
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
        BuiltinId::ReflectConstruct => crate::collections::builtin_reflect(vm, 7, args),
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
        BuiltinId::CallSuper => crate::modules_rt::builtin_call_super(vm, args),
        BuiltinId::CallSuperSpread => crate::modules_rt::builtin_call_super_spread(vm, args),
        BuiltinId::CallArgc => crate::modules_rt::builtin_call_argc(vm),
        BuiltinId::CallSuperForward => crate::modules_rt::builtin_call_super_forward(vm, args),
        BuiltinId::ObjectRest => crate::iter_ops::builtin_object_rest(vm, args),
        BuiltinId::IsFastArray => Ok(crate::iter_ops::builtin_is_fast_array(vm, args)),
        BuiltinId::IteratorNext => crate::iter_ops::step_iterator_obj(vm, this_val),
        BuiltinId::RegExpLitTest => crate::iter_ops::builtin_regexp_lit_test(vm, args),
        BuiltinId::ArrayAppendIterable => crate::iter_ops::builtin_array_append_iterable(vm, args),
        BuiltinId::ObjectDefineProps => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            let props = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            crate::descriptor::builtin_define_properties(vm, obj, props)
        }
        BuiltinId::ObjectGetOwnPropDescs => {
            let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
            crate::es2024_wave2::builtin_get_own_property_descriptors(vm, obj)
        }
        BuiltinId::ArrayBufferSlice => {
            crate::typed_array::builtin_array_buffer_slice(vm, this_val, args)
        }
        BuiltinId::HardenExportGraph => crate::lockdown::builtin_harden_export_graph(vm, args),
        BuiltinId::CreateDataProperty => builtin_create_data_property(vm, args),
        BuiltinId::CopyDataProperties => builtin_copy_data_properties(vm, args),
        BuiltinId::AwaitPromiseThen => crate::promise_es2024::builtin_await_promise_then(vm, args),
        BuiltinId::AsyncFromSyncFulfill => {
            crate::promise_es2024::builtin_async_from_sync_fulfill(vm, args, bound_cap)
        }
        BuiltinId::BooleanToString | BuiltinId::FunctionToString | BuiltinId::GetNewTarget => {
            crate::intrinsics::dispatch_proto_misc(vm, id, this_val)
        }
        BuiltinId::ObjectProtoPropertyIsEnumerable
        | BuiltinId::TypedArrayCtor
        | BuiltinId::TypedArrayBufferGetter
        | BuiltinId::TypedArrayByteLengthGetter
        | BuiltinId::TypedArrayByteOffsetGetter
        | BuiltinId::TypedArrayLengthGetter
        | BuiltinId::NumberValueOf
        | BuiltinId::BooleanValueOf
        | BuiltinId::StringValueOf
        | BuiltinId::ThrowTypeErrorAccessor
        | BuiltinId::TagArgumentsObj
        | BuiltinId::SetGeneratorProto => {
            crate::es2024_ops::dispatch_es2024(vm, id, this_val, args)
        }
        #[cfg(feature = "web-apis")]
        BuiltinId::WebApi => crate::web_apis::dispatch_web_api(vm, bound_cap, this_val, args),
        other => crate::builtins_extra::call_builtin_extra(vm, other, this_val, args),
    }
}

/// Builtin 571 (`CreateDataProperty(obj, key, val)`): ES2024 §7.3.6 `CreateDataPropertyOrThrow`.
/// Used by object-literal lowering so property definitions never invoke inherited setters or
/// fail on inherited non-writable properties (e.g. `{ __proto__: new String("a"), length: 1 }`).
/// Enforces frozen / immutable-proto / non-extensible / non-configurable invariants so crafted
/// `.ibc` calls cannot bypass object integrity.
fn builtin_create_data_property(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let obj = args.first().copied().unwrap_or(Value::UNDEFINED);
    let key = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let val = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    if !obj.is_object() {
        return Err(vm.make_type_error("CreateDataProperty called on non-object"));
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let h_key = scope.root(key);
    let h_val = scope.root(val);
    let key_live = scope.get(h_key);
    let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key_live)?;
    let o_live = scope.get(h_obj);
    let k_live = scope.get(h_key);
    let v_live = scope.get(h_val);
    create_data_property_by_atom(scope.vm(), o_live, Some(k_live), atom, v_live)
}

/// Core ES2024 §7.3.6 `CreateDataPropertyOrThrow(obj, atom, val)`.
fn create_data_property_by_atom(
    vm: &mut Vm,
    obj: Value,
    key_val: Option<Value>,
    atom: u32,
    val: Value,
) -> Result<Value, Value> {
    if !obj.is_object() {
        return Err(vm.make_type_error("CreateDataProperty called on non-object"));
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let h_key = key_val.map(|k| scope.root(k));
    let h_val = scope.root(val);
    let obj_live = scope.get(h_obj);
    let ptr = obj_live.as_ptr().unwrap();
    let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Object)
        && !hdr.is_frozen_cell()
        && !scope.vm_ref().shapes.is_frozen(hdr.extra)
        && !scope.vm_ref().shapes.is_immutable_proto(hdr.extra)
        && !scope.vm_ref().shapes.is_dict(hdr.extra)
        && crate::es2024_ops::boxed_string_key(scope.vm_ref(), obj_live, atom).is_none()
    {
        let shape_id = hdr.extra;
        let is_proto = scope.vm_ref().shapes.is_proto(shape_id);
        let existing = scope.vm_ref().shapes.lookup(shape_id, atom);
        if let Some(desc) = existing {
            if (desc.attrs & crate::shape::PROP_CONFIGURABLE) == 0 {
                return Err(scope.vm().make_type_error("Cannot redefine property"));
            }
            if desc.attrs == crate::shape::PROP_DEFAULT {
                let v_live = scope.get(h_val);
                crate::object::put_own_prop_unchecked(scope.vm(), ptr, atom, v_live)
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                if is_proto {
                    scope.vm().shapes.bump_proto_epoch();
                    scope.vm().sync_epoch_and_caches();
                } else if let Some(hk) = h_key
                    && scope.get(hk).is_string()
                    && desc.slot <= 0x007f_ffff
                {
                    let key_ptr = scope.get(hk).as_ptr().unwrap();
                    let vm_mut = scope.vm();
                    // @ref LLP 0007.020#21-dict-shape-op_put_by_id--op_get_by_id--createdataproperty571-dispatch_objincc-dispatch_collc-pic_cachers-builtinsrs — cache PROP_DEFAULT overwrite in by_val_put using absolute slot (bit 23)
                    crate::pic_cache::record_by_val_put(
                        vm_mut,
                        shape_id,
                        key_ptr,
                        (crate::abi::PIC_OWN_INLINE << 24) | 0x0080_0000 | desc.slot,
                        0,
                    );
                }
                return Ok(scope.get(h_obj));
            }
        } else if scope.vm_ref().shapes.is_non_extensible(shape_id) {
            return Err(scope
                .vm()
                .make_type_error("Cannot define property, object is not extensible"));
        } else {
            let icap = hdr.aux() as u32;
            let v_live = scope.get(h_val);
            let proto = unsafe {
                (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ibex_heap::ObjectCell)).proto
            };
            let can_cache_add = !is_proto
                && atom != scope.vm_ref().wk.proto_key
                && h_key.is_some_and(|hk| scope.get(hk).is_string())
                && {
                    let vm_r = scope.vm_ref();
                    let mut cur = proto;
                    let mut clean = true;
                    for _ in 0..32 {
                        if cur.is_null() {
                            break;
                        }
                        let craw = vm_r.heap.ptr_to_raw(cur);
                        let chdr = unsafe { *(craw as *const CellHeader) };
                        if chdr.kind() != Some(CellKind::Object)
                            || vm_r.shapes.lookup(chdr.extra, atom).is_some()
                            || crate::es2024_ops::boxed_string_key(
                                vm_r,
                                Value::from_object(cur),
                                atom,
                            )
                            .is_some()
                        {
                            clean = false;
                            break;
                        }
                        cur = unsafe { (*(craw as *const ibex_heap::ObjectCell)).proto };
                    }
                    clean && cur.is_null()
                };
            crate::object::put_own_prop_unchecked(scope.vm(), ptr, atom, v_live)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            if is_proto {
                scope.vm().shapes.bump_proto_epoch();
                scope.vm().sync_epoch_and_caches();
            } else if can_cache_add && let Some(hk) = h_key {
                let ptr_live = scope.get(h_obj).as_ptr().unwrap();
                let key_ptr = scope.get(hk).as_ptr().unwrap();
                let new_sh = unsafe {
                    (*(scope.vm_ref().heap.ptr_to_raw(ptr_live) as *const ibex_heap::ObjectCell))
                        .header
                        .extra
                };
                if let Some(desc) = scope.vm_ref().shapes.lookup(new_sh, atom)
                    && desc.slot < 255
                    && !scope.vm_ref().shapes.is_dict(new_sh)
                {
                    let kind = if desc.slot < icap {
                        crate::abi::PIC_ADD_INLINE
                    } else {
                        crate::abi::PIC_ADD_OVERFLOW
                    };
                    let vm_mut = scope.vm();
                    crate::pic_cache::record_by_val_put(
                        vm_mut,
                        shape_id,
                        key_ptr,
                        (kind << 24) | (desc.slot & 0x007f_ffff),
                        new_sh,
                    );
                }
            }
            return Ok(scope.get(h_obj));
        }
    }
    let desc_ptr = crate::object::alloc_object_with_proto(scope.vm(), HeapPtr32::NULL, 4)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_desc = scope.root(Value::from_object(desc_ptr));
    let a_value = scope.vm().roots.atoms.intern("value");
    let a_writable = scope.vm().roots.atoms.intern("writable");
    let a_enum = scope.vm().roots.atoms.intern("enumerable");
    let a_config = scope.vm().roots.atoms.intern("configurable");
    let v_live = scope.get(h_val);
    let dp = scope.get_ptr(h_desc);
    crate::object::put_own_prop_unchecked(scope.vm(), dp, a_value, v_live)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let dp = scope.get_ptr(h_desc);
    crate::object::put_own_prop_unchecked(scope.vm(), dp, a_writable, Value::TRUE)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let dp = scope.get_ptr(h_desc);
    crate::object::put_own_prop_unchecked(scope.vm(), dp, a_enum, Value::TRUE)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let dp = scope.get_ptr(h_desc);
    crate::object::put_own_prop_unchecked(scope.vm(), dp, a_config, Value::TRUE)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let key_val = crate::proxy::key_val_from_atom(scope.vm(), atom)?;
    let o_live = scope.get(h_obj);
    let d_live = scope.get(h_desc);
    crate::descriptor::builtin_define_property(scope.vm(), o_live, key_val, d_live)
}

/// Builtin 574 (`CopyDataProperties(target, source)`): ES2024 §7.3.24 `CopyDataProperties`
/// with empty `excludedItems`, used for object-literal spread (`{ ...src }`).
/// Defines own writable/enumerable/configurable data properties via `CreateDataPropertyOrThrow`
/// without invoking existing own or inherited setters on `target`.
///
/// @ref LLP 0007.025#21-shared-assign_cache-for-copydataproperties574-and-overflow-objectassign14 — shared assign_cache population
fn builtin_copy_data_properties(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    let source = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    if !target.is_object() {
        return Err(vm.make_type_error("CopyDataProperties called on non-object"));
    }
    if source.is_null() || source.is_undefined() {
        return Ok(target);
    }
    let mut scope = vm.root_scope();
    let h_tgt = scope.root(target);
    let h_src = scope.root(source);

    if source.is_string() {
        let len = unsafe {
            crate::string::string_parts(&scope.vm_ref().heap, source.as_ptr().unwrap()).2
        };
        if len > 32 {
            scope
                .vm()
                .charge_runtime_fuel((len / 32) as u64)
                .map_err(|_| Value::UNDEFINED)?;
        }
        for i in 0..len {
            let s_ptr = scope.get_ptr(h_src);
            let ch = unsafe {
                let (bytes, two_byte, _, _) =
                    crate::string::string_parts(&scope.vm_ref().heap, s_ptr);
                if !two_byte {
                    bytes[i as usize] as u16
                } else {
                    u16::from_le_bytes([bytes[(i as usize) * 2], bytes[(i as usize) * 2 + 1]])
                }
            };
            let cp = if ch < 128 {
                scope.vm().get_ascii_char_str(ch as u8)
            } else if ch < 256 {
                scope.vm().alloc_ascii(&[ch as u8])
            } else {
                scope.vm().alloc_utf16(&[ch])
            }
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let atom = scope.vm().roots.atoms.intern(&i.to_string());
            let tgt_live = scope.get(h_tgt);
            create_data_property_by_atom(scope.vm(), tgt_live, None, atom, Value::from_string(cp))?;
        }
        return Ok(scope.get(h_tgt));
    }
    if !source.is_object() {
        return Ok(scope.get(h_tgt));
    }

    let src_ptr = scope.get_ptr(h_src);
    let tgt_ptr = scope.get_ptr(h_tgt);
    let src_hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(src_ptr) as *const CellHeader) };
    let tgt_hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(tgt_ptr) as *const CellHeader) };
    if src_ptr != tgt_ptr
        && src_hdr.kind() == Some(CellKind::Object)
        && tgt_hdr.kind() == Some(CellKind::Object)
        && !scope.vm_ref().shapes.is_dict(src_hdr.extra)
        && !scope.vm_ref().shapes.has_accessor(src_hdr.extra)
    {
        let src_sh = src_hdr.extra;
        crate::object_fast::ensure_enum_cache_charged(scope.vm(), src_sh)?;
        let (has_boxed_prim, n_str, n_sym) = {
            let cache = scope
                .vm_ref()
                .shapes
                .get(src_sh)
                .enum_cache
                .as_ref()
                .unwrap();
            (
                cache.has_boxed_prim,
                cache.str_keys.len(),
                cache.sym_keys.len(),
            )
        };
        if !has_boxed_prim {
            let total_keys = n_str.saturating_add(n_sym);
            let prop_count = scope.vm_ref().shapes.get(src_sh).prop_count as usize;
            let assign_pre = if total_keys == prop_count && total_keys > 0 && total_keys <= 8 {
                let tgt_v = scope.get(h_tgt);
                let src_p = scope.get_ptr(h_src);
                crate::pic_cache::assign_cache_precheck(scope.vm(), tgt_v, src_p, src_sh, true)
            } else {
                None
            };
            if total_keys > 32 {
                scope
                    .vm()
                    .charge_runtime_fuel((total_keys / 32) as u64)
                    .map_err(|_| Value::UNDEFINED)?;
            }
            for k in 0..total_keys {
                let (atom, slot) = {
                    let c = scope
                        .vm_ref()
                        .shapes
                        .get(src_sh)
                        .enum_cache
                        .as_ref()
                        .unwrap();
                    if k < n_str {
                        c.str_keys[k]
                    } else {
                        c.sym_keys[k - n_str]
                    }
                };
                let src_live = scope.get_ptr(h_src);
                let val = crate::object::read_own_slot(scope.vm_ref(), src_live, slot);
                let tgt_live = scope.get(h_tgt);
                create_data_property_by_atom(scope.vm(), tgt_live, None, atom, val)?;
            }
            if assign_pre.is_some() {
                let tgt_now = scope.get_ptr(h_tgt);
                crate::pic_cache::assign_cache_postrecord(
                    scope.vm(), assign_pre, tgt_now, src_sh, n_str, n_sym,
                );
            }
            return Ok(scope.get(h_tgt));
        }
    }

    // General ES2024 spec path: Proxy, Array, TypedArray, Closure, dict/accessor Object, boxed String.
    let src_live = scope.get(h_src);
    let keys_arr = crate::proxy::builtin_reflect(scope.vm(), 6, &[src_live])?;
    let h_keys = scope.root(keys_arr);
    let h_k = scope.root(Value::UNDEFINED);
    let klen = array_len(scope.vm_ref(), scope.get_ptr(h_keys));
    if klen > 32 {
        scope
            .vm()
            .charge_runtime_fuel((klen / 32) as u64)
            .map_err(|_| Value::UNDEFINED)?;
    }
    let a_enum = scope.vm().roots.atoms.intern("enumerable");
    for i in 0..klen {
        let key = array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
        scope.set(h_k, key);
        let key_live = scope.get(h_k);
        let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), key_live)?;
        let src_now = scope.get(h_src);
        let key_live = scope.get(h_k);
        let desc =
            crate::descriptor::builtin_get_own_property_descriptor(scope.vm(), src_now, key_live)?;
        if desc.is_undefined() || desc.is_null() {
            continue;
        }
        let ev = crate::object::get_prop_result(scope.vm(), desc, a_enum, None)?;
        if !unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), ev) } {
            continue;
        }
        let src_now = scope.get(h_src);
        let val = crate::object::get_prop_result(scope.vm(), src_now, atom, None)?;
        let tgt_live = scope.get(h_tgt);
        create_data_property_by_atom(scope.vm(), tgt_live, None, atom, val)?;
    }
    Ok(scope.get(h_tgt))
}

const MAX_APPLY_ARGS: usize = 262_144;

/// Check the argument count for `apply` / `Reflect.apply` / `Reflect.construct`.
/// Above `MAX_APPLY_ARGS`, or over what the register stack holds, throws `RangeError`, and
/// charges one fuel unit per argument up front.
pub(crate) fn apply_arg_count(vm: &mut Vm, len: u64) -> Result<usize, Value> {
    if len > MAX_APPLY_ARGS.min(vm.roots.reg_stack.len()) as u64 {
        return Err(vm.make_range_error("Maximum call stack size exceeded"));
    }
    vm.charge_runtime_fuel(len).map_err(|_| Value::UNDEFINED)?;
    Ok(len as usize)
}

/// ES2024 §7.3.19 `CreateListFromArrayLike(obj)`: converts an `Array`, `TypedArray`, or any
/// array-like object (`{ length, 0, 1, ... }`) into a `Vec<Value>` with GC-safe rooting.
pub(crate) fn create_list_from_array_like(
    vm: &mut Vm,
    arg_array: Value,
) -> Result<Vec<Value>, Value> {
    if !arg_array.is_object() {
        return Err(vm.make_type_error("CreateListFromArrayLike called on non-object"));
    }
    let ptr = arg_array.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Array)
            if (hdr.meta & ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS) == 0
                && (hdr.aux() == ElementsKind::PackedDouble as u16
                    || hdr.aux() == ElementsKind::PackedValues as u16)
                && unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props.is_null() } =>
        {
            let len = apply_arg_count(vm, array_len(vm, ptr) as u64)?;
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(array_get(vm, ptr, i));
            }
            Ok(out)
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::TypedArrayCell) };
            let len = apply_arg_count(
                vm,
                crate::typed_array::typed_array_effective_len(vm, ta) as u64,
            )?;
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(crate::typed_array::typed_array_get(vm, ptr, i));
            }
            Ok(out)
        }
        _ => {
            let r_arr = vm.push_root(arg_array);
            let len_atom = vm.roots.atoms.intern("length");
            let arr_live = vm.root_at(r_arr);
            let len_val = match crate::object::get_prop_result(vm, arr_live, len_atom, None) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(r_arr);
                    return Err(e);
                }
            };
            let n = value_to_number(vm, len_val);
            let raw_len = if n.is_nan() || n <= 0.0 {
                0u64
            } else if n >= u64::MAX as f64 {
                u64::MAX
            } else {
                n as u64
            };
            let len = match apply_arg_count(vm, raw_len) {
                Ok(l) => l,
                Err(e) => {
                    vm.pop_roots(r_arr);
                    return Err(e);
                }
            };
            let base_roots = r_arr + 1;
            for i in 0..len {
                let atom = vm.roots.atoms.intern(&i.to_string());
                let arr_now = vm.root_at(r_arr);
                let elem = match crate::object::get_prop_result(vm, arr_now, atom, None) {
                    Ok(v) => v,
                    Err(e) => {
                        vm.pop_roots(r_arr);
                        return Err(e);
                    }
                };
                vm.push_root(elem);
            }
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                out.push(vm.root_at(base_roots + i));
            }
            vm.pop_roots(r_arr);
            Ok(out)
        }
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
