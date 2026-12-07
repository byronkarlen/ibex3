//! ES2024 Test262 burndown Wave E1: spec `parseInt`, `Number.prototype.{toFixed,toString}`,
//! generic `Date.prototype.toJSON`, full ES2024 `Object.assign` (including primitives, strings,
//! Symbol keys, and Proxy traps), and `to_property_key_atom`.

use crate::array::{array_get, array_has, array_len};
use crate::coerce::{PrimHint, to_number, to_primitive, to_string_val};
use crate::es2024_ops::{to_object, unbox_primitive};
use crate::object::{get_prop_result, put_prop_with_ic};
use crate::string::{js_f64_to_radix_string, js_f64_to_string, string_parts};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind};
use ibex_value::Value;

/// Fallible ES2024 `ToPropertyKey(argument)` returning an interned atom (supporting Symbols and
/// propagating abrupt `toPrimitive` / `toString` completions).
pub fn to_property_key_atom(vm: &mut Vm, key: Value) -> Result<u32, Value> {
    if let Some(sym) = key.as_symbol() {
        return Ok(vm.roots.atoms.intern_symbol(sym));
    }
    if key.is_string() {
        return Ok(unsafe { vm.roots.atoms.intern_heap_string(&vm.heap, key.as_ptr().unwrap()) });
    }
    if !key.is_object() {
        if let Some(d) = key.as_f64() {
            let i = d as i32;
            if (i as f64) == d {
                let mut buf = [0u8; 12];
                let mut pos = buf.len();
                let mut n = i.unsigned_abs();
                loop {
                    pos -= 1;
                    buf[pos] = b'0' + (n % 10) as u8;
                    n /= 10;
                    if n == 0 {
                        break;
                    }
                }
                if i < 0 {
                    pos -= 1;
                    buf[pos] = b'-';
                }
                let s = unsafe { core::str::from_utf8_unchecked(&buf[pos..]) };
                return Ok(vm.roots.atoms.intern(s));
            }
        }
        let s = vm.format_value(key);
        return Ok(vm.roots.atoms.intern(&s));
    }
    let prim = to_primitive(vm, key, PrimHint::String)?;
    if let Some(sym) = prim.as_symbol() {
        return Ok(vm.roots.atoms.intern_symbol(sym));
    }
    if prim.is_string() {
        return Ok(unsafe { vm.roots.atoms.intern_heap_string(&vm.heap, prim.as_ptr().unwrap()) });
    }
    let s = to_string_val(vm, prim)?;
    Ok(vm.roots.atoms.intern(&s))
}

fn is_js_ws(c: char) -> bool {
    matches!(
        c,
        '\u{0009}'
            | '\u{000A}'
            | '\u{000B}'
            | '\u{000C}'
            | '\u{000D}'
            | '\u{0020}'
            | '\u{00A0}'
            | '\u{1680}'
            | '\u{2000}'..='\u{200A}'
            | '\u{2028}'
            | '\u{2029}'
            | '\u{202F}'
            | '\u{205F}'
            | '\u{3000}'
            | '\u{FEFF}'
    )
}

/// ES2024 §19.2.5 `parseInt(string, radix)`
pub(crate) fn builtin_parse_int(vm: &mut Vm, arg0: Value, arg1: Value) -> Result<Value, Value> {
    let r_arg1 = vm.push_root(arg1);
    let input = to_string_val(vm, arg0).inspect_err(|_| vm.pop_roots(r_arg1))?;
    let arg1_live = vm.root_at(r_arg1);
    vm.pop_roots(r_arg1);

    let trimmed = input.trim_start_matches(is_js_ws);
    let (sign, rest) = if let Some(r) = trimmed.strip_prefix('-') {
        (-1.0_f64, r)
    } else if let Some(r) = trimmed.strip_prefix('+') {
        (1.0_f64, r)
    } else {
        (1.0_f64, trimmed)
    };

    let mut r_i32 = if arg1_live.is_undefined() {
        0i32
    } else {
        crate::object::to_int32(to_number(vm, arg1_live)?)
    };
    let mut strip_prefix = true;
    if r_i32 != 0 {
        if !(2..=36).contains(&r_i32) {
            return Ok(Value::NAN);
        }
        if r_i32 != 16 {
            strip_prefix = false;
        }
    } else {
        r_i32 = 10;
    }

    let mut s = rest;
    if strip_prefix && (s.starts_with("0x") || s.starts_with("0X")) {
        s = &s[2..];
        r_i32 = 16;
    }

    let radix = r_i32 as u32;
    let mut count = 0usize;
    for b in s.bytes() {
        let d = match b {
            b'0'..=b'9' => (b - b'0') as u32,
            b'a'..=b'z' => (b - b'a' + 10) as u32,
            b'A'..=b'Z' => (b - b'A' + 10) as u32,
            _ => break,
        };
        if d >= radix {
            break;
        }
        count += 1;
    }
    if count == 0 {
        return Ok(Value::NAN);
    }

    let digits = &s[..count];
    // For radix 10 use Rust's exact decimal parser (correctly rounds >53-bit integers to nearest f64).
    let mag = if radix == 10 {
        digits.parse::<f64>().unwrap_or(f64::INFINITY)
    } else {
        // Exact accumulation in u128 up to overflow, then f64 scaling.
        let mut acc_f = 0.0_f64;
        let rad_f = radix as f64;
        let mut exact_u: u128 = 0;
        let mut exact = true;
        for b in digits.bytes() {
            let d = match b {
                b'0'..=b'9' => (b - b'0') as u32,
                b'a'..=b'z' => (b - b'a' + 10) as u32,
                _ => (b - b'A' + 10) as u32,
            };
            if exact {
                if let Some(next) = exact_u.checked_mul(radix as u128).and_then(|v| v.checked_add(d as u128)) {
                    exact_u = next;
                } else {
                    exact = false;
                    acc_f = (exact_u as f64) * rad_f + (d as f64);
                }
            } else {
                acc_f = acc_f * rad_f + (d as f64);
            }
        }
        if exact { exact_u as f64 } else { acc_f }
    };
    Ok(Value::from_f64(sign * mag))
}

fn require_number_value(vm: &mut Vm, this: Value, method: &str) -> Result<f64, Value> {
    if let Some(n) = this.as_f64() {
        return Ok(n);
    }
    if let Some(prim) = unbox_primitive(vm, this)
        && let Some(n) = prim.as_f64()
    {
        return Ok(n);
    }
    Err(vm.make_type_error(&format!("{method} requires a Number")))
}

fn to_integer_or_inf(vm: &mut Vm, v: Value) -> Result<f64, Value> {
    let n = to_number(vm, v)?;
    if n.is_nan() || n == 0.0 {
        Ok(0.0)
    } else if n.is_infinite() {
        Ok(n)
    } else {
        Ok(n.trunc())
    }
}

/// ES2024 §21.1.3.3 `Number.prototype.toFixed(fractionDigits)`
pub(crate) fn builtin_number_to_fixed(vm: &mut Vm, this: Value, arg0: Value) -> Result<Value, Value> {
    let x = require_number_value(vm, this, "Number.prototype.toFixed")?;
    let f = if arg0.is_undefined() {
        0.0
    } else {
        to_integer_or_inf(vm, arg0)?
    };
    if !(0.0..=100.0).contains(&f) {
        return Err(vm.make_range_error("toFixed() digits argument must be between 0 and 100"));
    }
    if !x.is_finite() || x.abs() >= 1e21 {
        let s = js_f64_to_string(x);
        let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(sp));
    }
    let d = f as usize;
    let s = if x == 0.0 {
        if d == 0 {
            "0".to_owned()
        } else {
            format!("0.{}", "0".repeat(d))
        }
    } else {
        format!("{x:.d$}")
    };
    let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(sp))
}

/// ES2024 §21.1.3.6 `Number.prototype.toString(radix)`
pub(crate) fn builtin_number_to_string(vm: &mut Vm, this: Value, arg0: Value) -> Result<Value, Value> {
    let x = require_number_value(vm, this, "Number.prototype.toString")?;
    let radix = if arg0.is_undefined() {
        10u32
    } else {
        let r = to_integer_or_inf(vm, arg0)?;
        if !(2.0..=36.0).contains(&r) {
            return Err(vm.make_range_error("toString() radix must be between 2 and 36"));
        }
        r as u32
    };
    let s = if radix == 10 {
        js_f64_to_string(x)
    } else {
        js_f64_to_radix_string(x, radix)
    };
    let sp = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(sp))
}

/// ES2024 §21.4.4.37 generic `Date.prototype.toJSON(key)`
pub(crate) fn builtin_date_to_json(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    let obj = to_object(vm, this)?;
    let r_obj = vm.push_root(obj);
    let tv = to_primitive(vm, vm.root_at(r_obj), PrimHint::Number)
        .inspect_err(|_| vm.pop_roots(r_obj))?;
    if let Some(n) = tv.as_f64()
        && !n.is_finite()
    {
        vm.pop_roots(r_obj);
        return Ok(Value::NULL);
    }
    let a_iso = vm.roots.atoms.intern("toISOString");
    let to_iso = get_prop_result(vm, vm.root_at(r_obj), a_iso, None)
        .inspect_err(|_| vm.pop_roots(r_obj))?;
    let res = vm.call_value(to_iso, vm.root_at(r_obj), &[]);
    vm.pop_roots(r_obj);
    res
}

/// ES2024 §20.1.2.1 `Object.assign(target, ...sources)`
pub(crate) fn builtin_object_assign(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_srcs = scope.root_slice(if args.len() > 1 { &args[1..] } else { &[] });
    let tgt = to_object(scope.vm(), arg0)?;
    let h_tgt = scope.root(tgt);

    for si in 0..scope.slice_len(h_srcs) {
        let src = scope.slice_get(h_srcs, si);
        if src.is_null() || src.is_undefined() {
            continue;
        }
        if src.is_string() {
            let s_rust = unsafe {
                crate::string::heap_string_to_rust(
                    &scope.vm_ref().heap,
                    src.as_ptr().unwrap(),
                )
            };
            let units: Vec<u16> = s_rust.encode_utf16().collect();
            for (i, u) in units.into_iter().enumerate() {
                let ch = String::from_utf16_lossy(&[u]);
                let ch_ptr = scope
                    .vm()
                    .alloc_str(&ch)
                    .map_err(|_| scope.vm().make_range_error("oom"))?;
                let atom = scope.vm().roots.atoms.intern(&i.to_string());
                let tgt_live = scope.get(h_tgt);
                put_prop_with_ic(scope.vm(), tgt_live, atom, Value::from_string(ch_ptr), None)?;
            }
            continue;
        }
        if !src.is_object() {
            continue;
        }
        let sp = src.as_ptr().unwrap();
        let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(sp) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Proxy) => {
                let own_arr = crate::proxy::proxy_own_keys(scope.vm(), sp)?;
                let h_keys = scope.root(own_arr);
                let klen = array_len(scope.vm_ref(), scope.get_ptr(h_keys));
                for ki in 0..klen {
                    let key_val = array_get(scope.vm_ref(), scope.get_ptr(h_keys), ki);
                    let atom = to_property_key_atom(scope.vm(), key_val)?;
                    let src_v = scope.slice_get(h_srcs, si);
                    let desc = crate::proxy::proxy_get_own_prop_desc(
                        scope.vm(),
                        src_v.as_ptr().unwrap(),
                        atom,
                    )?;
                    if desc.is_undefined() {
                        continue;
                    }
                    let a_enum = scope.vm().roots.atoms.intern("enumerable");
                    let ev = get_prop_result(scope.vm(), desc, a_enum, None)?;
                    if !unsafe { crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), ev) } {
                        continue;
                    }
                    let src_v = scope.slice_get(h_srcs, si);
                    let v = get_prop_result(scope.vm(), src_v, atom, None)?;
                    let tgt_live = scope.get(h_tgt);
                    put_prop_with_ic(scope.vm(), tgt_live, atom, v, None)?;
                }
            }
            Some(CellKind::Object) => {
                let (tv, sv) = (scope.get(h_tgt), scope.slice_get(h_srcs, si));
                let r_t = scope.vm().push_root(tv);
                let r_s = scope.vm().push_root(sv);
                let handled = crate::object_fast::fast_object_assign_object(scope.vm(), r_t, r_s)
                    .inspect_err(|_| scope.vm().pop_roots(r_t))?;
                scope.vm().pop_roots(r_t);
                if handled { continue; }
                assign_from_props_cell(&mut scope, h_tgt, h_srcs, si)?;
            }
            Some(CellKind::Array) => {
                for i in 0..array_len(scope.vm_ref(), sp) {
                    let src_live = scope.slice_get(h_srcs, si).as_ptr().unwrap();
                    if !array_has(scope.vm_ref(), src_live, i) { continue; }
                    let v = array_get(scope.vm_ref(), src_live, i);
                    let atom = scope.vm().roots.atoms.intern(&i.to_string());
                    let tgt_live = scope.get(h_tgt);
                    put_prop_with_ic(scope.vm(), tgt_live, atom, v, None)?;
                }
                assign_from_props_cell(&mut scope, h_tgt, h_srcs, si)?;
            }
            Some(CellKind::TypedArray) => {
                let len = unsafe {
                    crate::typed_array::typed_array_effective_len(
                        scope.vm_ref(),
                        &*(scope.vm_ref().heap.ptr_to_raw(sp) as *const ibex_heap::TypedArrayCell),
                    )
                };
                for i in 0..len {
                    let src_live = scope.slice_get(h_srcs, si).as_ptr().unwrap();
                    let v = crate::typed_array::typed_array_get_val(scope.vm(), src_live, i)?;
                    let atom = scope.vm().roots.atoms.intern(&i.to_string());
                    let tgt_live = scope.get(h_tgt);
                    put_prop_with_ic(scope.vm(), tgt_live, atom, v, None)?;
                }
                assign_from_props_cell(&mut scope, h_tgt, h_srcs, si)?;
            }
            _ => assign_from_props_cell(&mut scope, h_tgt, h_srcs, si)?,
        }
    }
    Ok(scope.get(h_tgt))
}

fn assign_from_props_cell<'s>(
    scope: &mut crate::root::RootScope<'_>,
    h_tgt: crate::root::Handle<'s>,
    h_srcs: crate::root::HandleSlice<'s>,
    si: usize,
) -> Result<(), Value> {
    let sp_now = scope.slice_get(h_srcs, si).as_ptr().unwrap();
    let props_init = crate::object_es2024::aux_props_of(scope.vm_ref(), sp_now);
    if props_init.is_null() { return Ok(()); }
    let sh_now = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(props_init) as *const ibex_heap::ObjectCell)).header.extra };
    let raw_keys = crate::descriptor::order_own_prop_keys(&scope.vm_ref().roots.atoms, scope.vm_ref().shapes.own_keys_in_order(sh_now));
    let (mut str_keys, mut sym_keys) = (Vec::with_capacity(raw_keys.len()), Vec::new());
    for (atom, _) in raw_keys {
        if scope.vm_ref().roots.atoms.is_internal_atom(atom) { continue; }
        if scope.vm_ref().roots.atoms.symbol_for_atom(atom).is_some() { sym_keys.push(atom); } else { str_keys.push(atom); }
    }
    str_keys.extend(sym_keys);
    for atom in str_keys {
        let src_v = scope.slice_get(h_srcs, si);
        let props_live = crate::object_es2024::aux_props_of(scope.vm_ref(), src_v.as_ptr().unwrap());
        if props_live.is_null() { break; }
        let cur_shape = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(props_live) as *const ibex_heap::ObjectCell)).header.extra };
        let Some(desc) = scope.vm_ref().shapes.lookup(cur_shape, atom) else { continue; };
        if (desc.attrs & crate::shape::PROP_ENUMERABLE) == 0 { continue; }
        let v = crate::descriptor::read_own_prop_value(scope.vm(), src_v, props_live, desc)?;
        let tgt_live = scope.get(h_tgt);
        put_prop_with_ic(scope.vm(), tgt_live, atom, v, None)?;
    }
    Ok(())
}

/// ES2024 §7.2.2 `IsArray(argument)` — unwraps `Proxy` chain and throws `TypeError` if revoked.
pub fn is_array_es2024(vm: &mut Vm, mut val: Value) -> Result<bool, Value> {
    for _ in 0..64 {
        if !val.is_object() {
            return Ok(false);
        }
        let ptr = val.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Array) => return Ok(true),
            Some(CellKind::Object) if ptr == vm.roots.intrinsics.array_proto => return Ok(true),
            Some(CellKind::Proxy) => {
                let (revoked, target) = unsafe {
                    let c = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ProxyCell);
                    (c.header.extra != 0, c.target)
                };
                if revoked || target.is_null() {
                    return Err(vm.make_type_error("Cannot perform 'IsArray' on a proxy that has been revoked"));
                }
                val = Value::from_object(target);
            }
            _ => return Ok(false),
        }
    }
    Ok(false)
}

/// ES2024 §7.3.14 `Construct(F, argumentsList)` supporting `Closure`, `NativeFn`, `BoundFn`, and `Proxy`.
pub fn construct_value(vm: &mut Vm, ctor: Value, args: &[Value]) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_ctor = scope.root(ctor);
    let h_args = scope.root_slice(args);
    let arr = crate::array::alloc_array(
        scope.vm(),
        args.len().max(4),
        ibex_heap::ElementsKind::PackedValues,
    )
    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_arr = scope.root(Value::from_object(arr));
    for i in 0..scope.slice_len(h_args) {
        let v = scope.slice_get(h_args, i);
        let a = scope.get_ptr(h_arr);
        crate::array::array_push(scope.vm(), a, v)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    let c = scope.get(h_ctor);
    let list = scope.get(h_arr);
    crate::es2024_ops::builtin_reflect_construct(scope.vm(), &[c, list])
}

/// ES2024 §7.3.6 `CreateDataPropertyOrThrow(O, P, V)` for an integer index `idx`.
pub fn create_data_property_idx(
    vm: &mut Vm,
    obj: Value,
    idx: u64,
    val: Value,
) -> Result<(), Value> {
    if obj.is_object() {
        let ptr = obj.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Array) && !hdr.is_frozen_cell() && idx < u32::MAX as u64 {
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props };
            if props.is_null() {
                return crate::array::array_set(vm, ptr, idx as usize, val)
                    .map_err(|_| vm.make_range_error("Out of memory"));
            }
        }
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let h_val = scope.root(val);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let desc = crate::object::alloc_object_with_proto(scope.vm(), op, 4)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_desc = scope.root(Value::from_object(desc));
    let a_val = scope.vm().roots.atoms.intern("value");
    let a_w = scope.vm().roots.atoms.intern("writable");
    let a_e = scope.vm().roots.atoms.intern("enumerable");
    let a_c = scope.vm().roots.atoms.intern("configurable");
    let v = scope.get(h_val);
    let dp = scope.get_ptr(h_desc);
    let _ = crate::object::put_own_prop_unchecked(scope.vm(), dp, a_val, v);
    let dp = scope.get_ptr(h_desc);
    let _ = crate::object::put_own_prop_unchecked(scope.vm(), dp, a_w, Value::TRUE);
    let dp = scope.get_ptr(h_desc);
    let _ = crate::object::put_own_prop_unchecked(scope.vm(), dp, a_e, Value::TRUE);
    let dp = scope.get_ptr(h_desc);
    let _ = crate::object::put_own_prop_unchecked(scope.vm(), dp, a_c, Value::TRUE);
    let key_s = scope
        .vm()
        .alloc_str(&idx.to_string())
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let o = scope.get(h_obj);
    let d = scope.get(h_desc);
    crate::descriptor::builtin_define_property(scope.vm(), o, Value::from_string(key_s), d)?;
    Ok(())
}

/// ES2024 §10.4.2.3 `ArraySpeciesCreate(originalArray, length)`.
pub fn array_species_create(vm: &mut Vm, orig: Value, length: u64) -> Result<Value, Value> {
    if let Some(res) = crate::array::try_array_species_default(vm, orig, length) {
        return res;
    }
    let is_arr = is_array_es2024(vm, orig)?;
    if !is_arr {
        if length > u32::MAX as u64 {
            return Err(vm.make_range_error("Invalid array length"));
        }
        let arr = crate::array::alloc_array(
            vm,
            (length as usize).min(64),
            ibex_heap::ElementsKind::HoleyValues,
        )
        .map_err(|_| vm.make_range_error("Out of memory"))?;
        crate::array::array_set_length(vm, arr, length as u32)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::from_object(arr));
    }
    let mut scope = vm.root_scope();
    let h_orig = scope.root(orig);
    let a_ctor = scope.vm().roots.atoms.intern("constructor");
    let c = get_prop_result(scope.vm(), orig, a_ctor, None)?;
    // Fast path: unmodified intrinsic Array constructor (or undefined)
    let array_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.array_ctor);
    if c.is_undefined() || c == array_ctor {
        let a_spec = scope
            .vm()
            .roots
            .atoms
            .intern_symbol(crate::collections::SYM_SPECIES);
        let mut use_default = c.is_undefined();
        let mut species_val = Value::UNDEFINED;
        if !use_default {
            species_val = get_prop_result(scope.vm(), c, a_spec, None)?;
            if species_val == array_ctor || species_val.is_undefined() || species_val.is_null() {
                use_default = true;
            }
        }
        if use_default {
            if length > u32::MAX as u64 {
                return Err(scope.vm().make_range_error("Invalid array length"));
            }
            let arr = crate::array::alloc_array(
                scope.vm(),
                (length as usize).min(64),
                ibex_heap::ElementsKind::HoleyValues,
            )
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            crate::array::array_set_length(scope.vm(), arr, length as u32)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            return Ok(Value::from_object(arr));
        }
        if !crate::es2024_ops::is_constructor(scope.vm_ref(), species_val) {
            return Err(scope.vm().make_type_error("Species is not a constructor"));
        }
        return construct_value(scope.vm(), species_val, &[Value::from_f64(length as f64)]);
    }
    let mut ctor = c;
    if ctor.is_object() {
        let a_spec = scope
            .vm()
            .roots
            .atoms
            .intern_symbol(crate::collections::SYM_SPECIES);
        let s = get_prop_result(scope.vm(), ctor, a_spec, None)?;
        ctor = if s.is_null() { Value::UNDEFINED } else { s };
    }
    let _ = scope.get(h_orig);
    if ctor.is_undefined() {
        if length > u32::MAX as u64 {
            return Err(scope.vm().make_range_error("Invalid array length"));
        }
        let arr = crate::array::alloc_array(
            scope.vm(),
            (length as usize).min(64),
            ibex_heap::ElementsKind::HoleyValues,
        )
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        crate::array::array_set_length(scope.vm(), arr, length as u32)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        return Ok(Value::from_object(arr));
    }
    if !crate::es2024_ops::is_constructor(scope.vm_ref(), ctor) {
        return Err(scope.vm().make_type_error("Species is not a constructor"));
    }
    construct_value(scope.vm(), ctor, &[Value::from_f64(length as f64)])
}

/// ES2024 §23.1.3.1.1 `IsConcatSpreadable(O)`.
fn is_concat_spreadable(vm: &mut Vm, val: Value) -> Result<bool, Value> {
    if !val.is_object() {
        return Ok(false);
    }
    let mut scope = vm.root_scope();
    let h_v = scope.root(val);
    let a_sym = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(crate::collections::SYM_IS_CONCAT_SPREADABLE);
    let spreadable = get_prop_result(scope.vm(), val, a_sym, None)?;
    if !spreadable.is_undefined() {
        return Ok(unsafe {
            crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), spreadable)
        });
    }
    let v = scope.get(h_v);
    is_array_es2024(scope.vm(), v)
}

/// ES2024 §23.1.3.1 `Array.prototype.concat(...arguments)`.
pub(crate) fn builtin_array_concat(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    crate::pic_cache::refresh_array_push_clean_epoch(vm);
    let mut scope = vm.root_scope();
    let h_args = scope.root_slice(args);
    let o = crate::array_generic::require_coercible(scope.vm(), this_val, "concat")?;
    let h_o = scope.root(o);
    let out = array_species_create(scope.vm(), o, 0)?;
    let h_out = scope.root(out);
    let mut n: u64 = 0;
    let total = 1 + scope.slice_len(h_args);
    for item_i in 0..total {
        let e = if item_i == 0 {
            scope.get(h_o)
        } else {
            scope.slice_get(h_args, item_i - 1)
        };
        let h_e = scope.root(e);
        let spreadable = is_concat_spreadable(scope.vm(), e)?;
        if spreadable {
            let e_live = scope.get(h_e);
            let len = crate::array_generic::to_length(scope.vm(), e_live)?;
            if n.saturating_add(len) > crate::array_generic::MAX_SAFE_INT {
                return Err(scope
                    .vm()
                    .make_type_error("Array length exceeds 2^53 - 1"));
            }
            for k in 0..len {
                if (k & 1023) == 1023 {
                    scope.vm().charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
                }
                let e_live = scope.get(h_e);
                if crate::array_generic::elem_has(scope.vm(), e_live, k)? {
                    let e_live = scope.get(h_e);
                    let sub_el = crate::array_generic::elem_get(scope.vm(), e_live, k)?;
                    let out_live = scope.get(h_out);
                    create_data_property_idx(scope.vm(), out_live, n, sub_el)?;
                }
                n += 1;
            }
        } else {
            if n >= crate::array_generic::MAX_SAFE_INT {
                return Err(scope
                    .vm()
                    .make_type_error("Array length exceeds 2^53 - 1"));
            }
            let out_live = scope.get(h_out);
            let e_live = scope.get(h_e);
            create_data_property_idx(scope.vm(), out_live, n, e_live)?;
            n += 1;
        }
    }
    let out_live = scope.get(h_out);
    crate::array_generic::set_length_prop(scope.vm(), out_live, n)?;
    Ok(scope.get(h_out))
}

/// ES2024 §23.1.3.13.1 `FlattenIntoArray`.
fn flatten_into_array(
    vm: &mut Vm,
    target: Value,
    source: Value,
    source_len: u64,
    start: u64,
    depth: f64,
    mapper_fn: Option<(Value, Value)>,
) -> Result<u64, Value> {
    let mut scope = vm.root_scope();
    let h_tgt = scope.root(target);
    let h_src = scope.root(source);
    let h_map = mapper_fn.map(|(f, t)| (scope.root(f), scope.root(t)));
    let mut target_index = start;
    for source_index in 0..source_len {
        if (source_index & 1023) == 1023 {
            scope.vm().charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
        }
        let s = scope.get(h_src);
        if !crate::array_generic::elem_has(scope.vm(), s, source_index)? {
            continue;
        }
        let s = scope.get(h_src);
        let mut elem = crate::array_generic::elem_get(scope.vm(), s, source_index)?;
        if let Some((hf, ht)) = h_map {
            let f = scope.get(hf);
            let t = scope.get(ht);
            let s = scope.get(h_src);
            elem = scope
                .vm()
                .call_value(f, t, &[elem, Value::from_f64(source_index as f64), s])?;
        }
        let h_el = scope.root(elem);
        let should_flatten = if depth > 0.0 {
            is_array_es2024(scope.vm(), elem)?
        } else {
            false
        };
        if should_flatten {
            let el = scope.get(h_el);
            let el_len = crate::array_generic::to_length(scope.vm(), el)?;
            let next_depth = if depth.is_infinite() { depth } else { depth - 1.0 };
            let tgt = scope.get(h_tgt);
            let el = scope.get(h_el);
            target_index =
                flatten_into_array(scope.vm(), tgt, el, el_len, target_index, next_depth, None)?;
        } else {
            if target_index >= crate::array_generic::MAX_SAFE_INT {
                return Err(scope
                    .vm()
                    .make_type_error("Array length exceeds 2^53 - 1"));
            }
            let tgt = scope.get(h_tgt);
            let el = scope.get(h_el);
            create_data_property_idx(scope.vm(), tgt, target_index, el)?;
            target_index += 1;
        }
    }
    Ok(target_index)
}

/// ES2024 §23.1.3.12 `Array.prototype.flat([depth])`.
pub(crate) fn builtin_array_flat(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_d = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let o = crate::array_generic::require_coercible(scope.vm(), this_val, "flat")?;
    let h_o = scope.root(o);
    let source_len = crate::array_generic::to_length(scope.vm(), o)?;
    let d_arg = scope.get(h_d);
    let depth = if d_arg.is_undefined() {
        1.0
    } else {
        let d = to_integer_or_inf(scope.vm(), d_arg)?;
        if d < 0.0 { 0.0 } else { d }
    };
    let o_live = scope.get(h_o);
    let out = array_species_create(scope.vm(), o_live, 0)?;
    let h_out = scope.root(out);
    let o_live = scope.get(h_o);
    flatten_into_array(scope.vm(), out, o_live, source_len, 0, depth, None)?;
    Ok(scope.get(h_out))
}

/// ES2024 §23.1.3.13 `Array.prototype.flatMap(mapperFunction [, thisArg])`.
pub(crate) fn builtin_array_flat_map(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_cb = scope.root(args.first().copied().unwrap_or(Value::UNDEFINED));
    let h_ta = scope.root(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let o = crate::array_generic::require_coercible(scope.vm(), this_val, "flatMap")?;
    let h_o = scope.root(o);
    let source_len = crate::array_generic::to_length(scope.vm(), o)?;
    if !crate::proxy::is_callable(scope.vm_ref(), scope.get(h_cb)) {
        return Err(scope.vm().make_type_error("callback is not a function"));
    }
    let o_live = scope.get(h_o);
    let out = array_species_create(scope.vm(), o_live, 0)?;
    let h_out = scope.root(out);
    let o_live = scope.get(h_o);
    let cb = scope.get(h_cb);
    let ta = scope.get(h_ta);
    flatten_into_array(scope.vm(), out, o_live, source_len, 0, 1.0, Some((cb, ta)))?;
    Ok(scope.get(h_out))
}

/// ES2024 §23.1.2.3 `Array.of(...items)` honoring `this` constructor.
pub(crate) fn builtin_array_of(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_args = scope.root_slice(args);
    let len = args.len();
    let array_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.array_ctor);
    let out = if this_val != array_ctor && crate::es2024_ops::is_constructor(scope.vm_ref(), this_val)
    {
        construct_value(scope.vm(), this_val, &[Value::from_f64(len as f64)])?
    } else {
        let a = crate::array::alloc_array(
            scope.vm(),
            len.max(4),
            ibex_heap::ElementsKind::PackedValues,
        )
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        Value::from_object(a)
    };
    let h_out = scope.root(out);
    for i in 0..len {
        let o = scope.get(h_out);
        let v = scope.slice_get(h_args, i);
        create_data_property_idx(scope.vm(), o, i as u64, v)?;
    }
    let _ = scope.get(h_this);
    let o = scope.get(h_out);
    crate::array_generic::set_length_prop(scope.vm(), o, len as u64)?;
    Ok(scope.get(h_out))
}

/// ES2024 §23.1.2.1 `Array.from(items [, mapfn [, thisArg]])` honoring `this` constructor.
pub(crate) fn builtin_array_from_es2024(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let items = args.first().copied().unwrap_or(Value::UNDEFINED);
    let map_fn = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let this_arg = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let has_map = !map_fn.is_undefined();
    if has_map && !crate::proxy::is_callable(vm, map_fn) {
        return Err(vm.make_type_error("Array.from mapFn is not a function"));
    }
    let mut scope = vm.root_scope();
    let h_ctor = scope.root(this_val);
    let h_items = scope.root(items);
    let h_map = scope.root(map_fn);
    let h_ta = scope.root(this_arg);

    let a_iter = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(crate::collections::SYM_ITERATOR);
    let items_cur = scope.get(h_items);
    let iter_fn = if items_cur.is_null() || items_cur.is_undefined() {
        return Err(scope
            .vm()
            .make_type_error("Cannot convert undefined or null to object"));
    } else {
        get_prop_result(scope.vm(), items_cur, a_iter, None)?
    };
    let h_iter_fn = scope.root(iter_fn);

    let array_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.array_ctor);
    let ctor_live = scope.get(h_ctor);
    let use_custom_ctor =
        ctor_live != array_ctor && crate::es2024_ops::is_constructor(scope.vm_ref(), ctor_live);

    if !scope.get(h_iter_fn).is_undefined() && !scope.get(h_iter_fn).is_null() {
        let out = if use_custom_ctor {
            let c = scope.get(h_ctor);
            construct_value(scope.vm(), c, &[])?
        } else {
            let a = crate::array::alloc_array(scope.vm(), 4, ibex_heap::ElementsKind::PackedValues)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            Value::from_object(a)
        };
        let h_out = scope.root(out);
        let items_live = scope.get(h_items);
        let ifn = scope.get(h_iter_fn);
        let iter_obj = scope.vm().call_value(ifn, items_live, &[])?;
        if !iter_obj.is_object() {
            return Err(scope.vm().make_type_error("Iterator result is not an object"));
        }
        let h_iter = scope.root(iter_obj);
        let a_next = scope.vm().roots.atoms.intern("next");
        let a_done = scope.vm().roots.atoms.intern("done");
        let a_val = scope.vm().roots.atoms.intern("value");
        let a_ret = scope.vm().roots.atoms.intern("return");
        let next_fn = get_prop_result(scope.vm(), iter_obj, a_next, None)?;
        let h_next = scope.root(next_fn);
        let mut count: u64 = 0;
        loop {
            if (count & 1023) == 1023 {
                scope.vm().charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
            }
            let nf = scope.get(h_next);
            let it = scope.get(h_iter);
            let res = scope.vm().call_value(nf, it, &[])?;
            if !res.is_object() {
                return Err(scope.vm().make_type_error("Iterator result is not an object"));
            }
            let h_res = scope.root(res);
            let done_v = get_prop_result(scope.vm(), res, a_done, None)?;
            if unsafe { crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), done_v) } {
                break;
            }
            let r_live = scope.get(h_res);
            let val = get_prop_result(scope.vm(), r_live, a_val, None)?;
            let step_res: Result<(), Value> = (|| {
                let mut v = val;
                if has_map {
                    let mf = scope.get(h_map);
                    let ta = scope.get(h_ta);
                    v = scope.vm().call_value(mf, ta, &[v, Value::from_f64(count as f64)])?;
                }
                let o = scope.get(h_out);
                create_data_property_idx(scope.vm(), o, count, v)
            })();
            if let Err(err) = step_res {
                let h_err = scope.root(err);
                let it = scope.get(h_iter);
                scope.vm().state.exception = Value::UNDEFINED;
                scope.vm().roots.pending_exception = Value::UNDEFINED;
                if let Ok(ret_fn) = get_prop_result(scope.vm(), it, a_ret, None)
                    && !ret_fn.is_undefined()
                    && !ret_fn.is_null()
                {
                    let it2 = scope.get(h_iter);
                    let _ = scope.vm().call_value(ret_fn, it2, &[]);
                    scope.vm().state.exception = Value::UNDEFINED;
                    scope.vm().roots.pending_exception = Value::UNDEFINED;
                }
                return Err(scope.get(h_err));
            }
            count += 1;
        }
        let o = scope.get(h_out);
        crate::array_generic::set_length_prop(scope.vm(), o, count)?;
        return Ok(scope.get(h_out));
    }

    let items_live = scope.get(h_items);
    let array_like = to_object(scope.vm(), items_live)?;
    let h_al = scope.root(array_like);
    let len = crate::array_generic::to_length(scope.vm(), array_like)?;
    let out = if use_custom_ctor {
        let c = scope.get(h_ctor);
        construct_value(scope.vm(), c, &[Value::from_f64(len as f64)])?
    } else {
        if len > u32::MAX as u64 {
            return Err(scope.vm().make_range_error("Invalid array length"));
        }
        let a = crate::array::alloc_array(
            scope.vm(),
            (len as usize).clamp(4, 1024),
            ibex_heap::ElementsKind::PackedValues,
        )
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        Value::from_object(a)
    };
    let h_out = scope.root(out);
    for k in 0..len {
        if (k & 1023) == 1023 {
            scope.vm().charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
        }
        let al = scope.get(h_al);
        let mut v = crate::array_generic::elem_get(scope.vm(), al, k)?;
        if has_map {
            let mf = scope.get(h_map);
            let ta = scope.get(h_ta);
            v = scope.vm().call_value(mf, ta, &[v, Value::from_f64(k as f64)])?;
        }
        let o = scope.get(h_out);
        create_data_property_idx(scope.vm(), o, k, v)?;
    }
    let o = scope.get(h_out);
    crate::array_generic::set_length_prop(scope.vm(), o, len)?;
    Ok(scope.get(h_out))
}

/// ES2024 §20.1.2.9 `Object.getOwnPropertyDescriptors(O)` supporting Symbols and Proxy `ownKeys`.
pub fn builtin_get_own_property_descriptors(vm: &mut Vm, obj: Value) -> Result<Value, Value> {
    let o = to_object(vm, obj)?;
    let mut scope = vm.root_scope();
    let h_o = scope.root(o);
    let keys_arr = crate::proxy::builtin_reflect(scope.vm(), 6, &[o])?;
    let h_keys = scope.root(keys_arr);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let out = crate::object::alloc_object_with_proto(scope.vm(), op, 8)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out));
    let klen = array_len(scope.vm_ref(), scope.get_ptr(h_keys));
    for i in 0..klen {
        let k = array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
        let h_k = scope.root(k);
        let ov = scope.get(h_o);
        let desc = crate::descriptor::builtin_get_own_property_descriptor(scope.vm(), ov, k)?;
        if !desc.is_undefined() {
            let h_d = scope.root(desc);
            let kv = scope.get(h_k);
            let atom = to_property_key_atom(scope.vm(), kv)?;
            let out_ptr = scope.get_ptr(h_out);
            let dv = scope.get(h_d);
            let _ = crate::object::put_own_prop_unchecked(scope.vm(), out_ptr, atom, dv);
        }
    }
    Ok(scope.get(h_out))
}

#[inline]
fn is_object_proto_for_in_clean(vm: &mut Vm) -> bool {
    let cur_epoch = vm.shapes.proto_epoch;
    if vm.for_in_obj_proto_epoch == cur_epoch {
        return vm.for_in_obj_proto_clean;
    }
    let op = vm.roots.intrinsics.object_proto;
    let (op_proto, sh) = unsafe {
        let cell = &*(vm.heap.ptr_to_raw(op) as *const ibex_heap::ObjectCell);
        (cell.proto, cell.header.extra)
    };
    let clean = op_proto.is_null()
        && vm.shapes.own_keys_in_order(sh).into_iter().all(|(atom, desc)| {
            (desc.attrs & crate::shape::PROP_ENUMERABLE) == 0 || vm.roots.atoms.is_hidden_atom(atom)
        });
    vm.for_in_obj_proto_epoch = cur_epoch;
    vm.for_in_obj_proto_clean = clean;
    clean
}

/// Fast ES2024 `for..in` enumerable string key collector (walk own + prototype chain with shadowing).
/// Replaces the compiler's 55-line bytecode loop calling `getOwnPropertyNames` + `getOwnPropertyDescriptor`.
pub fn builtin_for_in_keys(vm: &mut Vm, target: Value) -> Result<Value, Value> {
    if target.is_null() || target.is_undefined() {
        let arr = crate::array::alloc_array(vm, 0, ibex_heap::ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::from_object(arr));
    }

    // Ultra-fast path: ordinary object with null or clean `Object.prototype` and no boxed-string slots.
    if target.is_object() {
        let ptr = target.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object) {
            let proto = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ObjectCell)).proto };
            let proto_clean = proto.is_null()
                || (proto == vm.roots.intrinsics.object_proto && is_object_proto_for_in_clean(vm));
            if proto_clean {
                if proto == vm.roots.intrinsics.object_proto {
                    vm.state.for_in_clean_epoch = vm.shapes.proto_epoch;
                }
                let saved = vm.push_root(target);
                let fast = crate::object_fast::fast_object_keys_values_entries(vm, saved, 0);
                vm.pop_roots(saved);
                match fast {
                    Ok(Some(v)) => return Ok(v),
                    Err(e) => return Err(e),
                    Ok(None) => {}
                }
            }
            if proto_clean && crate::es2024_ops::boxed_string_indices(vm, target).is_none() {
                let raw_keys = vm.shapes.own_keys_in_order(hdr.extra);
                if raw_keys.is_empty() {
                    let arr = crate::array::alloc_array(vm, 0, ibex_heap::ElementsKind::PackedValues)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                    return Ok(Value::from_object(arr));
                }
                let has_index_like = raw_keys.iter().any(|&(atom, _)| {
                    vm.roots
                        .atoms
                        .get_str(atom)
                        .as_bytes()
                        .first()
                        .is_some_and(u8::is_ascii_digit)
                });
                let ordered = if has_index_like {
                    crate::descriptor::order_own_prop_keys(&vm.roots.atoms, raw_keys)
                } else {
                    raw_keys
                };
                let mut enum_atoms: Vec<u32> = Vec::with_capacity(ordered.len());
                for (atom, desc) in ordered {
                    if (desc.attrs & crate::shape::PROP_ENUMERABLE) != 0
                        && !vm.roots.atoms.is_hidden_atom(atom)
                    {
                        enum_atoms.push(atom);
                    }
                }
                let mut scope = vm.root_scope();
                let arr = crate::array::alloc_array(
                    scope.vm(),
                    enum_atoms.len(),
                    ibex_heap::ElementsKind::PackedValues,
                )
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let h_arr = scope.root(Value::from_object(arr));
                for atom in enum_atoms {
                    let sp = scope
                        .vm()
                        .get_atom_str_cell(atom)
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let arr_p = scope.get_ptr(h_arr);
                    crate::array::array_push(scope.vm(), arr_p, Value::from_string(sp))
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                }
                return Ok(scope.get(h_arr));
            }
        }
    }

    // General ES2024 path: prototype chain walk with non-enumerable shadowing + Proxy/String/Array support.
    let mut scope = vm.root_scope();
    let h_cur = scope.root(target);
    let arr = crate::array::alloc_array(scope.vm(), 4, ibex_heap::ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_arr = scope.root(Value::from_object(arr));
    let mut seen = std::collections::HashSet::<u32>::new();

    for _ in 0..1024 {
        let cur = scope.get(h_cur);
        if cur.is_null() || cur.is_undefined() {
            break;
        }
        if cur.is_string() {
            let (_, _, len, _) = unsafe { string_parts(&scope.vm_ref().heap, cur.as_ptr().unwrap()) };
            for i in 0..(len as usize) {
                let k = i.to_string();
                let a = scope.vm().roots.atoms.intern(&k);
                if seen.insert(a) {
                    let sp = scope.vm().get_atom_str_cell(a).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let arr_p = scope.get_ptr(h_arr);
                    crate::array::array_push(scope.vm(), arr_p, Value::from_string(sp))
                        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                }
            }
            let sp = scope.vm_ref().roots.intrinsics.string_proto;
            scope.set(h_cur, Value::from_object(sp));
            continue;
        }
        if !cur.is_object() {
            break;
        }
        let ptr = cur.as_ptr().unwrap();
        let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Proxy) {
            let own = crate::proxy::proxy_own_keys(scope.vm(), ptr)?;
            let h_own = scope.root(own);
            let n = array_len(scope.vm_ref(), scope.get_ptr(h_own));
            for i in 0..n {
                let kv = array_get(scope.vm_ref(), scope.get_ptr(h_own), i);
                if !kv.is_string() {
                    continue;
                }
                let ka = {
                    let v = scope.vm();
                    unsafe { v.roots.atoms.intern_heap_string(&v.heap, kv.as_ptr().unwrap()) }
                };
                if seen.contains(&ka) {
                    continue;
                }
                let h_kv = scope.root(kv);
                let cur_live = scope.get(h_cur);
                let desc = crate::descriptor::builtin_get_own_property_descriptor(
                    scope.vm(),
                    cur_live,
                    kv,
                )?;
                if !desc.is_undefined() {
                    seen.insert(ka);
                    let a_enum = scope.vm().roots.atoms.intern("enumerable");
                    let ev = crate::object::get_prop_by_atom(scope.vm(), desc, a_enum);
                    if unsafe {
                        crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), ev)
                    } {
                        let kv_live = scope.get(h_kv);
                        let arr_p = scope.get_ptr(h_arr);
                        crate::array::array_push(scope.vm(), arr_p, kv_live)
                            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    }
                }
            }
            let cur_p = scope.get_ptr(h_cur);
            let next = crate::proxy::proxy_get_proto(scope.vm(), cur_p)?;
            scope.set(h_cur, next);
            continue;
        }

        // Ordinary / Array / TypedArray / etc.: collect own string key atoms + enum flags.
        let own_entries: Vec<(u32, bool)> = match hdr.kind() {
            Some(CellKind::Object) => {
                let mut out = Vec::new();
                if let Some((_, indices)) = crate::es2024_ops::boxed_string_indices(scope.vm_ref(), cur) {
                    for i in indices {
                        let a = scope.vm().roots.atoms.intern(&i.to_string());
                        out.push((a, true));
                    }
                }
                let keys = crate::descriptor::order_own_prop_keys(
                    &scope.vm_ref().roots.atoms,
                    scope.vm_ref().shapes.own_keys_in_order(hdr.extra),
                );
                for (atom, desc) in keys {
                    if !scope.vm_ref().roots.atoms.is_hidden_atom(atom) {
                        out.push((atom, (desc.attrs & crate::shape::PROP_ENUMERABLE) != 0));
                    }
                }
                out
            }
            Some(CellKind::Array) => {
                let props = unsafe {
                    (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props
                };
                let props_shape = if !props.is_null() {
                    Some(unsafe { (*(scope.vm_ref().heap.ptr_to_raw(props) as *const CellHeader)).extra })
                } else {
                    None
                };
                let mut idx_entries: Vec<(u32, u32, bool)> = Vec::new();
                let dense = crate::array::array_dense_indices(scope.vm_ref(), ptr);
                for i in dense {
                    let name = i.to_string();
                    let overridden = props_shape.is_some_and(|sh| {
                        scope.vm_ref().roots.atoms.lookup(&name).is_some_and(|a| {
                            scope.vm_ref().shapes.lookup(sh, a).is_some()
                        })
                    });
                    if !overridden {
                        let a = scope.vm().roots.atoms.intern(&name);
                        idx_entries.push((i as u32, a, true));
                    }
                }
                let mut non_idx: Vec<(u32, bool)> = Vec::new();
                if let Some(sh) = props_shape {
                    let keys = crate::descriptor::order_own_prop_keys(
                        &scope.vm_ref().roots.atoms,
                        scope.vm_ref().shapes.own_keys_in_order(sh),
                    );
                    for (atom, desc) in keys {
                        if !scope.vm_ref().roots.atoms.is_hidden_atom(atom) {
                            let is_enum = (desc.attrs & crate::shape::PROP_ENUMERABLE) != 0;
                            let name = scope.vm_ref().roots.atoms.get_str(atom);
                            if scope.vm_ref().roots.atoms.get_utf16(atom).is_none()
                                && let Some(idx) = crate::descriptor::parse_array_index_str(name)
                            {
                                idx_entries.push((idx, atom, is_enum));
                            } else {
                                non_idx.push((atom, is_enum));
                            }
                        }
                    }
                }
                idx_entries.sort_by_key(|(idx, _, _)| *idx);
                let a_len = scope.vm_ref().wk.length;
                let mut out = Vec::with_capacity(idx_entries.len() + non_idx.len() + 1);
                for (_, a, is_enum) in idx_entries {
                    out.push((a, is_enum));
                }
                out.push((a_len, false));
                out.extend(non_idx);
                out
            }
            _ => {
                let names = crate::descriptor::collect_own_property_names(scope.vm_ref(), cur);
                let mut out = Vec::with_capacity(names.len());
                for key in names {
                    let ka = match &key {
                        crate::pic_cache::OwnPropKey::Atom(a) => *a,
                        crate::pic_cache::OwnPropKey::Str(s) => scope.vm().roots.atoms.intern(s),
                    };
                    let sp = scope.vm().get_atom_str_cell(ka).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                    let cur_live = scope.get(h_cur);
                    let desc = crate::descriptor::builtin_get_own_property_descriptor(
                        scope.vm(),
                        cur_live,
                        Value::from_string(sp),
                    )?;
                    if !desc.is_undefined() {
                        let a_enum = scope.vm().roots.atoms.intern("enumerable");
                        let ev = crate::object::get_prop_by_atom(scope.vm(), desc, a_enum);
                        let is_en = unsafe {
                            crate::string::value_to_bool(scope.vm_ref().heap.cage_base(), ev)
                        };
                        out.push((ka, is_en));
                    }
                }
                out
            }
        };

        for (ka, enumerable) in own_entries {
            if seen.insert(ka) && enumerable {
                let sp = scope.vm().get_atom_str_cell(ka).map_err(|_| scope.vm().make_range_error("Out of memory"))?;
                let arr_p = scope.get_ptr(h_arr);
                crate::array::array_push(scope.vm(), arr_p, Value::from_string(sp))
                    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            }
        }

        let cur_live = scope.get(h_cur);
        let next_p = crate::object::prototype_of(scope.vm_ref(), cur_live);
        if next_p.is_null() {
            break;
        }
        scope.set(h_cur, Value::from_object(next_p));
    }

    Ok(scope.get(h_arr))
}

/// Populate `vm.obj_to_str_atoms` / `vm.state.obj_to_str` and verify whether core built-in
/// prototypes have no `Symbol.toStringTag` property for the current `proto_epoch`.
pub(crate) fn ensure_obj_to_str_fast_cache(vm: &mut Vm) {
    const TAGS: [&str; 8] = [
        "[object Undefined]",
        "[object Null]",
        "[object Boolean]",
        "[object Number]",
        "[object String]",
        "[object Array]",
        "[object Function]",
        "[object Object]",
    ];
    if vm.obj_to_str_atoms[0] == 0 {
        for (i, &t) in TAGS.iter().enumerate() {
            let a = vm.roots.atoms.intern(t);
            vm.obj_to_str_atoms[i] = a;
            if let Ok(p) = vm.get_atom_str_cell(a) {
                vm.state.obj_to_str[i] = p;
            }
        }
    }
    let cur_epoch = vm.shapes.proto_epoch;
    if vm.state.to_string_tag_clean_epoch == cur_epoch {
        return;
    }
    let tag_atom = vm
        .roots
        .atoms
        .intern_symbol(crate::collections::SYM_TO_STRING_TAG);
    let protos = [
        vm.roots.intrinsics.object_proto,
        vm.roots.intrinsics.array_proto,
        vm.roots.intrinsics.function_proto,
        vm.roots.intrinsics.string_proto,
        vm.roots.intrinsics.number_proto,
        vm.roots.intrinsics.boolean_proto,
    ];
    let clean = protos.iter().all(|&p| {
        p.is_null() || !crate::object::has_prop_by_atom(vm, Value::from_object(p), tag_atom)
    });
    if clean {
        vm.state.to_string_tag_clean_epoch = cur_epoch;
    }
}

pub(crate) fn cache_ctor_proto_shape_impl(
    vm: &mut Vm,
    cl_ptr: ibex_value::HeapPtr32,
    proto_atom: u32,
    root_shape: u32,
) {
    let props = unsafe {
        let cl = &mut *(vm.heap.ptr_to_raw(cl_ptr) as *mut ibex_heap::ClosureCell);
        cl.instance_shape = root_shape;
        cl.props
    };
    if props.is_null() {
        return;
    }
    let phdr = unsafe { *(vm.heap.ptr_to_raw(props) as *const ibex_heap::CellHeader) };
    if phdr.kind() == Some(ibex_heap::CellKind::Object)
        && let Some(desc) = vm.shapes.lookup(phdr.extra, proto_atom)
        && (!vm.shapes.is_dict(phdr.extra) || (desc.attrs & crate::shape::PROP_CONFIGURABLE) == 0)
        && (desc.attrs & crate::shape::PROP_ACCESSOR) == 0
        && desc.slot < phdr.aux() as u32
    {
        let psh = phdr.extra;
        if !vm.state.ctor_proto_shapes.contains(&psh) {
            vm.state.ctor_proto_shapes.copy_within(0..3, 1);
            vm.state.ctor_proto_slots.copy_within(0..3, 1);
            vm.state.ctor_proto_shapes[0] = psh;
            vm.state.ctor_proto_slots[0] = desc.slot;
        }
    }
}

/// Record `PIC_OWN_GETTER` or `PIC_PROTO_GETTER` when an accessor's getter is a JS `ClosureCell`.
#[inline]
pub(crate) fn try_record_getter_pic(
    vm: &mut Vm,
    receiver_shape: u32,
    holder_opt: Option<ibex_value::HeapPtr32>,
    slot: u32,
    slot_val: Value,
    pic: Option<&mut crate::abi::Pic4>,
) {
    let Some(p) = pic else { return };
    if receiver_shape == 0
        || !vm.shapes.is_valid_id(receiver_shape)
        || vm.shapes.is_dict(receiver_shape)
        || !slot_val.is_cell()
    {
        return;
    }
    let (getter, _) = crate::descriptor::read_accessor_pair(vm, slot_val);
    // @ref LLP 0007.010#2-nursery-direct-jsonparse-native-getter-pics-and-zero-alloc-url_parser — cache both Closure and NativeFn getters
    let is_fast_getter = getter.is_object()
        && unsafe {
            matches!(
                (*(vm.heap.ptr_to_raw(getter.as_ptr().unwrap()) as *const ibex_heap::CellHeader))
                    .kind(),
                Some(ibex_heap::CellKind::Closure | ibex_heap::CellKind::NativeFn)
            )
        };
    if !is_fast_getter && !getter.is_undefined() {
        return;
    }
    let (kind, aux_u32, epoch) = match holder_opt {
        Some(h) => {
            if vm.heap.is_nursery(h) { vm.ephemeral_pic_dirty = true; }
            (crate::abi::PIC_PROTO_GETTER, h.raw(), vm.shapes.proto_epoch)
        }
        None => (crate::abi::PIC_OWN_GETTER, 0, 0),
    };
    if (0x8000_0000..0xFFFF_FF00).contains(&receiver_shape) { vm.ephemeral_pic_dirty = true; }
    let entry = crate::abi::PicEntry {
        shape_id: receiver_shape,
        aux_u32,
        slot,
        kind_epoch: crate::abi::PicEntry::pack_kind_epoch(kind, epoch),
    };
    crate::fast_paths_w18::note_pic_entry(vm, entry);
    crate::object::insert_pic(p, entry);
}

/// Cache `(shape_id, inline_slot)` for own non-accessor `.length` on `ObjectCell` (e.g. `arguments`).
#[inline]
pub(crate) fn cache_obj_len_shape(vm: &mut Vm, obj: Value) {
    if !obj.is_object() {
        return;
    }
    let ptr = obj.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::CellHeader) };
    if hdr.kind() != Some(ibex_heap::CellKind::Object) {
        return;
    }
    let sh = hdr.extra;
    if sh == 0
        || sh >= crate::abi::SYNTH_SHAPE_STRING
        || vm.shapes.is_dict(sh)
        || vm.state.obj_len_shapes.contains(&sh)
    {
        return;
    }
    if let Some(desc) = vm.shapes.lookup(sh, vm.wk.length)
        && (desc.attrs & crate::shape::PROP_ACCESSOR) == 0
        && desc.slot < hdr.aux() as u32
    {
        for k in 0..4 {
            if vm.state.obj_len_shapes[k] == 0 {
                vm.state.obj_len_shapes[k] = sh;
                vm.state.obj_len_slots[k] = desc.slot;
                return;
            }
        }
    }
}

/// Record `PIC_ARRAY_LEN_PUT` when setting `.length` on a plain `ArrayCell` with `props == null`.
#[inline]
pub(crate) fn record_array_len_put_pic(
    vm: &Vm,
    ptr: ibex_value::HeapPtr32,
    pic: Option<&mut crate::abi::Pic4>,
) {
    let Some(p) = pic else { return };
    let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props };
    if props.is_null() {
        crate::object::insert_pic(
            p,
            crate::abi::PicEntry {
                shape_id: crate::abi::SYNTH_SHAPE_ARRAY,
                aux_u32: 0,
                slot: 0,
                kind_epoch: crate::abi::PicEntry::pack_kind_epoch(crate::abi::PIC_ARRAY_LEN_PUT, 0),
            },
        );
    }
}
