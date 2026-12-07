//! ES2024 core object, primitive wrapper, TypedArray accessor, and Proxy reflection helpers.

use crate::array::{alloc_array, array_push};
use crate::builtin_ids::BuiltinId;
use crate::descriptor::{builtin_define_properties, builtin_get_own_property_descriptor};
use crate::object::{
    alloc_object_with_proto, get_prop_result, put_own_prop_unchecked, read_own_slot,
};
use crate::string::{heap_string_to_rust, value_to_bool};
use crate::typed_array::typed_array_effective_len;
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind, ProxyCell, TypedArrayCell};
use ibex_value::{HeapPtr32, Value};

/// Internal hidden slot atom name storing the boxed primitive value on `new Number/Boolean/String/Object(p)`.
pub const PRIM_VALUE_KEY: &str = "\0#prim_val";

/// Internal hidden slot atom name marking an `arguments` object for `Object.prototype.toString`.
pub const ARGUMENTS_TAG_KEY: &str = "\0#is_arguments";

/// Internal hidden slot atom name on `Function.prototype` storing `%GeneratorFunction%.prototype`.
pub const GEN_FN_PROTO_KEY: &str = "\0#gen_fn_proto";
/// Internal hidden slot atom name on `Function.prototype` storing `%AsyncGeneratorFunction%.prototype`.
pub const ASYNC_GEN_FN_PROTO_KEY: &str = "\0#async_gen_fn_proto";
/// Internal hidden slot atom name on `Function.prototype` storing `%AsyncFunction%.prototype`.
pub const ASYNC_FN_PROTO_KEY: &str = "\0#async_fn_proto";

fn lookup_fn_proto_slot(vm: &Vm, key: &str) -> HeapPtr32 {
    let fp = vm.roots.intrinsics.function_proto;
    if fp.is_null() {
        return HeapPtr32::NULL;
    }
    if let Some(atom) = vm.roots.atoms.lookup_internal(key) {
        let sh = unsafe {
            (*(vm.heap.ptr_to_raw(fp) as *const ibex_heap::ObjectCell))
                .header
                .extra
        };
        if let Some(desc) = vm.shapes.lookup(sh, atom) {
            let v = read_own_slot(vm, fp, desc.slot);
            if v.is_object() {
                return v.as_ptr().unwrap();
            }
        }
    }
    fp
}

/// Look up `%GeneratorFunction%.prototype` from `Function.prototype`'s hidden slot.
pub fn generator_fn_proto(vm: &Vm) -> HeapPtr32 {
    lookup_fn_proto_slot(vm, GEN_FN_PROTO_KEY)
}

/// Look up `%AsyncGeneratorFunction%.prototype` from `Function.prototype`'s hidden slot.
pub fn async_generator_fn_proto(vm: &Vm) -> HeapPtr32 {
    lookup_fn_proto_slot(vm, ASYNC_GEN_FN_PROTO_KEY)
}

/// Look up `%AsyncFunction%.prototype` from `Function.prototype`'s hidden slot.
pub fn async_fn_proto(vm: &Vm) -> HeapPtr32 {
    lookup_fn_proto_slot(vm, ASYNC_FN_PROTO_KEY)
}

fn proto_prop_of(vm: &Vm, holder: HeapPtr32) -> HeapPtr32 {
    if holder.is_null() {
        return vm.roots.intrinsics.object_proto;
    }
    let sh = unsafe {
        (*(vm.heap.ptr_to_raw(holder) as *const ibex_heap::ObjectCell))
            .header
            .extra
    };
    if let Some(desc) = vm.shapes.lookup(sh, vm.wk.prototype) {
        let v = read_own_slot(vm, holder, desc.slot);
        if v.is_object() {
            return v.as_ptr().unwrap();
        }
    }
    vm.roots.intrinsics.object_proto
}

/// Look up `%GeneratorPrototype%` (`%GeneratorFunction%.prototype.prototype`).
pub fn generator_proto(vm: &Vm) -> HeapPtr32 {
    proto_prop_of(vm, generator_fn_proto(vm))
}

/// Look up `%AsyncGeneratorPrototype%` (`%AsyncGeneratorFunction%.prototype.prototype`).
pub fn async_generator_proto(vm: &Vm) -> HeapPtr32 {
    proto_prop_of(vm, async_generator_fn_proto(vm))
}

/// Returns `(is_async, is_generator)` for a `ClosureCell`.
pub fn closure_async_gen_flags(vm: &Vm, ptr: HeapPtr32) -> (bool, bool) {
    let (fn_id, mod_id) = unsafe {
        let cl = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ClosureCell);
        (cl.header.extra as usize, cl.module_id as usize)
    };
    vm.modules
        .get(mod_id)
        .and_then(|m| m.func_metas.get(fn_id))
        .map_or((false, false), |fm| {
            (
                (fm.flags & ibex_bc::FUNC_FLAG_ASYNC) != 0,
                (fm.flags & ibex_bc::FUNC_FLAG_GENERATOR) != 0,
            )
        })
}

/// Returns true if `ptr` is a `ClosureCell` with `FUNC_FLAG_GENERATOR` set.
pub fn is_generator_closure(vm: &Vm, ptr: HeapPtr32) -> bool {
    closure_async_gen_flags(vm, ptr).1
}

/// Returns true if `val` is a constructor per ES2024 `IsConstructor`.
pub fn is_constructor(vm: &Vm, val: Value) -> bool {
    if !val.is_object() {
        return false;
    }
    let ptr = val.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::NativeFn) => {
            let (extra, bound_cap) = unsafe {
                let nf = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::NativeFnCell);
                (nf.header.extra, nf.bound_cap)
            };
            let bid = BuiltinId::from_u32(extra);
            if bid == BuiltinId::BoundCallback {
                return match vm.roots.bound_callbacks.get(bound_cap as usize) {
                    Some(crate::vm::BoundCallback::BoundFn { target, .. }) => {
                        is_constructor(vm, *target)
                    }
                    _ => false,
                };
            }
            bid.is_constructor(bound_cap)
        }
        Some(CellKind::Closure) => {
            let (fn_id, mod_id) = unsafe {
                let cl = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ClosureCell);
                (cl.header.extra as usize, cl.module_id as usize)
            };
            vm.modules
                .get(mod_id)
                .and_then(|m| m.func_metas.get(fn_id))
                .is_none_or(|fm| {
                    (fm.flags & (ibex_bc::FUNC_FLAG_ASYNC | ibex_bc::FUNC_FLAG_GENERATOR)) == 0
                })
        }
        Some(CellKind::Proxy) => {
            let c = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ProxyCell) };
            c.header.extra == 0
                && !c.target.is_null()
                && is_constructor(vm, Value::from_object(c.target))
        }
        _ => false,
    }
}

/// Walk prototype chain of `receiver` for an inherited accessor/read-only property `atom`.
/// Returns `Ok(true)` if an inherited setter handled the write, `Err(e)` if setter threw or read-only.
pub fn check_inherited_put(
    vm: &mut Vm,
    receiver: Value,
    atom: u32,
    val: Value,
) -> Result<bool, Value> {
    let mut cur = crate::object::prototype_of(vm, receiver);
    for _ in 0..64 {
        if cur.is_null() {
            return Ok(false);
        }
        let hdr = unsafe { *(vm.heap.ptr_to_raw(cur) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object) {
            if let Some(desc) = vm.shapes.lookup(hdr.extra, atom) {
                if (desc.attrs & crate::shape::PROP_ACCESSOR) != 0 {
                    let slot_val = read_own_slot(vm, cur, desc.slot);
                    crate::descriptor::invoke_setter(vm, receiver, slot_val, val)?;
                    return Ok(true);
                }
                if (desc.attrs & crate::shape::PROP_WRITABLE) == 0 {
                    // Override-safe `[[Set]]` (LLP 0001#5): hardened immutable-proto intrinsics
                    // allow mutable derived objects/functions to shadow via an own property.
                    if hdr.has_immutable_proto() || vm.shapes.is_immutable_proto(hdr.extra) {
                        return Ok(false);
                    }
                    return Err(vm.make_type_error("cannot assign to read-only property"));
                }
                return Ok(false);
            }
            cur = unsafe { (*(vm.heap.ptr_to_raw(cur) as *const ibex_heap::ObjectCell)).proto };
        } else if hdr.kind() == Some(CellKind::Proxy) {
            let _ = crate::proxy::proxy_set(vm, cur, atom, val, receiver)?;
            return Ok(true);
        } else {
            break;
        }
    }
    Ok(false)
}

/// Box a primitive (`Number`, `Boolean`, `String`, `Symbol`, `BigInt`) into its ES2024 wrapper object.
pub fn box_primitive(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    if val.is_object() {
        return Ok(val);
    }
    let proto = if val.is_number() {
        vm.roots.intrinsics.number_proto
    } else if val.is_bool() {
        vm.roots.intrinsics.boolean_proto
    } else if val.is_string() {
        vm.roots.intrinsics.string_proto
    } else if val.is_symbol() {
        vm.roots.intrinsics.symbol_proto
    } else if val.is_bigint() {
        vm.roots.intrinsics.bigint_proto
    } else {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    };
    let saved = vm.push_root(val);
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    if proto.is_null() && vm.state.null_proto_shape_id == 0 {
        vm.state.null_proto_shape_id =
            unsafe { (*(vm.heap.ptr_to_raw(obj) as *const ibex_heap::ObjectCell)).header.extra };
    }
    let r_obj = vm.push_root(Value::from_object(obj));
    let a_prim = vm.roots.atoms.intern_internal(PRIM_VALUE_KEY);
    let prim_live = vm.root_at(saved);
    let obj_ptr = vm.root_at(r_obj).as_ptr().unwrap();
    if put_own_prop_unchecked(vm, obj_ptr, a_prim, prim_live).is_err() {
        vm.pop_roots(saved);
        return Err(vm.make_range_error("Out of memory"));
    }
    if prim_live.is_string() {
        let (_, _, len, _) = unsafe {
            crate::string::string_parts(&vm.heap, prim_live.as_ptr().unwrap())
        };
        let obj_ptr = vm.root_at(r_obj).as_ptr().unwrap();
        let _ = crate::es2024_wave::def_attrs_oom(
            vm,
            obj_ptr,
            "length",
            Value::from_f64(len as f64),
            false,
            false,
            false,
        );
    }
    let out = vm.root_at(r_obj);
    vm.pop_roots(saved);
    Ok(out)
}

/// If `val` is a boxed primitive wrapper object, return its internal primitive `Value`.
pub fn unbox_primitive(vm: &Vm, val: Value) -> Option<Value> {
    if !val.is_object() {
        return None;
    }
    let ptr = val.as_ptr()?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return None;
    }
    let a_prim = vm.roots.atoms.lookup_internal(PRIM_VALUE_KEY)?;
    let desc = vm.shapes.lookup(hdr.extra, a_prim)?;
    Some(read_own_slot(vm, ptr, desc.slot))
}

/// The native UTF-16 indices of a boxed string, excluding its ordinary properties.
pub(crate) fn boxed_string_indices(
    vm: &Vm,
    obj: Value,
) -> Option<(HeapPtr32, std::ops::Range<u64>)> {
    let prim = unbox_primitive(vm, obj)?;
    let string = prim.as_ptr().filter(|_| prim.is_string())?;
    let (_, _, len, _) = unsafe { crate::string::string_parts(&vm.heap, string) };
    Some((string, 0..u64::from(len)))
}

pub(crate) fn boxed_string_index(vm: &Vm, obj: Value, index: u64) -> Option<HeapPtr32> {
    let (string, indices) = boxed_string_indices(vm, obj)?;
    indices.contains(&index).then_some(string)
}

pub(crate) fn boxed_string_key(
    vm: &Vm,
    obj: Value,
    atom: u32,
) -> Option<(Option<HeapPtr32>, usize)> {
    let index = crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(atom))?;
    let (string, indices) = boxed_string_indices(vm, obj)?;
    Some((
        indices.contains(&u64::from(index)).then_some(string),
        index as usize,
    ))
}

pub(crate) fn boxed_string_atom(vm: &Vm, obj: Value, atom: u32) -> Option<(HeapPtr32, usize)> {
    let (string, index) = boxed_string_key(vm, obj, atom)?;
    Some((string?, index))
}

/// Read the exotic index `idx` of a boxed string `s` as a single-unit JS string.
pub(crate) fn boxed_string_get_index(
    vm: &mut Vm,
    s: HeapPtr32,
    idx: usize,
) -> Result<Value, Value> {
    crate::string_ops::string_get_index(vm, s, idx)
        .map(|o| o.unwrap_or(Value::UNDEFINED))
        .map_err(|_| vm.make_range_error("Out of memory"))
}

/// Validate `Object.defineProperty` on an existing exotic boxed-string index (`writable: false,
/// enumerable: true, configurable: false`). Returns `Ok(())` if compatible, `Err(TypeError)` otherwise.
#[allow(clippy::too_many_arguments)]
pub(crate) fn boxed_string_define_check(
    vm: &mut Vm,
    s: HeapPtr32,
    idx: usize,
    is_accessor: bool,
    has_writable: bool,
    writable: bool,
    has_enumerable: bool,
    enumerable: bool,
    has_configurable: bool,
    configurable: bool,
    has_value: bool,
    val: Value,
) -> Result<(), Value> {
    if is_accessor
        || (has_configurable && configurable)
        || (has_enumerable && !enumerable)
        || (has_writable && writable)
    {
        return Err(vm.make_type_error("Cannot redefine property"));
    }
    if has_value {
        let r_val = vm.push_root(val);
        let cur = boxed_string_get_index(vm, s, idx).inspect_err(|_| vm.pop_roots(r_val))?;
        let val_live = vm.root_at(r_val);
        vm.pop_roots(r_val);
        if !crate::collections::same_value(vm, val_live, cur) {
            return Err(vm.make_type_error("Cannot redefine property"));
        }
    }
    Ok(())
}

/// ES2024 `ToObject(argument)`.
pub fn to_object(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    if val.is_null() || val.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    if val.is_object() {
        return Ok(val);
    }
    box_primitive(vm, val)
}

/// `Object.create(O, Properties?)` per ES2024 20.1.2.2.
pub fn builtin_object_create(
    vm: &mut Vm,
    proto_val: Value,
    props_val: Value,
) -> Result<Value, Value> {
    let proto = if proto_val.is_null() {
        HeapPtr32::NULL
    } else if proto_val.is_object() {
        proto_val.as_ptr().unwrap()
    } else {
        return Err(vm.make_type_error("Object prototype may only be an Object or null"));
    };
    let saved = vm.push_root(props_val);
    let obj = alloc_object_with_proto(vm, proto, 4).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    if proto.is_null() && vm.state.null_proto_shape_id == 0 {
        vm.state.null_proto_shape_id =
            unsafe { (*(vm.heap.ptr_to_raw(obj) as *const ibex_heap::ObjectCell)).header.extra };
    }
    let r_obj = vm.push_root(Value::from_object(obj));
    let pv = vm.root_at(saved);
    if !pv.is_undefined() {
        let ov = vm.root_at(r_obj);
        if let Err(e) = builtin_define_properties(vm, ov, pv) {
            vm.pop_roots(saved);
            return Err(e);
        }
    }
    let out = vm.root_at(r_obj);
    vm.pop_roots(saved);
    Ok(out)
}

/// `Object.prototype.propertyIsEnumerable(V)` per ES2024 20.1.3.4.
pub fn builtin_property_is_enumerable(
    vm: &mut Vm,
    this_val: Value,
    key: Value,
) -> Result<Value, Value> {
    let saved = vm.push_root(this_val);
    let r_key = vm.push_root(key);
    // ES2024 §20.1.3.4 step 1: ToPropertyKey(V) BEFORE ToObject(this)!
    let atom = crate::es2024_wave2::to_property_key_atom(vm, vm.root_at(r_key))
        .inspect_err(|_| vm.pop_roots(saved))?;
    let key_norm = if let Some(sid) = vm.roots.atoms.symbol_for_atom(atom) {
        Value::from_symbol(sid)
    } else {
        let s = vm.roots.atoms.get_str(atom).to_owned();
        let sp = vm.alloc_str(&s).map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("oom")
        })?;
        Value::from_string(sp)
    };
    let r_kn = vm.push_root(key_norm);
    let obj = to_object(vm, vm.root_at(saved)).inspect_err(|_| vm.pop_roots(saved))?;
    let r_obj = vm.push_root(obj);
    let desc = builtin_get_own_property_descriptor(vm, vm.root_at(r_obj), vm.root_at(r_kn))
        .inspect_err(|_| vm.pop_roots(saved))?;
    if desc.is_undefined() {
        vm.pop_roots(saved);
        return Ok(Value::FALSE);
    }
    let r_desc = vm.push_root(desc);
    let a_enum = vm.roots.atoms.intern("enumerable");
    let ev = get_prop_result(vm, vm.root_at(r_desc), a_enum, None)
        .inspect_err(|_| vm.pop_roots(saved))?;
    let b = unsafe { value_to_bool(vm.heap.cage_base(), ev) };
    vm.pop_roots(saved);
    Ok(Value::from_bool(b))
}

/// `Object.keys / values / entries` when the target is a `Proxy` (`EnumerableOwnPropertyNames`).
pub fn builtin_object_keys_proxy(vm: &mut Vm, proxy_val: Value, mode: u8) -> Result<Value, Value> {
    let p_ptr = proxy_val.as_ptr().unwrap();
    let (revoked, target, handler) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(p_ptr) as *const ProxyCell);
        (c.header.extra, c.target, c.handler)
    };
    if revoked != 0 || target.is_null() || handler.is_null() {
        return Err(vm.make_type_error("Cannot perform operation on a proxy that has been revoked"));
    }
    let saved = vm.push_root(proxy_val);
    let r_tgt = vm.push_root(Value::from_object(target));
    let r_hdl = vm.push_root(Value::from_object(handler));

    // Step 1: O.[[OwnPropertyKeys]]() — delegate to proxy_own_keys for full ES2024 invariant checks!
    let keys_arr = crate::proxy::proxy_own_keys(vm, p_ptr).inspect_err(|_| vm.pop_roots(saved))?;
    let k_ptr = keys_arr.as_ptr().unwrap();
    let k_len = crate::array::array_len(vm, k_ptr);
    let mut key_vals = Vec::with_capacity(k_len);
    for i in 0..k_len {
        key_vals.push(crate::array::array_get(vm, k_ptr, i));
    }

    // Root collected keys
    let key_base = vm.roots.handles.len();
    for &k in &key_vals {
        vm.push_root(k);
    }
    let arr = alloc_array(vm, key_vals.len(), ElementsKind::PackedValues).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let r_arr = vm.push_root(Value::from_object(arr));
    let a_gopd = vm.roots.atoms.intern("getOwnPropertyDescriptor");
    let a_enum = vm.roots.atoms.intern("enumerable");

    for i in 0..key_vals.len() {
        let k = vm.root_at(key_base + i);
        if !k.is_string() {
            continue;
        }
        // Step 4.a.i: Let desc be ? O.[[GetOwnProperty]](key).
        let gopd_trap = get_prop_result(vm, vm.root_at(r_hdl), a_gopd, None)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let desc = if gopd_trap.is_undefined() || gopd_trap.is_null() {
            builtin_get_own_property_descriptor(vm, vm.root_at(r_tgt), vm.root_at(key_base + i))
                .inspect_err(|_| vm.pop_roots(saved))?
        } else {
            if !crate::proxy::is_callable(vm, gopd_trap) {
                vm.pop_roots(saved);
                return Err(
                    vm.make_type_error("Proxy getOwnPropertyDescriptor trap is not a function")
                );
            }
            let r_gt = vm.push_root(gopd_trap);
            let res = vm
                .call_value(
                    vm.root_at(r_gt),
                    vm.root_at(r_hdl),
                    &[vm.root_at(r_tgt), vm.root_at(key_base + i)],
                )
                .inspect_err(|_| vm.pop_roots(saved))?;
            vm.pop_roots(r_gt);
            res
        };
        if desc.is_undefined() {
            continue;
        }
        if !desc.is_object() {
            vm.pop_roots(saved);
            return Err(vm.make_type_error(
                "Proxy getOwnPropertyDescriptor trap must return object or undefined",
            ));
        }
        let r_desc = vm.push_root(desc);
        let ev = get_prop_result(vm, vm.root_at(r_desc), a_enum, None)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let is_enum = unsafe { value_to_bool(vm.heap.cage_base(), ev) };
        vm.pop_roots(r_desc);
        if !is_enum {
            continue;
        }
        let k_live = vm.root_at(key_base + i);
        let item = match mode {
            0 => k_live,
            1 => {
                let name =
                    unsafe { heap_string_to_rust(&vm.heap, k_live.as_ptr().unwrap()) };
                let atom = vm.roots.atoms.intern(&name);
                get_prop_result(vm, vm.root_at(saved), atom, None)
                    .inspect_err(|_| vm.pop_roots(saved))?
            }
            _ => {
                let name =
                    unsafe { heap_string_to_rust(&vm.heap, k_live.as_ptr().unwrap()) };
                let atom = vm.roots.atoms.intern(&name);
                let v = get_prop_result(vm, vm.root_at(saved), atom, None)
                    .inspect_err(|_| vm.pop_roots(saved))?;
                let r_v = vm.push_root(v);
                let pair = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
                let r_pair = vm.push_root(Value::from_object(pair));
                let _ = array_push(
                    vm,
                    vm.root_at(r_pair).as_ptr().unwrap(),
                    vm.root_at(key_base + i),
                );
                let _ = array_push(vm, vm.root_at(r_pair).as_ptr().unwrap(), vm.root_at(r_v));
                let pv = vm.root_at(r_pair);
                vm.pop_roots(r_v);
                pv
            }
        };
        let _ = array_push(vm, vm.root_at(r_arr).as_ptr().unwrap(), item);
    }
    let res = vm.root_at(r_arr);
    vm.pop_roots(saved);
    Ok(res)
}

/// Determine `Object.prototype.toString` fallback tag for boxed primitives, `arguments`,
/// and `Proxy` targets (including `async function`).
pub fn object_to_string_special_tag(vm: &mut Vm, val: Value) -> Option<&'static str> {
    if !val.is_object() {
        return None;
    }
    // Check boxed primitive wrapper first
    if let Some(prim) = unbox_primitive(vm, val) {
        if prim.is_number() {
            return Some("[object Number]");
        }
        if prim.is_bool() {
            return Some("[object Boolean]");
        }
        if prim.is_string() {
            return Some("[object String]");
        }
        if prim.is_symbol() {
            return Some("[object Symbol]");
        }
        if prim.is_bigint() {
            return Some("[object BigInt]");
        }
    }
    // Unwrap Proxy chain for built-in internal slot checks (e.g. async function proxy)
    let mut cur = val;
    for _ in 0..64 {
        let ptr = cur.as_ptr()?;
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Proxy) => {
                let c = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ProxyCell) };
                if c.header.extra != 0 || c.target.is_null() {
                    break;
                }
                cur = Value::from_object(c.target);
            }
            Some(CellKind::Closure) => {
                let (fn_id, mod_id) = unsafe {
                    let cl = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ClosureCell);
                    (cl.header.extra as usize, cl.module_id as usize)
                };
                if let Some(fm) = vm.modules.get(mod_id).and_then(|m| m.func_metas.get(fn_id)) {
                    let is_async = (fm.flags & ibex_bc::FUNC_FLAG_ASYNC) != 0;
                    let is_gen = (fm.flags & ibex_bc::FUNC_FLAG_GENERATOR) != 0;
                    if is_async && is_gen {
                        return Some("[object AsyncGeneratorFunction]");
                    }
                    if is_async {
                        return Some("[object AsyncFunction]");
                    }
                    if is_gen {
                        return Some("[object GeneratorFunction]");
                    }
                }
                return Some("[object Function]");
            }
            Some(CellKind::Array) => {
                let props =
                    unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props };
                if !props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell))
                            .header
                            .extra
                    };
                    let a_args = vm.roots.atoms.intern_internal(ARGUMENTS_TAG_KEY);
                    if vm.shapes.lookup(ps, a_args).is_some() {
                        return Some("[object Arguments]");
                    }
                }
                break;
            }
            Some(CellKind::RegExp) => return Some("[object RegExp]"),
            Some(CellKind::Object) => {
                let a_args = vm.roots.atoms.intern_internal(ARGUMENTS_TAG_KEY);
                if vm.shapes.lookup(hdr.extra, a_args).is_some() {
                    return Some("[object Arguments]");
                }
                let a_date = vm.roots.atoms.intern_internal("\0@date_ms");
                if vm.shapes.lookup(hdr.extra, a_date).is_some() {
                    return Some("[object Date]");
                }
                let a_err = vm.roots.atoms.intern_internal("\0@error");
                if vm.shapes.lookup(hdr.extra, a_err).is_some() {
                    return Some("[object Error]");
                }
                break;
            }
            _ => break,
        }
    }
    None
}

/// Dispatch ES2024 Wave 6 builtins (`propertyIsEnumerable`, `TypedArray` accessors, primitive `valueOf`).
pub fn dispatch_es2024(
    vm: &mut Vm,
    id: BuiltinId,
    this_val: Value,
    args: &[Value],
) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    match id {
        BuiltinId::ObjectProtoPropertyIsEnumerable => {
            builtin_property_is_enumerable(vm, this_val, arg0)
        }
        BuiltinId::TypedArrayCtor => {
            Err(vm.make_type_error("Abstract class TypedArray not directly constructable"))
        }
        BuiltinId::TypedArrayBufferGetter
        | BuiltinId::TypedArrayByteLengthGetter
        | BuiltinId::TypedArrayByteOffsetGetter
        | BuiltinId::TypedArrayLengthGetter => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("TypedArray getter called on non-TypedArray"));
            }
            let ptr = this_val.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() != Some(CellKind::TypedArray) {
                return Err(vm.make_type_error("TypedArray getter called on non-TypedArray"));
            }
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            let eff_len = typed_array_effective_len(vm, ta);
            match id {
                BuiltinId::TypedArrayBufferGetter => Ok(Value::from_object(ta.buffer)),
                BuiltinId::TypedArrayLengthGetter => Ok(Value::from_f64(eff_len as f64)),
                BuiltinId::TypedArrayByteOffsetGetter => {
                    Ok(Value::from_f64(if eff_len == 0 && crate::typed_array::is_typed_array_detached(vm, ta) { 0.0 } else { ta.byte_offset as f64 }))
                }
                BuiltinId::TypedArrayByteLengthGetter => {
                    let bl = crate::typed_array::typed_array_effective_byte_len(vm, ta);
                    Ok(Value::from_f64(bl as f64))
                }
                _ => unreachable!(),
            }
        }
        BuiltinId::NumberValueOf => {
            if this_val.is_number() {
                return Ok(this_val);
            }
            if let Some(p) = unbox_primitive(vm, this_val)
                && p.is_number()
            {
                return Ok(p);
            }
            Err(vm.make_type_error("Number.prototype.valueOf requires a Number"))
        }
        BuiltinId::BooleanValueOf => {
            if this_val.is_bool() {
                return Ok(this_val);
            }
            if let Some(p) = unbox_primitive(vm, this_val)
                && p.is_bool()
            {
                return Ok(p);
            }
            Err(vm.make_type_error("Boolean.prototype.valueOf requires a Boolean"))
        }
        BuiltinId::StringValueOf => {
            if this_val.is_string() {
                return Ok(this_val);
            }
            if let Some(p) = unbox_primitive(vm, this_val)
                && p.is_string()
            {
                return Ok(p);
            }
            Err(vm.make_type_error("String.prototype.valueOf requires a String"))
        }
        BuiltinId::ThrowTypeErrorAccessor => {
            Err(vm.make_type_error("'caller', 'callee', and 'arguments' properties may not be accessed on strict mode functions or the arguments objects for calls to them"))
        }
        BuiltinId::TagArgumentsObj => {
            if !arg0.is_object() {
                return Ok(arg0);
            }
            let ptr = arg0.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() != Some(CellKind::Array) {
                return Ok(arg0);
            }
            let mut scope = vm.root_scope();
            let h_arr = scope.root(arg0);
            let len = crate::array::array_len(scope.vm_ref(), ptr);
            let op = scope.vm_ref().roots.intrinsics.object_proto;
            let obj = alloc_object_with_proto(scope.vm(), op, (len + 4).min(32) as u16)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_obj = scope.root(Value::from_object(obj));
            for i in 0..len {
                let v = crate::array::array_get(scope.vm_ref(), scope.get_ptr(h_arr), i);
                let a = scope.vm().roots.atoms.intern(&i.to_string());
                let op_p = scope.get_ptr(h_obj);
                let _ = put_own_prop_unchecked(scope.vm(), op_p, a, v);
            }
            let op_p = scope.get_ptr(h_obj);
            let _ = crate::es2024_wave::def_attrs_oom(
                scope.vm(),
                op_p,
                "length",
                Value::from_f64(len as f64),
                true,
                false,
                true,
            );
            let a_iter_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_ITERATOR);
            let a_vals = scope.vm().roots.atoms.intern("values");
            let ap = Value::from_object(scope.vm_ref().roots.intrinsics.array_proto);
            let arr_vals = crate::object::get_prop_by_atom(scope.vm(), ap, a_vals);
            let op_p = scope.get_ptr(h_obj);
            let _ = crate::es2024_wave::def_attrs_oom(
                scope.vm(),
                op_p,
                &a_iter_k,
                arr_vals,
                true,
                false,
                true,
            );
            // Install strict-mode non-configurable %ThrowTypeError% accessor for `callee`
            // directly from Function.prototype's own `caller` accessor slot (zero temp objects/strings!).
            let fp_ptr = scope.vm_ref().roots.intrinsics.function_proto;
            let a_caller = scope.vm().roots.atoms.intern("caller");
            let fp_sh = unsafe {
                (*(scope.vm_ref().heap.ptr_to_raw(fp_ptr) as *const ibex_heap::ObjectCell))
                    .header
                    .extra
            };
            if let Some(cdesc) = scope.vm_ref().shapes.lookup(fp_sh, a_caller)
                && (cdesc.attrs & crate::shape::PROP_ACCESSOR) != 0
            {
                let pair_val = crate::object::read_own_slot(scope.vm_ref(), fp_ptr, cdesc.slot);
                let h_pair = scope.root(pair_val);
                let a_callee = scope.vm().roots.atoms.intern("callee");
                let op_p = scope.get_ptr(h_obj);
                let pv = scope.get(h_pair);
                let _ = crate::object::put_own_prop_with_attrs(
                    scope.vm(),
                    op_p,
                    a_callee,
                    pv,
                    crate::shape::PROP_ACCESSOR,
                );
            }
            let a_args = scope.vm().roots.atoms.intern_internal(ARGUMENTS_TAG_KEY);
            let op_p = scope.get_ptr(h_obj);
            let _ = put_own_prop_unchecked(scope.vm(), op_p, a_args, Value::TRUE);
            Ok(scope.get(h_obj))
        }
        BuiltinId::SetGeneratorProto => {
            if arg0.is_object() {
                let callee = unsafe { (*vm.state.fp).closure };
                let saved = vm.push_root(arg0);
                let r_callee = vm.push_root(callee);
                let proto_v = if callee.is_object() {
                    get_prop_result(vm, callee, vm.wk.prototype, None)
                        .unwrap_or(Value::UNDEFINED)
                } else {
                    Value::UNDEFINED
                };
                let callee_live = vm.root_at(r_callee);
                let target_proto = if proto_v.is_object() {
                    proto_v.as_ptr().unwrap()
                } else if callee_live.is_object() && closure_async_gen_flags(vm, callee_live.as_ptr().unwrap()).0 {
                    async_generator_proto(vm)
                } else {
                    generator_proto(vm)
                };
                let iter_ptr = vm.root_at(saved).as_ptr().unwrap();
                let _ = crate::object::set_prototype_of(vm, iter_ptr, target_proto);
                let out = vm.root_at(saved);
                vm.pop_roots(saved);
                return Ok(out);
            }
            Ok(arg0)
        }
        _ => Ok(Value::UNDEFINED),
    }
}

/// `Reflect.construct(target, argumentsList, newTarget?)` per ES2024 28.1.2.
pub fn builtin_reflect_construct(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    let arg_list = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let new_target = args.get(2).copied().unwrap_or(target);
    if !is_constructor(vm, target) {
        return Err(vm.make_type_error("Reflect.construct target is not a constructor"));
    }
    if !is_constructor(vm, new_target) {
        return Err(vm.make_type_error("Reflect.construct newTarget is not a constructor"));
    }
    if !arg_list.is_object() {
        return Err(vm.make_type_error("Reflect.construct argumentsList must be an object"));
    }
    let saved = vm.push_root(target);
    let r_list = vm.push_root(arg_list);
    let r_nt = vm.push_root(new_target);

    // CreateListFromArrayLike(argumentsList)
    let len_v = get_prop_result(vm, vm.root_at(r_list), vm.wk.length, None)
        .inspect_err(|_| vm.pop_roots(saved))?;
    let len_f = crate::coerce::to_number(vm, len_v).inspect_err(|_| vm.pop_roots(saved))?;
    let raw_len = if len_f.is_nan() || len_f <= 0.0 {
        0u64
    } else if len_f >= u64::MAX as f64 {
        u64::MAX
    } else {
        len_f.trunc() as u64
    };
    let len = crate::builtins::apply_arg_count(vm, raw_len).inspect_err(|_| vm.pop_roots(saved))?;
    let arg_base = vm.roots.handles.len();
    for i in 0..len {
        let a_i = vm.roots.atoms.intern(&i.to_string());
        let elem = get_prop_result(vm, vm.root_at(r_list), a_i, None)
            .inspect_err(|_| vm.pop_roots(saved))?;
        vm.push_root(elem);
    }

    // Per ES2024 GetPrototypeFromConstructor(newTarget, fallback): read `newTarget.prototype`
    // (propagating any getter exception!).
    let proto_val = get_prop_result(vm, vm.root_at(r_nt), vm.wk.prototype, None)
        .inspect_err(|_| vm.pop_roots(saved))?;
    let r_proto = vm.push_root(proto_val);

    let call_args: Vec<Value> = (0..len).map(|i| vm.root_at(arg_base + i)).collect();
    let t_live = vm.root_at(saved);
    let ptr = t_live.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    let res = match hdr.kind() {
        Some(CellKind::NativeFn) => {
            let (extra, aux, bound_cap, name_str) = unsafe {
                let nf = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::NativeFnCell);
                (nf.header.extra, nf.header.aux(), nf.bound_cap, nf.name_str)
            };
            let bid = BuiltinId::from_u32(extra);
            if !bid.is_constructor(bound_cap) {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Reflect.construct target is not a constructor"));
            }
            if bid == BuiltinId::DateCtor {
                crate::date::construct_date_obj(vm, &call_args)
            } else if bid == BuiltinId::RegExpCtor {
                let p = call_args.first().copied().unwrap_or(Value::UNDEFINED);
                let f = call_args.get(1).copied().unwrap_or(Value::UNDEFINED);
                crate::regexp_es2024::builtin_regexp_ctor_slow(vm, p, f, true)
            } else if bid == BuiltinId::BoundCallback {
                if let Some(crate::vm::BoundCallback::BoundFn {
                    target,
                    preset_args,
                    ..
                }) = vm.roots.bound_callbacks.get(bound_cap as usize).cloned()
                {
                    let mut combined = preset_args;
                    combined.extend_from_slice(&call_args);
                    let nt = vm.root_at(r_nt);
                    let next_nt = if nt == vm.root_at(saved) { target } else { nt };
                    let arr = crate::array::alloc_array(
                        vm,
                        combined.len().max(2),
                        ibex_heap::ElementsKind::PackedValues,
                    )
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                    let r_a = vm.push_root(Value::from_object(arr));
                    for v in combined {
                        let _ = crate::array::array_push(vm, vm.root_at(r_a).as_ptr().unwrap(), v);
                    }
                    let al = vm.root_at(r_a);
                    vm.pop_roots(r_a);
                    builtin_reflect_construct(vm, &[target, al, next_nt])
                } else {
                    Err(vm.make_type_error("Reflect.construct target is not a constructor"))
                }
            } else {
                vm.dispatch_native(bid, aux, name_str, Value::UNDEFINED, &call_args, bound_cap)
            }
        }
        Some(CellKind::Closure) => {
            let p_val = vm.root_at(r_proto);
            let proto_ptr = if p_val.is_object() {
                p_val.as_ptr().unwrap()
            } else {
                vm.roots.intrinsics.object_proto
            };
            let inst = alloc_object_with_proto(vm, proto_ptr, 4).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let inst_v = Value::from_object(inst);
            let r_inst = vm.push_root(inst_v);
            let expected_fp = unsafe { vm.state.fp.add(1) as usize };
            vm.construct_targets.push((expected_fp, r_nt));
            let res = vm.construct_closure(vm.root_at(saved), inst_v, &call_args);
            vm.construct_targets.pop();
            let inst_live = vm.root_at(r_inst);
            match res {
                Ok(v) if v.is_object() => Ok(v),
                Ok(_) => Ok(inst_live),
                Err(e) => Err(e),
            }
        }
        Some(CellKind::Proxy) => {
            let nt_live = vm.root_at(r_nt);
            crate::proxy::proxy_construct(vm, ptr, &call_args, nt_live)
        }
        _ => Err(vm.make_type_error("Reflect.construct target is not a constructor")),
    };
    if let Ok(v) = res {
        let p_val = vm.root_at(r_proto);
        if v.is_object() && p_val.is_object() && vm.root_at(r_nt) != vm.root_at(saved) {
            let _ =
                crate::object::set_prototype_of(vm, v.as_ptr().unwrap(), p_val.as_ptr().unwrap());
        }
    }
    vm.pop_roots(saved);
    res
}

/// Return the `[[Prototype]]` heap pointer of `val` (or `HeapPtr32::NULL`).
pub fn prototype_of(vm: &Vm, val: Value) -> HeapPtr32 {
    if val.is_string() {
        return vm.roots.intrinsics.string_proto;
    }
    if val.is_number() {
        return vm.roots.intrinsics.number_proto;
    }
    if val.is_bool() {
        return vm.roots.intrinsics.boolean_proto;
    }
    if val.is_bigint() {
        return vm.roots.intrinsics.bigint_proto;
    }
    if val.is_symbol() {
        return vm.roots.intrinsics.symbol_proto;
    }
    if !val.is_object() {
        return HeapPtr32::NULL;
    }
    let ptr = val.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => unsafe { (*(raw as *const ibex_heap::ObjectCell)).proto },
        Some(CellKind::Array) => unsafe { (*(raw as *const ibex_heap::ArrayCell)).proto },
        Some(CellKind::Closure) => {
            let p = unsafe { (*(raw as *const ibex_heap::ClosureCell)).proto };
            if p == vm.roots.intrinsics.function_proto {
                match closure_async_gen_flags(vm, ptr) {
                    (true, true) => async_generator_fn_proto(vm),
                    (false, true) => generator_fn_proto(vm),
                    (true, false) => async_fn_proto(vm),
                    (false, false) => p,
                }
            } else {
                p
            }
        }
        Some(CellKind::NativeFn) => unsafe { (*(raw as *const ibex_heap::NativeFnCell)).proto },
        Some(CellKind::ArrayBuffer) => {
            let p = unsafe { (*(raw as *const ibex_heap::ArrayBufferCell)).proto };
            if p.is_null() {
                vm.roots.intrinsics.array_buffer_proto
            } else {
                p
            }
        }
        Some(CellKind::TypedArray) => unsafe { (*(raw as *const TypedArrayCell)).proto },
        Some(CellKind::RegExp) => unsafe { (*(raw as *const ibex_heap::RegExpCell)).proto },
        Some(CellKind::Promise) => unsafe { (*(raw as *const ibex_heap::PromiseCell)).proto },
        Some(CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet) => unsafe {
            (*(raw as *const ibex_heap::CollectionCell)).proto
        },
        Some(CellKind::WeakRef) => unsafe { (*(raw as *const ibex_heap::WeakRefCell)).proto },
        Some(CellKind::Proxy) => {
            let t = unsafe { (*(raw as *const ProxyCell)).target };
            if t.is_null() {
                HeapPtr32::NULL
            } else {
                prototype_of(vm, Value::from_object(t))
            }
        }
        _ => HeapPtr32::NULL,
    }
}

/// Lazily materialize `fn.prototype` with non-enumerable `prototype.constructor = fn`
/// (or an empty object inheriting `%GeneratorPrototype%` for generator functions).
pub fn ensure_closure_prototype(vm: &mut Vm, receiver: Value) -> Result<Value, Value> {
    let saved = vm.push_root(receiver);
    if receiver.is_object() {
        let (is_async, is_gen) = closure_async_gen_flags(vm, receiver.as_ptr().unwrap());
        if is_gen {
            let gp = if is_async {
                async_generator_proto(vm)
            } else {
                generator_proto(vm)
            };
            if let Ok(proto_obj) = alloc_object_with_proto(vm, gp, 2) {
                let r_p = vm.push_root(Value::from_object(proto_obj));
                let _ = put_own_prop_unchecked(
                    vm,
                    vm.root_at(saved).as_ptr().unwrap(),
                    vm.wk.prototype,
                    vm.root_at(r_p),
                );
                let out = vm.root_at(r_p);
                vm.pop_roots(saved);
                return Ok(out);
            }
        }
    }
    if let Ok(proto_obj) = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 4) {
        let r_proto = vm.push_root(Value::from_object(proto_obj));
        let op = vm.roots.intrinsics.object_proto;
        if let Ok(desc) = alloc_object_with_proto(vm, op, 4) {
            let r_desc = vm.push_root(Value::from_object(desc));
            let a_v = vm.roots.atoms.intern("value");
            let a_w = vm.roots.atoms.intern("writable");
            let a_e = vm.roots.atoms.intern("enumerable");
            let a_c = vm.roots.atoms.intern("configurable");
            let d_ptr = vm.root_at(r_desc).as_ptr().unwrap();
            let _ = put_own_prop_unchecked(vm, d_ptr, a_v, vm.root_at(saved));
            let _ =
                put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_w, Value::TRUE);
            let _ =
                put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_e, Value::FALSE);
            let _ =
                put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_c, Value::TRUE);
            if let Ok(ck) = vm.alloc_ascii(b"constructor") {
                let p_val = vm.root_at(r_proto);
                let d_val = vm.root_at(r_desc);
                let _ = crate::descriptor::builtin_define_property(
                    vm,
                    p_val,
                    Value::from_string(ck),
                    d_val,
                );
            }
        }
        let fn_live = vm.root_at(saved).as_ptr().unwrap();
        let proto_live = vm.root_at(r_proto);
        let _ = put_own_prop_unchecked(vm, fn_live, vm.wk.prototype, proto_live);
        let out = vm.root_at(r_proto);
        vm.pop_roots(saved);
        return Ok(out);
    }
    vm.pop_roots(saved);
    Ok(Value::UNDEFINED)
}

/// GC-safe cycle map for `structuredClone`: linear scan for small graphs (<= 16 nodes),
/// upgrading to a GC-epoch-validated `HashMap<HeapPtr32, usize>` for O(N) large-graph clones.
struct CloneSeen {
    pairs: Vec<(usize, usize)>,
    index: std::collections::HashMap<HeapPtr32, usize>,
    gc_epoch: u64,
}

impl CloneSeen {
    fn new() -> Self {
        Self {
            pairs: Vec::new(),
            index: std::collections::HashMap::new(),
            gc_epoch: 0,
        }
    }
    fn get(&mut self, vm: &Vm, ptr: HeapPtr32) -> Option<Value> {
        if self.pairs.len() <= 16 {
            for &(src_r, dst_r) in &self.pairs {
                if vm.root_at(src_r).as_ptr() == Some(ptr) {
                    return Some(vm.root_at(dst_r));
                }
            }
            return None;
        }
        let epoch = vm.heap.minor_gcs.wrapping_add(vm.heap.major_gcs);
        if self.index.is_empty() || self.gc_epoch != epoch {
            self.index.clear();
            self.index.reserve(self.pairs.len());
            for &(src_r, dst_r) in &self.pairs {
                if let Some(p) = vm.root_at(src_r).as_ptr() {
                    self.index.insert(p, dst_r);
                }
            }
            self.gc_epoch = epoch;
        }
        self.index.get(&ptr).map(|&dst_r| vm.root_at(dst_r))
    }
    fn push(&mut self, vm: &Vm, src_r: usize, dst_r: usize) {
        self.pairs.push((src_r, dst_r));
        let epoch = vm.heap.minor_gcs.wrapping_add(vm.heap.major_gcs);
        if !self.index.is_empty()
            && self.gc_epoch == epoch
            && let Some(p) = vm.root_at(src_r).as_ptr()
        {
            self.index.insert(p, dst_r);
        }
    }
}

/// `structuredClone(value)` builtin entry point.
pub fn builtin_structured_clone(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let v = args.first().copied().unwrap_or(Value::UNDEFINED);
    let mut seen = CloneSeen::new();
    let saved = vm.roots.handles.len();
    let res = structured_clone_val(vm, v, &mut seen, 0);
    vm.pop_roots(saved);
    res
}

/// Deep structural clone supporting primitives, ArrayBuffer, TypedArrays, DataView, Date, RegExp,
/// Array, plain Objects, and circular references.
fn structured_clone_val(
    vm: &mut Vm,
    val: Value,
    seen: &mut CloneSeen,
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
    if let Some(existing) = seen.get(vm, ptr) {
        return Ok(existing);
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayBufferCell) };
            let len = ab.header.extra as usize;
            if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                return Err(vm.make_type_error("Cannot clone detached ArrayBuffer"));
            }
            let r_src = vm.push_root(val);
            let new_ab = crate::typed_array::alloc_array_buffer(vm, len).map_err(|_| {
                vm.pop_roots(r_src);
                vm.make_range_error("Out of memory")
            })?;
            let src_ptr = vm.root_at(r_src).as_ptr().unwrap();
            vm.pop_roots(r_src);
            if len > 0 {
                let src_h = unsafe {
                    (*(vm.heap.ptr_to_raw(src_ptr) as *const ibex_heap::ArrayBufferCell)).ept_handle
                };
                let dst_h = unsafe {
                    (*(vm.heap.ptr_to_raw(new_ab) as *const ibex_heap::ArrayBufferCell)).ept_handle
                };
                if let (Some((sdp, slen)), Some((ddp, dlen))) = (
                    vm.heap.ept.resolve(src_h, ibex_heap::EPT_KIND_BUFFER),
                    vm.heap.ept.resolve(dst_h, ibex_heap::EPT_KIND_BUFFER),
                ) && len <= slen
                    && len <= dlen
                {
                    unsafe { core::ptr::copy_nonoverlapping(sdp, ddp, len) };
                }
            }
            Ok(Value::from_object(new_ab))
        }
        Some(CellKind::TypedArray) => {
            let Some(kind) = crate::typed_array::typed_array_kind_from_u16(hdr.aux()) else {
                return Err(vm.make_type_error("Cannot clone TypedArray"));
            };
            let (elem_len, byte_off, byte_len) = {
                let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
                if crate::typed_array::is_typed_array_detached(vm, ta) {
                    return Err(vm.make_type_error("Cannot clone detached TypedArray"));
                }
                (
                    typed_array_effective_len(vm, ta),
                    ta.byte_offset as usize,
                    crate::typed_array::typed_array_effective_byte_len(vm, ta),
                )
            };
            let r_src = vm.push_root(val);
            let new_ta = crate::typed_array::alloc_typed_array(vm, kind, elem_len).map_err(|_| {
                vm.pop_roots(r_src);
                vm.make_range_error("Out of memory")
            })?;
            let src_ptr = vm.root_at(r_src).as_ptr().unwrap();
            vm.pop_roots(r_src);
            if byte_len > 0 {
                let src_h = unsafe { (*(vm.heap.ptr_to_raw(src_ptr) as *const TypedArrayCell)).ept_handle };
                let dst_h = unsafe { (*(vm.heap.ptr_to_raw(new_ta) as *const TypedArrayCell)).ept_handle };
                if let (Some((sdp, slen)), Some((ddp, dlen))) = (
                    vm.heap.ept.resolve(src_h, ibex_heap::EPT_KIND_BUFFER),
                    vm.heap.ept.resolve(dst_h, ibex_heap::EPT_KIND_BUFFER),
                ) && byte_off.checked_add(byte_len).is_some_and(|e| e <= slen)
                    && byte_len <= dlen
                {
                    unsafe { core::ptr::copy_nonoverlapping(sdp.add(byte_off), ddp, byte_len) };
                }
            }
            Ok(Value::from_object(new_ta))
        }
        Some(CellKind::RegExp) => {
            let re = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell) };
            let pat = unsafe { heap_string_to_rust(&vm.heap, re.source) };
            let fl = crate::regexp::flags_to_string(re.flags);
            crate::regexp_js::alloc_regexp(vm, &pat, &fl)
        }
        Some(CellKind::Array) => {
            let r_src = vm.push_root(val);
            let (len, is_packed_double, is_packed_values) = unsafe {
                let ac = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell);
                let l = ac.header.extra as usize;
                let aux = ac.header.aux();
                let no_props = ac.props.is_null();
                let pd = no_props
                    && aux == (ElementsKind::PackedDouble as u16)
                    && (l == 0
                        || (!ac.storage.is_null()
                            && (*(vm.heap.ptr_to_raw(ac.storage) as *const ibex_heap::DoubleArrayCell))
                                .len as usize
                                == l));
                let pv = no_props
                    && aux == (ElementsKind::PackedValues as u16)
                    && (l == 0
                        || (!ac.storage.is_null()
                            && (*(vm.heap.ptr_to_raw(ac.storage)
                                as *const ibex_heap::SmallValueArrayCell))
                                .len as usize
                                == l));
                (l, pd, pv)
            };
            if is_packed_double {
                let out = alloc_array(vm, len, ElementsKind::PackedDouble)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                let r_dst = vm.push_root(Value::from_object(out));
                seen.push(vm, r_src, r_dst);
                if len > 0 {
                    let sp = vm.root_at(r_src).as_ptr().unwrap();
                    let dp = vm.root_at(r_dst).as_ptr().unwrap();
                    unsafe {
                        let base = vm.heap.cage_base();
                        let src_st = (*(base.add(sp.raw() as usize) as *const ibex_heap::ArrayCell)).storage;
                        let dst_ac = &mut *(base.add(dp.raw() as usize) as *mut ibex_heap::ArrayCell);
                        dst_ac.header.extra = len as u32;
                        let dst_da = base.add(dst_ac.storage.raw() as usize);
                        (*(dst_da as *mut ibex_heap::DoubleArrayCell)).len = len as u32;
                        let s_f64 = base.add(src_st.raw() as usize).add(16) as *const f64;
                        let d_f64 = dst_da.add(16) as *mut f64;
                        core::ptr::copy_nonoverlapping(s_f64, d_f64, len);
                    }
                }
                return Ok(vm.root_at(r_dst));
            }
            if is_packed_values {
                let out = alloc_array(vm, len.max(4), ElementsKind::PackedValues)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                let r_dst = vm.push_root(Value::from_object(out));
                seen.push(vm, r_src, r_dst);
                for i in 0..len {
                    let sp = vm.root_at(r_src).as_ptr().unwrap();
                    let v = crate::array::array_get(vm, sp, i);
                    let cloned = structured_clone_val(vm, v, seen, depth + 1)?;
                    array_push(vm, vm.root_at(r_dst).as_ptr().unwrap(), cloned)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                }
                return Ok(vm.root_at(r_dst));
            }
            let out = alloc_array(vm, len.max(4), ElementsKind::HoleyValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            crate::array::array_set_length(vm, out, len as u32)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r_dst = vm.push_root(Value::from_object(out));
            seen.push(vm, r_src, r_dst);
            for i in 0..len {
                let sp = vm.root_at(r_src).as_ptr().unwrap();
                if crate::array::array_has(vm, sp, i) {
                    let v = crate::array::array_get(vm, sp, i);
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
                if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                    return Err(vm.make_type_error("Cannot clone detached DataView"));
                }
                let r_src_ab = vm.push_root(Value::from_object(ab_ptr));
                let new_ab = crate::typed_array::alloc_array_buffer(vm, len).map_err(|_| {
                    vm.pop_roots(r_src_ab);
                    vm.make_range_error("Out of memory")
                })?;
                if len > 0 {
                    let sab = vm.root_at(r_src_ab).as_ptr().unwrap();
                    let src_h = unsafe {
                        (*(vm.heap.ptr_to_raw(sab) as *const ibex_heap::ArrayBufferCell)).ept_handle
                    };
                    let dst_h = unsafe {
                        (*(vm.heap.ptr_to_raw(new_ab) as *const ibex_heap::ArrayBufferCell)).ept_handle
                    };
                    if let (Some((sdp, slen)), Some((ddp, dlen))) = (
                        vm.heap.ept.resolve(src_h, ibex_heap::EPT_KIND_BUFFER),
                        vm.heap.ept.resolve(dst_h, ibex_heap::EPT_KIND_BUFFER),
                    ) && off.checked_add(len).is_some_and(|e| e <= slen)
                        && len <= dlen
                    {
                        unsafe { core::ptr::copy_nonoverlapping(sdp.add(off), ddp, len) };
                    }
                }
                let r_ab = vm.push_root(Value::from_object(new_ab));
                let ab_live = vm.root_at(r_ab).as_ptr().unwrap();
                let dv = crate::dataview::alloc_dataview(vm, ab_live, 0, len).map_err(|_| {
                    vm.pop_roots(r_src_ab);
                    vm.make_range_error("Out of memory")
                })?;
                vm.pop_roots(r_src_ab);
                return Ok(Value::from_object(dv));
            }
            let proto = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ObjectCell)).proto };
            if proto == vm.roots.intrinsics.date_proto {
                let ms = crate::date::dispatch_date_and_locale(vm, BuiltinId::DateGetTime, val, &[])?;
                return crate::date::construct_date_obj(vm, &[ms]);
            }
            let r_src = vm.push_root(val);
            let op = vm.roots.intrinsics.object_proto;
            let dst = alloc_object_with_proto(vm, op, 8)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r_dst = vm.push_root(Value::from_object(dst));
            seen.push(vm, r_src, r_dst);
            let src_live = vm.root_at(r_src).as_ptr().unwrap();
            let shape_id =
                unsafe { (*(vm.heap.ptr_to_raw(src_live) as *const ibex_heap::ObjectCell)).header.extra };
            let keys: Vec<(u32, crate::shape::PropDesc)> = crate::descriptor::order_own_prop_keys(
                &vm.roots.atoms,
                vm.shapes.own_keys_in_order(shape_id),
            )
            .into_iter()
            .filter(|&(a, d)| {
                (d.attrs & crate::shape::PROP_ENUMERABLE) != 0
                    && !vm.roots.atoms.is_hidden_atom(a)
            })
            .collect();
            for (atom, desc) in keys {
                let sv = vm.root_at(r_src);
                let v = crate::descriptor::read_own_prop_value(vm, sv, sv.as_ptr().unwrap(), desc)?;
                let cloned = structured_clone_val(vm, v, seen, depth + 1)?;
                put_own_prop_unchecked(vm, vm.root_at(r_dst).as_ptr().unwrap(), atom, cloned)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            Ok(vm.root_at(r_dst))
        }
        _ => Err(vm.make_type_error("Value cannot be cloned")),
    }
}
