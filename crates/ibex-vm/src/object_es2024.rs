//! ES2024 `Object` integrity, `defineProperties`, `ArraySetLength`, `fromEntries`,
//! `Object.prototype.{toString,valueOf,toLocaleString}`, and `Symbol.prototype.toString`.

use crate::array::{array_get, array_has, array_len, array_set_length};
use crate::coerce::to_number;
use crate::collections::{SYM_ITERATOR, SYM_TO_STRING_TAG};
use crate::descriptor::{
    ParsedDesc, builtin_define_property, builtin_get_own_property_descriptor,
    collect_own_property_names, freeze_object, is_object_frozen, is_object_sealed,
    parse_array_index_str, parse_descriptor, prevent_extensions, seal_object,
};
use crate::es2024_ops::{ARGUMENTS_TAG_KEY, to_object, unbox_primitive};
use crate::es2024_wave2::{is_array_es2024, to_property_key_atom};
use crate::object::{
    alloc_object_with_proto, ensure_aux_props, get_prop_result, has_prop_by_atom,
    put_own_prop_unchecked, write_own_slot,
};
use crate::proxy::{
    is_callable, proxy_define_property, proxy_get_own_prop_desc, proxy_has, proxy_is_extensible,
    proxy_own_keys, proxy_prevent_extensions,
};
use crate::shape::{PROP_CONFIGURABLE, PROP_WRITABLE};
use crate::string::{heap_string_to_rust, value_to_bool};
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, ClosureCell, NativeFnCell, ObjectCell, PromiseCell,
    RegExpCell, TypedArrayCell,
};
use ibex_value::{HeapPtr32, Value};

/// Non-throwing `HasProperty(O, P)` across all ordinary and exotic non-Proxy cell kinds.
pub fn has_prop_by_atom_impl(vm: &Vm, receiver: Value, atom: u32) -> bool {
    if !receiver.is_object() {
        return false;
    }
    let mut cur = receiver.as_ptr().unwrap();
    while !cur.is_null() {
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Object) => {
                if vm.shapes.lookup(hdr.extra, atom).is_some()
                    || crate::es2024_ops::boxed_string_atom(vm, Value::from_object(cur), atom)
                        .is_some()
                {
                    return true;
                }
                if atom == vm.wk.proto_key && cur == vm.roots.intrinsics.object_proto {
                    return true;
                }
                cur = unsafe { (*(raw as *const ObjectCell)).proto };
            }
            Some(CellKind::Array) => {
                if atom == vm.wk.length {
                    return true;
                }
                if let Some(i) = parse_array_index_str(vm.roots.atoms.get_str(atom))
                    && array_has(vm, cur, i as usize)
                {
                    return true;
                }
                let arr = unsafe { &*(raw as *const ArrayCell) };
                if !arr.props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(arr.props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if vm.shapes.lookup(ps, atom).is_some() {
                        return true;
                    }
                }
                cur = arr.proto;
            }
            Some(CellKind::Closure | CellKind::NativeFn) => {
                if crate::descriptor::fn_implicit_is_present(vm, cur, atom) {
                    return true;
                }
                let props = aux_props_of(vm, cur);
                if !props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if vm.shapes.lookup(ps, atom).is_some() {
                        return true;
                    }
                }
                cur = crate::object::prototype_of(vm, Value::from_object(cur));
            }
            Some(CellKind::TypedArray) => {
                if let Some(has) = crate::typed_array_es2024::ta_has_prop_numeric(vm, cur, atom) {
                    return has;
                }
                cur = unsafe { (*(raw as *const TypedArrayCell)).proto };
            }
            Some(
                CellKind::RegExp
                | CellKind::Promise
                | CellKind::ArrayBuffer
                | CellKind::Map
                | CellKind::Set
                | CellKind::WeakMap
                | CellKind::WeakSet
                | CellKind::WeakRef,
            ) => {
                if hdr.kind() == Some(CellKind::RegExp)
                    && vm.roots.atoms.get_str(atom) == "lastIndex"
                {
                    return true;
                }
                let props = aux_props_of(vm, cur);
                if !props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if vm.shapes.lookup(ps, atom).is_some() {
                        return true;
                    }
                }
                cur = crate::object::prototype_of(vm, Value::from_object(cur));
            }
            _ => return false,
        }
    }
    false
}

/// Fallible ES2024 `HasProperty(O, P)` supporting Proxy `has` trap anywhere in the prototype chain.
pub fn has_prop_result(vm: &mut Vm, obj: Value, atom: u32) -> Result<bool, Value> {
    if !obj.is_object() {
        return Ok(false);
    }
    let mut cur = obj.as_ptr().unwrap();
    for _ in 0..4096 {
        if cur.is_null() {
            return Ok(false);
        }
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Proxy) => return proxy_has(vm, cur, atom),
            Some(CellKind::Object) => {
                if vm.shapes.lookup(hdr.extra, atom).is_some()
                    || crate::es2024_ops::boxed_string_atom(vm, Value::from_object(cur), atom)
                        .is_some()
                {
                    return Ok(true);
                }
                if atom == vm.wk.proto_key && cur == vm.roots.intrinsics.object_proto {
                    return Ok(true);
                }
                cur = unsafe { (*(raw as *const ObjectCell)).proto };
            }
            Some(CellKind::Array) => {
                if atom == vm.wk.length {
                    return Ok(true);
                }
                if let Some(i) = parse_array_index_str(vm.roots.atoms.get_str(atom))
                    && array_has(vm, cur, i as usize)
                {
                    return Ok(true);
                }
                let arr = unsafe { &*(raw as *const ArrayCell) };
                if !arr.props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(arr.props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if vm.shapes.lookup(ps, atom).is_some() {
                        return Ok(true);
                    }
                }
                cur = arr.proto;
            }
            Some(CellKind::Closure | CellKind::NativeFn) => {
                if crate::descriptor::fn_implicit_is_present(vm, cur, atom) {
                    return Ok(true);
                }
                let props = aux_props_of(vm, cur);
                if !props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if vm.shapes.lookup(ps, atom).is_some() {
                        return Ok(true);
                    }
                }
                cur = crate::object::prototype_of(vm, Value::from_object(cur));
            }
            Some(CellKind::TypedArray) => {
                if let Some(has) = crate::typed_array_es2024::ta_has_prop_numeric(vm, cur, atom) {
                    return Ok(has);
                }
                let props = aux_props_of(vm, cur);
                if !props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if vm.shapes.lookup(ps, atom).is_some() {
                        return Ok(true);
                    }
                }
                cur = unsafe { (*(raw as *const TypedArrayCell)).proto };
            }
            Some(
                CellKind::RegExp
                | CellKind::Promise
                | CellKind::ArrayBuffer
                | CellKind::Map
                | CellKind::Set
                | CellKind::WeakMap
                | CellKind::WeakSet
                | CellKind::WeakRef,
            ) => {
                if hdr.kind() == Some(CellKind::RegExp)
                    && vm.roots.atoms.get_str(atom) == "lastIndex"
                {
                    return Ok(true);
                }
                let props = aux_props_of(vm, cur);
                if !props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if vm.shapes.lookup(ps, atom).is_some() {
                        return Ok(true);
                    }
                }
                cur = crate::object::prototype_of(vm, Value::from_object(cur));
            }
            _ => return Ok(false),
        }
    }
    Ok(false)
}

/// ES2024 §13.10.2 `InstanceofOperator(V, target)` with `Symbol.hasInstance` and Proxy `getPrototypeOf`.
pub fn es2024_instanceof(vm: &mut Vm, lhs: Value, rhs: Value) -> Result<bool, Value> {
    if !rhs.is_object() {
        return Err(vm.make_type_error("Right-hand side of 'instanceof' is not an object"));
    }
    let mut scope = vm.root_scope();
    let h_lhs = scope.root(lhs);
    let h_rhs = scope.root(rhs);
    let a_has_inst = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(crate::collections::SYM_HAS_INSTANCE);
    let rv = scope.get(h_rhs);
    let inst_handler = get_prop_result(scope.vm(), rv, a_has_inst, None)?;
    if !inst_handler.is_undefined() && !inst_handler.is_null() {
        if !is_callable(scope.vm_ref(), inst_handler) {
            return Err(scope
                .vm()
                .make_type_error("Symbol.hasInstance is not callable"));
        }
        let rv = scope.get(h_rhs);
        let lv = scope.get(h_lhs);
        let res = scope.vm().call_value(inst_handler, rv, &[lv])?;
        return Ok(unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), res) });
    }
    let rv = scope.get(h_rhs);
    if !is_callable(scope.vm_ref(), rv) {
        return Err(scope
            .vm()
            .make_type_error("Right-hand side of 'instanceof' is not callable"));
    }
    // OrdinaryHasInstance(C, O)
    let lv = scope.get(h_lhs);
    if !lv.is_object() {
        return Ok(false);
    }
    let a_proto = scope.vm_ref().wk.prototype;
    let rv = scope.get(h_rhs);
    let proto_val = get_prop_result(scope.vm(), rv, a_proto, None)?;
    if !proto_val.is_object() {
        return Err(scope
            .vm()
            .make_type_error("Function has non-object prototype in instanceof check"));
    }
    let h_target = scope.root(proto_val);
    let mut cur_val = scope.get(h_lhs);
    for _ in 0..4096 {
        let next = if crate::proxy::is_proxy(scope.vm_ref(), cur_val) {
            let p = cur_val.as_ptr().unwrap();
            crate::proxy::proxy_get_proto(scope.vm(), p)?
        } else {
            let p = crate::object::prototype_of(scope.vm_ref(), cur_val);
            if p.is_null() {
                Value::NULL
            } else {
                Value::from_object(p)
            }
        };
        if next.is_null() || !next.is_object() {
            return Ok(false);
        }
        if next == scope.get(h_target) {
            return Ok(true);
        }
        cur_val = next;
    }
    Ok(false)
}

/// Returns the auxiliary `ObjectCell` props pointer for exotic cell kinds that store properties there.
pub fn aux_props_of(vm: &Vm, ptr: HeapPtr32) -> HeapPtr32 {
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => ptr,
        Some(CellKind::Array) => unsafe { (*(raw as *const ArrayCell)).props },
        Some(CellKind::Closure) => unsafe { (*(raw as *const ClosureCell)).props },
        Some(CellKind::NativeFn) => unsafe { (*(raw as *const NativeFnCell)).props },
        Some(CellKind::RegExp) => unsafe { (*(raw as *const RegExpCell)).props },
        Some(CellKind::Promise) => unsafe { (*(raw as *const PromiseCell)).props },
        Some(CellKind::ArrayBuffer) => unsafe {
            (*(raw as *const ibex_heap::ArrayBufferCell)).props
        },
        Some(CellKind::TypedArray) => unsafe { (*(raw as *const TypedArrayCell)).props },
        _ => HeapPtr32::NULL,
    }
}

/// Returns whether an `Array`'s `length` property is currently writable.
pub fn is_array_length_writable(vm: &Vm, arr_ptr: HeapPtr32) -> bool {
    let raw = vm.heap.ptr_to_raw(arr_ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.is_frozen_cell() {
        return false;
    }
    let props = unsafe { (*(raw as *const ArrayCell)).props };
    if props.is_null() {
        return true;
    }
    let ps = unsafe {
        (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
            .header
            .extra
    };
    if vm.shapes.is_frozen(ps) {
        return false;
    }
    if let Some(desc) = vm.shapes.lookup(ps, vm.wk.length) {
        return (desc.attrs & PROP_WRITABLE) != 0;
    }
    true
}

/// Persist `length` writable=false on an `Array`'s auxiliary `props` object.
pub fn mark_array_length_readonly(vm: &mut Vm, arr_ptr: HeapPtr32) -> Result<(), Value> {
    let mut scope = vm.root_scope();
    let h_arr = scope.root(Value::from_object(arr_ptr));
    let props = ensure_aux_props(scope.vm(), arr_ptr)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    if props.is_null() {
        return Ok(());
    }
    let h_props = scope.root(Value::from_object(props));
    let len_v = Value::from_f64(array_len(scope.vm_ref(), scope.get_ptr(h_arr)) as f64);
    let a_len = scope.vm_ref().wk.length;
    let ps = unsafe {
        (*(scope.vm_ref().heap.ptr_to_raw(props) as *const ObjectCell))
            .header
            .extra
    };
    if let Some(desc) = scope.vm_ref().shapes.lookup(ps, a_len) {
        let new_sh = scope.vm().shapes.derive_with_updated_attr(ps, a_len, 0, 0);
        let p_live = scope.get_ptr(h_props);
        unsafe {
            (*(scope.vm_ref().heap.ptr_to_raw(p_live) as *mut ObjectCell))
                .header
                .extra = new_sh;
        }
        write_own_slot(scope.vm(), p_live, desc.slot, len_v)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    } else {
        let p_live = scope.get_ptr(h_props);
        put_own_prop_unchecked(scope.vm(), p_live, a_len, len_v)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let p_live = scope.get_ptr(h_props);
        let ps2 = unsafe {
            (*(scope.vm_ref().heap.ptr_to_raw(p_live) as *const ObjectCell))
                .header
                .extra
        };
        let new_sh = scope.vm().shapes.derive_with_updated_attr(ps2, a_len, 0, 0);
        unsafe {
            (*(scope.vm_ref().heap.ptr_to_raw(p_live) as *mut ObjectCell))
                .header
                .extra = new_sh;
        }
    }
    Ok(())
}

/// ES2024 §10.4.2.4 `ArraySetLength(A, Desc)` for `Object.defineProperty(arr, "length", desc)`.
pub(crate) fn array_define_length(
    vm: &mut Vm,
    arr_root: usize,
    pd: &ParsedDesc,
    val_r: usize,
) -> Result<(), Value> {
    if !pd.has_value {
        if pd.is_accessor()
            || (pd.has_enumerable && pd.enumerable)
            || (pd.has_configurable && pd.configurable)
        {
            return Err(vm.make_type_error("Cannot redefine property: length"));
        }
        let arr_ptr = vm.root_at(arr_root).as_ptr().unwrap();
        let old_writable = is_array_length_writable(vm, arr_ptr);
        if pd.has_writable && pd.writable && !old_writable {
            return Err(vm.make_type_error("Cannot redefine property: length"));
        }
        if pd.has_writable && !pd.writable && old_writable {
            mark_array_length_readonly(vm, arr_ptr)?;
        }
        return Ok(());
    }

    // Steps 3-7 (ES2024 §10.4.2.4): ToUint32(Desc.[[Value]]) and ToNumber(Desc.[[Value]])
    // MUST run and throw RangeError BEFORE attribute validation!
    let val = vm.root_at(val_r);
    let n1 = to_number(vm, val)?;
    let n2 = to_number(vm, val)?;
    let new_len_u32 = crate::object::to_int32(n1) as u32;
    if !n2.is_finite() || (new_len_u32 as f64) != n2 {
        return Err(vm.make_range_error("Invalid array length"));
    }
    if pd.is_accessor()
        || (pd.has_enumerable && pd.enumerable)
        || (pd.has_configurable && pd.configurable)
    {
        return Err(vm.make_type_error("Cannot redefine property: length"));
    }

    let arr_ptr = vm.root_at(arr_root).as_ptr().unwrap();
    let old_writable = is_array_length_writable(vm, arr_ptr);
    let old_len_now = array_len(vm, arr_ptr) as u32;
    let new_writable = if pd.has_writable {
        pd.writable
    } else {
        old_writable
    };

    if !old_writable {
        if new_writable || new_len_u32 != old_len_now {
            return Err(vm.make_type_error("Cannot redefine property: length"));
        }
        return Ok(());
    }

    if new_len_u32 >= old_len_now {
        array_set_length(vm, arr_ptr, new_len_u32)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        if !new_writable {
            let ap = vm.root_at(arr_root).as_ptr().unwrap();
            mark_array_length_readonly(vm, ap)?;
        }
        return Ok(());
    }

    // Shrinking: check for non-configurable elements >= new_len_u32 in ArrayCell.props (or sealed array).
    let props = unsafe { (*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell)).props };
    let mut blocked_idx: Option<u32> = None;
    let mut to_delete_atoms: Vec<u32> = Vec::new();
    let is_sealed_arr = !props.is_null() && {
        let ps = unsafe {
            (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                .header
                .extra
        };
        vm.shapes.is_sealed(ps)
    };
    if is_sealed_arr {
        // Dense elements on a sealed array are non-configurable.
        for i in (new_len_u32 as usize..old_len_now as usize).rev() {
            if array_has(vm, arr_ptr, i) {
                blocked_idx = Some(i as u32);
                break;
            }
        }
    }
    if !props.is_null() {
        let ps = unsafe {
            (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                .header
                .extra
        };
        let mut idx_props: Vec<(u32, u32, u8)> = Vec::new();
        for (atom, desc) in vm.shapes.own_keys_in_order(ps) {
            if let Some(i) = parse_array_index_str(vm.roots.atoms.get_str(atom))
                && i >= new_len_u32
            {
                idx_props.push((i, atom, desc.attrs));
            }
        }
        idx_props.sort_by_key(|a| std::cmp::Reverse(a.0));
        for (i, atom, attrs) in idx_props {
            if (attrs & PROP_CONFIGURABLE) == 0 {
                blocked_idx = Some(blocked_idx.map_or(i, |b| b.max(i)));
                break;
            }
            if blocked_idx.is_none_or(|b| i > b) {
                to_delete_atoms.push(atom);
            }
        }
    }

    let final_len = match blocked_idx {
        Some(bi) => bi + 1,
        None => new_len_u32,
    };
    // Delete configurable index properties >= final_len from aux props and dense storage.
    let arr_ptr = vm.root_at(arr_root).as_ptr().unwrap();
    let props = unsafe { (*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell)).props };
    if !props.is_null() {
        for atom in to_delete_atoms {
            let name = vm.roots.atoms.get_str(atom);
            if let Some(i) = parse_array_index_str(name)
                && i >= final_len
            {
                crate::object::delete_prop_by_atom(vm, Value::from_object(props), atom);
            }
        }
    }
    let arr_ptr = vm.root_at(arr_root).as_ptr().unwrap();
    array_set_length(vm, arr_ptr, final_len)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    if !new_writable {
        let ap = vm.root_at(arr_root).as_ptr().unwrap();
        mark_array_length_readonly(vm, ap)?;
    }
    if blocked_idx.is_some() {
        return Err(vm.make_type_error("Cannot redefine property: length"));
    }
    Ok(())
}

/// Collect own property keys (string + Symbol) as a GC-traced JS Array.
fn own_keys_array(vm: &mut Vm, obj: Value) -> Result<Value, Value> {
    let ptr = obj.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Proxy) {
        return proxy_own_keys(vm, ptr);
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let obj_v = scope.get(h_obj);
    let keys = collect_own_property_names(scope.vm(), obj_v);
    let mut syms: Vec<ibex_value::SymbolId> = Vec::new();
    // Collect unforgeable symbol keys from ObjectCell / aux props (never internal/private slots).
    let props = aux_props_of(scope.vm_ref(), scope.get_ptr(h_obj));
    if !props.is_null() {
        let ps = unsafe {
            (*(scope.vm_ref().heap.ptr_to_raw(props) as *const ObjectCell))
                .header
                .extra
        };
        for (atom, _) in scope.vm_ref().shapes.own_keys_in_order(ps) {
            if let Some(sid) = scope.vm_ref().roots.atoms.symbol_for_atom(atom)
                && !syms.contains(&sid)
            {
                syms.push(sid);
            }
        }
    }
    let cap = keys.len() + syms.len();
    let arr = crate::object::alloc_array(scope.vm(), cap, ibex_heap::ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("oom"))?;
    let h_arr = scope.root(Value::from_object(arr));
    for k in keys {
        let sp = scope
            .vm()
            .alloc_str(&k)
            .map_err(|_| scope.vm().make_range_error("oom"))?;
        let ap = scope.get_ptr(h_arr);
        crate::object::array_push(scope.vm(), ap, Value::from_string(sp))
            .map_err(|_| scope.vm().make_range_error("oom"))?;
    }
    for sid in syms {
        let ap = scope.get_ptr(h_arr);
        crate::object::array_push(scope.vm(), ap, Value::from_symbol(sid))
            .map_err(|_| scope.vm().make_range_error("oom"))?;
    }
    Ok(scope.get(h_arr))
}

/// ES2024 §20.1.2.3.1 `ObjectDefineProperties(O, Properties)`.
pub fn builtin_define_properties_es2024(
    vm: &mut Vm,
    obj: Value,
    props_arg: Value,
) -> Result<Value, Value> {
    if !obj.is_object() {
        return Err(vm.make_type_error("Object.defineProperties called on non-object"));
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let props = to_object(scope.vm(), props_arg)?;
    let h_props = scope.root(props);

    let keys_arr = own_keys_array(scope.vm(), props)?;
    let h_keys = scope.root(keys_arr);
    let klen = array_len(scope.vm_ref(), scope.get_ptr(h_keys));

    // Phase 1: check enumerability, get descriptor objects, and validate EVERY descriptor first.
    let mut pairs = Vec::new();
    let a_enum = scope.vm().roots.atoms.intern("enumerable");
    for i in 0..klen {
        let kv = array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
        let pv = scope.get(h_props);
        let own_d = builtin_get_own_property_descriptor(scope.vm(), pv, kv)?;
        if own_d.is_undefined() {
            continue;
        }
        let h_od = scope.root(own_d);
        let ev = get_prop_result(scope.vm(), own_d, a_enum, None)?;
        let _ = h_od;
        if !unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), ev) } {
            continue;
        }
        let kv = array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
        let atom = to_property_key_atom(scope.vm(), kv)?;
        let pv = scope.get(h_props);
        let desc_obj = get_prop_result(scope.vm(), pv, atom, None)?;
        if !desc_obj.is_object() {
            return Err(scope
                .vm()
                .make_type_error("Property description must be an object"));
        }
        let h_d = scope.root(desc_obj);
        // Validate descriptor now (abrupt completion aborts before any mutation!).
        let dv = scope.get(h_d);
        let r_idx = scope.vm().push_root(dv);
        let parse_res = parse_descriptor(scope.vm(), r_idx);
        scope.vm().pop_roots(r_idx);
        let _ = parse_res?;
        let h_k = scope.root(array_get(scope.vm_ref(), scope.get_ptr(h_keys), i));
        pairs.push((h_k, h_d));
    }

    // Phase 2: define all validated descriptors.
    for (h_k, h_d) in pairs {
        let ov = scope.get(h_obj);
        let kv = scope.get(h_k);
        let dv = scope.get(h_d);
        builtin_define_property(scope.vm(), ov, kv, dv)?;
    }
    Ok(scope.get(h_obj))
}

/// Materialize implicit `name`/`length` properties on a function before sealing/freezing.
fn materialize_fn_implicits(vm: &mut Vm, fn_ptr: HeapPtr32, clear_w: bool) -> Result<(), Value> {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(fn_ptr) as *const CellHeader) };
    let Some(kind @ (CellKind::Closure | CellKind::NativeFn)) = hdr.kind() else {
        return Ok(());
    };
    let mut scope = vm.root_scope();
    let h_fn = scope.root(Value::from_object(fn_ptr));
    let props = ensure_aux_props(scope.vm(), fn_ptr)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    if props.is_null() {
        return Ok(());
    }
    let h_p = scope.root(Value::from_object(props));
    for atom in [scope.vm_ref().wk.length, scope.vm_ref().wk.name] {
        let p_live = scope.get_ptr(h_p);
        let ps = unsafe {
            (*(scope.vm_ref().heap.ptr_to_raw(p_live) as *const ObjectCell))
                .header
                .extra
        };
        if scope.vm_ref().shapes.lookup(ps, atom).is_none() {
            let fp = scope.get_ptr(h_fn);
            if let Some(val) = crate::descriptor::fn_implicit_prop(scope.vm(), fp, kind, atom) {
                let p_live = scope.get_ptr(h_p);
                let _ = put_own_prop_unchecked(scope.vm(), p_live, atom, val);
                let p_live = scope.get_ptr(h_p);
                let ps2 = unsafe {
                    (*(scope.vm_ref().heap.ptr_to_raw(p_live) as *const ObjectCell))
                        .header
                        .extra
                };
                let _ = clear_w;
                let attrs = 0u8; // name/length are non-writable, non-enum, non-cfg once sealed
                let new_sh = scope
                    .vm()
                    .shapes
                    .derive_with_updated_attr(ps2, atom, attrs, 0);
                unsafe {
                    (*(scope.vm_ref().heap.ptr_to_raw(p_live) as *mut ObjectCell))
                        .header
                        .extra = new_sh;
                }
            }
        }
    }
    Ok(())
}

/// ES2024 `SetIntegrityLevel(O, level)` (`freeze = true` for frozen, `false` for sealed).
pub fn set_integrity_level(vm: &mut Vm, val: Value, freeze: bool) -> Result<Value, Value> {
    if !val.is_object() {
        return Ok(val);
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(val);
    let ptr = val.as_ptr().unwrap();
    let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader) };

    if hdr.kind() == Some(CellKind::Proxy) {
        if !proxy_prevent_extensions(scope.vm(), ptr)? {
            return Err(scope
                .vm()
                .make_type_error("Cannot prevent extensions on Proxy"));
        }
        let obj_p = scope.get_ptr(h_obj);
        let keys_arr = proxy_own_keys(scope.vm(), obj_p)?;
        let h_keys = scope.root(keys_arr);
        let klen = array_len(scope.vm_ref(), scope.get_ptr(h_keys));
        let op = scope.vm_ref().roots.intrinsics.object_proto;
        let a_cfg = scope.vm().roots.atoms.intern("configurable");
        let a_writ = scope.vm().roots.atoms.intern("writable");
        let a_get = scope.vm().roots.atoms.intern("get");
        let a_set = scope.vm().roots.atoms.intern("set");
        for i in 0..klen {
            let k = array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
            let h_k = scope.root(k);
            let desc_obj = alloc_object_with_proto(scope.vm(), op, 2)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            let h_d = scope.root(Value::from_object(desc_obj));
            if freeze {
                let kv = scope.get(h_k);
                let atom = to_property_key_atom(scope.vm(), kv)?;
                let op2 = scope.get_ptr(h_obj);
                let cur = proxy_get_own_prop_desc(scope.vm(), op2, atom)?;
                if cur.is_undefined() {
                    continue;
                }
                let h_cur = scope.root(cur);
                let is_acc = has_prop_by_atom(scope.vm_ref(), cur, a_get)
                    || has_prop_by_atom(scope.vm_ref(), cur, a_set);
                let _ = h_cur;
                let dp = scope.get_ptr(h_d);
                let _ = put_own_prop_unchecked(scope.vm(), dp, a_cfg, Value::FALSE);
                if !is_acc {
                    let dp = scope.get_ptr(h_d);
                    let _ = put_own_prop_unchecked(scope.vm(), dp, a_writ, Value::FALSE);
                }
            } else {
                let dp = scope.get_ptr(h_d);
                let _ = put_own_prop_unchecked(scope.vm(), dp, a_cfg, Value::FALSE);
            }
            let (op2, kv, dv) = (scope.get_ptr(h_obj), scope.get(h_k), scope.get(h_d));
            let ok = proxy_define_property(scope.vm(), op2, kv, dv)?;
            if !ok {
                return Err(scope
                    .vm()
                    .make_type_error("Cannot redefine property on Proxy"));
            }
        }
        return Ok(scope.get(h_obj));
    }

    if freeze && hdr.kind() == Some(CellKind::TypedArray) {
        let ta = unsafe { &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
        let len = crate::typed_array::typed_array_effective_len(scope.vm_ref(), ta);
        if len > 0 {
            return Err(scope
                .vm()
                .make_type_error("Cannot freeze non-empty TypedArray"));
        }
    }

    match hdr.kind() {
        Some(CellKind::Object) => {
            if freeze {
                freeze_object(scope.vm(), ptr);
            } else {
                seal_object(scope.vm(), ptr);
            }
        }
        Some(CellKind::Array) => {
            let props = ensure_aux_props(scope.vm(), ptr)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            if freeze {
                let ap = scope.get_ptr(h_obj);
                mark_array_length_readonly(scope.vm(), ap)?;
                let ap = scope.get_ptr(h_obj);
                freeze_object(scope.vm(), ap);
            } else if !props.is_null() {
                seal_object(scope.vm(), props);
            }
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            materialize_fn_implicits(scope.vm(), ptr, freeze)?;
            let live = scope.get_ptr(h_obj);
            let props = ensure_aux_props(scope.vm(), live)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            if freeze {
                freeze_object(scope.vm(), live);
            } else if !props.is_null() {
                seal_object(scope.vm(), props);
            }
        }
        Some(
            CellKind::RegExp | CellKind::Promise | CellKind::TypedArray | CellKind::ArrayBuffer,
        ) => {
            let props = ensure_aux_props(scope.vm(), ptr)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            if freeze {
                if !props.is_null() {
                    freeze_object(scope.vm(), props);
                }
                let live = scope.get_ptr(h_obj);
                unsafe {
                    (*(scope.vm_ref().heap.ptr_to_raw(live) as *mut CellHeader)).meta |=
                        ibex_heap::FLAG_FROZEN;
                }
            } else if !props.is_null() {
                seal_object(scope.vm(), props);
            }
        }
        _ => {
            if freeze {
                freeze_object(scope.vm(), ptr);
            }
        }
    }
    Ok(scope.get(h_obj))
}

/// ES2024 `Object.preventExtensions(O)` supporting all exotic cell kinds.
pub fn builtin_prevent_extensions_es2024(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    if !val.is_object() {
        return Ok(val);
    }
    let ptr = val.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Proxy) {
        if !proxy_prevent_extensions(vm, ptr)? {
            return Err(vm.make_type_error("Proxy 'preventExtensions' trap returned falsish"));
        }
        return Ok(val);
    }
    let mut scope = vm.root_scope();
    let h_v = scope.root(val);
    if hdr.kind() == Some(CellKind::Object) {
        prevent_extensions(scope.vm(), ptr);
    } else {
        let props = ensure_aux_props(scope.vm(), ptr)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        if !props.is_null() {
            prevent_extensions(scope.vm(), props);
        }
    }
    Ok(scope.get(h_v))
}

/// ES2024 `TestIntegrityLevel(O, level)` (`frozen = true` for `isFrozen`, `false` for `isSealed`).
pub fn test_integrity_level(vm: &mut Vm, val: Value, frozen: bool) -> Result<bool, Value> {
    if !val.is_object() {
        return Ok(true);
    }
    let ptr = val.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Proxy) {
        let mut scope = vm.root_scope();
        let h_obj = scope.root(val);
        if proxy_is_extensible(scope.vm(), ptr)? {
            return Ok(false);
        }
        let op2 = scope.get_ptr(h_obj);
        let keys_arr = proxy_own_keys(scope.vm(), op2)?;
        let h_keys = scope.root(keys_arr);
        let klen = array_len(scope.vm_ref(), scope.get_ptr(h_keys));
        let a_cfg = scope.vm().roots.atoms.intern("configurable");
        let a_writ = scope.vm().roots.atoms.intern("writable");
        let a_get = scope.vm().roots.atoms.intern("get");
        let a_set = scope.vm().roots.atoms.intern("set");
        for i in 0..klen {
            let k = array_get(scope.vm_ref(), scope.get_ptr(h_keys), i);
            let atom = to_property_key_atom(scope.vm(), k)?;
            let op3 = scope.get_ptr(h_obj);
            let desc = proxy_get_own_prop_desc(scope.vm(), op3, atom)?;
            if desc.is_undefined() {
                continue;
            }
            let h_d = scope.root(desc);
            let cfg_v = get_prop_result(scope.vm(), desc, a_cfg, None)?;
            if unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), cfg_v) } {
                return Ok(false);
            }
            if frozen {
                let d_live = scope.get(h_d);
                let is_acc = has_prop_by_atom(scope.vm_ref(), d_live, a_get)
                    || has_prop_by_atom(scope.vm_ref(), d_live, a_set);
                if !is_acc {
                    let w_v = get_prop_result(scope.vm(), d_live, a_writ, None)?;
                    if unsafe { value_to_bool(scope.vm_ref().heap.cage_base(), w_v) } {
                        return Ok(false);
                    }
                }
            }
        }
        return Ok(true);
    }

    if hdr.is_frozen_cell() {
        return Ok(true);
    }
    if hdr.kind() == Some(CellKind::Object) {
        return Ok(if frozen {
            is_object_frozen(vm, ptr)
        } else {
            is_object_sealed(vm, ptr)
        });
    }
    let props = aux_props_of(vm, ptr);
    if props.is_null() {
        return Ok(false);
    }
    let ps = unsafe {
        (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
            .header
            .extra
    };
    if !vm.shapes.is_non_extensible(ps) {
        return Ok(false);
    }
    if frozen {
        if hdr.kind() == Some(CellKind::Array) && is_array_length_writable(vm, ptr) {
            return Ok(false);
        }
        if hdr.kind() == Some(CellKind::RegExp) {
            return Ok(false); // lastIndex writable unless FLAG_FROZEN
        }
        Ok(is_object_frozen(vm, props))
    } else {
        Ok(is_object_sealed(vm, props))
    }
}

/// ES2024 §20.1.2.7 `Object.fromEntries(iterable)` with `IteratorClose` and `CreateDataPropertyOrThrow`.
pub fn builtin_object_from_entries(vm: &mut Vm, iterable: Value) -> Result<Value, Value> {
    if iterable.is_null() || iterable.is_undefined() {
        return Err(vm.make_type_error("Object.fromEntries requires an iterable"));
    }
    let mut scope = vm.root_scope();
    let h_it_arg = scope.root(iterable);
    let a_sym_iter = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(SYM_ITERATOR);
    let iter_method = get_prop_result(scope.vm(), iterable, a_sym_iter, None)?;
    if !is_callable(scope.vm_ref(), iter_method) {
        return Err(scope.vm().make_type_error("Object is not iterable"));
    }
    let it_arg = scope.get(h_it_arg);
    let iter_obj = scope.vm().call_value(iter_method, it_arg, &[])?;
    if !iter_obj.is_object() {
        return Err(scope
            .vm()
            .make_type_error("Iterator result is not an object"));
    }
    let h_iter = scope.root(iter_obj);
    let a_next = scope.vm().roots.atoms.intern("next");
    let next_fn = get_prop_result(scope.vm(), iter_obj, a_next, None)?;
    let h_next = scope.root(next_fn);

    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let out_obj = alloc_object_with_proto(scope.vm(), op, 8)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out_obj));

    let a_done = scope.vm().roots.atoms.intern("done");
    let a_val = scope.vm().roots.atoms.intern("value");
    let a0 = scope.vm().roots.atoms.intern("0");
    let a1 = scope.vm().roots.atoms.intern("1");
    let a_ret = scope.vm().roots.atoms.intern("return");

    let mut steps = 0usize;
    loop {
        if (steps & 1023) == 1023 {
            scope
                .vm()
                .charge_runtime_fuel(1024)
                .map_err(|_| Value::UNDEFINED)?;
        }
        steps += 1;
        // Sub-scope per iteration keeps root stack O(1) while short-borrow `Local<'a>`
        // prevents holding any unrooted `Value` across allocating / re-entrant calls.
        // @ref LLP 0015#42-honest-crust-kernel-tcb--sound-short-borrow-locala-api-piloted-first — Local<'a> 3-file pilot (object_es2024)
        let mut iter_scope = scope.sub_scope();
        let nf = iter_scope.get_local(h_next).value();
        let it = iter_scope.get_local(h_iter).value();
        let step = iter_scope.vm().call_value(nf, it, &[])?;
        if !step.is_object() {
            return Err(iter_scope
                .vm()
                .make_type_error("Iterator result is not an object"));
        }
        let h_step = iter_scope.root(step);
        let done_v = get_prop_result(iter_scope.vm(), step, a_done, None)?;
        if unsafe { value_to_bool(iter_scope.vm_ref().heap.cage_base(), done_v) } {
            break;
        }
        let sv = iter_scope.get_local(h_step).value();
        let entry = get_prop_result(iter_scope.vm(), sv, a_val, None)?;
        let h_entry = iter_scope.root(entry);

        let body_res: Result<(), Value> = (|| {
            let e = iter_scope.get_local(h_entry);
            if !e.is_object() {
                return Err(iter_scope
                    .vm()
                    .make_type_error("Iterator value is not an entry object"));
            }
            let e_val = e.value();
            let k = get_prop_result(iter_scope.vm(), e_val, a0, None)?;
            let h_k = iter_scope.root(k);
            let e2 = iter_scope.get_local(h_entry).value();
            let v = get_prop_result(iter_scope.vm(), e2, a1, None)?;
            let h_v = iter_scope.root(v);
            let kv = iter_scope.get_local(h_k).value();
            let atom = to_property_key_atom(iter_scope.vm(), kv)?;
            // CreateDataPropertyOrThrow (never triggers prototype setters!)
            let out_ptr = iter_scope.get_ptr(h_out);
            let vv = iter_scope.get_local(h_v).value();
            put_own_prop_unchecked(iter_scope.vm(), out_ptr, atom, vv)
                .map_err(|_| iter_scope.vm().make_range_error("Out of memory"))
        })();

        if let Err(err) = body_res {
            let h_err = iter_scope.root(err);
            let it = iter_scope.get_local(h_iter).value();
            iter_scope.vm().state.exception = Value::UNDEFINED;
            iter_scope.vm().roots.pending_exception = Value::UNDEFINED;
            if let Ok(ret_fn) = get_prop_result(iter_scope.vm(), it, a_ret, None)
                && !ret_fn.is_undefined()
                && !ret_fn.is_null()
            {
                let it2 = iter_scope.get_local(h_iter).value();
                let _ = iter_scope.vm().call_value(ret_fn, it2, &[]);
                iter_scope.vm().state.exception = Value::UNDEFINED;
                iter_scope.vm().roots.pending_exception = Value::UNDEFINED;
            }
            return Err(iter_scope.get_local(h_err).value());
        }
    }
    Ok(scope.get_local(h_out).value())
}

/// ES2024 §20.1.3.6 `Object.prototype.toString()`.
pub fn builtin_object_proto_to_string(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    crate::es2024_wave2::ensure_obj_to_str_fast_cache(vm);
    if this_val.is_undefined() {
        let p = vm.get_atom_str_cell(vm.obj_to_str_atoms[0]).map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    if this_val.is_null() {
        let p = vm.get_atom_str_cell(vm.obj_to_str_atoms[1]).map_err(|_| vm.make_range_error("oom"))?;
        return Ok(Value::from_string(p));
    }
    if vm.state.to_string_tag_clean_epoch == vm.shapes.proto_epoch {
        let fast_idx = if this_val.is_bool() {
            Some(2)
        } else if this_val.is_number() {
            Some(3)
        } else if this_val.is_string() {
            Some(4)
        } else {
            None
        };
        if let Some(i) = fast_idx {
            let p = vm.get_atom_str_cell(vm.obj_to_str_atoms[i]).map_err(|_| vm.make_range_error("oom"))?;
            return Ok(Value::from_string(p));
        }
    }
    let mut scope = vm.root_scope();
    let obj = to_object(scope.vm(), this_val)?;
    let h_obj = scope.root(obj);
    let is_arr = is_array_es2024(scope.vm(), obj)?;
    let obj = scope.get(h_obj);
    let a_arg_tag = scope.vm().roots.atoms.intern_internal(ARGUMENTS_TAG_KEY);
    let builtin_tag = if is_arr {
        "Array"
    } else if has_prop_by_atom(scope.vm_ref(), obj, a_arg_tag) {
        "Arguments"
    } else if let Some(sp) = crate::es2024_ops::object_to_string_special_tag(scope.vm(), obj) {
        sp.strip_prefix("[object ")
            .and_then(|s| s.strip_suffix(']'))
            .unwrap_or("Object")
    } else if is_callable(scope.vm_ref(), obj) {
        "Function"
    } else {
        "Object"
    };

    let tag_atom = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(SYM_TO_STRING_TAG);
    let obj = scope.get(h_obj);
    let tag_v = get_prop_result(scope.vm(), obj, tag_atom, None)?;
    let final_tag = if tag_v.is_string() {
        unsafe { heap_string_to_rust(&scope.vm_ref().heap, tag_v.as_ptr().unwrap()) }
    } else {
        builtin_tag.to_owned()
    };
    let formatted = format!("[object {final_tag}]");
    let s = scope
        .vm()
        .alloc_str(&formatted)
        .map_err(|_| scope.vm().make_range_error("oom"))?;
    Ok(Value::from_string(s))
}

/// ES2024 §20.1.3.5 `Object.prototype.toLocaleString()`.
pub fn builtin_object_proto_to_locale_string(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    if this_val.is_null() || this_val.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let a_ts = scope.vm_ref().wk.to_string;
    let to_str = get_prop_result(scope.vm(), this_val, a_ts, None)?;
    let t = scope.get(h_this);
    scope.vm().call_value(to_str, t, &[])
}

/// ES2024 §20.4.3.3 `Symbol.prototype.toString()`.
pub fn builtin_symbol_proto_to_string(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    let sym = if let Some(sid) = this_val.as_symbol() {
        sid
    } else if let Some(prim) = unbox_primitive(vm, this_val)
        && let Some(sid) = prim.as_symbol()
    {
        sid
    } else {
        return Err(vm.make_type_error("Symbol.prototype.toString requires a Symbol"));
    };
    let s = match vm.symbols.description(sym) {
        Some(desc) => format!("Symbol({desc})"),
        None => "Symbol()".to_owned(),
    };
    let p = vm.alloc_str(&s).map_err(|_| vm.make_range_error("oom"))?;
    Ok(Value::from_string(p))
}

/// ES2024 §10.2.9 `SetFunctionName(F, name, prefix?)` for computed property keys.
pub fn builtin_set_function_name(
    vm: &mut Vm,
    fn_val: Value,
    key_val: Value,
    prefix_val: Value,
) -> Result<Value, Value> {
    if !fn_val.is_object() {
        return Ok(fn_val);
    }
    let mut scope = vm.root_scope();
    let h_fn = scope.root(fn_val);
    let h_key = scope.root(key_val);
    let h_pre = scope.root(prefix_val);
    // Compute name string from already-ToPropertyKey'd `key_val`.
    let base = if let Some(sid) = key_val.as_symbol() {
        match scope.vm_ref().symbols.description(sid) {
            Some(d) => format!("[{d}]"),
            None => String::new(),
        }
    } else {
        let kv = scope.get(h_key);
        crate::coerce::to_string_val(scope.vm(), kv)?
    };
    let pv = scope.get(h_pre);
    let full = if pv.is_string() {
        let pre =
            unsafe { heap_string_to_rust(&scope.vm_ref().heap, pv.as_ptr().unwrap()) };
        if pre.is_empty() {
            base
        } else {
            format!("{pre} {base}")
        }
    } else {
        base
    };
    let fn_live = scope.get(h_fn);
    let fn_ptr = fn_live.as_ptr().unwrap();
    // Skip if `F` already has an explicit own `name` property on its aux props (e.g. class with
    // static `name`), while allowing overwrite of the implicit empty `name` pre-materialized by `ensure_aux_props`.
    let props = aux_props_of(scope.vm_ref(), fn_ptr);
    if !props.is_null() {
        let ps = unsafe {
            (*(scope.vm_ref().heap.ptr_to_raw(props) as *const ObjectCell))
                .header
                .extra
        };
        let a_name = scope.vm_ref().wk.name;
        if let Some(desc) = scope.vm_ref().shapes.lookup(ps, a_name) {
            let is_implicit_empty = desc.attrs == crate::shape::PROP_CONFIGURABLE && {
                let cur = crate::object::read_own_slot(scope.vm_ref(), props, desc.slot);
                cur.is_string()
                    && unsafe {
                        heap_string_to_rust(&scope.vm_ref().heap, cur.as_ptr().unwrap()).is_empty()
                    }
            };
            if !is_implicit_empty {
                return Ok(scope.get(h_fn));
            }
        }
    }
    let s_ptr = scope
        .vm()
        .alloc_str(&full)
        .map_err(|_| scope.vm().make_range_error("oom"))?;
    let fp = scope.get_ptr(h_fn);
    let _ = crate::es2024_wave::def_attrs_oom(
        scope.vm(),
        fp,
        "name",
        Value::from_string(s_ptr),
        false,
        false,
        true,
    );
    Ok(scope.get(h_fn))
}

/// ES2024 §13.2.8.4 `GetTemplateObject` realm site cache (GC-traced Rust table keyed by
/// `(loaded_mod_id, site_key)` where `site_key` embeds source module index + byte span,
/// completely unreachable from guest JS so packages cannot collide or poison template arrays).
///
/// @ref LLP 0013.000#21-cratesibex-vm-gate-1-approval-hook-frozen-cap_denied--pooled-prelude-ctor-caps — isolated tagged-template cache
pub fn builtin_cache_template_object(
    vm: &mut Vm,
    site_val: Value,
    store_val: Option<Value>,
) -> Result<Value, Value> {
    let mod_id = if !vm.state.fp.is_null() && vm.state.fp >= vm.state.frames_base {
        let cl = unsafe { (*vm.state.fp).closure };
        cl.as_ptr()
            .filter(|_| cl.is_object())
            .map(|p| unsafe { (*(vm.heap.ptr_to_raw(p) as *const ClosureCell)).module_id })
            .unwrap_or(0)
    } else {
        0
    };
    let site_s = if site_val.is_string() {
        unsafe { heap_string_to_rust(&vm.heap, site_val.as_ptr().unwrap()) }
    } else {
        String::new()
    };
    let key = (mod_id, site_s);
    if let Some(sv) = store_val {
        let entry = vm.roots.template_cache.entry(key).or_insert(sv);
        return Ok(*entry);
    }
    Ok(vm.roots.template_cache.get(&key).copied().unwrap_or(Value::UNDEFINED))
}

/// Construct a built-in native constructor via `super(...)` (preserving Date/RegExp/boxed primitive semantics).
pub fn construct_native_builtin(
    vm: &mut Vm,
    bid: crate::builtin_ids::BuiltinId,
    aux: u16,
    name_str: HeapPtr32,
    live_this: Value,
    live_args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    use crate::builtin_ids::BuiltinId;
    if matches!(bid, BuiltinId::BigIntCtor | BuiltinId::SymbolCtor) {
        return Err(vm.make_type_error("BigInt or Symbol is not a constructor"));
    }
    if bid == BuiltinId::StringCtor && live_args.first().is_some_and(|v| v.is_symbol()) {
        return Err(vm.make_type_error("Cannot convert a Symbol value to a string"));
    }
    let res = if bid == BuiltinId::ObjectCtor && live_this.is_object() {
        return Ok(live_this);
    } else if bid == BuiltinId::RegExpCtor {
        let p = live_args.first().copied().unwrap_or(Value::UNDEFINED);
        let f = live_args.get(1).copied().unwrap_or(Value::UNDEFINED);
        crate::regexp_es2024::builtin_regexp_ctor_slow(vm, p, f, true)
    } else if bid == BuiltinId::DateCtor {
        crate::date::construct_date_obj(vm, live_args)
    } else {
        vm.dispatch_native(bid, aux, name_str, live_this, live_args, bound_cap)
    }?;
    if matches!(
        bid,
        BuiltinId::NumberCtor | BuiltinId::BooleanCtor | BuiltinId::StringCtor
    ) && !res.is_object()
    {
        return crate::es2024_ops::box_primitive(vm, res);
    }
    Ok(res)
}

/// Shared own property names list (including non-enumerable) for `Object.getOwnPropertyNames`.
pub fn collect_own_property_names_impl(vm: &Vm, target: Value) -> Vec<String> {
    let mut out = Vec::new();
    if target.is_string() {
        let s = unsafe { heap_string_to_rust(&vm.heap, target.as_ptr().unwrap()) };
        let n = s.encode_utf16().count();
        for i in 0..n {
            out.push(i.to_string());
        }
        out.push("length".to_owned());
        return out;
    }
    if !target.is_object() {
        return out;
    }
    let ptr = target.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            if let Some((_, indices)) = crate::es2024_ops::boxed_string_indices(vm, target) {
                for i in indices {
                    out.push(i.to_string());
                }
            }
            let keys = crate::descriptor::order_own_prop_keys(
                &vm.roots.atoms,
                vm.shapes.own_keys_in_order(hdr.extra),
            );
            for (atom, _) in keys {
                if !vm.roots.atoms.is_hidden_atom(atom) {
                    out.push(vm.roots.atoms.get_str(atom).to_owned());
                }
            }
        }
        Some(CellKind::Array) => {
            let len = array_len(vm, ptr);
            for i in 0..len {
                if array_has(vm, ptr, i) {
                    out.push(i.to_string());
                }
            }
            out.push("length".to_owned());
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell)).props };
            if !props.is_null() {
                let ps = unsafe {
                    (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                        .header
                        .extra
                };
                let keys = crate::descriptor::order_own_prop_keys(
                    &vm.roots.atoms,
                    vm.shapes.own_keys_in_order(ps),
                );
                for (atom, _) in keys {
                    if !vm.roots.atoms.is_hidden_atom(atom) {
                        let name = vm.roots.atoms.get_str(atom);
                        if !out.iter().any(|k| k == name) {
                            out.push(name.to_owned());
                        }
                    }
                }
            }
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            let len = crate::typed_array::typed_array_effective_len(vm, ta);
            for i in 0..len {
                out.push(i.to_string());
            }
            if !ta.props.is_null() {
                let ps = unsafe {
                    (*(vm.heap.ptr_to_raw(ta.props) as *const ObjectCell))
                        .header
                        .extra
                };
                let keys = crate::descriptor::order_own_prop_keys(
                    &vm.roots.atoms,
                    vm.shapes.own_keys_in_order(ps),
                );
                for (atom, _) in keys {
                    if !vm.roots.atoms.is_hidden_atom(atom) {
                        let name = vm.roots.atoms.get_str(atom);
                        if !out.iter().any(|k| k == name) {
                            out.push(name.to_owned());
                        }
                    }
                }
            }
        }
        Some(CellKind::RegExp) => {
            out.push("lastIndex".to_owned());
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const RegExpCell)).props };
            if !props.is_null() {
                let ps = unsafe {
                    (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                        .header
                        .extra
                };
                let keys = crate::descriptor::order_own_prop_keys(
                    &vm.roots.atoms,
                    vm.shapes.own_keys_in_order(ps),
                );
                for (atom, _) in keys {
                    if !vm.roots.atoms.is_hidden_atom(atom) {
                        let name = vm.roots.atoms.get_str(atom);
                        if !out.iter().any(|k| k == name) {
                            out.push(name.to_owned());
                        }
                    }
                }
            }
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            let props = aux_props_of(vm, ptr);
            let mut rest = Vec::new();
            if !props.is_null() {
                let ps = unsafe {
                    (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                        .header
                        .extra
                };
                let keys = crate::descriptor::order_own_prop_keys(
                    &vm.roots.atoms,
                    vm.shapes.own_keys_in_order(ps),
                );
                for (atom, _) in keys {
                    if !vm.roots.atoms.is_hidden_atom(atom) {
                        let name = vm.roots.atoms.get_str(atom);
                        if crate::descriptor::parse_array_index_str(name).is_some() {
                            out.push(name.to_owned());
                        } else {
                            rest.push(name.to_owned());
                        }
                    }
                }
            }
            if crate::descriptor::fn_implicit_is_present(vm, ptr, vm.wk.length)
                && !rest.iter().any(|k| k == "length")
            {
                out.push("length".to_owned());
            }
            if crate::descriptor::fn_implicit_is_present(vm, ptr, vm.wk.name)
                && !rest.iter().any(|k| k == "name")
            {
                out.push("name".to_owned());
            }
            for k in rest {
                if !out.iter().any(|e| e == &k) {
                    out.push(k);
                }
            }
        }
        Some(CellKind::Promise | CellKind::ArrayBuffer) => {
            let props = aux_props_of(vm, ptr);
            if !props.is_null() {
                let ps = unsafe {
                    (*(vm.heap.ptr_to_raw(props) as *const ObjectCell))
                        .header
                        .extra
                };
                let keys = crate::descriptor::order_own_prop_keys(
                    &vm.roots.atoms,
                    vm.shapes.own_keys_in_order(ps),
                );
                for (atom, _) in keys {
                    if !vm.roots.atoms.is_hidden_atom(atom) {
                        out.push(vm.roots.atoms.get_str(atom).to_owned());
                    }
                }
            }
        }
        _ => {}
    }
    out
}

