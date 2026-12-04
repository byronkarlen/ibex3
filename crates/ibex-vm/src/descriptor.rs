//! ECMAScript property descriptors, accessor pair cells (`get`/`set`), object integrity
//! (`seal`/`freeze`/`preventExtensions`), and `OrdinaryOwnPropertyKeys` enumeration.

use crate::collections::{is_hidden_prop_key, parse_symbol_prop_key, prop_key_to_atom, same_value};
use crate::object::{
    alloc_array, alloc_object_with_proto, array_get, array_has, array_len, array_push, array_set,
    array_set_length, ensure_aux_props, get_prop_result, has_prop_by_atom, put_own_prop_unchecked,
    read_own_slot, value_to_array_index, value_to_number, write_own_slot,
};
use crate::shape::{
    PROP_ACCESSOR, PROP_CONFIGURABLE, PROP_ENUMERABLE, PROP_WRITABLE, PropDesc,
    SHAPE_FLAG_FROZEN, SHAPE_FLAG_HAS_ACCESSOR, SHAPE_FLAG_NON_EXTENSIBLE, SHAPE_FLAG_SEALED,
};
use crate::string::{AtomTable, value_to_bool};
use crate::typed_array::typed_array_get;
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, ClosureCell, ElementsKind, FLAG_FN_LENGTH_DELETED,
    FLAG_FN_NAME_DELETED, FLAG_FROZEN, NativeFnCell, ObjectCell, OutOfMemory,
    SmallValueArrayCell, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

pub use crate::proxy::is_callable;

/// Allocate a GC-traced 2-slot `SmallValueArrayCell` holding `[getter, setter]`.
pub fn alloc_accessor_pair(
    vm: &mut Vm,
    getter: Value,
    setter: Value,
) -> Result<Value, OutOfMemory> {
    let saved = vm.push_root(getter);
    vm.push_root(setter);
    let pair = vm.alloc_gc(sv_array_size(2))?;
    unsafe {
        let raw = vm.heap.ptr_to_raw(pair);
        let cell = raw as *mut SmallValueArrayCell;
        (*cell).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, 2);
        (*cell).len = 2;
        (*cell).pad = 0;
        let elems = core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            2,
        );
        elems[0] = SmallValue::UNDEFINED;
        elems[1] = SmallValue::UNDEFINED;
    }
    let pr = vm.push_root(Value::from_cell(pair));
    let g_sv = vm.pack_small_value(vm.root_at(saved))?;
    let pair_live = vm.root_at(pr).as_ptr().unwrap();
    unsafe {
        let raw = vm.heap.ptr_to_raw(pair_live);
        *(raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue) = g_sv;
    }
    vm.heap.write_barrier_sv(pair_live, g_sv);
    let s_sv = vm.pack_small_value(vm.root_at(saved + 1))?;
    let pair_live = vm.root_at(pr).as_ptr().unwrap();
    unsafe {
        let raw = vm.heap.ptr_to_raw(pair_live);
        *(raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue).add(1) = s_sv;
    }
    vm.heap.write_barrier_sv(pair_live, s_sv);
    let out = vm.root_at(pr);
    vm.pop_roots(saved);
    Ok(out)
}

#[inline]
pub fn read_accessor_pair(vm: &Vm, slot_val: Value) -> (Value, Value) {
    let Some(ptr) = slot_val.as_ptr() else {
        return (Value::UNDEFINED, Value::UNDEFINED);
    };
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::SmallValueArray) {
        return (Value::UNDEFINED, Value::UNDEFINED);
    }
    let (sv0, sv1) = unsafe {
        let elems = raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue;
        (*elems, *elems.add(1))
    };
    let g = if sv0 == SmallValue::EMPTY {
        Value::UNDEFINED
    } else {
        vm.unpack_small_value(sv0)
    };
    let s = if sv1 == SmallValue::EMPTY {
        Value::UNDEFINED
    } else {
        vm.unpack_small_value(sv1)
    };
    (g, s)
}

pub fn invoke_getter(vm: &mut Vm, receiver: Value, slot_val: Value) -> Result<Value, Value> {
    let (getter, _) = read_accessor_pair(vm, slot_val);
    if getter.is_undefined() {
        return Ok(Value::UNDEFINED);
    }
    vm.call_value(getter, receiver, &[])
}

pub fn invoke_setter(
    vm: &mut Vm,
    receiver: Value,
    slot_val: Value,
    val: Value,
) -> Result<(), Value> {
    let (_, setter) = read_accessor_pair(vm, slot_val);
    if setter.is_undefined() {
        return Err(vm.make_type_error("Cannot set property which has only a getter"));
    }
    vm.call_value(setter, receiver, &[val])?;
    Ok(())
}

pub fn read_own_prop_value(
    vm: &mut Vm,
    receiver: Value,
    obj_ptr: HeapPtr32,
    desc: PropDesc,
) -> Result<Value, Value> {
    let slot_val = read_own_slot(vm, obj_ptr, desc.slot);
    if (desc.attrs & PROP_ACCESSOR) != 0 {
        invoke_getter(vm, receiver, slot_val)
    } else {
        Ok(slot_val)
    }
}

// ============================================================================
// Object integrity: freeze, seal, preventExtensions, isFrozen, isSealed
// ============================================================================

pub fn freeze_object(vm: &mut Vm, ptr: HeapPtr32) {
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    unsafe {
        (*(raw as *mut CellHeader)).meta |= FLAG_FROZEN;
    }
    match hdr.kind() {
        Some(CellKind::Object) => {
            let new_shape = vm.shapes.derive_with_attrs_cleared(
                hdr.extra,
                SHAPE_FLAG_FROZEN | SHAPE_FLAG_SEALED | SHAPE_FLAG_NON_EXTENSIBLE,
                PROP_WRITABLE | PROP_CONFIGURABLE,
            );
            unsafe {
                let obj = vm.heap.ptr_to_raw(ptr) as *mut ObjectCell;
                (*obj).header.extra = new_shape;
            }
            vm.shapes.bump_proto_epoch();
            vm.sync_epoch_and_caches();
        }
        Some(CellKind::NativeFn) => {
            let props = unsafe { (*(raw as *const NativeFnCell)).props };
            if !props.is_null() {
                freeze_object(vm, props);
            }
        }
        Some(CellKind::Closure) => {
            let props = unsafe { (*(raw as *const ClosureCell)).props };
            if !props.is_null() {
                freeze_object(vm, props);
            }
        }
        Some(CellKind::Array) => {
            let props = unsafe { (*(raw as *const ArrayCell)).props };
            if !props.is_null() {
                freeze_object(vm, props);
            }
        }
        _ => {}
    }
}

pub fn seal_object(vm: &mut Vm, ptr: HeapPtr32) {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Object) {
        let new_shape = vm.shapes.derive_with_attrs_cleared(
            hdr.extra,
            SHAPE_FLAG_SEALED | SHAPE_FLAG_NON_EXTENSIBLE,
            PROP_CONFIGURABLE,
        );
        unsafe {
            let obj = vm.heap.ptr_to_raw(ptr) as *mut ObjectCell;
            (*obj).header.extra = new_shape;
        }
        vm.shapes.bump_proto_epoch();
        vm.sync_epoch_and_caches();
    }
}

pub fn prevent_extensions(vm: &mut Vm, ptr: HeapPtr32) {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Object) {
        let new_shape = vm
            .shapes
            .derive_with_attrs_cleared(hdr.extra, SHAPE_FLAG_NON_EXTENSIBLE, 0);
        unsafe {
            let obj = vm.heap.ptr_to_raw(ptr) as *mut ObjectCell;
            (*obj).header.extra = new_shape;
        }
        vm.shapes.bump_proto_epoch();
        vm.sync_epoch_and_caches();
    }
}

pub fn is_object_extensible(vm: &Vm, ptr: HeapPtr32) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.is_frozen_cell() {
        return false;
    }
    if hdr.kind() == Some(CellKind::Object) {
        !vm.shapes.is_non_extensible(hdr.extra)
    } else {
        true
    }
}

pub fn is_object_sealed(vm: &Vm, ptr: HeapPtr32) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.is_frozen_cell() {
        return true;
    }
    if hdr.kind() != Some(CellKind::Object) {
        return true;
    }
    let sh = hdr.extra;
    if !vm.shapes.is_non_extensible(sh) {
        return false;
    }
    if vm.shapes.is_sealed(sh) {
        return true;
    }
    for (atom, desc) in vm.shapes.own_keys_in_order(sh) {
        let name = vm.roots.atoms.get_str(atom);
        if is_hidden_prop_key(name) && parse_symbol_prop_key(name).is_none() {
            continue;
        }
        if (desc.attrs & PROP_CONFIGURABLE) != 0 {
            return false;
        }
    }
    true
}

pub fn is_object_frozen(vm: &Vm, ptr: HeapPtr32) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.is_frozen_cell() {
        return true;
    }
    if hdr.kind() != Some(CellKind::Object) {
        return true;
    }
    let sh = hdr.extra;
    if !vm.shapes.is_non_extensible(sh) {
        return false;
    }
    if vm.shapes.is_frozen(sh) {
        return true;
    }
    for (atom, desc) in vm.shapes.own_keys_in_order(sh) {
        let name = vm.roots.atoms.get_str(atom);
        if is_hidden_prop_key(name) && parse_symbol_prop_key(name).is_none() {
            continue;
        }
        if (desc.attrs & PROP_CONFIGURABLE) != 0 {
            return false;
        }
        if (desc.attrs & PROP_ACCESSOR) == 0 && (desc.attrs & PROP_WRITABLE) != 0 {
            return false;
        }
    }
    true
}

// ============================================================================
// Object.defineProperty & Object.getOwnPropertyDescriptor
// ============================================================================

struct ParsedDesc {
    has_value: bool,
    value: Value,
    has_writable: bool,
    writable: bool,
    has_enumerable: bool,
    enumerable: bool,
    has_configurable: bool,
    configurable: bool,
    has_get: bool,
    get: Value,
    has_set: bool,
    set: Value,
}

impl ParsedDesc {
    fn is_accessor(&self) -> bool {
        self.has_get || self.has_set
    }
    fn is_data(&self) -> bool {
        self.has_value || self.has_writable
    }
    fn is_generic(&self) -> bool {
        !self.is_accessor() && !self.is_data()
    }
}

fn parse_descriptor(vm: &mut Vm, desc_root: usize) -> Result<ParsedDesc, Value> {
    let a_enum = vm.roots.atoms.intern("enumerable");
    let a_cfg = vm.roots.atoms.intern("configurable");
    let a_val = vm.roots.atoms.intern("value");
    let a_writ = vm.roots.atoms.intern("writable");
    let a_get = vm.roots.atoms.intern("get");
    let a_set = vm.roots.atoms.intern("set");

    let has_enumerable = has_prop_by_atom(vm, vm.root_at(desc_root), a_enum);
    let enumerable = if has_enumerable {
        let v = get_prop_result(vm, vm.root_at(desc_root), a_enum, None)?;
        unsafe { value_to_bool(vm.heap.cage_base(), v) }
    } else {
        false
    };
    let has_configurable = has_prop_by_atom(vm, vm.root_at(desc_root), a_cfg);
    let configurable = if has_configurable {
        let v = get_prop_result(vm, vm.root_at(desc_root), a_cfg, None)?;
        unsafe { value_to_bool(vm.heap.cage_base(), v) }
    } else {
        false
    };
    let has_value = has_prop_by_atom(vm, vm.root_at(desc_root), a_val);
    let value = if has_value {
        get_prop_result(vm, vm.root_at(desc_root), a_val, None)?
    } else {
        Value::UNDEFINED
    };
    let val_r = vm.push_root(value);
    let has_writable = has_prop_by_atom(vm, vm.root_at(desc_root), a_writ);
    let writable = if has_writable {
        let v = get_prop_result(vm, vm.root_at(desc_root), a_writ, None)?;
        unsafe { value_to_bool(vm.heap.cage_base(), v) }
    } else {
        false
    };
    let has_get = has_prop_by_atom(vm, vm.root_at(desc_root), a_get);
    let get = if has_get {
        let g = get_prop_result(vm, vm.root_at(desc_root), a_get, None)?;
        if !g.is_undefined() && !is_callable(vm, g) {
            vm.pop_roots(val_r);
            return Err(vm.make_type_error("Getter must be a function"));
        }
        g
    } else {
        Value::UNDEFINED
    };
    let get_r = vm.push_root(get);
    let has_set = has_prop_by_atom(vm, vm.root_at(desc_root), a_set);
    let set = if has_set {
        let s = get_prop_result(vm, vm.root_at(desc_root), a_set, None)?;
        if !s.is_undefined() && !is_callable(vm, s) {
            vm.pop_roots(val_r);
            return Err(vm.make_type_error("Setter must be a function"));
        }
        s
    } else {
        Value::UNDEFINED
    };
    let pd = ParsedDesc {
        has_value,
        value: vm.root_at(val_r),
        has_writable,
        writable,
        has_enumerable,
        enumerable,
        has_configurable,
        configurable,
        has_get,
        get: vm.root_at(get_r),
        has_set,
        set,
    };
    vm.pop_roots(val_r);
    if pd.is_accessor() && pd.is_data() {
        return Err(vm.make_type_error(
            "Invalid property descriptor. Cannot both specify accessors and a value or writable attribute",
        ));
    }
    Ok(pd)
}

/// Clear all `PIC_ADD_INLINE` entries across loaded functions (called when an accessor is
/// installed on a prototype so derived objects cannot bypass the inherited setter via PIC).
pub fn invalidate_add_ics(vm: &mut Vm) {
    for m in &mut vm.modules {
        for pic_slice in &mut m.ics_storage {
            for pic in pic_slice.iter_mut() {
                for e in &mut pic.entries {
                    if (e.kind_epoch & 0xff) == crate::abi::PIC_ADD_INLINE {
                        e.shape_id = 0;
                        e.kind_epoch = 0;
                    }
                }
            }
        }
    }
}

fn add_own_prop_with_attrs(
    vm: &mut Vm,
    obj_root: usize,
    atom: u32,
    attrs: u8,
    slot_val: Value,
) -> Result<(), Value> {
    let val_r = vm.push_root(slot_val);
    let obj_ptr = vm.root_at(obj_root).as_ptr().unwrap();
    let shape_id = unsafe { (*(vm.heap.ptr_to_raw(obj_ptr) as *const ObjectCell)).header.extra };
    let is_proto = vm.shapes.is_proto(shape_id);
    if vm.shapes.is_dict(shape_id) {
        let slot = vm.shapes.get(shape_id).prop_count;
        {
            let sh = vm.shapes.get_mut(shape_id);
            sh.prop_count += 1;
            if (attrs & PROP_ACCESSOR) != 0 {
                sh.flags |= SHAPE_FLAG_HAS_ACCESSOR;
            }
            if let Some(ref mut map) = sh.prop_map {
                map.insert(atom, PropDesc { slot, attrs });
            }
        }
        write_own_slot(vm, obj_ptr, slot, vm.root_at(val_r))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    } else if let Some((new_shape, slot)) = vm.shapes.transition_add(shape_id, atom, attrs) {
        write_own_slot(vm, obj_ptr, slot, vm.root_at(val_r))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let obj_live = vm.root_at(obj_root).as_ptr().unwrap();
        unsafe {
            (*(vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell)).header.extra = new_shape;
        }
    } else {
        let keys = vm.shapes.own_keys_in_order(shape_id);
        let mut flags = vm.shapes.get(shape_id).flags;
        if (attrs & PROP_ACCESSOR) != 0 {
            flags |= SHAPE_FLAG_HAS_ACCESSOR;
        }
        let dict_id = vm.shapes.new_dict_shape(flags);
        let mut next_slot = 0u16;
        {
            let sh = vm.shapes.get_mut(dict_id);
            let map = sh.prop_map.as_mut().unwrap();
            for (k, d) in keys {
                if d.slot >= next_slot {
                    next_slot = d.slot + 1;
                }
                map.insert(k, d);
            }
            map.insert(
                atom,
                PropDesc {
                    slot: next_slot,
                    attrs,
                },
            );
            sh.prop_count = next_slot + 1;
        }
        write_own_slot(vm, obj_ptr, next_slot, vm.root_at(val_r))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let obj_live = vm.root_at(obj_root).as_ptr().unwrap();
        unsafe {
            (*(vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell)).header.extra = dict_id;
        }
    }
    vm.pop_roots(val_r);
    if is_proto {
        vm.shapes.bump_proto_epoch();
        vm.sync_epoch_and_caches();
        if (attrs & PROP_ACCESSOR) != 0 {
            invalidate_add_ics(vm);
        }
    }
    Ok(())
}

pub fn builtin_define_property(
    vm: &mut Vm,
    obj: Value,
    key: Value,
    desc: Value,
) -> Result<Value, Value> {
    if !obj.is_object() || !desc.is_object() {
        return Err(vm.make_type_error("Object.defineProperty requires objects"));
    }
    let saved = vm.push_root(obj);
    vm.push_root(key);
    let desc_r = vm.push_root(desc);
    let pd = parse_descriptor(vm, desc_r)?;
    let val_r = vm.push_root(pd.value);
    let get_r = vm.push_root(pd.get);
    let set_r = vm.push_root(pd.set);

    let obj_live = vm.root_at(saved);
    let key_live = vm.root_at(saved + 1);
    let ptr = obj_live.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if vm.sync_atom_aux_bytes().is_err() {
        vm.pop_roots(saved);
        return Err(vm.make_range_error("Out of memory"));
    }

    if hdr.kind() == Some(CellKind::Array) {
        if hdr.is_frozen_cell() {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("Cannot define property, object is not extensible"));
        }
        let atom = prop_key_to_atom(vm, key_live);
        if atom == vm.wk.length {
            if pd.has_value {
                let n = value_to_number(vm, vm.root_at(val_r));
                if !n.is_finite() || n < 0.0 || (n as u32 as f64) != n {
                    vm.pop_roots(saved);
                    return Err(vm.make_range_error("Invalid array length"));
                }
                let arr_live = vm.root_at(saved).as_ptr().unwrap();
                array_set_length(vm, arr_live, n as u32);
            }
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            return Ok(out);
        }
        if let Some(idx) = value_to_array_index(vm, vm.root_at(saved + 1))
            && !pd.is_accessor()
        {
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            let v = vm.root_at(val_r);
            array_set(vm, arr_live, idx, v)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            return Ok(out);
        }
    }

    let atom = prop_key_to_atom(vm, vm.root_at(saved + 1));
    let target_ptr = match hdr.kind() {
        Some(CellKind::Object) => vm.root_at(saved).as_ptr().unwrap(),
        Some(CellKind::Closure | CellKind::NativeFn | CellKind::Array) => {
            let live_ptr = vm.root_at(saved).as_ptr().unwrap();
            let live_hdr = unsafe { *(vm.heap.ptr_to_raw(live_ptr) as *const CellHeader) };
            let p = ensure_aux_props(vm, live_ptr)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            if p.is_null() || (live_hdr.is_frozen_cell() && p.is_null()) {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Cannot define property, object is not extensible"));
            }
            if matches!(live_hdr.kind(), Some(CellKind::Closure | CellKind::NativeFn))
                && (atom == vm.wk.name || atom == vm.wk.length)
            {
                let sh = unsafe { (*(vm.heap.ptr_to_raw(p) as *const ObjectCell)).header.extra };
                if vm.shapes.lookup(sh, atom).is_none()
                    && let Some(iv) = fn_implicit_prop(vm, live_ptr, live_hdr.kind().unwrap(), atom)
                {
                    let r_p = vm.push_root(Value::from_object(p));
                    add_own_prop_with_attrs(vm, r_p, atom, PROP_CONFIGURABLE, iv)?;
                    let p_live = vm.root_at(r_p).as_ptr().unwrap();
                    vm.pop_roots(r_p);
                    p_live
                } else {
                    let del = if atom == vm.wk.name { FLAG_FN_NAME_DELETED } else { FLAG_FN_LENGTH_DELETED };
                    unsafe { (*(vm.heap.ptr_to_raw(live_ptr) as *mut CellHeader)).meta &= !del; }
                    p
                }
            } else {
                p
            }
        }
        _ => {
            if hdr.is_frozen_cell() {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Cannot define property, object is not extensible"));
            }
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            return Ok(out);
        }
    };
    let target_r = vm.push_root(Value::from_object(target_ptr));
    let shape_id = unsafe { (*(vm.heap.ptr_to_raw(target_ptr) as *const ObjectCell)).header.extra };
    let cur_opt = vm.shapes.lookup(shape_id, atom);

    match cur_opt {
        None => {
            if vm.shapes.is_non_extensible(shape_id) {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Cannot define property, object is not extensible"));
            }
            let mut attrs = 0u8;
            if pd.enumerable {
                attrs |= PROP_ENUMERABLE;
            }
            if pd.configurable {
                attrs |= PROP_CONFIGURABLE;
            }
            let slot_val = if pd.is_accessor() {
                attrs |= PROP_ACCESSOR;
                alloc_accessor_pair(vm, vm.root_at(get_r), vm.root_at(set_r))
                    .map_err(|_| vm.make_range_error("Out of memory"))?
            } else {
                if pd.writable {
                    attrs |= PROP_WRITABLE;
                }
                vm.root_at(val_r)
            };
            add_own_prop_with_attrs(vm, target_r, atom, attrs, slot_val)?;
        }
        Some(cur) => {
            let cur_cfg = (cur.attrs & PROP_CONFIGURABLE) != 0;
            let cur_enum = (cur.attrs & PROP_ENUMERABLE) != 0;
            let cur_acc = (cur.attrs & PROP_ACCESSOR) != 0;
            let cur_writ = (cur.attrs & PROP_WRITABLE) != 0;
            let cur_slot_val = read_own_slot(vm, target_ptr, cur.slot);
            let (cur_g, cur_s) = if cur_acc {
                read_accessor_pair(vm, cur_slot_val)
            } else {
                (Value::UNDEFINED, Value::UNDEFINED)
            };

            if !cur_cfg {
                if pd.has_configurable && pd.configurable {
                    vm.pop_roots(saved);
                    return Err(vm.make_type_error("Cannot redefine property"));
                }
                if pd.has_enumerable && pd.enumerable != cur_enum {
                    vm.pop_roots(saved);
                    return Err(vm.make_type_error("Cannot redefine property"));
                }
                if !pd.is_generic() {
                    let want_acc = pd.is_accessor();
                    if cur_acc != want_acc {
                        vm.pop_roots(saved);
                        return Err(vm.make_type_error("Cannot redefine property"));
                    }
                    if cur_acc {
                        if pd.has_get && !same_value(vm, vm.root_at(get_r), cur_g) {
                            vm.pop_roots(saved);
                            return Err(vm.make_type_error("Cannot redefine property"));
                        }
                        if pd.has_set && !same_value(vm, vm.root_at(set_r), cur_s) {
                            vm.pop_roots(saved);
                            return Err(vm.make_type_error("Cannot redefine property"));
                        }
                    } else if !cur_writ {
                        if pd.has_writable && pd.writable {
                            vm.pop_roots(saved);
                            return Err(vm.make_type_error("Cannot redefine property"));
                        }
                        if pd.has_value && !same_value(vm, vm.root_at(val_r), cur_slot_val) {
                            vm.pop_roots(saved);
                            return Err(vm.make_type_error("Cannot redefine property"));
                        }
                    }
                }
            }

            let new_enum = if pd.has_enumerable { pd.enumerable } else { cur_enum };
            let new_cfg = if pd.has_configurable { pd.configurable } else { cur_cfg };
            let new_is_acc = if pd.is_generic() { cur_acc } else { pd.is_accessor() };
            let mut new_attrs = 0u8;
            if new_enum {
                new_attrs |= PROP_ENUMERABLE;
            }
            if new_cfg {
                new_attrs |= PROP_CONFIGURABLE;
            }

            let new_slot_val = if new_is_acc {
                new_attrs |= PROP_ACCESSOR;
                let ng = if cur_acc {
                    if pd.has_get { vm.root_at(get_r) } else { cur_g }
                } else if pd.has_get {
                    vm.root_at(get_r)
                } else {
                    Value::UNDEFINED
                };
                let ns = if cur_acc {
                    if pd.has_set { vm.root_at(set_r) } else { cur_s }
                } else if pd.has_set {
                    vm.root_at(set_r)
                } else {
                    Value::UNDEFINED
                };
                alloc_accessor_pair(vm, ng, ns)
                    .map_err(|_| vm.make_range_error("Out of memory"))?
            } else {
                let nw = if cur_acc || pd.has_writable {
                    pd.writable
                } else {
                    cur_writ
                };
                if nw {
                    new_attrs |= PROP_WRITABLE;
                }
                if pd.has_value {
                    vm.root_at(val_r)
                } else if cur_acc {
                    Value::UNDEFINED
                } else {
                    cur_slot_val
                }
            };

            let tgt_live = vm.root_at(target_r).as_ptr().unwrap();
            write_own_slot(vm, tgt_live, cur.slot, new_slot_val)
                .map_err(|_| vm.make_range_error("Out of memory"))?;

            let tgt_live = vm.root_at(target_r).as_ptr().unwrap();
            let cur_sh =
                unsafe { (*(vm.heap.ptr_to_raw(tgt_live) as *const ObjectCell)).header.extra };
            let is_proto = vm.shapes.is_proto(cur_sh);
            if new_attrs != cur.attrs {
                let extra = if new_is_acc {
                    SHAPE_FLAG_HAS_ACCESSOR
                } else {
                    0
                };
                let new_sh = vm
                    .shapes
                    .derive_with_updated_attr(cur_sh, atom, new_attrs, extra);
                unsafe {
                    (*(vm.heap.ptr_to_raw(tgt_live) as *mut ObjectCell)).header.extra = new_sh;
                }
                if is_proto {
                    vm.shapes.bump_proto_epoch();
                    vm.sync_epoch_and_caches();
                }
                if new_is_acc && is_proto {
                    invalidate_add_ics(vm);
                }
            } else if is_proto && new_is_acc {
                vm.shapes.bump_proto_epoch();
                vm.sync_epoch_and_caches();
                invalidate_add_ics(vm);
            }
        }
    }

    let out = vm.root_at(saved);
    vm.pop_roots(saved);
    Ok(out)
}

fn make_data_desc_obj(
    vm: &mut Vm,
    val: Value,
    w: bool,
    e: bool,
    c: bool,
) -> Result<Value, Value> {
    let saved = vm.push_root(val);
    let op = vm.roots.intrinsics.object_proto;
    let d = alloc_object_with_proto(vm, op, 4).map_err(|_| vm.make_range_error("Out of memory"))?;
    let dr = vm.push_root(Value::from_object(d));
    let a_val = vm.roots.atoms.intern("value");
    let a_w = vm.roots.atoms.intern("writable");
    let a_e = vm.roots.atoms.intern("enumerable");
    let a_c = vm.roots.atoms.intern("configurable");
    put_own_prop_unchecked(vm, vm.root_at(dr).as_ptr().unwrap(), a_val, vm.root_at(saved))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(dr).as_ptr().unwrap(), a_w, Value::from_bool(w))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(dr).as_ptr().unwrap(), a_e, Value::from_bool(e))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(dr).as_ptr().unwrap(), a_c, Value::from_bool(c))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(dr);
    vm.pop_roots(saved);
    Ok(out)
}

fn make_accessor_desc_obj(
    vm: &mut Vm,
    getter: Value,
    setter: Value,
    e: bool,
    c: bool,
) -> Result<Value, Value> {
    let saved = vm.push_root(getter);
    vm.push_root(setter);
    let op = vm.roots.intrinsics.object_proto;
    let d = alloc_object_with_proto(vm, op, 4).map_err(|_| vm.make_range_error("Out of memory"))?;
    let dr = vm.push_root(Value::from_object(d));
    let a_get = vm.roots.atoms.intern("get");
    let a_set = vm.roots.atoms.intern("set");
    let a_e = vm.roots.atoms.intern("enumerable");
    let a_c = vm.roots.atoms.intern("configurable");
    put_own_prop_unchecked(vm, vm.root_at(dr).as_ptr().unwrap(), a_get, vm.root_at(saved))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(dr).as_ptr().unwrap(), a_set, vm.root_at(saved + 1))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(dr).as_ptr().unwrap(), a_e, Value::from_bool(e))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    put_own_prop_unchecked(vm, vm.root_at(dr).as_ptr().unwrap(), a_c, Value::from_bool(c))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let out = vm.root_at(dr);
    vm.pop_roots(saved);
    Ok(out)
}

pub fn builtin_get_own_property_descriptor(
    vm: &mut Vm,
    obj: Value,
    key: Value,
) -> Result<Value, Value> {
    if !obj.is_object() {
        return Ok(Value::UNDEFINED);
    }
    let ptr = obj.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    let props_ptr = match hdr.kind() {
        Some(CellKind::Object) => ptr,
        Some(CellKind::Array) => {
            if let Some(idx) = value_to_array_index(vm, key) {
                if array_has(vm, ptr, idx) {
                    let v = array_get(vm, ptr, idx);
                    return make_data_desc_obj(vm, v, true, true, true);
                }
                return Ok(Value::UNDEFINED);
            }
            let atom = prop_key_to_atom(vm, key);
            if atom == vm.wk.length {
                return make_data_desc_obj(
                    vm,
                    Value::from_f64(array_len(vm, ptr) as f64),
                    true,
                    false,
                    false,
                );
            }
            let p = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell)).props };
            if p.is_null() {
                return Ok(Value::UNDEFINED);
            }
            p
        }
        Some(CellKind::Closure) => {
            let atom = prop_key_to_atom(vm, key);
            let p = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ClosureCell)).props };
            if !p.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(p) as *const ObjectCell)).header.extra };
                if vm.shapes.lookup(ps, atom).is_some() {
                    return descriptor_from_obj(vm, p, atom);
                }
            }
            if let Some(val) = fn_implicit_prop(vm, ptr, CellKind::Closure, atom) {
                return make_data_desc_obj(vm, val, false, false, true);
            }
            return Ok(Value::UNDEFINED);
        }
        Some(CellKind::NativeFn) => {
            let atom = prop_key_to_atom(vm, key);
            let p = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const NativeFnCell)).props };
            if !p.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(p) as *const ObjectCell)).header.extra };
                if vm.shapes.lookup(ps, atom).is_some() {
                    return descriptor_from_obj(vm, p, atom);
                }
            }
            if let Some(val) = fn_implicit_prop(vm, ptr, CellKind::NativeFn, atom) {
                return make_data_desc_obj(vm, val, false, false, true);
            }
            return Ok(Value::UNDEFINED);
        }
        _ => return Ok(Value::UNDEFINED),
    };
    let atom = prop_key_to_atom(vm, key);
    descriptor_from_obj(vm, props_ptr, atom)
}

fn descriptor_from_obj(vm: &mut Vm, props_ptr: HeapPtr32, atom: u32) -> Result<Value, Value> {
    let shape_id = unsafe { (*(vm.heap.ptr_to_raw(props_ptr) as *const ObjectCell)).header.extra };
    let Some(desc) = vm.shapes.lookup(shape_id, atom) else {
        return Ok(Value::UNDEFINED);
    };
    let slot_val = read_own_slot(vm, props_ptr, desc.slot);
    let e = (desc.attrs & PROP_ENUMERABLE) != 0;
    let c = (desc.attrs & PROP_CONFIGURABLE) != 0;
    if (desc.attrs & PROP_ACCESSOR) != 0 {
        let (g, s) = read_accessor_pair(vm, slot_val);
        make_accessor_desc_obj(vm, g, s, e, c)
    } else {
        let w = (desc.attrs & PROP_WRITABLE) != 0;
        make_data_desc_obj(vm, slot_val, w, e, c)
    }
}

/// Implicit own `name` and `length` properties on `ClosureCell` and `NativeFnCell`.
pub fn fn_implicit_prop(vm: &mut Vm, ptr: HeapPtr32, kind: CellKind, atom: u32) -> Option<Value> {
    if atom != vm.wk.name && atom != vm.wk.length {
        return None;
    }
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if (atom == vm.wk.name && (hdr.flags() & FLAG_FN_NAME_DELETED) != 0)
        || (atom == vm.wk.length && (hdr.flags() & FLAG_FN_LENGTH_DELETED) != 0)
    {
        return None;
    }
    match kind {
        CellKind::Closure => {
            let (fn_id, mod_id) = unsafe {
                let cl = &*(raw as *const ClosureCell);
                (cl.header.extra as usize, cl.module_id as usize)
            };
            let m = vm.modules.get(mod_id)?;
            let meta = m.func_metas.get(fn_id)?;
            if atom == vm.wk.length {
                return Some(Value::from_f64(meta.num_params as f64));
            }
            let name_idx = meta.name_str as usize;
            let s_ptr = vm
                .roots
                .mod_strings
                .get(mod_id)
                .and_then(|ms| ms.get(name_idx))
                .copied()
                .filter(|p| !p.is_null())
                .unwrap_or(vm.roots.empty_str);
            Some(Value::from_string(s_ptr))
        }
        CellKind::NativeFn => {
            let (nf_name, bid) = unsafe {
                let nf = &*(raw as *const NativeFnCell);
                (nf.name_str, nf.header.extra)
            };
            if atom == vm.wk.name {
                let s_ptr = if nf_name.is_null() {
                    vm.roots.empty_str
                } else {
                    nf_name
                };
                return Some(Value::from_string(s_ptr));
            }
            let len = crate::builtin_ids::BuiltinId::from_u32(bid).spec_length();
            Some(Value::from_f64(len as f64))
        }
        _ => None,
    }
}

/// Returns `true` if `atom` is an un-deleted implicit read-only property (`name`/`length`) on `ptr`.
pub fn fn_implicit_is_present(vm: &Vm, ptr: HeapPtr32, atom: u32) -> bool {
    if atom != vm.wk.name && atom != vm.wk.length {
        return false;
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if atom == vm.wk.name {
        (hdr.flags() & FLAG_FN_NAME_DELETED) == 0
    } else {
        (hdr.flags() & FLAG_FN_LENGTH_DELETED) == 0
    }
}

/// Mark implicit `name`/`length` deleted on a `NativeFn` or `Closure` cell.
pub fn fn_mark_implicit_deleted(vm: &mut Vm, ptr: HeapPtr32, atom: u32) {
    let bit = if atom == vm.wk.name {
        FLAG_FN_NAME_DELETED
    } else if atom == vm.wk.length {
        FLAG_FN_LENGTH_DELETED
    } else {
        return;
    };
    unsafe {
        (*(vm.heap.ptr_to_raw(ptr) as *mut CellHeader)).meta |= bit;
    }
}

/// Lazily materialize `fn.prototype` with non-enumerable `prototype.constructor = fn`.
pub fn ensure_closure_prototype(vm: &mut Vm, receiver: Value) -> Result<Value, Value> {
    let saved = vm.push_root(receiver);
    if let Ok(proto_obj) = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 4) {
        let r_proto = vm.push_root(Value::from_object(proto_obj));
        let fn_val = vm.root_at(saved);
        // Set non-enumerable `proto.constructor = fn`.
        let op = vm.roots.intrinsics.object_proto;
        if let Ok(desc) = alloc_object_with_proto(vm, op, 4) {
            let r_desc = vm.push_root(Value::from_object(desc));
            let a_v = vm.roots.atoms.intern("value");
            let a_w = vm.roots.atoms.intern("writable");
            let a_e = vm.roots.atoms.intern("enumerable");
            let a_c = vm.roots.atoms.intern("configurable");
            let d_ptr = vm.root_at(r_desc).as_ptr().unwrap();
            let _ = put_own_prop_unchecked(vm, d_ptr, a_v, vm.root_at(saved));
            let _ = put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_w, Value::TRUE);
            let _ = put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_e, Value::FALSE);
            let _ = put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_c, Value::TRUE);
            if let Ok(ck) = vm.alloc_ascii(b"constructor") {
                let p_val = vm.root_at(r_proto);
                let d_val = vm.root_at(r_desc);
                let _ = builtin_define_property(vm, p_val, Value::from_string(ck), d_val);
            }
        }
        let fn_live = vm.root_at(saved).as_ptr().unwrap();
        let proto_live = vm.root_at(r_proto);
        let _ = put_own_prop_unchecked(vm, fn_live, vm.wk.prototype, proto_live);
        let _ = fn_val;
        let out = vm.root_at(r_proto);
        vm.pop_roots(saved);
        return Ok(out);
    }
    vm.pop_roots(saved);
    Ok(Value::UNDEFINED)
}

// ============================================================================
// OrdinaryOwnPropertyKeys ordering & shared own-key / hasOwn helpers
// ============================================================================

/// Parse canonical ECMAScript array index (`0 .. 2^32 - 2`, no leading zeros except `"0"`).
#[inline]
pub fn parse_array_index_str(s: &str) -> Option<u32> {
    let b = s.as_bytes();
    if b.is_empty() || b.len() > 10 || !b[0].is_ascii_digit() {
        return None;
    }
    if b.len() > 1 && b[0] == b'0' {
        return None;
    }
    let u = s.parse::<u32>().ok()?;
    if u < u32::MAX { Some(u) } else { None }
}

/// Sort own property keys in ECMAScript `OrdinaryOwnPropertyKeys` order:
/// canonical array indices ascending first, then remaining keys in original insertion order.
pub fn order_own_prop_keys(
    atoms: &AtomTable,
    keys: Vec<(u32, PropDesc)>,
) -> Vec<(u32, PropDesc)> {
    let has_digit_key = keys.iter().any(|&(atom, _)| {
        let b = atoms.get_str(atom).as_bytes();
        !b.is_empty() && b[0].is_ascii_digit()
    });
    if !has_digit_key {
        return keys;
    }
    let mut indices: Vec<(u32, (u32, PropDesc))> = Vec::new();
    let mut others: Vec<(u32, PropDesc)> = Vec::with_capacity(keys.len());
    for pair in keys {
        if let Some(idx) = parse_array_index_str(atoms.get_str(pair.0)) {
            indices.push((idx, pair));
        } else {
            others.push(pair);
        }
    }
    if indices.is_empty() {
        return others;
    }
    indices.sort_by_key(|&(idx, _)| idx);
    let mut out = Vec::with_capacity(indices.len() + others.len());
    out.extend(indices.into_iter().map(|(_, p)| p));
    out.extend(others);
    out
}

fn push_kv_item(
    vm: &mut Vm,
    arr_root: usize,
    mode: u8,
    key_name: &str,
    val: Value,
) -> Result<(), Value> {
    let vr = vm.push_root(val);
    let item = match mode {
        0 => {
            let sp = vm
                .alloc_str(key_name)
                .map_err(|_| vm.make_range_error("oom"))?;
            Value::from_string(sp)
        }
        1 => vm.root_at(vr),
        _ => {
            let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("oom"))?;
            let pr = vm.push_root(Value::from_object(pair));
            let sp = vm
                .alloc_str(key_name)
                .map_err(|_| vm.make_range_error("oom"))?;
            let p_live = vm.root_at(pr).as_ptr().unwrap();
            let _ = array_push(vm, p_live, Value::from_string(sp));
            let p_live = vm.root_at(pr).as_ptr().unwrap();
            let v_live = vm.root_at(vr);
            let _ = array_push(vm, p_live, v_live);
            let out_pair = vm.root_at(pr);
            vm.pop_roots(pr);
            out_pair
        }
    };
    vm.pop_roots(vr);
    let arr_live = vm.root_at(arr_root).as_ptr().unwrap();
    array_push(vm, arr_live, item)
        .map(|_| ())
        .map_err(|_| vm.make_range_error("oom"))
}

/// GC-stress-safe shared implementation for `Object.keys` (`mode = 0`), `Object.values` (`1`),
/// and `Object.entries` (`2`) using ECMAScript `OrdinaryOwnPropertyKeys` ordering.
pub fn builtin_object_keys_values_entries(
    vm: &mut Vm,
    target: Value,
    mode: u8,
) -> Result<Value, Value> {
    let saved = vm.push_root(target);
    let arr = alloc_array(vm, 4, ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("out of memory"))?;
    let arr_r = vm.push_root(Value::from_object(arr));
    let target_live = vm.root_at(saved);
    if target_live.is_string() {
        let s = unsafe {
            crate::string::heap_string_to_rust(vm.heap.cage_base(), target_live.as_ptr().unwrap())
        };
        let units: Vec<u16> = s.encode_utf16().collect();
        for (i, u) in units.into_iter().enumerate() {
            let v = if mode != 0 {
                let ch = String::from_utf16_lossy(&[u]);
                let p = vm.alloc_str(&ch).map_err(|_| vm.make_range_error("oom"))?;
                Value::from_string(p)
            } else {
                Value::UNDEFINED
            };
            push_kv_item(vm, arr_r, mode, &i.to_string(), v)?;
        }
        let res = vm.root_at(arr_r);
        vm.pop_roots(saved);
        return Ok(res);
    }
    if !target_live.is_object() {
        let res = vm.root_at(arr_r);
        vm.pop_roots(saved);
        return Ok(res);
    }
    let ptr = target_live.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(hdr.extra));
            for (atom, desc) in keys {
                if (desc.attrs & PROP_ENUMERABLE) == 0
                    || is_hidden_prop_key(vm.roots.atoms.get_str(atom))
                {
                    continue;
                }
                let name = vm.roots.atoms.get_str(atom).to_owned();
                let val = if mode != 0 {
                    let obj_v = vm.root_at(saved);
                    let obj_p = obj_v.as_ptr().unwrap();
                    read_own_prop_value(vm, obj_v, obj_p, desc)?
                } else {
                    Value::UNDEFINED
                };
                push_kv_item(vm, arr_r, mode, &name, val)?;
            }
        }
        Some(CellKind::Array) => {
            let len = array_len(vm, ptr);
            for i in 0..len {
                let arr_p = vm.root_at(saved).as_ptr().unwrap();
                if !array_has(vm, arr_p, i) {
                    continue;
                }
                let val = if mode != 0 {
                    array_get(vm, arr_p, i)
                } else {
                    Value::UNDEFINED
                };
                push_kv_item(vm, arr_r, mode, &i.to_string(), val)?;
            }
            let props = unsafe {
                (*(vm.heap.ptr_to_raw(vm.root_at(saved).as_ptr().unwrap()) as *const ArrayCell))
                    .props
            };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps));
                for (atom, desc) in keys {
                    if (desc.attrs & PROP_ENUMERABLE) == 0
                        || is_hidden_prop_key(vm.roots.atoms.get_str(atom))
                    {
                        continue;
                    }
                    let name = vm.roots.atoms.get_str(atom).to_owned();
                    let val = if mode != 0 {
                        let arr_v = vm.root_at(saved);
                        let p_live = unsafe {
                            (*(vm.heap.ptr_to_raw(arr_v.as_ptr().unwrap()) as *const ArrayCell))
                                .props
                        };
                        read_own_prop_value(vm, arr_v, p_live, desc)?
                    } else {
                        Value::UNDEFINED
                    };
                    push_kv_item(vm, arr_r, mode, &name, val)?;
                }
            }
        }
        Some(CellKind::TypedArray) => {
            let len = hdr.extra as usize;
            for i in 0..len {
                let val = if mode != 0 {
                    typed_array_get(vm, vm.root_at(saved).as_ptr().unwrap(), i)
                } else {
                    Value::UNDEFINED
                };
                push_kv_item(vm, arr_r, mode, &i.to_string(), val)?;
            }
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            let is_cl = hdr.kind() == Some(CellKind::Closure);
            let props = if is_cl {
                unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ClosureCell)).props }
            } else {
                unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const NativeFnCell)).props }
            };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps));
                for (atom, desc) in keys {
                    if (desc.attrs & PROP_ENUMERABLE) == 0
                        || is_hidden_prop_key(vm.roots.atoms.get_str(atom))
                    {
                        continue;
                    }
                    let name = vm.roots.atoms.get_str(atom).to_owned();
                    let val = if mode != 0 {
                        let fn_v = vm.root_at(saved);
                        let p_live = if is_cl {
                            unsafe {
                                (*(vm.heap.ptr_to_raw(fn_v.as_ptr().unwrap()) as *const ClosureCell))
                                    .props
                            }
                        } else {
                            unsafe {
                                (*(vm.heap.ptr_to_raw(fn_v.as_ptr().unwrap()) as *const NativeFnCell))
                                    .props
                            }
                        };
                        read_own_prop_value(vm, fn_v, p_live, desc)?
                    } else {
                        Value::UNDEFINED
                    };
                    push_kv_item(vm, arr_r, mode, &name, val)?;
                }
            }
        }
        _ => {}
    }
    let res = vm.root_at(arr_r);
    vm.pop_roots(saved);
    Ok(res)
}

/// Shared own property names list (including non-enumerable) for `Object.getOwnPropertyNames`.
pub fn collect_own_property_names(vm: &Vm, target: Value) -> Vec<String> {
    let mut out = Vec::new();
    if !target.is_object() {
        return out;
    }
    let ptr = target.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(hdr.extra));
            for (atom, _) in keys {
                let name = vm.roots.atoms.get_str(atom);
                if !is_hidden_prop_key(name) {
                    out.push(name.to_owned());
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
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps));
                for (atom, _) in keys {
                    let name = vm.roots.atoms.get_str(atom);
                    if !is_hidden_prop_key(name) {
                        out.push(name.to_owned());
                    }
                }
            }
        }
        Some(CellKind::TypedArray) => {
            for i in 0..(hdr.extra as usize) {
                out.push(i.to_string());
            }
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            let props = if hdr.kind() == Some(CellKind::Closure) {
                unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ClosureCell)).props }
            } else {
                unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const NativeFnCell)).props }
            };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps));
                for (atom, _) in keys {
                    let name = vm.roots.atoms.get_str(atom);
                    if !is_hidden_prop_key(name) {
                        out.push(name.to_owned());
                    }
                }
            }
        }
        _ => {}
    }
    out
}

/// Shared `Object.hasOwn` / `Object.prototype.hasOwnProperty` check.
pub fn has_own_property(vm: &mut Vm, target: Value, key: Value) -> bool {
    if !target.is_object() {
        return false;
    }
    let ptr = target.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            let atom = prop_key_to_atom(vm, key);
            vm.shapes.lookup(hdr.extra, atom).is_some()
        }
        Some(CellKind::Array) => {
            if let Some(idx) = value_to_array_index(vm, key) {
                return array_has(vm, ptr, idx);
            }
            let atom = prop_key_to_atom(vm, key);
            if atom == vm.wk.length {
                return true;
            }
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell)).props };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                return vm.shapes.lookup(ps, atom).is_some();
            }
            false
        }
        Some(CellKind::TypedArray) => {
            if let Some(idx) = value_to_array_index(vm, key) {
                return idx < hdr.extra as usize;
            }
            false
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            let atom = prop_key_to_atom(vm, key);
            if fn_implicit_is_present(vm, ptr, atom) {
                return true;
            }
            let props = if hdr.kind() == Some(CellKind::Closure) {
                unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ClosureCell)).props }
            } else {
                unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const NativeFnCell)).props }
            };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                return vm.shapes.lookup(ps, atom).is_some();
            }
            false
        }
        _ => false,
    }
}

/// `Object.defineProperties(obj, props)` per ES2024 20.1.2.3.
pub fn builtin_define_properties(vm: &mut Vm, obj: Value, props: Value) -> Result<Value, Value> {
    if !obj.is_object() {
        return Err(vm.make_type_error("Object.defineProperties called on non-object"));
    }
    if props.is_null() || props.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    if !props.is_object() {
        return Ok(obj);
    }
    let saved = vm.push_root(obj);
    let r_props = vm.push_root(props);
    let keys = collect_own_property_names(vm, props);
    for key in keys {
        // Only copy own enumerable properties per ES2024 Object.defineProperties
        let key_s_check = match vm.alloc_str(&key) {
            Ok(s) => s,
            Err(_) => {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        };
        let own_d = builtin_get_own_property_descriptor(
            vm,
            vm.root_at(r_props),
            Value::from_string(key_s_check),
        )?;
        if own_d.is_object() {
            let a_en = vm.roots.atoms.intern("enumerable");
            let en = crate::object::get_prop_by_atom(vm, own_d, a_en);
            if en == Value::FALSE {
                continue;
            }
        }
        let atom = vm.roots.atoms.intern(&key);
        let desc = match get_prop_result(vm, vm.root_at(r_props), atom, None) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let r_desc = vm.push_root(desc);
        let key_s = match vm.alloc_str(&key) {
            Ok(s) => s,
            Err(_) => {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        };
        let res = builtin_define_property(
            vm,
            vm.root_at(saved),
            Value::from_string(key_s),
            vm.root_at(r_desc),
        );
        vm.pop_roots(r_desc);
        if let Err(e) = res {
            vm.pop_roots(saved);
            return Err(e);
        }
    }
    let out = vm.root_at(saved);
    vm.pop_roots(saved);
    Ok(out)
}

/// `Object.getOwnPropertyDescriptors(obj)` per ES2024 20.1.2.9.
pub fn builtin_get_own_property_descriptors(vm: &mut Vm, obj: Value) -> Result<Value, Value> {
    if obj.is_null() || obj.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    let saved = vm.push_root(obj);
    let op = vm.roots.intrinsics.object_proto;
    let out = match alloc_object_with_proto(vm, op, 8) {
        Ok(p) => p,
        Err(_) => {
            vm.pop_roots(saved);
            return Err(vm.make_range_error("Out of memory"));
        }
    };
    let r_out = vm.push_root(Value::from_object(out));
    let keys = collect_own_property_names(vm, vm.root_at(saved));
    for key in keys {
        let key_s = match vm.alloc_str(&key) {
            Ok(s) => s,
            Err(_) => {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        };
        let desc = match builtin_get_own_property_descriptor(
            vm,
            vm.root_at(saved),
            Value::from_string(key_s),
        ) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        if !desc.is_undefined() {
            let atom = vm.roots.atoms.intern(&key);
            let out_live = vm.root_at(r_out).as_ptr().unwrap();
            if put_own_prop_unchecked(vm, out_live, atom, desc).is_err() {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        }
    }
    let res = vm.root_at(r_out);
    vm.pop_roots(saved);
    Ok(res)
}
