//! ECMAScript property descriptors, accessor pair cells (`get`/`set`), object integrity
//! (`seal`/`freeze`/`preventExtensions`), and `OrdinaryOwnPropertyKeys` enumeration.

use crate::collections::{prop_key_to_atom, same_value};
use crate::object::{
    alloc_array, alloc_object_with_proto, array_get, array_has, array_len, array_push, array_set,
    array_set_length, ensure_aux_props, get_prop_result, put_own_prop_unchecked,
    read_own_slot, value_to_array_index, write_own_slot,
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
    let sva_len = unsafe { (*(raw as *const SmallValueArrayCell)).len };
    if sva_len < 2 || hdr.extra < 2 {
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

fn apply_integrity_flags(vm: &mut Vm, ptr: HeapPtr32, set_flags: u16, clear_attrs: u8) {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    let target = if hdr.kind() == Some(CellKind::Object) {
        ptr
    } else if let Ok(p) = crate::object::ensure_aux_props(vm, ptr)
        && !p.is_null()
    {
        p
    } else {
        return;
    };
    let thdr = unsafe { *(vm.heap.ptr_to_raw(target) as *const CellHeader) };
    let new_shape = vm.shapes.derive_with_attrs_cleared(thdr.extra, set_flags, clear_attrs);
    unsafe { (*(vm.heap.ptr_to_raw(target) as *mut ObjectCell)).header.extra = new_shape; }
    vm.shapes.bump_proto_epoch();
    vm.sync_epoch_and_caches();
}

pub fn seal_object(vm: &mut Vm, ptr: HeapPtr32) {
    apply_integrity_flags(vm, ptr, SHAPE_FLAG_SEALED | SHAPE_FLAG_NON_EXTENSIBLE, PROP_CONFIGURABLE);
}

pub fn prevent_extensions(vm: &mut Vm, ptr: HeapPtr32) {
    apply_integrity_flags(vm, ptr, SHAPE_FLAG_NON_EXTENSIBLE, 0);
}

pub fn is_object_extensible(vm: &Vm, ptr: HeapPtr32) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.is_frozen_cell() {
        return false;
    }
    let props = crate::object_es2024::aux_props_of(vm, ptr);
    if !props.is_null() {
        let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
        !vm.shapes.is_non_extensible(ps)
    } else {
        true
    }
}

pub fn is_object_sealed(vm: &Vm, ptr: HeapPtr32) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.is_frozen_cell() { return true; }
    if hdr.kind() != Some(CellKind::Object) {
        let props = crate::object_es2024::aux_props_of(vm, ptr);
        if props.is_null() { return false; }
        let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
        if !vm.shapes.is_non_extensible(ps) { return false; }
        if vm.shapes.is_sealed(ps) { return true; }
        if hdr.kind() == Some(CellKind::Array) && crate::array::array_len(vm, ptr) > 0 {
            return false;
        }
        return is_object_sealed(vm, props);
    }
    let sh = hdr.extra;
    if !vm.shapes.is_non_extensible(sh) { return false; }
    if vm.shapes.is_sealed(sh) { return true; }
    vm.shapes
        .own_keys_in_order(sh)
        .into_iter()
        .all(|(atom, d)| vm.roots.atoms.is_internal_atom(atom) || (d.attrs & PROP_CONFIGURABLE) == 0)
}

pub fn is_object_frozen(vm: &Vm, ptr: HeapPtr32) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.is_frozen_cell() { return true; }
    if hdr.kind() != Some(CellKind::Object) { return false; }
    let sh = hdr.extra;
    if !vm.shapes.is_non_extensible(sh) { return false; }
    if vm.shapes.is_frozen(sh) { return true; }
    vm.shapes.own_keys_in_order(sh).into_iter().all(|(atom, d)| {
        vm.roots.atoms.is_internal_atom(atom)
            || ((d.attrs & PROP_CONFIGURABLE) == 0
                && ((d.attrs & PROP_ACCESSOR) != 0 || (d.attrs & PROP_WRITABLE) == 0))
    })
}

// ============================================================================
// Object.defineProperty & Object.getOwnPropertyDescriptor
// ============================================================================

pub(crate) struct ParsedDesc {
    pub(crate) has_value: bool,
    pub(crate) value: Value,
    pub(crate) has_writable: bool,
    pub(crate) writable: bool,
    pub(crate) has_enumerable: bool,
    pub(crate) enumerable: bool,
    pub(crate) has_configurable: bool,
    pub(crate) configurable: bool,
    pub(crate) has_get: bool,
    pub(crate) get: Value,
    pub(crate) has_set: bool,
    pub(crate) set: Value,
}

impl ParsedDesc {
    pub(crate) fn is_accessor(&self) -> bool {
        self.has_get || self.has_set
    }
    pub(crate) fn is_data(&self) -> bool {
        self.has_value || self.has_writable
    }
    pub(crate) fn is_generic(&self) -> bool {
        !self.is_accessor() && !self.is_data()
    }
}

pub(crate) fn parse_descriptor(vm: &mut Vm, desc_root: usize) -> Result<ParsedDesc, Value> {
    if let Some(pd) = crate::object_fast::try_fast_parse_descriptor(vm, desc_root)? {
        return Ok(pd);
    }
    let a_enum = vm.wk.enumerable;
    let a_cfg = vm.wk.configurable;
    let a_val = vm.wk.value;
    let a_writ = vm.wk.writable;
    let a_get = vm.wk.get;
    let a_set = vm.wk.set;

    let has_enumerable = crate::object_es2024::has_prop_result(vm, vm.root_at(desc_root), a_enum)?;
    let enumerable = if has_enumerable {
        let v = get_prop_result(vm, vm.root_at(desc_root), a_enum, None)?;
        unsafe { value_to_bool(vm.heap.cage_base(), v) }
    } else {
        false
    };
    let has_configurable = crate::object_es2024::has_prop_result(vm, vm.root_at(desc_root), a_cfg)?;
    let configurable = if has_configurable {
        let v = get_prop_result(vm, vm.root_at(desc_root), a_cfg, None)?;
        unsafe { value_to_bool(vm.heap.cage_base(), v) }
    } else {
        false
    };
    let has_value = crate::object_es2024::has_prop_result(vm, vm.root_at(desc_root), a_val)?;
    let value = if has_value {
        get_prop_result(vm, vm.root_at(desc_root), a_val, None)?
    } else {
        Value::UNDEFINED
    };
    let val_r = vm.push_root(value);
    let has_writable = crate::object_es2024::has_prop_result(vm, vm.root_at(desc_root), a_writ)?;
    let writable = if has_writable {
        let v = get_prop_result(vm, vm.root_at(desc_root), a_writ, None)?;
        unsafe { value_to_bool(vm.heap.cage_base(), v) }
    } else {
        false
    };
    let has_get = crate::object_es2024::has_prop_result(vm, vm.root_at(desc_root), a_get)?;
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
    let has_set = crate::object_es2024::has_prop_result(vm, vm.root_at(desc_root), a_set)?;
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
        let next_count = slot
            .checked_add(1)
            .ok_or_else(|| {
                vm.pop_roots(val_r);
                vm.make_range_error("Out of memory")
            })?;
        {
            let sh = vm.shapes.get_mut(shape_id);
            sh.prop_count = next_count;
            if (attrs & PROP_ACCESSOR) != 0 {
                sh.flags |= SHAPE_FLAG_HAS_ACCESSOR;
            }
            if let Some(ref mut map) = sh.prop_map { map.insert(atom, PropDesc { slot, attrs }); }
        }
        vm.shapes.bump_dict_absent_epoch(); vm.sync_dict_epoch();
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
        let mut next_slot = 0u32;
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

pub fn builtin_define_property(vm: &mut Vm, obj: Value, key: Value, desc: Value) -> Result<Value, Value> {
    if !obj.is_object() { return Err(vm.make_type_error("Object.defineProperty called on non-object")); }
    let saved = vm.push_root(obj);
    vm.push_root(key);
    let desc_r = vm.push_root(desc);
    let atom = crate::es2024_wave2::to_property_key_atom(vm, vm.root_at(saved + 1)).inspect_err(|_| vm.pop_roots(saved))?;
    if !vm.root_at(desc_r).is_object() { vm.pop_roots(saved); return Err(vm.make_type_error("Property description must be an object")); }
    if crate::proxy::is_proxy(vm, vm.root_at(saved)) {
        let k_norm = if let Some(sid) = vm.roots.atoms.symbol_for_atom(atom) { Value::from_symbol(sid) } else {
            let s = vm.roots.atoms.get_str(atom).to_owned();
            let sp = vm.alloc_str(&s).map_err(|_| { vm.pop_roots(saved); vm.make_range_error("oom") })?;
            Value::from_string(sp)
        };
        let ok = crate::proxy::proxy_define_property(vm, vm.root_at(saved).as_ptr().unwrap(), k_norm, vm.root_at(desc_r)).inspect_err(|_| vm.pop_roots(saved))?;
        let out = vm.root_at(saved); vm.pop_roots(saved);
        return if ok { Ok(out) } else { Err(vm.make_type_error("Proxy 'defineProperty' trap returned falsish")) };
    }
    let pd = parse_descriptor(vm, desc_r).inspect_err(|_| vm.pop_roots(saved))?;
    define_property_with_parsed(vm, saved, Some(desc_r), atom, pd)
}

pub(crate) fn define_property_parsed(vm: &mut Vm, obj: Value, key: Value, pd: ParsedDesc) -> Result<Value, Value> {
    if !obj.is_object() { return Err(vm.make_type_error("Object.defineProperty called on non-object")); }
    let saved = vm.push_root(obj);
    vm.push_root(key);
    let atom = crate::es2024_wave2::to_property_key_atom(vm, vm.root_at(saved + 1)).inspect_err(|_| vm.pop_roots(saved))?;
    define_property_with_parsed(vm, saved, None, atom, pd)
}

fn define_property_with_parsed(vm: &mut Vm, saved: usize, desc_r: Option<usize>, atom: u32, pd: ParsedDesc) -> Result<Value, Value> {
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

    if matches!(hdr.kind(), Some(CellKind::Promise | CellKind::RegExp | CellKind::ArrayBuffer)) {
        let props = ensure_aux_props(vm, ptr).map_err(|_| { vm.pop_roots(saved); vm.make_range_error("Out of memory") })?;
        if props.is_null() { vm.pop_roots(saved); return Err(vm.make_type_error("Cannot define property on frozen object")); }
        let k = vm.root_at(saved + 1);
        let _ = if let Some(dr) = desc_r {
            builtin_define_property(vm, Value::from_object(props), k, vm.root_at(dr))
        } else {
            let pd2 = ParsedDesc { value: vm.root_at(val_r), get: vm.root_at(get_r), set: vm.root_at(set_r), ..pd };
            define_property_parsed(vm, Value::from_object(props), k, pd2)
        }.inspect_err(|_| vm.pop_roots(saved))?;
        let out = vm.root_at(saved);
        vm.pop_roots(saved);
        return Ok(out);
    }
    if hdr.kind() == Some(CellKind::TypedArray) && let Some(dr) = desc_r {
        let ok = crate::typed_array_es2024::ta_define_own_prop(vm, ptr, key_live, vm.root_at(dr))
            .inspect_err(|_| vm.pop_roots(saved))?;
        let out = vm.root_at(saved);
        vm.pop_roots(saved);
        return if ok { Ok(out) } else { Err(vm.make_type_error("Cannot define property on TypedArray")) };
    }
    if hdr.kind() == Some(CellKind::Array) {
        if atom == vm.wk.length {
            crate::object_es2024::array_define_length(vm, saved, &pd, val_r)
                .inspect_err(|_| vm.pop_roots(saved))?;
            let out = vm.root_at(saved);
            vm.pop_roots(saved);
            return Ok(out);
        }
        if hdr.is_frozen_cell() {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("Cannot define property, object is not extensible"));
        }
        if let Some(idx_u32) = parse_array_index_str(vm.roots.atoms.get_str(atom)) {
            let idx = idx_u32 as usize;
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            let cur_len = array_len(vm, arr_live);
            if idx >= cur_len && !crate::object_es2024::is_array_length_writable(vm, arr_live) {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Cannot define property on array with non-writable length"));
            }
            let props = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).props };
            let in_props = !props.is_null() && vm.shapes.lookup(unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra }, atom).is_some();
            let exists_dense = array_has(vm, arr_live, idx);
            let is_ext = is_object_extensible(vm, arr_live);
            let is_sealed = !props.is_null() && vm.shapes.is_sealed(unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra });
            if !exists_dense && !in_props && !is_ext {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Cannot define property, object is not extensible"));
            }
            let def_a = !pd.is_accessor() && (!pd.has_writable || pd.writable) && (!pd.has_enumerable || pd.enumerable) && (!pd.has_configurable || pd.configurable);
            if !in_props && !is_sealed && def_a && (exists_dense || (pd.has_writable && pd.has_enumerable && pd.has_configurable)) {
                if pd.has_value || !exists_dense {
                    array_set(vm, arr_live, idx, vm.root_at(val_r)).map_err(|_| vm.make_range_error("Out of memory"))?;
                }
                let out = vm.root_at(saved);
                vm.pop_roots(saved);
                return Ok(out);
            }
            if exists_dense && !in_props {
                let old_v = array_get(vm, arr_live, idx);
                let r_old = vm.push_root(old_v);
                let p = ensure_aux_props(vm, arr_live).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
                let r_p = vm.push_root(Value::from_object(p));
                let old_live = vm.root_at(r_old);
                let old_attrs = if is_sealed { PROP_WRITABLE | PROP_ENUMERABLE } else { PROP_WRITABLE | PROP_ENUMERABLE | PROP_CONFIGURABLE };
                let _ = add_own_prop_with_attrs(vm, r_p, atom, old_attrs, old_live);
                vm.pop_roots(r_old);
                let _ = crate::array::array_delete(vm, vm.root_at(saved).as_ptr().unwrap(), idx);
            }
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            if array_len(vm, arr_live) <= idx {
                array_set_length(vm, arr_live, (idx + 1) as u32).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
            }
        }
    }

    let mut is_frozen_target_cell = hdr.is_frozen_cell();
    let check_frozen_implicit = |vm: &mut Vm, iv: Value, pd: &ParsedDesc, val_r: usize| -> Result<Value, Value> {
        let ok = !pd.is_accessor()
            && !(pd.has_configurable && pd.configurable)
            && !(pd.has_enumerable && pd.enumerable)
            && !(pd.has_writable && pd.writable)
            && (!pd.has_value || same_value(vm, vm.root_at(val_r), iv));
        let out = vm.root_at(saved);
        vm.pop_roots(saved);
        if ok { Ok(out) } else { Err(vm.make_type_error("Cannot redefine non-configurable property")) }
    };
    let target_ptr = match hdr.kind() {
        Some(CellKind::Object) => {
            let live_obj = vm.root_at(saved);
            if let Some((s, idx)) = crate::es2024_ops::boxed_string_atom(vm, live_obj, atom) {
                let v = vm.root_at(val_r);
                crate::es2024_ops::boxed_string_define_check(
                    vm, s, idx, pd.is_accessor(), pd.has_writable, pd.writable,
                    pd.has_enumerable, pd.enumerable, pd.has_configurable, pd.configurable,
                    pd.has_value, v,
                ).inspect_err(|_| vm.pop_roots(saved))?;
                let out = vm.root_at(saved);
                vm.pop_roots(saved);
                return Ok(out);
            }
            live_obj.as_ptr().unwrap()
        }
        Some(CellKind::Closure | CellKind::NativeFn | CellKind::Array) => {
            let live_ptr = vm.root_at(saved).as_ptr().unwrap();
            let live_hdr = unsafe { *(vm.heap.ptr_to_raw(live_ptr) as *const CellHeader) };
            is_frozen_target_cell = live_hdr.is_frozen_cell();
            let existing_p = match live_hdr.kind() {
                Some(CellKind::Closure) => unsafe { (*(vm.heap.ptr_to_raw(live_ptr) as *const ClosureCell)).props },
                Some(CellKind::NativeFn) => unsafe { (*(vm.heap.ptr_to_raw(live_ptr) as *const NativeFnCell)).props },
                Some(CellKind::Array) => unsafe { (*(vm.heap.ptr_to_raw(live_ptr) as *const ArrayCell)).props },
                _ => HeapPtr32::NULL,
            };
            let existing_has_atom = !existing_p.is_null()
                && vm.shapes.lookup(unsafe { (*(vm.heap.ptr_to_raw(existing_p) as *const ObjectCell)).header.extra }, atom).is_some();
            if is_frozen_target_cell
                && matches!(live_hdr.kind(), Some(CellKind::Closure | CellKind::NativeFn))
                && (atom == vm.wk.name || atom == vm.wk.length)
                && !existing_has_atom
            {
                if let Some(iv) = fn_implicit_prop(vm, live_ptr, live_hdr.kind().unwrap(), atom) {
                    return check_frozen_implicit(vm, iv, &pd, val_r);
                }
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Cannot define property, object is not extensible"));
            }
            let p = ensure_aux_props(vm, live_ptr).map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            if p.is_null() {
                vm.pop_roots(saved);
                return Err(vm.make_type_error("Cannot define property, object is not extensible"));
            }
            let r_p = vm.push_root(Value::from_object(p));
            if !is_frozen_target_cell
                && matches!(live_hdr.kind(), Some(CellKind::Closure | CellKind::NativeFn))
                && (atom == vm.wk.name || atom == vm.wk.length)
            {
                let sh = unsafe { (*(vm.heap.ptr_to_raw(p) as *const ObjectCell)).header.extra };
                let fn_live = vm.root_at(saved).as_ptr().unwrap();
                if vm.shapes.is_non_extensible(sh) && vm.shapes.lookup(sh, atom).is_none() {
                    if let Some(iv) = fn_implicit_prop(vm, fn_live, live_hdr.kind().unwrap(), atom) {
                        return check_frozen_implicit(vm, iv, &pd, val_r);
                    }
                    vm.pop_roots(saved);
                    return Err(vm.make_type_error("Cannot define property, object is not extensible"));
                }
                if vm.shapes.lookup(sh, atom).is_none()
                    && let Some(iv) = fn_implicit_prop(vm, fn_live, live_hdr.kind().unwrap(), atom)
                {
                    if let Err(e) = add_own_prop_with_attrs(vm, r_p, atom, PROP_CONFIGURABLE, iv) {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
                } else {
                    let del = if atom == vm.wk.name { FLAG_FN_NAME_DELETED } else { FLAG_FN_LENGTH_DELETED };
                    let fn_live2 = vm.root_at(saved).as_ptr().unwrap();
                    unsafe { (*(vm.heap.ptr_to_raw(fn_live2) as *mut CellHeader)).meta &= !del; }
                }
            }
            if live_hdr.kind() == Some(CellKind::Closure) && atom == vm.wk.prototype {
                let cl_live = vm.root_at(saved).as_ptr().unwrap();
                unsafe {
                    (*(vm.heap.ptr_to_raw(cl_live) as *mut ClosureCell)).instance_shape = 0;
                }
            }
            let p_live = vm.root_at(r_p).as_ptr().unwrap();
            vm.pop_roots(r_p);
            p_live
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
            if is_frozen_target_cell || vm.shapes.is_non_extensible(shape_id) {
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
            let locked_frozen = is_frozen_target_cell || vm.shapes.is_frozen(shape_id);
            let cur_cfg = !locked_frozen && (cur.attrs & PROP_CONFIGURABLE) != 0;
            let cur_enum = (cur.attrs & PROP_ENUMERABLE) != 0;
            let cur_acc = (cur.attrs & PROP_ACCESSOR) != 0;
            let cur_writ = !locked_frozen && (cur.attrs & PROP_WRITABLE) != 0;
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
                } else if vm.shapes.is_dict(new_sh) {
                    vm.sync_dict_epoch();
                }
                if new_is_acc && is_proto {
                    invalidate_add_ics(vm);
                }
            } else if is_proto {
                vm.shapes.bump_proto_epoch();
                vm.sync_epoch_and_caches();
                if new_is_acc {
                    invalidate_add_ics(vm);
                }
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
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let h_key = scope.root(key);
    let ptr0 = scope.get_ptr(h_obj);
    let kind = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr0) as *const CellHeader)).kind() };
    if kind == Some(CellKind::TypedArray) {
        let kv = scope.get(h_key);
        return crate::typed_array_es2024::ta_get_own_prop_desc(scope.vm(), ptr0, kv);
    }
    let kv = scope.get(h_key);
    let atom = crate::es2024_wave2::to_property_key_atom(scope.vm(), kv)?;
    let ptr = scope.get_ptr(h_obj);
    let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader) };
    let props_ptr = match hdr.kind() {
        Some(CellKind::Object) => ptr,
        Some(CellKind::Array) => {
            if atom == scope.vm_ref().wk.length {
                let w = crate::object_es2024::is_array_length_writable(scope.vm_ref(), ptr);
                let l = array_len(scope.vm_ref(), ptr) as f64;
                return make_data_desc_obj(scope.vm(), Value::from_f64(l), w, false, false);
            }
            let p = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ArrayCell)).props };
            if !p.is_null() {
                let ps = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(p) as *const ObjectCell)).header.extra };
                if scope.vm_ref().shapes.lookup(ps, atom).is_some() {
                    return descriptor_from_obj(scope.vm(), p, atom);
                }
            }
            if let Some(idx_u32) = parse_array_index_str(scope.vm_ref().roots.atoms.get_str(atom)) {
                let idx = idx_u32 as usize;
                let frozen = hdr.is_frozen_cell() || (!p.is_null() && scope.vm_ref().shapes.is_frozen(unsafe { (*(scope.vm_ref().heap.ptr_to_raw(p) as *const ObjectCell)).header.extra }));
                let sealed = frozen || (!p.is_null() && scope.vm_ref().shapes.is_sealed(unsafe { (*(scope.vm_ref().heap.ptr_to_raw(p) as *const ObjectCell)).header.extra }));
                return if array_has(scope.vm_ref(), ptr, idx) {
                    let elem = array_get(scope.vm_ref(), ptr, idx);
                    make_data_desc_obj(scope.vm(), elem, !frozen, true, !sealed)
                } else { Ok(Value::UNDEFINED) };
            }
            return Ok(Value::UNDEFINED);
        }
        Some(CellKind::Closure) => {
            let p = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ClosureCell)).props };
            if !p.is_null() {
                let ps = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(p) as *const ObjectCell)).header.extra };
                if scope.vm_ref().shapes.lookup(ps, atom).is_some() {
                    return descriptor_from_obj(scope.vm(), p, atom);
                }
            }
            if let Some(val) = fn_implicit_prop(scope.vm(), ptr, CellKind::Closure, atom) {
                return make_data_desc_obj(scope.vm(), val, false, false, !hdr.is_frozen_cell());
            }
            return Ok(Value::UNDEFINED);
        }
        Some(CellKind::NativeFn) => {
            let p = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const NativeFnCell)).props };
            if !p.is_null() {
                let ps = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(p) as *const ObjectCell)).header.extra };
                if scope.vm_ref().shapes.lookup(ps, atom).is_some() {
                    return descriptor_from_obj(scope.vm(), p, atom);
                }
            }
            if let Some(val) = fn_implicit_prop(scope.vm(), ptr, CellKind::NativeFn, atom) {
                return make_data_desc_obj(scope.vm(), val, false, false, !hdr.is_frozen_cell());
            }
            return Ok(Value::UNDEFINED);
        }
        Some(CellKind::RegExp) => {
            let p = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell)).props };
            if !p.is_null() {
                let ps = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(p) as *const ObjectCell)).header.extra };
                if scope.vm_ref().shapes.lookup(ps, atom).is_some() {
                    return descriptor_from_obj(scope.vm(), p, atom);
                }
            }
            if scope.vm_ref().roots.atoms.get_str(atom) == "lastIndex" {
                let li = unsafe {
                    let c = &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell);
                    scope.vm_ref().unpack_small_value(c.last_index)
                };
                return make_data_desc_obj(scope.vm(), li, true, false, false);
            }
            return Ok(Value::UNDEFINED);
        }
        Some(CellKind::Promise) => {
            let p = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ibex_heap::PromiseCell)).props };
            if p.is_null() { return Ok(Value::UNDEFINED); }
            p
        }
        Some(CellKind::ArrayBuffer) => {
            let p = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayBufferCell)).props };
            if p.is_null() { return Ok(Value::UNDEFINED); }
            p
        }
        Some(CellKind::Proxy) => {
            return crate::proxy::proxy_get_own_prop_desc(scope.vm(), ptr, atom);
        }
        _ => return Ok(Value::UNDEFINED),
    };
    descriptor_from_obj(scope.vm(), props_ptr, atom)
}

fn descriptor_from_obj(vm: &mut Vm, props_ptr: HeapPtr32, atom: u32) -> Result<Value, Value> {
    let shape_id = unsafe { (*(vm.heap.ptr_to_raw(props_ptr) as *const ObjectCell)).header.extra };
    let Some(desc) = vm.shapes.lookup(shape_id, atom) else {
        if let Some((s, idx)) = crate::es2024_ops::boxed_string_atom(vm, Value::from_object(props_ptr), atom) {
            let ch = crate::es2024_ops::boxed_string_get_index(vm, s, idx)?;
            return make_data_desc_obj(vm, ch, false, true, false);
        }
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
            let (num_params, flags, name_str) = {
                let m = vm.modules.get(mod_id)?;
                let meta = m.func_metas.get(fn_id)?;
                (meta.num_params, meta.flags, meta.name_str)
            };
            if atom == vm.wk.length {
                let len = if (flags & ibex_bc::FUNC_FLAG_HAS_SPEC_LENGTH) != 0 {
                    (flags >> ibex_bc::FUNC_SPEC_LENGTH_SHIFT) as f64
                } else {
                    num_params as f64
                };
                return Some(Value::from_f64(len));
            }
            let empty_s = vm.get_empty_str().unwrap_or(vm.roots.empty_str);
            let s_ptr = vm
                .get_mod_string_in(mod_id, name_str)
                .ok()
                .filter(|p| !p.is_null())
                .unwrap_or(empty_s);
            let s_ptr = if !s_ptr.is_null() {
                let raw_s = unsafe { crate::string::heap_string_to_rust(&vm.heap, s_ptr) };
                if matches!(raw_s.as_str(), "<anonymous>" | "<arrow>" | "<ctor>" | "<class>") {
                    empty_s
                } else {
                    s_ptr
                }
            } else {
                empty_s
            };
            Some(Value::from_string(s_ptr))
        }
        CellKind::NativeFn => {
            let (nf_name, bid, bcap) = unsafe {
                let nf = &*(raw as *const NativeFnCell);
                (nf.name_str, nf.header.extra, nf.bound_cap)
            };
            if atom == vm.wk.name {
                let s_ptr = if nf_name.is_null() {
                    vm.get_empty_str().unwrap_or(vm.roots.empty_str)
                } else {
                    nf_name
                };
                return Some(Value::from_string(s_ptr));
            }
            let b = crate::builtin_ids::BuiltinId::from_u32(bid);
            let len = if b == crate::builtin_ids::BuiltinId::BoundCallback
                && matches!(
                    vm.roots.bound_callbacks.get(bcap as usize),
                    Some(
                        crate::vm::BoundCallback::PromiseResolve { .. }
                            | crate::vm::BoundCallback::PromiseReject { .. }
                    )
                )
            {
                1
            } else {
                b.spec_length()
            };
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

pub use crate::es2024_ops::ensure_closure_prototype;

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
    key_atom: Option<u32>,
    key_name: &str,
    val: Value,
) -> Result<(), Value> {
    let vr = vm.push_root(val);
    let item = match mode {
        0 => {
            let sp = match key_atom {
                Some(a) => vm.get_atom_str_cell(a),
                None => vm.alloc_str(key_name),
            }
            .map_err(|_| vm.make_range_error("oom"))?;
            Value::from_string(sp)
        }
        1 => vm.root_at(vr),
        _ => {
            let pair = alloc_array(vm, 2, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("oom"))?;
            let pr = vm.push_root(Value::from_object(pair));
            let sp = match key_atom {
                Some(a) => vm.get_atom_str_cell(a),
                None => vm.alloc_str(key_name),
            }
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
    if target.is_null() || target.is_undefined() {
        return Err(vm.make_type_error("Cannot convert undefined or null to object"));
    }
    let saved = vm.push_root(target);
    if target.is_object() {
        let ptr = target.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object)
            && let Some(fast_res) = crate::object_fast::fast_object_keys_values_entries(vm, saved, mode)
                .inspect_err(|_| vm.pop_roots(saved))?
        {
            vm.pop_roots(saved);
            return Ok(fast_res);
        }
    }
    let arr = alloc_array(vm, 4, ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("out of memory"))?;
    let arr_r = vm.push_root(Value::from_object(arr));
    let target_live = vm.root_at(saved);
    if target_live.is_string() {
        let s = unsafe {
            crate::string::heap_string_to_rust(&vm.heap, target_live.as_ptr().unwrap())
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
            push_kv_item(vm, arr_r, mode, None, &i.to_string(), v)?;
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
    if hdr.kind() == Some(CellKind::Proxy) {
        vm.pop_roots(saved);
        return crate::es2024_ops::builtin_object_keys_proxy(vm, target_live, mode);
    }
    match hdr.kind() {
        Some(CellKind::Object) => {
            if let Some((_, indices)) = crate::es2024_ops::boxed_string_indices(vm, target_live) {
                for i in indices {
                    let val = if mode != 0 {
                        let s = crate::es2024_ops::boxed_string_index(vm, vm.root_at(saved), i).unwrap();
                        crate::es2024_ops::boxed_string_get_index(vm, s, i as usize)?
                    } else { Value::UNDEFINED };
                    push_kv_item(vm, arr_r, mode, None, &i.to_string(), val)?;
                }
            }
            let obj_live = vm.root_at(saved).as_ptr().unwrap();
            let cur_sh = unsafe { (*(vm.heap.ptr_to_raw(obj_live) as *const ObjectCell)).header.extra };
            let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(cur_sh));
            for (atom, desc) in keys {
                if (desc.attrs & PROP_ENUMERABLE) == 0 || vm.roots.atoms.is_hidden_atom(atom) {
                    continue;
                }
                let val = if mode != 0 {
                    // ES2024 §7.3.23 EnumerableOwnPropertyNames: re-check live descriptor (a prior getter may delete or hide this key).
                    let obj_v = vm.root_at(saved);
                    let obj_p = obj_v.as_ptr().unwrap();
                    let cur_shape = unsafe { (*(vm.heap.ptr_to_raw(obj_p) as *const ObjectCell)).header.extra };
                    let Some(live_desc) = vm.shapes.lookup(cur_shape, atom) else {
                        continue;
                    };
                    if (live_desc.attrs & PROP_ENUMERABLE) == 0 {
                        continue;
                    }
                    read_own_prop_value(vm, obj_v, obj_p, live_desc)?
                } else {
                    Value::UNDEFINED
                };
                push_kv_item(vm, arr_r, mode, Some(atom), "", val)?;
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
                push_kv_item(vm, arr_r, mode, None, &i.to_string(), val)?;
            }
            let props = unsafe {
                (*(vm.heap.ptr_to_raw(vm.root_at(saved).as_ptr().unwrap()) as *const ArrayCell))
                    .props
            };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                let keys = order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps));
                for (atom, desc) in keys {
                    if (desc.attrs & PROP_ENUMERABLE) == 0 || vm.roots.atoms.is_hidden_atom(atom) {
                        continue;
                    }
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
                    push_kv_item(vm, arr_r, mode, Some(atom), "", val)?;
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
                push_kv_item(vm, arr_r, mode, None, &i.to_string(), val)?;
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
                    if (desc.attrs & PROP_ENUMERABLE) == 0 || vm.roots.atoms.is_hidden_atom(atom) {
                        continue;
                    }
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
                    push_kv_item(vm, arr_r, mode, Some(atom), "", val)?;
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
    crate::object_es2024::collect_own_property_names_impl(vm, target)
}

/// Shared `Object.hasOwn` / `Object.prototype.hasOwnProperty` check.
pub fn has_own_property(vm: &mut Vm, target: Value, key: Value) -> bool {
    let Some(ptr) = target.as_ptr().filter(|_| target.is_object()) else {
        return false;
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Array)
        && let Some(idx) = value_to_array_index(vm, key)
        && array_has(vm, ptr, idx)
    {
        return true;
    }
    let atom = prop_key_to_atom(vm, key);
    let aux_has = |vm: &Vm, ptr: HeapPtr32| {
        let props = crate::object_es2024::aux_props_of(vm, ptr);
        !props.is_null()
            && vm
                .shapes
                .lookup(unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra }, atom)
                .is_some()
    };
    match hdr.kind() {
        Some(CellKind::Object) => {
            vm.shapes.lookup(hdr.extra, atom).is_some()
                || crate::es2024_ops::boxed_string_atom(vm, target, atom).is_some()
        }
        Some(CellKind::Array) => atom == vm.wk.length || aux_has(vm, ptr),
        Some(CellKind::TypedArray) => {
            crate::typed_array_es2024::ta_has_prop_numeric(vm, ptr, atom).unwrap_or(false)
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            fn_implicit_is_present(vm, ptr, atom) || aux_has(vm, ptr)
        }
        Some(CellKind::RegExp) => vm.roots.atoms.get_str(atom) == "lastIndex" || aux_has(vm, ptr),
        Some(CellKind::Promise | CellKind::ArrayBuffer) => aux_has(vm, ptr),
        _ => false,
    }
}

/// `Object.defineProperties(obj, props)` per ES2024 20.1.2.3.
pub fn builtin_define_properties(vm: &mut Vm, obj: Value, props: Value) -> Result<Value, Value> {
    crate::object_es2024::builtin_define_properties_es2024(vm, obj, props)
}
