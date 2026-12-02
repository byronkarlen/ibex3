//! Heap object, array (`ElementsKind`), typed-array, and property-access operations
//! with 4-entry PIC population and capability-safe `immutable_prototype` / `frozen` enforcement.
//!
//! @ref LLP 0001#33-object-model-hidden-classes-and-inline-caches — PICs and ElementsKind arrays
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — override-safe immutable_prototype

use crate::abi::{
    PIC_ABSENT, PIC_ADD_INLINE, PIC_OWN_INLINE, PIC_OWN_OVERFLOW, PIC_PROTO_INLINE, Pic4, PicEntry,
};
use crate::shape::{PROP_DEFAULT, PROP_WRITABLE, SHAPE_FLAG_FROZEN};
use crate::string::{heap_string_to_rust, heap_strings_equal, js_str_to_f64};
use crate::vm::Vm;
use ibex_heap::{
    ArrayBufferCell, ArrayCell, CellHeader, CellKind, ClosureCell, DoubleArrayCell, ElementsKind,
    FLAG_EXTERNAL, NativeFnCell, ObjectCell, OutOfMemory, SmallValueArrayCell, TypedArrayCell,
    TypedArrayKind, double_array_size, object_size, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

/// Mutable slice over an `ObjectCell`'s inline `SmallValue` slots.
///
/// # Safety
/// `ptr` must point to a valid `ObjectCell` inside `cage_base` with no overlapping aliases.
#[inline(always)]
pub unsafe fn object_inline_slots_mut<'a>(
    cage_base: *mut u8,
    ptr: HeapPtr32,
) -> &'a mut [SmallValue] {
    let raw = unsafe { cage_base.add(ptr.0 as usize) };
    let hdr = unsafe { *(raw as *const CellHeader) };
    let cap = hdr.aux() as usize;
    unsafe {
        core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue,
            cap,
        )
    }
}

/// Allocate an empty `ObjectCell` with given prototype and inline slot capacity.
pub fn alloc_object_with_proto(
    vm: &mut Vm,
    proto: HeapPtr32,
    inline_cap: u16,
) -> Result<HeapPtr32, OutOfMemory> {
    let saved = vm.roots.handles.len();
    if !proto.is_null() {
        vm.push_root(Value::from_object(proto));
    }
    let sz = object_size(inline_cap);
    let ptr = vm.alloc_gc(sz)?;
    let proto_live = if !proto.is_null() {
        vm.root_at(saved).as_ptr().unwrap()
    } else {
        HeapPtr32::NULL
    };
    vm.pop_roots(saved);

    let root_shape = vm.shapes.root_shape_id();
    unsafe {
        let raw = vm.heap.ptr_to_raw(ptr);
        let obj = raw as *mut ObjectCell;
        (*obj).header = CellHeader::new(CellKind::Object, 0, inline_cap, root_shape);
        (*obj).overflow = HeapPtr32::NULL;
        (*obj).proto = proto_live;
        let slots = core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue,
            inline_cap as usize,
        );
        slots.fill(SmallValue::EMPTY);
    }
    Ok(ptr)
}

/// Allocate a `NativeFnCell` backed by a builtin ID.
pub fn alloc_native_fn(
    vm: &mut Vm,
    builtin_id: u32,
    name: &str,
    bound_cap: u32,
) -> Result<HeapPtr32, OutOfMemory> {
    let saved = vm.roots.handles.len();
    let name_ptr = vm.alloc_str(name)?;
    vm.push_root(Value::from_string(name_ptr));
    let ptr = vm.alloc_gc(core::mem::size_of::<NativeFnCell>())?;
    let name_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    let fproto = vm.roots.intrinsics.function_proto;
    unsafe {
        let cell = vm.heap.ptr_to_raw(ptr) as *mut NativeFnCell;
        (*cell).header = CellHeader::new(CellKind::NativeFn, 0, 0, builtin_id);
        (*cell).proto = fproto;
        (*cell).bound_cap = bound_cap;
        (*cell).props = HeapPtr32::NULL;
        (*cell).name_str = name_live;
    }
    Ok(ptr)
}

/// Freeze an intrinsic object/function with `SHAPE_FLAG_IMMUTABLE_PROTO | SHAPE_FLAG_FROZEN`.
pub fn freeze_intrinsic(vm: &mut Vm, ptr: HeapPtr32) {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            let new_shape = vm.shapes.freeze_intrinsic_shape(hdr.extra);
            unsafe {
                let obj = vm.heap.ptr_to_raw(ptr) as *mut ObjectCell;
                (*obj).header.extra = new_shape;
            }
        }
        Some(CellKind::NativeFn) => {
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const NativeFnCell)).props };
            if !props.is_null() {
                freeze_intrinsic(vm, props);
            }
        }
        Some(CellKind::Closure) => {
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ClosureCell)).props };
            if !props.is_null() {
                freeze_intrinsic(vm, props);
            }
        }
        _ => {}
    }
}

/// Freeze a user object (`Object.freeze`).
pub fn freeze_object(vm: &mut Vm, ptr: HeapPtr32) {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Object) {
        let new_shape = vm.shapes.derive_with_flags(hdr.extra, SHAPE_FLAG_FROZEN, true);
        unsafe {
            let obj = vm.heap.ptr_to_raw(ptr) as *mut ObjectCell;
            (*obj).header.extra = new_shape;
        }
        vm.shapes.bump_proto_epoch();
        vm.sync_epoch_and_caches();
    }
}

/// Check if an object is frozen (`Object.isFrozen`).
pub fn is_object_frozen(vm: &Vm, ptr: HeapPtr32) -> bool {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Object) {
        vm.shapes.is_frozen(hdr.extra)
    } else {
        true
    }
}

/// Read an own slot by slot index (handles inline and overflow storage).
#[inline]
pub fn read_own_slot(vm: &Vm, obj_ptr: HeapPtr32, slot: u16) -> Value {
    let base = vm.heap.cage_base();
    let raw = unsafe { base.add(obj_ptr.0 as usize) };
    let obj = unsafe { &*(raw as *const ObjectCell) };
    let inline_cap = obj.header.aux();
    let sv = if slot < inline_cap {
        unsafe { *(raw.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue).add(slot as usize) }
    } else {
        if obj.overflow.is_null() {
            return Value::UNDEFINED;
        }
        let ov_idx = (slot - inline_cap) as usize;
        let ov_raw = unsafe { base.add(obj.overflow.0 as usize) };
        let ov = unsafe { &*(ov_raw as *const SmallValueArrayCell) };
        if ov_idx >= ov.len as usize {
            return Value::UNDEFINED;
        }
        unsafe {
            *(ov_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                .add(ov_idx)
        }
    };
    if sv == SmallValue::EMPTY {
        Value::UNDEFINED
    } else {
        vm.unpack_small_value(sv)
    }
}

/// Write an own slot by slot index, growing overflow array if needed.
pub fn write_own_slot(
    vm: &mut Vm,
    obj_ptr: HeapPtr32,
    slot: u16,
    val: Value,
) -> Result<(), OutOfMemory> {
    let saved = vm.roots.handles.len();
    vm.push_root(Value::from_object(obj_ptr));
    vm.push_root(val);

    let sv = vm.pack_small_value(val)?;
    let obj_live = vm.root_at(saved).as_ptr().unwrap();
    let inline_cap = unsafe { (*(vm.heap.ptr_to_raw(obj_live) as *const ObjectCell)).header.aux() };

    if slot < inline_cap {
        unsafe {
            let slots = object_inline_slots_mut(vm.heap.cage_base(), obj_live);
            slots[slot as usize] = sv;
        }
        vm.heap.write_barrier_sv(obj_live, sv);
        vm.pop_roots(saved);
        return Ok(());
    }

    let ov_idx = (slot - inline_cap) as usize;
    let cur_ov = unsafe { (*(vm.heap.ptr_to_raw(obj_live) as *const ObjectCell)).overflow };
    let cur_cap = if cur_ov.is_null() {
        0
    } else {
        unsafe { (*(vm.heap.ptr_to_raw(cur_ov) as *const SmallValueArrayCell)).header.extra as usize }
    };

    if ov_idx >= cur_cap {
        let new_cap = (ov_idx + 1).next_power_of_two().max(4) as u32;
        let new_ov = vm.alloc_gc(sv_array_size(new_cap))?;
        let obj_live = vm.root_at(saved).as_ptr().unwrap();
        let old_ov = unsafe { (*(vm.heap.ptr_to_raw(obj_live) as *const ObjectCell)).overflow };
        unsafe {
            let dst_raw = vm.heap.ptr_to_raw(new_ov);
            let dst_hdr = dst_raw as *mut SmallValueArrayCell;
            (*dst_hdr).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, new_cap);
            (*dst_hdr).len = (ov_idx + 1) as u32;
            (*dst_hdr).pad = 0;
            let dst_elems = core::slice::from_raw_parts_mut(
                dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                new_cap as usize,
            );
            dst_elems.fill(SmallValue::EMPTY);
            if !old_ov.is_null() {
                let src_raw = vm.heap.ptr_to_raw(old_ov);
                let old_len = (*(src_raw as *const SmallValueArrayCell)).len as usize;
                let src_elems = core::slice::from_raw_parts(
                    src_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                    old_len,
                );
                dst_elems[..old_len].copy_from_slice(src_elems);
                if old_len > (ov_idx + 1) {
                    (*dst_hdr).len = old_len as u32;
                }
            }
            let obj_cell = vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell;
            (*obj_cell).overflow = new_ov;
        }
        vm.heap.write_barrier_ptr(obj_live, new_ov);
    }

    let val_live = vm.root_at(saved + 1);
    let sv_live = vm.pack_small_value(val_live)?;
    let obj_live = vm.root_at(saved).as_ptr().unwrap();
    let ov_ptr = unsafe { (*(vm.heap.ptr_to_raw(obj_live) as *const ObjectCell)).overflow };
    unsafe {
        let ov_raw = vm.heap.ptr_to_raw(ov_ptr);
        let ov = &mut *(ov_raw as *mut SmallValueArrayCell);
        if (ov_idx as u32) >= ov.len {
            ov.len = (ov_idx + 1) as u32;
        }
        let elems = core::slice::from_raw_parts_mut(
            ov_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            ov.header.extra as usize,
        );
        elems[ov_idx] = sv_live;
    }
    vm.heap.write_barrier_sv(ov_ptr, sv_live);
    vm.pop_roots(saved);
    Ok(())
}

/// Ensure a `NativeFnCell` or `ClosureCell` has an auxiliary `ObjectCell` for custom properties (like `.prototype`).
pub fn ensure_aux_props(vm: &mut Vm, fn_ptr: HeapPtr32) -> Result<HeapPtr32, OutOfMemory> {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(fn_ptr) as *const CellHeader) };
    let existing = match hdr.kind() {
        Some(CellKind::NativeFn) => {
            unsafe { (*(vm.heap.ptr_to_raw(fn_ptr) as *const NativeFnCell)).props }
        }
        Some(CellKind::Closure) => {
            unsafe { (*(vm.heap.ptr_to_raw(fn_ptr) as *const ClosureCell)).props }
        }
        Some(CellKind::Array) => {
            unsafe { (*(vm.heap.ptr_to_raw(fn_ptr) as *const ArrayCell)).props }
        }
        _ => return Ok(HeapPtr32::NULL),
    };
    if !existing.is_null() {
        return Ok(existing);
    }
    let saved = vm.push_root(Value::from_object(fn_ptr));
    let props = alloc_object_with_proto(vm, HeapPtr32::NULL, 4)?;
    let fn_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    unsafe {
        let raw = vm.heap.ptr_to_raw(fn_live);
        match hdr.kind() {
            Some(CellKind::NativeFn) => (*(raw as *mut NativeFnCell)).props = props,
            Some(CellKind::Closure) => (*(raw as *mut ClosureCell)).props = props,
            Some(CellKind::Array) => (*(raw as *mut ArrayCell)).props = props,
            _ => {}
        }
    }
    vm.heap.write_barrier_ptr(fn_live, props);
    Ok(props)
}

/// Unchecked own-property define/set used during intrinsic bootstrap.
pub fn put_own_prop_unchecked(
    vm: &mut Vm,
    target: HeapPtr32,
    atom: u32,
    val: Value,
) -> Result<(), OutOfMemory> {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(target) as *const CellHeader) };
    let obj_ptr = match hdr.kind() {
        Some(CellKind::Object) => target,
        Some(CellKind::NativeFn | CellKind::Closure | CellKind::Array) => {
            let saved = vm.push_root(val);
            let p = ensure_aux_props(vm, target)?;
            let v_live = vm.root_at(saved);
            vm.pop_roots(saved);
            return put_own_prop_unchecked(vm, p, atom, v_live);
        }
        _ => return Ok(()),
    };

    let shape_id = unsafe { (*(vm.heap.ptr_to_raw(obj_ptr) as *const ObjectCell)).header.extra };
    if let Some(desc) = vm.shapes.lookup(shape_id, atom) {
        return write_own_slot(vm, obj_ptr, desc.slot, val);
    }
    if vm.shapes.is_dict(shape_id) {
        let slot = vm.shapes.get(shape_id).prop_count;
        let sh = vm.shapes.get_mut(shape_id);
        sh.prop_count += 1;
        if let Some(ref mut map) = sh.prop_map {
            map.insert(atom, crate::shape::PropDesc { slot, attrs: PROP_DEFAULT });
        }
        return write_own_slot(vm, obj_ptr, slot, val);
    }
    if let Some((new_shape, slot)) = vm.shapes.transition_add(shape_id, atom, PROP_DEFAULT) {
        let saved = vm.push_root(Value::from_object(obj_ptr));
        write_own_slot(vm, obj_ptr, slot, val)?;
        let obj_live = vm.root_at(saved).as_ptr().unwrap();
        vm.pop_roots(saved);
        unsafe {
            (*(vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell)).header.extra = new_shape;
        }
        Ok(())
    } else {
        // Transition to dictionary shape (> 64 properties)
        let keys = vm.shapes.own_keys_in_order(shape_id);
        let flags = vm.shapes.get(shape_id).flags;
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
            map.insert(atom, crate::shape::PropDesc { slot: next_slot, attrs: PROP_DEFAULT });
            sh.prop_count = next_slot + 1;
        }
        let saved = vm.push_root(Value::from_object(obj_ptr));
        write_own_slot(vm, obj_ptr, next_slot, val)?;
        let obj_live = vm.root_at(saved).as_ptr().unwrap();
        vm.pop_roots(saved);
        unsafe {
            (*(vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell)).header.extra = dict_id;
        }
        Ok(())
    }
}

/// Resolve the prototype `HeapPtr32` of any JS `Value` (primitives box to their intrinsic prototypes).
#[inline]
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
        Some(CellKind::Object) => unsafe { (*(raw as *const ObjectCell)).proto },
        Some(CellKind::Array) => unsafe { (*(raw as *const ArrayCell)).proto },
        Some(CellKind::Closure) => unsafe { (*(raw as *const ClosureCell)).proto },
        Some(CellKind::NativeFn) => unsafe { (*(raw as *const NativeFnCell)).proto },
        Some(CellKind::ArrayBuffer) => vm.roots.intrinsics.array_buffer_proto,
        Some(CellKind::TypedArray) => unsafe { (*(raw as *const TypedArrayCell)).proto },
        Some(CellKind::RegExp) => unsafe { (*(raw as *const ibex_heap::RegExpCell)).proto },
        Some(CellKind::Promise) => unsafe { (*(raw as *const ibex_heap::PromiseCell)).proto },
        Some(CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet) => {
            unsafe { (*(raw as *const ibex_heap::CollectionCell)).proto }
        }
        Some(CellKind::Proxy) => {
            let t = unsafe { (*(raw as *const ibex_heap::ProxyCell)).target };
            if t.is_null() { HeapPtr32::NULL } else { prototype_of(vm, Value::from_object(t)) }
        }
        _ => HeapPtr32::NULL,
    }
}

/// Set prototype of an object (`Object.setPrototypeOf`), respecting `immutable_prototype` / `frozen`.
pub fn set_prototype_of(vm: &mut Vm, obj_ptr: HeapPtr32, new_proto: HeapPtr32) -> Result<(), Value> {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(obj_ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            if vm.shapes.is_frozen(hdr.extra) || vm.shapes.is_immutable_proto(hdr.extra) {
                return Err(vm.make_type_error("Cannot set prototype of frozen or immutable object"));
            }
            unsafe {
                (*(vm.heap.ptr_to_raw(obj_ptr) as *mut ObjectCell)).proto = new_proto;
            }
            vm.heap.write_barrier_ptr(obj_ptr, new_proto);
            vm.shapes.bump_proto_epoch();
            vm.sync_epoch_and_caches();
        }
        Some(CellKind::Closure) => {
            unsafe {
                (*(vm.heap.ptr_to_raw(obj_ptr) as *mut ClosureCell)).proto = new_proto;
            }
            vm.heap.write_barrier_ptr(obj_ptr, new_proto);
            vm.shapes.bump_proto_epoch();
            vm.sync_epoch_and_caches();
        }
        _ => {}
    }
    Ok(())
}

/// Lookup property `atom` on `receiver`, optionally populating a 4-entry `Pic4`.
pub fn get_prop_with_ic(vm: &mut Vm, receiver: Value, atom: u32, pic: Option<&mut Pic4>) -> Value {
    // Handle `.length` and TypedArray special properties
    if receiver.is_string() {
        if atom == vm.wk.length {
            let hdr = unsafe { *(vm.heap.ptr_to_raw(receiver.as_ptr().unwrap()) as *const CellHeader) };
            return Value::from_f64(hdr.extra as f64);
        }
        return lookup_proto_chain(vm, vm.roots.intrinsics.string_proto, atom, None, 0);
    }
    if receiver.is_number() {
        return lookup_proto_chain(vm, vm.roots.intrinsics.number_proto, atom, None, 0);
    }
    if receiver.is_bool() {
        return lookup_proto_chain(vm, vm.roots.intrinsics.boolean_proto, atom, None, 0);
    }
    if receiver.is_bigint() {
        return lookup_proto_chain(vm, vm.roots.intrinsics.bigint_proto, atom, None, 0);
    }
    if let Some(sym) = receiver.as_symbol() {
        if vm.roots.atoms.get_str(atom) == "description" {
            return match vm.symbols.description(sym).map(|s| s.to_string()) {
                Some(d) => vm.alloc_str(&d).map(Value::from_string).unwrap_or(Value::UNDEFINED),
                None => Value::UNDEFINED,
            };
        }
        return lookup_proto_chain(vm, vm.roots.intrinsics.symbol_proto, atom, None, 0);
    }
    if !receiver.is_object() {
        return Value::UNDEFINED;
    }

    let ptr = receiver.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            let shape_id = hdr.extra;
            if atom == vm.wk.proto_key {
                let p = unsafe { (*(raw as *const ObjectCell)).proto };
                return if p.is_null() { Value::NULL } else { Value::from_object(p) };
            }
            if let Some(desc) = vm.shapes.lookup(shape_id, atom) {
                let inline_cap = hdr.aux();
                if let Some(p) = pic {
                    let kind = if desc.slot < inline_cap {
                        PIC_OWN_INLINE
                    } else {
                        PIC_OWN_OVERFLOW
                    };
                    let slot = if desc.slot < inline_cap {
                        desc.slot as u32
                    } else {
                        (desc.slot - inline_cap) as u32
                    };
                    insert_pic(
                        p,
                        PicEntry {
                            shape_id,
                            aux_u32: if kind == PIC_OWN_OVERFLOW { inline_cap as u32 } else { 0 },
                            slot,
                            kind_epoch: PicEntry::pack_kind_epoch(kind, 0),
                        },
                    );
                }
                return read_own_slot(vm, ptr, desc.slot);
            }
            let proto = unsafe { (*(raw as *const ObjectCell)).proto };
            lookup_proto_chain(vm, proto, atom, pic, shape_id)
        }
        Some(CellKind::Array) => {
            if atom == vm.wk.length {
                return Value::from_f64(hdr.extra as f64);
            }
            let arr = unsafe { &*(raw as *const ArrayCell) };
            if !arr.props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(arr.props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return read_own_slot(vm, arr.props, desc.slot);
                }
            }
            lookup_proto_chain(vm, arr.proto, atom, None, 0)
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(raw as *const TypedArrayCell) };
            if atom == vm.wk.length {
                return Value::from_f64(hdr.extra as f64);
            }
            if atom == vm.wk.byte_length {
                return Value::from_f64(ta.byte_len as f64);
            }
            if atom == vm.wk.byte_offset {
                return Value::from_f64(ta.byte_offset as f64);
            }
            if atom == vm.wk.buffer {
                return Value::from_object(ta.buffer);
            }
            lookup_proto_chain(vm, ta.proto, atom, None, 0)
        }
        Some(CellKind::ArrayBuffer) => {
            if atom == vm.wk.byte_length {
                return Value::from_f64(hdr.extra as f64);
            }
            lookup_proto_chain(vm, vm.roots.intrinsics.array_buffer_proto, atom, None, 0)
        }
        Some(CellKind::Closure) => {
            let cl = unsafe { &*(raw as *const ClosureCell) };
            if !cl.props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(cl.props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return read_own_slot(vm, cl.props, desc.slot);
                }
            }
            if atom == vm.wk.prototype {
                // Lazily allocate default `.prototype` object for JS functions (constructors)
                let saved = vm.push_root(receiver);
                if let Ok(proto_obj) = alloc_object_with_proto(vm, vm.roots.intrinsics.object_proto, 4) {
                    let fn_live = vm.root_at(saved).as_ptr().unwrap();
                    let _ = put_own_prop_unchecked(vm, fn_live, vm.wk.prototype, Value::from_object(proto_obj));
                    let res = get_prop_by_atom(vm, Value::from_object(fn_live), vm.wk.prototype);
                    vm.pop_roots(saved);
                    return res;
                }
                vm.pop_roots(saved);
            }
            lookup_proto_chain(vm, cl.proto, atom, None, 0)
        }
        Some(CellKind::NativeFn) => {
            let nf = unsafe { &*(raw as *const NativeFnCell) };
            if atom == vm.wk.name && !nf.name_str.is_null() {
                return Value::from_string(nf.name_str);
            }
            if !nf.props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(nf.props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return read_own_slot(vm, nf.props, desc.slot);
                }
            }
            lookup_proto_chain(vm, nf.proto, atom, None, 0)
        }
        Some(CellKind::RegExp) => {
            if let Some(v) = crate::regexp_js::get_regexp_prop(vm, ptr, atom) {
                return v;
            }
            let proto = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell)).proto };
            lookup_proto_chain(vm, proto, atom, None, 0)
        }
        Some(CellKind::Promise) => {
            let proto = unsafe { (*(raw as *const ibex_heap::PromiseCell)).proto };
            lookup_proto_chain(vm, proto, atom, None, 0)
        }
        Some(CellKind::Map | CellKind::Set) => {
            if vm.roots.atoms.get_str(atom) == "size" {
                return Value::from_f64(crate::collections::collection_size(vm, ptr) as f64);
            }
            let proto = unsafe { (*(raw as *const ibex_heap::CollectionCell)).proto };
            lookup_proto_chain(vm, proto, atom, None, 0)
        }
        Some(CellKind::WeakMap | CellKind::WeakSet) => {
            let proto = unsafe { (*(raw as *const ibex_heap::CollectionCell)).proto };
            lookup_proto_chain(vm, proto, atom, None, 0)
        }
        Some(CellKind::Proxy) => crate::collections::proxy_get(vm, ptr, atom, receiver)
            .unwrap_or_else(|e| {
                vm.state.exception = e;
                vm.state.status = crate::abi::DISPATCH_THROW;
                Value::UNDEFINED
            }),
        _ => Value::UNDEFINED,
    }
}

#[inline]
pub fn get_prop_by_atom(vm: &mut Vm, receiver: Value, atom: u32) -> Value {
    get_prop_with_ic(vm, receiver, atom, None)
}

fn lookup_proto_chain(
    vm: &Vm,
    mut cur: HeapPtr32,
    atom: u32,
    pic: Option<&mut Pic4>,
    receiver_shape: u32,
) -> Value {
    let mut depth = 0;
    while !cur.is_null() && depth < 64 {
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object) {
            let sh = hdr.extra;
            if let Some(desc) = vm.shapes.lookup(sh, atom) {
                if let Some(p) = pic
                    && receiver_shape != 0
                    && desc.slot < hdr.aux()
                {
                    insert_pic(
                        p,
                        PicEntry {
                            shape_id: receiver_shape,
                            aux_u32: cur.0,
                            slot: desc.slot as u32,
                            kind_epoch: PicEntry::pack_kind_epoch(
                                PIC_PROTO_INLINE,
                                vm.shapes.proto_epoch,
                            ),
                        },
                    );
                }
                return read_own_slot(vm, cur, desc.slot);
            }
            cur = unsafe { (*(raw as *const ObjectCell)).proto };
        } else if hdr.kind() == Some(CellKind::Closure) {
            let cl = unsafe { &*(raw as *const ClosureCell) };
            if !cl.props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(cl.props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return read_own_slot(vm, cl.props, desc.slot);
                }
            }
            cur = cl.proto;
        } else {
            break;
        }
        depth += 1;
    }
    if let Some(p) = pic
        && receiver_shape != 0
    {
        insert_pic(
            p,
            PicEntry {
                shape_id: receiver_shape,
                aux_u32: 0,
                slot: 0,
                kind_epoch: PicEntry::pack_kind_epoch(PIC_ABSENT, vm.shapes.proto_epoch),
            },
        );
    }
    Value::UNDEFINED
}

/// Set property `atom` on `receiver`, respecting `immutable_prototype` / `frozen` capability invariants
/// (override-safe on derived objects!) and optionally populating a 4-entry `Pic4`.
pub fn put_prop_with_ic(
    vm: &mut Vm,
    receiver: Value,
    atom: u32,
    val: Value,
    pic: Option<&mut Pic4>,
) -> Result<(), Value> {
    if !receiver.is_object() {
        return Err(vm.make_type_error("cannot set property on non-object"));
    }
    let ptr = receiver.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            let shape_id = hdr.extra;
            // Direct mutation on frozen or immutable_prototype object is rejected!
            if vm.shapes.is_frozen(shape_id) || vm.shapes.is_immutable_proto(shape_id) {
                return Err(vm.make_type_error("cannot mutate frozen or immutable intrinsic object"));
            }
            if atom == vm.wk.proto_key {
                let new_proto = if val.is_object() {
                    val.as_ptr().unwrap()
                } else {
                    HeapPtr32::NULL
                };
                unsafe {
                    (*(vm.heap.ptr_to_raw(ptr) as *mut ObjectCell)).proto = new_proto;
                }
                vm.heap.write_barrier_ptr(ptr, new_proto);
                vm.shapes.bump_proto_epoch();
                vm.sync_epoch_and_caches();
                return Ok(());
            }

            if let Some(desc) = vm.shapes.lookup(shape_id, atom) {
                if (desc.attrs & PROP_WRITABLE) == 0 {
                    return Err(vm.make_type_error("cannot assign to read-only property"));
                }
                let inline_cap = hdr.aux();
                if let Some(p) = pic {
                    let kind = if desc.slot < inline_cap {
                        PIC_OWN_INLINE
                    } else {
                        PIC_OWN_OVERFLOW
                    };
                    let slot = if desc.slot < inline_cap {
                        desc.slot as u32
                    } else {
                        (desc.slot - inline_cap) as u32
                    };
                    insert_pic(
                        p,
                        PicEntry {
                            shape_id,
                            aux_u32: if kind == PIC_OWN_OVERFLOW { inline_cap as u32 } else { 0 },
                            slot,
                            kind_epoch: PicEntry::pack_kind_epoch(kind, 0),
                        },
                    );
                }
                write_own_slot(vm, ptr, desc.slot, val)
                    .map_err(|_| vm.make_range_error("out of memory"))?;
                return Ok(());
            }

            // Override-safe `[[Set]]`: adding an own property on a mutable derived object whose
            // prototype has `immutable_prototype` SUCCEEDS by creating an own shadowing property!
            let inline_cap = hdr.aux();
            if !vm.shapes.is_dict(shape_id)
                && let Some((new_shape, slot)) = vm.shapes.transition_add(shape_id, atom, PROP_DEFAULT)
            {
                let saved = vm.push_root(receiver);
                write_own_slot(vm, ptr, slot, val)
                    .map_err(|_| vm.make_range_error("out of memory"))?;
                let obj_live = vm.root_at(saved).as_ptr().unwrap();
                vm.pop_roots(saved);
                unsafe {
                    (*(vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell)).header.extra = new_shape;
                }
                if let Some(p) = pic
                    && slot < inline_cap
                {
                    insert_pic(
                        p,
                        PicEntry {
                            shape_id,
                            aux_u32: new_shape,
                            slot: slot as u32,
                            kind_epoch: PicEntry::pack_kind_epoch(PIC_ADD_INLINE, 0),
                        },
                    );
                }
                return Ok(());
            }
            put_own_prop_unchecked(vm, ptr, atom, val)
                .map_err(|_| vm.make_range_error("out of memory"))
        }
        Some(CellKind::Array) => {
            if atom == vm.wk.length {
                let n = value_to_number(vm, val);
                if n.is_finite() && n >= 0.0 && (n as u32 as f64) == n {
                    array_set_length(vm, ptr, n as u32);
                    return Ok(());
                }
                return Err(vm.make_range_error("Invalid array length"));
            }
            put_own_prop_unchecked(vm, ptr, atom, val)
                .map_err(|_| vm.make_range_error("out of memory"))
        }
        Some(CellKind::NativeFn) => {
            if vm.locked_down {
                let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const NativeFnCell)).props };
                if !props.is_null() {
                    let sh = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                    if vm.shapes.is_frozen(sh) || vm.shapes.is_immutable_proto(sh) {
                        return Err(vm.make_type_error("cannot mutate frozen intrinsic function"));
                    }
                }
            }
            put_own_prop_unchecked(vm, ptr, atom, val)
                .map_err(|_| vm.make_range_error("out of memory"))
        }
        Some(CellKind::Closure) => put_own_prop_unchecked(vm, ptr, atom, val)
            .map_err(|_| vm.make_range_error("out of memory")),
        Some(CellKind::RegExp) => {
            if vm.roots.atoms.get_str(atom) == "lastIndex" {
                crate::regexp_js::set_regexp_last_index(vm, ptr, val)
                    .map_err(|_| vm.make_range_error("out of memory"))?;
            }
            Ok(())
        }
        Some(CellKind::Proxy) => {
            let _ = crate::collections::proxy_set(vm, ptr, atom, val, receiver)?;
            Ok(())
        }
        _ => Ok(()),
    }
}

pub fn has_prop_by_atom(vm: &Vm, receiver: Value, atom: u32) -> bool {
    if !receiver.is_object() {
        return false;
    }
    let mut cur = receiver.as_ptr().unwrap();
    let mut depth = 0;
    while !cur.is_null() && depth < 64 {
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Object) => {
                if vm.shapes.lookup(hdr.extra, atom).is_some() {
                    return true;
                }
                cur = unsafe { (*(raw as *const ObjectCell)).proto };
            }
            Some(CellKind::Array) => {
                if atom == vm.wk.length {
                    return true;
                }
                cur = unsafe { (*(raw as *const ArrayCell)).proto };
            }
            _ => return false,
        }
        depth += 1;
    }
    false
}

pub fn delete_prop_by_atom(vm: &mut Vm, receiver: Value, atom: u32) -> bool {
    if !receiver.is_object() {
        return true;
    }
    let ptr = receiver.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return true;
    }
    let shape_id = hdr.extra;
    if vm.shapes.is_frozen(shape_id) || vm.shapes.is_immutable_proto(shape_id) {
        return false;
    }
    let Some(desc) = vm.shapes.lookup(shape_id, atom) else {
        return true;
    };
    // Transition to dictionary shape and remove `atom`
    let keys = vm.shapes.own_keys_in_order(shape_id);
    let flags = vm.shapes.get(shape_id).flags;
    let dict_id = vm.shapes.new_dict_shape(flags);
    {
        let sh = vm.shapes.get_mut(dict_id);
        let map = sh.prop_map.as_mut().unwrap();
        let mut max_slot = 0u16;
        for (k, d) in keys {
            if k != atom {
                if d.slot >= max_slot {
                    max_slot = d.slot + 1;
                }
                map.insert(k, d);
            }
        }
        sh.prop_count = max_slot;
    }
    unsafe {
        (*(vm.heap.ptr_to_raw(ptr) as *mut ObjectCell)).header.extra = dict_id;
    }
    let _ = write_own_slot(vm, ptr, desc.slot, Value::EMPTY);
    true
}

#[inline]
fn insert_pic(pic: &mut Pic4, entry: PicEntry) {
    for e in &mut pic.entries {
        if e.shape_id == entry.shape_id || e.shape_id == 0 {
            *e = entry;
            return;
        }
    }
    // 4-entry PIC full: leave first 4 shapes cached (megamorphic falls through cleanly).
}

// ============================================================================
// ElementsKind Arrays
// ============================================================================

pub fn alloc_array(vm: &mut Vm, initial_cap: usize, kind: ElementsKind) -> Result<HeapPtr32, OutOfMemory> {
    let cap = initial_cap.max(4) as u32;
    let storage = match kind {
        ElementsKind::PackedDouble => {
            let p = vm.alloc_gc(double_array_size(cap))?;
            unsafe {
                let raw = vm.heap.ptr_to_raw(p);
                let c = raw as *mut DoubleArrayCell;
                (*c).header = CellHeader::new(CellKind::DoubleArray, 0, 0, cap);
                (*c).len = 0;
                (*c).pad = 0;
            }
            p
        }
        _ => {
            let p = vm.alloc_gc(sv_array_size(cap))?;
            unsafe {
                let raw = vm.heap.ptr_to_raw(p);
                let c = raw as *mut SmallValueArrayCell;
                (*c).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, cap);
                (*c).len = 0;
                (*c).pad = 0;
                let elems = core::slice::from_raw_parts_mut(
                    raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                    cap as usize,
                );
                elems.fill(SmallValue::EMPTY);
            }
            p
        }
    };
    let saved = vm.push_root(Value::from_cell(storage));
    let arr = vm.alloc_gc(core::mem::size_of::<ArrayCell>())?;
    let storage_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    let aproto = vm.roots.intrinsics.array_proto;
    unsafe {
        let cell = vm.heap.ptr_to_raw(arr) as *mut ArrayCell;
        (*cell).header = CellHeader::new(CellKind::Array, 0, kind as u16, 0);
        (*cell).proto = aproto;
        (*cell).storage = storage_live;
        (*cell).props = HeapPtr32::NULL;
        (*cell).shape_id = vm.shapes.root_shape_id();
    }
    Ok(arr)
}

#[inline]
pub fn array_len(vm: &Vm, arr_ptr: HeapPtr32) -> usize {
    let hdr = unsafe { *(vm.heap.ptr_to_raw(arr_ptr) as *const CellHeader) };
    hdr.extra as usize
}

#[inline]
pub fn array_get(vm: &Vm, arr_ptr: HeapPtr32, idx: usize) -> Value {
    let raw = vm.heap.ptr_to_raw(arr_ptr);
    let arr = unsafe { &*(raw as *const ArrayCell) };
    let len = arr.header.extra as usize;
    if idx >= len || arr.storage.is_null() {
        return Value::UNDEFINED;
    }
    let st_raw = vm.heap.ptr_to_raw(arr.storage);
    match arr.header.aux() {
        0 => {
            // ElementsKind::PackedDouble
            let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
            if idx >= da.len as usize {
                return Value::UNDEFINED;
            }
            let d = unsafe {
                *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64).add(idx)
            };
            Value::from_f64(d)
        }
        _ => {
            let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
            if idx >= sva.len as usize {
                return Value::UNDEFINED;
            }
            let sv = unsafe {
                *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                    .add(idx)
            };
            if sv == SmallValue::EMPTY {
                Value::UNDEFINED
            } else {
                vm.unpack_small_value(sv)
            }
        }
    }
}

fn array_transition_double_to_values(
    vm: &mut Vm,
    arr_ptr: HeapPtr32,
    new_kind: ElementsKind,
    min_cap: usize,
) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(arr_ptr));
    let (old_len, old_cap) = unsafe {
        let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        let da = &*(vm.heap.ptr_to_raw(arr.storage) as *const DoubleArrayCell);
        (da.len as usize, da.header.extra as usize)
    };
    let cap = old_cap.max(min_cap).max(4) as u32;
    let new_st = vm.alloc_gc(sv_array_size(cap))?;
    vm.push_root(Value::from_cell(new_st));
    unsafe {
        let dst_raw = vm.heap.ptr_to_raw(new_st);
        let dst = dst_raw as *mut SmallValueArrayCell;
        (*dst).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, cap);
        (*dst).len = old_len as u32;
        (*dst).pad = 0;
        let dst_elems = core::slice::from_raw_parts_mut(
            dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
            cap as usize,
        );
        dst_elems.fill(SmallValue::EMPTY);
    }
    for i in 0..old_len {
        let d = unsafe {
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            let arr = &*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell);
            let src_raw = vm.heap.ptr_to_raw(arr.storage);
            *(src_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64).add(i)
        };
        let sv = vm.pack_small_value(Value::from_f64(d))?;
        let st_live = vm.root_at(saved + 1).as_ptr().unwrap();
        unsafe {
            let dst_raw = vm.heap.ptr_to_raw(st_live);
            *(dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue).add(i) =
                sv;
        }
        vm.heap.write_barrier_sv(st_live, sv);
    }
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    let st_live = vm.root_at(saved + 1).as_ptr().unwrap();
    unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
        arr.header = CellHeader::new(CellKind::Array, 0, new_kind as u16, arr.header.extra);
        arr.storage = st_live;
    }
    vm.heap.write_barrier_ptr(arr_live, st_live);
    vm.pop_roots(saved);
    Ok(())
}

pub fn array_set(vm: &mut Vm, arr_ptr: HeapPtr32, idx: usize, val: Value) -> Result<(), OutOfMemory> {
    let saved = vm.roots.handles.len();
    vm.push_root(Value::from_object(arr_ptr));
    vm.push_root(val);

    let (kind, cur_len) = unsafe {
        let arr = &*(vm.heap.ptr_to_raw(arr_ptr) as *const ArrayCell);
        (arr.header.aux(), arr.header.extra as usize)
    };

    if kind == (ElementsKind::PackedDouble as u16) {
        if val.is_number() && idx <= cur_len {
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            let st_ptr = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage };
            let cap = unsafe { (*(vm.heap.ptr_to_raw(st_ptr) as *const DoubleArrayCell)).header.extra as usize };
            if idx >= cap {
                let new_cap = (idx + 1).next_power_of_two().max(4) as u32;
                let new_st = vm.alloc_gc(double_array_size(new_cap))?;
                let arr_live = vm.root_at(saved).as_ptr().unwrap();
                unsafe {
                    let old_st = (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage;
                    let src_raw = vm.heap.ptr_to_raw(old_st);
                    let old_len = (*(src_raw as *const DoubleArrayCell)).len as usize;
                    let dst_raw = vm.heap.ptr_to_raw(new_st);
                    let dst = dst_raw as *mut DoubleArrayCell;
                    (*dst).header = CellHeader::new(CellKind::DoubleArray, 0, 0, new_cap);
                    (*dst).len = old_len as u32;
                    (*dst).pad = 0;
                    core::ptr::copy_nonoverlapping(
                        src_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64,
                        dst_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *mut f64,
                        old_len,
                    );
                    (*(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell)).storage = new_st;
                }
                vm.heap.write_barrier_ptr(arr_live, new_st);
            }
            let arr_live = vm.root_at(saved).as_ptr().unwrap();
            unsafe {
                let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
                let st_raw = vm.heap.ptr_to_raw(arr.storage);
                let da = &mut *(st_raw as *mut DoubleArrayCell);
                *(st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *mut f64).add(idx) =
                    val.as_f64_unchecked();
                if idx >= da.len as usize {
                    da.len = (idx + 1) as u32;
                }
                if idx >= arr.header.extra as usize {
                    arr.header.extra = (idx + 1) as u32;
                }
            }
            vm.pop_roots(saved);
            return Ok(());
        } else {
            let new_kind = if idx > cur_len {
                ElementsKind::HoleyValues
            } else {
                ElementsKind::PackedValues
            };
            array_transition_double_to_values(vm, arr_ptr, new_kind, idx + 1)?;
        }
    }

    // SmallValueArray path
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    let st_ptr = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage };
    let cap = unsafe { (*(vm.heap.ptr_to_raw(st_ptr) as *const SmallValueArrayCell)).header.extra as usize };
    if idx >= cap {
        let new_cap = (idx + 1).next_power_of_two().max(4) as u32;
        let new_st = vm.alloc_gc(sv_array_size(new_cap))?;
        let arr_live = vm.root_at(saved).as_ptr().unwrap();
        unsafe {
            let old_st = (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage;
            let src_raw = vm.heap.ptr_to_raw(old_st);
            let old_len = (*(src_raw as *const SmallValueArrayCell)).len as usize;
            let dst_raw = vm.heap.ptr_to_raw(new_st);
            let dst = dst_raw as *mut SmallValueArrayCell;
            (*dst).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, new_cap);
            (*dst).len = old_len as u32;
            (*dst).pad = 0;
            let dst_elems = core::slice::from_raw_parts_mut(
                dst_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                new_cap as usize,
            );
            dst_elems.fill(SmallValue::EMPTY);
            core::ptr::copy_nonoverlapping(
                src_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                dst_elems.as_mut_ptr(),
                old_len,
            );
            (*(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell)).storage = new_st;
        }
        vm.heap.write_barrier_ptr(arr_live, new_st);
        if !vm.heap.is_nursery(new_st) {
            vm.heap.remember_container(new_st);
        }
    }

    let val_live = vm.root_at(saved + 1);
    let sv = vm.pack_small_value(val_live)?;
    let arr_live = vm.root_at(saved).as_ptr().unwrap();
    let st_ptr = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ArrayCell)).storage };
    unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell);
        let st_raw = vm.heap.ptr_to_raw(st_ptr);
        let sva = &mut *(st_raw as *mut SmallValueArrayCell);
        *(st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue).add(idx) = sv;
        if idx >= sva.len as usize {
            sva.len = (idx + 1) as u32;
        }
        if idx >= arr.header.extra as usize {
            if idx > arr.header.extra as usize {
                arr.header = CellHeader::new(
                    CellKind::Array,
                    0,
                    ElementsKind::HoleyValues as u16,
                    (idx + 1) as u32,
                );
            } else {
                arr.header.extra = (idx + 1) as u32;
            }
        }
    }
    vm.heap.write_barrier_sv(st_ptr, sv);
    vm.pop_roots(saved);
    Ok(())
}

pub fn array_push(vm: &mut Vm, arr_ptr: HeapPtr32, val: Value) -> Result<usize, OutOfMemory> {
    let idx = array_len(vm, arr_ptr);
    array_set(vm, arr_ptr, idx, val)?;
    Ok(idx + 1)
}

pub fn array_pop(vm: &mut Vm, arr_ptr: HeapPtr32) -> Value {
    let len = array_len(vm, arr_ptr);
    if len == 0 {
        return Value::UNDEFINED;
    }
    let val = array_get(vm, arr_ptr, len - 1);
    array_set_length(vm, arr_ptr, (len - 1) as u32);
    val
}

pub fn array_set_length(vm: &mut Vm, arr_ptr: HeapPtr32, new_len: u32) {
    unsafe {
        let arr = &mut *(vm.heap.ptr_to_raw(arr_ptr) as *mut ArrayCell);
        arr.header.extra = new_len;
        if !arr.storage.is_null() {
            let st_raw = vm.heap.ptr_to_raw(arr.storage);
            if arr.header.aux() == (ElementsKind::PackedDouble as u16) {
                let da = &mut *(st_raw as *mut DoubleArrayCell);
                if da.len > new_len {
                    da.len = new_len;
                }
            } else {
                let sva = &mut *(st_raw as *mut SmallValueArrayCell);
                let cap = sva.header.extra;
                if sva.len > new_len {
                    let elems = core::slice::from_raw_parts_mut(
                        st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                        cap as usize,
                    );
                    for s in &mut elems[new_len as usize..sva.len as usize] {
                        *s = SmallValue::EMPTY;
                    }
                    sva.len = new_len;
                } else if new_len > sva.len {
                    // Expose pre-filled SmallValue::EMPTY slots up to cap so GC scans writes!
                    sva.len = new_len.min(cap);
                }
            }
        }
    }
}

// ============================================================================
// ArrayBuffer & TypedArray
// ============================================================================

pub fn alloc_array_buffer(vm: &mut Vm, byte_len: usize) -> Result<HeapPtr32, OutOfMemory> {
    let data = vec![0u8; byte_len].into_boxed_slice();
    vm.sync_heap_from_state();
    let prev_gcs = vm.heap.minor_gcs + vm.heap.major_gcs;
    let (ext_id, data_ptr) = vm.heap.alloc_external_gc(data, &mut vm.roots)?;
    if vm.heap.minor_gcs + vm.heap.major_gcs != prev_gcs {
        vm.shapes.bump_proto_epoch();
    }
    vm.sync_state_from_heap();
    let ptr = vm.alloc_gc(core::mem::size_of::<ArrayBufferCell>())?;
    unsafe {
        let ab = vm.heap.ptr_to_raw(ptr) as *mut ArrayBufferCell;
        (*ab).header = CellHeader::new(CellKind::ArrayBuffer, FLAG_EXTERNAL, 0, byte_len as u32);
        (*ab).ext_id = ext_id;
        (*ab).pad = 0;
        (*ab).data_ptr = data_ptr;
    }
    Ok(ptr)
}

pub fn alloc_typed_array(
    vm: &mut Vm,
    kind: TypedArrayKind,
    elem_len: usize,
) -> Result<HeapPtr32, OutOfMemory> {
    let elem_size = match kind {
        TypedArrayKind::Uint8 | TypedArrayKind::Int8 | TypedArrayKind::Uint8Clamped => 1,
        TypedArrayKind::Int16 | TypedArrayKind::Uint16 => 2,
        TypedArrayKind::Int32 | TypedArrayKind::Uint32 | TypedArrayKind::Float32 => 4,
        TypedArrayKind::Float64 => 8,
    };
    let byte_len = elem_len.checked_mul(elem_size).ok_or(OutOfMemory)?;
    let ab = alloc_array_buffer(vm, byte_len)?;
    let saved = vm.push_root(Value::from_object(ab));
    let ta = vm.alloc_gc(core::mem::size_of::<TypedArrayCell>())?;
    let ab_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    let data_ptr = unsafe { (*(vm.heap.ptr_to_raw(ab_live) as *const ArrayBufferCell)).data_ptr };
    let proto = match kind {
        TypedArrayKind::Int32 => vm.roots.intrinsics.int32_array_proto,
        TypedArrayKind::Float64 => vm.roots.intrinsics.float64_array_proto,
        _ => vm.roots.intrinsics.uint8_array_proto,
    };
    unsafe {
        let cell = vm.heap.ptr_to_raw(ta) as *mut TypedArrayCell;
        (*cell).header = CellHeader::new(CellKind::TypedArray, 0, kind as u16, elem_len as u32);
        (*cell).buffer = ab_live;
        (*cell).byte_offset = 0;
        (*cell).byte_len = byte_len as u32;
        (*cell).proto = proto;
        (*cell).data_ptr = data_ptr;
    }
    Ok(ta)
}

#[inline]
pub fn typed_array_get(vm: &Vm, ta_ptr: HeapPtr32, idx: usize) -> Value {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if idx >= ta.header.extra as usize {
        return Value::UNDEFINED;
    }
    unsafe {
        match ta.header.aux() {
            0 => Value::from_f64(*ta.data_ptr.add(idx) as f64),
            1 => Value::from_f64(*(ta.data_ptr.add(idx) as *const i8) as f64),
            2 => Value::from_f64(*ta.data_ptr.add(idx) as f64),
            3 => Value::from_f64(*(ta.data_ptr as *const i16).add(idx) as f64),
            4 => Value::from_f64(*(ta.data_ptr as *const u16).add(idx) as f64),
            5 => Value::from_f64(*(ta.data_ptr as *const i32).add(idx) as f64),
            6 => Value::from_f64(*(ta.data_ptr as *const u32).add(idx) as f64),
            7 => Value::from_f64(*(ta.data_ptr as *const f32).add(idx) as f64),
            8 => Value::from_f64(*(ta.data_ptr as *const f64).add(idx)),
            _ => Value::UNDEFINED,
        }
    }
}

#[inline]
pub fn typed_array_set(vm: &Vm, ta_ptr: HeapPtr32, idx: usize, val: Value) {
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell) };
    if idx >= ta.header.extra as usize {
        return;
    }
    let n = value_to_number(vm, val);
    unsafe {
        match ta.header.aux() {
            0 => *ta.data_ptr.add(idx) = to_int32(n) as u8,
            1 => *(ta.data_ptr.add(idx) as *mut i8) = to_int32(n) as i8,
            2 => *ta.data_ptr.add(idx) = n.clamp(0.0, 255.0).round() as u8,
            3 => *(ta.data_ptr as *mut i16).add(idx) = to_int32(n) as i16,
            4 => *(ta.data_ptr as *mut u16).add(idx) = to_int32(n) as u16,
            5 => *(ta.data_ptr as *mut i32).add(idx) = to_int32(n),
            6 => *(ta.data_ptr as *mut u32).add(idx) = to_int32(n) as u32,
            7 => *(ta.data_ptr as *mut f32).add(idx) = n as f32,
            8 => *(ta.data_ptr as *mut f64).add(idx) = n,
            _ => {}
        }
    }
}

// ============================================================================
// JS Coercions & Equality
// ============================================================================

#[inline]
pub fn to_int32(n: f64) -> i32 {
    if !n.is_finite() || n == 0.0 {
        return 0;
    }
    let t = n.trunc();
    let m = t.rem_euclid(4_294_967_296.0);
    (m as u32) as i32
}

#[inline]
pub fn value_to_number(vm: &Vm, v: Value) -> f64 {
    if let Some(n) = v.as_f64() {
        return n;
    }
    if v.is_undefined() {
        return f64::NAN;
    }
    if v.is_null() {
        return 0.0;
    }
    if let Some(b) = v.as_bool() {
        return if b { 1.0 } else { 0.0 };
    }
    if v.is_string() {
        let s = unsafe { heap_string_to_rust(vm.heap.cage_base(), v.as_ptr().unwrap()) };
        return js_str_to_f64(&s);
    }
    f64::NAN
}

#[inline]
pub fn js_strict_eq(vm: &Vm, a: Value, b: Value) -> bool {
    if a.is_number() && b.is_number() {
        return a.as_f64_unchecked() == b.as_f64_unchecked();
    }
    if a.raw() == b.raw() {
        return true;
    }
    if a.is_string() && b.is_string() {
        return unsafe { heap_strings_equal(vm.heap.cage_base(), a.as_ptr().unwrap(), b.as_ptr().unwrap()) };
    }
    if a.is_bigint() && b.is_bigint() {
        return crate::bigint::bigint_eq(vm, a.as_ptr().unwrap(), b.as_ptr().unwrap());
    }
    false
}

pub fn js_abstract_eq(vm: &Vm, a: Value, b: Value) -> bool {
    if (a.is_null() && b.is_undefined()) || (a.is_undefined() && b.is_null()) {
        return true;
    }
    if a.is_number() && b.is_number() {
        return a.as_f64_unchecked() == b.as_f64_unchecked();
    }
    if a.is_string() && b.is_string() {
        return unsafe { heap_strings_equal(vm.heap.cage_base(), a.as_ptr().unwrap(), b.as_ptr().unwrap()) };
    }
    if a.is_bigint() && b.is_bigint() {
        return crate::bigint::bigint_eq(vm, a.as_ptr().unwrap(), b.as_ptr().unwrap());
    }
    if a.is_bigint() && b.is_number() {
        let n = b.as_f64_unchecked();
        return n.is_finite() && n.fract() == 0.0 && crate::bigint::read_bigint(vm, a.as_ptr().unwrap()).to_f64() == n;
    }
    if a.is_number() && b.is_bigint() {
        let n = a.as_f64_unchecked();
        return n.is_finite() && n.fract() == 0.0 && crate::bigint::read_bigint(vm, b.as_ptr().unwrap()).to_f64() == n;
    }
    if a.raw() == b.raw() {
        return true;
    }
    if a.is_bool() {
        let an = if a.as_bool().unwrap() { 1.0 } else { 0.0 };
        return js_abstract_eq(vm, Value::from_f64(an), b);
    }
    if b.is_bool() {
        let bn = if b.as_bool().unwrap() { 1.0 } else { 0.0 };
        return js_abstract_eq(vm, a, Value::from_f64(bn));
    }
    if a.is_number() && b.is_string() {
        return a.as_f64_unchecked() == value_to_number(vm, b);
    }
    if a.is_string() && b.is_number() {
        return value_to_number(vm, a) == b.as_f64_unchecked();
    }
    false
}

/// Convert any `Value` to an array index if it is a canonical `0..u32::MAX` integer or numeric string.
#[inline]
pub fn value_to_array_index(vm: &Vm, key: Value) -> Option<usize> {
    if let Some(n) = key.as_f64() {
        if n >= 0.0 && n < (u32::MAX as f64) {
            let u = n as u32;
            if (u as f64) == n {
                return Some(u as usize);
            }
        }
        return None;
    }
    if key.is_string() {
        let (raw, is_tb, _, _) = unsafe { crate::string::string_parts(vm.heap.cage_base(), key.as_ptr().unwrap()) };
        if !is_tb && !raw.is_empty() && raw.len() <= 10 && raw[0].is_ascii_digit() {
            if raw.len() > 1 && raw[0] == b'0' {
                return None;
            }
            if let Ok(s) = core::str::from_utf8(raw)
                && let Ok(u) = s.parse::<u32>()
                && u < u32::MAX
            {
                return Some(u as usize);
            }
        }
    }
    None
}
