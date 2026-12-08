//! Heap object, array (`ElementsKind`), typed-array, and property-access operations
//! with 4-entry PIC population and capability-safe `immutable_prototype` / `frozen` enforcement.
//!
//! @ref LLP 0001#33-object-model-hidden-classes-and-inline-caches — PICs and ElementsKind arrays
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — override-safe immutable_prototype

use crate::abi::{
    PIC_ABSENT, PIC_ADD_INLINE, PIC_OWN_INLINE, PIC_OWN_OVERFLOW, PIC_PROTO_INLINE,
    PIC_PROTO_OVERFLOW, Pic4, PicEntry,
};
use crate::shape::{
    PROP_ACCESSOR, PROP_CONFIGURABLE, PROP_DEFAULT, PROP_WRITABLE,
};
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, ClosureCell, NativeFnCell,
    ObjectCell, OutOfMemory, SmallValueArrayCell, object_size, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

pub use crate::array::{
    alloc_array, array_delete, array_get, array_has, array_len, array_pop, array_push, array_set,
    array_set_length,
};
pub use crate::descriptor::{freeze_object, is_object_frozen, is_object_sealed, seal_object};
pub use crate::typed_array::{
    alloc_array_buffer, alloc_typed_array, typed_array_get, typed_array_set,
};

/// Mutable slice over an `ObjectCell`'s inline `SmallValue` slots.
///
/// # Safety
/// `ptr` must point to a valid `ObjectCell` inside `cage_base` with no overlapping aliases.
#[inline(always)]
pub unsafe fn object_inline_slots_mut<'a>(
    cage_base: *mut u8,
    ptr: HeapPtr32,
) -> &'a mut [SmallValue] {
    let raw = unsafe { cage_base.add(ptr.raw() as usize) };
    let hdr = unsafe { *(raw as *const CellHeader) };
    let cap = hdr.aux() as usize;
    unsafe {
        core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue,
            cap,
        )
    }
}

/// Return the root `shape_id` uniquely associated with `proto`.
/// Shape 1 is reserved exclusively for objects whose prototype is `Object.prototype`.
pub fn root_shape_for_proto(vm: &mut Vm, proto: HeapPtr32) -> u32 {
    let obj_proto = vm.roots.intrinsics.object_proto;
    if !proto.is_null() && proto == obj_proto {
        return vm.shapes.root_shape_id();
    }
    if proto.is_null() {
        if vm.null_proto_root_shape == 0 {
            vm.null_proto_root_shape = vm.shapes.new_root_shape();
        }
        return vm.null_proto_root_shape;
    }
    for &(p, sh) in &vm.roots.proto_root_shapes {
        if p == proto {
            return sh;
        }
    }
    let sh = vm.shapes.new_root_shape();
    if vm.roots.proto_root_shapes.len() < 256 {
        vm.roots.proto_root_shapes.push((proto, sh));
    }
    sh
}

/// Mark every mutable object along `proto`'s prototype chain with `SHAPE_FLAG_IS_PROTO`
/// (and non-`ObjectCell` cells with `FLAG_CELL_IS_PROTO`) so future structural mutations
/// invalidate proto PICs without spurious `proto_epoch` bumps on ordinary cells.
pub fn mark_as_prototype_chain(vm: &mut Vm, cur: HeapPtr32) {
    crate::fast_paths::mark_as_prototype_chain_impl(vm, cur);
}

/// Allocate an empty `ObjectCell` with given prototype and inline slot capacity.
///
/// @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — RootScope in object allocation
pub fn alloc_object_with_proto(
    vm: &mut Vm,
    proto: HeapPtr32,
    inline_cap: u16,
) -> Result<HeapPtr32, OutOfMemory> {
    let mut scope = vm.root_scope();
    let h_proto = (!proto.is_null()).then(|| scope.root(Value::from_object(proto)));
    let sz = object_size(inline_cap);
    let ptr = scope.vm().alloc_gc(sz)?;
    let proto_live = h_proto.map_or(HeapPtr32::NULL, |h| scope.get_ptr(h));
    let vm = scope.vm();

    let root_shape = root_shape_for_proto(vm, proto_live);
    if !proto_live.is_null() && proto_live != vm.roots.intrinsics.object_proto {
        mark_as_prototype_chain(vm, proto_live);
    }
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

pub use crate::pic_cache::{alloc_native_fn, freeze_intrinsic};

/// Read an own slot by slot index (handles inline and overflow storage).
#[inline]
pub fn read_own_slot(vm: &Vm, obj_ptr: HeapPtr32, slot: u32) -> Value {
    let base = vm.heap.cage_base();
    let raw = unsafe { base.add(obj_ptr.raw() as usize) };
    let obj = unsafe { &*(raw as *const ObjectCell) };
    let inline_cap = obj.header.aux() as u32;
    let sv = if slot < inline_cap {
        unsafe { *(raw.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue).add(slot as usize) }
    } else {
        if obj.overflow.is_null() {
            return Value::UNDEFINED;
        }
        let ov_idx = (slot - inline_cap) as usize;
        let ov_raw = unsafe { base.add(obj.overflow.raw() as usize) };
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
    slot: u32,
    val: Value,
) -> Result<(), OutOfMemory> {
    let mut scope = vm.root_scope();
    let h_obj = scope.root(Value::from_object(obj_ptr));
    let h_val = scope.root(val);

    let sv = scope.vm().pack_small_value(val)?;
    let obj_live = scope.get_ptr(h_obj);
    let inline_cap = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(obj_live) as *const ObjectCell)).header.aux() } as u32;

    if slot < inline_cap {
        let vm = scope.vm();
        unsafe {
            let slots = object_inline_slots_mut(vm.heap.cage_base(), obj_live);
            slots[slot as usize] = sv;
        }
        vm.heap.write_barrier_sv(obj_live, sv);
        return Ok(());
    }

    let ov_idx = (slot - inline_cap) as usize;
    if ov_idx >= (1 << 26) {
        return Err(OutOfMemory);
    }
    let cur_ov = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(obj_live) as *const ObjectCell)).overflow };
    let cur_cap = if cur_ov.is_null() {
        0
    } else {
        unsafe { (*(scope.vm_ref().heap.ptr_to_raw(cur_ov) as *const SmallValueArrayCell)).header.extra as usize }
    };

    if ov_idx >= cur_cap {
        let new_cap = (ov_idx + 1).next_power_of_two().max(4) as u32;
        let new_ov = scope.vm().alloc_gc(sv_array_size(new_cap))?;
        let obj_live = scope.get_ptr(h_obj);
        let vm = scope.vm();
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

    let val_live = scope.get(h_val);
    let sv_live = scope.vm().pack_small_value(val_live)?;
    let obj_live = scope.get_ptr(h_obj);
    let vm = scope.vm();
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
        Some(CellKind::Array) => unsafe { (*(vm.heap.ptr_to_raw(fn_ptr) as *const ArrayCell)).props },
        Some(CellKind::TypedArray) => unsafe { (*(vm.heap.ptr_to_raw(fn_ptr) as *const ibex_heap::TypedArrayCell)).props },
        Some(CellKind::ArrayBuffer) => unsafe { (*(vm.heap.ptr_to_raw(fn_ptr) as *const ibex_heap::ArrayBufferCell)).props },
        Some(CellKind::Promise) => unsafe { (*(vm.heap.ptr_to_raw(fn_ptr) as *const ibex_heap::PromiseCell)).props },
        Some(CellKind::RegExp) => unsafe { (*(vm.heap.ptr_to_raw(fn_ptr) as *const ibex_heap::RegExpCell)).props },
        Some(CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet) => unsafe {
            (*(vm.heap.ptr_to_raw(fn_ptr) as *const ibex_heap::CollectionCell)).props
        },
        Some(CellKind::WeakRef) => unsafe {
            (*(vm.heap.ptr_to_raw(fn_ptr) as *const ibex_heap::WeakRefCell)).props
        },
        _ => return Ok(HeapPtr32::NULL),
    };
    if !existing.is_null() {
        return Ok(existing);
    }
    if hdr.is_frozen_cell() {
        return Ok(HeapPtr32::NULL);
    }
    let mut scope = vm.root_scope();
    let h_fn = scope.root(Value::from_object(fn_ptr));
    let props = alloc_object_with_proto(scope.vm(), HeapPtr32::NULL, 4)?;
    let h_props = scope.root(Value::from_object(props));
    let fn_live = scope.get_ptr(h_fn);
    let props_live = scope.get_ptr(h_props);
    let vm = scope.vm();
    unsafe {
        let raw = vm.heap.ptr_to_raw(fn_live);
        match hdr.kind() {
            Some(CellKind::NativeFn) => (*(raw as *mut NativeFnCell)).props = props_live,
            Some(CellKind::Closure) => (*(raw as *mut ClosureCell)).props = props_live,
            Some(CellKind::Array) => (*(raw as *mut ArrayCell)).props = props_live,
            Some(CellKind::TypedArray) => (*(raw as *mut ibex_heap::TypedArrayCell)).props = props_live,
            Some(CellKind::ArrayBuffer) => (*(raw as *mut ibex_heap::ArrayBufferCell)).props = props_live,
            Some(CellKind::Promise) => (*(raw as *mut ibex_heap::PromiseCell)).props = props_live,
            Some(CellKind::RegExp) => (*(raw as *mut ibex_heap::RegExpCell)).props = props_live,
            Some(CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet) => {
                (*(raw as *mut ibex_heap::CollectionCell)).props = props_live
            }
            Some(CellKind::WeakRef) => (*(raw as *mut ibex_heap::WeakRefCell)).props = props_live,
            _ => {}
        }
    }
    vm.heap.write_barrier_ptr(fn_live, props_live);
    if (hdr.meta & ibex_heap::FLAG_CELL_IS_PROTO) != 0 {
        crate::fast_paths::mark_as_prototype_chain_impl(scope.vm(), props_live);
    }
    if let Some(kind @ (CellKind::Closure | CellKind::NativeFn)) = hdr.kind() {
        let wk_len = scope.vm_ref().wk.length;
        let wk_name = scope.vm_ref().wk.name;
        for atom in [wk_len, wk_name] {
            let f_p = scope.get_ptr(h_fn);
            if let Some(v) = crate::descriptor::fn_implicit_prop(scope.vm(), f_p, kind, atom) {
                let p_p = scope.get_ptr(h_props);
                put_own_prop_with_attrs(scope.vm(), p_p, atom, v, crate::shape::PROP_CONFIGURABLE)?;
            }
        }
    }
    Ok(scope.get_ptr(h_props))
}

/// Unchecked own-property define/set used during intrinsic bootstrap.
pub fn put_own_prop_unchecked(
    vm: &mut Vm,
    target: HeapPtr32,
    atom: u32,
    val: Value,
) -> Result<(), OutOfMemory> {
    put_own_prop_with_attrs(vm, target, atom, val, PROP_DEFAULT)
}

/// Unchecked own-property define/set with explicit property attributes.
///
/// @ref LLP 0021.005#3-settled-design-option-4a — propagate HAS_ACCESSOR / HAS_NON_CONFIG / FLAG_OBJ_NON_CONFIG on all paths
pub fn put_own_prop_with_attrs(
    vm: &mut Vm,
    target: HeapPtr32,
    atom: u32,
    val: Value,
    attrs: u8,
) -> Result<(), OutOfMemory> {
    vm.sync_atom_aux_bytes()?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(target) as *const CellHeader) };
    let obj_ptr = match hdr.kind() {
        Some(CellKind::Object) => target,
        Some(CellKind::NativeFn | CellKind::Closure | CellKind::Array) => {
            let mut scope = vm.root_scope();
            let h_val = scope.root(val);
            let p = ensure_aux_props(scope.vm(), target)?;
            if p.is_null() {
                return Ok(());
            }
            let v_live = scope.get(h_val);
            return put_own_prop_with_attrs(scope.vm(), p, atom, v_live, attrs);
        }
        _ => return Ok(()),
    };
    let shape_id = unsafe { (*(vm.heap.ptr_to_raw(obj_ptr) as *const ObjectCell)).header.extra };
    let is_proto = vm.shapes.is_proto(shape_id);
    let mut extra_flags = 0u16;
    if (attrs & crate::shape::PROP_ACCESSOR) != 0 {
        extra_flags |= crate::shape::SHAPE_FLAG_HAS_ACCESSOR;
    }
    if (attrs & crate::shape::PROP_CONFIGURABLE) == 0 {
        extra_flags |= crate::shape::SHAPE_FLAG_HAS_NON_CONFIG;
    }
    if let Some(desc) = vm.shapes.lookup(shape_id, atom) {
        let was_dict = vm.shapes.is_dict(shape_id);
        let mut scope = vm.root_scope();
        let h_obj = scope.root(Value::from_object(obj_ptr));
        if desc.attrs != attrs {
            let new_shape = scope.vm().shapes.derive_with_updated_attr(shape_id, atom, attrs, extra_flags);
            let obj_live = scope.get_ptr(h_obj);
            unsafe {
                let cell = scope.vm_ref().heap.ptr_to_raw(obj_live) as *mut ObjectCell;
                (*cell).header.extra = new_shape;
                if (attrs & crate::shape::PROP_CONFIGURABLE) == 0 {
                    (*cell).header.meta |= ibex_heap::FLAG_OBJ_NON_CONFIG;
                }
            }
        }
        let obj_live = scope.get_ptr(h_obj);
        write_own_slot(scope.vm(), obj_live, desc.slot, val)?;
        let vm = scope.vm();
        if is_proto && desc.attrs != attrs { vm.shapes.bump_proto_epoch(); vm.sync_epoch_and_caches(); }
        else if was_dict && desc.attrs != attrs { vm.sync_epoch_and_caches(); }
        return Ok(());
    }
    if vm.shapes.is_dict(shape_id) {
        let slot = vm.shapes.get(shape_id).prop_count;
        let next_count = slot.checked_add(1).ok_or(OutOfMemory)?;
        let mut scope = vm.root_scope();
        let h_obj = scope.root(Value::from_object(obj_ptr));
        write_own_slot(scope.vm(), obj_ptr, slot, val)?;
        let obj_live = scope.get_ptr(h_obj);
        let vm = scope.vm();
        vm.shapes.dict_insert_prop(
            shape_id,
            atom,
            crate::shape::PropDesc { slot, attrs },
            next_count,
            extra_flags,
        );
        if (attrs & crate::shape::PROP_CONFIGURABLE) == 0 {
            unsafe {
                (*(vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell)).header.meta |= ibex_heap::FLAG_OBJ_NON_CONFIG;
            }
        }
        crate::fast_paths_w18::invalidate_dict_by_val_absent(vm, shape_id, atom);
        if is_proto { vm.shapes.bump_proto_epoch(); vm.sync_epoch_and_caches(); }
        vm.note_dict_shape_growth_no_gc();
        return Ok(());
    }
    if let Some((new_shape, slot)) = vm.shapes.transition_add(shape_id, atom, attrs) {
        let mut scope = vm.root_scope();
        let h_obj = scope.root(Value::from_object(obj_ptr));
        write_own_slot(scope.vm(), obj_ptr, slot, val)?;
        let obj_live = scope.get_ptr(h_obj);
        let vm = scope.vm();
        unsafe {
            let cell = vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell;
            (*cell).header.extra = new_shape;
            if (attrs & crate::shape::PROP_CONFIGURABLE) == 0 {
                (*cell).header.meta |= ibex_heap::FLAG_OBJ_NON_CONFIG;
            }
        }
        if is_proto { vm.shapes.bump_proto_epoch(); vm.sync_epoch_and_caches(); }
        Ok(())
    } else {
        let keys = vm.shapes.own_keys_in_order(shape_id);
        let flags = vm.shapes.get(shape_id).flags | extra_flags;
        let next_slot = keys
            .iter()
            .map(|(_, d)| d.slot.saturating_add(1))
            .max()
            .unwrap_or(0);
        let mut scope = vm.root_scope();
        let h_obj = scope.root(Value::from_object(obj_ptr));
        write_own_slot(scope.vm(), obj_ptr, next_slot, val)?;
        let obj_live = scope.get_ptr(h_obj);
        let vm = scope.vm();
        let dict_id = vm.shapes.new_dict_shape(flags);
        vm.shapes.populate_dict_shape(dict_id, keys, None);
        vm.shapes.dict_insert_prop(
            dict_id,
            atom,
            crate::shape::PropDesc { slot: next_slot, attrs },
            next_slot + 1,
            0,
        );
        unsafe {
            let cell = vm.heap.ptr_to_raw(obj_live) as *mut ObjectCell;
            (*cell).header.extra = dict_id;
            (*cell).header.meta |= ibex_heap::FLAG_OBJ_NON_CONFIG;
        }
        if is_proto { vm.shapes.bump_proto_epoch(); vm.sync_epoch_and_caches(); }
        vm.note_dict_shape_growth_no_gc();
        Ok(())
    }
}

/// Resolve the prototype `HeapPtr32` of any JS `Value` (primitives box to their intrinsic prototypes).
pub use crate::es2024_ops::prototype_of;

/// Set prototype of an object (`Object.setPrototypeOf`), rejecting cycles and respecting
/// `immutable_prototype` / `frozen` / non-extensible invariants.
pub fn set_prototype_of(vm: &mut Vm, obj_ptr: HeapPtr32, new_proto: HeapPtr32) -> Result<(), Value> {
    let cur_proto = prototype_of(vm, Value::from_object(obj_ptr));
    if cur_proto == new_proto {
        return Ok(());
    }
    if obj_ptr == vm.roots.intrinsics.object_proto {
        return Err(vm.make_type_error("Cannot set prototype of immutable Object.prototype"));
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(obj_ptr) as *const CellHeader) };
    if hdr.is_frozen_cell() || hdr.has_immutable_proto() {
        return Err(vm.make_type_error("Cannot set prototype of frozen or immutable object"));
    }
    if !crate::descriptor::is_object_extensible(vm, obj_ptr) {
        return Err(vm.make_type_error("Cannot set prototype of non-extensible or immutable object"));
    }
    // Reject direct and indirect prototype cycles!
    let mut walk = new_proto;
    while !walk.is_null() {
        if walk == obj_ptr {
            return Err(vm.make_type_error("Cyclic __proto__ value"));
        }
        walk = prototype_of(vm, Value::from_object(walk));
    }
    match hdr.kind() {
        Some(CellKind::Object) => {
            let old_shape = hdr.extra;
            let old_proto = unsafe { (*(vm.heap.ptr_to_raw(obj_ptr) as *const ObjectCell)).proto };
            unsafe {
                (*(vm.heap.ptr_to_raw(obj_ptr) as *mut ObjectCell)).proto = new_proto;
            }
            vm.heap.write_barrier_ptr(obj_ptr, new_proto);
            if !new_proto.is_null() {
                mark_as_prototype_chain(vm, new_proto);
            }
            let new_root = root_shape_for_proto(vm, new_proto);
            let new_shape = vm.shapes.reroot_shape(old_shape, new_root);
            unsafe {
                (*(vm.heap.ptr_to_raw(obj_ptr) as *mut ObjectCell)).header.extra = new_shape;
            }
            if vm.shapes.is_proto(old_shape) || (old_proto != new_proto && new_shape == old_shape) {
                vm.shapes.bump_proto_epoch();
                vm.sync_epoch_and_caches();
            }
        }
        Some(
            CellKind::Closure
            | CellKind::Array
            | CellKind::NativeFn
            | CellKind::TypedArray
            | CellKind::ArrayBuffer
            | CellKind::RegExp
            | CellKind::Promise
            | CellKind::Map
            | CellKind::Set
            | CellKind::WeakMap
            | CellKind::WeakSet
            | CellKind::WeakRef,
        ) => {
            unsafe {
                let raw = vm.heap.ptr_to_raw(obj_ptr);
                match hdr.kind() {
                    Some(CellKind::Closure) => (*(raw as *mut ClosureCell)).proto = new_proto,
                    Some(CellKind::Array) => (*(raw as *mut ArrayCell)).proto = new_proto,
                    Some(CellKind::NativeFn) => (*(raw as *mut NativeFnCell)).proto = new_proto,
                    Some(CellKind::TypedArray) => {
                        let ta = &mut *(raw as *mut ibex_heap::TypedArrayCell);
                        ta.proto = new_proto;
                        ta.header.meta |= ibex_heap::FLAG_TA_CUSTOM_PROTO;
                    }
                    Some(CellKind::ArrayBuffer) => (*(raw as *mut ibex_heap::ArrayBufferCell)).proto = new_proto,
                    Some(CellKind::RegExp) => (*(raw as *mut ibex_heap::RegExpCell)).proto = new_proto,
                    Some(CellKind::Promise) => (*(raw as *mut ibex_heap::PromiseCell)).proto = new_proto,
                    Some(CellKind::WeakRef) => (*(raw as *mut ibex_heap::WeakRefCell)).proto = new_proto,
                    _ => (*(raw as *mut ibex_heap::CollectionCell)).proto = new_proto,
                }
            }
            vm.heap.write_barrier_ptr(obj_ptr, new_proto);
            if !new_proto.is_null() { mark_as_prototype_chain(vm, new_proto); }
            // @ref LLP 0007.017#21-flag_cell_is_proto--zero-spurious-proto_epoch-bumps-cellrs-objectrs-shapers — skip proto_epoch flush on non-proto cells
            if hdr.kind() == Some(CellKind::ArrayBuffer)
                || (hdr.meta & ibex_heap::FLAG_CELL_IS_PROTO) != 0
            {
                vm.shapes.bump_proto_epoch();
                vm.sync_epoch_and_caches();
            }
        }
        _ => {}
    }
    Ok(())
}

/// Lookup property `atom` on `receiver`, propagating any getter/Proxy exception cleanly.
pub fn get_prop_result(
    vm: &mut Vm,
    receiver: Value,
    atom: u32,
    pic: Option<&mut Pic4>,
) -> Result<Value, Value> {
    if receiver.is_string() {
        if atom == vm.wk.length {
            let hdr = unsafe { *(vm.heap.ptr_to_raw(receiver.as_ptr().unwrap()) as *const CellHeader) };
            return Ok(Value::from_f64(hdr.extra as f64));
        }
        let sp = vm.roots.intrinsics.string_proto;
        return lookup_proto_chain(vm, receiver, sp, atom, pic, crate::abi::SYNTH_SHAPE_STRING);
    }
    if receiver.is_number() {
        return lookup_proto_chain(vm, receiver, vm.roots.intrinsics.number_proto, atom, pic, crate::abi::SYNTH_SHAPE_NUMBER);
    }
    if receiver.is_bool() {
        return lookup_proto_chain(vm, receiver, vm.roots.intrinsics.boolean_proto, atom, pic, crate::abi::SYNTH_SHAPE_BOOLEAN);
    }
    if receiver.is_bigint() {
        return lookup_proto_chain(vm, receiver, vm.roots.intrinsics.bigint_proto, atom, None, 0);
    }
    if let Some(sym) = receiver.as_symbol() {
        if vm.roots.atoms.get_str(atom) == "description" {
            return Ok(match vm.symbols.description(sym).map(|s| s.to_string()) {
                Some(d) => vm.alloc_str(&d).map(Value::from_string).unwrap_or(Value::UNDEFINED),
                None => Value::UNDEFINED,
            });
        }
        return lookup_proto_chain(vm, receiver, vm.roots.intrinsics.symbol_proto, atom, pic, crate::abi::SYNTH_SHAPE_SYMBOL);
    }
    if !receiver.is_object() {
        return Ok(Value::UNDEFINED);
    }

    let ptr = receiver.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            let shape_id = hdr.extra;
            if let Some(desc) = vm.shapes.lookup(shape_id, atom) {
                if (desc.attrs & PROP_ACCESSOR) != 0 {
                    let slot_val = read_own_slot(vm, ptr, desc.slot);
                    crate::es2024_wave2::try_record_getter_pic(vm, shape_id, None, desc.slot, slot_val, pic);
                    return crate::descriptor::invoke_getter(vm, receiver, slot_val);
                }
                let inline_cap = hdr.aux() as u32;
                if atom != vm.wk.proto_key && !vm.shapes.is_dict(shape_id) && let Some(p) = pic {
                    let (kind, slot, aux_u32) = if desc.slot < inline_cap {
                        (PIC_OWN_INLINE, desc.slot, 0)
                    } else {
                        (PIC_OWN_OVERFLOW, desc.slot - inline_cap, inline_cap)
                    };
                    insert_pic(p, PicEntry { shape_id, aux_u32, slot, kind_epoch: PicEntry::pack_kind_epoch(kind, 0) });
                }
                return Ok(read_own_slot(vm, ptr, desc.slot));
            }
            let pic = match crate::es2024_ops::boxed_string_key(vm, receiver, atom) {
                Some((Some(s), idx)) => return crate::es2024_ops::boxed_string_get_index(vm, s, idx),
                Some((None, _)) => None,
                None => pic,
            };
            let proto = unsafe { (*(raw as *const ObjectCell)).proto };
            let proto_pic = if vm.shapes.is_dict(shape_id) { None } else { pic };
            lookup_proto_chain(vm, receiver, proto, atom, proto_pic, shape_id)
        }
        Some(CellKind::Array) => {
            let (arr_props, arr_proto) = unsafe { let a = &*(raw as *const ArrayCell); (a.props, a.proto) };
            if atom == vm.wk.length {
                if arr_props.is_null() && arr_proto == vm.roots.intrinsics.array_proto && let Some(p) = pic {
                    // @ref LLP 0007.016#21-length-lowering--synth_shape_array-pic_coll_size-lowerrs-objectrs — cache Array.length as PIC_COLL_SIZE
                    insert_pic(p, PicEntry { shape_id: crate::abi::SYNTH_SHAPE_ARRAY, aux_u32: 0, slot: 0, kind_epoch: PicEntry::pack_kind_epoch(crate::abi::PIC_COLL_SIZE, vm.shapes.proto_epoch) });
                }
                return Ok(Value::from_f64(hdr.extra as f64));
            }
            if !arr_props.is_null() {
                let ph = unsafe { (*(vm.heap.ptr_to_raw(arr_props) as *const ObjectCell)).header };
                if let Some(desc) = vm.shapes.lookup(ph.extra, atom) {
                    if (desc.attrs & PROP_ACCESSOR) == 0
                        && atom != vm.wk.proto_key
                        && !vm.shapes.is_dict(ph.extra)
                        && let Some(p) = pic
                    {
                        let icap = ph.aux() as u32;
                        let entry = if desc.slot < icap {
                            PicEntry { shape_id: ph.extra, aux_u32: 0, slot: desc.slot, kind_epoch: PicEntry::pack_kind_epoch(PIC_OWN_INLINE, 0) }
                        } else {
                            PicEntry { shape_id: ph.extra, aux_u32: icap, slot: desc.slot - icap, kind_epoch: PicEntry::pack_kind_epoch(PIC_OWN_OVERFLOW, 0) }
                        };
                        insert_pic(p, entry);
                    }
                    return crate::descriptor::read_own_prop_value(vm, receiver, arr_props, desc);
                }
            }
            if let Some(i) = crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(atom))
                && array_has(vm, ptr, i as usize)
            {
                return Ok(array_get(vm, ptr, i as usize));
            }
            let synth = if arr_proto == vm.roots.intrinsics.array_proto {
                if arr_props.is_null() {
                    crate::abi::SYNTH_SHAPE_ARRAY
                } else {
                    let ph_sh = unsafe { (*(vm.heap.ptr_to_raw(arr_props) as *const ObjectCell)).header.extra };
                    if !vm.shapes.is_dict(ph_sh)
                        && ph_sh < 0x8000_0000
                        && atom != vm.wk.proto_key
                        && crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(atom)).is_none()
                    {
                        ph_sh | 0x8000_0000
                    } else {
                        0
                    }
                }
            } else {
                0
            };
            lookup_proto_chain(vm, receiver, arr_proto, atom, if synth != 0 { pic } else { None }, synth)
        }
        Some(CellKind::TypedArray) => match vm.subsystems.typed_array {
            Some(h) => (h.get_prop)(vm, receiver, ptr, atom, pic),
            None => Err(vm.make_type_error("TypedArray subsystem not linked")),
        },
        Some(CellKind::ArrayBuffer) => {
            let (proto, props) = unsafe { let ab = &*(raw as *const ibex_heap::ArrayBufferCell); (ab.proto, ab.props) };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) { return crate::descriptor::read_own_prop_value(vm, receiver, props, desc); }
            }
            if atom == vm.wk.byte_length
                && props.is_null()
                && (hdr.flags() & ibex_heap::FLAG_AB_SHARED) == 0
                && proto == vm.roots.intrinsics.array_buffer_proto
                && crate::pic_cache::is_intrinsic_proto_getter_chain(
                    vm,
                    proto,
                    atom,
                    crate::builtins::BuiltinId::ArrayBufferByteLengthGetter,
                )
            {
                if let Some(p) = pic {
                    insert_pic(p, PicEntry { shape_id: crate::abi::SYNTH_SHAPE_ARRAY_BUFFER, aux_u32: 0, slot: 0, kind_epoch: PicEntry::pack_kind_epoch(crate::abi::PIC_AB_BYTE_LEN, vm.shapes.proto_epoch) });
                }
                return Ok(Value::from_f64(hdr.extra as f64));
            }
            let p = if proto.is_null() { vm.roots.intrinsics.array_buffer_proto } else { proto };
            lookup_proto_chain(vm, receiver, p, atom, None, 0)
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            let kind = hdr.kind().unwrap();
            let (fn_props, fn_proto) = if kind == CellKind::Closure {
                let props = unsafe { (*(raw as *const ClosureCell)).props };
                (props, crate::es2024_ops::prototype_of(vm, receiver))
            } else {
                unsafe {
                    let nf = &*(raw as *const NativeFnCell);
                    (nf.props, nf.proto)
                }
            };
            if !fn_props.is_null() {
                let ph = unsafe { (*(vm.heap.ptr_to_raw(fn_props) as *const ObjectCell)).header };
                if let Some(desc) = vm.shapes.lookup(ph.extra, atom) {
                    if (desc.attrs & PROP_ACCESSOR) == 0
                        && !vm.shapes.is_dict(ph.extra)
                        && atom != vm.wk.proto_key
                        && let Some(p) = pic
                    {
                        let icap = ph.aux() as u32;
                        let entry = if desc.slot < icap {
                            PicEntry { shape_id: ph.extra, aux_u32: 0, slot: desc.slot, kind_epoch: PicEntry::pack_kind_epoch(PIC_OWN_INLINE, 0) }
                        } else {
                            PicEntry { shape_id: ph.extra, aux_u32: icap, slot: desc.slot - icap, kind_epoch: PicEntry::pack_kind_epoch(PIC_OWN_OVERFLOW, 0) }
                        };
                        insert_pic(p, entry);
                    }
                    return crate::descriptor::read_own_prop_value(vm, receiver, fn_props, desc);
                }
            }
            if kind == CellKind::Closure && atom == vm.wk.prototype && crate::es2024_ops::closure_has_implicit_prototype(vm, ptr) {
                return crate::descriptor::ensure_closure_prototype(vm, receiver);
            }
            if let Some(v) = crate::descriptor::fn_implicit_prop(vm, ptr, kind, atom) {
                return Ok(v);
            }
            let synth = crate::object_fast::fn_props_synth_shape(vm, fn_props, fn_proto, atom);
            lookup_proto_chain(vm, receiver, fn_proto, atom, if synth != 0 { pic } else { None }, synth)
        }
        Some(CellKind::RegExp) => {
            let (proto, props) = unsafe { let r = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell); (r.proto, r.props) };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return crate::descriptor::read_own_prop_value(vm, receiver, props, desc);
                }
            }
            if let Some(v) = vm.subsystems.regexp.and_then(|h| (h.get_prop)(vm, ptr, atom)) {
                if props.is_null() && proto == vm.roots.intrinsics.regexp_proto && vm.roots.atoms.get_str(atom) == "lastIndex" && let Some(p) = pic {
                    insert_pic(p, PicEntry { shape_id: crate::abi::SYNTH_SHAPE_REGEXP, aux_u32: 0, slot: 0, kind_epoch: PicEntry::pack_kind_epoch(crate::abi::PIC_REGEXP_LAST_INDEX, vm.shapes.proto_epoch) });
                }
                return Ok(v);
            }
            let synth = if props.is_null() && proto == vm.roots.intrinsics.regexp_proto { crate::abi::SYNTH_SHAPE_REGEXP } else { 0 };
            lookup_proto_chain(vm, receiver, proto, atom, if synth != 0 { pic } else { None }, synth)
        }
        Some(CellKind::Promise) => crate::subsystems::promise_get_prop(vm, receiver, ptr, atom, pic),
        Some(CellKind::Map | CellKind::Set) => {
            let (proto, props) = unsafe { let c = &*(raw as *const ibex_heap::CollectionCell); (c.proto, c.props) };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return crate::descriptor::read_own_prop_value(vm, receiver, props, desc);
                }
            }
            let (synth, size_bid) = match (props.is_null(), hdr.kind()) {
                (true, Some(CellKind::Map)) if proto == vm.roots.intrinsics.map_proto => (crate::abi::SYNTH_SHAPE_MAP, crate::builtins::BuiltinId::MapSizeGetter),
                (true, Some(CellKind::Set)) if proto == vm.roots.intrinsics.set_proto => (crate::abi::SYNTH_SHAPE_SET, crate::builtins::BuiltinId::SetSizeGetter),
                // @ref LLP 0007.021#23-op_put_by_val-overflow-fix-mapset-subclass-synthetic-pics--4k-by_val_get-dispatch_objincc-dispatch_abih-dispatchc-objectrs-pic_cachers-abirs-vmrs — Map/Set subclass per-prototype synthetic shape (bit 0 distinguishes Map vs Set)
                (true, Some(CellKind::Map)) if !proto.is_null() && proto.raw() < 0x3fff_ff00 => (0xc000_0000 | proto.raw(), crate::builtins::BuiltinId::MapSizeGetter),
                (true, Some(CellKind::Set)) if !proto.is_null() && proto.raw() < 0x3fff_ff00 => (0xc000_0001 | proto.raw(), crate::builtins::BuiltinId::SetSizeGetter),
                _ => (0, crate::builtins::BuiltinId::MapSizeGetter),
            };
            if synth != 0
                && vm.roots.atoms.get_str(atom) == "size"
                && crate::pic_cache::is_intrinsic_proto_getter_chain(vm, proto, atom, size_bid)
            {
                if let Some(p) = pic {
                    if (0x8000_0000..0xFFFF_FF00).contains(&synth) { vm.ephemeral_pic_dirty = true; }
                    let entry = PicEntry { shape_id: synth, aux_u32: 0, slot: 0, kind_epoch: PicEntry::pack_kind_epoch(crate::abi::PIC_COLL_SIZE, vm.shapes.proto_epoch) };
                    crate::fast_paths_w18::note_pic_entry(vm, entry);
                    insert_pic(p, entry);
                }
                return Ok(Value::from_f64(crate::collections::collection_size(vm, ptr) as f64));
            }
            lookup_proto_chain(vm, receiver, proto, atom, if synth != 0 { pic } else { None }, synth)
        }
        Some(CellKind::WeakMap | CellKind::WeakSet) => {
            let (proto, props) = unsafe { let c = &*(raw as *const ibex_heap::CollectionCell); (c.proto, c.props) };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return crate::descriptor::read_own_prop_value(vm, receiver, props, desc);
                }
            }
            let synth = if props.is_null() && hdr.kind() == Some(CellKind::WeakMap) && proto == vm.roots.intrinsics.weakmap_proto { crate::abi::SYNTH_SHAPE_WEAKMAP } else { 0 };
            lookup_proto_chain(vm, receiver, proto, atom, if synth != 0 { pic } else { None }, synth)
        }
        Some(CellKind::WeakRef) => {
            let (proto, props) = unsafe { let w = &*(raw as *const ibex_heap::WeakRefCell); (w.proto, w.props) };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return crate::descriptor::read_own_prop_value(vm, receiver, props, desc);
                }
            }
            lookup_proto_chain(vm, receiver, proto, atom, None, 0)
        }
        Some(CellKind::Proxy) => crate::collections::proxy_get(vm, ptr, atom, receiver),
        _ => Ok(Value::UNDEFINED),
    }
}

/// Lookup property `atom` on `receiver`, optionally populating a 4-entry `Pic4`.
pub fn get_prop_with_ic(vm: &mut Vm, receiver: Value, atom: u32, pic: Option<&mut Pic4>) -> Value {
    match get_prop_result(vm, receiver, atom, pic) {
        Ok(v) => v,
        Err(e) => {
            vm.record_throw(e);
            Value::UNDEFINED
        }
    }
}

#[inline]
pub fn get_prop_by_atom(vm: &mut Vm, receiver: Value, atom: u32) -> Value {
    get_prop_with_ic(vm, receiver, atom, None)
}

pub(crate) fn lookup_proto_chain(
    vm: &mut Vm,
    receiver: Value,
    mut cur: HeapPtr32,
    atom: u32,
    pic: Option<&mut Pic4>,
    receiver_shape: u32,
) -> Result<Value, Value> {
    let mut all_objects = true;
    let mut hops = 0u32;
    while !cur.is_null() {
        hops += 1;
        if hops == 64 {
            vm.charge_runtime_fuel(64).map_err(|_| Value::UNDEFINED)?;
            hops = 0;
        }
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object) {
            let sh = hdr.extra;
            if let Some(desc) = vm.shapes.lookup(sh, atom) {
                if (desc.attrs & PROP_ACCESSOR) != 0 {
                    let slot_val = read_own_slot(vm, cur, desc.slot);
                    if all_objects {
                        if atom == vm.wk.byte_length { crate::subsystems::try_record_dataview_byte_len_pic(vm, receiver_shape, slot_val, pic); }
                        else { crate::es2024_wave2::try_record_getter_pic(vm, receiver_shape, Some(cur), desc.slot, slot_val, pic); }
                    }
                    return crate::descriptor::invoke_getter(vm, receiver, slot_val);
                }
                if atom != vm.wk.proto_key
                    && all_objects
                    && let Some(p) = pic
                    && receiver_shape != 0
                {
                    let icap = hdr.aux() as u32;
                    let (pk, slot) = if desc.slot < icap {
                        (PIC_PROTO_INLINE, desc.slot)
                    } else {
                        (PIC_PROTO_OVERFLOW, desc.slot - icap)
                    };
                    if vm.heap.is_nursery(cur) || (0x8000_0000..0xFFFF_FF00).contains(&receiver_shape) {
                        vm.ephemeral_pic_dirty = true;
                    }
                    let entry = PicEntry { shape_id: receiver_shape, aux_u32: cur.raw(), slot, kind_epoch: PicEntry::pack_kind_epoch(pk, vm.shapes.proto_epoch) };
                    crate::fast_paths_w18::note_pic_entry(vm, entry);
                    insert_pic(p, entry);
                }
                return Ok(read_own_slot(vm, cur, desc.slot));
            }
            match crate::es2024_ops::boxed_string_key(vm, Value::from_object(cur), atom) {
                Some((Some(s), idx)) => return crate::es2024_ops::boxed_string_get_index(vm, s, idx),
                Some((None, _)) => all_objects = false,
                None => {}
            }
            if atom == vm.wk.proto_key && cur == vm.roots.intrinsics.object_proto {
                let p = prototype_of(vm, receiver);
                return Ok(if p.is_null() {
                    Value::NULL
                } else {
                    Value::from_object(p)
                });
            }
            cur = unsafe { (*(raw as *const ObjectCell)).proto };
        } else if hdr.kind() == Some(CellKind::Closure) {
            all_objects = false;
            let (cl_props, cl_proto) = unsafe {
                let cl = &*(raw as *const ClosureCell);
                (cl.props, cl.proto)
            };
            if !cl_props.is_null() {
                let ps =
                    unsafe { (*(vm.heap.ptr_to_raw(cl_props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return crate::descriptor::read_own_prop_value(vm, receiver, cl_props, desc);
                }
            }
            cur = cl_proto;
        } else if hdr.kind() == Some(CellKind::NativeFn) {
            all_objects = false;
            let (nf_props, nf_proto) = unsafe {
                let nf = &*(raw as *const NativeFnCell);
                (nf.props, nf.proto)
            };
            if !nf_props.is_null() {
                let ps =
                    unsafe { (*(vm.heap.ptr_to_raw(nf_props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return crate::descriptor::read_own_prop_value(vm, receiver, nf_props, desc);
                }
            }
            cur = nf_proto;
        } else if hdr.kind() == Some(CellKind::Array) {
            all_objects = false;
            if atom == vm.wk.length {
                return Ok(Value::from_f64(hdr.extra as f64));
            }
            let (arr_props, arr_proto) = unsafe {
                let arr = &*(raw as *const ArrayCell);
                (arr.props, arr.proto)
            };
            if !arr_props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(arr_props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    return crate::descriptor::read_own_prop_value(vm, receiver, arr_props, desc);
                }
            }
            if let Ok(idx) = vm.roots.atoms.get_str(atom).parse::<usize>()
                && array_has(vm, cur, idx)
            {
                return Ok(array_get(vm, cur, idx));
            }
            cur = arr_proto;
        } else if hdr.kind() == Some(CellKind::TypedArray) {
            return match vm.subsystems.typed_array {
                Some(h) => (h.get_prop)(vm, receiver, cur, atom, None),
                None => Err(vm.make_type_error("TypedArray subsystem not linked")),
            };
        } else if hdr.kind() == Some(CellKind::Proxy) {
            return crate::collections::proxy_get(vm, cur, atom, receiver);
        } else {
            all_objects = false;
            break;
        }
    }
    if atom != vm.wk.proto_key && all_objects && let Some(p) = pic && receiver_shape != 0 {
        if (0x8000_0000..0xFFFF_FF00).contains(&receiver_shape) { vm.ephemeral_pic_dirty = true; }
        let entry = PicEntry { shape_id: receiver_shape, aux_u32: 0, slot: 0, kind_epoch: PicEntry::pack_kind_epoch(PIC_ABSENT, vm.shapes.proto_epoch) };
        crate::fast_paths_w18::note_pic_entry(vm, entry);
        insert_pic(p, entry);
    }
    Ok(Value::UNDEFINED)
}

#[path = "object_put.rs"]
mod object_put;
pub use object_put::put_prop_with_ic;

pub fn has_prop_by_atom(vm: &Vm, receiver: Value, atom: u32) -> bool {
    crate::object_es2024::has_prop_by_atom_impl(vm, receiver, atom)
}

pub fn delete_prop_by_atom(vm: &mut Vm, receiver: Value, atom: u32) -> bool {
    if !receiver.is_object() {
        return true;
    }
    let ptr = receiver.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.is_frozen_cell() {
        return false;
    }
    let obj_ptr = match hdr.kind() {
        Some(CellKind::Object) => {
            if crate::es2024_ops::boxed_string_atom(vm, receiver, atom).is_some() { return false; }
            ptr
        }
        Some(CellKind::TypedArray) => {
            return vm.subsystems.typed_array.is_some_and(|h| (h.delete_prop)(vm, ptr, atom));
        }
        Some(CellKind::Array) => {
            if atom == vm.wk.length {
                return false;
            }
            let idx_opt = crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(atom));
            if is_object_sealed(vm, ptr)
                && let Some(idx) = idx_opt
            {
                return !array_has(vm, ptr, idx as usize);
            }
            let props = unsafe { (*(raw as *const ArrayCell)).props };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                if let Some(desc) = vm.shapes.lookup(ps, atom) {
                    if (desc.attrs & PROP_CONFIGURABLE) == 0 || vm.shapes.is_sealed(ps) {
                        return false;
                    }
                    if let Some(idx) = idx_opt {
                        let _ = array_delete(vm, ptr, idx as usize);
                    }
                    props
                } else if let Some(idx) = idx_opt {
                    let _ = array_delete(vm, ptr, idx as usize);
                    return true;
                } else {
                    return true;
                }
            } else {
                if let Some(idx) = idx_opt {
                    let _ = array_delete(vm, ptr, idx as usize);
                }
                return true;
            }
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            if hdr.kind() == Some(CellKind::Closure)
                && atom == vm.wk.prototype
                && crate::es2024_ops::closure_has_prototype(vm, ptr)
            {
                // ES2024: Function/Generator `.prototype` is non-configurable.
                let props = unsafe { (*(raw as *const ClosureCell)).props };
                if props.is_null() {
                    return false;
                }
                let sh =
                    unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                if vm.shapes.lookup(sh, atom).is_none() {
                    return false;
                }
                props
            } else {
                let props = if hdr.kind() == Some(CellKind::Closure) {
                    unsafe { (*(raw as *const ClosureCell)).props }
                } else {
                    unsafe { (*(raw as *const NativeFnCell)).props }
                };
                if props.is_null() {
                    crate::descriptor::fn_mark_implicit_deleted(vm, ptr, atom);
                    return true;
                }
                let sh =
                    unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                if vm.shapes.lookup(sh, atom).is_none() {
                    crate::descriptor::fn_mark_implicit_deleted(vm, ptr, atom);
                    return true;
                }
                props
            }
        }
        Some(CellKind::RegExp) => {
            if vm.roots.atoms.get_str(atom) == "lastIndex" { return false; }
            let props = unsafe { (*(raw as *const ibex_heap::RegExpCell)).props };
            if props.is_null() { return true; }
            props
        }
        Some(
            CellKind::Promise
            | CellKind::ArrayBuffer
            | CellKind::Map
            | CellKind::Set
            | CellKind::WeakMap
            | CellKind::WeakSet
            | CellKind::WeakRef,
        ) => {
            let props = crate::object_es2024::aux_props_of(vm, ptr);
            if props.is_null() { return true; }
            props
        }
        _ => return true,
    };
    let shape_id = unsafe { (*(vm.heap.ptr_to_raw(obj_ptr) as *const ObjectCell)).header.extra };
    if vm.shapes.is_frozen(shape_id) || vm.shapes.is_immutable_proto(shape_id) {
        return false;
    }
    let Some(desc) = vm.shapes.lookup(shape_id, atom) else {
        return true;
    };
    if (desc.attrs & PROP_CONFIGURABLE) == 0 {
        return false;
    }
    let is_proto = vm.shapes.is_proto(shape_id);
    if vm.shapes.is_dict(shape_id) {
        // Unshared dictionary shape: remove `atom` in place rather than cloning a fresh shape.
        let _ = vm.shapes.dict_remove_prop(shape_id, atom);
        let _ = write_own_slot(vm, obj_ptr, desc.slot, Value::EMPTY);
        if matches!(hdr.kind(), Some(CellKind::Closure | CellKind::NativeFn)) {
            crate::descriptor::fn_mark_implicit_deleted(vm, ptr, atom);
        }
        if is_proto {
            vm.shapes.bump_proto_epoch();
            vm.sync_epoch_and_caches();
        } else {
            vm.invalidate_dict_caches_for_shape(shape_id);
        }
        return true;
    }
    // Transition to dictionary shape and remove `atom`.
    let keys = vm.shapes.own_keys_in_order(shape_id);
    let flags = vm.shapes.get(shape_id).flags;
    let dict_id = vm.shapes.new_dict_shape(flags);
    vm.shapes.populate_dict_shape(dict_id, keys, Some(atom));
    unsafe {
        let cell = vm.heap.ptr_to_raw(obj_ptr) as *mut ObjectCell;
        (*cell).header.extra = dict_id;
        (*cell).header.meta |= ibex_heap::FLAG_OBJ_NON_CONFIG;
    }
    let _ = write_own_slot(vm, obj_ptr, desc.slot, Value::EMPTY);
    if matches!(hdr.kind(), Some(CellKind::Closure | CellKind::NativeFn)) {
        crate::descriptor::fn_mark_implicit_deleted(vm, ptr, atom);
    }
    if is_proto {
        vm.shapes.bump_proto_epoch();
        vm.sync_epoch_and_caches();
    }
    vm.note_dict_shape_growth_no_gc();
    true
}

pub(crate) use crate::pic_cache::insert_pic;
pub use crate::pic_cache::to_int32;
pub use crate::object_fast::{js_abstract_eq, js_strict_eq, value_to_array_index, value_to_number};
