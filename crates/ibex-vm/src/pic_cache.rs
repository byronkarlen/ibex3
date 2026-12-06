//! Runtime PIC/megamorphic/Proxy/RegExp/Symbol cache recording helpers.

use crate::builtins::BuiltinId;
use crate::object::read_own_slot;
use crate::shape::PROP_ACCESSOR;
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ObjectCell};
use ibex_value::{HeapPtr32, Value};

/// Return `true` iff walking `proto`'s prototype chain finds `atom` as an accessor whose
/// getter is the intrinsic `NativeFn` with `expected_bid` (not shadowed or redefined).
pub(crate) fn is_intrinsic_proto_getter_chain(
    vm: &Vm,
    mut proto: HeapPtr32,
    atom: u32,
    expected_bid: BuiltinId,
) -> bool {
    for _ in 0..16 {
        if proto.is_null() {
            return false;
        }
        let raw = vm.heap.ptr_to_raw(proto);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Object) {
            return false;
        }
        if let Some(desc) = vm.shapes.lookup(hdr.extra, atom) {
            if (desc.attrs & PROP_ACCESSOR) == 0 {
                return false;
            }
            let slot_val = read_own_slot(vm, proto, desc.slot);
            let (getter, _) = crate::descriptor::read_accessor_pair(vm, slot_val);
            let Some(gp) = getter.as_ptr().filter(|_| getter.is_object()) else {
                return false;
            };
            let gh = unsafe { *(vm.heap.ptr_to_raw(gp) as *const CellHeader) };
            return gh.kind() == Some(CellKind::NativeFn) && gh.extra == (expected_bid as u32);
        }
        proto = unsafe { (*(raw as *const ObjectCell)).proto };
    }
    false
}

/// Return `true` iff none of the 11 intrinsic `TypedArray` subclass prototypes define own `atom`
/// and all still inherit from the same `%TypedArray%.prototype` parent.
pub(crate) fn all_ta_protos_clean_for(vm: &Vm, atom: u32) -> bool {
    let intr = &vm.roots.intrinsics;
    let first = intr.uint8_array_proto;
    if first.is_null() {
        return false;
    }
    let parent = unsafe { (*(vm.heap.ptr_to_raw(first) as *const ObjectCell)).proto };
    let protos = [
        intr.uint8_array_proto,
        intr.int32_array_proto,
        intr.float64_array_proto,
        intr.extra_ta_protos[0],
        intr.extra_ta_protos[1],
        intr.extra_ta_protos[2],
        intr.extra_ta_protos[3],
        intr.extra_ta_protos[4],
        intr.extra_ta_protos[5],
        intr.extra_ta_protos[6],
        intr.extra_ta_protos[7],
    ];
    for p in protos {
        if p.is_null() {
            return false;
        }
        let cell = unsafe { &*(vm.heap.ptr_to_raw(p) as *const ObjectCell) };
        if cell.header.kind() != Some(CellKind::Object)
            || cell.proto != parent
            || vm.shapes.lookup(cell.header.extra, atom).is_some()
        {
            return false;
        }
    }
    true
}

/// Populate a 2-way set-associative entry in `vm.mega_get` (4096 entries = 2048 2-way sets).
///
/// Key namespaces (`mkey`):
/// - bit 31 == 0: `GetById` `(cur_module_id << 16) | mod_str_id`
/// - `0x8000_0000 | sym_id`: Symbol `GetByVal` (`Object`/`Array`/`Map`/`Set`)
/// - `0xFFFF_FFFF`: `OP_GET_LENGTH` on `ObjectCell`
///
/// @ref LLP 0007.015#21-full-pic-stale-epoch-refresh--unified-2-way-mega_get-slowrs-pic_cachers-dispatchc-dispatch_objincc-emit_icrs-emitrs — 2-way unified mega_get
#[inline]
pub(crate) fn record_mega_get_key_impl(vm: &mut Vm, mkey: u32, e: crate::abi::PicEntry) {
    if e.shape_id != 0
        && (e.shape_id < 0x8000_0000
            || matches!(
                e.shape_id,
                crate::abi::SYNTH_SHAPE_STRING
                    | crate::abi::SYNTH_SHAPE_ARRAY
                    | crate::abi::SYNTH_SHAPE_MAP
                    | crate::abi::SYNTH_SHAPE_SET
            ))
    {
        let base = (((e.shape_id.wrapping_mul(2654435761)) ^ (mkey.wrapping_mul(40503))) & 4094)
            as usize;
        let entry = crate::abi::MegaGetEntry {
            shape_id: e.shape_id,
            mod_key: mkey,
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
            pad: 0,
        };
        vm.caches_dirty |= 4;
        let e0 = vm.mega_get[base];
        if e0.shape_id == 0 || (e0.shape_id == e.shape_id && e0.mod_key == mkey) {
            vm.mega_get[base] = entry;
        } else {
            let e1 = vm.mega_get[base + 1];
            if e1.shape_id == 0 || (e1.shape_id == e.shape_id && e1.mod_key == mkey) {
                vm.mega_get[base + 1] = entry;
            } else {
                // Shift way 0 -> way 1 (MRU in way 0) so hot pairs both stay resident.
                vm.mega_get[base + 1] = e0;
                vm.mega_get[base] = entry;
            }
        }
    }
}

#[inline]
pub(crate) fn record_mega_get_impl(vm: &mut Vm, mod_str_id: u32, e: crate::abi::PicEntry) {
    let mkey = (vm.state.cur_module_id << 16) | mod_str_id;
    record_mega_get_key_impl(vm, mkey, e);
}

/// Verify that `Array.prototype` & `Object.prototype` have no own accessors or non-writable
/// array-index properties and cache the epoch in `vm.state.array_push_clean_epoch` so C/AOT
/// `Array.push` and `HoleySmall` `PutByVal` hit fast paths soundly.
#[inline]
pub(crate) fn refresh_array_push_clean_epoch(vm: &mut Vm) {
    let ep = vm.shapes.proto_epoch;
    if vm.state.array_push_clean_epoch == ep {
        return;
    }
    let ap = vm.roots.intrinsics.array_proto;
    let op = vm.roots.intrinsics.object_proto;
    let (ap_sh, op_sh, chain_ok) = unsafe {
        let ap_obj = &*(vm.heap.ptr_to_raw(ap) as *const ObjectCell);
        let op_obj = &*(vm.heap.ptr_to_raw(op) as *const ObjectCell);
        (
            ap_obj.header.extra,
            op_obj.header.extra,
            ap_obj.proto == op
                && op_obj.proto.is_null()
                && !vm.shapes.has_accessor(ap_obj.header.extra)
                && !vm.shapes.has_accessor(op_obj.header.extra),
        )
    };
    if !chain_ok {
        return;
    }
    let has_ro_idx = |sh: u32| {
        vm.shapes.own_keys_in_order(sh).into_iter().any(|(k, d)| {
            (d.attrs & crate::shape::PROP_WRITABLE) == 0
                && crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(k)).is_some()
        })
    };
    if !has_ro_idx(ap_sh) && !has_ro_idx(op_sh) {
        vm.state.array_push_clean_epoch = ep;
    }
}

/// Slow-path `OP_GET_LENGTH` with `obj_len_shapes` + unified 2-way `mega_get` (`0xFFFF_FFFF`) population.
///
/// @ref LLP 0007.015#21-full-pic-stale-epoch-refresh--unified-2-way-mega_get-slowrs-pic_cachers-dispatchc-dispatch_objincc-emit_icrs-emitrs — cache ObjectCell .length in mega_get
#[inline]
pub(crate) fn slow_get_length_impl(vm: &mut Vm, ov: Value) -> u64 {
    crate::es2024_wave2::cache_obj_len_shape(vm, ov);
    let mut tmp_pic = crate::abi::Pic4::default();
    let res = crate::object::get_prop_with_ic(vm, ov, vm.wk.length, Some(&mut tmp_pic));
    if tmp_pic.entries[0].shape_id != 0 && tmp_pic.entries[0].shape_id < 0x8000_0000 {
        record_mega_get_key_impl(vm, 0xFFFF_FFFF, tmp_pic.entries[0]);
    }
    res.raw()
}

/// Refresh any matching stale-epoch slot inside a full 4-entry `Pic4` and record into 2-way `mega_get`.
///
/// @ref LLP 0007.015#21-full-pic-stale-epoch-refresh--unified-2-way-mega_get-slowrs-pic_cachers-dispatchc-dispatch_objincc-emit_icrs-emitrs — in-place full-Pic4 refresh
#[inline]
pub(crate) fn refresh_full_pic_and_mega_get(
    vm: &mut Vm,
    pic: Option<&mut crate::abi::Pic4>,
    mod_str_id: u32,
    ne: crate::abi::PicEntry,
) {
    if ne.shape_id != 0 {
        if let Some(p) = pic {
            for slot in &mut p.entries {
                if slot.shape_id == ne.shape_id {
                    *slot = ne;
                    break;
                }
            }
        }
        record_mega_get_impl(vm, mod_str_id, ne);
    }
}

/// Refresh any matching stale-epoch slot inside a full 4-entry `Pic4` and record into `mega_put`.
#[inline]
pub(crate) fn refresh_full_pic_and_mega_put(
    vm: &mut Vm,
    pic: *mut crate::abi::Pic4,
    mod_str_id: u32,
    ne: crate::abi::PicEntry,
) {
    if ne.shape_id != 0 {
        if !pic.is_null() {
            let p = unsafe { &mut *pic };
            for slot in &mut p.entries {
                if slot.shape_id == ne.shape_id {
                    *slot = ne;
                    break;
                }
            }
        }
        record_mega_put_impl(vm, mod_str_id, ne);
    }
}

/// Flush any C-advanced external-string tail-append `used_len` back into `Heap::externals` and disarm.
///
/// @ref LLP 0007.015#23-zero-ffi-c-external-string-tail-append-tip-cache-abirs-dispatch_abih-dispatch_collc-string_opsrs-vmrs-realm_templaters — flush C append tip
#[inline]
pub(crate) fn flush_str_append_tip(vm: &mut Vm) {
    let ext_id = vm.state.str_append_ext_id;
    if ext_id != u32::MAX {
        vm.heap
            .set_external_used(ext_id, vm.state.str_append_used as usize);
        vm.state.str_append_ext_id = u32::MAX;
        vm.state.str_append_base = core::ptr::null_mut();
    }
}

/// Arm the C external-string tail-append tip cache for a mutable `StringExternalCell` with spare capacity.
#[inline]
pub(crate) fn arm_str_append_tip(
    vm: &mut Vm,
    ext_id: u32,
    ept_handle: u32,
    base: *mut u8,
    used: usize,
    cap: usize,
) {
    if cap > used && cap <= u32::MAX as usize && !base.is_null() {
        vm.state.str_append_base = base;
        vm.state.str_append_ext_id = ext_id;
        vm.state.str_append_ept_handle = ept_handle;
        vm.state.str_append_used = used as u32;
        vm.state.str_append_cap = cap as u32;
    }
}

#[inline]
pub(crate) fn record_mega_put_impl(vm: &mut Vm, mod_str_id: u32, e: crate::abi::PicEntry) {
    let kind = e.kind_epoch & 0xff;
    if e.shape_id != 0
        && e.shape_id < 0x8000_0000
        && (kind == crate::abi::PIC_OWN_INLINE
            || kind == crate::abi::PIC_OWN_OVERFLOW
            || kind == crate::abi::PIC_ADD_INLINE)
    {
        let mkey = (vm.state.cur_module_id << 16) | mod_str_id;
        let h = ((e.shape_id.wrapping_mul(2654435761)) ^ (mkey.wrapping_mul(40503))) & 1023;
        vm.caches_dirty |= 16;
        vm.mega_put[h as usize] = crate::abi::MegaGetEntry {
            shape_id: e.shape_id,
            mod_key: mkey,
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
            pad: 0,
        };
    }
}

#[inline]
pub(crate) fn record_regexp_ctor_cache(
    vm: &mut Vm,
    pat_ptr: HeapPtr32,
    flags_ptr: HeapPtr32,
    src_ptr: HeapPtr32,
    compiled_id: u32,
    flags: u32,
) {
    let h = ((pat_ptr.raw() >> 3).wrapping_mul(2654435761)
        ^ (flags_ptr.raw() >> 3).wrapping_mul(40503))
        & 255;
    vm.caches_dirty |= 32;
    vm.regexp_ctor_cache[h as usize] = crate::abi::RegExpCtorEntry {
        pat_str: pat_ptr.raw(),
        flags_str: flags_ptr.raw(),
        src_str: src_ptr.raw(),
        compiled_id,
        flags,
        pad: 0,
    };
}

/// Cache `(handler_shape -> inline "get" slot)` for direct C-frame Proxy `[[Get]]` dispatch.
#[inline]
pub(crate) fn record_proxy_get_handler_shape(vm: &mut Vm, handler: Value, trap: Value) {
    if !handler.is_object() || !trap.is_object() {
        return;
    }
    let h_ptr = handler.as_ptr().unwrap();
    let t_ptr = trap.as_ptr().unwrap();
    let (h_hdr, t_hdr) = unsafe {
        (
            *(vm.heap.ptr_to_raw(h_ptr) as *const CellHeader),
            *(vm.heap.ptr_to_raw(t_ptr) as *const CellHeader),
        )
    };
    if h_hdr.kind() != Some(CellKind::Object) || t_hdr.kind() != Some(CellKind::Closure) {
        return;
    }
    let sh = h_hdr.extra;
    if sh == 0 || vm.shapes.is_dict(sh) || vm.state.proxy_get_shapes.contains(&sh) {
        return;
    }
    let a_get = vm.wk.get;
    if let Some(desc) = vm.shapes.lookup(sh, a_get)
        && (desc.attrs & crate::shape::PROP_ACCESSOR) == 0
        && desc.slot < h_hdr.aux() as u32
    {
        for k in 0..4 {
            if vm.state.proxy_get_shapes[k] == 0 {
                vm.caches_dirty |= 64;
                vm.state.proxy_get_shapes[k] = sh;
                vm.state.proxy_get_slots[k] = desc.slot;
                return;
            }
        }
    }
}

/// Mirror an already-materialized atom string cell into `vm.roots.mod_strings[cur_mod][mod_str_id]`
/// (zero allocation, zero GC) so C-frame Proxy `[[Get]]` in `OP_GET_BY_ID` hits on subsequent loads.
#[inline]
pub(crate) fn sync_proxy_mod_str_cached(vm: &mut Vm, mod_str_id: u32, atom: u32) {
    let mid = vm.active_module as usize;
    let sid = mod_str_id as usize;
    if let Some(&sp) = vm.roots.atoms.cells.get(atom as usize)
        && !sp.is_null()
        && let Some(ms) = vm.roots.mod_strings.get_mut(mid)
        && sid < ms.len()
        && ms[sid].is_null()
    {
        ms[sid] = sp;
    }
}

#[inline]
pub(crate) fn get_atom_str_cell_impl(
    vm: &mut Vm,
    atom: u32,
) -> Result<HeapPtr32, ibex_heap::OutOfMemory> {
    let idx = atom as usize;
    if let Some(&p) = vm.roots.atoms.cells.get(idx)
        && !p.is_null()
    {
        return Ok(p);
    }
    let s = vm.roots.atoms.get_str(atom).to_owned();
    let p = vm.alloc_str(&s)?;
    if idx < vm.roots.atoms.cells.len() {
        vm.roots.atoms.cells[idx] = p;
    }
    Ok(p)
}

#[inline]
pub(crate) fn fn_props_synth_shape(
    vm: &Vm,
    fn_props: HeapPtr32,
    fn_proto: HeapPtr32,
    atom: u32,
) -> u32 {
    if fn_proto != vm.roots.intrinsics.function_proto {
        return 0;
    }
    if fn_props.is_null() {
        return crate::abi::SYNTH_SHAPE_FUNCTION;
    }
    let ph_sh = unsafe { (*(vm.heap.ptr_to_raw(fn_props) as *const ObjectCell)).header.extra };
    if !vm.shapes.is_dict(ph_sh)
        && ph_sh < 0x4000_0000
        && atom != vm.wk.proto_key
        && atom != vm.wk.prototype
        && atom != vm.wk.name
        && atom != vm.wk.length
    {
        ph_sh | 0x4000_0000
    } else {
        0
    }
}

/// Record Symbol-keyed `obj[sym]` lookup in unified 2-way `mega_get` (with `mkey = 0x8000_0000 | sym_id`)
/// covering `Object`, `Array`, `Map`, and `Set` (`[Symbol.iterator]` etc.).
///
/// @ref LLP 0007.015#21-full-pic-stale-epoch-refresh--unified-2-way-mega_get-slowrs-pic_cachers-dispatchc-dispatch_objincc-emit_icrs-emitrs — Symbol GetByVal in unified mega_get
#[inline]
pub(crate) fn fast_get_by_val_symbol(
    vm: &mut Vm,
    obj: Value,
    ptr: HeapPtr32,
    hdr: CellHeader,
    key: Value,
) -> Option<u64> {
    let sym = key.as_symbol()?;
    if sym.0 >= 0x7FFF_FFFF {
        return None;
    }
    let ktag = sym.0 | 0x8000_0000;
    let epoch_before = vm.shapes.proto_epoch;
    let atom = vm.roots.atoms.intern_symbol(sym);
    if vm.roots.atoms.is_oom() || vm.sync_atom_aux_bytes().is_err() {
        vm.state.status = crate::abi::DISPATCH_OOM;
        return Some(Value::UNDEFINED.raw());
    }
    match hdr.kind() {
        Some(CellKind::Object) => {
            let mut tmp = crate::abi::Pic4::default();
            let res = crate::object::get_prop_with_ic(vm, obj, atom, Some(&mut tmp));
            if vm.shapes.proto_epoch == epoch_before {
                record_mega_get_key_impl(vm, ktag, tmp.entries[0]);
            }
            Some(res.raw())
        }
        Some(CellKind::Array) => {
            let (aprops, aproto) = unsafe {
                let a = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell);
                (a.props, a.proto)
            };
            if aprops.is_null() && aproto == vm.roots.intrinsics.array_proto {
                let mut tmp = crate::abi::Pic4::default();
                let res = crate::object::get_prop_with_ic(vm, obj, atom, Some(&mut tmp));
                if vm.shapes.proto_epoch == epoch_before {
                    record_mega_get_key_impl(vm, ktag, tmp.entries[0]);
                }
                return Some(res.raw());
            }
            None
        }
        Some(CellKind::Map | CellKind::Set) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::CollectionCell);
                (c.proto, c.props)
            };
            let expected = if hdr.kind() == Some(CellKind::Map) {
                vm.roots.intrinsics.map_proto
            } else {
                vm.roots.intrinsics.set_proto
            };
            if props.is_null() && proto == expected {
                let mut tmp = crate::abi::Pic4::default();
                let res = crate::object::get_prop_with_ic(vm, obj, atom, Some(&mut tmp));
                if vm.shapes.proto_epoch == epoch_before {
                    record_mega_get_key_impl(vm, ktag, tmp.entries[0]);
                }
                return Some(res.raw());
            }
            None
        }
        _ => None,
    }
}

/// Allocate a `NativeFnCell` backed by a builtin ID.
///
/// @ref LLP 0007.011#24-nursery-bump-alloc-for-nativefncell-arraycell--promise-reactions-pic_cachers-arrayrs-promisers — nursery bump-alloc & empty_str reuse
pub fn alloc_native_fn(
    vm: &mut Vm,
    builtin_id: u32,
    name: &str,
    bound_cap: u32,
) -> Result<HeapPtr32, ibex_heap::OutOfMemory> {
    let name_ptr = if name.is_empty() && !vm.roots.empty_str.is_null() {
        vm.roots.empty_str
    } else {
        vm.alloc_str(name)?
    };
    if !vm.heap.gc_stress && !vm.heap.is_poisoned() {
        let sz = ibex_heap::align8(core::mem::size_of::<ibex_heap::NativeFnCell>()) as u32;
        let off = vm.state.nursery_ptr;
        if let Some(next) = off.checked_add(sz)
            && next <= vm.state.nursery_end
        {
            vm.state.nursery_ptr = next;
            vm.heap.nursery_ptr = next;
            let fproto = vm.roots.intrinsics.function_proto;
            unsafe {
                let cell = vm.state.cage_base.add(off as usize) as *mut ibex_heap::NativeFnCell;
                (*cell).header = CellHeader::new(CellKind::NativeFn, 0, 0, builtin_id);
                (*cell).proto = fproto;
                (*cell).bound_cap = bound_cap;
                (*cell).props = HeapPtr32::NULL;
                (*cell).name_str = name_ptr;
            }
            return Ok(HeapPtr32::new(off));
        }
    }
    let mut scope = vm.root_scope();
    let h_name = scope.root(Value::from_string(name_ptr));
    let ptr = scope.vm().alloc_gc(core::mem::size_of::<ibex_heap::NativeFnCell>())?;
    let name_live = scope.get_ptr(h_name);
    let vm = scope.vm();
    let fproto = vm.roots.intrinsics.function_proto;
    unsafe {
        let cell = vm.heap.ptr_to_raw(ptr) as *mut ibex_heap::NativeFnCell;
        (*cell).header = CellHeader::new(CellKind::NativeFn, 0, 0, builtin_id);
        (*cell).proto = fproto;
        (*cell).bound_cap = bound_cap;
        (*cell).props = HeapPtr32::NULL;
        (*cell).name_str = name_live;
    }
    Ok(ptr)
}

/// Freeze an intrinsic object/function recursively with `FLAG_FROZEN | FLAG_IMMUTABLE_PROTO`
/// on cell headers AND `SHAPE_FLAG_IMMUTABLE_PROTO | SHAPE_FLAG_FROZEN` on shapes, including
/// all reachable `[[Prototype]]` ancestors and accessors.
///
/// @ref LLP 0006.005#phase-0-prerequisites-two-live-lockdown-gaps-in-ibex3-fix-first — header freeze on intrinsics
pub fn freeze_intrinsic(vm: &mut Vm, ptr: HeapPtr32) {
    crate::lockdown::freeze_intrinsic(vm, ptr);
}

#[inline]
pub(crate) fn insert_pic(pic: &mut crate::abi::Pic4, entry: crate::abi::PicEntry) {
    for e in &mut pic.entries {
        if e.shape_id == entry.shape_id || e.shape_id == 0 {
            *e = entry;
            return;
        }
    }
}

#[inline(always)]
pub fn to_int32(n: f64) -> i32 {
    crate::simd::to_int32(n)
}

/// Shared own property names list (including non-enumerable) for `Object.getOwnPropertyNames`.
pub fn collect_own_property_names_impl(vm: &Vm, target: Value) -> Vec<String> {
    let mut out = Vec::new();
    if target.is_string() {
        let s = unsafe { crate::string::heap_string_to_rust(&vm.heap, target.as_ptr().unwrap()) };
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
            let len = crate::array::array_len(vm, ptr);
            for i in 0..len {
                if crate::array::array_has(vm, ptr, i) {
                    out.push(i.to_string());
                }
            }
            out.push("length".to_owned());
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props };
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
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::TypedArrayCell) };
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
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell)).props };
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
            let props = crate::object_es2024::aux_props_of(vm, ptr);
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
            let props = crate::object_es2024::aux_props_of(vm, ptr);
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

/// Content-hashed bucket index for string-keyed `by_val_get` / `by_val_put` caches,
/// matching `inline_by_val_str_slot` in `dispatch_fast_inline.h`.
#[inline]
pub(crate) fn by_val_str_slot(vm: &Vm, sh: u32, key_ptr: HeapPtr32) -> usize {
    let kp = key_ptr.raw();
    let (raw, is_two_byte, _, cached_hash) =
        unsafe { crate::string::string_parts(&vm.heap, key_ptr) };
    let kh = if !is_two_byte {
        if cached_hash != 0 {
            cached_hash
        } else if raw.len() <= 64 {
            crate::string::fnv1a_bytes(raw)
        } else {
            (kp >> 3) ^ kp
        }
    } else {
        (kp >> 3) ^ kp
    };
    ((sh.wrapping_mul(2654435761) ^ kh.wrapping_mul(40503)) & 1023) as usize
}
