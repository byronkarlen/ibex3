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
        && (e.kind_epoch & 0xff) != crate::abi::PIC_COLL_SIZE
        && (e.shape_id < 0x8000_0000
            || e.shape_id < 0xFFFF_FF00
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
    let has_any_idx = |sh: u32| {
        vm.shapes.own_keys_in_order(sh).into_iter().any(|(k, _)| {
            crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(k)).is_some()
        })
    };
    if !has_any_idx(ap_sh) && !has_any_idx(op_sh) {
        vm.state.array_push_clean_epoch = ep;
        vm.state.array_ctor = vm.roots.intrinsics.array_ctor;
        vm.state.array_ctor_slot = compute_array_slice_ctor_slot(vm, ap_sh);
    }
}

/// Verify `Array.prototype.constructor` (own data prop == `array_ctor`) and
/// `Array[Symbol.species]` (intrinsic `ReturnThisSpecies` getter on `IS_PROTO` props)
/// so C/Rust `Array.prototype.slice` fast paths preserve ES2024 §10.4.2.3 `ArraySpeciesCreate`.
///
/// @ref LLP 0007.016#24-c--dense-rust-fast-paths-for-arrayprototypeslice--arrayprototypeshift-dispatch_fast_extrac-array_genericrs-pic_cachers-intrinsicsrs — sound ArraySpeciesCreate verification
fn compute_array_slice_ctor_slot(vm: &mut Vm, ap_sh: u32) -> u32 {
    let a_spread = vm.roots.atoms.intern_symbol(crate::collections::SYM_IS_CONCAT_SPREADABLE);
    let op_sh = unsafe { (*(vm.heap.ptr_to_raw(vm.roots.intrinsics.object_proto) as *const ObjectCell)).header.extra };
    if vm.shapes.lookup(ap_sh, a_spread).is_some() || vm.shapes.lookup(op_sh, a_spread).is_some() {
        return u32::MAX;
    }
    let a_ctor = vm.roots.atoms.intern("constructor");
    let Some(cd) = vm.shapes.lookup(ap_sh, a_ctor) else {
        return u32::MAX;
    };
    if (cd.attrs & crate::shape::PROP_ACCESSOR) != 0 {
        return u32::MAX;
    }
    if cd.slot >= 256 {
        return u32::MAX;
    }
    let ac = vm.roots.intrinsics.array_ctor;
    if ac.is_null() {
        return u32::MAX;
    }
    let (ac_proto, ac_props) = unsafe {
        let nf = &*(vm.heap.ptr_to_raw(ac) as *const ibex_heap::NativeFnCell);
        (nf.proto, nf.props)
    };
    if ac_proto != vm.roots.intrinsics.function_proto || ac_props.is_null() {
        return u32::MAX;
    }
    let ac_sh = unsafe { (*(vm.heap.ptr_to_raw(ac_props) as *const ObjectCell)).header.extra };
    if !vm.shapes.is_proto(ac_sh) {
        return u32::MAX;
    }
    let a_spec = vm.roots.atoms.intern_symbol(crate::collections::SYM_SPECIES);
    let Some(sd) = vm.shapes.lookup(ac_sh, a_spec) else {
        return u32::MAX;
    };
    if (sd.attrs & crate::shape::PROP_ACCESSOR) == 0 {
        return u32::MAX;
    }
    let pair_val = crate::object::read_own_slot(vm, ac_props, sd.slot);
    let (getter, _) = crate::descriptor::read_accessor_pair(vm, pair_val);
    if !getter.is_object() {
        return u32::MAX;
    }
    let ghdr = unsafe { *(vm.heap.ptr_to_raw(getter.as_ptr().unwrap()) as *const ibex_heap::CellHeader) };
    if ghdr.kind() == Some(ibex_heap::CellKind::NativeFn)
        && ghdr.extra == crate::builtins::BuiltinId::ReturnThisSpecies as u32
    {
        cd.slot
    } else {
        u32::MAX
    }
}

/// Record a validated `Object.assign(dst, src)` shape transition in `vm.assign_cache` (`LLP 0007.016` §2.3).
///
/// @ref LLP 0007.016#23-c-fast-path-for-objectassign-abirs-dispatch_abih-dispatch_fast_extrac-object_fastrs-vmrs-realm_templaters — populate assign_cache
#[inline]
pub(crate) fn record_object_assign_cache(
    vm: &mut Vm,
    dst_shape: u32,
    src_shape: u32,
    out_shape: u32,
    count: u32,
    dst_slots: [u8; 8],
) {
    if count == 0 || count > 8 {
        return;
    }
    let idx = ((dst_shape.wrapping_mul(2654435761) ^ src_shape.wrapping_mul(40503)) & 63) as usize;
    vm.caches_dirty |= 256;
    vm.assign_cache[idx] = crate::abi::ObjectAssignEntry {
        dst_shape,
        src_shape,
        out_shape,
        epoch_count: ((vm.shapes.proto_epoch & 0x00ff_ffff) << 8) | (count & 0xff),
        dst_slots,
    };
}

/// Pre-check whether `Object.assign(dst, src)` is eligible to populate `vm.assign_cache` after its loop.
#[inline]
pub(crate) fn assign_cache_precheck(
    vm: &mut Vm,
    tgt_val: Value,
    src_ptr: HeapPtr32,
    src_sh: u32,
    clone_eligible: bool,
) -> Option<(u32, u32, usize)> {
    let prop_count = vm.shapes.get(src_sh).prop_count as usize;
    if !clone_eligible || prop_count == 0 || prop_count > 8 || !tgt_val.is_object() {
        return None;
    }
    let tgt_ptr = tgt_val.as_ptr().unwrap();
    let tgt_hdr = unsafe { *(vm.heap.ptr_to_raw(tgt_ptr) as *const ibex_heap::CellHeader) };
    let src_ov_null = unsafe { (*(vm.heap.ptr_to_raw(src_ptr) as *const ObjectCell)).overflow.is_null() };
    if !src_ov_null
        || tgt_hdr.kind() != Some(ibex_heap::CellKind::Object)
        || tgt_hdr.is_frozen_cell()
        || vm.shapes.is_dict(tgt_hdr.extra)
        || vm.shapes.has_accessor(tgt_hdr.extra)
        || crate::es2024_ops::boxed_string_indices(vm, tgt_val).is_some()
    {
        return None;
    }
    let tgt_proto = unsafe { (*(vm.heap.ptr_to_raw(tgt_ptr) as *const ObjectCell)).proto };
    if (tgt_proto == vm.roots.intrinsics.object_proto || tgt_proto.is_null())
        && crate::object_fast::is_obj_proto_assign_clean(vm)
    {
        Some((tgt_hdr.extra, vm.shapes.proto_epoch, prop_count))
    } else {
        None
    }
}

/// Post-loop recording of a non-empty `Object.assign(dst, src)` transition into `vm.assign_cache`.
#[inline]
pub(crate) fn assign_cache_postrecord(
    vm: &mut Vm,
    pre: Option<(u32, u32, usize)>,
    tgt_ptr: HeapPtr32,
    src_sh: u32,
    n_str: usize,
    n_sym: usize,
) {
    let Some((dst_sh_before, epoch_before, prop_count)) = pre else {
        return;
    };
    if vm.shapes.proto_epoch != epoch_before {
        return;
    }
    let out_sh = unsafe { (*(vm.heap.ptr_to_raw(tgt_ptr) as *const ObjectCell)).header.extra };
    if vm.shapes.is_dict(out_sh) || vm.shapes.has_accessor(out_sh) {
        return;
    }
    let mut dst_slots = [0u8; 8];
    let mut mapped = 0usize;
    for k in 0..(n_str + n_sym) {
        let (atom, slot) = {
            let c = vm.shapes.get(src_sh).enum_cache.as_ref().unwrap();
            if k < n_str { c.str_keys[k] } else { c.sym_keys[k - n_str] }
        };
        if (slot as usize) >= prop_count {
            return;
        }
        let Some(d) = vm.shapes.lookup(out_sh, atom) else {
            return;
        };
        if d.slot >= 255 || (d.attrs & crate::shape::PROP_ACCESSOR) != 0 {
            return;
        }
        dst_slots[slot as usize] = d.slot as u8;
        mapped += 1;
    }
    if mapped == prop_count {
        record_object_assign_cache(vm, dst_sh_before, src_sh, out_sh, prop_count as u32, dst_slots);
    }
}

/// Dense-storage Rust fast path for `Array.prototype.shift` (handles `len > 64` and warms `array_push_clean_epoch`).
///
/// @ref LLP 0007.016#24-c--dense-rust-fast-paths-for-arrayprototypeslice--arrayprototypeshift-dispatch_fast_extrac-array_genericrs-pic_cachers-intrinsicsrs — dense Array.prototype.shift
pub(crate) fn try_fast_array_shift(vm: &mut Vm, this_val: Value) -> Result<Option<Value>, Value> {
    refresh_array_push_clean_epoch(vm);
    if !this_val.is_object() || vm.state.array_push_clean_epoch != vm.shapes.proto_epoch {
        return Ok(None);
    }
    let ptr = this_val.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const ibex_heap::CellHeader) };
    if hdr.kind() != Some(ibex_heap::CellKind::Array)
        || (hdr.meta & (ibex_heap::FLAG_FROZEN | ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS)) != 0
    {
        return Ok(None);
    }
    let (proto, storage, props) = unsafe {
        let a = &*(raw as *const ibex_heap::ArrayCell);
        (a.proto, a.storage, a.props)
    };
    if !props.is_null() || proto != vm.roots.intrinsics.array_proto {
        return Ok(None);
    }
    let len = hdr.extra as usize;
    if len == 0 {
        return Ok(Some(Value::UNDEFINED));
    }
    if storage.is_null() {
        return Ok(None);
    }
    if len >= 1024 {
        vm.charge_runtime_fuel((len as u64) / 4).map_err(|_| Value::UNDEFINED)?;
    }
    let ek = hdr.aux();
    let st_raw = vm.heap.ptr_to_raw(storage);
    if ek == ibex_heap::ElementsKind::PackedDouble as u16 {
        let da = unsafe { &mut *(st_raw as *mut ibex_heap::DoubleArrayCell) };
        if (da.len as usize) < len {
            return Ok(None);
        }
        let ds = unsafe {
            core::slice::from_raw_parts_mut(
                st_raw.add(core::mem::size_of::<ibex_heap::DoubleArrayCell>()) as *mut f64,
                len,
            )
        };
        let first = ds[0];
        if len > 1 {
            ds.copy_within(1..len, 0);
        }
        da.len = (len - 1) as u32;
        unsafe { (*(raw as *mut ibex_heap::ArrayCell)).header.extra = (len - 1) as u32 };
        return Ok(Some(Value::from_f64(first)));
    }
    if ek == ibex_heap::ElementsKind::PackedValues as u16
        || ek == ibex_heap::ElementsKind::HoleyValues as u16
    {
        let sva = unsafe { &mut *(st_raw as *mut ibex_heap::SmallValueArrayCell) };
        if (sva.len as usize) < len {
            return Ok(None);
        }
        let ss = unsafe {
            core::slice::from_raw_parts_mut(
                st_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                    as *mut ibex_value::SmallValue,
                len,
            )
        };
        if ek == ibex_heap::ElementsKind::HoleyValues as u16
            && ss.contains(&ibex_value::SmallValue::EMPTY)
        {
            return Ok(None);
        }
        let first = vm.unpack_small_value(ss[0]);
        if len > 1 {
            ss.copy_within(1..len, 0);
        }
        ss[len - 1] = ibex_value::SmallValue::EMPTY;
        sva.len = (len - 1) as u32;
        unsafe { (*(raw as *mut ibex_heap::ArrayCell)).header.extra = (len - 1) as u32 };
        return Ok(Some(first));
    }
    Ok(None)
}

#[inline]
fn clamp_slice_f64(n: f64, len: usize) -> usize {
    if n.is_nan() || n == 0.0 {
        0
    } else if n.is_infinite() {
        if n.is_sign_negative() { 0 } else { len }
    } else {
        let t = n.trunc();
        if t < 0.0 {
            let s = (len as f64) + t;
            if s <= 0.0 { 0 } else { s as usize }
        } else if t >= len as f64 {
            len
        } else {
            t as usize
        }
    }
}

/// Dense-storage Rust fast path for `Array.prototype.slice` (handles `count > 64` and warms species state).
///
/// @ref LLP 0007.016#24-c--dense-rust-fast-paths-for-arrayprototypeslice--arrayprototypeshift-dispatch_fast_extrac-array_genericrs-pic_cachers-intrinsicsrs — dense Array.prototype.slice
pub(crate) fn try_fast_array_slice(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Option<Value>, Value> {
    refresh_array_push_clean_epoch(vm);
    if !this_val.is_object()
        || args.len() > 2
        || vm.state.array_push_clean_epoch != vm.shapes.proto_epoch
        || vm.state.array_ctor_slot >= 256
    {
        return Ok(None);
    }
    let ap = vm.roots.intrinsics.array_proto;
    let ctor_live = crate::object::read_own_slot(vm, ap, vm.state.array_ctor_slot);
    if ctor_live != Value::from_object(vm.roots.intrinsics.array_ctor) {
        return Ok(None);
    }
    let ptr = this_val.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const ibex_heap::CellHeader) };
    if hdr.kind() != Some(ibex_heap::CellKind::Array)
        || (hdr.meta & (ibex_heap::FLAG_FROZEN | ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS)) != 0
    {
        return Ok(None);
    }
    let (proto, storage, props) = unsafe {
        let a = &*(raw as *const ibex_heap::ArrayCell);
        (a.proto, a.storage, a.props)
    };
    if !props.is_null() || proto != ap {
        return Ok(None);
    }
    let len = hdr.extra as usize;
    let a0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let a1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let start = if a0.is_undefined() {
        0
    } else if let Some(n) = a0.as_f64() {
        clamp_slice_f64(n, len)
    } else {
        return Ok(None);
    };
    let end = if a1.is_undefined() {
        len
    } else if let Some(n) = a1.as_f64() {
        clamp_slice_f64(n, len)
    } else {
        return Ok(None);
    };
    let count = end.saturating_sub(start);
    if count == 0 {
        let out = crate::array::alloc_array(vm, 0, ibex_heap::ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Some(Value::from_object(out)));
    }
    if storage.is_null() {
        return Ok(None);
    }
    let ek = hdr.aux();
    let st_raw = vm.heap.ptr_to_raw(storage);
    let is_dbl = ek == ibex_heap::ElementsKind::PackedDouble as u16;
    if is_dbl {
        let da_len = unsafe { (*(st_raw as *const ibex_heap::DoubleArrayCell)).len as usize };
        if end > da_len {
            return Ok(None);
        }
    } else if ek == ibex_heap::ElementsKind::PackedValues as u16
        || ek == ibex_heap::ElementsKind::HoleyValues as u16
    {
        let sv_len = unsafe { (*(st_raw as *const ibex_heap::SmallValueArrayCell)).len as usize };
        if end > sv_len {
            return Ok(None);
        }
        if ek == ibex_heap::ElementsKind::HoleyValues as u16 {
            let ss = unsafe {
                core::slice::from_raw_parts(
                    st_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                        as *const ibex_value::SmallValue,
                    end,
                )
            };
            if ss[start..end].contains(&ibex_value::SmallValue::EMPTY) {
                return Ok(None);
            }
        }
    } else {
        return Ok(None);
    }
    if count >= 1024 {
        vm.charge_runtime_fuel((count as u64) / 4).map_err(|_| Value::UNDEFINED)?;
    }
    let mut scope = vm.root_scope();
    let h_src = scope.root(this_val);
    let out_kind = if is_dbl {
        ibex_heap::ElementsKind::PackedDouble
    } else {
        ibex_heap::ElementsKind::PackedValues
    };
    let out_arr = crate::array::alloc_array(scope.vm(), count, out_kind)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let src_live = scope.get_ptr(h_src);
    let vm = scope.vm();
    let src_st = unsafe { (*(vm.heap.ptr_to_raw(src_live) as *const ibex_heap::ArrayCell)).storage };
    let out_st = unsafe { (*(vm.heap.ptr_to_raw(out_arr) as *const ibex_heap::ArrayCell)).storage };
    if is_dbl {
        unsafe {
            let s_raw = vm.heap.ptr_to_raw(src_st);
            let d_raw = vm.heap.ptr_to_raw(out_st);
            let src_sl = core::slice::from_raw_parts(
                s_raw.add(core::mem::size_of::<ibex_heap::DoubleArrayCell>()) as *const f64,
                end,
            );
            let dst_sl = core::slice::from_raw_parts_mut(
                d_raw.add(core::mem::size_of::<ibex_heap::DoubleArrayCell>()) as *mut f64,
                count,
            );
            dst_sl.copy_from_slice(&src_sl[start..end]);
            (*(d_raw as *mut ibex_heap::DoubleArrayCell)).len = count as u32;
            (*(vm.heap.ptr_to_raw(out_arr) as *mut ibex_heap::ArrayCell)).header.extra = count as u32;
        }
    } else {
        unsafe {
            let s_raw = vm.heap.ptr_to_raw(src_st);
            let d_raw = vm.heap.ptr_to_raw(out_st);
            let src_sl = core::slice::from_raw_parts(
                s_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                    as *const ibex_value::SmallValue,
                end,
            );
            let dst_sl = core::slice::from_raw_parts_mut(
                d_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                    as *mut ibex_value::SmallValue,
                count,
            );
            dst_sl.copy_from_slice(&src_sl[start..end]);
            (*(d_raw as *mut ibex_heap::SmallValueArrayCell)).len = count as u32;
            (*(vm.heap.ptr_to_raw(out_arr) as *mut ibex_heap::ArrayCell)).header.extra = count as u32;
        }
        if !vm.heap.is_nursery(out_st) {
            let d_raw = vm.heap.ptr_to_raw(out_st);
            for i in 0..count {
                let sv = unsafe {
                    *(d_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                        as *const ibex_value::SmallValue)
                        .add(i)
                };
                vm.heap.write_barrier_sv(out_st, sv);
            }
        }
    }
    Ok(Some(Value::from_object(out_arr)))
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
            || kind == crate::abi::PIC_ADD_INLINE
            || kind == crate::abi::PIC_ADD_OVERFLOW)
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
        && desc.slot < 0x10000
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
    let p = if let Some(u16s) = vm.roots.atoms.get_utf16(atom) {
        let units = u16s.to_vec();
        vm.alloc_utf16(&units)?
    } else {
        let s = vm.roots.atoms.get_str(atom).to_owned();
        vm.alloc_str(&s)?
    };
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
                if vm.iter_obj_shape != 0 && hdr.extra == vm.iter_obj_shape {
                    // @ref LLP 0007.018#21-iterator-symboliterator-synthetic-shapes-multi-arg-objectassign--stringprototypevalueof-dispatchc-pic_cachers-dispatch_fast_extrac-dispatch_fast_w16c-dispatch_nativec — per-prototype synthetic shape for iter_obj_shape
                    let iproto =
                        unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).proto }.raw();
                    let k = tmp.entries[0].kind_epoch & 0xff;
                    if iproto != 0
                        && iproto < 0x4000_0000
                        && (k == crate::abi::PIC_PROTO_INLINE
                            || k == crate::abi::PIC_PROTO_OVERFLOW
                            || k == crate::abi::PIC_ABSENT)
                    {
                        let mut e = tmp.entries[0];
                        e.shape_id = 0x8000_0000u32 | iproto;
                        record_mega_get_key_impl(vm, ktag, e);
                    }
                } else {
                    record_mega_get_key_impl(vm, ktag, tmp.entries[0]);
                }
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
            let expected = if hdr.kind() == Some(CellKind::Map) { vm.roots.intrinsics.map_proto } else { vm.roots.intrinsics.set_proto };
            if props.is_null() && !proto.is_null() && (proto == expected || proto.raw() < 0x3fff_ff00) {
                let mut tmp = crate::abi::Pic4::default();
                let res = crate::object::get_prop_with_ic(vm, obj, atom, Some(&mut tmp));
                if vm.shapes.proto_epoch == epoch_before {
                    // @ref LLP 0007.023#22-mapset-subclass-symbol-mega_get-recording--by_val_put-4k-mask-fix-pic_cachers-modules_rtrs — Map/Set subclass synthetic mega_get
                    let mut e = tmp.entries[0];
                    if proto == expected { record_mega_get_key_impl(vm, ktag, e); }
                    else if matches!(e.kind_epoch & 0xff, crate::abi::PIC_PROTO_INLINE | crate::abi::PIC_PROTO_OVERFLOW | crate::abi::PIC_ABSENT) {
                        e.shape_id = 0xC000_0000u32 | proto.raw();
                        record_mega_get_key_impl(vm, ktag, e);
                    }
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

/// Lossless own property key representation preserving unpaired UTF-16 surrogates via `Atom(u32)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OwnPropKey {
    Atom(u32),
    Str(String),
}

impl OwnPropKey {
    #[inline]
    pub fn to_str_cell(&self, vm: &mut Vm) -> Result<HeapPtr32, ibex_heap::OutOfMemory> {
        match self {
            Self::Atom(a) => vm.get_atom_str_cell(*a),
            Self::Str(s) => vm.alloc_str(s),
        }
    }

    #[inline]
    pub fn to_atom(&self, atoms: &mut crate::string::AtomTable) -> u32 {
        match self {
            Self::Atom(a) => *a,
            Self::Str(s) => atoms.intern(s),
        }
    }

    #[inline]
    pub fn as_str<'a>(&'a self, atoms: &'a crate::string::AtomTable) -> &'a str {
        match self {
            Self::Atom(a) => atoms.get_str(*a),
            Self::Str(s) => s.as_str(),
        }
    }

    #[inline]
    fn matches_key(&self, atoms: &crate::string::AtomTable, other: &Self) -> bool {
        match (self, other) {
            (Self::Atom(a), Self::Atom(b)) => a == b,
            (Self::Str(a), Self::Str(b)) => a == b,
            (Self::Atom(a), Self::Str(s)) | (Self::Str(s), Self::Atom(a)) => {
                atoms.get_utf16(*a).is_none() && atoms.get_str(*a) == s
            }
        }
    }
}

/// Shared own property names list (including non-enumerable) for `Object.getOwnPropertyNames`.
pub fn collect_own_property_names_impl(vm: &Vm, target: Value) -> Vec<OwnPropKey> {
    let mut out = Vec::new();
    if target.is_string() {
        let (_, _, n, _) = unsafe { crate::string::string_parts(&vm.heap, target.as_ptr().unwrap()) };
        for i in 0..(n as usize) {
            out.push(OwnPropKey::Str(i.to_string()));
        }
        out.push(OwnPropKey::Str("length".to_owned()));
        return out;
    }
    if !target.is_object() {
        return out;
    }
    let ptr = target.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    let push_atom_dedup = |out: &mut Vec<OwnPropKey>, atom: u32| {
        let k = OwnPropKey::Atom(atom);
        if !out.iter().any(|e| e.matches_key(&vm.roots.atoms, &k)) {
            out.push(k);
        }
    };
    match hdr.kind() {
        Some(CellKind::Object) => {
            if let Some((_, indices)) = crate::es2024_ops::boxed_string_indices(vm, target) {
                for i in indices {
                    out.push(OwnPropKey::Str(i.to_string()));
                }
            }
            let keys = crate::descriptor::order_own_prop_keys(
                &vm.roots.atoms,
                vm.shapes.own_keys_in_order(hdr.extra),
            );
            for (atom, _) in keys {
                if !vm.roots.atoms.is_hidden_atom(atom) {
                    out.push(OwnPropKey::Atom(atom));
                }
            }
        }
        Some(CellKind::Array) => {
            let len = crate::array::array_len(vm, ptr);
            for i in 0..len {
                if crate::array::array_has(vm, ptr, i) {
                    out.push(OwnPropKey::Str(i.to_string()));
                }
            }
            out.push(OwnPropKey::Str("length".to_owned()));
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                for (atom, _) in crate::descriptor::order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps)) {
                    if !vm.roots.atoms.is_hidden_atom(atom) { push_atom_dedup(&mut out, atom); }
                }
            }
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::TypedArrayCell) };
            for i in 0..crate::typed_array::typed_array_effective_len(vm, ta) {
                out.push(OwnPropKey::Str(i.to_string()));
            }
            if !ta.props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(ta.props) as *const ObjectCell)).header.extra };
                for (atom, _) in crate::descriptor::order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps)) {
                    if !vm.roots.atoms.is_hidden_atom(atom) { push_atom_dedup(&mut out, atom); }
                }
            }
        }
        Some(CellKind::RegExp) => {
            out.push(OwnPropKey::Str("lastIndex".to_owned()));
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell)).props };
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                for (atom, _) in crate::descriptor::order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps)) {
                    if !vm.roots.atoms.is_hidden_atom(atom) { push_atom_dedup(&mut out, atom); }
                }
            }
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            let props = crate::object_es2024::aux_props_of(vm, ptr);
            let mut rest = Vec::new();
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                for (atom, _) in crate::descriptor::order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps)) {
                    if !vm.roots.atoms.is_hidden_atom(atom) {
                        if vm.roots.atoms.get_utf16(atom).is_none()
                            && crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(atom)).is_some()
                        {
                            out.push(OwnPropKey::Atom(atom));
                        } else {
                            rest.push(OwnPropKey::Atom(atom));
                        }
                    }
                }
            }
            let k_len = OwnPropKey::Str("length".to_owned());
            if crate::descriptor::fn_implicit_is_present(vm, ptr, vm.wk.length)
                && !rest.iter().any(|k| k.matches_key(&vm.roots.atoms, &k_len))
            {
                out.push(k_len);
            }
            let k_name = OwnPropKey::Str("name".to_owned());
            if crate::descriptor::fn_implicit_is_present(vm, ptr, vm.wk.name)
                && !rest.iter().any(|k| k.matches_key(&vm.roots.atoms, &k_name))
            {
                out.push(k_name);
            }
            for k in rest {
                if !out.iter().any(|e| e.matches_key(&vm.roots.atoms, &k)) {
                    out.push(k);
                }
            }
        }
        Some(CellKind::Promise | CellKind::ArrayBuffer) => {
            let props = crate::object_es2024::aux_props_of(vm, ptr);
            if !props.is_null() {
                let ps = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                for (atom, _) in crate::descriptor::order_own_prop_keys(&vm.roots.atoms, vm.shapes.own_keys_in_order(ps)) {
                    if !vm.roots.atoms.is_hidden_atom(atom) { out.push(OwnPropKey::Atom(atom)); }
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
    ((sh.wrapping_mul(2654435761) ^ kh.wrapping_mul(40503)) & 4095) as usize
}

#[inline]
fn insert_by_val_2way(
    table: &mut [crate::abi::ByValEntry; 4096],
    base: usize,
    entry: crate::abi::ByValEntry,
) {
    let e0 = table[base];
    if e0.shape_id == 0 || (e0.shape_id == entry.shape_id && e0.key_str == entry.key_str) {
        table[base] = entry;
    } else {
        let e1 = table[base + 1];
        if e1.shape_id == 0 || (e1.shape_id == entry.shape_id && e1.key_str == entry.key_str) {
            table[base + 1] = entry;
        } else {
            table[base + 1] = e0;
            table[base] = entry;
        }
    }
}

/// Insert into 512x2-way `vm.by_val_get` for a string key (`LLP 0007.016` §2.5).
///
/// @ref LLP 0007.016#25-2-way-dict-aware--proto-aware-by_val_getby_val_put--reflectget-c-fast-path-dispatch_fast_inlineh-dispatch_objincc-dispatch_nativec-dispatch_collc-dispatch_fast_extrac-emit_icrs-pic_cachers-slowrs-proxyrs-shapers-descriptorrs-objectrs — 2-way by_val_get insert
#[inline]
pub(crate) fn record_by_val_get(
    vm: &mut Vm,
    sh: u32,
    key_ptr: HeapPtr32,
    slot_kind: u32,
    new_shape_id: u32,
) {
    let base = by_val_str_slot(vm, sh, key_ptr) & 4094;
    vm.caches_dirty |= 1;
    insert_by_val_2way(
        &mut vm.by_val_get,
        base,
        crate::abi::ByValEntry { shape_id: sh, key_str: key_ptr.raw(), slot_kind, new_shape_id },
    );
}

/// Insert into 512x2-way `vm.by_val_get` for a sentinel raw key (e.g. `0xffff_fffe` for `toStringTag`).
#[inline]
pub(crate) fn record_by_val_get_raw(
    vm: &mut Vm,
    sh: u32,
    key_raw: u32,
    slot_kind: u32,
    new_shape_id: u32,
) {
    let base = ((sh.wrapping_mul(2654435761)
        ^ (((key_raw >> 3) ^ key_raw).wrapping_mul(40503)))
        & 4094) as usize;
    vm.caches_dirty |= 1;
    insert_by_val_2way(
        &mut vm.by_val_get,
        base,
        crate::abi::ByValEntry { shape_id: sh, key_str: key_raw, slot_kind, new_shape_id },
    );
}

/// Insert into 512x2-way `vm.by_val_put` for a string key (`LLP 0007.016` §2.5).
#[inline]
pub(crate) fn record_by_val_put(
    vm: &mut Vm,
    sh: u32,
    key_ptr: HeapPtr32,
    slot_kind: u32,
    new_shape_id: u32,
) {
    let base = by_val_str_slot(vm, sh, key_ptr) & 4094;
    vm.caches_dirty |= 2;
    insert_by_val_2way(
        &mut vm.by_val_put,
        base,
        crate::abi::ByValEntry { shape_id: sh, key_str: key_ptr.raw(), slot_kind, new_shape_id },
    );
}

/// Populate 2-way `by_val_get` from a `get_prop_with_ic` outcome, supporting `PIC_OWN_INLINE`/overflow,
/// `PIC_PROTO_INLINE`, `PIC_ABSENT`, and existing own data slots on dictionary shapes.
#[inline]
pub(crate) fn record_by_val_get_from_pic(
    vm: &mut Vm,
    obj_ptr: HeapPtr32,
    sh: u32,
    key_ptr: HeapPtr32,
    atom: u32,
    e: crate::abi::PicEntry,
) {
    if vm.shapes.is_dict(sh) {
        if atom != vm.wk.proto_key {
            if let Some(desc) = vm.shapes.lookup(sh, atom) {
                if (desc.attrs & crate::shape::PROP_ACCESSOR) == 0 && desc.slot <= 0x00ff_ffff {
                    record_by_val_get(vm, sh, key_ptr, (crate::abi::PIC_OWN_INLINE << 24) | desc.slot, 0);
                }
            } else {
                // @ref LLP 0007.022#22-extensible-dict-pic_absent-in-by_val_get-with-o1-bucket-invalidation-pic_cachers-objectrs-descriptorrs — extensible/frozen dict PIC_ABSENT
                crate::fast_paths_w18::try_record_dict_absent_by_val(vm, obj_ptr, sh, key_ptr, atom);
            }
        }
        return;
    }
    if e.shape_id != sh {
        return;
    }
    let k = e.kind_epoch & 0xff;
    if k == crate::abi::PIC_OWN_INLINE || k == crate::abi::PIC_OWN_OVERFLOW {
        let real_slot = if k == crate::abi::PIC_OWN_INLINE {
            e.slot
        } else {
            e.aux_u32.wrapping_add(e.slot)
        };
        if real_slot <= 0x00ff_ffff {
            record_by_val_get(vm, sh, key_ptr, (crate::abi::PIC_OWN_INLINE << 24) | real_slot, 0);
        }
    } else if k == crate::abi::PIC_PROTO_INLINE && e.slot <= 0x00ff_ffff && e.aux_u32 != 0 {
        record_by_val_get(vm, sh, key_ptr, (crate::abi::PIC_PROTO_INLINE << 24) | e.slot, e.aux_u32);
    } else if k == crate::abi::PIC_PROTO_OVERFLOW && e.aux_u32 != 0 {
        let h_icap = unsafe { (*(vm.heap.cage_base().add(e.aux_u32 as usize) as *const ibex_heap::CellHeader)).aux() as u32 };
        let rsl = h_icap.wrapping_add(e.slot);
        if rsl <= 0x00ff_ffff {
            record_by_val_get(vm, sh, key_ptr, (crate::abi::PIC_PROTO_OVERFLOW << 24) | rsl, e.aux_u32);
        }
    } else if k == crate::abi::PIC_ABSENT {
        record_by_val_get(vm, sh, key_ptr, crate::abi::PIC_ABSENT << 24, 0);
    }
}

/// Populate 2-way `by_val_put` from a `put_prop_with_ic` outcome, including existing writable own
/// data slots on dictionary shapes.
#[inline]
pub(crate) fn record_by_val_put_from_pic(
    vm: &mut Vm,
    sh: u32,
    key_ptr: HeapPtr32,
    atom: u32,
    _inline_cap: u32,
    e: crate::abi::PicEntry,
) {
    if vm.shapes.is_dict(sh) {
        if atom != vm.wk.proto_key
            && !vm.shapes.is_frozen(sh)
            && !vm.shapes.is_proto(sh)
            && let Some(desc) = vm.shapes.lookup(sh, atom)
            && (desc.attrs & crate::shape::PROP_ACCESSOR) == 0
            && (desc.attrs & crate::shape::PROP_WRITABLE) != 0
            && desc.slot <= 0x007f_ffff
        {
            record_by_val_put(vm, sh, key_ptr, (crate::abi::PIC_OWN_INLINE << 24) | desc.slot, 0);
        }
        return;
    }
    let kind = e.kind_epoch & 0xff;
    if e.shape_id == sh {
        if kind == crate::abi::PIC_OWN_INLINE || kind == crate::abi::PIC_OWN_OVERFLOW {
            let real_slot = if kind == crate::abi::PIC_OWN_INLINE {
                e.slot
            } else {
                e.aux_u32.wrapping_add(e.slot)
            };
            if real_slot <= 0x007f_ffff {
                record_by_val_put(vm, sh, key_ptr, (crate::abi::PIC_OWN_INLINE << 24) | real_slot, 0);
            }
        } else if (kind == crate::abi::PIC_ADD_INLINE || kind == crate::abi::PIC_ADD_OVERFLOW)
            && e.slot <= 0x007f_ffff
        {
            record_by_val_put(vm, sh, key_ptr, (kind << 24) | e.slot, e.aux_u32);
        }
    }
}

/// Fast `Reflect.get(target, key[, receiver])` on plain `ObjectCell` + string key that also
/// populates 2-way `by_val_get` for subsequent C fast-path hits (`LLP 0007.016` §2.5).
#[inline]
pub(crate) fn try_reflect_get_fast_and_cache(
    vm: &mut Vm,
    target: Value,
    key: Value,
    recv: Value,
) -> Option<Result<Value, Value>> {
    if !key.is_string() {
        return None;
    }
    let ptr = target.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::CellHeader) };
    if hdr.kind() == Some(ibex_heap::CellKind::Closure) {
        let (c_proto, c_props) = unsafe { let c = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ClosureCell); (c.proto, c.props) };
        if c_proto != vm.roots.intrinsics.function_proto
            || crate::es2024_ops::closure_async_gen_flags(vm, ptr) != (false, false)
        {
            return None;
        }
        let atom = crate::collections::prop_key_to_atom(vm, key);
        if vm.roots.atoms.is_oom() || vm.sync_atom_aux_bytes().is_err() {
            return Some(Err(vm.make_range_error("Out of memory")));
        }
        if atom == vm.wk.length || atom == vm.wk.name || atom == vm.wk.prototype || atom == vm.wk.proto_key { return None; }
        let key_ptr = key.as_ptr().unwrap();
        let (cache_sh, absent_tag) = if c_props.is_null() {
            (crate::abi::SYNTH_SHAPE_FUNCTION, 0u32)
        } else {
            let p_sh = unsafe { (*(vm.heap.ptr_to_raw(c_props) as *const ObjectCell)).header.extra };
            if let Some(desc) = vm.shapes.lookup(p_sh, atom) {
                if (desc.attrs & crate::shape::PROP_ACCESSOR) != 0 { return None; }
                let val = crate::object::read_own_slot(vm, c_props, desc.slot);
                if desc.slot <= 0x00ff_ffff { record_by_val_get(vm, p_sh, key_ptr, (crate::abi::PIC_OWN_INLINE << 24) | desc.slot, 0); }
                return Some(Ok(val));
            }
            if vm.shapes.is_dict(p_sh) { return None; }
            (p_sh, 1u32)
        };
        let (fp, op) = (vm.roots.intrinsics.function_proto, vm.roots.intrinsics.object_proto);
        let (fp_hdr, fp_pr, op_hdr, op_pr) = unsafe {
            let (f, o) = (&*(vm.heap.ptr_to_raw(fp) as *const ObjectCell), &*(vm.heap.ptr_to_raw(op) as *const ObjectCell));
            (f.header, f.proto, o.header, o.proto)
        };
        if fp_pr != op || !op_pr.is_null() { return None; }
        for (hp, hhdr) in [(fp, fp_hdr), (op, op_hdr)] {
            if let Some(d) = vm.shapes.lookup(hhdr.extra, atom) {
                if (d.attrs & crate::shape::PROP_ACCESSOR) != 0 { return None; }
                let val = crate::object::read_own_slot(vm, hp, d.slot);
                if c_props.is_null() && d.slot < hhdr.aux() as u32 && d.slot <= 0x00ff_ffff && !vm.shapes.is_dict(hhdr.extra) {
                    record_by_val_get(vm, crate::abi::SYNTH_SHAPE_FUNCTION, key_ptr, (crate::abi::PIC_PROTO_INLINE << 24) | d.slot, hp.raw());
                }
                return Some(Ok(val));
            }
        }
        record_by_val_get(vm, cache_sh, key_ptr, crate::abi::PIC_ABSENT << 24, absent_tag);
        return Some(Ok(Value::UNDEFINED));
    }
    if hdr.kind() != Some(ibex_heap::CellKind::Object) {
        return None;
    }
    let (sh, key_ptr, epoch_before) = (hdr.extra, key.as_ptr().unwrap(), vm.shapes.proto_epoch);
    let atom = crate::collections::prop_key_to_atom(vm, key);
    if vm.roots.atoms.is_oom() || vm.sync_atom_aux_bytes().is_err() {
        return Some(Err(vm.make_range_error("Out of memory")));
    }
    if target == recv {
        let mut tmp = crate::abi::Pic4::default();
        let res = crate::object::get_prop_result(vm, target, atom, Some(&mut tmp));
        if res.is_ok() && vm.shapes.proto_epoch == epoch_before {
            record_by_val_get_from_pic(vm, ptr, sh, key_ptr, atom, tmp.entries[0]);
        }
        return Some(res);
    }
    // target != recv: fast-path non-accessor own / plain-proto-chain / absent reads (receiver unused).
    if crate::es2024_ops::boxed_string_key(vm, target, atom).is_some() {
        return None;
    }
    if let Some(desc) = vm.shapes.lookup(sh, atom) {
        if (desc.attrs & crate::shape::PROP_ACCESSOR) != 0 {
            return None;
        }
        let val = crate::object::read_own_slot(vm, ptr, desc.slot);
        if atom != vm.wk.proto_key && desc.slot <= 0x00ff_ffff {
            record_by_val_get(vm, sh, key_ptr, (crate::abi::PIC_OWN_INLINE << 24) | desc.slot, 0);
        }
        return Some(Ok(val));
    }
    let is_dict = vm.shapes.is_dict(sh);
    let mut cur = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).proto };
    for _ in 0..32 {
        if cur.is_null() {
            if !is_dict && atom != vm.wk.proto_key {
                record_by_val_get(vm, sh, key_ptr, crate::abi::PIC_ABSENT << 24, 0);
            }
            return Some(Ok(Value::UNDEFINED));
        }
        let chdr = unsafe { *(vm.heap.ptr_to_raw(cur) as *const ibex_heap::CellHeader) };
        if chdr.kind() != Some(ibex_heap::CellKind::Object)
            || crate::es2024_ops::boxed_string_key(vm, Value::from_object(cur), atom).is_some()
        {
            return None;
        }
        let csh = chdr.extra;
        if let Some(desc) = vm.shapes.lookup(csh, atom) {
            if (desc.attrs & crate::shape::PROP_ACCESSOR) != 0 {
                return None;
            }
            let val = crate::object::read_own_slot(vm, cur, desc.slot);
            // @ref LLP 0007.018#22-pic_add_overflow-dictoverflow-reflectget250--reflectapply254--op_array_push-nursery-growth-abirs-dispatch_abih-objectrs-dispatch_objincc-dispatch_fast_inlineh-dispatch_fast_extrac-dispatch_fast_w16c-pic_cachers-emit_icrs — allow PIC_PROTO_OVERFLOW & dict proto holders
            if (!is_dict || vm.shapes.is_proto(sh))
                && vm.shapes.is_proto(csh)
                && atom != vm.wk.proto_key
                && desc.slot <= 0x00ff_ffff
            {
                let pk = if desc.slot < chdr.aux() as u32 {
                    crate::abi::PIC_PROTO_INLINE
                } else {
                    crate::abi::PIC_PROTO_OVERFLOW
                };
                record_by_val_get(vm, sh, key_ptr, (pk << 24) | desc.slot, cur.raw());
            }
            return Some(Ok(val));
        }
        cur = unsafe { (*(vm.heap.ptr_to_raw(cur) as *const ObjectCell)).proto };
    }
    None
}
