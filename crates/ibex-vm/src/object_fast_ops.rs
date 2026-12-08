//! Fast-path `Object.assign`, own property descriptors, Proxy IC checks, `Object.{keys,values,entries}`, and coercion helpers.

use super::*;

/// Fast `Object.assign(target, src)` when `src` is a plain non-dictionary `ObjectCell`:
/// 1) Empty `target` + default-assignable `src` -> clones `src`'s shape & copies `SmallValue` slots directly.
/// 2) Non-empty `target` -> iterates `ShapeEnumCache` without allocating key `Vec`s.
pub(crate) fn fast_object_assign_object(
    vm: &mut Vm,
    tgt_root: usize,
    src_root: usize,
) -> Result<bool, Value> {
    let src_ptr = vm.root_at(src_root).as_ptr().unwrap();
    let src_hdr = unsafe { *(vm.heap.ptr_to_raw(src_ptr) as *const CellHeader) };
    let src_sh = src_hdr.extra;
    if vm.shapes.is_dict(src_sh) {
        let tgt_val = vm.root_at(tgt_root);
        if !tgt_val.is_object() {
            return Ok(false);
        }
        let tgt_ptr = tgt_val.as_ptr().unwrap();
        let tgt_hdr = unsafe { *(vm.heap.ptr_to_raw(tgt_ptr) as *const CellHeader) };
        if tgt_hdr.kind() != Some(CellKind::Object)
            || tgt_hdr.is_frozen_cell()
            || tgt_hdr.extra != vm.state.empty_shape_id
        {
            return Ok(false);
        }
        let (tgt_proto, tgt_ov_null) = unsafe {
            let c = &*(vm.heap.ptr_to_raw(tgt_ptr) as *const ObjectCell);
            (c.proto, c.overflow.is_null())
        };
        if !tgt_ov_null
            || (tgt_proto != vm.roots.intrinsics.object_proto && !tgt_proto.is_null())
            || !is_obj_proto_assign_clean(vm)
        {
            return Ok(false);
        }
        let pc = vm.shapes.get(src_sh).prop_count as usize;
        if pc > 32 && vm.charge_runtime_fuel((pc / 32) as u64).is_err() {
            return Err(Value::UNDEFINED);
        }
        let Some(prop_count) = vm.shapes.can_clone_dict_for_assign(src_sh) else {
            return Ok(false);
        };
        vm.sync_kernel_aux_bytes()
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let tgt_icap = tgt_hdr.aux() as usize;
        let mut ov_ptr = HeapPtr32::NULL;
        if prop_count > tgt_icap {
            let need_ov = (prop_count - tgt_icap).next_power_of_two().max(4) as u32;
            let ov = vm
                .alloc_gc(sv_array_size(need_ov))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            unsafe {
                let raw = vm.heap.ptr_to_raw(ov);
                let c = raw as *mut SmallValueArrayCell;
                (*c).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, need_ov);
                (*c).len = (prop_count - tgt_icap) as u32;
                (*c).pad = 0;
                let elems = core::slice::from_raw_parts_mut(
                    raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                    need_ov as usize,
                );
                elems.fill(SmallValue::EMPTY);
            }
            ov_ptr = ov;
        }
        let Some((new_sh, _)) = vm.shapes.clone_dict_for_assign(src_sh) else {
            return Ok(false);
        };
        let tgt_live = vm.root_at(tgt_root).as_ptr().unwrap();
        let src_live = vm.root_at(src_root).as_ptr().unwrap();
        let src_icap =
            unsafe { (*(vm.heap.ptr_to_raw(src_live) as *const CellHeader)).aux() as usize };
        unsafe {
            let cage = vm.heap.cage_base();
            let t_raw = cage.add(tgt_live.raw() as usize);
            let t_cell = t_raw as *mut ObjectCell;
            if !ov_ptr.is_null() {
                (*t_cell).overflow = ov_ptr;
            }
            let t_inline = t_raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue;
            let t_ov = if !ov_ptr.is_null() {
                cage.add(ov_ptr.raw() as usize)
                    .add(core::mem::size_of::<SmallValueArrayCell>())
                    as *mut SmallValue
            } else {
                core::ptr::null_mut()
            };
            let s_raw = cage.add(src_live.raw() as usize);
            let s_ov_ptr = (*(s_raw as *const ObjectCell)).overflow;
            let s_inline = s_raw.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue;
            let (s_ov, s_ov_len) = if !s_ov_ptr.is_null() {
                let p = cage.add(s_ov_ptr.raw() as usize);
                let len = (*(p as *const SmallValueArrayCell)).len as usize;
                (p.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue, len)
            } else {
                (core::ptr::null(), 0)
            };
            for i in 0..prop_count {
                let sv = if i < src_icap {
                    *s_inline.add(i)
                } else if !s_ov.is_null() && (i - src_icap) < s_ov_len {
                    *s_ov.add(i - src_icap)
                } else {
                    SmallValue::EMPTY
                };
                if i < tgt_icap {
                    *t_inline.add(i) = sv;
                } else {
                    *t_ov.add(i - tgt_icap) = sv;
                }
            }
            (*t_cell).header.extra = new_sh;
            (*t_cell).header.meta |= ibex_heap::FLAG_OBJ_NON_CONFIG;
        }
        vm.note_dict_shape_growth_no_gc();
        if !ov_ptr.is_null() {
            vm.heap.write_barrier_ptr(tgt_live, ov_ptr);
        }
        let tgt_old = !vm.heap.is_nursery(tgt_live);
        let ov_old = !ov_ptr.is_null() && !vm.heap.is_nursery(ov_ptr);
        if tgt_old || ov_old {
            for i in 0..prop_count {
                let sv = unsafe {
                    let cage = vm.heap.cage_base();
                    if i < tgt_icap {
                        *(cage.add(tgt_live.raw() as usize)
                            .add(core::mem::size_of::<ObjectCell>())
                            as *const SmallValue)
                            .add(i)
                    } else {
                        *(cage.add(ov_ptr.raw() as usize)
                            .add(core::mem::size_of::<SmallValueArrayCell>())
                            as *const SmallValue)
                            .add(i - tgt_icap)
                    }
                };
                if i < tgt_icap && tgt_old {
                    vm.heap.write_barrier_sv(tgt_live, sv);
                } else if i >= tgt_icap && ov_old {
                    vm.heap.write_barrier_sv(ov_ptr, sv);
                }
            }
        }
        return Ok(true);
    }
    ensure_enum_cache_charged(vm, src_sh)?;
    let (all_default, n_str, n_sym) = {
        let cache = vm.shapes.get(src_sh).enum_cache.as_ref().unwrap();
        (
            cache.all_default_assignable,
            cache.str_keys.len(),
            cache.sym_keys.len(),
        )
    };
    let total_keys = n_str.saturating_add(n_sym);
    if total_keys > 32 && vm.charge_runtime_fuel((total_keys / 32) as u64).is_err() {
        return Err(Value::UNDEFINED);
    }
    let clone_sh = if all_default {
        Some(src_sh)
    } else if let Some(orig) = vm.shapes.unfrozen_origin(src_sh) {
        ensure_enum_cache_charged(vm, orig)?;
        if vm.shapes.get(orig).enum_cache.as_ref().unwrap().all_default_assignable {
            Some(orig)
        } else {
            None
        }
    } else {
        None
    };
    let tgt_val = vm.root_at(tgt_root);
    if let Some(target_sh) = clone_sh && tgt_val.is_object() {
        let tgt_ptr = tgt_val.as_ptr().unwrap();
        let tgt_hdr = unsafe { *(vm.heap.ptr_to_raw(tgt_ptr) as *const CellHeader) };
        if tgt_hdr.kind() == Some(CellKind::Object)
            && !tgt_hdr.is_frozen_cell()
            && tgt_hdr.extra == vm.state.empty_shape_id
        {
            let (tgt_proto, tgt_ov_null) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(tgt_ptr) as *const ObjectCell);
                (c.proto, c.overflow.is_null())
            };
            if tgt_ov_null
                && (tgt_proto == vm.roots.intrinsics.object_proto || tgt_proto.is_null())
                && is_obj_proto_assign_clean(vm)
            {
                let prop_count = vm.shapes.get(src_sh).prop_count as usize;
                if prop_count == 0 {
                    return Ok(true);
                }
                let tgt_icap = tgt_hdr.aux() as usize;
                let mut ov_ptr = HeapPtr32::NULL;
                if prop_count > tgt_icap {
                    let need_ov = (prop_count - tgt_icap).next_power_of_two().max(4) as u32;
                    let sz = sv_array_size(need_ov);
                    let ov = if vm.can_nursery_bump()
                        && need_ov <= 64
                        && vm.state.nursery_ptr.checked_add(sz as u32).is_some_and(|n| n <= vm.state.nursery_end)
                    {
                        let off = vm.state.nursery_ptr;
                        vm.state.nursery_ptr = off + sz as u32;
                        vm.heap.nursery_ptr = off + sz as u32;
                        HeapPtr32::new(off)
                    } else {
                        vm.alloc_gc(sz)
                            .map_err(|_| vm.make_range_error("Out of memory"))?
                    };
                    unsafe {
                        // @ref LLP 0007.027#3-settled-design — init fresh cell header via cage_base before ptr_to_raw
                        let raw = vm.heap.cage_base().add(ov.raw() as usize);
                        let c = raw as *mut SmallValueArrayCell;
                        (*c).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, need_ov);
                        (*c).len = (prop_count - tgt_icap) as u32;
                        (*c).pad = 0;
                        let elems = core::slice::from_raw_parts_mut(
                            raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                            need_ov as usize,
                        );
                        elems.fill(SmallValue::EMPTY);
                    }
                    ov_ptr = ov;
                }
                let tgt_live = vm.root_at(tgt_root).as_ptr().unwrap();
                let src_live = vm.root_at(src_root).as_ptr().unwrap();
                let src_icap =
                    unsafe { (*(vm.heap.ptr_to_raw(src_live) as *const CellHeader)).aux() as usize };
                unsafe {
                    let cage = vm.heap.cage_base();
                    let t_raw = cage.add(tgt_live.raw() as usize);
                    let t_cell = t_raw as *mut ObjectCell;
                    if !ov_ptr.is_null() {
                        (*t_cell).overflow = ov_ptr;
                    }
                    let t_inline =
                        t_raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue;
                    let t_ov = if !ov_ptr.is_null() {
                        cage.add(ov_ptr.raw() as usize)
                            .add(core::mem::size_of::<SmallValueArrayCell>())
                            as *mut SmallValue
                    } else {
                        core::ptr::null_mut()
                    };
                    for i in 0..prop_count {
                        let sv = read_own_slot_sv(cage, src_live, src_icap as u32, i as u32);
                        if i < tgt_icap {
                            *t_inline.add(i) = sv;
                        } else {
                            *t_ov.add(i - tgt_icap) = sv;
                        }
                    }
                    (*t_cell).header.extra = target_sh;
                }
                if !ov_ptr.is_null() {
                    vm.heap.write_barrier_ptr(tgt_live, ov_ptr);
                }
                if !vm.heap.is_nursery(tgt_live) {
                    let inline_n = prop_count.min(tgt_icap);
                    for i in 0..inline_n {
                        let sv = unsafe {
                            read_own_slot_sv(vm.heap.cage_base(), tgt_live, tgt_icap as u32, i as u32)
                        };
                        vm.heap.write_barrier_sv(tgt_live, sv);
                    }
                }
                if !ov_ptr.is_null() && !vm.heap.is_nursery(ov_ptr) {
                    for i in tgt_icap..prop_count {
                        let sv = unsafe {
                            read_own_slot_sv(vm.heap.cage_base(), tgt_live, tgt_icap as u32, i as u32)
                        };
                        vm.heap.write_barrier_sv(ov_ptr, sv);
                    }
                }
                if prop_count <= 8 {
                    crate::pic_cache::record_object_assign_cache(
                        vm, vm.state.empty_shape_id, src_sh, target_sh, prop_count as u32, [0, 1, 2, 3, 4, 5, 6, 7],
                    );
                }
                return Ok(true);
            }
        }
    }
    let assign_pre = crate::pic_cache::assign_cache_precheck(
        vm, tgt_val, vm.root_at(src_root).as_ptr().unwrap(), src_sh, clone_sh.is_some(),
    );
    let src_has_acc = vm.shapes.has_accessor(src_sh);
    for k in 0..(n_str + n_sym) {
        let (atom, slot) = {
            let c = vm.shapes.get(src_sh).enum_cache.as_ref().unwrap();
            if k < n_str {
                c.str_keys[k]
            } else {
                c.sym_keys[k - n_str]
            }
        };
        let src_v = vm.root_at(src_root);
        let src_live = src_v.as_ptr().unwrap();
        let cur_sh = unsafe { (*(vm.heap.ptr_to_raw(src_live) as *const ObjectCell)).header.extra };
        let val = if cur_sh == src_sh && !src_has_acc {
            read_own_slot(vm, src_live, slot)
        } else {
            let Some(desc) = vm.shapes.lookup(cur_sh, atom) else {
                continue;
            };
            if (desc.attrs & PROP_ENUMERABLE) == 0 {
                continue;
            }
            crate::descriptor::read_own_prop_value(vm, src_v, src_live, desc)?
        };
        let tgt_live = vm.root_at(tgt_root);
        put_prop_with_ic(vm, tgt_live, atom, val, None)?;
    }
    if assign_pre.is_some() {
        let tgt_ptr = vm.root_at(tgt_root).as_ptr().unwrap();
        crate::pic_cache::assign_cache_postrecord(vm, assign_pre, tgt_ptr, src_sh, n_str, n_sym);
    }
    Ok(true)
}

/// Zero-allocation own property descriptor lookup for Proxy invariant checks & `Reflect.get`.
pub(crate) enum FastOwnProp {
    Absent,
    Data {
        val: Value,
        writable: bool,
        configurable: bool,
    },
    Accessor {
        get: Value,
        set: Value,
        configurable: bool,
    },
    Fallback,
}

#[inline]
pub(crate) fn fast_own_prop_desc(vm: &Vm, target: Value, atom: u32) -> FastOwnProp {
    if !target.is_object() {
        return FastOwnProp::Fallback;
    }
    let ptr = target.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::Object) => {
            let sh = hdr.extra;
            if let Some(desc) = vm.shapes.lookup(sh, atom) {
                let configurable = (desc.attrs & crate::shape::PROP_CONFIGURABLE) != 0;
                let slot_v = read_own_slot(vm, ptr, desc.slot);
                if (desc.attrs & PROP_ACCESSOR) != 0 {
                    let (get, set) = crate::descriptor::read_accessor_pair(vm, slot_v);
                    return FastOwnProp::Accessor {
                        get,
                        set,
                        configurable,
                    };
                }
                return FastOwnProp::Data {
                    val: slot_v,
                    writable: (desc.attrs & crate::shape::PROP_WRITABLE) != 0,
                    configurable,
                };
            }
            if !vm.roots.atoms.is_hidden_atom(atom)
                && vm
                    .roots
                    .atoms
                    .get_str(atom)
                    .as_bytes()
                    .first()
                    .is_some_and(u8::is_ascii_digit)
                && crate::es2024_ops::boxed_string_indices(vm, target).is_some()
            {
                return FastOwnProp::Fallback;
            }
            FastOwnProp::Absent
        }
        Some(CellKind::Array) => {
            if atom == vm.wk.length {
                return FastOwnProp::Data {
                    val: Value::from_f64(crate::array::array_len(vm, ptr) as f64),
                    writable: crate::object_es2024::is_array_length_writable(vm, ptr),
                    configurable: false,
                };
            }
            let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell)).props };
            if !props.is_null() {
                return FastOwnProp::Fallback;
            }
            if let Some(idx) =
                crate::descriptor::parse_array_index_str(vm.roots.atoms.get_str(atom))
            {
                let i = idx as usize;
                if crate::array::array_has(vm, ptr, i) {
                    let ro = hdr.is_frozen_cell();
                    return FastOwnProp::Data {
                        val: crate::array::array_get(vm, ptr, i),
                        writable: !ro,
                        configurable: !ro,
                    };
                }
            }
            FastOwnProp::Absent
        }
        _ => FastOwnProp::Fallback,
    }
}

/// Zero-alloc ES2024 §10.5.8 `Proxy.[[Get]]` invariant check for ordinary Object/Array targets.
/// Returns `Ok(true)` if checked and valid, `Ok(false)` to fall back to `getOwnPropertyDescriptor`.
pub(crate) fn check_proxy_get_fast(
    vm: &mut Vm,
    target: Value,
    atom: u32,
    res: Value,
) -> Result<bool, Value> {
    match fast_own_prop_desc(vm, target, atom) {
        FastOwnProp::Absent => Ok(true),
        FastOwnProp::Data { val, writable, configurable } => {
            if !configurable && !writable && !crate::collections::same_value(vm, res, val) {
                return Err(vm.make_type_error(
                    "'get' on proxy: property is read-only and non-configurable",
                ));
            }
            Ok(true)
        }
        FastOwnProp::Accessor { get, configurable, .. } => {
            if !configurable && get.is_undefined() && !res.is_undefined() {
                return Err(vm.make_type_error(
                    "'get' on proxy: non-configurable accessor has undefined getter",
                ));
            }
            Ok(true)
        }
        FastOwnProp::Fallback => Ok(false),
    }
}

/// Zero-alloc ES2024 §10.5.9 `Proxy.[[Set]]` invariant check for ordinary Object/Array targets.
pub(crate) fn check_proxy_set_fast(
    vm: &mut Vm,
    target: Value,
    atom: u32,
    val: Value,
) -> Result<bool, Value> {
    match fast_own_prop_desc(vm, target, atom) {
        FastOwnProp::Absent => Ok(true),
        FastOwnProp::Data { val: tval, writable, configurable } => {
            if !configurable && !writable && !crate::collections::same_value(vm, val, tval) {
                return Err(vm.make_type_error(
                    "'set' on proxy: trap returned truish for non-writable non-configurable property",
                ));
            }
            Ok(true)
        }
        FastOwnProp::Accessor { set, configurable, .. } => {
            if !configurable && set.is_undefined() {
                return Err(vm.make_type_error(
                    "'set' on proxy: trap returned truish for non-configurable accessor with undefined setter",
                ));
            }
            Ok(true)
        }
        FastOwnProp::Fallback => Ok(false),
    }
}

/// Cached-shape fast path for `TagArgumentsObj` (arity `0..=8`): writes inline slots directly
/// and assigns the cached `args_shapes[len]` with zero shape transitions or atom interning.
pub(crate) fn try_fast_tag_arguments_obj(
    vm: &mut Vm,
    arr_val: Value,
    len: usize,
) -> Result<Option<Value>, Value> {
    if len > 8 {
        return Ok(None);
    }
    let cached_sh = vm.shapes.args_shapes[len];
    if cached_sh == 0 {
        return Ok(None);
    }
    // Look up `%Array.prototype.values%` and `%ThrowTypeError%` accessor pair via direct shape slots.
    let ap = vm.roots.intrinsics.array_proto;
    let fp = vm.roots.intrinsics.function_proto;
    let a_vals = vm.roots.atoms.intern("values");
    let a_caller = vm.roots.atoms.intern("caller");
    let arr_vals = crate::object::get_prop_by_atom(vm, Value::from_object(ap), a_vals);
    let fp_sh = unsafe { (*(vm.heap.ptr_to_raw(fp) as *const ObjectCell)).header.extra };
    let Some(cdesc) = vm.shapes.lookup(fp_sh, a_caller) else {
        return Ok(None);
    };
    if (cdesc.attrs & PROP_ACCESSOR) == 0 {
        return Ok(None);
    }
    let pair_val = read_own_slot(vm, fp, cdesc.slot);

    let mut scope = vm.root_scope();
    let h_arr = scope.root(arr_val);
    let h_av = scope.root(arr_vals);
    let h_pair = scope.root(pair_val);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let icap = (len + 4) as u16;
    let obj = crate::object::alloc_object_with_proto(scope.vm(), op, icap)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_obj = scope.root(Value::from_object(obj));
    // All inline slots are already SmallValue::UNDEFINED; set cached_sh immediately so GC traces
    // every slot written below even if pack_small_value triggers a nursery collection!
    unsafe {
        let cell = scope.vm_ref().heap.ptr_to_raw(obj) as *mut ObjectCell;
        (*cell).header.extra = cached_sh;
        (*cell).header.meta |= ibex_heap::FLAG_OBJ_NON_CONFIG;
    }
    let write_slot = |vm: &mut Vm, obj_p: HeapPtr32, idx: usize, sv: SmallValue| {
        unsafe {
            let dst = vm
                .heap
                .ptr_to_raw(obj_p)
                .add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue;
            *dst.add(idx) = sv;
        }
        if !vm.heap.is_nursery(obj_p) {
            vm.heap.write_barrier_sv(obj_p, sv);
        }
    };
    for i in 0..len {
        let v = crate::array::array_get(scope.vm_ref(), scope.get_ptr(h_arr), i);
        let sv = scope
            .vm()
            .pack_small_value(v)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let obj_live = scope.get_ptr(h_obj);
        write_slot(scope.vm(), obj_live, i, sv);
    }
    let obj_live = scope.get_ptr(h_obj);
    write_slot(scope.vm(), obj_live, len, SmallValue::from_smi(len as i32).unwrap());
    let av_live = scope.get(h_av);
    let av_sv = scope
        .vm()
        .pack_small_value(av_live)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let obj_live = scope.get_ptr(h_obj);
    write_slot(scope.vm(), obj_live, len + 1, av_sv);
    let pair_live = scope.get(h_pair);
    let pair_sv = scope
        .vm()
        .pack_small_value(pair_live)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let obj_live = scope.get_ptr(h_obj);
    write_slot(scope.vm(), obj_live, len + 2, pair_sv);
    write_slot(scope.vm(), obj_live, len + 3, SmallValue::TRUE);
    {
        let vm_m = scope.vm();
        vm_m.state.args_shapes[len] = cached_sh;
        vm_m.state.args_iter_sv = av_sv.0;
        vm_m.state.args_callee_sv = pair_sv.0;
        vm_m.state.args_cache_epoch = vm_m.shapes.proto_epoch;
    }
    Ok(Some(Value::from_object(obj_live)))
}


fn push_kv_item(
    vm: &mut Vm,
    arr_root: usize,
    mode: u8,
    key_atom: Option<u32>,
    key_name: &str,
    val: Value,
) -> Result<(), Value> {
    let mut scope = vm.root_scope();
    let h_val = scope.root(val);
    let item = match mode {
        0 => {
            let sp = match key_atom {
                Some(a) => scope.vm().get_atom_str_cell(a),
                None => scope.vm().alloc_str(key_name),
            }
            .map_err(|_| scope.vm().make_range_error("oom"))?;
            Value::from_string(sp)
        }
        1 => scope.get(h_val),
        _ => {
            let pair = alloc_array(scope.vm(), 2, ElementsKind::PackedValues)
                .map_err(|_| scope.vm().make_range_error("oom"))?;
            let h_pair = scope.root(Value::from_object(pair));
            let sp = match key_atom {
                Some(a) => scope.vm().get_atom_str_cell(a),
                None => scope.vm().alloc_str(key_name),
            }
            .map_err(|_| scope.vm().make_range_error("oom"))?;
            let p_live = scope.get_ptr(h_pair);
            let _ = array_push(scope.vm(), p_live, Value::from_string(sp));
            let p_live = scope.get_ptr(h_pair);
            let v_live = scope.get(h_val);
            let _ = array_push(scope.vm(), p_live, v_live);
            scope.get(h_pair)
        }
    };
    let arr_live = scope.vm_ref().root_at(arr_root).as_ptr().unwrap();
    array_push(scope.vm(), arr_live, item)
        .map(|_| ())
        .map_err(|_| scope.vm().make_range_error("oom"))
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
    let mut scope = vm.root_scope();
    let h_target = scope.root(target);
    let saved = h_target.index();
    if target.is_object() {
        let ptr = target.as_ptr().unwrap();
        let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object)
            && let Some(fast_res) = fast_object_keys_values_entries(scope.vm(), saved, mode)?
        {
            return Ok(fast_res);
        }
    }
    let arr = alloc_array(scope.vm(), 4, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_arr = scope.root(Value::from_object(arr));
    let arr_r = h_arr.index();
    let target_live = scope.get(h_target);
    if target_live.is_string() {
        let units = unsafe {
            crate::string::heap_string_to_utf16_units(&scope.vm_ref().heap, target_live.as_ptr().unwrap())
        };
        for (i, u) in units.into_iter().enumerate() {
            let v = if mode != 0 {
                let p = if u < 128 {
                    scope.vm().alloc_ascii(&[u as u8])
                } else {
                    scope.vm().alloc_utf16(&[u])
                }
                .map_err(|_| scope.vm().make_range_error("oom"))?;
                Value::from_string(p)
            } else {
                Value::UNDEFINED
            };
            push_kv_item(scope.vm(), arr_r, mode, None, &i.to_string(), v)?;
        }
        return Ok(scope.get(h_arr));
    }
    if !target_live.is_object() {
        return Ok(scope.get(h_arr));
    }
    let ptr = target_live.as_ptr().unwrap();
    let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Proxy) {
        return crate::es2024_ops::builtin_object_keys_proxy(scope.vm(), target_live, mode);
    }
    match hdr.kind() {
        Some(CellKind::Object) => {
            if let Some((_, indices)) =
                crate::es2024_ops::boxed_string_indices(scope.vm_ref(), target_live)
            {
                for i in indices {
                    let val = if mode != 0 {
                        let tv = scope.get(h_target);
                        let s = crate::es2024_ops::boxed_string_index(scope.vm_ref(), tv, i)
                            .unwrap();
                        crate::es2024_ops::boxed_string_get_index(scope.vm(), s, i as usize)?
                    } else {
                        Value::UNDEFINED
                    };
                    push_kv_item(scope.vm(), arr_r, mode, None, &i.to_string(), val)?;
                }
            }
            let obj_live = scope.get_ptr(h_target);
            let cur_sh = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(obj_live) as *const ObjectCell)).header.extra };
            let keys = order_own_prop_keys(&scope.vm_ref().roots.atoms, scope.vm_ref().shapes.own_keys_in_order(cur_sh));
            for (atom, desc) in keys {
                if (desc.attrs & PROP_ENUMERABLE) == 0 || scope.vm_ref().roots.atoms.is_hidden_atom(atom) {
                    continue;
                }
                let val = if mode != 0 {
                    let obj_v = scope.get(h_target);
                    let obj_p = obj_v.as_ptr().unwrap();
                    let cur_shape = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(obj_p) as *const ObjectCell)).header.extra };
                    let Some(live_desc) = scope.vm_ref().shapes.lookup(cur_shape, atom) else { continue };
                    if (live_desc.attrs & PROP_ENUMERABLE) == 0 { continue; }
                    read_own_prop_value(scope.vm(), obj_v, obj_p, live_desc)?
                } else {
                    Value::UNDEFINED
                };
                push_kv_item(scope.vm(), arr_r, mode, Some(atom), "", val)?;
            }
        }
        Some(CellKind::Array) => {
            let dense = array_dense_indices(scope.vm_ref(), ptr);
            let props = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ArrayCell)).props };
            let mut prop_indices: Vec<(usize, u32, crate::shape::PropDesc)> = Vec::new();
            let mut other_props: Vec<(u32, crate::shape::PropDesc)> = Vec::new();
            if !props.is_null() {
                let ps = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                for (atom, desc) in scope.vm_ref().shapes.own_keys_in_order(ps) {
                    if (desc.attrs & PROP_ENUMERABLE) == 0 || scope.vm_ref().roots.atoms.is_hidden_atom(atom) { continue; }
                    if let Some(idx) = parse_array_index_str(scope.vm_ref().roots.atoms.get_str(atom)) {
                        prop_indices.push((idx as usize, atom, desc));
                    } else {
                        other_props.push((atom, desc));
                    }
                }
                prop_indices.sort_by_key(|&(i, _, _)| i);
            }
            let (mut di, mut pi) = (0usize, 0usize);
            while di < dense.len() || pi < prop_indices.len() {
                let take_dense = pi >= prop_indices.len() || (di < dense.len() && dense[di] < prop_indices[pi].0);
                if take_dense {
                    let i = dense[di];
                    di += 1;
                    let arr_p = scope.get_ptr(h_target);
                    let val = if mode != 0 { array_get(scope.vm_ref(), arr_p, i) } else { Value::UNDEFINED };
                    push_kv_item(scope.vm(), arr_r, mode, None, &i.to_string(), val)?;
                } else {
                    let (idx, atom, desc) = prop_indices[pi];
                    pi += 1;
                    if di < dense.len() && dense[di] == idx { di += 1; }
                    let val = if mode != 0 {
                        let arr_v = scope.get(h_target);
                        let p_live = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(arr_v.as_ptr().unwrap()) as *const ArrayCell)).props };
                        read_own_prop_value(scope.vm(), arr_v, p_live, desc)?
                    } else { Value::UNDEFINED };
                    push_kv_item(scope.vm(), arr_r, mode, Some(atom), "", val)?;
                }
            }
            for (atom, desc) in other_props {
                let val = if mode != 0 {
                    let arr_v = scope.get(h_target);
                    let p_live = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(arr_v.as_ptr().unwrap()) as *const ArrayCell)).props };
                    read_own_prop_value(scope.vm(), arr_v, p_live, desc)?
                } else { Value::UNDEFINED };
                push_kv_item(scope.vm(), arr_r, mode, Some(atom), "", val)?;
            }
        }
        Some(CellKind::TypedArray) => {
            let len = hdr.extra as usize;
            for i in 0..len {
                let val = if mode != 0 { typed_array_get(scope.vm_ref(), scope.get_ptr(h_target), i) } else { Value::UNDEFINED };
                push_kv_item(scope.vm(), arr_r, mode, None, &i.to_string(), val)?;
            }
        }
        Some(CellKind::Closure | CellKind::NativeFn) => {
            let is_cl = hdr.kind() == Some(CellKind::Closure);
            let props = if is_cl {
                unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const ClosureCell)).props }
            } else {
                unsafe { (*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const NativeFnCell)).props }
            };
            if !props.is_null() {
                let ps = unsafe { (*(scope.vm_ref().heap.ptr_to_raw(props) as *const ObjectCell)).header.extra };
                let keys = order_own_prop_keys(&scope.vm_ref().roots.atoms, scope.vm_ref().shapes.own_keys_in_order(ps));
                for (atom, desc) in keys {
                    if (desc.attrs & PROP_ENUMERABLE) == 0 || scope.vm_ref().roots.atoms.is_hidden_atom(atom) { continue; }
                    let val = if mode != 0 {
                        let fn_v = scope.get(h_target);
                        let p_live = if is_cl {
                            unsafe { (*(scope.vm_ref().heap.ptr_to_raw(fn_v.as_ptr().unwrap()) as *const ClosureCell)).props }
                        } else {
                            unsafe { (*(scope.vm_ref().heap.ptr_to_raw(fn_v.as_ptr().unwrap()) as *const NativeFnCell)).props }
                        };
                        read_own_prop_value(scope.vm(), fn_v, p_live, desc)?
                    } else { Value::UNDEFINED };
                    push_kv_item(scope.vm(), arr_r, mode, Some(atom), "", val)?;
                }
            }
        }
        _ => {}
    }
    Ok(scope.get(h_arr))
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
        let s = unsafe { heap_string_to_rust(&vm.heap, v.as_ptr().unwrap()) };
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
        return unsafe { heap_strings_equal(&vm.heap, a.as_ptr().unwrap(), b.as_ptr().unwrap()) };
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
        return unsafe { heap_strings_equal(&vm.heap, a.as_ptr().unwrap(), b.as_ptr().unwrap()) };
    }
    if a.is_bigint() && b.is_bigint() {
        return crate::bigint::bigint_eq(vm, a.as_ptr().unwrap(), b.as_ptr().unwrap());
    }
    if a.is_bigint() && b.is_number() {
        return crate::bigint::read_bigint(vm, a.as_ptr().unwrap()).cmp_f64(b.as_f64_unchecked())
            == Some(core::cmp::Ordering::Equal);
    }
    if a.is_number() && b.is_bigint() {
        return crate::bigint::read_bigint(vm, b.as_ptr().unwrap()).cmp_f64(a.as_f64_unchecked())
            == Some(core::cmp::Ordering::Equal);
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
        let (raw, is_tb, _, _) = unsafe { crate::string::string_parts(&vm.heap, key.as_ptr().unwrap()) };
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
