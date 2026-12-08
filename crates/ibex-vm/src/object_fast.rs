//! Fast paths for heavy runtime object & promise builtins:
//! - Cached per-`proto_epoch` cleanliness predicates (`Object.prototype`, `Promise.prototype.then`)
//! - `ShapeEnumCache`-backed `Object.keys` / `Object.values` / `Object.entries`
//! - Shape-cloning & cached-key `Object.assign`
//! - Direct own-slot `Object.defineProperty` descriptor parsing

use crate::builtins::BuiltinId;
use crate::descriptor::ParsedDesc;
use crate::object::{alloc_array, put_prop_with_ic, read_own_slot};
use crate::proxy::is_callable;
use crate::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use crate::string::value_to_bool;
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, ElementsKind, ObjectCell, SmallValueArrayCell, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

/// Cached per-`proto_epoch` check: `Object.prototype` has `proto == null` and no accessors.
#[inline]
pub(crate) fn is_obj_proto_assign_clean(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    if vm.obj_proto_assign_epoch == ep {
        return vm.obj_proto_assign_clean;
    }
    let op = vm.roots.intrinsics.object_proto;
    let clean = !op.is_null()
        && unsafe {
            let cell = &*(vm.heap.ptr_to_raw(op) as *const ObjectCell);
            cell.proto.is_null() && !vm.shapes.has_accessor(cell.header.extra)
        };
    vm.obj_proto_assign_epoch = ep;
    vm.obj_proto_assign_clean = clean;
    clean
}

/// Cached per-`proto_epoch` check: `Object.prototype` has `proto == null` and none of the 6
/// `Object.defineProperty` descriptor keys (`enumerable`, `configurable`, `value`, `writable`, `get`, `set`).
#[inline]
pub(crate) fn is_obj_proto_desc_clean(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    if vm.obj_proto_desc_epoch == ep {
        return vm.obj_proto_desc_clean;
    }
    let op = vm.roots.intrinsics.object_proto;
    let clean = !op.is_null()
        && unsafe {
            let cell = &*(vm.heap.ptr_to_raw(op) as *const ObjectCell);
            let sh = cell.header.extra;
            cell.proto.is_null()
                && vm.shapes.lookup(sh, vm.wk.enumerable).is_none()
                && vm.shapes.lookup(sh, vm.wk.configurable).is_none()
                && vm.shapes.lookup(sh, vm.wk.value).is_none()
                && vm.shapes.lookup(sh, vm.wk.writable).is_none()
                && vm.shapes.lookup(sh, vm.wk.get).is_none()
                && vm.shapes.lookup(sh, vm.wk.set).is_none()
        };
    vm.obj_proto_desc_epoch = ep;
    vm.obj_proto_desc_clean = clean;
    clean
}

/// Cached per-`proto_epoch` check: `Promise.prototype.then` is the unmodified native `PromiseThen`.
#[inline]
pub(crate) fn is_promise_then_clean(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    if vm.promise_then_epoch == ep {
        return vm.promise_then_clean;
    }
    let pp = vm.roots.intrinsics.promise_proto;
    let clean = if !pp.is_null() {
        let psh = unsafe { (*(vm.heap.ptr_to_raw(pp) as *const ObjectCell)).header.extra };
        if let Some(d) = vm.shapes.lookup(psh, vm.wk.then)
            && (d.attrs & PROP_ACCESSOR) == 0
        {
            let v = read_own_slot(vm, pp, d.slot);
            v.is_object()
                && unsafe {
                    let hdr = *(vm.heap.ptr_to_raw(v.as_ptr().unwrap()) as *const CellHeader);
                    hdr.kind() == Some(CellKind::NativeFn)
                        && hdr.extra == BuiltinId::PromiseThen as u32
                }
        } else {
            false
        }
    } else {
        false
    };
    vm.promise_then_epoch = ep;
    vm.promise_then_clean = clean;
    clean
}

/// Direct own-slot descriptor parser for plain non-accessor descriptor objects with clean `Object.prototype`.
pub(crate) fn try_fast_parse_descriptor(
    vm: &mut Vm,
    desc_root: usize,
) -> Result<Option<ParsedDesc>, Value> {
    let desc_v = vm.root_at(desc_root);
    if !desc_v.is_object() {
        return Ok(None);
    }
    let dp = desc_v.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(dp) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) || vm.shapes.has_accessor(hdr.extra) {
        return Ok(None);
    }
    let proto = unsafe { (*(vm.heap.ptr_to_raw(dp) as *const ObjectCell)).proto };
    if (proto != vm.roots.intrinsics.object_proto && !proto.is_null())
        || !is_obj_proto_desc_clean(vm)
    {
        return Ok(None);
    }
    let sh = hdr.extra;
    let cage = vm.heap.cage_base();
    let (has_enumerable, enumerable) = match vm.shapes.lookup(sh, vm.wk.enumerable) {
        Some(d) => (true, unsafe { value_to_bool(cage, read_own_slot(vm, dp, d.slot)) }),
        None => (false, false),
    };
    let (has_configurable, configurable) = match vm.shapes.lookup(sh, vm.wk.configurable) {
        Some(d) => (true, unsafe { value_to_bool(cage, read_own_slot(vm, dp, d.slot)) }),
        None => (false, false),
    };
    let (has_value, value) = match vm.shapes.lookup(sh, vm.wk.value) {
        Some(d) => (true, read_own_slot(vm, dp, d.slot)),
        None => (false, Value::UNDEFINED),
    };
    let (has_writable, writable) = match vm.shapes.lookup(sh, vm.wk.writable) {
        Some(d) => (true, unsafe { value_to_bool(cage, read_own_slot(vm, dp, d.slot)) }),
        None => (false, false),
    };
    let (has_get, get) = match vm.shapes.lookup(sh, vm.wk.get) {
        Some(d) => {
            let g = read_own_slot(vm, dp, d.slot);
            if !g.is_undefined() && !is_callable(vm, g) {
                return Err(vm.make_type_error("Getter must be a function"));
            }
            (true, g)
        }
        None => (false, Value::UNDEFINED),
    };
    let (has_set, set) = match vm.shapes.lookup(sh, vm.wk.set) {
        Some(d) => {
            let s = read_own_slot(vm, dp, d.slot);
            if !s.is_undefined() && !is_callable(vm, s) {
                return Err(vm.make_type_error("Setter must be a function"));
            }
            (true, s)
        }
        None => (false, Value::UNDEFINED),
    };
    let pd = ParsedDesc {
        has_value,
        value,
        has_writable,
        writable,
        has_enumerable,
        enumerable,
        has_configurable,
        configurable,
        has_get,
        get,
        has_set,
        set,
    };
    if pd.is_accessor() && pd.is_data() {
        return Err(vm.make_type_error(
            "Invalid property descriptor. Cannot both specify accessors and a value or writable attribute",
        ));
    }
    Ok(Some(pd))
}

#[inline(always)]
unsafe fn read_own_slot_sv(cage: *const u8, obj_ptr: HeapPtr32, icap: u32, slot: u32) -> SmallValue {
    unsafe {
        let raw = cage.add(obj_ptr.raw() as usize);
        if slot < icap {
            *(raw.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue).add(slot as usize)
        } else {
            let ov = (*(raw as *const ObjectCell)).overflow;
            if ov.is_null() {
                SmallValue::UNDEFINED
            } else {
                let ov_raw = cage.add(ov.raw() as usize);
                *(ov_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                    .add((slot - icap) as usize)
            }
        }
    }
}

/// Fast `ShapeEnumCache`-backed `Object.keys` (`0`) / `Object.values` (`1`) / `Object.entries` (`2`)
/// for plain non-dictionary `ObjectCell`s without accessors or boxed primitives.
pub(crate) fn fast_object_keys_values_entries(
    vm: &mut Vm,
    obj_root: usize,
    mode: u8,
) -> Result<Option<Value>, Value> {
    let obj_ptr = vm.root_at(obj_root).as_ptr().unwrap();
    let cur_sh = unsafe { (*(vm.heap.ptr_to_raw(obj_ptr) as *const ObjectCell)).header.extra };
    if vm.shapes.is_dict(cur_sh) || (mode != 0 && vm.shapes.has_accessor(cur_sh)) {
        return Ok(None);
    }
    let (n, has_boxed) = {
        let cache = vm.shapes.get_or_build_enum_cache(cur_sh, &vm.roots.atoms);
        (cache.str_keys.len(), cache.has_boxed_prim)
    };
    if has_boxed {
        return Ok(None);
    }
    if n == 0 {
        if mode == 0 {
            crate::ic_cache::record_shape_keys_cache(vm, cur_sh, &[]);
        }
        let arr = alloc_array(vm, 0, ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        return Ok(Some(Value::from_object(arr)));
    }
    if mode == 0 {
        for i in 0..n {
            let atom = vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys[i].0;
            if vm.roots.atoms.cells[atom as usize].is_null() {
                vm.get_atom_str_cell(atom)
                    .map_err(|_| vm.make_range_error("oom"))?;
            }
        }
        if n <= 16 {
            let keys_copy: Vec<(u32, u32)> =
                vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys.to_vec();
            crate::ic_cache::record_shape_keys_cache(vm, cur_sh, &keys_copy);
        }
        let arr = alloc_array(vm, n, ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        let storage = unsafe {
            let ac = vm.heap.ptr_to_raw(arr) as *mut ArrayCell;
            (*ac).header.extra = n as u32;
            let st = (*ac).storage;
            let sv_cell = vm.heap.ptr_to_raw(st) as *mut SmallValueArrayCell;
            (*sv_cell).len = n as u32;
            let dst = (sv_cell as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue;
            let str_keys = &vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys;
            for (i, &(atom, _)) in str_keys.iter().enumerate() {
                *dst.add(i) = SmallValue::from_string(vm.roots.atoms.cells[atom as usize]);
            }
            st
        };
        if storage.raw() >= vm.heap.nursery_end {
            let str_keys = &vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys;
            for &(atom, _) in str_keys.iter() {
                let sv = SmallValue::from_string(vm.roots.atoms.cells[atom as usize]);
                vm.heap.write_barrier_sv(storage, sv);
            }
        }
        return Ok(Some(Value::from_object(arr)));
    }
    if mode == 1 {
        let arr = alloc_array(vm, n, ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        let obj_live = vm.root_at(obj_root).as_ptr().unwrap();
        let storage = unsafe {
            let cage = vm.heap.cage_base();
            let icap = (*(cage.add(obj_live.raw() as usize) as *const CellHeader)).aux() as u32;
            let ac = vm.heap.ptr_to_raw(arr) as *mut ArrayCell;
            (*ac).header.extra = n as u32;
            let st = (*ac).storage;
            let sv_cell = vm.heap.ptr_to_raw(st) as *mut SmallValueArrayCell;
            (*sv_cell).len = n as u32;
            let dst = (sv_cell as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue;
            let str_keys = &vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys;
            for (i, &(_, slot)) in str_keys.iter().enumerate() {
                let sv = read_own_slot_sv(cage, obj_live, icap, slot);
                *dst.add(i) = if sv == SmallValue::EMPTY {
                    SmallValue::UNDEFINED
                } else {
                    sv
                };
            }
            st
        };
        if storage.raw() >= vm.heap.nursery_end {
            for i in 0..n {
                let sv = unsafe {
                    let sv_cell = vm.heap.ptr_to_raw(storage);
                    *(sv_cell.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                        .add(i)
                };
                vm.heap.write_barrier_sv(storage, sv);
            }
        }
        return Ok(Some(Value::from_object(arr)));
    }
    // mode == 2 (`Object.entries`)
    for i in 0..n {
        let atom = vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys[i].0;
        if vm.roots.atoms.cells[atom as usize].is_null() {
            vm.get_atom_str_cell(atom)
                .map_err(|_| vm.make_range_error("oom"))?;
        }
    }
    let arr = alloc_array(vm, n, ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("out of memory"))?;
    let arr_r = vm.push_root(Value::from_object(arr));
    for i in 0..n {
        let (atom, slot) = vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys[i];
        let pair = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
            vm.pop_roots(arr_r);
            vm.make_range_error("out of memory")
        })?;
        let obj_live = vm.root_at(obj_root).as_ptr().unwrap();
        let arr_live = vm.root_at(arr_r).as_ptr().unwrap();
        let (pair_st, outer_st, sv_key, sv_val) = unsafe {
            let cage = vm.heap.cage_base();
            let icap = (*(cage.add(obj_live.raw() as usize) as *const CellHeader)).aux() as u32;
            let raw_sv = read_own_slot_sv(cage, obj_live, icap, slot);
            let sv_val = if raw_sv == SmallValue::EMPTY {
                SmallValue::UNDEFINED
            } else {
                raw_sv
            };
            let sv_key = SmallValue::from_string(vm.roots.atoms.cells[atom as usize]);
            let pac = vm.heap.ptr_to_raw(pair) as *mut ArrayCell;
            (*pac).header.extra = 2;
            let pst = (*pac).storage;
            let psv = vm.heap.ptr_to_raw(pst) as *mut SmallValueArrayCell;
            (*psv).len = 2;
            let pdst = (psv as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue;
            *pdst = sv_key;
            *pdst.add(1) = sv_val;

            let oac = vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell;
            (*oac).header.extra = (i + 1) as u32;
            let ost = (*oac).storage;
            let osv = vm.heap.ptr_to_raw(ost) as *mut SmallValueArrayCell;
            (*osv).len = (i + 1) as u32;
            let odst = (osv as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue;
            *odst.add(i) = SmallValue::from_object(pair);
            (pst, ost, sv_key, sv_val)
        };
        vm.heap.write_barrier_sv(pair_st, sv_key);
        vm.heap.write_barrier_sv(pair_st, sv_val);
        vm.heap
            .write_barrier_sv(outer_st, SmallValue::from_object(pair));
    }
    let res = vm.root_at(arr_r);
    vm.pop_roots(arr_r);
    Ok(Some(res))
}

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
        return Ok(false);
    }
    let (all_default, n_str, n_sym) = {
        let cache = vm.shapes.get_or_build_enum_cache(src_sh, &vm.roots.atoms);
        (
            cache.all_default_assignable,
            cache.str_keys.len(),
            cache.sym_keys.len(),
        )
    };
    let tgt_val = vm.root_at(tgt_root);
    if all_default && tgt_val.is_object() {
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
                    (*t_cell).header.extra = src_sh;
                }
                if !ov_ptr.is_null() {
                    vm.heap.write_barrier_ptr(tgt_live, ov_ptr);
                }
                if tgt_live.raw() >= vm.heap.nursery_end {
                    let inline_n = prop_count.min(tgt_icap);
                    for i in 0..inline_n {
                        let sv = unsafe {
                            read_own_slot_sv(vm.heap.cage_base(), tgt_live, tgt_icap as u32, i as u32)
                        };
                        vm.heap.write_barrier_sv(tgt_live, sv);
                    }
                }
                if !ov_ptr.is_null() && ov_ptr.raw() >= vm.heap.nursery_end {
                    for i in tgt_icap..prop_count {
                        let sv = unsafe {
                            read_own_slot_sv(vm.heap.cage_base(), tgt_live, tgt_icap as u32, i as u32)
                        };
                        vm.heap.write_barrier_sv(ov_ptr, sv);
                    }
                }
                if prop_count <= 24 {
                    let keys_copy: Vec<(u32, u32)> =
                        vm.shapes.get(src_sh).enum_cache.as_ref().unwrap().str_keys.to_vec();
                    crate::ic_cache::record_shape_assign_cache(vm, src_sh, prop_count, &keys_copy);
                }
                return Ok(true);
            }
        }
    }
    let orig_tgt_sh = if all_default && n_sym == 0 && n_str > 0 && n_str <= 12 && tgt_val.is_object() {
        let tgt_ptr = tgt_val.as_ptr().unwrap();
        let tgt_hdr = unsafe { *(vm.heap.ptr_to_raw(tgt_ptr) as *const CellHeader) };
        let src_ov_null = unsafe { (*(vm.heap.ptr_to_raw(src_ptr) as *const ObjectCell)).overflow.is_null() };
        if src_ov_null
            && tgt_hdr.kind() == Some(CellKind::Object)
            && !tgt_hdr.is_frozen_cell()
            && !vm.shapes.is_dict(tgt_hdr.extra)
            && !vm.shapes.is_proto(tgt_hdr.extra)
        {
            let (tp, tov) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(tgt_ptr) as *const ObjectCell);
                (c.proto, c.overflow.is_null())
            };
            if tov && (tp == vm.roots.intrinsics.object_proto || tp.is_null()) && is_obj_proto_assign_clean(vm) {
                tgt_hdr.extra
            } else {
                0
            }
        } else {
            0
        }
    } else {
        0
    };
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
    if orig_tgt_sh != 0 {
        let tgt_live = vm.root_at(tgt_root).as_ptr().unwrap();
        let (dst_sh, dst_ov_null) = unsafe {
            let c = &*(vm.heap.ptr_to_raw(tgt_live) as *const ObjectCell);
            (c.header.extra, c.overflow.is_null())
        };
        if dst_ov_null && !vm.shapes.is_dict(dst_sh) {
            let keys_copy: Vec<(u32, u32)> = vm.shapes.get(src_sh).enum_cache.as_ref().unwrap().str_keys.to_vec();
            crate::ic_cache::record_assign_trans_cache(vm, orig_tgt_sh, src_sh, dst_sh, &keys_copy);
        }
    }
    Ok(true)
}
