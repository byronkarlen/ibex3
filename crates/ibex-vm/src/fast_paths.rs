//! Wave 15 (`LLP 0007.017`) Rust fast-path helpers:
//! - Dict-shape `GetById` / `PutById` (`mega_get` / `mega_put` via `0xFFFF_FFFE` PIC sentinel)
//! - Numeric `CELL_OBJECT[idx]` (`0x8000_0000 | idx` in 2-way `by_val_get` / `by_val_put`)
//! - Symbol `CELL_OBJECT[sym] = val` (`sym_id | 0x8000_0000` in `mega_put`)
//! - Dense `Array.prototype.{fill,map,filter,some,every,find,forEach,reduce,join}` & `ObjectRest`

use crate::abi::{
    ByValEntry, DISPATCH_OOM, MegaGetEntry, PIC_ABSENT, PIC_ADD_INLINE, PIC_OWN_INLINE,
    PIC_OWN_OVERFLOW, PIC_PROTO_INLINE, Pic4, PicEntry,
};
use crate::object::{get_prop_with_ic, put_prop_with_ic};
use crate::pic_cache::{record_by_val_get_raw, record_mega_get_key_impl};
use crate::shape::{PROP_ACCESSOR, PROP_WRITABLE};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ObjectCell};
use ibex_value::{HeapPtr32, Value};

/// Sentinel `shape_id` placed in `Pic4.entries[3]` when a dictionary-shaped object visits a
/// `GetById`/`PutById` site so C/AOT probes epoch-cleared `mega_get`/`mega_put` without
/// inserting unvalidated dict entries into `Pic4`.
pub const PIC_DICT_SENTINEL_SHAPE: u32 = 0xFFFF_FFFE;

/// Insert into `vm.mega_put` (1,024-entry direct-mapped, cleared on `proto_epoch` bump).
#[inline]
pub(crate) fn record_mega_put_key(vm: &mut Vm, mkey: u32, e: PicEntry) {
    let kind = e.kind_epoch & 0xff;
    if e.shape_id != 0
        && e.shape_id < 0x8000_0000
        && (kind == PIC_OWN_INLINE || kind == PIC_OWN_OVERFLOW || kind == PIC_ADD_INLINE)
    {
        let h = (((e.shape_id.wrapping_mul(2654435761)) ^ (mkey.wrapping_mul(40503))) & 1023)
            as usize;
        vm.caches_dirty |= 16;
        vm.mega_put[h] = MegaGetEntry {
            shape_id: e.shape_id,
            mod_key: mkey,
            aux_u32: e.aux_u32,
            slot: e.slot,
            kind_epoch: e.kind_epoch,
            pad: 0,
        };
    }
}

/// Insert into 512x2-way `vm.by_val_put` for a raw key (e.g., `0x8000_0000 | idx`).
#[inline]
pub(crate) fn record_by_val_put_raw(
    vm: &mut Vm,
    sh: u32,
    key_raw: u32,
    slot_kind: u32,
    new_shape_id: u32,
) {
    let base = ((sh.wrapping_mul(2654435761)
        ^ (((key_raw >> 3) ^ key_raw).wrapping_mul(40503)))
        & 1022) as usize;
    vm.caches_dirty |= 2;
    let entry = ByValEntry {
        shape_id: sh,
        key_str: key_raw,
        slot_kind,
        new_shape_id,
    };
    let e0 = vm.by_val_put[base];
    if e0.shape_id == 0 || (e0.shape_id == sh && e0.key_str == key_raw) {
        vm.by_val_put[base] = entry;
    } else {
        let e1 = vm.by_val_put[base + 1];
        if e1.shape_id == 0 || (e1.shape_id == sh && e1.key_str == key_raw) {
            vm.by_val_put[base + 1] = entry;
        } else {
            vm.by_val_put[base + 1] = e0;
            vm.by_val_put[base] = entry;
        }
    }
}

/// Cache existing own data slots on a dict-shaped `ObjectCell` into 2-way `mega_get` and stamp
/// `pic.entries[3].shape_id = PIC_DICT_SENTINEL_SHAPE` if empty.
///
/// @ref LLP 0007.017#23-dict-shape-getbyidputbyid-numeric-objnum-by_val--symbol-op_put_by_val-shapers-slowrs-pic_cachers-dispatch_objincc-dispatchc-emit_icrs — dict GetById via mega_get
#[inline]
pub(crate) fn record_dict_get_by_id(
    vm: &mut Vm,
    obj_raw: u64,
    mod_str_id: u32,
    atom: u32,
    pic: *mut Pic4,
) {
    let ov = Value(obj_raw);
    if !ov.is_object() || atom == vm.wk.proto_key {
        return;
    }
    let ptr = ov.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) || !vm.shapes.is_dict(hdr.extra) {
        return;
    }
    let sh = hdr.extra;
    let Some(desc) = vm.shapes.lookup(sh, atom) else {
        return;
    };
    if (desc.attrs & PROP_ACCESSOR) != 0 {
        return;
    }
    let icap = hdr.aux() as u32;
    let (kind, slot, aux_u32) = if desc.slot < icap {
        (PIC_OWN_INLINE, desc.slot, 0)
    } else {
        (PIC_OWN_OVERFLOW, desc.slot - icap, icap)
    };
    let mkey = (vm.state.cur_module_id << 16) | mod_str_id;
    record_mega_get_key_impl(
        vm,
        mkey,
        PicEntry {
            shape_id: sh,
            aux_u32,
            slot,
            kind_epoch: PicEntry::pack_kind_epoch(kind, 0),
        },
    );
    if !pic.is_null() {
        let p = unsafe { &mut *pic };
        if p.entries[3].shape_id == 0 {
            p.entries[3].shape_id = PIC_DICT_SENTINEL_SHAPE;
        }
    }
}

/// Cache existing writable own data slots on a dict-shaped `ObjectCell` into `mega_put` and stamp
/// `pic.entries[3].shape_id = PIC_DICT_SENTINEL_SHAPE` if empty.
///
/// @ref LLP 0007.017#23-dict-shape-getbyidputbyid-numeric-objnum-by_val--symbol-op_put_by_val-shapers-slowrs-pic_cachers-dispatch_objincc-dispatchc-emit_icrs — dict PutById via mega_put
#[inline]
pub(crate) fn record_dict_put_by_id(
    vm: &mut Vm,
    obj_raw: u64,
    mod_str_id: u32,
    atom: u32,
    pic: *mut Pic4,
) {
    let ov = Value(obj_raw);
    if !ov.is_object() || atom == vm.wk.proto_key {
        return;
    }
    let ptr = ov.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object)
        || hdr.is_frozen_cell()
        || !vm.shapes.is_dict(hdr.extra)
        || vm.shapes.is_frozen(hdr.extra)
        || vm.shapes.is_proto(hdr.extra)
    {
        return;
    }
    let sh = hdr.extra;
    let Some(desc) = vm.shapes.lookup(sh, atom) else {
        return;
    };
    if (desc.attrs & PROP_ACCESSOR) != 0 || (desc.attrs & PROP_WRITABLE) == 0 {
        return;
    }
    let icap = hdr.aux() as u32;
    let (kind, slot, aux_u32) = if desc.slot < icap {
        (PIC_OWN_INLINE, desc.slot, 0)
    } else {
        (PIC_OWN_OVERFLOW, desc.slot - icap, icap)
    };
    let mkey = (vm.state.cur_module_id << 16) | mod_str_id;
    record_mega_put_key(
        vm,
        mkey,
        PicEntry {
            shape_id: sh,
            aux_u32,
            slot,
            kind_epoch: PicEntry::pack_kind_epoch(kind, 0),
        },
    );
    if !pic.is_null() {
        let p = unsafe { &mut *pic };
        if p.entries[3].shape_id == 0 {
            p.entries[3].shape_id = PIC_DICT_SENTINEL_SHAPE;
        }
    }
}

/// Fast `OP_GET_BY_VAL` for `CELL_OBJECT` + non-negative integer index (`idx < 0x7fff_fff0`),
/// caching into 2-way `by_val_get` with raw sentinel key `0x8000_0000 | idx`.
///
/// @ref LLP 0007.017#23-dict-shape-getbyidputbyid-numeric-objnum-by_val--symbol-op_put_by_val-shapers-slowrs-pic_cachers-dispatch_objincc-dispatchc-emit_icrs — numeric obj[idx] by_val_get
#[inline]
pub(crate) fn fast_get_by_val_obj_num(
    vm: &mut Vm,
    obj: Value,
    hdr: CellHeader,
    idx: u32,
) -> Option<u64> {
    if idx >= 0x7FFF_FFF0 {
        return None;
    }
    let (sh, epoch_before) = (hdr.extra, vm.shapes.proto_epoch);
    let mut buf = [0u8; 16];
    let s = fmt_u32_stack(idx, &mut buf);
    let atom = vm.roots.atoms.intern(s);
    if vm.roots.atoms.is_oom() || vm.sync_atom_aux_bytes().is_err() {
        vm.state.status = DISPATCH_OOM;
        return Some(Value::UNDEFINED.raw());
    }
    let mut tmp = Pic4::default();
    let res = get_prop_with_ic(vm, obj, atom, Some(&mut tmp));
    if vm.shapes.proto_epoch == epoch_before {
        let ktag = 0x8000_0000u32 | idx;
        if vm.shapes.is_dict(sh) {
            if let Some(desc) = vm.shapes.lookup(sh, atom)
                && (desc.attrs & PROP_ACCESSOR) == 0
                && desc.slot <= 0x00FF_FFFF
            {
                record_by_val_get_raw(vm, sh, ktag, (PIC_OWN_INLINE << 24) | desc.slot, 0);
            }
        } else {
            let e = tmp.entries[0];
            if e.shape_id == sh {
                let k = e.kind_epoch & 0xff;
                if k == PIC_OWN_INLINE || k == PIC_OWN_OVERFLOW {
                    let real_slot = if k == PIC_OWN_INLINE {
                        e.slot
                    } else {
                        e.aux_u32.wrapping_add(e.slot)
                    };
                    if real_slot <= 0x00FF_FFFF {
                        record_by_val_get_raw(vm, sh, ktag, (PIC_OWN_INLINE << 24) | real_slot, 0);
                    }
                } else if k == PIC_PROTO_INLINE && e.slot <= 0x00FF_FFFF && e.aux_u32 != 0 {
                    record_by_val_get_raw(vm, sh, ktag, (PIC_PROTO_INLINE << 24) | e.slot, e.aux_u32);
                } else if k == PIC_ABSENT {
                    record_by_val_get_raw(vm, sh, ktag, PIC_ABSENT << 24, 0);
                }
            }
        }
    }
    Some(res.raw())
}

/// Fast `OP_PUT_BY_VAL` for `CELL_OBJECT` + non-negative integer index (`idx < 0x7fff_fff0`),
/// caching into 2-way `by_val_put` with raw sentinel key `0x8000_0000 | idx`.
#[inline]
pub(crate) fn fast_put_by_val_obj_num(
    vm: &mut Vm,
    obj: Value,
    hdr: CellHeader,
    idx: u32,
    val: Value,
) -> Option<Result<(), Value>> {
    if idx >= 0x7FFF_FFF0 {
        return None;
    }
    let (sh, epoch_before) = (hdr.extra, vm.shapes.proto_epoch);
    let mut buf = [0u8; 16];
    let s = fmt_u32_stack(idx, &mut buf);
    let atom = vm.roots.atoms.intern(s);
    if vm.roots.atoms.is_oom() || vm.sync_atom_aux_bytes().is_err() {
        vm.state.status = DISPATCH_OOM;
        return Some(Err(Value::UNDEFINED));
    }
    let mut tmp = Pic4::default();
    let res = put_prop_with_ic(vm, obj, atom, val, Some(&mut tmp));
    if res.is_ok() && vm.shapes.proto_epoch == epoch_before {
        let ktag = 0x8000_0000u32 | idx;
        if vm.shapes.is_dict(sh) {
            if !vm.shapes.is_frozen(sh)
                && !vm.shapes.is_proto(sh)
                && let Some(desc) = vm.shapes.lookup(sh, atom)
                && (desc.attrs & PROP_ACCESSOR) == 0
                && (desc.attrs & PROP_WRITABLE) != 0
                && desc.slot <= 0x00FF_FFFF
            {
                record_by_val_put_raw(vm, sh, ktag, (PIC_OWN_INLINE << 24) | desc.slot, 0);
            }
        } else {
            let e = tmp.entries[0];
            let kind = e.kind_epoch & 0xff;
            if e.shape_id == sh {
                if kind == PIC_OWN_INLINE || kind == PIC_OWN_OVERFLOW {
                    let real_slot = if kind == PIC_OWN_INLINE {
                        e.slot
                    } else {
                        e.aux_u32.wrapping_add(e.slot)
                    };
                    if real_slot <= 0x00FF_FFFF {
                        record_by_val_put_raw(vm, sh, ktag, (PIC_OWN_INLINE << 24) | real_slot, 0);
                    }
                } else if kind == PIC_ADD_INLINE && e.slot <= 0x00FF_FFFF {
                    record_by_val_put_raw(vm, sh, ktag, (PIC_ADD_INLINE << 24) | e.slot, e.aux_u32);
                }
            }
        }
    }
    Some(res)
}

/// Fast `OP_PUT_BY_VAL` for `CELL_OBJECT` + `ETAG_SYMBOL` key, caching into `mega_put`
/// with `mkey = sym_id | 0x8000_0000`.
///
/// @ref LLP 0007.017#23-dict-shape-getbyidputbyid-numeric-objnum-by_val--symbol-op_put_by_val-shapers-slowrs-pic_cachers-dispatch_objincc-dispatchc-emit_icrs — symbol OP_PUT_BY_VAL via mega_put
#[inline]
pub(crate) fn fast_put_by_val_symbol(
    vm: &mut Vm,
    obj: Value,
    hdr: CellHeader,
    key: Value,
    val: Value,
) -> Option<Result<(), Value>> {
    let sym = key.as_symbol()?;
    if sym.0 >= 0x7FFF_FFFF {
        return None;
    }
    let (sh, icap, epoch_before) = (hdr.extra, hdr.aux() as u32, vm.shapes.proto_epoch);
    let atom = vm.roots.atoms.intern_symbol(sym);
    if vm.roots.atoms.is_oom() || vm.sync_atom_aux_bytes().is_err() {
        vm.state.status = DISPATCH_OOM;
        return Some(Err(Value::UNDEFINED));
    }
    let mut tmp = Pic4::default();
    let res = put_prop_with_ic(vm, obj, atom, val, Some(&mut tmp));
    if res.is_ok() && vm.shapes.proto_epoch == epoch_before {
        let mkey = sym.0 | 0x8000_0000;
        if vm.shapes.is_dict(sh) {
            if !vm.shapes.is_frozen(sh)
                && !vm.shapes.is_proto(sh)
                && let Some(desc) = vm.shapes.lookup(sh, atom)
                && (desc.attrs & PROP_ACCESSOR) == 0
                && (desc.attrs & PROP_WRITABLE) != 0
            {
                let (kind, slot, aux_u32) = if desc.slot < icap {
                    (PIC_OWN_INLINE, desc.slot, 0)
                } else {
                    (PIC_OWN_OVERFLOW, desc.slot - icap, icap)
                };
                record_mega_put_key(
                    vm,
                    mkey,
                    PicEntry {
                        shape_id: sh,
                        aux_u32,
                        slot,
                        kind_epoch: PicEntry::pack_kind_epoch(kind, 0),
                    },
                );
            }
        } else {
            record_mega_put_key(vm, mkey, tmp.entries[0]);
        }
    }
    Some(res)
}

#[inline]
fn fmt_u32_stack(mut v: u32, buf: &mut [u8; 16]) -> &str {
    let mut i = 16usize;
    loop {
        i -= 1;
        buf[i] = b'0' + (v % 10) as u8;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    unsafe { core::str::from_utf8_unchecked(&buf[i..]) }
}

/// Fast non-negative `u32` extraction from a numeric `Value` (for `CELL_OBJECT[idx]` fast paths).
#[inline]
pub(crate) fn value_as_u32_idx(v: Value) -> Option<u32> {
    let n = v.as_f64()?;
    if n >= 0.0 && n < (0x7FFF_FFF0u32 as f64) {
        let i = n as u32;
        if (i as f64) == n {
            return Some(i);
        }
    }
    None
}

/// Out-of-line `mark_as_prototype_chain` implementation (`LLP 0007.017` §2.1): marks `ObjectCell`
/// shapes with `SHAPE_FLAG_IS_PROTO` and non-`ObjectCell` cells with `FLAG_CELL_IS_PROTO`.
pub(crate) fn mark_as_prototype_chain_impl(vm: &mut Vm, mut cur: HeapPtr32) {
    while !cur.is_null() {
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Object) => {
                let sh = hdr.extra;
                if vm.shapes.is_proto(sh) {
                    break;
                }
                if !vm.shapes.is_frozen(sh) && !vm.shapes.is_immutable_proto(sh) {
                    let new_sh = vm
                        .shapes
                        .derive_with_attrs_cleared(sh, crate::shape::SHAPE_FLAG_IS_PROTO, 0);
                    unsafe {
                        (*(vm.heap.ptr_to_raw(cur) as *mut ObjectCell)).header.extra = new_sh;
                    }
                }
                cur = unsafe { (*(vm.heap.ptr_to_raw(cur) as *const ObjectCell)).proto };
            }
            Some(
                CellKind::Closure
                | CellKind::NativeFn
                | CellKind::Array
                | CellKind::Map
                | CellKind::Set
                | CellKind::WeakMap
                | CellKind::WeakSet
                | CellKind::RegExp
                | CellKind::Promise
                | CellKind::TypedArray
                | CellKind::ArrayBuffer,
            ) => {
                unsafe {
                    (*(raw as *mut CellHeader)).meta |= ibex_heap::FLAG_CELL_IS_PROTO;
                }
                let (props, next) = unsafe {
                    match hdr.kind().unwrap() {
                        CellKind::Closure => {
                            let c = &*(raw as *const ibex_heap::ClosureCell);
                            (c.props, c.proto)
                        }
                        CellKind::NativeFn => {
                            let c = &*(raw as *const ibex_heap::NativeFnCell);
                            (c.props, c.proto)
                        }
                        CellKind::Array => {
                            let c = &*(raw as *const ibex_heap::ArrayCell);
                            (c.props, c.proto)
                        }
                        CellKind::RegExp => {
                            let c = &*(raw as *const ibex_heap::RegExpCell);
                            (c.props, c.proto)
                        }
                        CellKind::Promise => {
                            let c = &*(raw as *const ibex_heap::PromiseCell);
                            (c.props, c.proto)
                        }
                        CellKind::TypedArray => {
                            let c = &*(raw as *const ibex_heap::TypedArrayCell);
                            (c.props, c.proto)
                        }
                        CellKind::ArrayBuffer => {
                            let c = &*(raw as *const ibex_heap::ArrayBufferCell);
                            (c.props, c.proto)
                        }
                        _ => {
                            let c = &*(raw as *const ibex_heap::CollectionCell);
                            (c.props, c.proto)
                        }
                    }
                };
                if !props.is_null() {
                    mark_as_prototype_chain_impl(vm, props);
                }
                cur = next;
            }
            Some(CellKind::WeakRef) => {
                unsafe {
                    (*(raw as *mut CellHeader)).meta |= ibex_heap::FLAG_CELL_IS_PROTO;
                }
                cur = unsafe { (*(raw as *const ibex_heap::WeakRefCell)).proto };
            }
            _ => break,
        }
    }
}

/// Dense-storage Rust fast path for `Array.prototype.fill(val, start, end)` (handles `len > 64`
/// and empty-storage `new Array(n).fill(x)` while warming `array_push_clean_epoch`).
///
/// @ref LLP 0007.017#24-spread-push-arrayappenditerable411--functionapply--arraypush-multi-arg-arraypush33--dense-arrayfill48-dispatch_fast_extrac-dispatch_callincc-dispatch_nativec-arrayrs-iter_opsrs-fast_pathsrs — dense Array.prototype.fill
pub(crate) fn try_fast_array_fill(
    vm: &mut Vm,
    this_val: Value,
    args: &[Value],
) -> Result<Option<Value>, Value> {
    crate::pic_cache::refresh_array_push_clean_epoch(vm);
    if !this_val.is_object()
        || args.len() > 3
        || vm.state.array_push_clean_epoch != vm.shapes.proto_epoch
    {
        return Ok(None);
    }
    let ptr = this_val.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array)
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
    let a1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let a2 = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let clamp = |n: f64, l: usize| -> usize {
        if n.is_nan() || n == 0.0 {
            0
        } else if n.is_infinite() {
            if n.is_sign_negative() { 0 } else { l }
        } else {
            let t = n.trunc();
            if t < 0.0 {
                let s = (l as f64) + t;
                if s <= 0.0 { 0 } else { s as usize }
            } else if t >= l as f64 {
                l
            } else {
                t as usize
            }
        }
    };
    let start = if a1.is_undefined() {
        0
    } else if let Some(n) = a1.as_f64() {
        clamp(n, len)
    } else {
        return Ok(None);
    };
    let end = if a2.is_undefined() {
        len
    } else if let Some(n) = a2.as_f64() {
        clamp(n, len)
    } else {
        return Ok(None);
    };
    if start >= end {
        return Ok(Some(this_val));
    }
    let count = end - start;
    if count >= 1024 {
        vm.charge_runtime_fuel((count as u64) / 4)
            .map_err(|_| Value::UNDEFINED)?;
    }
    let fill_val = args.first().copied().unwrap_or(Value::UNDEFINED);
    let ek = hdr.aux();
    if ek == ibex_heap::ElementsKind::PackedDouble as u16
        && let Some(dv) = fill_val.as_f64()
        && !storage.is_null()
    {
        let st_raw = vm.heap.ptr_to_raw(storage);
        let da = unsafe { &mut *(st_raw as *mut ibex_heap::DoubleArrayCell) };
        if end <= da.header.extra as usize && start <= da.len as usize {
            let ds = unsafe {
                core::slice::from_raw_parts_mut(
                    st_raw.add(core::mem::size_of::<ibex_heap::DoubleArrayCell>()) as *mut f64,
                    end,
                )
            };
            ds[start..end].fill(dv);
            if end as u32 > da.len {
                da.len = end as u32;
            }
            return Ok(Some(this_val));
        }
    }
    if (ek == ibex_heap::ElementsKind::PackedValues as u16
        || ek == ibex_heap::ElementsKind::HoleyValues as u16)
        && !storage.is_null()
    {
        let mut scope = vm.root_scope();
        let h_this = scope.root(this_val);
        let sv = scope
            .vm()
            .pack_small_value(fill_val)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let arr_live = scope.get_ptr(h_this);
        let vm = scope.vm();
        let st = unsafe { (*(vm.heap.ptr_to_raw(arr_live) as *const ibex_heap::ArrayCell)).storage };
        if !st.is_null() {
            let st_raw = vm.heap.ptr_to_raw(st);
            let sva = unsafe { &mut *(st_raw as *mut ibex_heap::SmallValueArrayCell) };
            if end <= sva.header.extra as usize {
                let ss = unsafe {
                    core::slice::from_raw_parts_mut(
                        st_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                            as *mut ibex_value::SmallValue,
                        end,
                    )
                };
                ss[start..end].fill(sv);
                if end as u32 > sva.len {
                    sva.len = end as u32;
                }
                vm.heap.write_barrier_sv(st, sv);
                return Ok(Some(Value::from_object(arr_live)));
            }
        }
    }
    Ok(None)
}

/// Dense batch append for `ArrayAppendIterable(dst, src)` when both are clean `CELL_ARRAY`s.
pub(crate) fn try_fast_append_array(vm: &mut Vm, dst: HeapPtr32, src: HeapPtr32) -> bool {
    if dst == src {
        return false;
    }
    let (dhdr, shdr) = unsafe {
        (
            *(vm.heap.ptr_to_raw(dst) as *const CellHeader),
            *(vm.heap.ptr_to_raw(src) as *const CellHeader),
        )
    };
    if dhdr.kind() != Some(CellKind::Array)
        || shdr.kind() != Some(CellKind::Array)
        || (dhdr.meta & (ibex_heap::FLAG_FROZEN | ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS)) != 0
        || (shdr.meta & ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS) != 0
    {
        return false;
    }
    let (dlen, slen) = (dhdr.extra as usize, shdr.extra as usize);
    if slen == 0 {
        return true;
    }
    let (dek, sek) = (dhdr.aux(), shdr.aux());
    let pv = ibex_heap::ElementsKind::PackedValues as u16;
    let hv = ibex_heap::ElementsKind::HoleyValues as u16;
    if !((dek == pv || dek == hv) && (sek == pv || sek == hv)) {
        return false;
    }
    let (d_st, s_st) = unsafe {
        (
            (*(vm.heap.ptr_to_raw(dst) as *const ibex_heap::ArrayCell)).storage,
            (*(vm.heap.ptr_to_raw(src) as *const ibex_heap::ArrayCell)).storage,
        )
    };
    if s_st.is_null() {
        return false;
    }
    let s_slen = unsafe { (*(vm.heap.ptr_to_raw(s_st) as *const ibex_heap::SmallValueArrayCell)).len as usize };
    if slen > s_slen {
        return false;
    }
    if sek == hv {
        let ss = unsafe {
            core::slice::from_raw_parts(
                vm.heap
                    .ptr_to_raw(s_st)
                    .add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                    as *const ibex_value::SmallValue,
                slen,
            )
        };
        if ss.contains(&ibex_value::SmallValue::EMPTY) {
            return false;
        }
    }
    let Some(nlen) = dlen.checked_add(slen) else {
        return false;
    };
    if nlen > u32::MAX as usize {
        return false;
    }
    if !d_st.is_null() {
        let (dcap, d_slen) = unsafe {
            let sva = &*(vm.heap.ptr_to_raw(d_st) as *const ibex_heap::SmallValueArrayCell);
            (sva.header.extra as usize, sva.len as usize)
        };
        if nlen <= dcap && d_slen >= dlen {
            unsafe {
                let s_raw = vm.heap.ptr_to_raw(s_st);
                let d_raw = vm.heap.ptr_to_raw(d_st);
                let src_sl = core::slice::from_raw_parts(
                    s_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                        as *const ibex_value::SmallValue,
                    slen,
                );
                let dst_sl = core::slice::from_raw_parts_mut(
                    d_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                        as *mut ibex_value::SmallValue,
                    nlen,
                );
                dst_sl[dlen..nlen].copy_from_slice(src_sl);
                (*(d_raw as *mut ibex_heap::SmallValueArrayCell)).len = nlen as u32;
                (*(vm.heap.ptr_to_raw(dst) as *mut ibex_heap::ArrayCell)).header.extra = nlen as u32;
            }
            if !vm.heap.is_nursery(d_st) {
                let d_raw = vm.heap.ptr_to_raw(d_st);
                for i in dlen..nlen {
                    let sv = unsafe {
                        *(d_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                            as *const ibex_value::SmallValue)
                            .add(i)
                    };
                    vm.heap.write_barrier_sv(d_st, sv);
                }
            }
            return true;
        }
    }
    false
}

/// Fast-path `Array.prototype.{map,filter,forEach,some,every,find,findIndex}` on dense clean arrays
/// (`LLP 0007.017` §2.5), bypassing `array_species_create`, `elem_has`, `elem_get`, and
/// `create_data_property_idx` while re-validating array state after each callback invocation.
///
/// @ref LLP 0007.017#25-dense-array-higher-order-methods-faster-objectrest--async--await-microtask-fast-path-fast_pathsrs-array_genericrs-iter_opsrs-promise_es2024rs-promisers-dispatch_fast_extrac — dense Array HOFs
pub(crate) fn try_fast_array_iter(
    vm: &mut Vm,
    op: crate::array_generic::IterOp,
    this_val: Value,
    args: &[Value],
) -> Result<Option<Value>, Value> {
    use crate::array_generic::IterOp;
    if matches!(op, IterOp::FindLast | IterOp::FindLastIndex) || !this_val.is_object() {
        return Ok(None);
    }
    crate::pic_cache::refresh_array_push_clean_epoch(vm);
    if vm.state.array_push_clean_epoch != vm.shapes.proto_epoch {
        return Ok(None);
    }
    let ap = vm.roots.intrinsics.array_proto;
    let ptr = this_val.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array)
        || (hdr.meta & ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS) != 0
        || hdr.aux() > ibex_heap::ElementsKind::HoleyValues as u16
    {
        return Ok(None);
    }
    let (proto, props) = unsafe {
        let a = &*(raw as *const ibex_heap::ArrayCell);
        (a.proto, a.props)
    };
    if !props.is_null() || proto != ap {
        return Ok(None);
    }
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !crate::proxy::is_callable(vm, cb) {
        return Ok(None);
    }
    let needs_out = matches!(op, IterOp::Map | IterOp::Filter);
    if needs_out {
        if vm.state.array_ctor_slot >= 256 {
            return Ok(None);
        }
        let ctor_live = crate::object::read_own_slot(vm, ap, vm.state.array_ctor_slot);
        if ctor_live != Value::from_object(vm.roots.intrinsics.array_ctor) {
            return Ok(None);
        }
    }
    let len = hdr.extra as usize;
    let this_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_cb = scope.root(cb);
    let h_this_arg = scope.root(this_arg);
    let h_arr = scope.root(this_val);
    let h_out = if matches!(op, IterOp::Map) {
        let prefix_len = len.min(65536);
        let out = crate::array::alloc_array(
            scope.vm(),
            prefix_len,
            ibex_heap::ElementsKind::HoleyValues,
        )
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let h_o = scope.root(Value::from_object(out));
        if len > 0 {
            let vm = scope.vm();
            if len > 65536 {
                crate::array::array_set_length(vm, out, len as u32)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            let out_live = scope.get_ptr(h_o);
            let vm = scope.vm();
            unsafe {
                let ac = vm.heap.ptr_to_raw(out_live) as *mut ibex_heap::ArrayCell;
                let st = (*ac).storage;
                if !st.is_null() {
                    let sva = vm.heap.ptr_to_raw(st) as *mut ibex_heap::SmallValueArrayCell;
                    if ((*sva).header.extra as usize) >= prefix_len {
                        (*sva).len = prefix_len as u32;
                    }
                }
                (*ac).header.extra = len as u32;
            }
        }
        Some(h_o)
    } else if matches!(op, IterOp::Filter) {
        let out = crate::array::alloc_array(
            scope.vm(),
            len.min(8),
            ibex_heap::ElementsKind::PackedValues,
        )
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        Some(scope.root(Value::from_object(out)))
    } else {
        None
    };

    let skip_holes = matches!(
        op,
        IterOp::Map | IterOp::Filter | IterOp::ForEach | IterOp::Some | IterOp::Every
    );
    let cb0 = scope.get(h_cb);
    let fast_cb = crate::array::resolve_fast_closure(scope.vm(), cb0);
    let mut out_all_filled = true;
    for i in 0..len {
        if (i & 1023) == 1023 {
            scope
                .vm()
                .charge_runtime_fuel(1024)
                .map_err(|_| Value::UNDEFINED)?;
        }
        let arr_live = scope.get(h_arr);
        let arr_ptr = arr_live.as_ptr().unwrap();
        // Fast direct element read (re-validating array state after any previous callback!).
        let direct_elem: Option<Option<Value>> = {
            let vm_r = scope.vm_ref();
            let a_raw = vm_r.heap.ptr_to_raw(arr_ptr);
            let a_hdr = unsafe { *(a_raw as *const CellHeader) };
            let a_cell = unsafe { &*(a_raw as *const ibex_heap::ArrayCell) };
            if (a_hdr.meta & ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS) == 0
                && a_cell.props.is_null()
                && a_cell.proto == vm_r.roots.intrinsics.array_proto
                && !a_cell.storage.is_null()
            {
                let ek = a_hdr.aux();
                let st_raw = vm_r.heap.ptr_to_raw(a_cell.storage);
                if ek == ibex_heap::ElementsKind::PackedDouble as u16 {
                    let da_len = unsafe { (*(st_raw as *const ibex_heap::DoubleArrayCell)).len as usize };
                    if i < da_len && i < a_hdr.extra as usize {
                        let dv = unsafe {
                            *(st_raw.add(core::mem::size_of::<ibex_heap::DoubleArrayCell>())
                                as *const f64)
                                .add(i)
                        };
                        Some(Some(Value::from_f64(dv)))
                    } else {
                        None
                    }
                } else if ek == ibex_heap::ElementsKind::PackedValues as u16
                    || ek == ibex_heap::ElementsKind::HoleyValues as u16
                {
                    let sv_len =
                        unsafe { (*(st_raw as *const ibex_heap::SmallValueArrayCell)).len as usize };
                    if i < sv_len && i < a_hdr.extra as usize {
                        let sv = unsafe {
                            *(st_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                                as *const ibex_value::SmallValue)
                                .add(i)
                        };
                        if sv != ibex_value::SmallValue::EMPTY {
                            Some(Some(vm_r.unpack_small_value(sv)))
                        } else {
                            None // Hole: check prototype via generic elem_has/elem_get
                        }
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else {
                None
            }
        };

        let mut iter = scope.sub_scope();
        let elem = match direct_elem {
            Some(Some(v)) => v,
            Some(None) => {
                out_all_filled = false;
                continue;
            }
            None => {
                if skip_holes && !crate::array_generic::elem_has(iter.vm(), arr_live, i as u64)? {
                    out_all_filled = false;
                    continue;
                }
                let arr_live = iter.get(h_arr);
                crate::array_generic::elem_get(iter.vm(), arr_live, i as u64)?
            }
        };
        let h_elem = iter.root(elem);
        let cb_live = iter.get(h_cb);
        let ta_live = iter.get(h_this_arg);
        let arr_live = iter.get(h_arr);
        let r = crate::array::call_iter_cb(
            iter.vm(),
            fast_cb,
            cb_live,
            ta_live,
            &[elem, Value::from_f64(i as f64), arr_live],
        )?;
        let elem_live = iter.get(h_elem);
        match op {
            IterOp::Map => {
                let h_r = iter.root(r);
                let out_ptr = iter.get_ptr(h_out.unwrap());
                if i < 65536 {
                    let rv = iter.get(h_r);
                    let sv = iter
                        .vm()
                        .pack_small_value(rv)
                        .map_err(|_| iter.vm().make_range_error("Out of memory"))?;
                    let out_ptr = iter.get_ptr(h_out.unwrap());
                    let vm = iter.vm();
                    let st = unsafe {
                        (*(vm.heap.ptr_to_raw(out_ptr) as *const ibex_heap::ArrayCell)).storage
                    };
                    unsafe {
                        let st_raw = vm.heap.ptr_to_raw(st);
                        *(st_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                            as *mut ibex_value::SmallValue)
                            .add(i) = sv;
                    }
                    vm.heap.write_barrier_sv(st, sv);
                } else {
                    let o = Value::from_object(out_ptr);
                    crate::es2024_wave2::create_data_property_idx(iter.vm(), o, i as u64, r)?;
                }
            }
            IterOp::Filter => {
                let truthy = unsafe { crate::string::value_to_bool(iter.vm_ref().heap.cage_base(), r) };
                if truthy {
                    let out_ptr = iter.get_ptr(h_out.unwrap());
                    crate::array::array_push(iter.vm(), out_ptr, elem_live)
                        .map_err(|_| iter.vm().make_range_error("Out of memory"))?;
                }
            }
            IterOp::Some => {
                if unsafe { crate::string::value_to_bool(iter.vm_ref().heap.cage_base(), r) } {
                    return Ok(Some(Value::TRUE));
                }
            }
            IterOp::Every => {
                if !unsafe { crate::string::value_to_bool(iter.vm_ref().heap.cage_base(), r) } {
                    return Ok(Some(Value::FALSE));
                }
            }
            IterOp::Find => {
                if unsafe { crate::string::value_to_bool(iter.vm_ref().heap.cage_base(), r) } {
                    return Ok(Some(elem_live));
                }
            }
            IterOp::FindIndex
                if unsafe { crate::string::value_to_bool(iter.vm_ref().heap.cage_base(), r) } =>
            {
                return Ok(Some(Value::from_f64(i as f64)));
            }
            _ => {}
        }
    }
    if matches!(op, IterOp::Map) && out_all_filled && len <= 65536 {
        let out_ptr = scope.get_ptr(h_out.unwrap());
        let vm = scope.vm();
        unsafe {
            let ac = vm.heap.ptr_to_raw(out_ptr) as *mut ibex_heap::ArrayCell;
            let meta = (*ac).header.meta;
            (*ac).header.meta =
                (meta & 0x0000_FFFF) | ((ibex_heap::ElementsKind::PackedValues as u32) << 16);
        }
    }
    Ok(Some(match op {
        IterOp::Map | IterOp::Filter => scope.get(h_out.unwrap()),
        IterOp::Some => Value::FALSE,
        IterOp::Every => Value::TRUE,
        IterOp::FindIndex => Value::from_f64(-1.0),
        _ => Value::UNDEFINED,
    }))
}

/// Fast-path `Array.prototype.join(sep)` for dense arrays of 1-byte strings / `null` / `undefined`
/// (`LLP 0007.017` §2.5), avoiding per-element `elem_get`, UTF-16 counting, and intermediate `String` copies.
pub(crate) fn try_fast_array_join(
    vm: &mut Vm,
    this_val: Value,
    sep_val: Value,
) -> Result<Option<Value>, Value> {
    if !this_val.is_object() || !vm.join.receivers.is_empty() {
        return Ok(None);
    }
    let ptr = this_val.as_ptr().unwrap();
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array)
        || (hdr.meta & ibex_heap::FLAG_ARRAY_HAS_INDEX_PROPS) != 0
        || hdr.aux() > ibex_heap::ElementsKind::HoleyValues as u16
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
    let sep_ptr: Option<HeapPtr32> = if sep_val.is_undefined() {
        None
    } else if sep_val.is_string() {
        let sp = sep_val.as_ptr().unwrap();
        let (_, is_tb, _, _) = unsafe { crate::string::string_parts(&vm.heap, sp) };
        if is_tb {
            return Ok(None);
        }
        Some(sp)
    } else {
        return Ok(None);
    };
    let len = hdr.extra as usize;
    if len == 0 {
        let empty = vm
            .get_empty_str()
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Some(Value::from_string(empty)));
    }
    let ek = hdr.aux();
    if ek != ibex_heap::ElementsKind::PackedValues as u16
        && ek != ibex_heap::ElementsKind::HoleyValues as u16
    {
        return Ok(None);
    }
    if storage.is_null() {
        return Ok(None);
    }
    let st_raw = vm.heap.ptr_to_raw(storage);
    let sv_len = unsafe { (*(st_raw as *const ibex_heap::SmallValueArrayCell)).len as usize };
    if len > sv_len {
        return Ok(None);
    }
    let slots = unsafe {
        core::slice::from_raw_parts(
            st_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                as *const ibex_value::SmallValue,
            len,
        )
    };
    if len == 1 {
        let sv = slots[0];
        if sv == ibex_value::SmallValue::EMPTY {
            return Ok(None);
        }
        let v = vm.unpack_small_value(sv);
        if v.is_string() {
            return Ok(Some(v));
        }
        if v.is_null() || v.is_undefined() {
            let empty = vm
                .get_empty_str()
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            return Ok(Some(Value::from_string(empty)));
        }
        return Ok(None);
    }
    if len >= 1024 {
        vm.charge_runtime_fuel((len as u64) / 4)
            .map_err(|_| Value::UNDEFINED)?;
    }
    let max_join_bytes = vm
        .heap
        .max_heap_bytes
        .saturating_sub(vm.heap.charged_bytes())
        .min(16 * 1024 * 1024);
    let sep_len = match sep_ptr {
        None => 1usize,
        Some(sp) => unsafe { crate::string::string_parts(&vm.heap, sp).0.len() },
    };
    let mut total_bytes: usize = 0;
    for (i, &sv) in slots.iter().enumerate() {
        if i > 0 {
            total_bytes = match total_bytes.checked_add(sep_len) {
                Some(t) if t <= max_join_bytes => t,
                _ => return Ok(None),
            };
        }
        if sv == ibex_value::SmallValue::EMPTY {
            return Ok(None);
        }
        let v = vm.unpack_small_value(sv);
        if v.is_null() || v.is_undefined() {
            continue;
        }
        if !v.is_string() {
            return Ok(None);
        }
        let (raw_b, is_tb, _, _) = unsafe { crate::string::string_parts(&vm.heap, v.as_ptr().unwrap()) };
        if is_tb {
            return Ok(None);
        }
        total_bytes = match total_bytes.checked_add(raw_b.len()) {
            Some(t) if t <= max_join_bytes => t,
            _ => return Ok(None),
        };
    }
    let mut buf = Vec::with_capacity(total_bytes);
    let sep_bytes: &[u8] = match sep_ptr {
        None => b",",
        Some(sp) => unsafe { crate::string::string_parts(&vm.heap, sp).0 },
    };
    for (i, &sv) in slots.iter().enumerate() {
        if i > 0 && !sep_bytes.is_empty() {
            buf.extend_from_slice(sep_bytes);
        }
        let v = vm.unpack_small_value(sv);
        if v.is_string() {
            let (raw_b, _, _, _) = unsafe { crate::string::string_parts(&vm.heap, v.as_ptr().unwrap()) };
            buf.extend_from_slice(raw_b);
        }
    }
    let out = vm
        .alloc_ascii_owned(buf)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Some(Value::from_string(out)))
}

/// Extended `RegExpFastEntry` builder (`kind == 8`: `[Class] | a(?=b)` global tokenizer pattern).
///
/// @ref LLP 0007.018#24-graphql-engine--postcss-gval-regexpprototypetest172--dense-arrayprototypeconcat46-dispatch_fast_w16c-dispatch_objincc-dispatch_nativec — kind 8 RegExpFastEntry for Class | a(?=b)
pub(crate) fn build_regexp_fast_entry_ext(
    c: &crate::regexp::CompiledRegExp,
) -> crate::abi::RegExpFastEntry {
    use crate::regexp::Op;
    let base = crate::regexp_fast::build_regexp_fast_entry(c);
    if (base.kind != 0 && base.kind != 6)
        || (c.flags & (crate::regexp::FLAG_I | crate::regexp::FLAG_U)) != 0
    {
        return base;
    }
    if c.ops.len() == 8
        && matches!(c.ops[0], Op::Save(0))
        && matches!(c.ops[1], Op::Split(2, 4))
        && let Op::Class(cid) = c.ops[2]
        && matches!(c.ops[3], Op::Jump(6))
        && let Op::Lit(a) = c.ops[4]
        && let Op::Lookaround(sub, true, false) = c.ops[5]
        && matches!(c.ops[6], Op::Save(1))
        && matches!(c.ops[7], Op::Match)
        && a < 128
        && let Some(sp) = c.sub_progs.get(sub as usize)
        && sp.ops.len() == 2
        && let Op::Lit(b) = sp.ops[0]
        && matches!(sp.ops[1], Op::Match)
        && b < 128
    {
        let cls = &c.classes[cid as usize];
        if cls.unicode_props.is_empty() {
            let mut m = [0u64; 2];
            for ch in 0..128u8 {
                if cls.matches(ch as u16, false) {
                    m[(ch >> 6) as usize] |= 1u64 << (ch & 63);
                }
            }
            let bail = u32::from(
                cls.negated
                    || cls.specials != 0
                    || !cls.ranges.is_empty()
                    || !cls.astral_ranges.is_empty(),
            );
            return crate::abi::RegExpFastEntry {
                mask_lo: m[0],
                mask_hi: m[1],
                kind: 8,
                aux: ((a as u32) << 16) | ((b as u32) << 8) | bail,
            };
        }
    }
    base
}

#[cfg(test)]
mod wave15_tests {
    use crate::{Vm, VmConfig};
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_value::Value;

    fn run_vm(src: &str, gc_stress: bool) -> (Vm, Value) {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
        let cfg = VmConfig {
            lockdown: false,
            ..VmConfig::default()
        };
        let mut vm = Vm::new(cfg).expect("vm");
        if gc_stress {
            vm.heap.gc_stress = true;
            vm.state.gc_stress = 1;
        }
        vm.run_module(ibc).expect("eval");
        let a = vm.roots.atoms.intern("__out");
        let g = Value::from_object(vm.roots.intrinsics.global_obj);
        let out = crate::object::get_prop_by_atom(&mut vm, g, a);
        (vm, out)
    }

    #[test]
    fn wave15_proto_epoch_flag_super_and_from_char_code() {
        let src = r#"
            function makeNonProto() { return function f() {}; }
            const p0 = { tag: 7 };
            for (let i = 0; i < 60; i++) {
                const fn = makeNonProto();
                Object.setPrototypeOf(fn, p0);
            }
            // Non-ObjectCell prototype chain invalidation must still bump when mutated
            function protoFn() {}
            protoFn.x = 11;
            const child = Object.create(protoFn);
            let sum = 0;
            for (let i = 0; i < 6; i++) sum += child.x;
            Object.setPrototypeOf(protoFn, { y: 29 });
            sum += child.y;

            class Base {
                constructor(v) { this.v = v; }
                compute(k) { return this.v * k; }
            }
            class Derived extends Base {
                constructor(v) { super(v + 1); }
                compute(k) { return super.compute(k) + 3; }
            }
            const d = new Derived(4);
            let supSum = 0;
            for (let i = 0; i < 10; i++) supSum += d.compute(2); // 10 * (5*2 + 3) = 130

            const sEmpty = String.fromCharCode();
            const s1 = String.fromCharCode(65);
            const sLat = String.fromCharCode(233);
            const sMulti = String.fromCharCode(104, 105, 33, 233);
            const sWide = String.fromCharCode(0x2603, 65);
            globalThis.__out = (sum === 95 && supSum === 130 && sEmpty === ''
                && s1 === 'A' && sLat.charCodeAt(0) === 233
                && sMulti.length === 4 && sMulti.charCodeAt(3) === 233
                && sWide.length === 2 && sWide.charCodeAt(0) === 0x2603) ? 1 : 0;
        "#;
        for stress in [false, true] {
            let (vm, out) = run_vm(src, stress);
            assert_eq!(out.as_f64(), Some(1.0), "gc_stress={stress}");
            if !stress {
                // 60 non-proto Function setPrototypeOf calls must NOT have caused 60 bumps.
                assert!(
                    vm.shapes.proto_epoch < 30,
                    "spurious proto_epoch bumps: {}",
                    vm.shapes.proto_epoch
                );
            }
        }
    }

    #[test]
    fn wave15_dict_ic_numeric_obj_and_symbol_put_soundness() {
        let src = r#"
            "use strict";
            const d = { a: 1, b: 2, c: 3, delMe: 9 };
            delete d.delMe; // force dict shape
            let s = 0;
            for (let i = 0; i < 20; i++) {
                d.a = i + 1;
                d.b = i * 2;
                s += d.a + d.b + d.c;
            }
            Object.defineProperty(d, 'ro', { value: 42, writable: false, configurable: true });
            let threwRo = false;
            try { d.ro = 99; } catch (e) { threwRo = (e instanceof TypeError); }

            // Numeric keys on ordinary & dict objects
            const nObj = { 0: 10, 1: 20, 2: 30 };
            let nSum = 0;
            for (let i = 0; i < 15; i++) {
                nObj[i % 3] = nObj[i % 3] + 1;
                nSum += nObj[i % 3];
            }
            delete nObj[2];
            nObj[2] = 50;
            nSum += nObj[2];

            // Symbol OP_PUT_BY_VAL + delete + non-writable guard
            const sym = Symbol('k');
            const so = {};
            so[sym] = 1;
            let symSum = 0;
            for (let i = 0; i < 10; i++) {
                so[sym] = i * 3;
                symSum += so[sym];
            }
            Object.defineProperty(so, sym, { value: 7, writable: false });
            let symThrew = false;
            try { so[sym] = 8; } catch (e) { symThrew = (e instanceof TypeError); }

            globalThis.__out = (s === 650 && threwRo && d.ro === 42
                && nSum === 395 && symSum === 135 && symThrew && so[sym] === 7) ? 1 : 0;
        "#;
        for stress in [false, true] {
            let (_, out) = run_vm(src, stress);
            assert_eq!(out.as_f64(), Some(1.0), "gc_stress={stress}");
        }
    }

    #[test]
    fn wave15_spread_push_fill_dense_array_methods_and_object_rest() {
        let src = r#"
            // Spread-push + Function.apply(Array.push) + multi-arg push + HoleyValues push
            const a = [];
            const b = [1, 2, 3, 4];
            a.push(...b);
            Array.prototype.push.apply(a, [5, 6]);
            a.push(7.5, 8.5, 9.5, 10.5);
            const h = new Array(3);
            h.push(99, 100);
            const filledSmall = new Array(10).fill(7);
            const filledBig = new Array(150).fill(3);
            filledSmall.fill(9, -3, -1);

            // Dense Array higher-order methods + mid-loop mutation + Symbol.species
            const nums = [1, 2, 3, 4, 5];
            const mapped = nums.map((x, i) => x * 2 + i);
            const filtered = nums.filter(x => x % 2 === 1);
            let fe = 0;
            nums.forEach(x => { fe += x; });
            const has4 = nums.some(x => x === 4);
            const allPos = nums.every(x => x > 0);
            const found = nums.find(x => x > 3);
            const foundIdx = nums.findIndex(x => x > 3);
            const joined = ['ab', 'cd', null, undefined, 'ef'].join('-');
            const joinedDef = ['x', 'y'].join();

            // Mutation during map must observe mutated elements and ignore elements pushed past initial len
            const mut = [10, 20, 30];
            const mutOut = mut.map((v, i, arr) => {
                if (i === 0) { arr[1] = 200; arr.push(999); }
                return v;
            });

            class SubArr extends Array {
                static get [Symbol.species]() { return Array; }
            }
            const sub = new SubArr(1, 2, 3);
            const subMapped = sub.map(x => x + 1);

            // ObjectRest
            const srcObj = { a: 1, b: 2, c: 3, d: 4, e: 5 };
            const { a: _a, d: _d, ...rest } = srcObj;

            globalThis.__out = (a.length === 10 && a[9] === 10.5
                && h.length === 5 && !(0 in h) && h[3] === 99 && h[4] === 100
                && filledSmall[7] === 9 && filledSmall[8] === 9 && filledSmall[9] === 7
                && filledBig.length === 150 && filledBig[149] === 3
                && mapped.join(',') === '2,5,8,11,14'
                && filtered.join(',') === '1,3,5'
                && fe === 15 && has4 && allPos && found === 4 && foundIdx === 3
                && joined === 'ab-cd---ef' && joinedDef === 'x,y'
                && mutOut.join(',') === '10,200,30'
                && subMapped instanceof Array && !(subMapped instanceof SubArr)
                && rest.b === 2 && rest.c === 3 && rest.e === 5 && !('a' in rest) && !('d' in rest)) ? 1 : 0;
        "#;
        for stress in [false, true] {
            let (_, out) = run_vm(src, stress);
            assert_eq!(out.as_f64(), Some(1.0), "gc_stress={stress}");
        }
    }

    #[test]
    fn wave15_async_await_and_promise_resolve_fast_paths() {
        let src = r#"
            async function run() {
                const p0 = await Promise.resolve();
                const p1 = await Promise.resolve(41);
                const p2 = await Promise.resolve({ k: 2 });
                const prim = await 10;
                const plain = await { v: 20 };
                let caught = 0;
                try { await Promise.reject(7); } catch (e) { caught = e; }
                const thenable = { then(res) { res(100); } };
                const t1 = await thenable;
                const t2 = await Promise.resolve(thenable);
                let faSum = 0;
                for await (const item of [1, { n: 2 }, Promise.resolve(3)]) {
                    faSum += (typeof item === 'object') ? item.n : item;
                }
                return (p0 === undefined && p1 === 41 && p2.k === 2
                    && prim === 10 && plain.v === 20 && caught === 7
                    && t1 === 100 && t2 === 100 && faSum === 6) ? 1 : 0;
            }
            globalThis.__out = 0;
            run().then(v => { globalThis.__out = v; });
        "#;
        for stress in [false, true] {
            let (_, out) = run_vm(src, stress);
            assert_eq!(out.as_f64(), Some(1.0), "gc_stress={stress}");
        }
    }

    #[test]
    fn wave16_iter_symbol_multi_assign_overflow_put_and_reflect() {
        let src = r#"
            // Per-prototype synthetic Symbol.iterator on Map/Set/Array iterators
            const m = new Map([['a', 1], ['b', 2]]);
            const s = new Set([10, 20]);
            const arr = [100, 200];
            let itSum = 0;
            for (let r = 0; r < 6; r++) {
                for (const [, v] of m.entries()) itSum += v;
                for (const v of s.values()) itSum += v;
                for (const v of arr.values()) itSum += v;
            }
            // Multi-arg Object.assign with null/undefined skip + String.prototype.valueOf
            const a1 = { x: 1, y: 2 }, a2 = { z: 3 }, a3 = { y: 20, w: 4 };
            let maSum = 0;
            for (let i = 0; i < 10; i++) {
                const t = Object.assign({}, null, a1, undefined, a2, a3);
                maSum += t.x + t.y + t.z + t.w;
            }
            const sv = 'hello'.valueOf() + 'world'.toString();

            // PIC_ADD_OVERFLOW (>16 own properties added repeatedly on fresh objects)
            function makeBig(k) {
                const o = {};
                o.p0 = k; o.p1 = 1; o.p2 = 2; o.p3 = 3; o.p4 = 4; o.p5 = 5; o.p6 = 6; o.p7 = 7;
                o.p8 = 8; o.p9 = 9; o.p10 = 10; o.p11 = 11; o.p12 = 12; o.p13 = 13; o.p14 = 14;
                o.p15 = 15; o.p16 = k + 16; o.p17 = k + 17; o.p18 = k + 18; o.p19 = k + 19;
                return o;
            }
            let bigSum = 0;
            for (let i = 0; i < 12; i++) {
                const b = makeBig(i);
                bigSum += b.p0 + b.p16 + b.p19;
            }

            // Reflect.get on overflow prototype slot + Reflect.apply forwarding
            const proto = {};
            for (let i = 0; i < 30; i++) proto['m' + i] = i * 10;
            const child = Object.create(proto);
            let rgSum = 0;
            for (let i = 0; i < 10; i++) rgSum += Reflect.get(child, 'm25', child);
            const pushed = [1, 2];
            const nlen = Reflect.apply(Array.prototype.push, pushed, [3, 4, 5]);
            const cc = Reflect.apply(String.fromCharCode, null, [65, 66, 67]);

            globalThis.__out = (itSum === 6 * 333 && maSum === 280 && sv === 'helloworld'
                && bigSum === 618 && rgSum === 2500
                && nlen === 5 && pushed[4] === 5 && cc === 'ABC') ? 1 : 0;
        "#;
        for stress in [false, true] {
            let (_, out) = run_vm(src, stress);
            assert_eq!(out.as_f64(), Some(1.0), "gc_stress={stress}");
        }
    }

    #[test]
    fn wave16_protocols_builtins_global_regexp_concat_oob_and_push_grow() {
        let src = r#"
            // OP_ARRAY_PUSH nursery growth (PackedDouble -> PackedValues + >64 elems)
            const pd = [];
            for (let i = 0; i < 100; i++) pd.push(i + 0.5);
            pd.push('str');
            const pv = [];
            for (let i = 0; i < 80; i++) pv.push({ i });

            // ArrayBuffer.isView, isFinite, Number, parseFloat, substr, lastIndexOf
            const ab = new ArrayBuffer(8);
            const u8 = new Uint8Array(ab);
            const dv = new DataView(ab);
            const viewsOk = ArrayBuffer.isView(u8) && ArrayBuffer.isView(dv)
                && !ArrayBuffer.isView(ab) && !ArrayBuffer.isView({}) && !ArrayBuffer.isView([1])
                && !ArrayBuffer.isView('x') && !ArrayBuffer.isView(null);
            const finOk = isFinite(42) && isFinite(-3.5) && !isFinite(Infinity) && !isFinite(NaN)
                && isFinite(null) && isFinite(true) && !isFinite(undefined);
            const numOk = Number() === 0 && Number('  -42.25 ') === -42.25 && Number('  ') === 0
                && Number(true) === 1 && Number(null) === 0 && Number.isNaN(Number('abc'))
                && parseFloat(' 12.5px') === 12.5 && parseFloat('-0.125x') === -0.125
                && Number.isNaN(parseFloat('  '));
            const strOk = 'abcdef'.substr(2, 3) === 'cde' && 'abcdef'.substr(-2) === 'ef'
                && 'abcdef'.substr(2, 0) === '' && 'ababa'.lastIndexOf('ba') === 3
                && 'ababa'.lastIndexOf('ba', 2) === 1 && 'ababa'.lastIndexOf('z') === -1;

            // Global single-char-class RegExp.prototype.test + lastIndex update
            const re = /[ \t;{}]/g;
            const css = 'color: red; width: 10px}';
            re.lastIndex = 0;
            const t1 = re.test(css); const i1 = re.lastIndex; // space at 6 -> 7
            const t2 = re.test(css); const i2 = re.lastIndex; // ';' at 10 -> 11
            re.lastIndex = 23;
            const t3 = re.test(css); const i3 = re.lastIndex; // '}' at 23 -> 24
            const t4 = re.test(css); const i4 = re.lastIndex; // false -> 0

            // Dense Array.prototype.concat + OOB array read + Symbol.isConcatSpreadable guard
            const c1 = [1, 2].concat([3, 4]);
            const c2 = ['a'].concat('b');
            const oob = c1[99];
            const noSpread = [10, 20];
            noSpread[Symbol.isConcatSpreadable] = false;
            const c3 = [1].concat(noSpread);

            globalThis.__out = (pd.length === 101 && pd[99] === 99.5 && pd[100] === 'str'
                && pv.length === 80 && pv[79].i === 79
                && viewsOk && finOk && numOk && strOk
                && t1 && i1 === 7 && t2 && i2 === 11 && t3 && i3 === 24 && !t4 && i4 === 0
                && c1.join(',') === '1,2,3,4' && c2.join(',') === 'a,b' && oob === undefined
                && c3.length === 2 && Array.isArray(c3[1])) ? 1 : 0;
        "#;
        for stress in [false, true] {
            let (_, out) = run_vm(src, stress);
            assert_eq!(out.as_f64(), Some(1.0), "gc_stress={stress}");
        }
        let re_we = crate::regexp::compile_regexp(
            r##"[\t\n\f\r !"#'():;@[\\\]{}]|\/(?=\*)"##,
            crate::regexp::FLAG_G,
        )
        .expect("compile RE_WORD_END");
        let fe_we = crate::fast_paths::build_regexp_fast_entry_ext(&re_we);
        assert_eq!(fe_we.kind, 8, "RE_WORD_END ops={:?} subs={:?}", re_we.ops, re_we.sub_progs);
    }
}
