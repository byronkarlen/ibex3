//! Wave 18 (`LLP 0007.020`) fast-path helpers and unit tests:
//! - `PIC_OWN_SETTER` / `PIC_PROTO_SETTER` accessor setter PIC recording
//! - Derived-ctor C return validation & C `CallSuper` / `CallSuperSpread` support
//! - Async/Promise C fast-path helpers
//! - Collection & RegExp split helpers

use ibex_heap::{CellHeader, CellKind, NativeFnCell, PromiseCell};
use ibex_value::{HeapPtr32, SmallValue, Value};

use crate::abi::{PIC_OWN_SETTER, PIC_PROTO_SETTER, Pic4, PicEntry};
use crate::builtins::BuiltinId;
use crate::vm::{BoundCallback, Vm};

/// Record `PIC_OWN_SETTER` or `PIC_PROTO_SETTER` when an accessor's setter is a JS `ClosureCell`.
///
/// @ref LLP 0007.020#21-dict-shape-op_put_by_id--op_get_by_id--createdataproperty571-dispatch_objincc-dispatch_collc-pic_cachers-builtinsrs — setter PIC recording
#[inline]
pub(crate) fn try_record_setter_pic(
    vm: &mut Vm,
    receiver_shape: u32,
    holder_opt: Option<HeapPtr32>,
    slot: u32,
    slot_val: Value,
    pic: Option<&mut Pic4>,
) {
    let Some(p) = pic else { return };
    if receiver_shape == 0
        || !vm.shapes.is_valid_id(receiver_shape)
        || vm.shapes.is_dict(receiver_shape)
        || vm.shapes.is_immutable_proto(receiver_shape)
        || !slot_val.is_cell()
    {
        return;
    }
    let (_, setter) = crate::descriptor::read_accessor_pair(vm, slot_val);
    let is_closure_setter = setter.is_object()
        && unsafe {
            (*(vm.heap.ptr_to_raw(setter.as_ptr().unwrap()) as *const CellHeader)).kind()
                == Some(CellKind::Closure)
        };
    if !is_closure_setter {
        return;
    }
    let (kind, aux_u32, epoch) = match holder_opt {
        Some(h) => {
            if vm.heap.is_nursery(h) { vm.ephemeral_pic_dirty = true; }
            (PIC_PROTO_SETTER, h.raw(), vm.shapes.proto_epoch)
        }
        None => (PIC_OWN_SETTER, 0, 0),
    };
    if (0x8000_0000..0xFFFF_FF00).contains(&receiver_shape) { vm.ephemeral_pic_dirty = true; }
    let entry = PicEntry {
        shape_id: receiver_shape,
        aux_u32,
        slot,
        kind_epoch: PicEntry::pack_kind_epoch(kind, epoch),
    };
    note_pic_entry(vm, entry);
    crate::object::insert_pic(p, entry);
}

/// Single-bump nursery allocation of `(PromiseCell, resolveFn, rejectFn)` for `new Promise(exec)`.
///
/// @ref LLP 0007.020#24-asyncpromise-c-pipeline-dispatch_callincc-dispatchc-dispatch_fast_w18c-promisers-promise_es2024rs-abirs-dispatch_abih — fused Promise + resolver nursery allocation
#[inline]
pub(crate) fn alloc_promise_with_resolvers(
    vm: &mut Vm,
) -> Result<(HeapPtr32, Value, Value), Value> {
    let p_sz = ibex_heap::align8(core::mem::size_of::<PromiseCell>()) as u32;
    let nf_sz = ibex_heap::align8(core::mem::size_of::<NativeFnCell>()) as u32;
    let total = p_sz + nf_sz * 2;
    let empty_str = vm.roots.empty_str;
    if vm.can_nursery_bump()
        && !empty_str.is_null()
        && vm.state.nursery_ptr.checked_add(total).is_some_and(|n| n <= vm.state.nursery_end)
    {
        let p_off = vm.state.nursery_ptr;
        let r1_off = p_off + p_sz;
        let r2_off = r1_off + nf_sz;
        vm.state.nursery_ptr = r2_off + nf_sz;
        vm.heap.nursery_ptr = r2_off + nf_sz;
        let p_proto = vm.roots.intrinsics.promise_proto;
        let f_proto = vm.roots.intrinsics.function_proto;
        let bid = BuiltinId::BoundCallback as u32;
        let p_ptr = HeapPtr32::new(p_off);
        let r1_ptr = HeapPtr32::new(r1_off);
        let r2_ptr = HeapPtr32::new(r2_off);
        let settled_id = vm.roots.promise_settled.len() as u32;
        vm.roots.promise_settled.push(false);
        unsafe {
            let base = vm.state.cage_base;
            let pc = base.add(p_off as usize) as *mut PromiseCell;
            (*pc).header = CellHeader::new(CellKind::Promise, 0, crate::promise::PROMISE_PENDING, 0);
            (*pc).proto = p_proto;
            (*pc).result = SmallValue::UNDEFINED;
            (*pc).reactions = HeapPtr32::NULL;
            (*pc).props = HeapPtr32::NULL;

            let n1 = base.add(r1_off as usize) as *mut NativeFnCell;
            (*n1).header = CellHeader::new(CellKind::NativeFn, 0, 0, bid);
            (*n1).proto = f_proto;
            (*n1).bound_cap = u32::MAX;
            (*n1).props = HeapPtr32::NULL;
            (*n1).name_str = empty_str;

            let n2 = base.add(r2_off as usize) as *mut NativeFnCell;
            (*n2).header = CellHeader::new(CellKind::NativeFn, 0, 0, bid);
            (*n2).proto = f_proto;
            (*n2).bound_cap = u32::MAX;
            (*n2).props = HeapPtr32::NULL;
            (*n2).name_str = empty_str;
        }
        vm.attach_bound_callback(
            r1_ptr,
            BoundCallback::PromiseResolve {
                promise: p_ptr,
                settled_id,
            },
        );
        vm.attach_bound_callback(
            r2_ptr,
            BoundCallback::PromiseReject {
                promise: p_ptr,
                settled_id,
            },
        );
        return Ok((p_ptr, Value::from_object(r1_ptr), Value::from_object(r2_ptr)));
    }
    let mut scope = vm.root_scope();
    let p = crate::promise::alloc_promise(scope.vm())
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_p = scope.root(Value::from_object(p));
    let (r1, r2) = crate::promise::make_resolver_pair(scope.vm(), p)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok((scope.get_ptr(h_p), r1, r2))
}

/// Cache `Set.prototype` shape + inline `add` slot for C `new Set(denseArray)` live verification.
///
/// @ref LLP 0007.020#25-mapset212-nursery-growth-new-setarray-unicode-class-stringsplit68-gvalpval--arraymap39-dispatch_collc-dispatch_fast_w18c-dispatch_callincc-dispatch_nativec-regexp_fastrs-regexp_es2024rs-fast_pathsrs — Set.prototype.add live slot cache
#[inline]
pub(crate) fn warm_set_add_slot(vm: &mut Vm, a_add: u32) {
    let sp = vm.roots.intrinsics.set_proto;
    if sp.is_null() {
        return;
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(sp) as *const CellHeader) };
    let sh = hdr.extra;
    if sh != 0
        && !vm.shapes.is_dict(sh)
        && let Some(d) = vm.shapes.lookup(sh, a_add)
        && (d.attrs & crate::shape::PROP_ACCESSOR) == 0
        && d.slot < hdr.aux() as u32
    {
        vm.state.set_proto_shape = sh;
        vm.state.set_add_slot = d.slot;
    }
}

/// Cache `Map.prototype` shape + inline `set` slot for C `new Map(denseArray)` live verification.
///
/// @ref LLP 0007.027#3-settled-design — Map.prototype.set live slot cache
#[inline]
pub(crate) fn warm_map_set_slot(vm: &mut Vm, a_set: u32) {
    let mp = vm.roots.intrinsics.map_proto;
    if mp.is_null() {
        return;
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(mp) as *const CellHeader) };
    let sh = hdr.extra;
    if sh != 0
        && !vm.shapes.is_dict(sh)
        && let Some(d) = vm.shapes.lookup(sh, a_set)
        && (d.attrs & crate::shape::PROP_ACCESSOR) == 0
        && d.slot < hdr.aux() as u32
    {
        vm.state.map_proto_shape = sh;
        vm.state.map_set_slot = d.slot;
    }
}

/// Record `PIC_ABSENT` in `by_val_get` for an own-absent key on a dictionary `ObjectCell`.
///
/// Extensible dicts only cache pure-ASCII non-rope keys `<= 64` bytes so `invalidate_dict_by_val_absent`
/// hashes to the exact same 2-way bucket from `atom` bytes alone.
///
/// @ref LLP 0007.022#22-extensible-dict-pic_absent-in-by_val_get-with-o1-bucket-invalidation-pic_cachers-objectrs-descriptorrs — dict PIC_ABSENT recording
#[inline]
pub(crate) fn try_record_dict_absent_by_val(
    vm: &mut Vm,
    obj_ptr: HeapPtr32,
    sh: u32,
    key_ptr: HeapPtr32,
    atom: u32,
) {
    let proto = unsafe { (*(vm.heap.ptr_to_raw(obj_ptr) as *const ibex_heap::ObjectCell)).proto };
    let absent = if proto.is_null() {
        true
    } else if proto == vm.roots.intrinsics.object_proto {
        let op_c = unsafe { &*(vm.heap.ptr_to_raw(proto) as *const ibex_heap::ObjectCell) };
        op_c.proto.is_null() && vm.shapes.lookup(op_c.header.extra, atom).is_none()
    } else {
        false
    };
    if !absent {
        return;
    }
    if vm.shapes.is_frozen(sh) || vm.shapes.is_non_extensible(sh) {
        crate::pic_cache::record_by_val_get(vm, sh, key_ptr, crate::abi::PIC_ABSENT << 24, 0);
        return;
    }
    let khdr = unsafe { *(vm.heap.ptr_to_raw(key_ptr) as *const CellHeader) };
    if !matches!(
        khdr.kind(),
        Some(CellKind::StringInline | CellKind::StringSlice | CellKind::StringExternal)
    ) {
        return;
    }
    let (raw, is_two_byte, _, _) = unsafe { crate::string::string_parts(&vm.heap, key_ptr) };
    if !is_two_byte && raw.len() <= 64 && raw.is_ascii() {
        crate::pic_cache::record_by_val_get(vm, sh, key_ptr, crate::abi::PIC_ABSENT << 24, 0);
    }
}

/// O(1) 2-way bucket invalidation in `vm.by_val_get` when a new property is inserted into a dict shape.
///
/// @ref LLP 0007.022#22-extensible-dict-pic_absent-in-by_val_get-with-o1-bucket-invalidation-pic_cachers-objectrs-descriptorrs — O(1) dict PIC_ABSENT invalidation
#[inline]
pub(crate) fn invalidate_dict_by_val_absent(vm: &mut Vm, shape_id: u32, atom: u32) {
    let bytes = vm.roots.atoms.get_str(atom).as_bytes();
    if bytes.len() <= 64 && bytes.is_ascii() {
        let kh = crate::string::fnv1a_bytes(bytes);
        let base = (((shape_id.wrapping_mul(2654435761)) ^ (kh.wrapping_mul(40503))) & 4094) as usize;
        if vm.caches.by_val_get[base].shape_id == shape_id {
            vm.caches.by_val_get[base] = crate::abi::ByValEntry::default();
        }
        if vm.caches.by_val_get[base + 1].shape_id == shape_id {
            vm.caches.by_val_get[base + 1] = crate::abi::ByValEntry::default();
        }
    }
}

/// Populate the 64-entry direct-mapped C `ObjectRest(407)` shape-transition cache.
///
/// @ref LLP 0007.022#23-c-objectrest407-shape-transition-cache--guarded-arrayprototypereduce-inlining-abirs-dispatch_abih-vmrs-realm_templaters-iter_opsrs-dispatch_callincc-dispatch_fast_w18c-array_hof_inliners — record ObjectRestEntry
#[allow(clippy::too_many_arguments)]
#[inline]
pub(crate) fn record_object_rest_cache(
    vm: &mut Vm,
    saved: usize,
    n_excl: usize,
    src_shape: u32,
    out_shape: u32,
    out_icap: u16,
    copy_cnt: usize,
    src_slots: [u8; 8],
) {
    let mut excl = [0u32; 3];
    for (ei, slot) in excl.iter_mut().enumerate().take(n_excl) {
        let kv = vm.root_at(saved + 1 + ei);
        if kv.is_string() {
            *slot = kv.as_ptr().unwrap().raw();
        } else {
            return;
        }
    }
    let idx = (((src_shape.wrapping_mul(2654435761))
        ^ (excl[0].wrapping_mul(40503))
        ^ ((n_excl as u32).wrapping_mul(2246822519)))
        & 63) as usize;
    vm.caches.rest_cache[idx] = crate::abi::ObjectRestEntry {
        src_shape,
        out_shape,
        excl,
        out_icap,
        excl_cnt: n_excl as u8,
        copy_cnt: copy_cnt as u8,
        src_slots,
    };
    vm.caches_dirty |= 512;
}

/// Populate the 64-entry direct-mapped C `SetGeneratorProto(503)` cache.
///
/// @ref LLP 0007.023#23-pure-c-setgeneratorproto503-64-entry-cache-abirs-dispatch_abih-vmrs-realm_templaters-es2024_opsrs-fast_paths_w18rs-dispatch_callincc-dispatch_fast_w18c — record GenProtoEntry
#[inline]
pub(crate) fn record_gen_proto_cache(
    vm: &mut Vm,
    callee: Value,
    iter_ptr: HeapPtr32,
    old_iter_shape: u32,
    old_iter_proto: HeapPtr32,
    target_proto: HeapPtr32,
) {
    if old_iter_shape == 0
        || old_iter_proto != vm.roots.intrinsics.object_proto
        || target_proto.is_null()
        || vm.shapes.is_proto(old_iter_shape)
        || !callee.is_object()
    {
        return;
    }
    let iter_hdr = unsafe { *(vm.heap.ptr_to_raw(iter_ptr) as *const CellHeader) };
    let new_iter_shape = iter_hdr.extra;
    if iter_hdr.kind() != Some(CellKind::Object)
        || new_iter_shape == old_iter_shape
        || vm.shapes.is_dict(old_iter_shape)
        || vm.shapes.is_dict(new_iter_shape)
    {
        return;
    }
    let callee_ptr = callee.as_ptr().unwrap();
    let chdr = unsafe { *(vm.heap.ptr_to_raw(callee_ptr) as *const CellHeader) };
    if chdr.kind() != Some(CellKind::Closure) {
        return;
    }
    let cprops = unsafe { (*(vm.heap.ptr_to_raw(callee_ptr) as *const ibex_heap::ClosureCell)).props };
    if cprops.is_null() {
        return;
    }
    let phdr = unsafe { *(vm.heap.ptr_to_raw(cprops) as *const CellHeader) };
    if phdr.kind() != Some(CellKind::Object) {
        return;
    }
    let props_shape = phdr.extra;
    if vm.shapes.is_dict(props_shape) {
        return;
    }
    let Some(desc) = vm.shapes.lookup(props_shape, vm.wk.prototype) else {
        return;
    };
    if (desc.attrs & crate::shape::PROP_ACCESSOR) != 0 || desc.slot >= phdr.aux() as u32 {
        return;
    }
    let pv = crate::object::read_own_slot(vm, cprops, desc.slot);
    if pv != Value::from_object(target_proto) {
        return;
    }
    let idx = ((props_shape.wrapping_mul(2654435761)) ^ (old_iter_shape.wrapping_mul(40503))) as usize & 63;
    vm.caches.gen_proto_cache[idx] = crate::abi::GenProtoEntry {
        props_shape,
        old_iter_shape,
        proto_slot: desc.slot,
        target_proto: target_proto.raw(),
        new_iter_shape,
        proto_epoch: vm.shapes.proto_epoch,
    };
    vm.caches_dirty |= 1024;
}

/// Record whether a persistent `Pic4` entry carries any nursery heap pointer (`LLP 0007.024` §2.1).
///
/// @ref LLP 0007.024#21-minor-gc-tenured-cache--pic-survival — track nursery Pic4 holders
#[inline]
pub(crate) fn note_pic_entry(vm: &Vm, e: PicEntry) {
    let ns = vm.heap.nursery_start;
    let ne = vm.heap.nursery_end;
    let is_n = |off: u32| off >= ns && off < ne;
    let k = e.kind_epoch & 0xff;
    let holder_n = matches!(
        k,
        crate::abi::PIC_PROTO_INLINE
            | crate::abi::PIC_PROTO_OVERFLOW
            | crate::abi::PIC_PROTO_GETTER
            | PIC_PROTO_SETTER
    ) && is_n(e.aux_u32);
    // Clear bit 0 (CELL_SET discriminator in `0xC000_0001 | proto`) before nursery check.
    let shape_n = (0x8000_0000..0xFFFF_FF00).contains(&e.shape_id)
        && is_n(e.shape_id & 0x3FFF_FFFE);
    if holder_n || shape_n {
        vm.has_nursery_pic_holders.set(true);
    }
}

/// Evict only nursery-pointing entries from dynamic C caches after a minor GC while keeping
/// tenured entries and `proto_epoch` intact (`LLP 0007.024` §2.1).
///
/// @ref LLP 0007.024#21-minor-gc-tenured-cache--pic-survival — selective minor-GC cache sweep
pub(crate) fn sweep_nursery_caches_after_minor_gc(vm: &mut Vm) {
    let ns = vm.heap.nursery_start;
    let ne = vm.heap.nursery_end;
    let is_n = |off: u32| off >= ns && off < ne;
    let dirty = vm.caches_dirty;
    if (dirty & 1) != 0 {
        for e in vm.caches.by_val_get.iter_mut() {
            if e.shape_id == 0 {
                continue;
            }
            let key_n = e.key_str < 0x8000_0000 && is_n(e.key_str);
            let bk = e.slot_kind >> 24;
            let holder_n = (bk == crate::abi::PIC_PROTO_INLINE || bk == crate::abi::PIC_PROTO_OVERFLOW)
                && is_n(e.new_shape_id);
            if key_n || holder_n {
                *e = crate::abi::ByValEntry::default();
            }
        }
    }
    if (dirty & 2) != 0 {
        for e in vm.caches.by_val_put.iter_mut() {
            if e.shape_id != 0 && e.key_str < 0x8000_0000 && is_n(e.key_str) {
                *e = crate::abi::ByValEntry::default();
            }
        }
    }
    if (dirty & 4) != 0 {
        for e in vm.caches.mega_get.iter_mut() {
            if e.shape_id == 0 {
                continue;
            }
            let shape_n = (0x8000_0000..0xFFFF_FF00).contains(&e.shape_id)
                && is_n(e.shape_id & 0x3FFF_FFFE);
            let k = e.kind_epoch & 0xff;
            let holder_n = matches!(
                k,
                crate::abi::PIC_PROTO_INLINE
                    | crate::abi::PIC_PROTO_OVERFLOW
                    | crate::abi::PIC_PROTO_GETTER
            ) && is_n(e.aux_u32);
            if shape_n || holder_n {
                *e = crate::abi::MegaGetEntry::default();
            }
        }
    }
    if (dirty & 16) != 0 {
        for e in vm.caches.mega_put.iter_mut() {
            if e.shape_id != 0 && (e.kind_epoch & 0xff) == PIC_PROTO_SETTER && is_n(e.aux_u32) {
                *e = crate::abi::MegaGetEntry::default();
            }
        }
    }
    if (dirty & 32) != 0 {
        for e in vm.caches.regexp_ctor_cache.iter_mut() {
            if e.pat_str != 0 && (is_n(e.pat_str) || is_n(e.flags_str) || is_n(e.src_str)) {
                *e = crate::abi::RegExpCtorEntry::default();
            }
        }
    }
    if (dirty & 128) != 0 {
        for e in vm.caches.for_in_cache.iter_mut() {
            if e.shape_id != 0 {
                let n = (e.count as usize).min(16);
                if e.keys[..n].iter().any(|&k| is_n(k)) {
                    *e = crate::abi::ForInCacheEntry::default();
                }
            }
        }
    }
    if (dirty & 512) != 0 {
        for e in vm.caches.rest_cache.iter_mut() {
            if e.src_shape != 0 {
                let n = (e.excl_cnt as usize).min(3);
                if e.excl[..n].iter().any(|&k| is_n(k)) {
                    *e = crate::abi::ObjectRestEntry::default();
                }
            }
        }
    }
    if (dirty & 1024) != 0 {
        for e in vm.caches.gen_proto_cache.iter_mut() {
            if e.props_shape != 0 && is_n(e.target_proto) {
                *e = crate::abi::GenProtoEntry::default();
            }
        }
    }
    if vm.state.args_cache_epoch != 0 {
        let iter_n = ibex_value::SmallValue(vm.state.args_iter_sv)
            .as_ptr()
            .is_some_and(|p| is_n(p.raw()));
        let callee_n = ibex_value::SmallValue(vm.state.args_callee_sv)
            .as_ptr()
            .is_some_and(|p| is_n(p.raw()));
        if iter_n || callee_n {
            vm.state.args_cache_epoch = 0;
        }
    }
}

/// Populate the 16-entry shape-keyed zero-FFI `instanceof` cache when `rhs` uses the
/// default `Function.prototype[Symbol.hasInstance]` and stores `.prototype` inline.
pub(crate) fn record_instanceof_cache(
    vm: &mut Vm,
    rhs: Value,
    inst_handler: Value,
    a_has_inst: u32,
) {
    let Some(hptr) = inst_handler.as_ptr() else {
        return;
    };
    let hhdr = unsafe { *(vm.heap.ptr_to_raw(hptr) as *const CellHeader) };
    if hhdr.kind() != Some(CellKind::NativeFn)
        || hhdr.extra != crate::builtin_ids::BuiltinId::FunctionHasInstance as u32
    {
        return;
    }
    let Some(rptr) = rhs.as_ptr() else {
        return;
    };
    let rraw = vm.heap.ptr_to_raw(rptr);
    let rhdr = unsafe { *(rraw as *const CellHeader) };
    let (rproto, rprops) = match rhdr.kind() {
        Some(CellKind::Closure) => unsafe {
            let c = &*(rraw as *const ibex_heap::ClosureCell);
            (c.proto, c.props)
        },
        Some(CellKind::NativeFn)
            if rhdr.extra != crate::builtin_ids::BuiltinId::BoundCallback as u32 =>
        unsafe {
            let n = &*(rraw as *const ibex_heap::NativeFnCell);
            (n.proto, n.props)
        },
        _ => return,
    };
    if rproto != vm.roots.intrinsics.function_proto || rprops.is_null() {
        return;
    }
    let praw = vm.heap.ptr_to_raw(rprops);
    let phdr = unsafe { *(praw as *const CellHeader) };
    if phdr.kind() != Some(CellKind::Object) {
        return;
    }
    let psh = phdr.extra;
    if psh == 0 || vm.shapes.is_dict(psh) {
        return;
    }
    if vm.shapes.lookup(psh, a_has_inst).is_some() {
        return;
    }
    let Some(pdesc) = vm.shapes.lookup(psh, vm.wk.prototype) else {
        return;
    };
    let icap = phdr.aux() as usize;
    if (pdesc.attrs & crate::shape::PROP_ACCESSOR) != 0 || (pdesc.slot as usize) >= icap {
        return;
    }
    let idx = (psh.wrapping_mul(2654435761) as usize) & (crate::abi::INSTANCEOF_CACHE_LEN - 1);
    vm.caches.instanceof_cache[idx] = crate::abi::InstanceOfEntry {
        rhs_props_shape: psh,
        proto_epoch: vm.shapes.proto_epoch,
        proto_slot: pdesc.slot as u16,
        flags: 1,
        pad: 0,
    };
    vm.caches_dirty |= 2048;
}

#[cfg(test)]
mod wave18_tests {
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
        vm.heap.gc_stress = gc_stress;
        vm.state.gc_stress = u32::from(gc_stress);
        vm.run_module(ibc).expect("run");
        let a = vm.roots.atoms.intern("__out");
        let g = Value::from_object(vm.roots.intrinsics.global_obj);
        let res = crate::object::get_prop_by_atom(&mut vm, g, a);
        (vm, res)
    }

    #[test]
    fn wave18_setter_pic_create_data_prop_and_spread_apply() {
        let src = r#"
            "use strict";
            // 1. Prototype & own closure setters (PIC_PROTO_SETTER / PIC_OWN_SETTER)
            class State {
                constructor() { this.flags = 0; }
                get a() { return (this.flags & 1) !== 0; }
                set a(v) { v ? (this.flags |= 1) : (this.flags &= ~1); }
                get b() { return (this.flags & 2) !== 0; }
                set b(v) { v ? (this.flags |= 2) : (this.flags &= ~2); }
            }
            const st = new State();
            let setterSum = 0;
            for (let i = 0; i < 40; i++) {
                st.a = (i & 1) === 0;
                st.b = (i & 2) !== 0;
                setterSum += st.flags;
            }
            // Invalidate proto setter -> getter-only must throw TypeError in strict mode
            Object.defineProperty(State.prototype, "a", { get() { return true; }, set: undefined, configurable: true });
            let roThrew = false;
            try { st.a = false; } catch (e) { roThrew = e instanceof TypeError; }

            // Own setter
            const ownObj = { _v: 0 };
            Object.defineProperty(ownObj, "x", {
                get() { return this._v; },
                set(v) { this._v = v * 2; },
                configurable: true,
            });
            for (let i = 0; i < 15; i++) ownObj.x = i;

            // 2. CreateDataProperty(571) across different inline_cap (4 vs 12) + overflow add & overwrite
            let base = { p0: 0, p1: 1, p2: 2, p3: 3, p4: 4, p5: 5, tick: 0 };
            for (let t = 1; t <= 20; t++) {
                base = { ...base, tick: t, p4: t * 2 };
            }
            // Also verify object literal with computed keys overwriting non-enumerable configurable prop
            const ne = {};
            Object.defineProperty(ne, "k", { value: 1, writable: true, enumerable: false, configurable: true });
            const kName = "k";
            const ov = { ...ne, [kName]: 99 };
            const ovEnum = Object.getOwnPropertyDescriptor(ov, "k").enumerable === true;

            // 3. ArrayAppendIterable(411): empty PackedDouble -> PackedValues & >64 PackedDouble growth
            const strs = ["alpha", "beta", "gamma", "delta", "epsilon"];
            let spStrLen = 0;
            for (let i = 0; i < 10; i++) {
                const c = [...strs];
                spStrLen += c.length + (c[4] === "epsilon" ? 1 : 0);
            }
            const bigNums = [];
            for (let i = 0; i < 80; i++) bigNums.push(i);
            const bigSpread = [...bigNums];

            // 4. String.fromCharCode.apply / spread (> 16 codes, NaN/Inf, > 0xff bailout)
            const codes = [];
            for (let i = 0; i < 40; i++) codes.push(65 + (i % 26));
            let fcc = "";
            for (let i = 0; i < 10; i++) fcc = String.fromCharCode(...codes);
            const fccUni = String.fromCharCode(...[65, 0x3b1, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81]);
            const fccZero = String.fromCharCode(...[NaN, Infinity, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]);

            globalThis.__out = JSON.stringify({
                setterSum,
                roThrew,
                ownV: ownObj._v,
                tick: base.tick,
                p4: base.p4,
                ovEnum,
                spStrLen,
                bigLen: bigSpread.length,
                bigLast: bigSpread[79],
                fccLen: fcc.length,
                fccHead: fcc.slice(0, 4),
                fccUni0: fccUni.charCodeAt(1),
                fccZero0: fccZero.charCodeAt(0),
            });
        "#;
        let expected = r#"{"setterSum":60,"roThrew":true,"ownV":28,"tick":20,"p4":40,"ovEnum":true,"spStrLen":60,"bigLen":80,"bigLast":79,"fccLen":40,"fccHead":"ABCD","fccUni0":945,"fccZero0":0}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "gc_stress={gc_stress}");
        }
    }

    #[test]
    fn wave18_derived_ctor_call_super_promise_set_map_and_unicode_split() {
        let src = r#"
            "use strict";
            // 1. Multi-level derived constructors + CallSuper(412) + CallSuperSpread(413) + new.target
            class Base {
                constructor(a, b) {
                    this.a = a;
                    this.b = b;
                    this.nt = new.target ? new.target.name : "none";
                }
            }
            class Mid extends Base {
                constructor(...args) {
                    super(...args);
                    this.mid = true;
                }
            }
            class Leaf extends Mid {
                constructor(x, y) {
                    super(x, y);
                    this.leaf = x + y;
                }
            }
            let leafSum = 0;
            let lastNt = "";
            for (let i = 0; i < 30; i++) {
                const o = new Leaf(i, i + 1);
                leafSum += o.leaf + o.a;
                lastNt = o.nt;
            }
            function CustomTarget() {}
            const rc = Reflect.construct(Leaf, [3, 4], CustomTarget);

            // Derived ctor non-object return cannot be caught by internal try/catch
            class BadPrim extends Base {
                constructor() {
                    try { super(1, 2); return 42; } catch (e) { return { caught: true }; }
                }
            }
            class NoSuper extends Base {
                constructor() {
                    try { return; } catch (e) { return { caught: true }; }
                }
            }
            let badPrimType = false, noSuperRef = false;
            try { new BadPrim(); } catch (e) { badPrimType = e instanceof TypeError; }
            try { new NoSuper(); } catch (e) { noSuperRef = e instanceof ReferenceError; }

            // Subclassing built-in Map
            class AccMap extends Map {}
            const am = new AccMap();
            am.set("k", 7);

            // 2. Map.set(212) / Set.add(221) nursery growth & rehash + new Set(denseArray)
            const m = new Map();
            for (let i = 0; i < 40; i++) m.set("k" + i, i * 3);
            m.delete("k5");
            m.set("k5", 999);
            m.set(-0, 11);
            m.set(NaN, 22);
            const setFromArr = new Set(["a", "b", "a", "c", "d", "b", "e", "f"]);
            const setNums = new Set([1, -0, +0, NaN, NaN, 2, 1]);
            // Verify Set.prototype.add override is respected (live-slot check bails)
            const origAdd = Set.prototype.add;
            let customAdds = 0;
            Set.prototype.add = function(v) { customAdds++; return origAdd.call(this, v); };
            const setCustom = new Set(["x", "y"]);
            Set.prototype.add = origAdd;

            // 3. Unicode-class RegExp split (C kind 7 for ASCII + full bailout for non-ASCII)
            const RE = /[\n\r\p{Z}\p{P}]+/u;
            let tokCnt = 0;
            for (let i = 0; i < 15; i++) {
                tokCnt += "hello, world! fast-engine #1".split(RE).length;
            }
            const nonAsciiSplit = "alpha\u00A0beta\u2014gamma".split(RE);

            // 4. 0-length Array.{forEach,some,every} C fast path
            let cbRan = 0;
            const emptyRes = [
                [].some(() => { cbRan++; return true; }),
                [].every(() => { cbRan++; return false; }),
                [].forEach(() => { cbRan++; }) === undefined,
            ];
            let badCbThrew = false;
            try { [].some(123); } catch (e) { badCbThrew = e instanceof TypeError; }

            // 5. Async / AwaitPromiseThen(572) pending plain promise + new Promise fused alloc
            globalThis.__w18_async = 0;
            async function step(n) {
                const p = new Promise((resolve) => resolve(n + 1));
                const v = await p;
                const q = new Promise((resolve) => {
                    Promise.resolve().then(() => resolve(v * 2));
                });
                return await q;
            }
            step(10).then((r) => { globalThis.__w18_async = r; });

            globalThis.__out = JSON.stringify({
                leafSum,
                lastNt,
                rcNt: rc.nt,
                badPrimType,
                noSuperRef,
                amGet: am.get("k"),
                mSize: m.size,
                m5: m.get("k5"),
                mZero: m.get(0),
                mNan: m.get(NaN),
                setSize: setFromArr.size,
                setHasE: setFromArr.has("e"),
                setNumsSize: setNums.size,
                customAdds,
                setCustomSize: setCustom.size,
                tokCnt,
                nonAsciiLen: nonAsciiSplit.length,
                nonAscii1: nonAsciiSplit[1],
                cbRan,
                emptyRes,
                badCbThrew,
            });
        "#;
        let expected = r#"{"leafSum":1335,"lastNt":"Leaf","rcNt":"CustomTarget","badPrimType":true,"noSuperRef":true,"amGet":7,"mSize":42,"m5":999,"mZero":11,"mNan":22,"setSize":6,"setHasE":true,"setNumsSize":4,"customAdds":2,"setCustomSize":2,"tokCnt":75,"nonAsciiLen":3,"nonAscii1":"beta","cbRan":0,"emptyRes":[false,true,true],"badCbThrew":true}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "gc_stress={gc_stress}");
            // Verify microtask drain settled the pending-promise await path cleanly
            let a = vm.roots.atoms.intern("__w18_async");
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let a_val = crate::object::get_prop_by_atom(&mut vm, g, a);
            assert_eq!(vm.format_value(a_val), "22", "gc_stress={gc_stress}");
        }
    }
}
