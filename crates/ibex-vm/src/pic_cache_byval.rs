//! Own-property-name collection, 2-way `by_val` PIC caches, and `Reflect.get` cache helpers.

use super::*;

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
            let len = vm.subsystems.typed_array.map_or(0, |h| (h.effective_len)(vm, ta));
            for i in 0..len {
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
        &mut vm.caches.by_val_get,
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
        &mut vm.caches.by_val_get,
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
        &mut vm.caches.by_val_put,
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
        // @ref LLP 0007.027#3-settled-design — skip polluting by_val_get with empty Object.create(null) misses
        if sh != 0 && sh == vm.state.null_proto_shape_id {
            return;
        }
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
