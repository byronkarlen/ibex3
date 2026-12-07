//! Zero-leak heap-resident iterators, cached `{ value, done }` result shapes,
//! O(1) `String` code-point iteration, fast-array guard, and native `ObjectRest`.

use crate::builtin_ids::BuiltinId;
use crate::callbacks::IterKind;
use crate::collections::{SYM_ITERATOR, SYM_TO_STRING_TAG, prop_key_to_atom, symbol_to_prop_key};
use crate::descriptor::{builtin_get_own_property_descriptor, order_own_prop_keys};
use crate::object::{
    alloc_array, alloc_native_fn, alloc_object_with_proto, array_get, array_len, array_push,
    get_prop_by_atom, get_prop_result, mark_as_prototype_chain,
    object_inline_slots_mut, put_own_prop_unchecked, read_own_slot, root_shape_for_proto,
};
use crate::regexp::{MAX_BACKTRACK_STEPS, RegExpError, RegExpInput, parse_flags};
use crate::shape::{PROP_DEFAULT, PROP_ENUMERABLE, PropDesc, SHAPE_FLAG_ITERATOR};
use crate::string::string_parts;
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, CollectionCell, ElementsKind, NativeFnCell, ObjectCell,
    OutOfMemory, SmallValueArrayCell, object_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};
use std::sync::Arc;

const ITER_EXHAUSTED_BIT: i32 = 1 << 8;
const EPOCH_SMI_MASK: u32 = 0x0fff_ffff;

fn iter_kind_from_u8(v: u8) -> Option<IterKind> {
    match v {
        0 => Some(IterKind::ArrayValues),
        1 => Some(IterKind::ArrayKeys),
        2 => Some(IterKind::ArrayEntries),
        3 => Some(IterKind::StringChars),
        4 => Some(IterKind::MapKeys),
        5 => Some(IterKind::MapValues),
        6 => Some(IterKind::MapEntries),
        7 => Some(IterKind::SetValues),
        8 => Some(IterKind::SetEntries),
        _ => None,
    }
}

/// Obtain `%IteratorPrototype%` (owning `[Symbol.iterator]() { return this; }`),
/// eagerly allocated in `init_intrinsics` on `vm.roots.intrinsics.base_iter_proto`.
pub fn ensure_base_iterator_proto(vm: &mut Vm) -> Result<HeapPtr32, OutOfMemory> {
    if !vm.roots.intrinsics.base_iter_proto.is_null() {
        return Ok(vm.roots.intrinsics.base_iter_proto);
    }
    let op = vm.roots.intrinsics.object_proto;
    let base = alloc_object_with_proto(vm, op, 2)?;
    let r_base = vm.push_root(Value::from_object(base));
    let self_fn = alloc_native_fn(vm, BuiltinId::ReturnThis as u32, "[Symbol.iterator]", 0)?;
    let sym_iter_k = symbol_to_prop_key(SYM_ITERATOR);
    crate::es2024_wave::def_attrs_oom(
        vm,
        vm.root_at(r_base).as_ptr().unwrap(),
        &sym_iter_k,
        Value::from_object(self_fn),
        true,
        false,
        true,
    )?;
    let base_live = vm.root_at(r_base).as_ptr().unwrap();
    mark_as_prototype_chain(vm, base_live);
    if vm.locked_down {
        crate::object::freeze_intrinsic(vm, base_live);
    }
    vm.roots.intrinsics.base_iter_proto = base_live;
    vm.pop_roots(r_base);
    Ok(base_live)
}

/// Lazily initialize the shared built-in iterator prototype and its reserved-slot root shape.
fn ensure_iter_proto_and_shape(vm: &mut Vm) -> Result<(HeapPtr32, u32), OutOfMemory> {
    if vm.roots.iter_proto.is_null() {
        let base_ip = ensure_base_iterator_proto(vm)?;
        let proto = alloc_object_with_proto(vm, base_ip, 4)?;
        vm.roots.iter_proto = proto;

        let next_fn = alloc_native_fn(vm, BuiltinId::IteratorNext as u32, "next", 0)?;
        let p_live = vm.roots.iter_proto;
        crate::es2024_wave::def_attrs_oom(
            vm,
            p_live,
            "next",
            Value::from_object(next_fn),
            true,
            false,
            true,
        )?;

        let proto_live = vm.roots.iter_proto;
        mark_as_prototype_chain(vm, proto_live);
        if vm.locked_down {
            crate::object::freeze_intrinsic(vm, proto_live);
        }
    }
    if vm.iter_obj_shape == 0 {
        vm.iter_obj_shape = vm
            .shapes
            .new_root_shape_with_reserved(4, SHAPE_FLAG_ITERATOR);
        vm.state.iter_obj_shape = vm.iter_obj_shape;
        let _ = ensure_iter_result_shape(vm);
    }
    Ok((vm.roots.iter_proto, vm.iter_obj_shape))
}

#[inline]
fn ensure_iter_result_shape(vm: &mut Vm) -> u32 {
    if vm.iter_result_shape != 0 {
        return vm.iter_result_shape;
    }
    let root = vm.shapes.root_shape_id();
    let a_val = vm.roots.atoms.intern("value");
    let a_done = vm.roots.atoms.intern("done");
    let (sh1, _) = vm
        .shapes
        .transition_add(root, a_val, PROP_DEFAULT)
        .expect("iter result value shape");
    let (sh2, _) = vm
        .shapes
        .transition_add(sh1, a_done, PROP_DEFAULT)
        .expect("iter result done shape");
    vm.iter_result_shape = sh2;
    vm.state.iter_result_shape = sh2;
    sh2
}

/// Allocate `{ value, done }` using a pre-cached 2-slot shape (zero atom interning or shape lookup).
pub fn make_iter_result_obj(vm: &mut Vm, val: Value, done: bool) -> Result<Value, Value> {
    let sh = ensure_iter_result_shape(vm);
    let val_root = vm.push_root(val);
    let ptr = vm
        .alloc_gc(object_size(2))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let proto = vm.roots.intrinsics.object_proto;
    unsafe {
        let raw = vm.heap.ptr_to_raw(ptr);
        let obj = raw as *mut ObjectCell;
        (*obj).header = CellHeader::new(CellKind::Object, 0, 2, sh);
        (*obj).overflow = HeapPtr32::NULL;
        (*obj).proto = proto;
        let slots = object_inline_slots_mut(vm.heap.cage_base(), ptr);
        slots[0] = SmallValue::EMPTY;
        slots[1] = if done {
            SmallValue::TRUE
        } else {
            SmallValue::FALSE
        };
    }
    let obj_root = vm.push_root(Value::from_object(ptr));
    let val_live = vm.root_at(val_root);
    let val_sv = vm.pack_small_value(val_live).map_err(|_| {
        vm.pop_roots(val_root);
        vm.make_range_error("Out of memory")
    })?;
    let ptr_live = vm.root_at(obj_root).as_ptr().unwrap();
    unsafe {
        let slots = object_inline_slots_mut(vm.heap.cage_base(), ptr_live);
        slots[0] = val_sv;
    }
    vm.heap.write_barrier_sv(ptr_live, val_sv);
    vm.pop_roots(val_root);
    Ok(Value::from_object(ptr_live))
}

/// Eagerly initialize all hidden ES2024 iterator prototypes (`%IteratorPrototype%`,
/// built-in iterator base, Array/String/Map/Set iterator prototypes, and
/// `%RegExpStringIteratorPrototype%`) during `init_intrinsics` so `lockdown_intrinsics`
/// freezes every one of them before guest JS runs.
pub fn init_iterator_intrinsics(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let _ = ensure_kind_iter_proto(vm, IterKind::ArrayValues)?;
    let _ = ensure_kind_iter_proto(vm, IterKind::StringChars)?;
    let _ = ensure_kind_iter_proto(vm, IterKind::MapKeys)?;
    let _ = ensure_kind_iter_proto(vm, IterKind::SetValues)?;
    let _ = crate::regexp_es2024::ensure_regexp_string_iter_proto(vm).map_err(|_| OutOfMemory)?;
    Ok(())
}

/// Returns `true` if `%ArrayIteratorPrototype%.next` is still the unmodified intrinsic `IteratorNext`.
pub(crate) fn array_iter_next_is_default(vm: &mut Vm) -> bool {
    let p = vm.roots.intrinsics.array_iter_proto;
    if p.is_null() {
        return true;
    }
    let a_next = vm.roots.atoms.intern("next");
    let nv = get_prop_by_atom(vm, Value::from_object(p), a_next);
    is_builtin_fn(vm, nv, BuiltinId::IteratorNext)
}

/// Obtain the per-kind iterator prototype inheriting from `vm.roots.iter_proto`
/// with the ES2024 `@@toStringTag` property (`"Array Iterator"`, `"String Iterator"`, etc.).
fn ensure_kind_iter_proto(vm: &mut Vm, kind: IterKind) -> Result<(HeapPtr32, u32), OutOfMemory> {
    let (_, shape_id) = ensure_iter_proto_and_shape(vm)?;
    let base_ip = ensure_base_iterator_proto(vm)?;
    let (existing, tag, slot_idx): (HeapPtr32, &[u8], Option<usize>) = match kind {
        IterKind::ArrayValues | IterKind::ArrayKeys | IterKind::ArrayEntries => {
            (vm.roots.intrinsics.array_iter_proto, b"Array Iterator", Some(0))
        }
        IterKind::StringChars => (vm.roots.intrinsics.string_iter_proto, b"String Iterator", None),
        IterKind::MapKeys | IterKind::MapValues | IterKind::MapEntries => {
            (vm.roots.intrinsics.map_iter_proto, b"Map Iterator", Some(1))
        }
        IterKind::SetValues | IterKind::SetEntries => {
            (vm.roots.intrinsics.set_iter_proto, b"Set Iterator", Some(2))
        }
    };
    if !existing.is_null() {
        if let Some(si) = slot_idx {
            vm.state.iter_protos[si] = existing;
        }
        return Ok((existing, shape_id));
    }
    let sub = alloc_object_with_proto(vm, base_ip, 4)?;
    let r_sub = vm.push_root(Value::from_object(sub));
    let next_fn = alloc_native_fn(vm, BuiltinId::IteratorNext as u32, "next", 0)?;
    let sub_p = vm.root_at(r_sub).as_ptr().unwrap();
    crate::es2024_wave::def_attrs_oom(vm, sub_p, "next", Value::from_object(next_fn), true, false, true)?;
    let tag_s = vm.alloc_ascii(tag)?;
    let tag_k = symbol_to_prop_key(SYM_TO_STRING_TAG);
    let sub_p = vm.root_at(r_sub).as_ptr().unwrap();
    crate::es2024_wave::def_attrs_oom(
        vm,
        sub_p,
        &tag_k,
        Value::from_string(tag_s),
        false,
        false,
        true,
    )?;
    let sub_live = vm.root_at(r_sub).as_ptr().unwrap();
    mark_as_prototype_chain(vm, sub_live);
    if vm.locked_down {
        crate::object::freeze_intrinsic(vm, sub_live);
    }
    match kind {
        IterKind::ArrayValues | IterKind::ArrayKeys | IterKind::ArrayEntries => {
            vm.roots.intrinsics.array_iter_proto = sub_live;
        }
        IterKind::StringChars => vm.roots.intrinsics.string_iter_proto = sub_live,
        IterKind::MapKeys | IterKind::MapValues | IterKind::MapEntries => {
            vm.roots.intrinsics.map_iter_proto = sub_live;
        }
        IterKind::SetValues | IterKind::SetEntries => {
            vm.roots.intrinsics.set_iter_proto = sub_live;
        }
    }
    vm.pop_roots(r_sub);
    if let Some(si) = slot_idx {
        vm.state.iter_protos[si] = sub_live;
    }
    Ok((sub_live, shape_id))
}

/// Create a zero-leak heap-resident JS iterator object with its kind-specific prototype.
pub fn make_iterator_obj(vm: &mut Vm, kind: IterKind, target: Value) -> Result<Value, OutOfMemory> {
    let saved = vm.push_root(target);
    let (proto_ptr, shape_id) = ensure_kind_iter_proto(vm, kind)?;
    let r_proto = vm.push_root(Value::from_object(proto_ptr));
    let ptr = vm.alloc_gc(object_size(4))?;
    let proto_live = vm.root_at(r_proto).as_ptr().unwrap();
    let t_live = vm.root_at(saved);
    let clear_epoch = if matches!(
        kind,
        IterKind::MapKeys
            | IterKind::MapValues
            | IterKind::MapEntries
            | IterKind::SetValues
            | IterKind::SetEntries
    ) && t_live.is_object()
    {
        unsafe {
            (*(vm.heap.ptr_to_raw(t_live.as_ptr().unwrap()) as *const CollectionCell)).clear_epoch
        }
    } else {
        0
    };
    unsafe {
        let raw = vm.heap.ptr_to_raw(ptr);
        let obj = raw as *mut ObjectCell;
        (*obj).header = CellHeader::new(CellKind::Object, 0, 4, shape_id);
        (*obj).overflow = HeapPtr32::NULL;
        (*obj).proto = proto_live;
        let slots = object_inline_slots_mut(vm.heap.cage_base(), ptr);
        slots[0] = SmallValue::UNDEFINED;
        slots[1] = SmallValue::from_smi(0).unwrap();
        slots[2] = SmallValue::from_smi(kind as u8 as i32).unwrap();
        slots[3] = SmallValue::from_smi((clear_epoch & EPOCH_SMI_MASK) as i32).unwrap();
    }
    let obj_root = vm.push_root(Value::from_object(ptr));
    let t_live = vm.root_at(saved);
    let target_sv = vm.pack_small_value(t_live)?;
    let ptr_live = vm.root_at(obj_root).as_ptr().unwrap();
    unsafe {
        let slots = object_inline_slots_mut(vm.heap.cage_base(), ptr_live);
        slots[0] = target_sv;
    }
    vm.heap.write_barrier_sv(ptr_live, target_sv);
    vm.pop_roots(saved);
    Ok(Value::from_object(ptr_live))
}

/// `BuiltinId::IteratorNext` — step a built-in heap iterator (`Array`, `String`, `Map`, `Set`).
pub fn step_iterator_obj(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("Invalid iterator"));
    }
    let iter_ptr = this.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(iter_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) || !vm.shapes.is_iterator(hdr.extra) {
        return Err(vm.make_type_error("Invalid iterator"));
    }
    let (target_sv, idx_sv, kind_sv, epoch_sv) = unsafe {
        let slots = object_inline_slots_mut(vm.heap.cage_base(), iter_ptr);
        (slots[0], slots[1], slots[2], slots[3])
    };
    let kind_raw = kind_sv.as_smi().unwrap_or(ITER_EXHAUSTED_BIT);
    if (kind_raw & ITER_EXHAUSTED_BIT) != 0 {
        return make_iter_result_obj(vm, Value::UNDEFINED, true);
    }
    let Some(kind) = iter_kind_from_u8((kind_raw & 0xff) as u8) else {
        return Err(vm.make_type_error("Invalid iterator"));
    };
    let mut idx = idx_sv.as_smi().unwrap_or(0) as u32;
    let mut iter_epoch = epoch_sv.as_smi().unwrap_or(0) as u32;
    let target = vm.unpack_small_value(target_sv);

    match kind {
        IterKind::ArrayValues | IterKind::ArrayKeys | IterKind::ArrayEntries => {
            let saved = vm.push_root(Value::from_object(iter_ptr));
            let r_tgt = vm.push_root(target);
            let len = match crate::array_generic::to_length(vm, target) {
                Ok(n) => n,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            let iter_live = vm.root_at(saved).as_ptr().unwrap();
            if (idx as u64) >= len {
                mark_exhausted(vm, iter_live, kind_raw);
                vm.pop_roots(saved);
                return make_iter_result_obj(vm, Value::UNDEFINED, true);
            }
            unsafe {
                let slots = object_inline_slots_mut(vm.heap.cage_base(), iter_live);
                slots[1] = SmallValue::from_smi((idx + 1) as i32).unwrap();
            }
            let v = match kind {
                IterKind::ArrayValues => {
                    let tgt_live = vm.root_at(r_tgt);
                    match crate::array_generic::elem_get(vm, tgt_live, idx as u64) {
                        Ok(el) => el,
                        Err(e) => {
                            vm.pop_roots(saved);
                            return Err(e);
                        }
                    }
                }
                IterKind::ArrayKeys => Value::from_f64(idx as f64),
                IterKind::ArrayEntries => {
                    let pair = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("Out of memory")
                    })?;
                    let pr = vm.push_root(Value::from_object(pair));
                    let tgt_live = vm.root_at(r_tgt);
                    let elem = match crate::array_generic::elem_get(vm, tgt_live, idx as u64) {
                        Ok(el) => el,
                        Err(e) => {
                            vm.pop_roots(saved);
                            return Err(e);
                        }
                    };
                    let er = vm.push_root(elem);
                    array_push(
                        vm,
                        vm.root_at(pr).as_ptr().unwrap(),
                        Value::from_f64(idx as f64),
                    )
                    .map_err(|_| {
                        vm.pop_roots(saved);
                        vm.make_range_error("Out of memory")
                    })?;
                    array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(er)).map_err(
                        |_| {
                            vm.pop_roots(saved);
                            vm.make_range_error("Out of memory")
                        },
                    )?;
                    vm.root_at(pr)
                }
                _ => Value::UNDEFINED,
            };
            vm.pop_roots(saved);
            make_iter_result_obj(vm, v, false)
        }
        IterKind::StringChars => {
            let sp = target.as_ptr().unwrap();
            let (step_char, next_idx) = unsafe {
                let (bytes, two_byte, utf16_len, _) = string_parts(&vm.heap, sp);
                let i = idx as usize;
                if i >= utf16_len as usize {
                    (None, idx)
                } else if !two_byte {
                    (Some((bytes[i] as u16, None)), idx + 1)
                } else {
                    let u0 = u16::from_le_bytes([bytes[i * 2], bytes[i * 2 + 1]]);
                    if (0xD800..=0xDBFF).contains(&u0) && i + 1 < utf16_len as usize {
                        let u1 = u16::from_le_bytes([bytes[(i + 1) * 2], bytes[(i + 1) * 2 + 1]]);
                        if (0xDC00..=0xDFFF).contains(&u1) {
                            (Some((u0, Some(u1))), idx + 2)
                        } else {
                            (Some((u0, None)), idx + 1)
                        }
                    } else {
                        (Some((u0, None)), idx + 1)
                    }
                }
            };
            let Some((u0, u1_opt)) = step_char else {
                mark_exhausted(vm, iter_ptr, kind_raw);
                return make_iter_result_obj(vm, Value::UNDEFINED, true);
            };
            unsafe {
                let slots = object_inline_slots_mut(vm.heap.cage_base(), iter_ptr);
                slots[1] = SmallValue::from_smi(next_idx as i32).unwrap();
            }
            let ch_ptr = if let Some(u1) = u1_opt {
                vm.alloc_utf16(&[u0, u1])
            } else if u0 < 128 {
                vm.get_ascii_char_str(u0 as u8)
            } else if u0 < 256 {
                vm.alloc_ascii(&[u0 as u8])
            } else {
                vm.alloc_utf16(&[u0])
            }
            .map_err(|_| vm.make_range_error("Out of memory"))?;
            make_iter_result_obj(vm, Value::from_string(ch_ptr), false)
        }
        IterKind::MapKeys | IterKind::MapValues | IterKind::MapEntries => {
            let col = target.as_ptr().unwrap();
            let (entries, cur_epoch) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                (c.entries, c.clear_epoch & EPOCH_SMI_MASK)
            };
            if cur_epoch != iter_epoch {
                idx = 0;
                iter_epoch = cur_epoch;
            }
            let mut i = (idx as usize).saturating_mul(2);
            let mut found = None;
            if !entries.is_null() {
                let raw = vm.heap.ptr_to_raw(entries);
                let cell = unsafe { &*(raw as *const SmallValueArrayCell) };
                let len = (cell.len as usize).min(cell.header.extra as usize);
                let mut skips = 0u64;
                while i + 2 <= len {
                    let (sv_k, sv_v) = unsafe {
                        let base = raw.add(core::mem::size_of::<SmallValueArrayCell>())
                            as *const SmallValue;
                        (*base.add(i), *base.add(i + 1))
                    };
                    if sv_k != SmallValue::EMPTY {
                        found = Some((
                            vm.unpack_small_value(sv_k),
                            vm.unpack_small_value(sv_v),
                            (i / 2 + 1) as u32,
                        ));
                        break;
                    }
                    i += 2;
                    skips += 1;
                    if skips.is_multiple_of(64) && vm.charge_runtime_fuel(4).is_err() {
                        return Err(Value::UNDEFINED);
                    }
                }
            }
            let Some((k, v, ni)) = found else {
                mark_exhausted(vm, iter_ptr, kind_raw);
                return make_iter_result_obj(vm, Value::UNDEFINED, true);
            };
            unsafe {
                let slots = object_inline_slots_mut(vm.heap.cage_base(), iter_ptr);
                slots[1] = SmallValue::from_smi(ni as i32).unwrap();
                slots[3] = SmallValue::from_smi(iter_epoch as i32).unwrap();
            }
            let out_v = match kind {
                IterKind::MapKeys => k,
                IterKind::MapValues => v,
                IterKind::MapEntries => {
                    let kr = vm.push_root(k);
                    let vr = vm.push_root(v);
                    let pair = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
                        vm.pop_roots(kr);
                        vm.make_range_error("Out of memory")
                    })?;
                    let pr = vm.push_root(Value::from_object(pair));
                    array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(kr)).map_err(
                        |_| {
                            vm.pop_roots(kr);
                            vm.make_range_error("Out of memory")
                        },
                    )?;
                    array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(vr)).map_err(
                        |_| {
                            vm.pop_roots(kr);
                            vm.make_range_error("Out of memory")
                        },
                    )?;
                    let res = vm.root_at(pr);
                    vm.pop_roots(kr);
                    res
                }
                _ => Value::UNDEFINED,
            };
            make_iter_result_obj(vm, out_v, false)
        }
        IterKind::SetValues | IterKind::SetEntries => {
            let col = target.as_ptr().unwrap();
            let (entries, cur_epoch) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                (c.entries, c.clear_epoch & EPOCH_SMI_MASK)
            };
            if cur_epoch != iter_epoch {
                idx = 0;
                iter_epoch = cur_epoch;
            }
            let mut i = idx as usize;
            let mut found = None;
            if !entries.is_null() {
                let raw = vm.heap.ptr_to_raw(entries);
                let cell = unsafe { &*(raw as *const SmallValueArrayCell) };
                let len = (cell.len as usize).min(cell.header.extra as usize);
                let mut skips = 0u64;
                while i < len {
                    let sv = unsafe {
                        let base = raw.add(core::mem::size_of::<SmallValueArrayCell>())
                            as *const SmallValue;
                        *base.add(i)
                    };
                    if sv != SmallValue::EMPTY {
                        found = Some((vm.unpack_small_value(sv), (i + 1) as u32));
                        break;
                    }
                    i += 1;
                    skips += 1;
                    if skips.is_multiple_of(64) && vm.charge_runtime_fuel(4).is_err() {
                        return Err(Value::UNDEFINED);
                    }
                }
            }
            let Some((v, ni)) = found else {
                mark_exhausted(vm, iter_ptr, kind_raw);
                return make_iter_result_obj(vm, Value::UNDEFINED, true);
            };
            unsafe {
                let slots = object_inline_slots_mut(vm.heap.cage_base(), iter_ptr);
                slots[1] = SmallValue::from_smi(ni as i32).unwrap();
                slots[3] = SmallValue::from_smi(iter_epoch as i32).unwrap();
            }
            let out_v = if kind == IterKind::SetEntries {
                let vr = vm.push_root(v);
                let pair = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
                    vm.pop_roots(vr);
                    vm.make_range_error("Out of memory")
                })?;
                let pr = vm.push_root(Value::from_object(pair));
                array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(vr)).map_err(|_| {
                    vm.pop_roots(vr);
                    vm.make_range_error("Out of memory")
                })?;
                array_push(vm, vm.root_at(pr).as_ptr().unwrap(), vm.root_at(vr)).map_err(|_| {
                    vm.pop_roots(vr);
                    vm.make_range_error("Out of memory")
                })?;
                let res = vm.root_at(pr);
                vm.pop_roots(vr);
                res
            } else {
                v
            };
            make_iter_result_obj(vm, out_v, false)
        }
    }
}

#[inline(always)]
fn mark_exhausted(vm: &mut Vm, iter_ptr: HeapPtr32, kind_raw: i32) {
    unsafe {
        let slots = object_inline_slots_mut(vm.heap.cage_base(), iter_ptr);
        slots[0] = SmallValue::UNDEFINED;
        slots[2] = SmallValue::from_smi(kind_raw | ITER_EXHAUSTED_BIT).unwrap();
    }
}

/// `BuiltinId::IsFastArray(val, packed_only?)`: true iff `val` is a standard `Array`
/// with unmodified `Array.prototype[Symbol.iterator]` and unmodified iterator protocol.
pub fn builtin_is_fast_array(vm: &mut Vm, args: &[Value]) -> Value {
    let val = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !val.is_object() {
        return Value::FALSE;
    }
    let ptr = val.as_ptr().unwrap();
    let arr = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell) };
    if arr.header.kind() != Some(CellKind::Array)
        || arr.proto != vm.roots.intrinsics.array_proto
        || !arr.props.is_null()
    {
        return Value::FALSE;
    }
    let packed_only = args.get(1).copied() == Some(Value::TRUE);
    if packed_only {
        let ek = arr.header.aux();
        if ek != ElementsKind::PackedDouble as u16 && ek != ElementsKind::PackedValues as u16 {
            return Value::FALSE;
        }
    }
    let cur_epoch = vm.shapes.proto_epoch;
    if vm.fast_array_iter_epoch == cur_epoch {
        if vm.fast_array_iter_ok {
            vm.state.fast_array_valid_epoch = cur_epoch;
        }
        return Value::from_bool(vm.fast_array_iter_ok);
    }
    let ok = check_array_iterator_unmodified(vm);
    vm.fast_array_iter_epoch = cur_epoch;
    vm.fast_array_iter_ok = ok;
    if ok {
        vm.state.fast_array_valid_epoch = cur_epoch;
    }
    Value::from_bool(ok)
}

pub(crate) fn check_array_iterator_unmodified(vm: &mut Vm) -> bool {
    let a_iter = vm.roots.atoms.intern_symbol(SYM_ITERATOR);
    let ap = Value::from_object(vm.roots.intrinsics.array_proto);
    let iter_fn = get_prop_by_atom(vm, ap, a_iter);
    if !is_builtin_fn(vm, iter_fn, BuiltinId::ArrayValues) {
        return false;
    }
    // @ref LLP 0007.021#22-guarded-array-hof-compiler-inlining-ibex-compilesrcarray_hof_inliners-exprrs-fast_pathsrs — verify Array.prototype HOFs & Array[Symbol.species] for IsFastArray(408)
    for (name, bid) in [
        ("map", BuiltinId::ArrayMap),
        ("filter", BuiltinId::ArrayFilter),
        ("some", BuiltinId::ArraySome),
        ("every", BuiltinId::ArrayEvery),
        ("forEach", BuiltinId::ArrayForEach),
        ("reduce", BuiltinId::ArrayReduce),
    ] {
        let a = vm.roots.atoms.intern(name);
        let fn_val = get_prop_by_atom(vm, ap, a);
        if !is_builtin_fn(vm, fn_val, bid) {
            return false;
        }
    }
    let a_ctor = vm.roots.atoms.intern("constructor");
    let ac = Value::from_object(vm.roots.intrinsics.array_ctor);
    if get_prop_by_atom(vm, ap, a_ctor) != ac {
        return false;
    }
    let a_sp = vm.roots.atoms.intern_symbol(crate::symbol::SYM_SPECIES);
    let sp = get_prop_by_atom(vm, ac, a_sp);
    if sp != ac && !sp.is_undefined() {
        return false;
    }
    let a_next = vm.roots.atoms.intern("next");
    let a_ret = vm.roots.atoms.intern("return");
    if !vm.roots.intrinsics.array_iter_proto.is_null() {
        let aip = Value::from_object(vm.roots.intrinsics.array_iter_proto);
        let next_fn = get_prop_by_atom(vm, aip, a_next);
        if !is_builtin_fn(vm, next_fn, BuiltinId::IteratorNext) {
            return false;
        }
        if !get_prop_by_atom(vm, aip, a_ret).is_undefined() {
            return false;
        }
    }
    if !vm.roots.iter_proto.is_null() {
        let ip = Value::from_object(vm.roots.iter_proto);
        let next_fn = get_prop_by_atom(vm, ip, a_next);
        if !is_builtin_fn(vm, next_fn, BuiltinId::IteratorNext) {
            return false;
        }
        if !get_prop_by_atom(vm, ip, a_ret).is_undefined() {
            return false;
        }
    } else if vm.roots.intrinsics.array_iter_proto.is_null() {
        let op = Value::from_object(vm.roots.intrinsics.object_proto);
        if !get_prop_by_atom(vm, op, a_ret).is_undefined() {
            return false;
        }
    }
    true
}

#[inline]
fn is_builtin_fn(vm: &Vm, val: Value, expected: BuiltinId) -> bool {
    if !val.is_object() {
        return false;
    }
    let cell = unsafe { &*(vm.heap.ptr_to_raw(val.as_ptr().unwrap()) as *const NativeFnCell) };
    cell.header.kind() == Some(CellKind::NativeFn) && cell.header.extra == expected as u32
}

/// `BuiltinId::ObjectRest(source, ...excludedKeys)` — native ES262 `CopyDataProperties`.
pub fn builtin_object_rest(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let source = args.first().copied().unwrap_or(Value::UNDEFINED);
    let saved = vm.push_root(source);
    for &ex in args.iter().skip(1) {
        vm.push_root(ex);
    }
    let n_excl = args.len().saturating_sub(1);
    let mut excl_stack = [0u32; 8];
    let excl_heap: Vec<u32>;
    let excl_atoms: &[u32] = if n_excl <= 8 {
        for (i, slot) in excl_stack.iter_mut().enumerate().take(n_excl) {
            let k = vm.root_at(saved + 1 + i);
            *slot = prop_key_to_atom(vm, k);
        }
        &excl_stack[..n_excl]
    } else {
        excl_heap = (0..n_excl)
            .map(|i| {
                let k = vm.root_at(saved + 1 + i);
                prop_key_to_atom(vm, k)
            })
            .collect();
        &excl_heap
    };

    let src_live = vm.root_at(saved);
    if src_live.is_null() || src_live.is_undefined() {
        let op = vm.roots.intrinsics.object_proto;
        let dst = alloc_object_with_proto(vm, op, 4).map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("Out of memory")
        })?;
        vm.pop_roots(saved);
        return Ok(Value::from_object(dst));
    }

    // Fast path: plain non-dict, non-accessor ObjectCell (99.9% of object rest spread).
    if src_live.is_object() {
        let sp = src_live.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(sp) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object) {
            let sh = hdr.extra;
            if !vm.shapes.is_dict(sh) && !vm.shapes.has_accessor(sh) {
                let prop_count = vm.shapes.get(sh).prop_count as usize;
                let cap = prop_count.saturating_sub(n_excl).clamp(2, 16) as u16;
                let op = vm.roots.intrinsics.object_proto;
                let dst = alloc_object_with_proto(vm, op, cap).map_err(|_| {
                    vm.pop_roots(saved);
                    vm.make_range_error("Out of memory")
                })?;
                let d_root = vm.push_root(Value::from_object(dst));

                // Stack-collected own keys for <= 16 properties (zero Rust heap alloc!).
                if prop_count <= 16 {
                    let mut stack_keys = [(0u32, PropDesc { slot: 0, attrs: 0 }); 16];
                    let mut klen = 0usize;
                    let mut cur = sh;
                    let mut has_digit_key = false;
                    while cur > 1 {
                        let s = vm.shapes.get(cur);
                        if s.key != u32::MAX {
                            if vm
                                .roots
                                .atoms
                                .get_str(s.key)
                                .as_bytes()
                                .first()
                                .is_some_and(|b| b.is_ascii_digit())
                            {
                                has_digit_key = true;
                            }
                            stack_keys[klen] = (
                                s.key,
                                PropDesc {
                                    slot: s.slot,
                                    attrs: s.attrs,
                                },
                            );
                            klen += 1;
                        }
                        cur = s.parent;
                    }
                    if !has_digit_key {
                        // Direct raw-SmallValue copy + shape transition (zero unpack/pack/lookup!).
                        let src_inline_cap = unsafe { (*(vm.heap.ptr_to_raw(vm.root_at(saved).as_ptr().unwrap()) as *const ObjectCell)).header.aux() };
                        let dst_ptr = vm.root_at(d_root).as_ptr().unwrap();
                        let dst_inline_cap = unsafe { (*(vm.heap.ptr_to_raw(dst_ptr) as *const ObjectCell)).header.aux() };
                        let mut dst_shape = unsafe { (*(vm.heap.ptr_to_raw(dst_ptr) as *const ObjectCell)).header.extra };
                        // @ref LLP 0007.017#25-dense-array-higher-order-methods-faster-objectrest--async--await-microtask-fast-path-fast_pathsrs-array_genericrs-iter_opsrs-promise_es2024rs-promisers-dispatch_fast_extrac — hoist nursery check + defer final shape write
                        let mut dst_now = vm.root_at(d_root).as_ptr().unwrap();
                        let dst_in_nursery = vm.heap.is_nursery(dst_now);
                        let src_ptr0 = vm.root_at(saved).as_ptr().unwrap();
                        let mut deferred_shape = false;
                        let mut cache_ok = (1..=3).contains(&n_excl) && dst_inline_cap <= 16;
                        let mut copy_cnt = 0usize;
                        let mut src_slots = [0u8; 8];
                        for i in (0..klen).rev() {
                            let (atom, desc) = stack_keys[i];
                            if (desc.attrs & PROP_ENUMERABLE) == 0
                                || excl_atoms.contains(&atom)
                                || vm.roots.atoms.is_internal_atom(atom)
                            {
                                continue;
                            }
                            if desc.slot < src_inline_cap as u32
                                && let Some((next_sh, dst_slot)) =
                                    vm.shapes.transition_add(dst_shape, atom, PROP_DEFAULT)
                                && dst_slot < dst_inline_cap as u32
                            {
                                if cache_ok && copy_cnt < 8 && desc.slot < 256 && dst_slot == copy_cnt as u32 {
                                    src_slots[copy_cnt] = desc.slot as u8;
                                    copy_cnt += 1;
                                } else {
                                    cache_ok = false;
                                }
                                let src_ptr = if deferred_shape {
                                    src_ptr0
                                } else {
                                    vm.root_at(saved).as_ptr().unwrap()
                                };
                                let sv = unsafe {
                                    object_inline_slots_mut(vm.heap.cage_base(), src_ptr)
                                        [desc.slot as usize]
                                };
                                unsafe {
                                    object_inline_slots_mut(vm.heap.cage_base(), dst_now)
                                        [dst_slot as usize] = sv;
                                }
                                if !dst_in_nursery {
                                    vm.heap.write_barrier_sv(dst_now, sv);
                                }
                                dst_shape = next_sh;
                                deferred_shape = true;
                                continue;
                            }
                            cache_ok = false;
                            if deferred_shape {
                                unsafe {
                                    (*(vm.heap.ptr_to_raw(dst_now) as *mut ObjectCell))
                                        .header
                                        .extra = dst_shape;
                                }
                                deferred_shape = false;
                            }
                            let src_ptr = vm.root_at(saved).as_ptr().unwrap();
                            let val = read_own_slot(vm, src_ptr, desc.slot);
                            let dst_cur = vm.root_at(d_root).as_ptr().unwrap();
                            if put_own_prop_unchecked(vm, dst_cur, atom, val).is_err() {
                                vm.pop_roots(saved);
                                return Err(vm.make_range_error("Out of memory"));
                            }
                            dst_now = vm.root_at(d_root).as_ptr().unwrap();
                            dst_shape = unsafe {
                                (*(vm.heap.ptr_to_raw(dst_now) as *const ObjectCell))
                                    .header
                                    .extra
                            };
                        }
                        if deferred_shape {
                            unsafe {
                                (*(vm.heap.ptr_to_raw(dst_now) as *mut ObjectCell))
                                    .header
                                    .extra = dst_shape;
                            }
                        }
                        // @ref LLP 0007.022#23-c-objectrest407-shape-transition-cache--guarded-arrayprototypereduce-inlining-abirs-dispatch_abih-vmrs-realm_templaters-iter_opsrs-dispatch_callincc-dispatch_fast_w18c-array_hof_inliners — populate 64-entry ObjectRest C cache
                        if cache_ok {
                            crate::fast_paths_w18::record_object_rest_cache(
                                vm, saved, n_excl, sh, dst_shape, dst_inline_cap, copy_cnt, src_slots,
                            );
                        }
                        let out = vm.root_at(d_root);
                        vm.pop_roots(saved);
                        return Ok(out);
                    }
                }

                let raw_keys = vm.shapes.own_keys_in_order(sh);
                let has_digit_key = raw_keys.iter().any(|&(a, _)| {
                    vm.roots
                        .atoms
                        .get_str(a)
                        .as_bytes()
                        .first()
                        .is_some_and(|b| b.is_ascii_digit())
                });
                let keys = if has_digit_key {
                    order_own_prop_keys(&vm.roots.atoms, raw_keys)
                } else {
                    raw_keys
                };
                for (atom, desc) in keys {
                    if (desc.attrs & PROP_ENUMERABLE) == 0
                        || excl_atoms.contains(&atom)
                        || vm.roots.atoms.is_internal_atom(atom)
                    {
                        continue;
                    }
                    let sv = vm.root_at(saved);
                    let val =
                        crate::descriptor::read_own_prop_value(vm, sv, sv.as_ptr().unwrap(), desc)?;
                    let dst_ptr = vm.root_at(d_root).as_ptr().unwrap();
                    if put_own_prop_unchecked(vm, dst_ptr, atom, val).is_err() {
                        vm.pop_roots(saved);
                        return Err(vm.make_range_error("Out of memory"));
                    }
                }
                let out = vm.root_at(d_root);
                vm.pop_roots(saved);
                return Ok(out);
            }
        }
    }

    // General spec path: strings, arrays, Proxies, objects with accessors/dict storage, primitives.
    let op = vm.roots.intrinsics.object_proto;
    let dst = alloc_object_with_proto(vm, op, 4).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let d_root = vm.push_root(Value::from_object(dst));
    let src_live = vm.root_at(saved);
    if src_live.is_string() {
        let len = unsafe { string_parts(&vm.heap, src_live.as_ptr().unwrap()).2 };
        for i in 0..len {
            let key_str = i.to_string();
            let atom = vm.roots.atoms.intern(&key_str);
            if excl_atoms.contains(&atom) {
                continue;
            }
            let s_ptr = vm.root_at(saved).as_ptr().unwrap();
            let ch = unsafe {
                let (bytes, two_byte, _, _) = string_parts(&vm.heap, s_ptr);
                if !two_byte {
                    bytes[i as usize] as u16
                } else {
                    u16::from_le_bytes([bytes[(i as usize) * 2], bytes[(i as usize) * 2 + 1]])
                }
            };
            let cp = if ch < 128 {
                vm.get_ascii_char_str(ch as u8)
            } else if ch < 256 {
                vm.alloc_ascii(&[ch as u8])
            } else {
                vm.alloc_utf16(&[ch])
            }
            .map_err(|_| {
                vm.pop_roots(saved);
                vm.make_range_error("Out of memory")
            })?;
            let dst_ptr = vm.root_at(d_root).as_ptr().unwrap();
            if put_own_prop_unchecked(vm, dst_ptr, atom, Value::from_string(cp)).is_err() {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        }
        let out = vm.root_at(d_root);
        vm.pop_roots(saved);
        return Ok(out);
    }

    if src_live.is_object() {
        let keys_arr = match crate::proxy::builtin_reflect(vm, 6, &[src_live]) {
            Ok(k) => k,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let kr = vm.push_root(keys_arr);
        let klen = array_len(vm, keys_arr.as_ptr().unwrap());
        let a_enum = vm.roots.atoms.intern("enumerable");
        for i in 0..klen {
            let key = array_get(vm, vm.root_at(kr).as_ptr().unwrap(), i);
            let atom = prop_key_to_atom(vm, key);
            if excl_atoms.contains(&atom) {
                continue;
            }
            let src_now = vm.root_at(saved);
            let desc = match builtin_get_own_property_descriptor(vm, src_now, key) {
                Ok(d) => d,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            if desc.is_undefined() || desc.is_null() {
                continue;
            }
            let is_enum = get_prop_by_atom(vm, desc, a_enum);
            if is_enum != Value::TRUE {
                continue;
            }
            let src_now = vm.root_at(saved);
            let val = match get_prop_result(vm, src_now, atom, None) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e);
                }
            };
            let dst_ptr = vm.root_at(d_root).as_ptr().unwrap();
            if put_own_prop_unchecked(vm, dst_ptr, atom, val).is_err() {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        }
    }

    let out = vm.root_at(d_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// Allocate the null-prototype `{ index, input, groups }` props object for a RegExp match array
/// using a pre-cached shape (zero atom interning or shape transitions per match).
pub fn alloc_match_props_obj(
    vm: &mut Vm,
    index: usize,
    input_str: HeapPtr32,
    groups_val: Value,
) -> Result<HeapPtr32, Value> {
    let sh = if vm.match_props_shape != 0 {
        vm.match_props_shape
    } else {
        let root = root_shape_for_proto(vm, HeapPtr32::NULL);
        let a_idx = vm.roots.atoms.intern("index");
        let a_inp = vm.roots.atoms.intern("input");
        let a_grp = vm.roots.atoms.intern("groups");
        let (s1, _) = vm.shapes.transition_add(root, a_idx, PROP_DEFAULT).unwrap();
        let (s2, _) = vm.shapes.transition_add(s1, a_inp, PROP_DEFAULT).unwrap();
        let (s3, _) = vm.shapes.transition_add(s2, a_grp, PROP_DEFAULT).unwrap();
        vm.match_props_shape = s3;
        s3
    };
    let saved = vm.push_root(Value::from_string(input_str));
    vm.push_root(groups_val);
    let ptr = vm.alloc_gc(object_size(4)).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    unsafe {
        let raw = vm.heap.ptr_to_raw(ptr);
        let obj = raw as *mut ObjectCell;
        (*obj).header = CellHeader::new(CellKind::Object, 0, 4, sh);
        (*obj).overflow = HeapPtr32::NULL;
        (*obj).proto = HeapPtr32::NULL;
        let slots = object_inline_slots_mut(vm.heap.cage_base(), ptr);
        slots.fill(SmallValue::EMPTY);
    }
    let p_root = vm.push_root(Value::from_object(ptr));
    let idx_sv = vm
        .pack_small_value(Value::from_f64(index as f64))
        .map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("Out of memory")
        })?;
    let grp_sv = vm.pack_small_value(vm.root_at(saved + 1)).map_err(|_| {
        vm.pop_roots(saved);
        vm.make_range_error("Out of memory")
    })?;
    let inp_live = vm.root_at(saved).as_ptr().unwrap();
    let inp_sv = SmallValue::from_string(inp_live);
    let ptr_live = vm.root_at(p_root).as_ptr().unwrap();
    unsafe {
        let slots = object_inline_slots_mut(vm.heap.cage_base(), ptr_live);
        slots[0] = idx_sv;
        slots[1] = inp_sv;
        slots[2] = grp_sv;
    }
    vm.heap.write_barrier_sv(ptr_live, idx_sv);
    vm.heap.write_barrier_sv(ptr_live, inp_sv);
    vm.heap.write_barrier_sv(ptr_live, grp_sv);
    vm.pop_roots(saved);
    Ok(ptr_live)
}

/// Fast direct-mapped 64-entry cache `(pattern_ptr, flags_ptr) -> (compiled_id, flags)`
/// auto-invalidated on any GC, eliminating hashing and flag parsing for repeated RegExp literals.
pub fn resolve_regexp_lit_cached(
    vm: &mut Vm,
    p_ptr: HeapPtr32,
    f_ptr: HeapPtr32,
) -> Result<Option<(u32, u32)>, Value> {
    let gc_gen = vm.heap.minor_gcs + vm.heap.major_gcs;
    if vm.regexp_lit_cache_gc != gc_gen {
        vm.regexp_lit_cache.fill((0, 0, 0, 0));
        vm.regexp_lit_cache_gc = gc_gen;
    }
    let pr = p_ptr.raw();
    let fr = f_ptr.raw();
    let idx = (((pr >> 4) ^ (fr >> 4)) as usize) & 63;
    let entry = vm.regexp_lit_cache[idx];
    if entry.0 == pr && entry.1 == fr && pr != 0 {
        return Ok(Some((entry.2, entry.3)));
    }
    let flags = if f_ptr.is_null() {
        0
    } else {
        let (fb, ftb, _, _) = unsafe { string_parts(&vm.heap, f_ptr) };
        if ftb || !fb.is_ascii() {
            return Ok(None);
        }
        parse_flags(unsafe { core::str::from_utf8_unchecked(fb) })
            .map_err(|e| vm.make_syntax_error(&e))?
    };
    let (pb, ptb, plen, _) = unsafe { string_parts(&vm.heap, p_ptr) };
    if ptb || plen == 0 || !pb.is_ascii() {
        return Ok(None);
    }
    let src_str = unsafe { core::str::from_utf8_unchecked(pb) };
    let (compiled_id, _) = vm
        .regexps
        .compile_or_get(src_str, flags)
        .map_err(|e| vm.make_syntax_error(&e))?;
    vm.state.regexp_fast = vm.regexps.fast_table.as_ptr();
    vm.state.num_regexp_fast = vm.regexps.fast_table.len() as u32;
    vm.sync_kernel_aux_bytes()
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    vm.regexp_lit_cache[idx] = (pr, fr, compiled_id, flags);
    Ok(Some((compiled_id, flags)))
}

/// `BuiltinId::RegExpLitTest(pattern, flags, input)`: fast path for `/pat/flags.test(x)`
/// when non-global/non-sticky and `RegExp.prototype.test` is unmodified (zero `RegExpCell` alloc!).
pub fn builtin_regexp_lit_test(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let pat = args.first().copied().unwrap_or(Value::UNDEFINED);
    let flg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let inp = args.get(2).copied().unwrap_or(Value::UNDEFINED);

    let cur_epoch = vm.shapes.proto_epoch;
    let test_ok = if vm.regexp_test_epoch == cur_epoch {
        vm.regexp_test_ok
    } else {
        let a_test = vm.roots.atoms.intern("test");
        let rp_ptr = vm.roots.intrinsics.regexp_proto;
        let rp_sh = unsafe { (*(vm.heap.ptr_to_raw(rp_ptr) as *const ObjectCell)).header.extra };
        let test_builtin_ok = vm.shapes.lookup(rp_sh, a_test).is_some_and(|d| {
            (d.attrs & crate::shape::PROP_ACCESSOR) == 0
                && is_builtin_fn(vm, crate::object::read_own_slot(vm, rp_ptr, d.slot), BuiltinId::RegExpTest)
        });
        let ok = test_builtin_ok && crate::regexp_es2024::refresh_regexp_proto_clean_epoch(vm);
        vm.regexp_test_epoch = cur_epoch;
        vm.regexp_test_ok = ok;
        ok
    };
    if !test_ok || !pat.is_string() || !(flg.is_undefined() || flg.is_string()) {
        let saved = vm.push_root(inp);
        let re = crate::regexp_js::builtin_regexp_ctor(vm, &[pat, flg])?;
        let r_re = vm.push_root(re);
        let a_test = vm.roots.atoms.intern("test");
        let test_fn = get_prop_by_atom(vm, re, a_test);
        let re_live = vm.root_at(r_re);
        let inp_live = vm.root_at(saved);
        vm.pop_roots(saved);
        return vm.call_value(test_fn, re_live, &[inp_live]);
    }

    if !inp.is_string() || !crate::regexp_es2024::refresh_regexp_proto_clean_epoch(vm) {
        let saved = vm.push_root(inp);
        let re = crate::regexp_js::builtin_regexp_ctor(vm, &[pat, flg])
            .inspect_err(|_| vm.pop_roots(saved))?;
        let inp_live = vm.root_at(saved);
        vm.pop_roots(saved);
        return crate::regexp_js::builtin_regexp_test(vm, re, &[inp_live]);
    }
    let p_ptr = pat.as_ptr().unwrap();
    let f_ptr = if flg.is_string() {
        flg.as_ptr().unwrap()
    } else {
        HeapPtr32::NULL
    };
    let Some((compiled_id, re_flags)) = resolve_regexp_lit_cached(vm, p_ptr, f_ptr)? else {
        let saved = vm.push_root(inp);
        let re = crate::regexp_js::builtin_regexp_ctor(vm, &[pat, flg])
            .inspect_err(|_| vm.pop_roots(saved))?;
        let inp_live = vm.root_at(saved);
        vm.pop_roots(saved);
        return crate::regexp_js::builtin_regexp_test(vm, re, &[inp_live]);
    };
    crate::object_fast::record_regexp_ctor_cache(vm, p_ptr, f_ptr, p_ptr, compiled_id, re_flags);
    let str_ptr = inp.as_ptr().unwrap();
    let avail = vm.available_fuel();
    if avail == u64::MAX
        && (re_flags & (crate::regexp::FLAG_G | crate::regexp::FLAG_Y)) == 0
        && let Some(&fe) = vm.regexps.fast_table.get(compiled_id as usize)
        && fe.kind != 0
    {
        let (r, tb, _, _) = unsafe { string_parts(&vm.heap, str_ptr) };
        if !tb {
            if fe.kind == 3 {
                return Ok(Value::from_bool(crate::simd::find_byte_simd(r, fe.aux as u8).is_some()));
            } else if fe.kind == 1 || fe.kind == 6 {
                let (mut bailed, mut hit) = (false, false);
                for &b in r {
                    if b < 128 {
                        let m = if b < 64 { fe.mask_lo } else { fe.mask_hi };
                        if ((m >> (b & 63)) & 1) != 0 {
                            hit = true;
                            break;
                        }
                    } else if fe.aux != 0 {
                        bailed = true;
                        break;
                    }
                }
                if !hit && !bailed {
                    return Ok(Value::FALSE);
                }
                if hit && fe.kind == 1 {
                    return Ok(Value::TRUE);
                }
            } else if fe.kind == 4 {
                if r.is_empty() {
                    return Ok(Value::from_bool((fe.aux & 1) == 0));
                }
                let bail = (fe.aux & 2) != 0;
                let mut bailed = false;
                for &b in r {
                    if b < 128 {
                        let m = if b < 64 { fe.mask_lo } else { fe.mask_hi };
                        if ((m >> (b & 63)) & 1) == 0 {
                            return Ok(Value::FALSE);
                        }
                    } else if bail {
                        bailed = true;
                        break;
                    } else {
                        return Ok(Value::FALSE);
                    }
                }
                if !bailed {
                    return Ok(Value::TRUE);
                }
            } else if fe.kind == 5 {
                if crate::simd::find_byte_simd(r, fe.aux as u8).is_none() {
                    return Ok(Value::FALSE);
                }
            } else if fe.kind == 2 {
                if r.is_empty() {
                    return Ok(Value::FALSE);
                }
                let b = r[0];
                if b < 128 {
                    let m = if b < 64 { fe.mask_lo } else { fe.mask_hi };
                    if ((m >> (b & 63)) & 1) == 0 {
                        return Ok(Value::FALSE);
                    }
                }
            }
        }
    }
    let host_bounded = avail != u64::MAX && avail <= MAX_BACKTRACK_STEPS as u64;
    let step_budget = if avail == u64::MAX {
        MAX_BACKTRACK_STEPS
    } else {
        avail.min(MAX_BACKTRACK_STEPS as u64) as usize
    };
    let compiled_ptr = Arc::as_ptr(vm.regexps.get(compiled_id).unwrap());
    let mut scratch = vm.regexp_scratch.take().unwrap_or_default();
    let (res, steps_used) = unsafe {
        let (r, tb, _, _) = string_parts(&vm.heap, str_ptr);
        let input = if tb {
            RegExpInput::Utf16(r)
        } else {
            RegExpInput::Latin1(r)
        };
        (*compiled_ptr).test_at_budgeted_with_scratch(input, 0, step_budget, &mut scratch)
    };
    vm.regexp_scratch = Some(scratch);
    let host_exhausted = matches!(res, Err(RegExpError::BudgetExceeded)) && host_bounded;
    let charge = if host_exhausted {
        (steps_used as u64).saturating_add(1)
    } else {
        steps_used as u64
    };
    if vm.charge_runtime_fuel(charge).is_err() || host_exhausted {
        if host_exhausted && vm.nested_rust_depth > 0 {
            vm.overdraw_exceeded = true;
        }
        vm.mark_budget_exceeded();
        return Err(vm.make_range_error("execution budget exceeded"));
    }
    match res {
        Ok(Some(_)) => Ok(Value::TRUE),
        Ok(None) => Ok(Value::FALSE),
        Err(RegExpError::Syntax(s)) => Err(vm.make_syntax_error(&s)),
        Err(RegExpError::BudgetExceeded | RegExpError::StackOverflow) => {
            Err(vm.make_range_error("RegExp execution budget exceeded"))
        }
    }
}

/// `BuiltinId::ArrayAppendIterable(dst_arr, iterable)`: append all elements of `iterable`
/// into `dst_arr` with zero-allocation fast paths for standard `Array` and built-in iterators
/// (`Map.values/keys`, `Set.values`, `Array.values`), falling back to full ES262 iteration.
pub fn builtin_array_append_iterable(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let dst = args.first().copied().unwrap_or(Value::UNDEFINED);
    let src = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    if !dst.is_object() {
        return Err(vm.make_type_error("ArrayAppendIterable target is not an array"));
    }
    let saved = vm.push_root(dst);
    vm.push_root(src);

    // Fast path 1: standard unmodified Array.
    if builtin_is_fast_array(vm, &[src]) == Value::TRUE {
        if crate::fast_paths::try_fast_append_array(vm, vm.root_at(saved).as_ptr().unwrap(), vm.root_at(saved + 1).as_ptr().unwrap()) {
            vm.pop_roots(saved);
            return Ok(Value::UNDEFINED);
        }
        let len = array_len(vm, src.as_ptr().unwrap());
        for i in 0..len {
            let s_ptr = vm.root_at(saved + 1).as_ptr().unwrap();
            let v = array_get(vm, s_ptr, i);
            let d_ptr = vm.root_at(saved).as_ptr().unwrap();
            if array_push(vm, d_ptr, v).is_err() {
                vm.pop_roots(saved);
                return Err(vm.make_range_error("Out of memory"));
            }
        }
        vm.pop_roots(saved);
        return Ok(Value::UNDEFINED);
    }

    // Fast path 2: built-in heap iterator with unmodified `iter_proto` (e.g. `[...map.values()]`).
    if src.is_object() {
        let iter_ptr = src.as_ptr().unwrap();
        let hdr = unsafe { *(vm.heap.ptr_to_raw(iter_ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object)
            && vm.shapes.is_iterator(hdr.extra)
            && vm.shapes.get(hdr.extra).prop_count == 4
            && !vm.roots.iter_proto.is_null()
        {
            let proto = unsafe { (*(vm.heap.ptr_to_raw(iter_ptr) as *const ObjectCell)).proto };
            let proto_ok = proto == vm.roots.iter_proto && {
                let cur_epoch = vm.shapes.proto_epoch;
                if vm.fast_array_iter_epoch == cur_epoch {
                    vm.fast_array_iter_ok
                } else {
                    let ok = check_array_iterator_unmodified(vm);
                    vm.fast_array_iter_epoch = cur_epoch;
                    vm.fast_array_iter_ok = ok;
                    ok
                }
            };
            if proto_ok {
                let (target_sv, idx_sv, kind_sv, epoch_sv) = unsafe {
                    let slots = object_inline_slots_mut(vm.heap.cage_base(), iter_ptr);
                    (slots[0], slots[1], slots[2], slots[3])
                };
                let kind_raw = kind_sv.as_smi().unwrap_or(ITER_EXHAUSTED_BIT);
                if (kind_raw & ITER_EXHAUSTED_BIT) != 0 {
                    vm.pop_roots(saved);
                    return Ok(Value::UNDEFINED);
                }
                if let Some(kind) = iter_kind_from_u8((kind_raw & 0xff) as u8) {
                    let mut idx = idx_sv.as_smi().unwrap_or(0) as u32;
                    let iter_epoch = epoch_sv.as_smi().unwrap_or(0) as u32;
                    let target = vm.unpack_small_value(target_sv);
                    let t_root = vm.push_root(target);
                    match kind {
                        IterKind::MapKeys | IterKind::MapValues => {
                            let col = target.as_ptr().unwrap();
                            let (entries, cur_epoch) = unsafe {
                                let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                                (c.entries, c.clear_epoch & EPOCH_SMI_MASK)
                            };
                            if cur_epoch != iter_epoch {
                                idx = 0;
                            }
                            if !entries.is_null() {
                                let elen = unsafe {
                                    (*(vm.heap.ptr_to_raw(entries) as *const SmallValueArrayCell))
                                        .len as usize
                                };
                                let mut i = (idx as usize) * 2;
                                while i + 2 <= elen {
                                    let col_live = vm.root_at(t_root).as_ptr().unwrap();
                                    let ent_live = unsafe {
                                        (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell))
                                            .entries
                                    };
                                    let raw = vm.heap.ptr_to_raw(ent_live);
                                    let k_sv = unsafe {
                                        *(raw.add(
                                            core::mem::size_of::<SmallValueArrayCell>() + i * 4,
                                        )
                                            as *const SmallValue)
                                    };
                                    if k_sv != SmallValue::EMPTY {
                                        let pick = if kind == IterKind::MapKeys {
                                            k_sv
                                        } else {
                                            unsafe {
                                                *(raw.add(
                                                    core::mem::size_of::<SmallValueArrayCell>()
                                                        + (i + 1) * 4,
                                                )
                                                    as *const SmallValue)
                                            }
                                        };
                                        let v = vm.unpack_small_value(pick);
                                        let d_ptr = vm.root_at(saved).as_ptr().unwrap();
                                        if array_push(vm, d_ptr, v).is_err() {
                                            vm.pop_roots(saved);
                                            return Err(vm.make_range_error("Out of memory"));
                                        }
                                    }
                                    i += 2;
                                }
                            }
                            let it_live = vm.root_at(saved + 1).as_ptr().unwrap();
                            mark_exhausted(vm, it_live, kind_raw);
                            vm.pop_roots(saved);
                            return Ok(Value::UNDEFINED);
                        }
                        IterKind::SetValues => {
                            let col = target.as_ptr().unwrap();
                            let (entries, cur_epoch) = unsafe {
                                let c = &*(vm.heap.ptr_to_raw(col) as *const CollectionCell);
                                (c.entries, c.clear_epoch & EPOCH_SMI_MASK)
                            };
                            if cur_epoch != iter_epoch {
                                idx = 0;
                            }
                            if !entries.is_null() {
                                let elen = unsafe {
                                    (*(vm.heap.ptr_to_raw(entries) as *const SmallValueArrayCell))
                                        .len as usize
                                };
                                let mut i = idx as usize;
                                while i < elen {
                                    let col_live = vm.root_at(t_root).as_ptr().unwrap();
                                    let ent_live = unsafe {
                                        (*(vm.heap.ptr_to_raw(col_live) as *const CollectionCell))
                                            .entries
                                    };
                                    let raw = vm.heap.ptr_to_raw(ent_live);
                                    let v_sv = unsafe {
                                        *(raw.add(
                                            core::mem::size_of::<SmallValueArrayCell>() + i * 4,
                                        )
                                            as *const SmallValue)
                                    };
                                    if v_sv != SmallValue::EMPTY {
                                        let v = vm.unpack_small_value(v_sv);
                                        let d_ptr = vm.root_at(saved).as_ptr().unwrap();
                                        if array_push(vm, d_ptr, v).is_err() {
                                            vm.pop_roots(saved);
                                            return Err(vm.make_range_error("Out of memory"));
                                        }
                                    }
                                    i += 1;
                                }
                            }
                            let it_live = vm.root_at(saved + 1).as_ptr().unwrap();
                            mark_exhausted(vm, it_live, kind_raw);
                            vm.pop_roots(saved);
                            return Ok(Value::UNDEFINED);
                        }
                        _ => {}
                    }
                    vm.pop_roots(t_root);
                }
            }
        }
    }

    // Fallback: general ECMAScript iterable protocol.
    let src_live = vm.root_at(saved + 1);
    let items = match crate::collections::collect_iterable(vm, src_live) {
        Ok(v) => v,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let item_base = vm.roots.handles.len();
    for &it in &items {
        vm.push_root(it);
    }
    for i in 0..items.len() {
        let v = vm.root_at(item_base + i);
        let d_ptr = vm.root_at(saved).as_ptr().unwrap();
        if array_push(vm, d_ptr, v).is_err() {
            vm.pop_roots(saved);
            return Err(vm.make_range_error("Out of memory"));
        }
    }
    vm.pop_roots(saved);
    Ok(Value::UNDEFINED)
}
