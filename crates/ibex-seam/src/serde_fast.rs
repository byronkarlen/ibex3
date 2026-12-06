//! Per-call shape-caching helpers for `serde_bridge` (`LLP 0007.002`).
//!
//! All cached `ShapeId`s live strictly for the duration of a single `to_js` or `from_js`
//! invocation — never escaping across `RealmTemplate` resets, snapshot restores, or `Vm`s.
//!
//! @ref LLP 0007.002#1-fast-shape-cached-serde_bridgers-zero-boilerplate-zero-external-shapeid — per-call shape caches

use ibex_heap::{CellHeader, CellKind, ObjectCell, object_size};
use ibex_value::{HeapPtr32, SmallValue, Value};
use ibex_vm::Vm;
use ibex_vm::shape::{PROP_ACCESSOR, PROP_DEFAULT, PROP_ENUMERABLE};
use serde::{de, ser};
use std::fmt;

pub const MAX_SERDE_DEPTH: usize = 64;
pub const MAX_SERDE_NODES: usize = 65_536;
pub const MAX_SERDE_BYTES: usize = 4 * 1024 * 1024;

/// Configurable resource limits for [`crate::serde_bridge::from_js_with_limits`].
///
/// [`crate::serde_bridge::from_js`] uses [`SerdeLimits::default()`] (`MAX_SERDE_DEPTH`,
/// `MAX_SERDE_NODES`, `MAX_SERDE_BYTES`) to defend against untrusted guest payloads.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct SerdeLimits {
    pub max_depth: usize,
    pub max_nodes: usize,
    pub max_bytes: usize,
}

impl Default for SerdeLimits {
    fn default() -> Self {
        Self {
            max_depth: MAX_SERDE_DEPTH,
            max_nodes: MAX_SERDE_NODES,
            max_bytes: MAX_SERDE_BYTES,
        }
    }
}

pub(crate) struct DeserBudget {
    pub max_depth: usize,
    pub max_nodes: usize,
    pub max_bytes: usize,
    pub remaining_nodes: usize,
    pub remaining_bytes: usize,
}

impl DeserBudget {
    pub fn new(limits: SerdeLimits) -> Self {
        Self {
            max_depth: limits.max_depth,
            max_nodes: limits.max_nodes,
            max_bytes: limits.max_bytes,
            remaining_nodes: limits.max_nodes,
            remaining_bytes: limits.max_bytes,
        }
    }

    #[inline(always)]
    pub fn check_depth(&self, depth: usize) -> Result<(), SerdeSeamError> {
        if depth > self.max_depth {
            return Err(SerdeSeamError(format!(
                "deserialization depth exceeded max limit ({})",
                self.max_depth
            )));
        }
        Ok(())
    }

    #[inline(always)]
    pub fn charge_node(&mut self) -> Result<(), SerdeSeamError> {
        if self.remaining_nodes == 0 {
            return Err(SerdeSeamError(format!(
                "deserialization node count exceeded max limit ({})",
                self.max_nodes
            )));
        }
        self.remaining_nodes -= 1;
        Ok(())
    }

    #[inline(always)]
    pub fn charge_bytes(&mut self, n: usize) -> Result<(), SerdeSeamError> {
        if n > self.remaining_bytes {
            return Err(SerdeSeamError(format!(
                "deserialization payload size exceeded max limit ({} bytes)",
                self.max_bytes
            )));
        }
        self.remaining_bytes -= n;
        Ok(())
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SerdeSeamError(pub String);

impl fmt::Display for SerdeSeamError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for SerdeSeamError {}

impl ser::Error for SerdeSeamError {
    fn custom<T: fmt::Display>(msg: T) -> Self {
        Self(msg.to_string())
    }
}

impl de::Error for SerdeSeamError {
    fn custom<T: fmt::Display>(msg: T) -> Self {
        Self(msg.to_string())
    }
}

/// Fast static-str equality (pointer equality first, byte equality fallback).
#[inline(always)]
pub(crate) fn static_key_eq(a: &'static str, b: &'static str) -> bool {
    (a.as_ptr() == b.as_ptr() && a.len() == b.len()) || a == b
}

/// Cached serialization layout for one `(struct_name, field_len)` pair within a single `to_js` call.
pub(crate) struct CachedSerShape {
    pub name: &'static str,
    pub expected_len: usize,
    pub shape_id: u32,
    pub inline_cap: u16,
    pub keys: Vec<&'static str>,
    pub key_atoms: Vec<u32>,
}

/// Per-call `to_js` struct shape cache.
#[derive(Default)]
pub(crate) struct SerdeToJsCache {
    pub entries: Vec<CachedSerShape>,
}

impl SerdeToJsCache {
    #[inline]
    pub fn find(&self, name: &'static str, expected_len: usize) -> Option<usize> {
        for (i, e) in self.entries.iter().enumerate() {
            if e.expected_len == expected_len && static_key_eq(e.name, name) {
                return Some(i);
            }
        }
        None
    }

    /// Record a finished plain object's shape if all its fields live sequentially in inline slots
    /// `0..keys.len()` with `PROP_DEFAULT` attributes and no overflow/dictionary storage.
    pub fn try_learn(
        &mut self,
        vm: &Vm,
        obj_ptr: HeapPtr32,
        name: &'static str,
        expected_len: usize,
        keys: Vec<&'static str>,
    ) {
        if keys.is_empty() || self.entries.len() >= 32 || self.find(name, expected_len).is_some() {
            return;
        }
        let obj = unsafe { &*(vm.heap.ptr_to_raw(obj_ptr) as *const ObjectCell) };
        if !obj.overflow.is_null() {
            return;
        }
        let shape_id = obj.header.extra;
        let inline_cap = obj.header.aux();
        if vm.shapes.is_dict(shape_id)
            || (inline_cap as usize) < keys.len()
            || (vm.shapes.get(shape_id).prop_count as usize) != keys.len()
        {
            return;
        }
        let ordered = vm.shapes.own_keys_in_order(shape_id);
        if ordered.len() != keys.len() {
            return;
        }
        let mut key_atoms = Vec::with_capacity(keys.len());
        for (idx, ((atom, desc), &expected_key)) in ordered.iter().zip(keys.iter()).enumerate() {
            if desc.slot as usize != idx || desc.attrs != PROP_DEFAULT {
                return;
            }
            if (*atom as usize) >= vm.roots.atoms.cells.len() {
                return;
            }
            if vm.roots.atoms.get_str(*atom) != expected_key {
                return;
            }
            key_atoms.push(*atom);
        }
        self.entries.push(CachedSerShape {
            name,
            expected_len,
            shape_id,
            inline_cap,
            keys,
            key_atoms,
        });
    }
}

/// Allocate a nursery `ObjectCell` with `root_shape_id()` (`1`) and `SmallValue::EMPTY` inline
/// slots. Safe for GC tracing while nested field serializers execute; final `shape_id` is stamped
/// only in `SerializeStruct::end()`.
#[inline]
pub(crate) fn alloc_empty_root_object(vm: &mut Vm, inline_cap: u16) -> Result<HeapPtr32, &'static str> {
    let sz = object_size(inline_cap);
    let obj_ptr = if !vm.heap.gc_stress && !vm.heap.is_poisoned() {
        let next = vm.state.nursery_ptr.wrapping_add(sz as u32);
        if next <= vm.state.nursery_end {
            let off = vm.state.nursery_ptr;
            vm.state.nursery_ptr = next;
            vm.heap.nursery_ptr = next;
            HeapPtr32::new(off)
        } else {
            vm.alloc_gc(sz).map_err(|_| "out of memory")?
        }
    } else {
        vm.alloc_gc(sz).map_err(|_| "out of memory")?
    };
    let proto = vm.roots.intrinsics.object_proto;
    let root_shape = vm.shapes.root_shape_id();
    unsafe {
        let raw = vm.state.cage_base.add(obj_ptr.raw() as usize);
        let obj = raw as *mut ObjectCell;
        (*obj).header = CellHeader::new(CellKind::Object, 0, inline_cap, root_shape);
        (*obj).overflow = HeapPtr32::NULL;
        (*obj).proto = proto;
        let slots = core::slice::from_raw_parts_mut(
            raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue,
            inline_cap as usize,
        );
        slots.fill(SmallValue::EMPTY);
    }
    vm.heap.write_barrier_ptr(obj_ptr, proto);
    Ok(obj_ptr)
}

/// Pack `val` into a `SmallValue` (reloading `obj_ptr` from `root_idx` afterwards in case boxing a
/// double triggered GC), write it into inline slot `slot_idx`, and fire the generational barrier.
#[inline]
pub(crate) fn write_inline_slot_rooted(
    vm: &mut Vm,
    root_idx: usize,
    slot_idx: usize,
    val: Value,
) -> Result<(), &'static str> {
    let sv = vm.pack_small_value(val).map_err(|_| "out of memory")?;
    let obj_ptr = vm
        .root_at(root_idx)
        .as_ptr()
        .expect("rooted serde struct must be an object");
    unsafe {
        let raw = vm.heap.ptr_to_raw(obj_ptr);
        let obj = &*(raw as *const ObjectCell);
        debug_assert!(slot_idx < obj.header.aux() as usize);
        *(raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue).add(slot_idx) = sv;
    }
    vm.heap.write_barrier_sv(obj_ptr, sv);
    Ok(())
}

/// Stamp `shape_id` onto a rooted `ObjectCell` once all its slots `0..prop_count` are populated.
#[inline]
pub(crate) fn stamp_object_shape(vm: &mut Vm, root_idx: usize, shape_id: u32) {
    let obj_ptr = vm
        .root_at(root_idx)
        .as_ptr()
        .expect("rooted serde struct must be an object");
    unsafe {
        let obj = vm.heap.ptr_to_raw(obj_ptr) as *mut ObjectCell;
        (*obj).header.extra = shape_id;
    }
}

/// Materialize the intermediate shape for the already-written inline slots `0..count` when a
/// cached struct bails out mid-serialization (name collision or `skip_serializing_if` short finish).
pub(crate) fn transition_prefix_in_place(
    vm: &mut Vm,
    root_idx: usize,
    key_atoms_prefix: &[u32],
) {
    let mut sh = vm.shapes.root_shape_id();
    for &atom in key_atoms_prefix {
        if let Some((next_sh, _slot)) = vm.shapes.transition_add(sh, atom, PROP_DEFAULT) {
            sh = next_sh;
        }
    }
    stamp_object_shape(vm, root_idx, sh);
}

/// Insertion-ordered enumerable non-accessor property layout cached per `ShapeId` for `from_js`.
pub(crate) struct CachedDeShape {
    pub shape_id: u32,
    pub entries: Vec<(u32, u32)>,
    pub total_key_bytes: usize,
}

/// Cached direct-slot struct deserialization plan for a `(shape_id, fields)` pair.
pub(crate) struct CachedStructPlan {
    pub shape_id: u32,
    pub fields_ptr: usize,
    pub fields_len: usize,
    pub slots: Option<Vec<u32>>,
    pub total_key_bytes: usize,
    pub shape_idx: usize,
}

/// Per-call `from_js` shape & struct-field plan cache.
#[derive(Default)]
pub(crate) struct DeserShapeCache {
    pub shapes: Vec<CachedDeShape>,
    pub struct_plans: Vec<CachedStructPlan>,
}

impl DeserShapeCache {
    /// Return the index of `shape_id` in `self.shapes`, building it once on first sight.
    pub fn get_or_build_shape(&mut self, vm: &Vm, shape_id: u32) -> usize {
        for (i, s) in self.shapes.iter().enumerate() {
            if s.shape_id == shape_id {
                return i;
            }
        }
        let mut entries = Vec::new();
        let mut total_key_bytes = 0usize;
        for (atom, desc) in vm.shapes.own_keys_in_order(shape_id) {
            if (desc.attrs & PROP_ENUMERABLE) == 0 || (desc.attrs & PROP_ACCESSOR) != 0 {
                continue;
            }
            if (atom as usize) >= vm.roots.atoms.cells.len() {
                continue;
            }
            let name = vm.roots.atoms.get_str(atom);
            if ibex_vm::collections::is_hidden_prop_key(name) {
                continue;
            }
            total_key_bytes = total_key_bytes.saturating_add(name.len());
            entries.push((atom, desc.slot));
        }
        let idx = self.shapes.len();
        self.shapes.push(CachedDeShape {
            shape_id,
            entries,
            total_key_bytes,
        });
        idx
    }

    /// Return the index into `self.struct_plans` for `(shape_id, fields)`, computing whether the
    /// shape's enumerable fields match `fields` 1-to-1 so `deserialize_struct` can drive `visit_seq`.
    pub fn get_or_build_struct_plan(
        &mut self,
        vm: &Vm,
        shape_id: u32,
        fields: &'static [&'static str],
    ) -> usize {
        let fields_ptr = fields.as_ptr() as usize;
        let fields_len = fields.len();
        for (i, p) in self.struct_plans.iter().enumerate() {
            if p.shape_id == shape_id
                && p.fields_ptr == fields_ptr
                && p.fields_len == fields_len
            {
                return i;
            }
        }
        let shape_idx = self.get_or_build_shape(vm, shape_id);
        let total_key_bytes = self.shapes[shape_idx].total_key_bytes;
        let slots = {
            let entries = &self.shapes[shape_idx].entries;
            if entries.len() != fields_len {
                None
            } else {
                let mut mapped = Vec::with_capacity(fields_len);
                let mut all_matched = true;
                // Fast check for exact order first; fallback to unordered search.
                for (fi, &fname) in fields.iter().enumerate() {
                    let (a_same, slot_same) = entries[fi];
                    if vm.roots.atoms.get_str(a_same) == fname {
                        mapped.push(slot_same);
                    } else if let Some(&(_, slot)) = entries
                        .iter()
                        .find(|&&(atom, _)| vm.roots.atoms.get_str(atom) == fname)
                    {
                        mapped.push(slot);
                    } else {
                        all_matched = false;
                        break;
                    }
                }
                if all_matched { Some(mapped) } else { None }
            }
        };
        let plan_idx = self.struct_plans.len();
        self.struct_plans.push(CachedStructPlan {
            shape_id,
            fields_ptr,
            fields_len,
            slots,
            total_key_bytes,
            shape_idx,
        });
        plan_idx
    }
}
