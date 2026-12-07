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

/// Stack-backed cycle-detection set for `from_js` (`<= 8` live ancestor objects allocate zero heap).
///
/// @ref LLP 0007.006#3-zero-alloc-single-struct-serde--inline-jsstructseqde-cratesibex-seam — stack-backed SeenSet
#[derive(Default)]
pub(crate) struct SeenSet {
    inline: [u32; 8],
    len: usize,
    overflow: Vec<u32>,
}

impl SeenSet {
    #[inline(always)]
    pub fn contains(&self, raw: &u32) -> bool {
        let r = *raw;
        let n = self.len.min(8);
        for i in 0..n {
            if self.inline[i] == r {
                return true;
            }
        }
        if self.len > 8 {
            return self.overflow.contains(raw);
        }
        false
    }

    #[inline(always)]
    pub fn push(&mut self, raw: u32) {
        if self.len < 8 {
            self.inline[self.len] = raw;
        } else {
            self.overflow.push(raw);
        }
        self.len += 1;
    }

    #[inline(always)]
    pub fn pop(&mut self) {
        debug_assert!(self.len > 0);
        self.len -= 1;
        if self.len >= 8 {
            self.overflow.pop();
        }
    }
}

/// Zero-allocation direct slot plan matcher for a non-dictionary `shape_id` against `fields`
/// (`fields.len() <= 16`). Returns `(inline_slot_plan, total_key_bytes)` on exact 1-to-1 match.
///
/// @ref LLP 0007.006#3-zero-alloc-single-struct-serde--inline-jsstructseqde-cratesibex-seam — zero-alloc single-struct shape walk
#[inline]
pub(crate) fn try_match_inline_struct_plan(
    vm: &Vm,
    shape_id: u32,
    fields: &'static [&'static str],
) -> Option<([u8; 16], usize)> {
    let n = fields.len();
    if n == 0 || n > 16 || vm.shapes.is_dict(shape_id) {
        return None;
    }
    if (vm.shapes.get(shape_id).prop_count as usize) != n {
        return None;
    }
    let mut slots = [0u8; 16];
    let mut matched_mask: u16 = 0;
    let mut total_key_bytes = 0usize;
    let mut cur = shape_id;
    let mut rev_idx = n;
    while cur > 1 {
        let sh = vm.shapes.get(cur);
        if sh.key != u32::MAX {
            if rev_idx == 0
                || sh.slot > u8::MAX as u32
                || (sh.attrs & PROP_ENUMERABLE) == 0
                || (sh.attrs & PROP_ACCESSOR) != 0
                || (sh.key as usize) >= vm.roots.atoms.cells.len()
            {
                return None;
            }
            rev_idx -= 1;
            let name = vm.roots.atoms.get_str(sh.key);
            if ibex_vm::collections::is_hidden_prop_key(name) {
                return None;
            }
            total_key_bytes = total_key_bytes.saturating_add(name.len());
            let fi = if fields[rev_idx] == name {
                rev_idx
            } else {
                fields.iter().position(|&f| f == name)?
            };
            let bit = 1u16 << fi;
            if (matched_mask & bit) != 0 {
                return None;
            }
            matched_mask |= bit;
            slots[fi] = sh.slot as u8;
        }
        cur = sh.parent;
    }
    let full_mask = if n == 16 { u16::MAX } else { (1u16 << n) - 1 };
    if rev_idx == 0 && matched_mask == full_mask {
        Some((slots, total_key_bytes))
    } else {
        None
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
pub(crate) fn alloc_empty_root_object(
    vm: &mut Vm,
    inline_cap: u16,
) -> Result<HeapPtr32, &'static str> {
    let sz = object_size(inline_cap);
    let obj_ptr = if !vm.heap.gc_stress && !vm.heap.is_poisoned() {
        if let Some(next) = vm.state.nursery_ptr.checked_add(sz as u32)
            && next <= vm.state.nursery_end
        {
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

/// Single-pass SWAR ASCII check + nursery bump-allocation for `JsSerializer::serialize_str`.
///
/// @ref LLP 0007.008#3-single-pass-nursery-ascii-string-alloc--inline-write_inline_slot_rooted-cratesibex-seam — single-pass ASCII nursery string copy
#[inline(always)]
pub(crate) fn alloc_str_nursery_fast(vm: &mut Vm, v: &str) -> Result<Value, SerdeSeamError> {
    let bytes = v.as_bytes();
    let len = bytes.len();
    if len == 0 && !vm.state.empty_str.is_null() {
        return Ok(Value::from_string(vm.state.empty_str));
    }
    if !vm.heap.gc_stress && !vm.heap.is_poisoned() && len <= 1024 {
        let sz = ibex_heap::string_inline_size(len) as u32;
        let off = vm.state.nursery_ptr;
        if let Some(next) = off.checked_add(sz)
            && next <= vm.state.nursery_end
        {
            unsafe {
                let raw = vm.state.cage_base.add(off as usize);
                let dst = raw.add(core::mem::size_of::<ibex_heap::StringInlineCell>());
                let mut hi = 0u8;
                let mut i = 0usize;
                while i + 8 <= len {
                    let w = core::ptr::read_unaligned(bytes.as_ptr().add(i) as *const u64);
                    core::ptr::write_unaligned(dst.add(i) as *mut u64, w);
                    if (w & 0x8080_8080_8080_8080) != 0 {
                        hi = 0x80;
                        break;
                    }
                    i += 8;
                }
                if hi == 0 {
                    while i < len {
                        let b = *bytes.get_unchecked(i);
                        *dst.add(i) = b;
                        hi |= b;
                        i += 1;
                    }
                }
                if (hi & 0x80) == 0 {
                    let cell = raw as *mut ibex_heap::StringInlineCell;
                    (*cell).header = CellHeader::new(CellKind::StringInline, 0, 0, len as u32);
                    (*cell).hash = 0;
                    (*cell).byte_len = len as u32;
                    vm.state.nursery_ptr = next;
                    vm.heap.nursery_ptr = next;
                    return Ok(Value::from_string(HeapPtr32::new(off)));
                }
            }
            let ptr = vm
                .alloc_str(v)
                .map_err(|_| SerdeSeamError("out of memory".into()))?;
            return Ok(Value::from_string(ptr));
        }
    }
    let ptr = if v.is_ascii() {
        vm.alloc_ascii_fast(bytes)
    } else {
        vm.alloc_str(v)
    }
    .map_err(|_| SerdeSeamError("out of memory".into()))?;
    Ok(Value::from_string(ptr))
}

/// Pack a `Value` into a `SmallValue` without heap allocation when possible.
#[inline(always)]
pub(crate) fn pack_sv_inline(val: Value) -> Option<SmallValue> {
    if val.is_string() {
        Some(SmallValue::from_string(val.as_ptr().unwrap()))
    } else if val.is_object() {
        Some(SmallValue::from_object(val.as_ptr().unwrap()))
    } else if val.is_null() {
        Some(SmallValue::NULL)
    } else if val.is_undefined() {
        Some(SmallValue::UNDEFINED)
    } else if let Some(b) = val.as_bool() {
        Some(if b {
            SmallValue::TRUE
        } else {
            SmallValue::FALSE
        })
    } else if let Some(n) = val.as_f64()
        && val.raw() != 0x8000_0000_0000_0000
        && let Some(smi) = SmallValue::from_smi(n as i32)
        && ((n as i32) as f64) == n
    {
        Some(smi)
    } else {
        None
    }
}

/// Unpack a 32-bit `SmallValue` into a canonical NaN-boxed 64-bit `Value` inline.
///
/// @ref LLP 0007.009#1-direct-slice-serde--inline-unpack_sv_fast-cratesibex-seam — inline SmallValue unpack
#[inline(always)]
pub(crate) fn unpack_sv_fast(cage_base: *const u8, sv: SmallValue) -> Value {
    match sv.unpack_inline() {
        Ok(v) => v,
        Err(ptr) => unsafe {
            let cell = &*(cage_base.add(ptr.raw() as usize) as *const ibex_heap::BoxedDoubleCell);
            let bits = cell.value.to_bits();
            Value(if bits >= ibex_value::FIRST_TAG_BITS {
                ibex_value::CANONICAL_NAN_BITS
            } else {
                bits
            })
        },
    }
}

/// Fast inline push into a pre-sized `PACKED_SMALL_VALUE` `ArrayCell` (falls back to `push_plain_array`
/// on grow/transition/double-boxing).
///
/// @ref LLP 0007.009#1-direct-slice-serde--inline-unpack_sv_fast-cratesibex-seam — inline array push for serde seq
#[inline(always)]
pub(crate) fn push_plain_array_fast(
    vm: &mut Vm,
    arr: Value,
    val: Value,
) -> Result<(), SerdeSeamError> {
    if !vm.heap.is_poisoned()
        && let Some(arr_ptr) = arr.as_ptr().filter(|_| arr.is_object())
        && let Some(sv) = pack_sv_inline(val)
    {
        unsafe {
            let arr_raw =
                vm.state.cage_base.add(arr_ptr.raw() as usize) as *mut ibex_heap::ArrayCell;
            let hdr = (*arr_raw).header;
            if hdr.kind() == Some(CellKind::Array)
                && hdr.aux() == ibex_heap::ElementsKind::PackedValues as u16
                && !(*arr_raw).storage.is_null()
            {
                let st_ptr = (*arr_raw).storage;
                let st_raw = vm.state.cage_base.add(st_ptr.raw() as usize);
                let st = st_raw as *mut ibex_heap::SmallValueArrayCell;
                let len = hdr.extra;
                let cap = (*st).header.extra;
                if len < cap && (*st).len == len {
                    let slot_ptr = st_raw
                        .add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                        as *mut SmallValue;
                    *slot_ptr.add(len as usize) = sv;
                    (*st).len = len + 1;
                    (*arr_raw).header.extra = len + 1;
                    if !vm.heap.is_nursery(st_ptr) {
                        vm.heap.write_barrier_sv(st_ptr, sv);
                    }
                    return Ok(());
                }
            }
        }
    }
    crate::direct::push_plain_array(vm, arr, val).map_err(|e| SerdeSeamError(e.to_string()))
}

/// Borrowed backing slice for dense `ArrayCell` deserialization in `JsSeqDe`.
///
/// @ref LLP 0007.009#1-direct-slice-serde--inline-unpack_sv_fast-cratesibex-seam — direct ArrayCell slice iteration
pub(crate) enum ArrayStorageSlice<'de> {
    Sv(&'de [SmallValue]),
    Doubles(&'de [f64]),
    Fallback,
}

impl<'de> ArrayStorageSlice<'de> {
    #[inline]
    pub fn borrow(vm: &'de Vm, ptr: HeapPtr32, len: usize) -> Self {
        unsafe {
            let arr = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell);
            if arr.storage.is_null() {
                return Self::Fallback;
            }
            let st_raw = vm.heap.ptr_to_raw(arr.storage);
            match arr.header.aux() {
                k if k == ibex_heap::ElementsKind::PackedValues as u16 => {
                    let st = &*(st_raw as *const ibex_heap::SmallValueArrayCell);
                    if st.header.kind() == Some(CellKind::SmallValueArray)
                        && (st.len as usize) >= len
                        && (st.header.extra as usize) >= len
                    {
                        let base = st_raw
                            .add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                            as *const SmallValue;
                        return Self::Sv(core::slice::from_raw_parts(base, len));
                    }
                }
                k if k == ibex_heap::ElementsKind::PackedDouble as u16 => {
                    let st = &*(st_raw as *const ibex_heap::DoubleArrayCell);
                    if st.header.kind() == Some(CellKind::DoubleArray)
                        && (st.len as usize) >= len
                        && (st.header.extra as usize) >= len
                    {
                        let base = st_raw.add(core::mem::size_of::<ibex_heap::DoubleArrayCell>())
                            as *const f64;
                        return Self::Doubles(core::slice::from_raw_parts(base, len));
                    }
                }
                _ => {}
            }
        }
        Self::Fallback
    }

    #[inline(always)]
    pub fn get(&self, vm: &'de Vm, ptr: HeapPtr32, idx: usize) -> Value {
        match self {
            Self::Sv(slice) => {
                let sv = slice[idx];
                if sv == SmallValue::EMPTY {
                    ibex_vm::array::array_get(vm, ptr, idx)
                } else {
                    unpack_sv_fast(vm.state.cage_base, sv)
                }
            }
            Self::Doubles(slice) => Value::from_f64(slice[idx]),
            Self::Fallback => ibex_vm::array::array_get(vm, ptr, idx),
        }
    }
}

/// Fast zero-copy ASCII borrow for a string `Value` when the caller already verified
/// `!vm.heap.is_poisoned()` and `val.is_string()`.
///
/// @ref LLP 0007.009#1-direct-slice-serde--inline-unpack_sv_fast-cratesibex-seam — poison-checked inline ASCII borrow
#[inline(always)]
pub(crate) fn as_ascii_str_trusted(vm: &Vm, val: Value) -> Option<&str> {
    let ptr = val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    let raw = unsafe { vm.state.cage_base.add(ptr.raw() as usize) };
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() == Some(CellKind::StringInline) {
        if (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) != 0 {
            return None;
        }
        let byte_len = unsafe { (*(raw as *const ibex_heap::StringInlineCell)).byte_len as usize };
        let bytes = unsafe {
            core::slice::from_raw_parts(
                raw.add(core::mem::size_of::<ibex_heap::StringInlineCell>()),
                byte_len,
            )
        };
        if bytes.is_ascii() {
            return Some(unsafe { core::str::from_utf8_unchecked(bytes) });
        }
        return None;
    }
    crate::views::as_ascii_str(vm, val)
}

/// Pack `val` into a `SmallValue` (inline fast-pack for non-double values; falls back to
/// `vm.pack_small_value` + root reload for boxed doubles), write it into inline slot `slot_idx`,
/// and fire the generational barrier only when `obj_ptr` is outside the nursery.
///
/// @ref LLP 0007.008#3-single-pass-nursery-ascii-string-alloc--inline-write_inline_slot_rooted-cratesibex-seam — inline fast-pack & nursery barrier skip
#[inline(always)]
pub(crate) fn write_inline_slot_rooted(
    vm: &mut Vm,
    root_idx: usize,
    slot_idx: usize,
    val: Value,
) -> Result<(), &'static str> {
    let sv = match pack_sv_inline(val) {
        Some(sv) => sv,
        None => vm.pack_small_value(val).map_err(|_| "out of memory")?,
    };
    let obj_ptr = vm
        .root_at(root_idx)
        .as_ptr()
        .expect("rooted serde struct must be an object");
    unsafe {
        let raw = vm.heap.ptr_to_raw(obj_ptr);
        debug_assert!(slot_idx < (*(raw as *const ObjectCell)).header.aux() as usize);
        *(raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue).add(slot_idx) = sv;
    }
    if !vm.heap.is_nursery(obj_ptr) {
        vm.heap.write_barrier_sv(obj_ptr, sv);
    }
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
pub(crate) fn transition_prefix_in_place(vm: &mut Vm, root_idx: usize, key_atoms_prefix: &[u32]) {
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
    pub inline_slots: Option<[u8; 16]>,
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
            if p.shape_id == shape_id && p.fields_ptr == fields_ptr && p.fields_len == fields_len {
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
        let inline_slots = slots.as_ref().and_then(|s| {
            if s.len() <= 16 && s.iter().all(|&sl| sl <= u8::MAX as u32) {
                let mut arr = [0u8; 16];
                for (dst, &src) in arr.iter_mut().zip(s.iter()) {
                    *dst = src as u8;
                }
                Some(arr)
            } else {
                None
            }
        });
        let plan_idx = self.struct_plans.len();
        self.struct_plans.push(CachedStructPlan {
            shape_id,
            fields_ptr,
            fields_len,
            inline_slots,
            slots,
            total_key_bytes,
            shape_idx,
        });
        plan_idx
    }
}

/// Exact IEEE-754 `f64` value of `2^63` (exclusive upper bound for `i64` in `f64`).
pub(crate) const TWO_POW_63_F64: f64 = 9_223_372_036_854_775_808.0;
/// Exact IEEE-754 `f64` value of `2^64` (exclusive upper bound for `u64` in `f64`).
pub(crate) const TWO_POW_64_F64: f64 = 18_446_744_073_709_551_616.0;

/// Convert `i64` to a JS Number only when IEEE-754 `f64` represents it losslessly.
#[inline(always)]
pub(crate) fn i64_to_exact_js_number(v: i64) -> Result<Value, SerdeSeamError> {
    let f = v as f64;
    if f < TWO_POW_63_F64 && (f as i64) == v {
        Ok(Value::from_f64(f))
    } else {
        Err(SerdeSeamError(format!(
            "i64 value {v} cannot be represented losslessly as a JS Number"
        )))
    }
}

/// Convert `u64` to a JS Number only when IEEE-754 `f64` represents it losslessly.
#[inline(always)]
pub(crate) fn u64_to_exact_js_number(v: u64) -> Result<Value, SerdeSeamError> {
    let f = v as f64;
    if f < TWO_POW_64_F64 && (f as u64) == v {
        Ok(Value::from_f64(f))
    } else {
        Err(SerdeSeamError(format!(
            "u64 value {v} cannot be represented losslessly as a JS Number"
        )))
    }
}
