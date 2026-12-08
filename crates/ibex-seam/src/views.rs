//! Compile-time borrow-checked, zero-copy JS -> Rust read views (`&'a Vm`).
//!
//! Because `ibex3`'s GC is stop-the-world, holding `&'a Vm` statically guarantees via Rust's
//! borrow checker that no allocation, GC movement, or JS mutation can occur while any borrowed
//! string slice, `f64` slice, byte slice, `RecordView<'a>`, or `ArrayView<'a>` is live.
//!
//! @ref LLP 0001#4-contract-and-rust-data-sharing-seam — zero-copy JS -> Rust read views

use crate::RegisteredRecordShape;
use ibex_heap::{
    ArrayBufferCell, ArrayCell, CellHeader, CellKind, ClosureCell, DoubleArrayCell, ElementsKind,
    ObjectCell, SmallValueArrayCell, TypedArrayCell,
};
use ibex_value::{HeapPtr32, SmallValue, Value};
use ibex_vm::Vm;
use ibex_vm::object::read_own_slot;
use ibex_vm::string::{heap_string_to_rust, is_all_ascii, string_parts};
use std::borrow::Cow;
use std::iter::FusedIterator;

#[inline]
fn string_cell_parts(vm: &Vm, val: Value) -> Option<(&[u8], bool)> {
    if vm.heap.is_poisoned() || !val.is_string() {
        return None;
    }
    let ptr = val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if !matches!(
        hdr.kind(),
        Some(CellKind::StringInline | CellKind::StringExternal | CellKind::StringSlice)
    ) {
        return None;
    }
    let (bytes, is_two_byte, _, _) = unsafe { string_parts(&vm.heap, ptr) };
    Some((bytes, is_two_byte))
}

/// O(1) zero-copy borrow of a 1-byte Latin-1/ASCII `StringInlineCell` or `StringExternalCell`.
/// Returns `None` if `val` is not a string or uses 2-byte UTF-16 storage.
#[inline]
pub fn as_latin1_bytes(vm: &Vm, val: Value) -> Option<&[u8]> {
    let (bytes, is_two_byte) = string_cell_parts(vm, val)?;
    if is_two_byte { None } else { Some(bytes) }
}

/// O(1) zero-copy borrow of a 1-byte `StringInlineCell` or `StringExternalCell` as `&'a str`
/// when all bytes are pure ASCII (`< 0x80`).
/// Returns `None` for non-strings, 2-byte UTF-16 strings, or Latin-1 strings containing bytes `>= 0x80`.
///
/// @ref LLP 0007.004#3-serde-seam-hot-path-optimizations-vmrs-viewsrs-serde_bridgers — inline StringInline fast path
#[inline]
pub fn as_ascii_str(vm: &Vm, val: Value) -> Option<&str> {
    if vm.heap.is_poisoned() || !val.is_string() {
        return None;
    }
    let ptr = val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    let bytes = if hdr.kind() == Some(CellKind::StringInline) {
        if (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) != 0 {
            return None;
        }
        let sc = unsafe { &*(raw as *const ibex_heap::StringInlineCell) };
        unsafe {
            core::slice::from_raw_parts(
                raw.add(core::mem::size_of::<ibex_heap::StringInlineCell>()),
                sc.byte_len as usize,
            )
        }
    } else if matches!(
        hdr.kind(),
        Some(CellKind::StringExternal | CellKind::StringSlice)
    ) {
        let (b, is_two_byte, _, _) = unsafe { string_parts(&vm.heap, ptr) };
        if is_two_byte {
            return None;
        }
        b
    } else {
        return None;
    };
    // @ref LLP 0007.005#3-direct-typed-jsdeserializer--inline-short-ascii-check-cratesibex-seam — inline short ASCII check
    let is_ascii = if bytes.len() < 32 {
        bytes.is_ascii()
    } else {
        is_all_ascii(bytes)
    };
    if is_ascii {
        // SAFETY: Every byte is < 0x80, which is strictly valid UTF-8.
        Some(unsafe { core::str::from_utf8_unchecked(bytes) })
    } else {
        None
    }
}

/// O(1) zero-copy borrow of the raw little-endian UTF-16 code-unit bytes of a 2-byte string cell.
/// Returns `None` if `val` is not a 2-byte UTF-16 string.
#[inline]
pub fn as_utf16_bytes(vm: &Vm, val: Value) -> Option<&[u8]> {
    let (bytes, is_two_byte) = string_cell_parts(vm, val)?;
    if is_two_byte { Some(bytes) } else { None }
}

/// Zero-copy `Cow::Borrowed(&'a str)` for ASCII strings, falling back to `Cow::Owned(String)`
/// only for non-ASCII Latin-1 or 2-byte UTF-16 strings. Returns `None` if `val` is not a string.
#[inline]
pub fn as_str_cow<'a>(vm: &'a Vm, val: Value) -> Option<Cow<'a, str>> {
    let (bytes, is_two_byte) = string_cell_parts(vm, val)?;
    if !is_two_byte {
        let is_ascii = if bytes.len() < 32 {
            bytes.is_ascii()
        } else {
            is_all_ascii(bytes)
        };
        if is_ascii {
            // SAFETY: Every byte is < 0x80, which is strictly valid UTF-8.
            return Some(Cow::Borrowed(unsafe {
                core::str::from_utf8_unchecked(bytes)
            }));
        }
        return Some(Cow::Owned(bytes.iter().map(|&b| b as char).collect()));
    }
    let ptr = val.as_ptr()?;
    Some(Cow::Owned(unsafe {
        heap_string_to_rust(&vm.heap, ptr)
    }))
}

/// O(1) zero-copy borrow of a `PackedDouble` JS `Array`'s contiguous `f64` elements `[0..len]`
/// directly from `DoubleArrayCell` inside `cage_base`.
///
/// Returns `None` if `val` is not a `PackedDouble` array or has holes (`array.length != da.len`).
#[inline]
pub fn as_f64_slice(vm: &Vm, val: Value) -> Option<&[f64]> {
    if vm.heap.is_poisoned() || !val.is_object() {
        return None;
    }
    let ptr = val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Array) {
        return None;
    }
    if hdr.aux() != (ElementsKind::PackedDouble as u16) {
        return None;
    }
    let arr = unsafe { &*(raw as *const ArrayCell) };
    let arr_len = arr.header.extra as usize;
    if arr.storage.is_null() {
        return (arr_len == 0).then_some(&[]);
    }
    let st_raw = vm.heap.ptr_to_raw(arr.storage);
    let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
    if da.header.kind() != Some(CellKind::DoubleArray) {
        return None;
    }
    let da_len = da.len as usize;
    let da_cap = da.header.extra as usize;
    if arr_len != da_len || arr_len > da_cap {
        return None;
    }
    if arr_len == 0 {
        return Some(&[]);
    }
    // SAFETY: `st_raw` is 8-byte aligned (cage_base is page-aligned, HeapPtr32 is 8-byte aligned),
    // `size_of::<DoubleArrayCell>() == 16`, and `arr_len <= da_cap`.
    let data = unsafe { st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64 };
    Some(unsafe { core::slice::from_raw_parts(data, arr_len) })
}

/// O(1) zero-copy borrow of a `Uint8Array` / `TypedArray` (respecting `byte_offset..byte_offset+byte_len`)
/// or `ArrayBuffer` backing byte slice.
#[inline]
pub fn as_bytes(vm: &Vm, val: Value) -> Option<&[u8]> {
    if vm.heap.is_poisoned() || !val.is_object() {
        return None;
    }
    let ptr = val.as_ptr()?;
    if ptr.is_null() {
        return None;
    }
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(raw as *const ArrayBufferCell) };
            let byte_len = ab.header.extra as usize;
            if byte_len == 0 {
                return Some(&[]);
            }
            unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, byte_len)
            }
        }
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(raw as *const TypedArrayCell) };
            let auto_len = (ta.header.flags() & ibex_heap::FLAG_TA_AUTO_LEN) != 0;
            if auto_len && ibex_vm::typed_array::is_typed_array_detached(vm, ta) {
                return None;
            }
            let byte_len = if auto_len {
                ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta)
            } else {
                ta.byte_len as usize
            };
            let start = ta.byte_offset as usize;
            if !ta.buffer.is_null() {
                let ab_raw = vm.heap.ptr_to_raw(ta.buffer);
                let ab = unsafe { &*(ab_raw as *const ArrayBufferCell) };
                let ab_len = ab.header.extra as usize;
                let end = start.checked_add(byte_len)?;
                if end > ab_len || ab.ept_handle != ta.ept_handle {
                    return None;
                }
                if byte_len == 0 {
                    return Some(&[]);
                }
                return unsafe {
                    vm.heap.ept.resolve_subslice(
                        ab.ept_handle,
                        ibex_heap::EPT_KIND_BUFFER,
                        start,
                        byte_len,
                    )
                };
            }
            if byte_len == 0 {
                return Some(&[]);
            }
            unsafe {
                vm.heap.ept.resolve_subslice(
                    ta.ept_handle,
                    ibex_heap::EPT_KIND_BUFFER,
                    start,
                    byte_len,
                )
            }
        }
        _ => None,
    }
}

/// Read-only property lookup by atom along the prototype chain (used when a JS object's
/// shape no longer matches `RegisteredRecordShape::shape_id`).
fn get_prop_by_atom_readonly(vm: &Vm, start: HeapPtr32, atom: u32) -> Value {
    let mut cur = start;
    let mut depth = 0usize;
    while !cur.is_null() && depth < 64 {
        let raw = vm.heap.ptr_to_raw(cur);
        let hdr = unsafe { *(raw as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Object) => {
                if atom == vm.wk.proto_key && depth == 0 {
                    let p = unsafe { (*(raw as *const ObjectCell)).proto };
                    return if p.is_null() {
                        Value::NULL
                    } else {
                        Value::from_object(p)
                    };
                }
                if let Some(desc) = vm.shapes.lookup(hdr.extra, atom) {
                    return read_own_slot(vm, cur, desc.slot);
                }
                cur = unsafe { (*(raw as *const ObjectCell)).proto };
            }
            Some(CellKind::Array) => {
                if atom == vm.wk.length {
                    return Value::from_f64(hdr.extra as f64);
                }
                let arr = unsafe { &*(raw as *const ArrayCell) };
                if !arr.props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(arr.props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if let Some(desc) = vm.shapes.lookup(ps, atom) {
                        return read_own_slot(vm, arr.props, desc.slot);
                    }
                }
                cur = arr.proto;
            }
            Some(CellKind::Closure) => {
                let cl = unsafe { &*(raw as *const ClosureCell) };
                if !cl.props.is_null() {
                    let ps = unsafe {
                        (*(vm.heap.ptr_to_raw(cl.props) as *const ObjectCell))
                            .header
                            .extra
                    };
                    if let Some(desc) = vm.shapes.lookup(ps, atom) {
                        return read_own_slot(vm, cl.props, desc.slot);
                    }
                }
                cur = cl.proto;
            }
            _ => break,
        }
        depth += 1;
    }
    Value::UNDEFINED
}

/// Zero-copy, borrow-checked read view over a JS record object matching (or mutated from)
/// a `RegisteredRecordShape`.
///
/// Checks `shape_id` once on construction: when matched, field access is an O(1) inline slot
/// read; if JS mutated the object's shape (e.g. added/deleted properties), reads gracefully
/// fall back to read-only atom lookup along the object's shape/prototype chain.
#[derive(Copy, Clone)]
pub struct RecordView<'a> {
    vm: &'a Vm,
    ptr: HeapPtr32,
    reg: &'a RegisteredRecordShape,
    fast_match: bool,
}

impl<'a> RecordView<'a> {
    /// Construct a `RecordView<'a>` if `val` is a JS object.
    #[inline]
    pub fn new(vm: &'a Vm, val: Value, reg: &'a RegisteredRecordShape) -> Option<Self> {
        if vm.heap.is_poisoned() || !val.is_object() {
            return None;
        }
        let ptr = val.as_ptr()?;
        if ptr.is_null() {
            return None;
        }
        Self::from_ptr(vm, ptr, reg)
    }

    #[inline]
    pub(crate) fn from_ptr(
        vm: &'a Vm,
        ptr: HeapPtr32,
        reg: &'a RegisteredRecordShape,
    ) -> Option<Self> {
        if ptr.is_null() {
            return None;
        }
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        let fast_match = hdr.kind() == Some(CellKind::Object)
            && hdr.extra == reg.shape_id
            && !vm.shapes.has_accessor(hdr.extra);
        Some(Self {
            vm,
            ptr,
            reg,
            fast_match,
        })
    }

    /// Returns `true` if the object's `shape_id` matched `reg.shape_id` (O(1) slot fast path).
    #[inline]
    pub fn is_fast_shape(&self) -> bool {
        self.fast_match
    }

    /// Number of fields declared in the record schema.
    #[inline]
    pub fn len(&self) -> usize {
        self.reg.fields.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.reg.fields.is_empty()
    }

    /// Underlying JS object `Value`.
    #[inline]
    pub fn raw_value(&self) -> Value {
        Value::from_object(self.ptr)
    }

    /// Read raw JS `Value` at `field_idx` (`Value::UNDEFINED` if `field_idx` is out of bounds).
    #[inline]
    pub fn get_value(&self, field_idx: usize) -> Value {
        let Some(&(atom, slot, _, _)) = self.reg.fields.get(field_idx) else {
            return Value::UNDEFINED;
        };
        if self.fast_match {
            read_own_slot(self.vm, self.ptr, slot)
        } else {
            get_prop_by_atom_readonly(self.vm, self.ptr, atom)
        }
    }

    /// Read a JS `number` field as `f64` with zero allocations.
    #[inline]
    pub fn get_f64(&self, field_idx: usize) -> Option<f64> {
        self.get_value(field_idx).as_f64()
    }

    /// Read a JS `boolean` field as `bool` with zero allocations.
    #[inline]
    pub fn get_bool(&self, field_idx: usize) -> Option<bool> {
        self.get_value(field_idx).as_bool()
    }

    /// Zero-copy borrow of an ASCII string field directly from the JS heap / host buffer.
    #[inline]
    pub fn get_ascii_str(&self, field_idx: usize) -> Option<&'a str> {
        as_ascii_str(self.vm, self.get_value(field_idx))
    }

    /// Zero-copy `Cow::Borrowed(&'a str)` for ASCII string fields, allocating `Cow::Owned(String)`
    /// only for non-ASCII Latin-1 or UTF-16 strings.
    #[inline]
    pub fn get_str_cow(&self, field_idx: usize) -> Option<Cow<'a, str>> {
        as_str_cow(self.vm, self.get_value(field_idx))
    }

    /// Zero-copy borrow of a `TypedArray` or `ArrayBuffer` field as `&'a [u8]`.
    #[inline]
    pub fn get_bytes(&self, field_idx: usize) -> Option<&'a [u8]> {
        as_bytes(self.vm, self.get_value(field_idx))
    }

    /// Zero-copy borrow of a `PackedDouble` `Array` field as `&'a [f64]`.
    #[inline]
    pub fn get_f64_slice(&self, field_idx: usize) -> Option<&'a [f64]> {
        as_f64_slice(self.vm, self.get_value(field_idx))
    }
}

#[derive(Copy, Clone)]
enum ArrayStorage<'a> {
    Empty,
    Doubles(&'a [f64]),
    Values(&'a [SmallValue]),
}

/// Zero-allocation, borrow-checked read view over a JS `Array` (`&'a Vm`).
#[derive(Copy, Clone)]
pub struct ArrayView<'a> {
    vm: &'a Vm,
    ptr: HeapPtr32,
    len: usize,
    storage: ArrayStorage<'a>,
}

impl<'a> ArrayView<'a> {
    /// Construct an `ArrayView<'a>` if `val` is a JS `Array`.
    #[inline]
    pub fn new(vm: &'a Vm, val: Value) -> Option<Self> {
        if vm.heap.is_poisoned() || !val.is_object() {
            return None;
        }
        let ptr = val.as_ptr()?;
        if ptr.is_null() {
            return None;
        }
        let raw = vm.heap.ptr_to_raw(ptr);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Array) {
            return None;
        }
        let arr = unsafe { &*(raw as *const ArrayCell) };
        let len = arr.header.extra as usize;
        let storage = if arr.storage.is_null() || len == 0 {
            ArrayStorage::Empty
        } else {
            let st_raw = vm.heap.ptr_to_raw(arr.storage);
            if arr.header.aux() == (ElementsKind::PackedDouble as u16) {
                let da = unsafe { &*(st_raw as *const DoubleArrayCell) };
                let avail = (da.len as usize).min(len).min(da.header.extra as usize);
                if avail == 0 {
                    ArrayStorage::Empty
                } else {
                    let data = unsafe {
                        st_raw.add(core::mem::size_of::<DoubleArrayCell>()) as *const f64
                    };
                    ArrayStorage::Doubles(unsafe { core::slice::from_raw_parts(data, avail) })
                }
            } else {
                let sva = unsafe { &*(st_raw as *const SmallValueArrayCell) };
                let avail = (sva.len as usize).min(len).min(sva.header.extra as usize);
                if avail == 0 {
                    ArrayStorage::Empty
                } else {
                    let data = unsafe {
                        st_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue
                    };
                    ArrayStorage::Values(unsafe { core::slice::from_raw_parts(data, avail) })
                }
            }
        };
        Some(Self {
            vm,
            ptr,
            len,
            storage,
        })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Number of physically backed dense elements in the array storage (`<= len()`).
    /// When `backing_len() < len()`, the array is sparse / unbacked beyond `backing_len()`.
    #[inline]
    pub fn backing_len(&self) -> usize {
        match self.storage {
            ArrayStorage::Empty => 0,
            ArrayStorage::Doubles(ds) => ds.len(),
            ArrayStorage::Values(svs) => svs.len(),
        }
    }

    /// Read element at `idx`, returning `None` if `idx >= self.len()`.
    #[inline]
    pub fn get(&self, idx: usize) -> Option<Value> {
        if idx >= self.len {
            return None;
        }
        Some(self.get_unchecked_len(idx))
    }

    #[inline]
    fn get_unchecked_len(&self, idx: usize) -> Value {
        match self.storage {
            ArrayStorage::Empty => Value::UNDEFINED,
            ArrayStorage::Doubles(ds) => ds
                .get(idx)
                .map_or(Value::UNDEFINED, |&d| Value::from_f64(d)),
            ArrayStorage::Values(svs) => match svs.get(idx).copied() {
                Some(sv) if sv != SmallValue::EMPTY => self.vm.unpack_small_value(sv),
                _ => Value::UNDEFINED,
            },
        }
    }

    /// Borrow element `idx` as a `RecordView<'a>`.
    #[inline]
    pub fn get_record(&self, idx: usize, reg: &'a RegisteredRecordShape) -> Option<RecordView<'a>> {
        if idx >= self.len {
            return None;
        }
        if let ArrayStorage::Values(svs) = self.storage {
            let sv = *svs.get(idx)?;
            if sv.tag() == ibex_value::STAG_OBJECT
                && let Some(ptr) = sv.as_ptr()
            {
                return RecordView::from_ptr(self.vm, ptr, reg);
            }
            return None;
        }
        RecordView::new(self.vm, self.get_unchecked_len(idx), reg)
    }

    /// Zero-copy `&'a [f64]` if this array is a dense `PackedDouble` array.
    #[inline]
    pub fn as_f64_slice(&self) -> Option<&'a [f64]> {
        as_f64_slice(self.vm, Value::from_object(self.ptr))
    }

    /// Zero-allocation iterator yielding `Value`s across `0..self.len()`.
    #[inline]
    pub fn iter(&self) -> ArrayViewIter<'a> {
        ArrayViewIter {
            view: *self,
            front: 0,
            back: self.len,
        }
    }

    /// Zero-allocation iterator yielding `Option<RecordView<'a>>` across `0..self.len()`.
    #[inline]
    pub fn iter_records(&self, reg: &'a RegisteredRecordShape) -> RecordArrayIter<'a> {
        RecordArrayIter {
            view: *self,
            reg,
            front: 0,
            back: self.len,
        }
    }
}

impl<'a> IntoIterator for ArrayView<'a> {
    type Item = Value;
    type IntoIter = ArrayViewIter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Zero-allocation iterator over `ArrayView<'a>` elements as `Value`.
#[derive(Copy, Clone)]
pub struct ArrayViewIter<'a> {
    view: ArrayView<'a>,
    front: usize,
    back: usize,
}

impl<'a> Iterator for ArrayViewIter<'a> {
    type Item = Value;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        let idx = self.front;
        self.front += 1;
        Some(self.view.get_unchecked_len(idx))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back - self.front;
        (rem, Some(rem))
    }
}

impl DoubleEndedIterator for ArrayViewIter<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        Some(self.view.get_unchecked_len(self.back))
    }
}

impl ExactSizeIterator for ArrayViewIter<'_> {}
impl FusedIterator for ArrayViewIter<'_> {}

/// Zero-allocation iterator over `ArrayView<'a>` elements as `Option<RecordView<'a>>`.
#[derive(Copy, Clone)]
pub struct RecordArrayIter<'a> {
    view: ArrayView<'a>,
    reg: &'a RegisteredRecordShape,
    front: usize,
    back: usize,
}

impl<'a> Iterator for RecordArrayIter<'a> {
    type Item = Option<RecordView<'a>>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        let idx = self.front;
        self.front += 1;
        Some(self.view.get_record(idx, self.reg))
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back - self.front;
        (rem, Some(rem))
    }
}

impl DoubleEndedIterator for RecordArrayIter<'_> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        Some(self.view.get_record(self.back, self.reg))
    }
}

impl ExactSizeIterator for RecordArrayIter<'_> {}
impl FusedIterator for RecordArrayIter<'_> {}
