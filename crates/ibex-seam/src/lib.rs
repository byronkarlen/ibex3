//! Zero-copy Contract / Rust data-sharing seam (`ibex-seam`):
//! - Pre-built Contract `Shape`s (`ShapeId` + slot indices registered once per realm)
//! - `HostArena` zero-copy ASCII nursery strings and zero-copy borrowed Contract strings
//!   (`intern_borrowed_ascii`) with automatic copy-on-promotion
//! - Streaming pre-shaped `RowWriter` / `push_record_with` / `push_rows_array_with`
//! - Compile-time borrow-checked zero-copy JS -> Rust views (`views` module)
//! - Eager pre-shaped flat record rows & lazy `RowCursor`
//!
//! @ref LLP 0001#4-contract-and-rust-data-sharing-seam — Contract data-sharing seam

pub mod direct;
pub mod embed;
pub mod ffi;
pub mod frame_buffer;
pub mod handle;
#[cfg(feature = "serde")]
pub mod serde_bridge;
#[cfg(feature = "serde")]
mod serde_fast;
pub mod slab;
pub mod slab_publish;
pub mod views;
pub use embed::{EmbedError, IbexField, IbexHost, IbexRecord};
pub use direct::{
    BufferOwnership, DetachedBufferScope, DynamicValue, alloc_array_buffer_from_bytes,
    alloc_uint8_array_from_bytes, get_plain_prop, new_plain_array, new_plain_object,
    plain_object_entries, push_plain_array, read_dynamic_value, read_uint8_bytes, set_plain_prop,
    with_detached_buffers, write_dynamic_value,
};
pub use ffi::{
    IbexPublishedFrame, IbexRowMeta, IbexSharedBytes, IbexSlabHeader, IbexTypedSlab,
    into_ffi_bytes, into_ffi_frame, into_ffi_slab,
};
pub use frame_buffer::{FrameBufferPool, FrameWriter, PublishedFrame, RingSlab};
pub use handle::{
    HandleError, HandleTable, OpaqueHandleBrand, OpaqueHandleId, mint_opaque_handle_js,
    read_opaque_handle_js,
};
pub use slab::{
    DEFAULT_DECODE_BUDGET_BYTES, JS_MAX_SAFE_INT, JS_MIN_SAFE_INT, PublishOutcome,
    RegisteredSlabShape, RowIdentityMode, RowMeta, SLAB_DIR_ENTRY_BYTES, SLAB_FLAG_ASCII_ONLY,
    SLAB_FLAG_HAS_NULL_MASK, SLAB_FLAG_STRING_OFFSETS_UTF16_CU, SLAB_HEADER_BYTES, SLAB_MAGIC,
    SLAB_VERSION, SharedBytes, SlabError, SlabFieldKind, SlabFieldSpec, SlabRowView,
    StringOffsetMode, TypedSlab, TypedSlabBuilder, TypedSlabSchema,
};
pub use slab_publish::SlabPublishCache;
pub use views::{
    ArrayView, ArrayViewIter, RecordArrayIter, RecordView, as_ascii_str, as_bytes, as_f64_slice,
    as_latin1_bytes, as_str_cow, as_utf16_bytes,
};

use ibex_heap::{
    BoxedDoubleCell, CellHeader, CellKind, ElementsKind, FLAG_HOST_ARENA, ObjectCell, OutOfMemory,
    StringExternalCell, object_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};
use ibex_vm::Vm;
use ibex_vm::object::{
    alloc_array, array_get, array_len, array_push, get_prop_result, object_inline_slots_mut,
    read_own_slot,
};
use ibex_vm::shape::PROP_DEFAULT;
use ibex_vm::string::heap_string_to_rust;
pub use ibex_vm::{Handle, HandleSlice, HostPromise, HostRoot, RootScope, RunOutcome};

/// Contract schema mirrored from Exact3 (`exact_plan::Shape`).
#[derive(Clone, Debug, PartialEq)]
pub enum ContractShape {
    Number,
    Bool,
    String,
    Unit,
    Option(Box<ContractShape>),
    List(Box<ContractShape>),
    Record(Vec<(String, ContractShape)>),
}

/// Typed Rust Contract value crossing the host <-> JS boundary without JSON.
#[derive(Clone, Debug, PartialEq)]
pub enum ContractValue {
    Number(f64),
    Bool(bool),
    String(String),
    Unit,
    Option(Option<Box<ContractValue>>),
    List(Vec<ContractValue>),
    /// Field values in the exact field order declared by `ContractShape::Record`.
    Record(Vec<ContractValue>),
}

/// Pre-compiled record shape registered in a realm for O(1) pre-shaped row materialization
/// and slot-indexed JS -> Rust extraction.
#[derive(Clone, Debug)]
pub struct RegisteredRecordShape {
    pub shape_id: u32,
    pub inline_cap: u16,
    pub fields: Vec<(u32, u32, String, ContractShape)>, // (atom, slot, name, field_shape)
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum SeamError {
    OutOfMemory,
    TypeMismatch {
        path: String,
        expected: &'static str,
    },
    JsException(String),
}

impl core::fmt::Display for SeamError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::OutOfMemory => write!(f, "seam: out of memory"),
            Self::TypeMismatch { path, expected } => {
                write!(f, "seam type mismatch at {path}: expected {expected}")
            }
            Self::JsException(msg) => write!(f, "seam: JS exception during [[Get]]: {msg}"),
        }
    }
}

impl std::error::Error for SeamError {}

impl From<OutOfMemory> for SeamError {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

pub(crate) fn try_register_record_shape(
    vm: &mut Vm,
    fields: &[(String, ContractShape)],
    path: &str,
) -> Result<RegisteredRecordShape, SeamError> {
    let mut shape_id = vm.shapes.root_shape_id();
    let mut compiled = Vec::with_capacity(fields.len());
    for (name, fshape) in fields {
        let atom = vm.try_intern_atom(name)?;
        let Some((next_shape, slot)) = vm.shapes.transition_add(shape_id, atom, PROP_DEFAULT)
        else {
            return Err(SeamError::TypeMismatch {
                path: path.to_owned(),
                expected: "record within shape threshold",
            });
        };
        shape_id = next_shape;
        compiled.push((atom, slot, name.clone(), fshape.clone()));
    }
    let inline_cap = (fields.len() as u16).max(4);
    Ok(RegisteredRecordShape {
        shape_id,
        inline_cap,
        fields: compiled,
    })
}

/// Register a `ContractShape::Record` once on a `Vm`, pre-building its hidden class (`ShapeId`).
pub fn register_record_shape(
    vm: &mut Vm,
    fields: &[(String, ContractShape)],
) -> RegisteredRecordShape {
    try_register_record_shape(vm, fields, "row").expect("record fields fit within shape threshold")
}

#[inline(always)]
fn alloc_nursery_fast(vm: &mut Vm, size: usize) -> Result<HeapPtr32, SeamError> {
    if !vm.heap.gc_stress
        && !vm.heap.is_poisoned()
        && let Ok(sz) = u32::try_from(ibex_heap::align8(size))
        && let Some(next) = vm.state.nursery_ptr.checked_add(sz)
        && next <= vm.state.nursery_end
    {
        let off = vm.state.nursery_ptr;
        vm.state.nursery_ptr = next;
        vm.heap.nursery_ptr = next;
        if cfg!(debug_assertions) {
            unsafe {
                *(vm.state.cage_base.add(off as usize) as *mut u64) = 0;
            }
        }
        return Ok(HeapPtr32::new(off));
    }
    Ok(vm.alloc_gc(size)?)
}

/// Vectorized ASCII validation directly inside `ibex-seam` (SSE2/AVX2 on x86_64,
/// NEON on aarch64, portable SWAR fallback) so Contract -> JS string checks stay inlined.
#[inline]
pub fn is_ascii_simd(bytes: &[u8]) -> bool {
    let len = bytes.len();
    #[cfg(target_arch = "x86_64")]
    {
        if len >= 32 && std::arch::is_x86_feature_detected!("avx2") {
            return unsafe { is_ascii_avx2(bytes) };
        }
        if len >= 16 {
            return unsafe { is_ascii_sse2(bytes) };
        }
    }
    #[cfg(target_arch = "aarch64")]
    {
        if len >= 16 {
            return unsafe { is_ascii_neon(bytes) };
        }
    }
    is_ascii_swar(bytes)
}

#[inline]
fn is_ascii_swar(bytes: &[u8]) -> bool {
    let len = bytes.len();
    if len >= 8 {
        let mut i = 0;
        while i + 8 <= len {
            let w = u64::from_ne_bytes(bytes[i..i + 8].try_into().unwrap());
            if (w & 0x8080_8080_8080_8080) != 0 {
                return false;
            }
            i += 8;
        }
        if i < len {
            let w = u64::from_ne_bytes(bytes[len - 8..len].try_into().unwrap());
            if (w & 0x8080_8080_8080_8080) != 0 {
                return false;
            }
        }
        return true;
    }
    if len >= 4 {
        let a = u32::from_ne_bytes(bytes[0..4].try_into().unwrap());
        let b = u32::from_ne_bytes(bytes[len - 4..len].try_into().unwrap());
        return ((a | b) & 0x8080_8080) == 0;
    }
    for &b in bytes {
        if (b & 0x80) != 0 {
            return false;
        }
    }
    true
}

#[cfg(target_arch = "x86_64")]
#[inline]
unsafe fn is_ascii_sse2(bytes: &[u8]) -> bool {
    use core::arch::x86_64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    unsafe {
        let mut i = 0;
        while i + 16 <= len {
            let v = _mm_loadu_si128(ptr.add(i) as *const __m128i);
            if _mm_movemask_epi8(v) != 0 {
                return false;
            }
            i += 16;
        }
        if i < len {
            let v = _mm_loadu_si128(ptr.add(len - 16) as *const __m128i);
            if _mm_movemask_epi8(v) != 0 {
                return false;
            }
        }
        true
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn is_ascii_avx2(bytes: &[u8]) -> bool {
    use core::arch::x86_64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    unsafe {
        let mut i = 0;
        while i + 32 <= len {
            let v = _mm256_loadu_si256(ptr.add(i) as *const __m256i);
            if _mm256_movemask_epi8(v) != 0 {
                return false;
            }
            i += 32;
        }
        if i < len {
            let v = _mm256_loadu_si256(ptr.add(len - 32) as *const __m256i);
            if _mm256_movemask_epi8(v) != 0 {
                return false;
            }
        }
        true
    }
}

#[cfg(target_arch = "aarch64")]
#[inline]
unsafe fn is_ascii_neon(bytes: &[u8]) -> bool {
    use core::arch::aarch64::*;
    let len = bytes.len();
    let ptr = bytes.as_ptr();
    unsafe {
        let mut acc = vdupq_n_u8(0);
        let mut i = 0;
        while i + 64 <= len {
            let v0 = vld1q_u8(ptr.add(i));
            let v1 = vld1q_u8(ptr.add(i + 16));
            let v2 = vld1q_u8(ptr.add(i + 32));
            let v3 = vld1q_u8(ptr.add(i + 48));
            let or01 = vorrq_u8(v0, v1);
            let or23 = vorrq_u8(v2, v3);
            if (vmaxvq_u8(vorrq_u8(or01, or23)) & 0x80) != 0 {
                return false;
            }
            i += 64;
        }
        while i + 16 <= len {
            acc = vorrq_u8(acc, vld1q_u8(ptr.add(i)));
            i += 16;
        }
        if i < len {
            acc = vorrq_u8(acc, vld1q_u8(ptr.add(len - 16)));
        }
        (vmaxvq_u8(acc) & 0x80) == 0
    }
}

/// Wrap a Rust string into the VM using the turn's `HostArena` zero-copy fast path for ASCII strings.
/// Non-ASCII strings transcode cleanly into 2-byte UTF-16 GC strings.
pub fn intern_host_string(vm: &mut Vm, s: &str) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    if is_ascii_simd(s.as_bytes()) {
        let bytes = s.as_bytes();
        let len = bytes.len();
        let cell_ptr = alloc_nursery_fast(vm, core::mem::size_of::<StringExternalCell>())?;
        unsafe {
            let cell = vm.heap.ptr_to_raw(cell_ptr) as *mut StringExternalCell;
            (*cell).header = CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, 0);
            (*cell).hash = 0;
            (*cell).ext_id = 0;
            (*cell).ept_handle = 0;
            (*cell).ept_pad = 0;
            (*cell).byte_len = 0;
            (*cell).pad = 0;
        }
        let (ept_handle, byte_len) = vm.heap.host_arena_push_slice(bytes)?;
        let (arena_ptr, arena_len) = vm.heap.ept.arena_raw_parts();
        vm.state.arena_ept_entries = arena_ptr;
        vm.state.arena_ept_len = arena_len;
        unsafe {
            let cell = vm.heap.ptr_to_raw(cell_ptr) as *mut StringExternalCell;
            (*cell).header =
                CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, len as u32);
            (*cell).ept_handle = ept_handle;
            (*cell).byte_len = byte_len as u32;
        }
        Ok(Value::from_string(cell_ptr))
    } else {
        let ptr = vm.alloc_str(s)?;
        Ok(Value::from_string(ptr))
    }
}

/// Wrap a caller-owned byte slice into a JS string without copying into `HostArena`.
///
/// For pure ASCII (`is_all_ascii(bytes)`), allocates ONLY a `StringExternalCell` in the nursery
/// tagged with `FLAG_HOST_ARENA` pointing directly at `bytes.as_ptr()` (zero `HostArena::push_slice`
/// memcpy!). For non-ASCII UTF-8 bytes, falls back safely to `vm.alloc_str(...)`.
///
/// Because the cell is tagged with `FLAG_HOST_ARENA`, any string that *survives* the next minor
/// or major GC (including [`end_seam_turn`] / `vm.heap.end_host_arena`) is automatically
/// copy-on-promoted into old-gen GC storage (`StringInlineCell` for `<= 16 KiB` or an owned
/// external payload for `> 16 KiB`), after which `bytes` may be safely dropped.
///
/// # Safety
/// - The caller MUST guarantee that `bytes` remains valid, pinned at the same memory address,
///   and immutable until the next minor/major GC completes or [`end_seam_turn`] (which calls
///   `vm.heap.end_host_arena`) returns.
/// - Dropping or mutating `bytes` before all nursery `FLAG_HOST_ARENA` cells pointing into it
///   have been evacuated or collected is undefined behavior.
#[inline]
pub unsafe fn intern_borrowed_ascii(vm: &mut Vm, bytes: &[u8]) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    if is_ascii_simd(bytes) {
        let len = bytes.len();
        if len > u32::MAX as usize {
            return Err(SeamError::OutOfMemory);
        }
        // Allocate nursery cell BEFORE registering borrowed EPT entry so a GC inside
        // `alloc_nursery_fast` (under IBEX_GC_STRESS=1) cannot invalidate our fresh handle.
        let cell_ptr = alloc_nursery_fast(vm, core::mem::size_of::<StringExternalCell>())?;
        let ept_handle = unsafe { vm.heap.register_borrowed_arena_string(bytes) };
        let (arena_ptr, arena_len) = vm.heap.ept.arena_raw_parts();
        vm.state.arena_ept_entries = arena_ptr;
        vm.state.arena_ept_len = arena_len;
        unsafe {
            let cell = vm.heap.ptr_to_raw(cell_ptr) as *mut StringExternalCell;
            (*cell).header =
                CellHeader::new(CellKind::StringExternal, FLAG_HOST_ARENA, 0, len as u32);
            (*cell).hash = 0;
            (*cell).ext_id = 0;
            (*cell).ept_handle = ept_handle;
            (*cell).ept_pad = 0;
            (*cell).byte_len = len as u32;
            (*cell).pad = 0;
        }
        Ok(Value::from_string(cell_ptr))
    } else {
        let ptr = match core::str::from_utf8(bytes) {
            Ok(s) => vm.alloc_str(s)?,
            Err(_) => {
                let lossy = String::from_utf8_lossy(bytes);
                vm.alloc_str(&lossy)?
            }
        };
        Ok(Value::from_string(ptr))
    }
}

/// Streaming zero-intermediate-allocation writer for a single pre-shaped JS record object.
///
/// Allocates ONE nursery `ObjectCell` with `reg.shape_id`, initializes all inline slots to
/// `SmallValue::UNDEFINED`, roots the object in `vm.roots.handles`, and lets the caller stamp
/// fields directly by slot index with zero `ContractValue` enum trees and zero `Vec`/`String`
/// allocations.
///
/// Sound under `IBEX_GC_STRESS=1`: every allocating setter reloads the live `HeapPtr32` from
/// the GC root handle and invokes generational write barriers, and `Drop` pops the root handle
/// cleanly even on early error return.
pub struct RowWriter<'a> {
    vm: &'a mut Vm,
    root_idx: usize,
    obj_ptr: HeapPtr32,
    inline_cap: u16,
    owns_root: bool,
    finished: bool,
}

impl<'a> RowWriter<'a> {
    /// Allocate one pre-shaped `ObjectCell` with `reg.shape_id` and root it for streaming writes.
    #[inline]
    pub fn new(vm: &'a mut Vm, reg: &RegisteredRecordShape) -> Result<Self, SeamError> {
        let obj_ptr = Self::alloc_and_init_object(vm, reg)?;
        let root_idx = vm.push_root(Value::from_object(obj_ptr));
        Ok(Self {
            vm,
            root_idx,
            obj_ptr,
            inline_cap: reg.inline_cap,
            owns_root: true,
            finished: false,
        })
    }

    #[inline(always)]
    fn new_with_root_slot(
        vm: &'a mut Vm,
        reg: &RegisteredRecordShape,
        root_idx: usize,
    ) -> Result<Self, SeamError> {
        let obj_ptr = Self::alloc_and_init_object(vm, reg)?;
        vm.set_root(root_idx, Value::from_object(obj_ptr));
        Ok(Self {
            vm,
            root_idx,
            obj_ptr,
            inline_cap: reg.inline_cap,
            owns_root: false,
            finished: false,
        })
    }

    #[inline(always)]
    fn alloc_and_init_object(
        vm: &mut Vm,
        reg: &RegisteredRecordShape,
    ) -> Result<HeapPtr32, SeamError> {
        let obj_ptr = alloc_nursery_fast(vm, object_size(reg.inline_cap))?;
        let proto = vm.roots.intrinsics.object_proto;
        unsafe {
            let raw = vm.heap.ptr_to_raw(obj_ptr);
            let obj = raw as *mut ObjectCell;
            (*obj).header = CellHeader::new(CellKind::Object, 0, reg.inline_cap, reg.shape_id);
            (*obj).overflow = HeapPtr32::NULL;
            (*obj).proto = proto;
            let slots = core::slice::from_raw_parts_mut(
                raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue,
                reg.inline_cap as usize,
            );
            slots.fill(SmallValue::UNDEFINED);
        }
        vm.heap.write_barrier_ptr(obj_ptr, proto);
        Ok(obj_ptr)
    }

    #[inline(always)]
    fn reload_obj_ptr(&mut self) -> HeapPtr32 {
        let live = self
            .vm
            .root_at(self.root_idx)
            .as_ptr()
            .expect("RowWriter rooted object must be an aligned HeapPtr32");
        self.obj_ptr = live;
        live
    }

    #[inline(always)]
    fn write_inline_sv_immediate(&mut self, slot: usize, sv: SmallValue) {
        assert!(
            slot < self.inline_cap as usize,
            "RowWriter slot {slot} out of bounds (inline_cap = {})",
            self.inline_cap
        );
        unsafe {
            let raw = self.vm.heap.ptr_to_raw(self.obj_ptr);
            *(raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue).add(slot) = sv;
        }
    }

    #[inline(always)]
    fn write_inline_sv_ptr_after_alloc(&mut self, slot: usize, sv: SmallValue) {
        assert!(
            slot < self.inline_cap as usize,
            "RowWriter slot {slot} out of bounds (inline_cap = {})",
            self.inline_cap
        );
        let obj = self.reload_obj_ptr();
        unsafe {
            let raw = self.vm.heap.ptr_to_raw(obj);
            *(raw.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue).add(slot) = sv;
        }
        self.vm.heap.write_barrier_sv(obj, sv);
    }

    /// Write a JS `number` into `slot` (29-bit SMIs inline with zero allocation; other doubles
    /// boxed into a nursery `BoxedDoubleCell`).
    #[inline(always)]
    pub fn set_f64(&mut self, slot: usize, val: f64) -> Result<(), SeamError> {
        if let Some(sv) = SmallValue::try_from_f64_smi(val) {
            self.write_inline_sv_immediate(slot, sv);
            return Ok(());
        }
        assert!(
            slot < self.inline_cap as usize,
            "RowWriter slot {slot} out of bounds (inline_cap = {})",
            self.inline_cap
        );
        let ptr = alloc_nursery_fast(self.vm, core::mem::size_of::<BoxedDoubleCell>())?;
        unsafe {
            let cell = self.vm.heap.ptr_to_raw(ptr) as *mut BoxedDoubleCell;
            (*cell).header = CellHeader::new(CellKind::BoxedDouble, 0, 0, 0);
            (*cell).value = if val.is_nan() {
                f64::from_bits(ibex_value::CANONICAL_NAN_BITS)
            } else {
                val
            };
        }
        self.write_inline_sv_ptr_after_alloc(slot, SmallValue::from_boxed_double(ptr));
        Ok(())
    }

    /// Write a JS `boolean` into `slot` with zero allocation.
    #[inline(always)]
    pub fn set_bool(&mut self, slot: usize, val: bool) {
        self.write_inline_sv_immediate(
            slot,
            if val {
                SmallValue::TRUE
            } else {
                SmallValue::FALSE
            },
        );
    }

    /// Write JS `null` into `slot` with zero allocation.
    #[inline(always)]
    pub fn set_null(&mut self, slot: usize) {
        self.write_inline_sv_immediate(slot, SmallValue::NULL);
    }

    /// Write JS `undefined` into `slot` with zero allocation.
    #[inline(always)]
    pub fn set_undefined(&mut self, slot: usize) {
        self.write_inline_sv_immediate(slot, SmallValue::UNDEFINED);
    }

    /// Copy a Rust `&str` directly into a GC heap string (`StringInlineCell` for ASCII,
    /// UTF-16 for non-ASCII) and stamp it into `slot`.
    #[inline]
    pub fn set_str_copied(&mut self, slot: usize, s: &str) -> Result<(), SeamError> {
        assert!(
            slot < self.inline_cap as usize,
            "RowWriter slot {slot} out of bounds (inline_cap = {})",
            self.inline_cap
        );
        let sptr = if is_ascii_simd(s.as_bytes()) {
            self.vm.alloc_ascii_fast(s.as_bytes())?
        } else {
            self.vm.alloc_str(s)?
        };
        self.write_inline_sv_ptr_after_alloc(slot, SmallValue::from_string(sptr));
        Ok(())
    }

    /// Stamp a zero-copy borrowed ASCII string into `slot` via [`intern_borrowed_ascii`].
    /// Non-ASCII UTF-8 bytes automatically fall back to copying via `vm.alloc_str`.
    ///
    /// # Safety
    /// Same lifetime contract as [`intern_borrowed_ascii`]: `bytes` must remain valid, pinned,
    /// and immutable until the next minor/major GC or [`end_seam_turn`].
    #[inline(always)]
    pub unsafe fn set_str_borrowed(&mut self, slot: usize, bytes: &[u8]) -> Result<(), SeamError> {
        assert!(
            slot < self.inline_cap as usize,
            "RowWriter slot {slot} out of bounds (inline_cap = {})",
            self.inline_cap
        );
        let val = unsafe { intern_borrowed_ascii(self.vm, bytes)? };
        self.write_inline_sv_ptr_after_alloc(slot, SmallValue::from_string(val.as_ptr().unwrap()));
        Ok(())
    }

    /// Stamp an arbitrary JS `Value` into `slot` (packing inline or boxing doubles as needed).
    #[inline]
    pub fn set_value(&mut self, slot: usize, val: Value) -> Result<(), SeamError> {
        if val.is_empty() {
            self.set_undefined(slot);
            return Ok(());
        }
        match SmallValue::try_pack_inline(val) {
            Ok(sv) => {
                if sv.is_pointer() {
                    self.write_inline_sv_immediate(slot, sv);
                    self.vm.heap.write_barrier_sv(self.obj_ptr, sv);
                } else {
                    self.write_inline_sv_immediate(slot, sv);
                }
                Ok(())
            }
            Err(n) => self.set_f64(slot, n),
        }
    }

    /// Finish writing this row, release its temporary GC root handle, and return the live object `Value`.
    #[inline(always)]
    pub fn finish(mut self) -> Value {
        let val = Value::from_object(self.obj_ptr);
        if self.owns_root {
            self.vm.pop_roots(self.root_idx);
        } else {
            self.vm.set_root(self.root_idx, Value::UNDEFINED);
        }
        self.finished = true;
        val
    }
}

impl Drop for RowWriter<'_> {
    #[inline(always)]
    fn drop(&mut self) {
        if !self.finished {
            if self.owns_root {
                self.vm.pop_roots(self.root_idx);
            } else {
                self.vm.set_root(self.root_idx, Value::UNDEFINED);
            }
        }
    }
}

/// Allocate and populate a single pre-shaped record object with a [`RowWriter`].
#[inline]
pub fn push_record_with<F>(
    vm: &mut Vm,
    reg: &RegisteredRecordShape,
    f: F,
) -> Result<Value, SeamError>
where
    F: FnOnce(&mut RowWriter<'_>) -> Result<(), SeamError>,
{
    let mut writer = RowWriter::new(vm, reg)?;
    f(&mut writer)?;
    Ok(writer.finish())
}

/// Allocate a `PackedValues` JS `Array` once with exact capacity `len` and stream `len`
/// pre-shaped record rows directly into it using [`RowWriter`] with zero intermediate allocations.
pub fn push_rows_array_with<F>(
    vm: &mut Vm,
    reg: &RegisteredRecordShape,
    len: usize,
    mut write_row: F,
) -> Result<Value, SeamError>
where
    F: FnMut(usize, &mut RowWriter<'_>) -> Result<(), SeamError>,
{
    let arr = alloc_array(vm, len, ElementsKind::PackedValues)?;
    let saved = vm.push_root(Value::from_object(arr));
    let row_root = vm.push_root(Value::UNDEFINED);
    for idx in 0..len {
        let row_res: Result<Value, SeamError> = (|| {
            let mut writer = RowWriter::new_with_root_slot(vm, reg, row_root)?;
            write_row(idx, &mut writer)?;
            Ok(writer.finish())
        })();
        let obj_val = match row_res {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let arr_live = vm.root_at(saved).as_ptr().unwrap();
        let sv = SmallValue::from_object(obj_val.as_ptr().unwrap());
        let st_off = unsafe {
            let ac = vm.heap.ptr_to_raw(arr_live) as *mut ibex_heap::ArrayCell;
            (*ac).header.extra = (idx + 1) as u32;
            let st = (*ac).storage;
            let sva = vm.heap.ptr_to_raw(st) as *mut ibex_heap::SmallValueArrayCell;
            (*sva).len = (idx + 1) as u32;
            let slots = (sva as *mut u8).add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                as *mut SmallValue;
            *slots.add(idx) = sv;
            st
        };
        vm.heap.write_barrier_sv(st_off, sv);
    }
    let res = vm.root_at(saved);
    vm.pop_roots(saved);
    Ok(res)
}

fn shape_expected_name(shape: &ContractShape) -> &'static str {
    match shape {
        ContractShape::Number => "number",
        ContractShape::Bool => "boolean",
        ContractShape::String => "string",
        ContractShape::Unit => "unit",
        ContractShape::Option(_) => "option",
        ContractShape::List(_) => "list",
        ContractShape::Record(_) => "record",
    }
}

fn push_contract_value_with_shape(
    vm: &mut Vm,
    val: &ContractValue,
    shape: Option<&ContractShape>,
    record_shape: Option<&RegisteredRecordShape>,
    path: &str,
) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    if let Some(expected) = shape {
        return match (val, expected) {
            (ContractValue::Number(n), ContractShape::Number) => Ok(Value::from_f64(*n)),
            (ContractValue::Bool(b), ContractShape::Bool) => Ok(Value::from_bool(*b)),
            (ContractValue::Unit, ContractShape::Unit) => Ok(Value::UNDEFINED),
            (ContractValue::String(s), ContractShape::String) => intern_host_string(vm, s),
            (ContractValue::Option(None), ContractShape::Option(_)) => Ok(Value::NULL),
            (ContractValue::Option(Some(inner)), ContractShape::Option(inner_shape)) => {
                push_contract_value_with_shape(vm, inner, Some(inner_shape), None, path)
            }
            (ContractValue::List(items), ContractShape::List(elem_shape)) => {
                let kind = if matches!(elem_shape.as_ref(), ContractShape::Number) {
                    ElementsKind::PackedDouble
                } else {
                    ElementsKind::PackedValues
                };
                let arr = alloc_array(vm, items.len(), kind)?;
                let saved = vm.push_root(Value::from_object(arr));
                for (idx, item) in items.iter().enumerate() {
                    let elem_path = format!("{path}[{idx}]");
                    let jv = match push_contract_value_with_shape(
                        vm,
                        item,
                        Some(elem_shape),
                        None,
                        &elem_path,
                    ) {
                        Ok(v) => v,
                        Err(e) => {
                            vm.pop_roots(saved);
                            return Err(e);
                        }
                    };
                    let arr_live = vm.root_at(saved).as_ptr().unwrap();
                    if let Err(e) = array_push(vm, arr_live, jv) {
                        vm.pop_roots(saved);
                        return Err(e.into());
                    }
                }
                let res = vm.root_at(saved);
                vm.pop_roots(saved);
                Ok(res)
            }
            (ContractValue::Record(fields), ContractShape::Record(field_shapes)) => {
                if fields.len() != field_shapes.len() {
                    return Err(SeamError::TypeMismatch {
                        path: path.to_owned(),
                        expected: "record",
                    });
                }
                let child_reg = try_register_record_shape(vm, field_shapes, path)?;
                materialize_record_row_at(vm, &child_reg, fields, path)
            }
            _ => Err(SeamError::TypeMismatch {
                path: path.to_owned(),
                expected: shape_expected_name(expected),
            }),
        };
    }

    match val {
        ContractValue::Number(n) => Ok(Value::from_f64(*n)),
        ContractValue::Bool(b) => Ok(Value::from_bool(*b)),
        ContractValue::Unit => Ok(Value::UNDEFINED),
        ContractValue::String(s) => intern_host_string(vm, s),
        ContractValue::Option(None) => Ok(Value::NULL),
        ContractValue::Option(Some(inner)) => {
            push_contract_value_with_shape(vm, inner, None, record_shape, path)
        }
        ContractValue::List(items) => {
            let arr = alloc_array(vm, items.len(), ElementsKind::PackedDouble)?;
            let saved = vm.push_root(Value::from_object(arr));
            for (idx, item) in items.iter().enumerate() {
                let elem_path = format!("{path}[{idx}]");
                let jv = match push_contract_value_with_shape(
                    vm,
                    item,
                    None,
                    record_shape,
                    &elem_path,
                ) {
                    Ok(v) => v,
                    Err(e) => {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
                };
                let arr_live = vm.root_at(saved).as_ptr().unwrap();
                if let Err(e) = array_push(vm, arr_live, jv) {
                    vm.pop_roots(saved);
                    return Err(e.into());
                }
            }
            let res = vm.root_at(saved);
            vm.pop_roots(saved);
            Ok(res)
        }
        ContractValue::Record(fields) => {
            let Some(reg) = record_shape else {
                return Err(SeamError::TypeMismatch {
                    path: path.to_owned(),
                    expected: "registered record shape",
                });
            };
            materialize_record_row_at(vm, reg, fields, path)
        }
    }
}

/// Push a single `ContractValue` into the VM heap without JSON serialization.
pub fn push_contract_value(
    vm: &mut Vm,
    val: &ContractValue,
    record_shape: Option<&RegisteredRecordShape>,
) -> Result<Value, SeamError> {
    push_contract_value_with_shape(vm, val, None, record_shape, "value")
}

fn materialize_record_row_at(
    vm: &mut Vm,
    reg: &RegisteredRecordShape,
    fields: &[ContractValue],
    path: &str,
) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    if fields.len() != reg.fields.len() {
        return Err(SeamError::TypeMismatch {
            path: path.to_owned(),
            expected: "record",
        });
    }
    let saved = vm.roots.handles.len();
    // Convert and validate all field values first (holding them rooted across allocations).
    for (fval, (_, _, fname, fshape)) in fields.iter().zip(&reg.fields) {
        let field_path = format!("{path}.{fname}");
        let jv = match push_contract_value_with_shape(vm, fval, Some(fshape), None, &field_path) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        vm.push_root(jv);
    }
    let obj_ptr = match alloc_nursery_fast(vm, object_size(reg.inline_cap)) {
        Ok(p) => p,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    let obj_root = vm.push_root(Value::from_object(obj_ptr));
    let proto = vm.roots.intrinsics.object_proto;
    unsafe {
        let raw = vm.heap.ptr_to_raw(obj_ptr);
        let obj = raw as *mut ObjectCell;
        (*obj).header = CellHeader::new(CellKind::Object, 0, reg.inline_cap, reg.shape_id);
        (*obj).overflow = HeapPtr32::NULL;
        (*obj).proto = proto;
        let slots = object_inline_slots_mut(vm.heap.cage_base(), obj_ptr);
        slots.fill(SmallValue::EMPTY);
    }
    for i in 0..fields.len() {
        let v = vm.root_at(saved + i);
        let sv = match SmallValue::try_pack_inline(v) {
            Ok(s) => s,
            Err(_) => match vm.pack_small_value(v) {
                Ok(s) => s,
                Err(e) => {
                    vm.pop_roots(saved);
                    return Err(e.into());
                }
            },
        };
        let cur_obj = vm.root_at(obj_root).as_ptr().unwrap();
        unsafe {
            let slots = object_inline_slots_mut(vm.heap.cage_base(), cur_obj);
            slots[i] = sv;
        }
        vm.heap.write_barrier_sv(cur_obj, sv);
    }
    let res = vm.root_at(obj_root);
    vm.pop_roots(saved);
    Ok(res)
}

/// Eagerly materialize one pre-shaped record row directly into an ordinary nursery `ObjectCell`
/// with `reg.shape_id` — zero shape transitions, native `GetById` PIC hits!
pub fn materialize_record_row(
    vm: &mut Vm,
    reg: &RegisteredRecordShape,
    fields: &[ContractValue],
) -> Result<Value, SeamError> {
    materialize_record_row_at(vm, reg, fields, "row")
}

/// Eagerly materialize a batch of flat rows into a JS `Array` of pre-shaped objects.
pub fn materialize_record_batch(
    vm: &mut Vm,
    reg: &RegisteredRecordShape,
    rows: &[Vec<ContractValue>],
) -> Result<Value, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    let n = rows.len();
    let arr = alloc_array(vm, n, ElementsKind::PackedValues)?;
    let saved = vm.push_root(Value::from_object(arr));
    for (idx, row) in rows.iter().enumerate() {
        let obj_val = match materialize_record_row(vm, reg, row) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        };
        let arr_live = vm.root_at(saved).as_ptr().unwrap();
        let sv = SmallValue::from_object(obj_val.as_ptr().unwrap());
        let st_off = unsafe {
            let ac = vm.heap.ptr_to_raw(arr_live) as *mut ibex_heap::ArrayCell;
            (*ac).header.extra = (idx + 1) as u32;
            let st = (*ac).storage;
            let sva = vm.heap.ptr_to_raw(st) as *mut ibex_heap::SmallValueArrayCell;
            (*sva).len = (idx + 1) as u32;
            let slots = (sva as *mut u8).add(16) as *mut SmallValue;
            *slots.add(idx) = sv;
            st
        };
        vm.heap.write_barrier_sv(st_off, sv);
    }
    let res = vm.root_at(saved);
    vm.pop_roots(saved);
    Ok(res)
}

/// Lazy cursor yielding pre-shaped row objects one step at a time at the seam boundary.
pub struct RowCursor<'a> {
    reg: &'a RegisteredRecordShape,
    rows: &'a [Vec<ContractValue>],
    pos: usize,
}

impl<'a> RowCursor<'a> {
    pub fn new(reg: &'a RegisteredRecordShape, rows: &'a [Vec<ContractValue>]) -> Self {
        Self { reg, rows, pos: 0 }
    }

    pub fn next_row(&mut self, vm: &mut Vm) -> Result<Option<Value>, SeamError> {
        if self.pos >= self.rows.len() {
            return Ok(None);
        }
        let val = materialize_record_row(vm, self.reg, &self.rows[self.pos])?;
        self.pos += 1;
        Ok(Some(val))
    }
}

/// Read a JS value back into a typed `ContractValue` with field-path validation and zero JSON.
pub fn read_contract_value(
    vm: &mut Vm,
    shape: &ContractShape,
    val: Value,
    path: &str,
) -> Result<ContractValue, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    match shape {
        ContractShape::Number => {
            val.as_f64()
                .map(ContractValue::Number)
                .ok_or_else(|| SeamError::TypeMismatch {
                    path: path.to_owned(),
                    expected: "number",
                })
        }
        ContractShape::Bool => {
            if let Some(b) = val.as_bool() {
                Ok(ContractValue::Bool(b))
            } else {
                Err(SeamError::TypeMismatch {
                    path: path.to_owned(),
                    expected: "boolean",
                })
            }
        }
        ContractShape::Unit => Ok(ContractValue::Unit),
        ContractShape::String => {
            if val.is_string() {
                let s = unsafe { heap_string_to_rust(&vm.heap, val.as_ptr().unwrap()) };
                Ok(ContractValue::String(s))
            } else {
                Err(SeamError::TypeMismatch {
                    path: path.to_owned(),
                    expected: "string",
                })
            }
        }
        ContractShape::Option(inner) => {
            if val.is_null() || val.is_undefined() {
                Ok(ContractValue::Option(None))
            } else {
                Ok(ContractValue::Option(Some(Box::new(read_contract_value(
                    vm, inner, val, path,
                )?))))
            }
        }
        ContractShape::List(elem_shape) => {
            if !val.is_object() {
                return Err(SeamError::TypeMismatch {
                    path: path.to_owned(),
                    expected: "array",
                });
            }
            let ptr = val.as_ptr().unwrap();
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() != Some(CellKind::Array) {
                return Err(SeamError::TypeMismatch {
                    path: path.to_owned(),
                    expected: "array",
                });
            }
            let len = array_len(vm, ptr);
            let r_arr = vm.push_root(val);
            let mut out = Vec::with_capacity(len);
            for i in 0..len {
                let live_ptr = vm.root_at(r_arr).as_ptr().unwrap();
                let elem = array_get(vm, live_ptr, i);
                match read_contract_value(vm, elem_shape, elem, &format!("{path}[{i}]")) {
                    Ok(cv) => out.push(cv),
                    Err(e) => {
                        vm.pop_roots(r_arr);
                        return Err(e);
                    }
                }
            }
            vm.pop_roots(r_arr);
            Ok(ContractValue::List(out))
        }
        ContractShape::Record(fields) => {
            if !val.is_object() {
                return Err(SeamError::TypeMismatch {
                    path: path.to_owned(),
                    expected: "object",
                });
            }
            let r_obj = vm.push_root(val);
            let mut out = Vec::with_capacity(fields.len());
            for (name, fshape) in fields {
                let atom = match vm.try_intern_atom(name) {
                    Ok(a) => a,
                    Err(e) => {
                        vm.pop_roots(r_obj);
                        return Err(e.into());
                    }
                };
                let live_obj = vm.root_at(r_obj);
                let fv = match get_prop_result(vm, live_obj, atom, None) {
                    Ok(v) => v,
                    Err(exc) => {
                        let msg = crate::slab_publish::format_js_exc(vm, exc);
                        vm.pop_roots(r_obj);
                        return Err(SeamError::JsException(msg));
                    }
                };
                match read_contract_value(vm, fshape, fv, &format!("{path}.{name}")) {
                    Ok(cv) => out.push(cv),
                    Err(e) => {
                        vm.pop_roots(r_obj);
                        return Err(e);
                    }
                }
            }
            vm.pop_roots(r_obj);
            Ok(ContractValue::Record(out))
        }
    }
}

/// Fast slot-indexed JS -> Rust record readout when receiver matches `reg.shape_id`
/// (falls back to ordinary ECMAScript `[[Get]]` if JS mutated the object's shape or attached accessors).
pub fn read_record_row(
    vm: &mut Vm,
    reg: &RegisteredRecordShape,
    val: Value,
) -> Result<Vec<ContractValue>, SeamError> {
    if vm.heap.is_poisoned() {
        return Err(SeamError::OutOfMemory);
    }
    if !val.is_object() {
        return Err(SeamError::TypeMismatch {
            path: "row".to_owned(),
            expected: "object",
        });
    }
    let ptr = val.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    let fast_match = hdr.kind() == Some(CellKind::Object)
        && hdr.extra == reg.shape_id
        && !vm.shapes.has_accessor(hdr.extra);
    let r_val = vm.push_root(val);
    let mut out = Vec::with_capacity(reg.fields.len());
    for (atom, slot, name, fshape) in &reg.fields {
        let fv = if fast_match {
            let live_ptr = vm.root_at(r_val).as_ptr().unwrap();
            read_own_slot(vm, live_ptr, *slot)
        } else {
            let live_val = vm.root_at(r_val);
            match get_prop_result(vm, live_val, *atom, None) {
                Ok(v) => v,
                Err(exc) => {
                    let msg = crate::slab_publish::format_js_exc(vm, exc);
                    vm.pop_roots(r_val);
                    return Err(SeamError::JsException(msg));
                }
            }
        };
        let cv = match fshape {
            ContractShape::Number => match fv.as_f64() {
                Some(n) => ContractValue::Number(n),
                None => {
                    vm.pop_roots(r_val);
                    return Err(SeamError::TypeMismatch {
                        path: format!("row.{name}"),
                        expected: "number",
                    });
                }
            },
            ContractShape::Bool => match fv.as_bool() {
                Some(b) => ContractValue::Bool(b),
                None => {
                    vm.pop_roots(r_val);
                    return Err(SeamError::TypeMismatch {
                        path: format!("row.{name}"),
                        expected: "boolean",
                    });
                }
            },
            ContractShape::String => {
                if fv.is_string() {
                    ContractValue::String(unsafe {
                        heap_string_to_rust(&vm.heap, fv.as_ptr().unwrap())
                    })
                } else {
                    vm.pop_roots(r_val);
                    return Err(SeamError::TypeMismatch {
                        path: format!("row.{name}"),
                        expected: "string",
                    });
                }
            }
            _ => match read_contract_value(vm, fshape, fv, &format!("row.{name}")) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(r_val);
                    return Err(e);
                }
            },
        };
        out.push(cv);
    }
    vm.pop_roots(r_val);
    Ok(out)
}

/// Release the turn's `HostArena` cleanly, triggering copy-on-promotion for any surviving strings.
pub fn end_seam_turn(vm: &mut Vm) -> Result<(), SeamError> {
    vm.sync_heap_from_state();
    if let Err(e) = vm.heap.end_host_arena(&mut vm.roots) {
        vm.state.nursery_ptr = vm.heap.nursery_ptr;
        return Err(e.into());
    }
    vm.shapes.bump_proto_epoch();
    vm.sync_state_from_heap();
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ibex_vm::VmConfig;

    #[test]
    fn seam_4096_rows_roundtrip_and_copy_on_promotion() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let schema = vec![
            ("id".to_owned(), ContractShape::Number),
            ("name".to_owned(), ContractShape::String),
            ("active".to_owned(), ContractShape::Bool),
            ("score".to_owned(), ContractShape::Number),
            ("zone".to_owned(), ContractShape::String),
            ("minute".to_owned(), ContractShape::Number),
        ];
        let reg = register_record_shape(&mut vm, &schema);

        let rows: Vec<Vec<ContractValue>> = (0..4096)
            .map(|i| {
                vec![
                    ContractValue::Number(i as f64),
                    ContractValue::String(format!("station_{i:04}")),
                    ContractValue::Bool((i & 1) == 0),
                    ContractValue::Number(((i * 17) % 1000) as f64),
                    ContractValue::String(format!("zone_{}", i & 7)),
                    ContractValue::Number((i % 60) as f64),
                ]
            })
            .collect();

        let t0 = std::time::Instant::now();
        let arr_val = materialize_record_batch(&mut vm, &reg, &rows).unwrap();
        let to_js_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let root_idx = vm.push_root(arr_val);

        // End the seam turn -> triggers minor GC + copy-on-promotion of surviving HostArena strings!
        end_seam_turn(&mut vm).unwrap();

        let live_arr = vm.root_at(root_idx).as_ptr().unwrap();
        assert_eq!(array_len(&vm, live_arr), 4096);
        let t1 = std::time::Instant::now();
        for (i, expected) in rows.iter().enumerate() {
            let row_val = array_get(&vm, live_arr, i);
            let got = read_record_row(&mut vm, &reg, row_val).unwrap();
            assert_eq!(&got, expected, "row {i} mismatch after copy-on-promotion");
        }
        let to_rust_ms = t1.elapsed().as_secs_f64() * 1000.0;
        eprintln!("ibex-seam 4096 rows: Contract->JS={to_js_ms:.3}ms, JS->Rust={to_rust_ms:.3}ms");
        vm.pop_roots(root_idx);
    }

    #[test]
    fn lazy_row_cursor_yields_incrementally() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let reg = register_record_shape(
            &mut vm,
            &[
                ("k".to_owned(), ContractShape::String),
                ("v".to_owned(), ContractShape::Number),
            ],
        );
        let rows = vec![
            vec![
                ContractValue::String("a".into()),
                ContractValue::Number(1.0),
            ],
            vec![
                ContractValue::String("b".into()),
                ContractValue::Number(2.0),
            ],
        ];
        let mut cursor = RowCursor::new(&reg, &rows);
        let r0 = cursor.next_row(&mut vm).unwrap().unwrap();
        assert_eq!(read_record_row(&mut vm, &reg, r0).unwrap(), rows[0]);
        let r1 = cursor.next_row(&mut vm).unwrap().unwrap();
        assert_eq!(read_record_row(&mut vm, &reg, r1).unwrap(), rows[1]);
        assert!(cursor.next_row(&mut vm).unwrap().is_none());
        end_seam_turn(&mut vm).unwrap();
    }

    #[test]
    fn seam_is_ascii_simd_handles_all_lengths_and_alignments() {
        assert!(is_ascii_simd(b""));
        let mut backing = [b'z'; 160];
        for align in 0..32 {
            for len in 0..=72 {
                let slice = &mut backing[align..align + len];
                slice.fill(0x7f);
                assert!(is_ascii_simd(slice));
                assert!(is_ascii_swar(slice));
                if len > 0 {
                    for pos in [0, len / 2, len - 1] {
                        slice[pos] = 0x80;
                        assert!(!is_ascii_simd(slice));
                        assert!(!is_ascii_swar(slice));
                        slice[pos] = 0x7f;
                    }
                }
            }
        }
    }
}
