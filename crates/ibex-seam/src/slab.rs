//! Universal cross-language data-sharing primitives (`SharedBytes` + `TypedSlab` + `row_rev` skip):
//! - Immutable refcounted `SharedBytes` (`Arc<[u8]>`) shared zero-copy across Rust / Swift / Kotlin / Web
//! - 8-byte-aligned `TypedSlab` binary format (`IBSL` v1) with contiguous UTF-8 string pool and
//!   dual string-offset modes (`Utf8Bytes` for Native & Web JS->Rust; `Utf16CodeUnits` for Web Rust->JS)
//! - Lazy O(visible) `TypedSlab -> ibex3` materialization into pre-shaped `RegisteredRecordShape` objects
//! - `SlabPublishCache` JS -> `TypedSlab` publishing with O(changed) `row_rev` identity skip and
//!   full ordinary ECMAScript `[[Get]]` fallback (getters, `Proxy` traps, safe-integer bounds)
//!
//! @ref LLP 0007#2-four-universal-primitives — SharedBytes and TypedSlab layout & semantics

use crate::direct::{BufferOwnership, DetachedBufferScope};
use crate::views::as_bytes;
use crate::{
    ContractShape, RegisteredRecordShape, RowWriter, SeamError, is_ascii_simd,
    try_register_record_shape,
};
use ibex_heap::{ElementsKind, OutOfMemory};
use ibex_value::Value;
use ibex_vm::Vm;
use std::ops::Range;
use std::sync::Arc;

/// Magic header for `TypedSlab` binary buffers (`"IBSL"`).
pub const SLAB_MAGIC: [u8; 4] = *b"IBSL";
/// Binary layout version of `TypedSlab`.
pub const SLAB_VERSION: u32 = 1;
/// Fixed 8-byte-aligned header length in bytes.
pub const SLAB_HEADER_BYTES: usize = 64;
/// Fixed 8-byte-aligned row-directory entry length in bytes (`key_hash: u64, row_rev: u64, flags: u32, reserved: u32`).
pub const SLAB_DIR_ENTRY_BYTES: usize = 24;
/// Flag bit 0: every byte in the contiguous UTF-8 string pool is pure ASCII (`< 0x80`).
pub const SLAB_FLAG_ASCII_ONLY: u32 = 1 << 0;
/// Flag bit 1: string field `(offset, len)` pairs store UTF-16 code units into the decoded UTF-8 pool
/// (Web Rust->JS batched `TextDecoder.decode(pool)` + `String.prototype.slice` mode).
pub const SLAB_FLAG_STRING_OFFSETS_UTF16_CU: u32 = 1 << 1;
/// Flag bit 2: each row begins with an 8-byte `u64` null bitmap at byte offset 0.
pub const SLAB_FLAG_HAS_NULL_MASK: u32 = 1 << 2;
/// Default Exact3 `DecodeBudget` byte cap (`16 MiB`, aligned with `exact3` LLP 1192 D1).
pub const DEFAULT_DECODE_BUDGET_BYTES: usize = 16 * 1024 * 1024;
/// Maximum JavaScript safe integer (`2^53 - 1`).
pub const JS_MAX_SAFE_INT: i64 = 9_007_199_254_740_991;
/// Minimum JavaScript safe integer (`-(2^53 - 1)`).
pub const JS_MIN_SAFE_INT: i64 = -9_007_199_254_740_991;

/// Errors produced by `SharedBytes` and `TypedSlab` operations.
#[derive(Debug, Clone, Eq, PartialEq)]
pub enum SlabError {
    OutOfMemory,
    BudgetExceeded {
        bytes: usize,
        limit: usize,
    },
    InvalidSlab(&'static str),
    TypeMismatch {
        path: String,
        expected: &'static str,
    },
    SafeIntegerRange {
        path: String,
    },
    JsException(String),
}

impl core::fmt::Display for SlabError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::OutOfMemory => write!(f, "slab: out of memory"),
            Self::BudgetExceeded { bytes, limit } => {
                write!(f, "slab: byte size {bytes} exceeds decode budget {limit}")
            }
            Self::InvalidSlab(reason) => write!(f, "slab: invalid binary layout: {reason}"),
            Self::TypeMismatch { path, expected } => {
                write!(f, "slab: type mismatch at {path}: expected {expected}")
            }
            Self::SafeIntegerRange { path } => {
                write!(f, "slab: number at {path} is not a JS safe integer")
            }
            Self::JsException(msg) => write!(f, "slab: JS exception during [[Get]]: {msg}"),
        }
    }
}

impl std::error::Error for SlabError {}

impl From<OutOfMemory> for SlabError {
    fn from(_: OutOfMemory) -> Self {
        Self::OutOfMemory
    }
}

impl From<SeamError> for SlabError {
    fn from(err: SeamError) -> Self {
        match err {
            SeamError::OutOfMemory => Self::OutOfMemory,
            SeamError::TypeMismatch { path, expected } => Self::TypeMismatch { path, expected },
            SeamError::JsException(msg) => Self::JsException(msg),
        }
    }
}

/// Immutable, refcounted native byte buffer (`Arc<[u8]>`) safe to share across Rust, `ibex3`,
/// Swift (`Data(bytesNoCopy:)`), Kotlin (`NewDirectByteBuffer`), and Web (`ArrayBuffer` transfer).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SharedBytes {
    inner: Arc<[u8]>,
}

impl SharedBytes {
    #[inline]
    pub fn empty() -> Self {
        Self {
            inner: Arc::from([] as [u8; 0]),
        }
    }

    #[inline]
    pub fn from_vec(bytes: Vec<u8>) -> Self {
        Self {
            inner: Arc::from(bytes.into_boxed_slice()),
        }
    }

    #[inline]
    pub fn from_slice(bytes: &[u8]) -> Self {
        Self {
            inner: Arc::from(bytes),
        }
    }

    #[inline]
    pub fn from_arc(inner: Arc<[u8]>) -> Self {
        Self { inner }
    }

    #[inline]
    pub fn into_arc(self) -> Arc<[u8]> {
        self.inner
    }

    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.inner
    }

    #[inline]
    pub fn as_ptr(&self) -> *const u8 {
        self.inner.as_ptr()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.inner.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    #[inline]
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(&self.inner)
    }

    /// Expose these bytes to JS as a zero-copy read-only `Uint8Array` (`EPT_KIND_BUFFER_RO`)
    /// managed by `DetachedBufferScope` (JS reads in O(1); JS writes throw `TypeError`).
    ///
    /// @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — zero-copy SharedBytes handoff
    pub fn to_js_uint8_array(
        &self,
        scope: &mut DetachedBufferScope<'_>,
        ownership: BufferOwnership,
    ) -> Result<Value, SlabError> {
        Ok(scope.alloc_shared_uint8_array(Arc::clone(&self.inner), ownership)?)
    }

    /// Extract a JS `Uint8Array`/`TypedArray`/`ArrayBuffer` as `SharedBytes`.
    ///
    /// When `val` covers the full underlying `SharedBytes` buffer (`[0..len]`), returns an O(1)
    /// `Arc::clone` with zero copies; otherwise copies the byte slice once.
    ///
    /// @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — O(1) shared roundtrip
    pub fn from_js_bytes(vm: &Vm, val: Value) -> Option<Self> {
        if let Some(arc) = shared_arc_if_full_view(vm, val) {
            return Some(Self::from_arc(Arc::clone(arc)));
        }
        as_bytes(vm, val).map(Self::from_slice)
    }

    /// Move a JS-produced `Uint8Array`/`TypedArray`/`ArrayBuffer` into `SharedBytes` with zero
    /// `memcpy`, detaching the underlying JS `ArrayBuffer`.
    ///
    /// - If backed by a full `ExternalBacking::Owned(Box<[u8]>)`, transfers the `Box<[u8]>` into
    ///   `Arc<[u8]>` in O(1) and detaches the JS buffer.
    /// - If backed by a full `ExternalBacking::Shared(Arc<[u8]>)`, clones the `Arc` in O(1) and
    ///   detaches the JS buffer.
    /// - For partial subviews (`byteOffset != 0` or `byteLength != buffer.byteLength`), copies
    ///   the subview bytes without detaching unrelated slices.
    ///
    /// @ref LLP 0007.001#12-design-fail-closed-ept_kind_buffer_ro--strict-read-only-buffers — zero-copy JS->Rust byte move
    pub fn take_from_js_bytes(vm: &mut Vm, val: Value) -> Option<Self> {
        let ptr = val.as_ptr().filter(|_| val.is_object())?;
        let raw = vm.heap.ptr_to_raw(ptr);
        let hdr = unsafe { *(raw as *const ibex_heap::CellHeader) };
        let (ab_val, view_hint, full_view, is_ext, ext_id, is_ro) = match hdr.kind() {
            Some(ibex_heap::CellKind::TypedArray) => {
                let ta = unsafe { &*(raw as *const ibex_heap::TypedArrayCell) };
                if ibex_vm::typed_array::is_typed_array_detached(vm, ta) {
                    return Some(Self::empty());
                }
                let eff_len = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
                if ta.buffer.is_null() {
                    return Some(Self::empty());
                }
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ibex_heap::ArrayBufferCell) };
                let ab_len = ab.header.extra as usize;
                let resizable = (ab.header.flags() & ibex_heap::FLAG_AB_RESIZABLE) != 0;
                let full = !resizable && ta.byte_offset == 0 && eff_len == ab_len;
                (
                    Value::from_object(ta.buffer),
                    Some(val),
                    full,
                    (ab.header.flags() & ibex_heap::FLAG_EXTERNAL) != 0,
                    ab.ext_id,
                    vm.heap.ept.is_readonly_buffer(ab.ept_handle),
                )
            }
            Some(ibex_heap::CellKind::ArrayBuffer) => {
                let ab = unsafe { &*(raw as *const ibex_heap::ArrayBufferCell) };
                if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                    return Some(Self::empty());
                }
                let resizable = (ab.header.flags() & ibex_heap::FLAG_AB_RESIZABLE) != 0;
                (
                    val,
                    None,
                    !resizable,
                    (ab.header.flags() & ibex_heap::FLAG_EXTERNAL) != 0,
                    ab.ext_id,
                    vm.heap.ept.is_readonly_buffer(ab.ept_handle),
                )
            }
            _ => return None,
        };
        if full_view && is_ext {
            if is_ro {
                if let Some(arc) = vm.heap.external_shared_arc(ext_id).cloned() {
                    let _ = vm.detach_array_buffer_with_hint(ab_val, view_hint);
                    return Some(Self::from_arc(arc));
                }
            } else if let Ok(boxed) = vm.take_detached_array_buffer_with_hint(ab_val, view_hint) {
                return Some(Self::from_arc(Arc::from(boxed)));
            }
        }
        as_bytes(vm, val).map(Self::from_slice)
    }
}

fn shared_arc_if_full_view(vm: &Vm, val: Value) -> Option<&Arc<[u8]>> {
    let ptr = val.as_ptr().filter(|_| val.is_object())?;
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const ibex_heap::CellHeader) };
    let (ab, view_off, view_len) = match hdr.kind() {
        Some(ibex_heap::CellKind::TypedArray) => {
            let ta = unsafe { &*(raw as *const ibex_heap::TypedArrayCell) };
            if ta.buffer.is_null() || ibex_vm::typed_array::is_typed_array_detached(vm, ta) {
                return None;
            }
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ta.buffer) as *const ibex_heap::ArrayBufferCell) };
            let eff = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
            (ab, ta.byte_offset as usize, eff)
        }
        Some(ibex_heap::CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(raw as *const ibex_heap::ArrayBufferCell) };
            (ab, 0usize, ab.header.extra as usize)
        }
        _ => return None,
    };
    if (ab.header.flags() & ibex_heap::FLAG_EXTERNAL) == 0
        || !vm.heap.ept.is_readonly_buffer(ab.ept_handle)
        || view_off != 0
    {
        return None;
    }
    let arc = vm.heap.external_shared_arc(ab.ext_id)?;
    if arc.len() == view_len {
        Some(arc)
    } else {
        None
    }
}

impl AsRef<[u8]> for SharedBytes {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

/// Scalar field types supported inside a fixed-stride 8-byte-aligned `TypedSlab` row.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum SlabFieldKind {
    F64,
    I64,
    U32,
    Bool,
    Str,
}

impl SlabFieldKind {
    #[inline]
    pub const fn align(self) -> usize {
        match self {
            Self::F64 | Self::I64 => 8,
            Self::U32 | Self::Bool | Self::Str => 4,
        }
    }

    #[inline]
    pub const fn byte_size(self) -> usize {
        match self {
            Self::F64 | Self::I64 | Self::Str => 8,
            Self::U32 | Self::Bool => 4,
        }
    }

    fn to_contract_shape(self, nullable: bool) -> ContractShape {
        let base = match self {
            Self::F64 | Self::I64 | Self::U32 => ContractShape::Number,
            Self::Bool => ContractShape::Bool,
            Self::Str => ContractShape::String,
        };
        if nullable {
            ContractShape::Option(Box::new(base))
        } else {
            base
        }
    }
}

/// One positional field inside a `TypedSlabSchema`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SlabFieldSpec {
    pub name: String,
    pub kind: SlabFieldKind,
    pub nullable: bool,
    pub byte_offset: u32,
}

/// Compile-time/declared 8-byte-aligned record schema for `TypedSlab`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedSlabSchema {
    pub schema_id: u64,
    pub fields: Vec<SlabFieldSpec>,
    pub has_null_mask: bool,
    pub row_stride: u32,
}

impl TypedSlabSchema {
    /// Build an 8-byte-aligned positional row layout preserving declared field order.
    pub fn new(
        schema_id: u64,
        fields: Vec<(String, SlabFieldKind, bool)>,
    ) -> Result<Self, SlabError> {
        if fields.len() > 64 {
            return Err(SlabError::InvalidSlab("schema exceeds 64-field limit"));
        }
        for i in 0..fields.len() {
            for j in (i + 1)..fields.len() {
                if fields[i].0 == fields[j].0 {
                    return Err(SlabError::InvalidSlab("duplicate field name"));
                }
            }
        }
        let has_null_mask = fields.iter().any(|(_, _, nullable)| *nullable);
        let mut cursor = if has_null_mask { 8usize } else { 0usize };
        let mut specs = Vec::with_capacity(fields.len());
        for (name, kind, nullable) in fields {
            let align = kind.align();
            cursor = (cursor + (align - 1)) & !(align - 1);
            specs.push(SlabFieldSpec {
                name,
                kind,
                nullable,
                byte_offset: cursor as u32,
            });
            cursor += kind.byte_size();
        }
        let row_stride = ((cursor + 7) & !7).max(8) as u32;
        Ok(Self {
            schema_id,
            fields: specs,
            has_null_mask,
            row_stride,
        })
    }

    /// Pre-register this schema's monomorphic hidden class (`ShapeId`) and property atoms on `vm`.
    pub fn register_in_vm(&self, vm: &mut Vm) -> Result<RegisteredSlabShape, SlabError> {
        let contract_fields: Vec<(String, ContractShape)> = self
            .fields
            .iter()
            .map(|f| (f.name.clone(), f.kind.to_contract_shape(f.nullable)))
            .collect();
        let record = try_register_record_shape(vm, &contract_fields, "slab_row")?;
        Ok(RegisteredSlabShape {
            schema: self.clone(),
            record,
        })
    }
}

/// A `TypedSlabSchema` paired with its VM-registered `RegisteredRecordShape` (`ShapeId` + atoms).
#[derive(Clone, Debug)]
pub struct RegisteredSlabShape {
    pub schema: TypedSlabSchema,
    pub record: RegisteredRecordShape,
}

/// How string field `(offset, len)` pairs index into the contiguous UTF-8 string pool.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum StringOffsetMode {
    /// UTF-8 `(byte_offset, byte_len)` pairs — canonical for Native (Rust/Swift/Kotlin/`ibex3`) and Web JS->Rust.
    Utf8Bytes,
    /// UTF-16 code-unit `(cu_offset, cu_len)` pairs over a contiguous UTF-8 byte pool —
    /// enables Web Rust->JS batched `TextDecoder.decode(pool)` + `String.prototype.slice`.
    Utf16CodeUnits,
}

/// Per-row directory metadata stored in the 8-byte-aligned row directory.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct RowMeta {
    pub key_hash: u64,
    pub row_rev: u64,
    pub flags: u32,
}

/// Controls when `SlabPublishCache` may reuse a cached row by JS object identity.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum RowIdentityMode {
    /// Reuse a cached row only if the JS object is identical AND frozen (`Object.freeze` / `FLAG_FROZEN`).
    FrozenOnly,
    /// Reuse a cached row whenever the JS object identity matches (for immutable-row producers like `render.ts`).
    ImmutableByContract,
}

/// Result of publishing a JS row array into a `TypedSlab` through `SlabPublishCache`.
#[derive(Clone, Debug)]
pub struct PublishOutcome {
    pub slab: TypedSlab,
    pub unchanged_rows: usize,
    pub changed_rows: usize,
    pub changed_indices: Vec<u32>,
}

/// Immutable, validated, 8-byte-aligned binary record table + contiguous UTF-8 string pool.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedSlab {
    bytes: SharedBytes,
    schema_id: u64,
    slab_id: u64,
    row_count: u32,
    row_stride: u32,
    flags: u32,
    dir_offset: usize,
    rows_offset: usize,
    string_pool_offset: usize,
    string_pool_len: usize,
    string_pool_utf16_len: u32,
}

#[inline]
fn read_u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(buf[off..off + 4].try_into().unwrap())
}

#[inline]
fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(buf[off..off + 8].try_into().unwrap())
}

#[inline]
fn read_i64_le(buf: &[u8], off: usize) -> i64 {
    i64::from_le_bytes(buf[off..off + 8].try_into().unwrap())
}

#[inline]
fn read_f64_le(buf: &[u8], off: usize) -> f64 {
    f64::from_le_bytes(buf[off..off + 8].try_into().unwrap())
}

#[inline]
fn write_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

#[inline]
fn write_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

#[inline]
fn write_i64_le(buf: &mut [u8], off: usize, v: i64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

#[inline]
fn write_f64_le(buf: &mut [u8], off: usize, v: f64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

#[inline]
fn align8(n: usize) -> usize {
    (n + 7) & !7
}

#[inline]
pub(crate) fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

impl TypedSlab {
    /// Validate and open an immutable `TypedSlab` from `SharedBytes` in O(1) header + UTF-8 check.
    pub fn from_shared_bytes(bytes: SharedBytes, max_bytes: usize) -> Result<Self, SlabError> {
        let raw = bytes.as_slice();
        if raw.len() > max_bytes {
            return Err(SlabError::BudgetExceeded {
                bytes: raw.len(),
                limit: max_bytes,
            });
        }
        if raw.len() < SLAB_HEADER_BYTES {
            return Err(SlabError::InvalidSlab("buffer shorter than 64-byte header"));
        }
        if raw[0..4] != SLAB_MAGIC {
            return Err(SlabError::InvalidSlab("bad magic"));
        }
        if read_u32_le(raw, 4) != SLAB_VERSION {
            return Err(SlabError::InvalidSlab("unsupported slab version"));
        }
        let schema_id = read_u64_le(raw, 8);
        let slab_id = read_u64_le(raw, 16);
        let row_count = read_u32_le(raw, 24);
        let row_stride = read_u32_le(raw, 28);
        let flags = read_u32_le(raw, 32);
        let dir_offset = read_u32_le(raw, 36) as usize;
        let rows_offset = read_u32_le(raw, 40) as usize;
        let string_pool_offset = read_u32_le(raw, 44) as usize;
        let string_pool_len = read_u32_le(raw, 48) as usize;
        let string_pool_utf16_len = read_u32_le(raw, 52);
        let total_bytes = read_u64_le(raw, 56) as usize;

        if total_bytes != raw.len() {
            return Err(SlabError::InvalidSlab("total_bytes mismatch"));
        }
        if row_stride == 0 || (row_stride & 7) != 0 {
            return Err(SlabError::InvalidSlab(
                "row_stride not a positive multiple of 8",
            ));
        }
        if (dir_offset & 7) != 0 || (rows_offset & 7) != 0 || (string_pool_offset & 7) != 0 {
            return Err(SlabError::InvalidSlab("section offset not 8-byte aligned"));
        }
        let dir_bytes = (row_count as usize)
            .checked_mul(SLAB_DIR_ENTRY_BYTES)
            .ok_or(SlabError::InvalidSlab("directory size overflow"))?;
        let rows_bytes = (row_count as usize)
            .checked_mul(row_stride as usize)
            .ok_or(SlabError::InvalidSlab("rows size overflow"))?;
        let dir_end = dir_offset
            .checked_add(dir_bytes)
            .ok_or(SlabError::InvalidSlab("directory end overflow"))?;
        let rows_end = rows_offset
            .checked_add(rows_bytes)
            .ok_or(SlabError::InvalidSlab("rows end overflow"))?;
        let pool_end = string_pool_offset
            .checked_add(string_pool_len)
            .ok_or(SlabError::InvalidSlab("string pool end overflow"))?;
        if dir_offset < SLAB_HEADER_BYTES
            || dir_end > rows_offset
            || rows_end > string_pool_offset
            || pool_end > raw.len()
        {
            return Err(SlabError::InvalidSlab(
                "overlapping or out-of-bounds sections",
            ));
        }
        let pool = &raw[string_pool_offset..pool_end];
        if (flags & SLAB_FLAG_ASCII_ONLY) != 0 {
            if !is_ascii_simd(pool) {
                return Err(SlabError::InvalidSlab(
                    "ASCII_ONLY slab contains non-ASCII byte",
                ));
            }
        } else if core::str::from_utf8(pool).is_err() {
            return Err(SlabError::InvalidSlab("string pool is not valid UTF-8"));
        }

        Ok(Self {
            bytes,
            schema_id,
            slab_id,
            row_count,
            row_stride,
            flags,
            dir_offset,
            rows_offset,
            string_pool_offset,
            string_pool_len,
            string_pool_utf16_len,
        })
    }

    #[inline]
    pub fn as_shared_bytes(&self) -> &SharedBytes {
        &self.bytes
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    #[inline]
    pub fn schema_id(&self) -> u64 {
        self.schema_id
    }

    #[inline]
    pub fn slab_id(&self) -> u64 {
        self.slab_id
    }

    #[inline]
    pub fn row_count(&self) -> usize {
        self.row_count as usize
    }

    #[inline]
    pub fn row_stride(&self) -> usize {
        self.row_stride as usize
    }

    #[inline]
    pub fn flags(&self) -> u32 {
        self.flags
    }

    #[inline]
    pub fn is_ascii_only(&self) -> bool {
        (self.flags & SLAB_FLAG_ASCII_ONLY) != 0
    }

    #[inline]
    pub fn has_null_mask(&self) -> bool {
        (self.flags & SLAB_FLAG_HAS_NULL_MASK) != 0
    }

    #[inline]
    pub fn string_offset_mode(&self) -> StringOffsetMode {
        if (self.flags & SLAB_FLAG_STRING_OFFSETS_UTF16_CU) != 0 {
            StringOffsetMode::Utf16CodeUnits
        } else {
            StringOffsetMode::Utf8Bytes
        }
    }

    #[inline]
    pub fn string_pool_bytes(&self) -> &[u8] {
        &self.bytes.as_slice()
            [self.string_pool_offset..self.string_pool_offset + self.string_pool_len]
    }

    #[inline]
    pub fn string_pool_str(&self) -> &str {
        // SAFETY: Validated at construction / `from_shared_bytes`.
        unsafe { core::str::from_utf8_unchecked(self.string_pool_bytes()) }
    }

    #[inline]
    pub fn string_pool_utf16_len(&self) -> u32 {
        self.string_pool_utf16_len
    }

    /// Read row metadata (`key_hash`, `row_rev`, `flags`) in O(1).
    #[inline]
    pub fn row_meta(&self, index: usize) -> Option<RowMeta> {
        if index >= self.row_count as usize {
            return None;
        }
        let raw = self.bytes.as_slice();
        let off = self.dir_offset + index * SLAB_DIR_ENTRY_BYTES;
        Some(RowMeta {
            key_hash: read_u64_le(raw, off),
            row_rev: read_u64_le(raw, off + 8),
            flags: read_u32_le(raw, off + 16),
        })
    }

    #[inline]
    fn row_bytes(&self, index: usize) -> Option<&[u8]> {
        if index >= self.row_count as usize {
            return None;
        }
        let start = self.rows_offset + index * self.row_stride as usize;
        Some(&self.bytes.as_slice()[start..start + self.row_stride as usize])
    }

    /// Borrow a zero-copy O(1) view of one row against `schema`.
    #[inline]
    pub fn row_view<'a>(
        &'a self,
        schema: &'a TypedSlabSchema,
        index: usize,
    ) -> Option<SlabRowView<'a>> {
        if schema.schema_id != self.schema_id || schema.row_stride != self.row_stride {
            return None;
        }
        let row = self.row_bytes(index)?;
        Some(SlabRowView {
            slab: self,
            schema,
            row,
        })
    }

    /// Lazily materialize a single row (`index`) into a pre-shaped JS object (`RegisteredSlabShape`).
    /// Only works in `StringOffsetMode::Utf8Bytes` (or `ASCII_ONLY` slabs where byte offsets == UTF-16 offsets).
    pub fn materialize_row_to_js(
        &self,
        vm: &mut Vm,
        reg: &RegisteredSlabShape,
        index: usize,
    ) -> Result<Value, SlabError> {
        if self.string_offset_mode() != StringOffsetMode::Utf8Bytes && !self.is_ascii_only() {
            return Err(SlabError::InvalidSlab(
                "materialize_row_to_js requires Utf8Bytes mode or ASCII_ONLY slab",
            ));
        }
        let view = self
            .row_view(&reg.schema, index)
            .ok_or(SlabError::InvalidSlab("row index or schema mismatch"))?;
        let mut writer = RowWriter::new(vm, &reg.record)?;
        for (i, field) in reg.schema.fields.iter().enumerate() {
            if view.is_null(i) {
                writer.set_null(i);
                continue;
            }
            match field.kind {
                SlabFieldKind::F64 => {
                    let v = view.get_f64(i).unwrap_or(0.0);
                    writer.set_f64(i, v)?;
                }
                SlabFieldKind::I64 => {
                    let v = view.get_i64(i).unwrap_or(0);
                    writer.set_f64(i, v as f64)?;
                }
                SlabFieldKind::U32 => {
                    let v = view.get_u32(i).unwrap_or(0);
                    writer.set_f64(i, v as f64)?;
                }
                SlabFieldKind::Bool => {
                    writer.set_bool(i, view.get_bool(i).unwrap_or(false));
                }
                SlabFieldKind::Str => {
                    let s = view
                        .get_str(i)
                        .ok_or(SlabError::InvalidSlab("string span out of bounds"))?;
                    writer.set_str_copied(i, s)?;
                }
            }
        }
        Ok(writer.finish())
    }

    /// Lazily materialize ONLY the requested visible `range` of rows into a packed JS `Array`.
    pub fn materialize_range_to_js(
        &self,
        vm: &mut Vm,
        reg: &RegisteredSlabShape,
        range: Range<usize>,
    ) -> Result<Value, SlabError> {
        let start = range.start.min(self.row_count());
        let end = range.end.min(self.row_count());
        let len = end.saturating_sub(start);
        let arr_ptr = ibex_vm::object::alloc_array(vm, len, ElementsKind::PackedValues)?;
        let arr_val = Value::from_object(arr_ptr);
        let r_arr = vm.push_root(arr_val);
        for idx in start..end {
            let row_val = match self.materialize_row_to_js(vm, reg, idx) {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(r_arr);
                    return Err(e);
                }
            };
            let arr_live = vm.root_at(r_arr).as_ptr().unwrap();
            if let Err(e) = ibex_vm::object::array_push(vm, arr_live, row_val) {
                vm.pop_roots(r_arr);
                return Err(e.into());
            }
        }
        let out = vm.root_at(r_arr);
        vm.pop_roots(r_arr);
        Ok(out)
    }
}

/// Zero-copy O(1) view over a single row inside a [`TypedSlab`].
pub struct SlabRowView<'a> {
    slab: &'a TypedSlab,
    schema: &'a TypedSlabSchema,
    row: &'a [u8],
}

impl<'a> SlabRowView<'a> {
    #[inline]
    pub fn is_null(&self, field_idx: usize) -> bool {
        if !self.schema.has_null_mask || field_idx >= self.schema.fields.len() {
            return false;
        }
        let mask = read_u64_le(self.row, 0);
        (mask & (1u64 << field_idx)) != 0
    }

    #[inline]
    pub fn get_f64(&self, field_idx: usize) -> Option<f64> {
        let f = self.schema.fields.get(field_idx)?;
        if f.kind != SlabFieldKind::F64 || self.is_null(field_idx) {
            return None;
        }
        Some(read_f64_le(self.row, f.byte_offset as usize))
    }

    #[inline]
    pub fn get_i64(&self, field_idx: usize) -> Option<i64> {
        let f = self.schema.fields.get(field_idx)?;
        if f.kind != SlabFieldKind::I64 || self.is_null(field_idx) {
            return None;
        }
        Some(read_i64_le(self.row, f.byte_offset as usize))
    }

    #[inline]
    pub fn get_u32(&self, field_idx: usize) -> Option<u32> {
        let f = self.schema.fields.get(field_idx)?;
        if f.kind != SlabFieldKind::U32 || self.is_null(field_idx) {
            return None;
        }
        Some(read_u32_le(self.row, f.byte_offset as usize))
    }

    #[inline]
    pub fn get_bool(&self, field_idx: usize) -> Option<bool> {
        let f = self.schema.fields.get(field_idx)?;
        if f.kind != SlabFieldKind::Bool || self.is_null(field_idx) {
            return None;
        }
        Some(read_u32_le(self.row, f.byte_offset as usize) != 0)
    }

    /// Return the raw `(offset, len)` pair for a `Str` field (UTF-8 bytes in `Utf8Bytes` mode,
    /// or UTF-16 code units in `Utf16CodeUnits` mode).
    #[inline]
    pub fn get_str_span(&self, field_idx: usize) -> Option<(u32, u32)> {
        let f = self.schema.fields.get(field_idx)?;
        if f.kind != SlabFieldKind::Str || self.is_null(field_idx) {
            return None;
        }
        let off = read_u32_le(self.row, f.byte_offset as usize);
        let len = read_u32_le(self.row, f.byte_offset as usize + 4);
        Some((off, len))
    }

    /// Zero-copy `&str` slice directly into the slab's UTF-8 string pool.
    /// Available in `Utf8Bytes` mode (or when `ASCII_ONLY`, where UTF-8 bytes == UTF-16 code units).
    #[inline]
    pub fn get_str(&self, field_idx: usize) -> Option<&'a str> {
        if self.slab.string_offset_mode() != StringOffsetMode::Utf8Bytes
            && !self.slab.is_ascii_only()
        {
            return None;
        }
        let (off, len) = self.get_str_span(field_idx)?;
        let start = off as usize;
        let end = start.checked_add(len as usize)?;
        let pool = self.slab.string_pool_str();
        pool.get(start..end)
    }
}

/// Streaming builder producing an immutable, 8-byte-aligned [`TypedSlab`].
pub struct TypedSlabBuilder<'a> {
    schema: &'a TypedSlabSchema,
    slab_id: u64,
    mode: StringOffsetMode,
    max_bytes: usize,
    dir: Vec<u8>,
    rows: Vec<u8>,
    pool: Vec<u8>,
    pool_utf16_len: u32,
    ascii_only: bool,
    row_count: u32,
    active_row_start: Option<usize>,
}

impl<'a> TypedSlabBuilder<'a> {
    pub fn new(
        schema: &'a TypedSlabSchema,
        slab_id: u64,
        row_cap: usize,
        mode: StringOffsetMode,
        max_bytes: usize,
    ) -> Self {
        Self::with_pool_cap(
            schema,
            slab_id,
            row_cap,
            row_cap.saturating_mul(32),
            mode,
            max_bytes,
        )
    }

    pub fn with_pool_cap(
        schema: &'a TypedSlabSchema,
        slab_id: u64,
        row_cap: usize,
        pool_cap: usize,
        mode: StringOffsetMode,
        max_bytes: usize,
    ) -> Self {
        let per_row = SLAB_DIR_ENTRY_BYTES
            .saturating_add(schema.row_stride as usize)
            .max(1);
        let max_rows = max_bytes.saturating_sub(SLAB_HEADER_BYTES) / per_row;
        let safe_rows = row_cap.min(max_rows);
        let safe_pool = pool_cap.min(max_bytes);
        Self {
            schema,
            slab_id,
            mode,
            max_bytes,
            dir: Vec::with_capacity(safe_rows.saturating_mul(SLAB_DIR_ENTRY_BYTES)),
            rows: Vec::with_capacity(safe_rows.saturating_mul(schema.row_stride as usize)),
            pool: Vec::with_capacity(safe_pool),
            pool_utf16_len: 0,
            ascii_only: true,
            row_count: 0,
            active_row_start: None,
        }
    }

    #[inline]
    pub fn begin_row(&mut self, key_hash: u64, row_rev: u64, flags: u32) -> Result<(), SlabError> {
        if self.active_row_start.is_some() {
            return Err(SlabError::InvalidSlab(
                "begin_row called while row is active",
            ));
        }
        let row_start = self.rows.len();
        self.rows
            .resize(row_start + self.schema.row_stride as usize, 0);
        let dir_start = self.dir.len();
        self.dir.resize(dir_start + SLAB_DIR_ENTRY_BYTES, 0);
        write_u64_le(&mut self.dir, dir_start, key_hash);
        write_u64_le(&mut self.dir, dir_start + 8, row_rev);
        write_u32_le(&mut self.dir, dir_start + 16, flags);
        self.active_row_start = Some(row_start);
        Ok(())
    }

    #[inline]
    pub fn set_null(&mut self, field_idx: usize) -> Result<(), SlabError> {
        let start = self
            .active_row_start
            .ok_or(SlabError::InvalidSlab("no active row"))?;
        let f = self
            .schema
            .fields
            .get(field_idx)
            .ok_or(SlabError::InvalidSlab("field_idx out of bounds"))?;
        if !f.nullable {
            return Err(SlabError::TypeMismatch {
                path: f.name.clone(),
                expected: "non-null field",
            });
        }
        let mask = read_u64_le(&self.rows, start) | (1u64 << field_idx);
        write_u64_le(&mut self.rows, start, mask);
        Ok(())
    }

    #[inline]
    pub fn set_f64(&mut self, field_idx: usize, val: f64) -> Result<(), SlabError> {
        let start = self
            .active_row_start
            .ok_or(SlabError::InvalidSlab("no active row"))?;
        let f = self
            .schema
            .fields
            .get(field_idx)
            .ok_or(SlabError::InvalidSlab("field_idx out of bounds"))?;
        if f.kind != SlabFieldKind::F64 {
            return Err(SlabError::TypeMismatch {
                path: f.name.clone(),
                expected: "f64",
            });
        }
        write_f64_le(&mut self.rows, start + f.byte_offset as usize, val);
        Ok(())
    }

    #[inline]
    pub fn set_i64(&mut self, field_idx: usize, val: i64) -> Result<(), SlabError> {
        let start = self
            .active_row_start
            .ok_or(SlabError::InvalidSlab("no active row"))?;
        let f = self
            .schema
            .fields
            .get(field_idx)
            .ok_or(SlabError::InvalidSlab("field_idx out of bounds"))?;
        if f.kind != SlabFieldKind::I64 {
            return Err(SlabError::TypeMismatch {
                path: f.name.clone(),
                expected: "i64",
            });
        }
        write_i64_le(&mut self.rows, start + f.byte_offset as usize, val);
        Ok(())
    }

    #[inline]
    pub fn set_u32(&mut self, field_idx: usize, val: u32) -> Result<(), SlabError> {
        let start = self
            .active_row_start
            .ok_or(SlabError::InvalidSlab("no active row"))?;
        let f = self
            .schema
            .fields
            .get(field_idx)
            .ok_or(SlabError::InvalidSlab("field_idx out of bounds"))?;
        if f.kind != SlabFieldKind::U32 {
            return Err(SlabError::TypeMismatch {
                path: f.name.clone(),
                expected: "u32",
            });
        }
        write_u32_le(&mut self.rows, start + f.byte_offset as usize, val);
        Ok(())
    }

    #[inline]
    pub fn set_bool(&mut self, field_idx: usize, val: bool) -> Result<(), SlabError> {
        let start = self
            .active_row_start
            .ok_or(SlabError::InvalidSlab("no active row"))?;
        let f = self
            .schema
            .fields
            .get(field_idx)
            .ok_or(SlabError::InvalidSlab("field_idx out of bounds"))?;
        if f.kind != SlabFieldKind::Bool {
            return Err(SlabError::TypeMismatch {
                path: f.name.clone(),
                expected: "bool",
            });
        }
        write_u32_le(
            &mut self.rows,
            start + f.byte_offset as usize,
            if val { 1 } else { 0 },
        );
        Ok(())
    }

    #[inline]
    pub fn set_str(&mut self, field_idx: usize, s: &str) -> Result<(), SlabError> {
        let start = self
            .active_row_start
            .ok_or(SlabError::InvalidSlab("no active row"))?;
        let f = self
            .schema
            .fields
            .get(field_idx)
            .ok_or(SlabError::InvalidSlab("field_idx out of bounds"))?;
        if f.kind != SlabFieldKind::Str {
            return Err(SlabError::TypeMismatch {
                path: f.name.clone(),
                expected: "string",
            });
        }
        let (off, len) = self.append_pool_str(s)?;
        write_u32_le(&mut self.rows, start + f.byte_offset as usize, off);
        write_u32_le(&mut self.rows, start + f.byte_offset as usize + 4, len);
        Ok(())
    }

    #[inline]
    fn append_pool_str(&mut self, s: &str) -> Result<(u32, u32), SlabError> {
        let bytes = s.as_bytes();
        let ascii = is_ascii_simd(bytes);
        if !ascii {
            self.ascii_only = false;
        }
        let byte_off = self.pool.len();
        self.pool.extend_from_slice(bytes);
        let projected = SLAB_HEADER_BYTES + self.dir.len() + self.rows.len() + self.pool.len();
        if projected > self.max_bytes {
            return Err(SlabError::BudgetExceeded {
                bytes: projected,
                limit: self.max_bytes,
            });
        }
        match self.mode {
            StringOffsetMode::Utf8Bytes => Ok((byte_off as u32, bytes.len() as u32)),
            StringOffsetMode::Utf16CodeUnits => {
                let cu_off = self.pool_utf16_len;
                let cu_len = if ascii {
                    bytes.len() as u32
                } else {
                    s.encode_utf16().count() as u32
                };
                self.pool_utf16_len = self
                    .pool_utf16_len
                    .checked_add(cu_len)
                    .ok_or(SlabError::InvalidSlab("utf16 pool overflow"))?;
                Ok((cu_off, cu_len))
            }
        }
    }

    /// Fast unchanged-row copy directly from a previous `TypedSlab` (same schema & string offset mode):
    /// skips all JS property reads, type checks, and UTF-8/UTF-16 transcoding.
    pub fn push_unchanged_from(
        &mut self,
        prev: &TypedSlab,
        prev_index: usize,
    ) -> Result<(), SlabError> {
        if self.active_row_start.is_some() {
            return Err(SlabError::InvalidSlab(
                "cannot copy row while another row is active",
            ));
        }
        if prev.schema_id() != self.schema.schema_id
            || prev.row_stride() != self.schema.row_stride as usize
            || prev.string_offset_mode() != self.mode
        {
            return Err(SlabError::InvalidSlab(
                "previous slab incompatible with builder",
            ));
        }
        let meta = prev
            .row_meta(prev_index)
            .ok_or(SlabError::InvalidSlab("prev_index out of bounds"))?;
        let prev_row = prev
            .row_bytes(prev_index)
            .ok_or(SlabError::InvalidSlab("prev_index out of bounds"))?;
        let row_start = self.rows.len();
        self.rows.extend_from_slice(prev_row);

        let dir_start = self.dir.len();
        self.dir.resize(dir_start + SLAB_DIR_ENTRY_BYTES, 0);
        write_u64_le(&mut self.dir, dir_start, meta.key_hash);
        write_u64_le(&mut self.dir, dir_start + 8, meta.row_rev);
        write_u32_le(&mut self.dir, dir_start + 16, meta.flags);

        let null_mask = if self.schema.has_null_mask {
            read_u64_le(prev_row, 0)
        } else {
            0
        };
        let prev_pool = prev.string_pool_str();
        let prev_ascii = prev.is_ascii_only();
        for (i, f) in self.schema.fields.iter().enumerate() {
            if f.kind != SlabFieldKind::Str || (null_mask & (1u64 << i)) != 0 {
                continue;
            }
            let off = read_u32_le(prev_row, f.byte_offset as usize);
            let len = read_u32_le(prev_row, f.byte_offset as usize + 4);
            let s = if self.mode == StringOffsetMode::Utf8Bytes || prev_ascii {
                let start = off as usize;
                let end = start + len as usize;
                prev_pool
                    .get(start..end)
                    .ok_or(SlabError::InvalidSlab("prev string span out of bounds"))?
            } else {
                // Non-ASCII Utf16CodeUnits mode: slice by UTF-16 code units from prev_pool.
                slice_utf8_by_utf16_span(prev_pool, off as usize, len as usize)
                    .ok_or(SlabError::InvalidSlab("prev utf16 span out of bounds"))?
            };
            let (new_off, new_len) = if prev_ascii {
                let bytes = s.as_bytes();
                let byte_off = self.pool.len();
                self.pool.extend_from_slice(bytes);
                match self.mode {
                    StringOffsetMode::Utf8Bytes => (byte_off as u32, bytes.len() as u32),
                    StringOffsetMode::Utf16CodeUnits => {
                        let cu_off = self.pool_utf16_len;
                        let cu_len = bytes.len() as u32;
                        self.pool_utf16_len = self
                            .pool_utf16_len
                            .checked_add(cu_len)
                            .ok_or(SlabError::InvalidSlab("utf16 pool overflow"))?;
                        (cu_off, cu_len)
                    }
                }
            } else {
                self.append_pool_str(s)?
            };
            write_u32_le(&mut self.rows, row_start + f.byte_offset as usize, new_off);
            write_u32_le(
                &mut self.rows,
                row_start + f.byte_offset as usize + 4,
                new_len,
            );
        }
        self.row_count = self
            .row_count
            .checked_add(1)
            .ok_or(SlabError::InvalidSlab("row_count overflow"))?;
        Ok(())
    }

    #[inline]
    pub(crate) fn set_active_key_hash(&mut self, key_hash: u64) {
        if self.active_row_start.is_some() && self.dir.len() >= SLAB_DIR_ENTRY_BYTES {
            let dir_off = self.dir.len() - SLAB_DIR_ENTRY_BYTES;
            write_u64_le(&mut self.dir, dir_off, key_hash);
        }
    }

    #[inline]
    pub fn finish_row(&mut self) -> Result<(), SlabError> {
        if self.active_row_start.take().is_none() {
            return Err(SlabError::InvalidSlab(
                "finish_row called with no active row",
            ));
        }
        self.row_count = self
            .row_count
            .checked_add(1)
            .ok_or(SlabError::InvalidSlab("row_count overflow"))?;
        Ok(())
    }

    /// Finalize into an immutable, validated, 8-byte-aligned [`TypedSlab`].
    pub fn finish(self) -> Result<TypedSlab, SlabError> {
        if self.active_row_start.is_some() {
            return Err(SlabError::InvalidSlab("unclosed row in builder"));
        }
        let dir_offset = SLAB_HEADER_BYTES;
        let rows_offset = align8(dir_offset + self.dir.len());
        let string_pool_offset = align8(rows_offset + self.rows.len());
        let total_bytes = align8(string_pool_offset + self.pool.len());
        if total_bytes > self.max_bytes {
            return Err(SlabError::BudgetExceeded {
                bytes: total_bytes,
                limit: self.max_bytes,
            });
        }
        let mut out = vec![0u8; total_bytes];
        let mut flags = 0u32;
        if self.ascii_only {
            flags |= SLAB_FLAG_ASCII_ONLY;
        }
        if self.mode == StringOffsetMode::Utf16CodeUnits {
            flags |= SLAB_FLAG_STRING_OFFSETS_UTF16_CU;
        }
        if self.schema.has_null_mask {
            flags |= SLAB_FLAG_HAS_NULL_MASK;
        }

        out[0..4].copy_from_slice(&SLAB_MAGIC);
        write_u32_le(&mut out, 4, SLAB_VERSION);
        write_u64_le(&mut out, 8, self.schema.schema_id);
        write_u64_le(&mut out, 16, self.slab_id);
        write_u32_le(&mut out, 24, self.row_count);
        write_u32_le(&mut out, 28, self.schema.row_stride);
        write_u32_le(&mut out, 32, flags);
        write_u32_le(&mut out, 36, dir_offset as u32);
        write_u32_le(&mut out, 40, rows_offset as u32);
        write_u32_le(&mut out, 44, string_pool_offset as u32);
        write_u32_le(&mut out, 48, self.pool.len() as u32);
        write_u32_le(&mut out, 52, self.pool_utf16_len);
        write_u64_le(&mut out, 56, total_bytes as u64);

        out[dir_offset..dir_offset + self.dir.len()].copy_from_slice(&self.dir);
        out[rows_offset..rows_offset + self.rows.len()].copy_from_slice(&self.rows);
        out[string_pool_offset..string_pool_offset + self.pool.len()].copy_from_slice(&self.pool);

        Ok(TypedSlab {
            bytes: SharedBytes::from_vec(out),
            schema_id: self.schema.schema_id,
            slab_id: self.slab_id,
            row_count: self.row_count,
            row_stride: self.schema.row_stride,
            flags,
            dir_offset,
            rows_offset,
            string_pool_offset,
            string_pool_len: self.pool.len(),
            string_pool_utf16_len: self.pool_utf16_len,
        })
    }
}

fn slice_utf8_by_utf16_span(s: &str, cu_off: usize, cu_len: usize) -> Option<&str> {
    let cu_end = cu_off.checked_add(cu_len)?;
    let mut cur_cu = 0usize;
    let mut byte_start = None;
    let mut byte_end = None;
    if cu_off == 0 {
        byte_start = Some(0);
    }
    if cu_end == 0 {
        return Some("");
    }
    for (byte_idx, ch) in s.char_indices() {
        if cur_cu == cu_off && byte_start.is_none() {
            byte_start = Some(byte_idx);
        }
        cur_cu += ch.len_utf16();
        if cur_cu == cu_end {
            byte_end = Some(byte_idx + ch.len_utf8());
            break;
        }
    }
    Some(&s[byte_start?..byte_end?])
}
