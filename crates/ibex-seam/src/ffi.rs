//! Zero-copy C-ABI seam for Swift (`iOS`/`macOS`: `Data(bytesNoCopy:)`,
//! `CFStringCreateWithBytesNoCopy`, `UnsafeBufferPointer<T>`) and Kotlin/JNI (`Android`:
//! `NewDirectByteBuffer`) over immutable refcounted [`SharedBytes`], [`TypedSlab`], and
//! [`PublishedFrame`] handles.
//!
//! Every exported handle owns one reference count to the underlying immutable native slab/buffer.
//! Callers retain/release across threads safely with zero GC locks and zero byte copies.
//!
//! # Safety (C-ABI Contract)
//! Every `ibex_*` function accepts either `NULL` (returning `NULL`/`0` as documented) or a live
//! non-dangling handle pointer previously returned by `into_ffi_*` / `ibex_*_retain` /
//! `ibex_slab_from_bytes` that has not yet been released. Output pointers (`out`) must be valid
//! and properly aligned for writes.
//!
//! @ref LLP 0007#2-four-universal-primitives — zero-copy Swift & Kotlin C-ABI projections

#![allow(clippy::missing_safety_doc)]

use crate::frame_buffer::PublishedFrame;
use crate::slab::{DEFAULT_DECODE_BUDGET_BYTES, SharedBytes, TypedSlab};

/// Opaque refcounted handle to [`SharedBytes`].
pub struct IbexSharedBytes(pub(crate) SharedBytes);

/// Opaque refcounted handle to [`TypedSlab`].
pub struct IbexTypedSlab(pub(crate) TypedSlab);

/// Opaque refcounted handle to [`PublishedFrame`].
pub struct IbexPublishedFrame(pub(crate) PublishedFrame);

/// C-ABI snapshot of a [`TypedSlab`]'s validated header fields.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct IbexSlabHeader {
    pub schema_id: u64,
    pub slab_id: u64,
    pub row_count: u32,
    pub row_stride: u32,
    pub flags: u32,
    pub string_pool_len: u32,
    pub string_pool_utf16_len: u32,
    pub total_bytes: u64,
}

/// C-ABI snapshot of one row's directory entry inside a [`TypedSlab`].
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct IbexRowMeta {
    pub key_hash: u64,
    pub row_rev: u64,
    pub flags: u32,
    pub reserved: u32,
}

/// Wrap a Rust [`SharedBytes`] into a heap-allocated C-ABI handle (caller releases via `ibex_bytes_release`).
#[inline]
pub fn into_ffi_bytes(bytes: SharedBytes) -> *mut IbexSharedBytes {
    Box::into_raw(Box::new(IbexSharedBytes(bytes)))
}

/// Wrap a Rust [`TypedSlab`] into a heap-allocated C-ABI handle (caller releases via `ibex_slab_release`).
#[inline]
pub fn into_ffi_slab(slab: TypedSlab) -> *mut IbexTypedSlab {
    Box::into_raw(Box::new(IbexTypedSlab(slab)))
}

/// Wrap a Rust [`PublishedFrame`] into a heap-allocated C-ABI handle (caller releases via `ibex_frame_release`).
#[inline]
pub fn into_ffi_frame(frame: PublishedFrame) -> *mut IbexPublishedFrame {
    Box::into_raw(Box::new(IbexPublishedFrame(frame)))
}

/// Safely clone the underlying [`SharedBytes`] from a live C-ABI handle pointer.
#[inline]
pub unsafe fn clone_ffi_bytes(h: *const IbexSharedBytes) -> Option<SharedBytes> {
    if h.is_null() { None } else { Some(unsafe { (*h).0.clone() }) }
}

/// Safely clone the underlying [`TypedSlab`] from a live C-ABI handle pointer.
#[inline]
pub unsafe fn clone_ffi_slab(h: *const IbexTypedSlab) -> Option<TypedSlab> {
    if h.is_null() { None } else { Some(unsafe { (*h).0.clone() }) }
}

/// Safely clone the underlying [`PublishedFrame`] from a live C-ABI handle pointer.
#[inline]
pub unsafe fn clone_ffi_frame(h: *const IbexPublishedFrame) -> Option<PublishedFrame> {
    if h.is_null() { None } else { Some(unsafe { (*h).0.clone() }) }
}

// ---------------------------------------------------------------------------
// SharedBytes C-ABI
// ---------------------------------------------------------------------------

/// Clone a refcounted handle to the same underlying bytes (zero byte copy). Returns NULL on NULL input.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_bytes_retain(h: *const IbexSharedBytes) -> *mut IbexSharedBytes {
    if h.is_null() {
        return core::ptr::null_mut();
    }
    let cloned = unsafe { (*h).0.clone() };
    Box::into_raw(Box::new(IbexSharedBytes(cloned)))
}

/// Release one handle reference (safe to pass NULL).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_bytes_release(h: *mut IbexSharedBytes) {
    if !h.is_null() {
        unsafe {
            drop(Box::from_raw(h));
        }
    }
}

/// Borrow the stable, read-only byte pointer for `Data(bytesNoCopy:)` / `NewDirectByteBuffer`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_bytes_ptr(h: *const IbexSharedBytes) -> *const u8 {
    if h.is_null() {
        return core::ptr::null();
    }
    unsafe { (*h).0.as_ptr() }
}

/// Byte length of the [`SharedBytes`] handle.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_bytes_len(h: *const IbexSharedBytes) -> usize {
    if h.is_null() {
        return 0;
    }
    unsafe { (*h).0.len() }
}

// ---------------------------------------------------------------------------
// TypedSlab C-ABI
// ---------------------------------------------------------------------------

/// Validate and open a [`TypedSlab`] directly from a [`SharedBytes`] handle with zero byte copies.
/// Pass `max_bytes == 0` to apply [`DEFAULT_DECODE_BUDGET_BYTES`] (`16 MiB`). Returns NULL on error.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_from_bytes(
    bytes: *const IbexSharedBytes,
    max_bytes: usize,
) -> *mut IbexTypedSlab {
    if bytes.is_null() {
        return core::ptr::null_mut();
    }
    let limit = if max_bytes == 0 {
        DEFAULT_DECODE_BUDGET_BYTES
    } else {
        max_bytes
    };
    let shared = unsafe { (*bytes).0.clone() };
    match TypedSlab::from_shared_bytes(shared, limit) {
        Ok(slab) => Box::into_raw(Box::new(IbexTypedSlab(slab))),
        Err(_) => core::ptr::null_mut(),
    }
}

/// Clone a refcounted handle to the same underlying [`TypedSlab`] (zero byte copy).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_retain(h: *const IbexTypedSlab) -> *mut IbexTypedSlab {
    if h.is_null() {
        return core::ptr::null_mut();
    }
    let cloned = unsafe { (*h).0.clone() };
    Box::into_raw(Box::new(IbexTypedSlab(cloned)))
}

/// Release one [`TypedSlab`] handle reference (safe to pass NULL).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_release(h: *mut IbexTypedSlab) {
    if !h.is_null() {
        unsafe {
            drop(Box::from_raw(h));
        }
    }
}

/// Raw pointer to the full 8-byte-aligned binary slab (ideal for Android `NewDirectByteBuffer` or Swift `UnsafeRawPointer`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_bytes_ptr(h: *const IbexTypedSlab) -> *const u8 {
    if h.is_null() {
        return core::ptr::null();
    }
    unsafe { (*h).0.as_bytes().as_ptr() }
}

/// Total byte length of the binary slab.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_bytes_len(h: *const IbexTypedSlab) -> usize {
    if h.is_null() {
        return 0;
    }
    unsafe { (*h).0.as_bytes().len() }
}

/// Direct pointer to the contiguous UTF-8 string pool (for Swift `CFStringCreateWithBytesNoCopy`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_string_pool_ptr(h: *const IbexTypedSlab) -> *const u8 {
    if h.is_null() {
        return core::ptr::null();
    }
    unsafe { (*h).0.string_pool_bytes().as_ptr() }
}

/// UTF-8 byte length of the contiguous string pool.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_string_pool_len(h: *const IbexTypedSlab) -> usize {
    if h.is_null() {
        return 0;
    }
    unsafe { (*h).0.string_pool_bytes().len() }
}

/// Populate `out` with validated slab header metadata. Returns `1` on success, `0` on NULL args.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_header(
    h: *const IbexTypedSlab,
    out: *mut IbexSlabHeader,
) -> u8 {
    if h.is_null() || out.is_null() {
        return 0;
    }
    let slab = unsafe { &(*h).0 };
    unsafe {
        *out = IbexSlabHeader {
            schema_id: slab.schema_id(),
            slab_id: slab.slab_id(),
            row_count: slab.row_count() as u32,
            row_stride: slab.row_stride() as u32,
            flags: slab.flags(),
            string_pool_len: slab.string_pool_bytes().len() as u32,
            string_pool_utf16_len: slab.string_pool_utf16_len(),
            total_bytes: slab.as_bytes().len() as u64,
        };
    }
    1
}

/// Populate `out` with row `index`'s directory metadata (`key_hash`, `row_rev`, `flags`).
/// Returns `1` on success, `0` if out of bounds or NULL.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slab_row_meta(
    h: *const IbexTypedSlab,
    index: usize,
    out: *mut IbexRowMeta,
) -> u8 {
    if h.is_null() || out.is_null() {
        return 0;
    }
    let slab = unsafe { &(*h).0 };
    let Some(meta) = slab.row_meta(index) else {
        return 0;
    };
    unsafe {
        *out = IbexRowMeta {
            key_hash: meta.key_hash,
            row_rev: meta.row_rev,
            flags: meta.flags,
            reserved: 0,
        };
    }
    1
}

// ---------------------------------------------------------------------------
// PublishedFrame C-ABI
// ---------------------------------------------------------------------------

/// Clone a refcounted handle to the same immutable [`PublishedFrame`] (zero byte copy).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_frame_retain(h: *const IbexPublishedFrame) -> *mut IbexPublishedFrame {
    if h.is_null() {
        return core::ptr::null_mut();
    }
    let cloned = unsafe { (*h).0.clone() };
    Box::into_raw(Box::new(IbexPublishedFrame(cloned)))
}

/// Release one [`PublishedFrame`] handle; when the final handle drops, its backing buffer
/// automatically returns to its [`crate::FrameBufferPool`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_frame_release(h: *mut IbexPublishedFrame) {
    if !h.is_null() {
        unsafe {
            drop(Box::from_raw(h));
        }
    }
}

/// Raw read-only pointer to the frame's published numeric/command bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_frame_ptr(h: *const IbexPublishedFrame) -> *const u8 {
    if h.is_null() {
        return core::ptr::null();
    }
    unsafe { (*h).0.as_ptr() }
}

/// Byte length of the published slice (`used_elems * elem_size`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_frame_byte_len(h: *const IbexPublishedFrame) -> usize {
    if h.is_null() {
        return 0;
    }
    unsafe { (*h).0.byte_len() }
}

/// Number of published elements in the frame.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_frame_used_elems(h: *const IbexPublishedFrame) -> usize {
    if h.is_null() {
        return 0;
    }
    unsafe { (*h).0.used_elems() }
}

/// Discriminant matching `ibex_heap::TypedArrayKind` (`0=u8, 1=i8, 2=u8c, 3=i16, 4=u16, 5=i32, 6=u32, 7=f32, 8=f64`).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_frame_elem_kind(h: *const IbexPublishedFrame) -> u16 {
    if h.is_null() {
        return u16::MAX;
    }
    unsafe { (*h).0.kind() as u16 }
}
