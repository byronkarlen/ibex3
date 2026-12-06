//! Opt-in cross-thread raw shared memory backing (`SharedBacking`) and audited ISA-level
//! 1/2/4/8-byte atomic primitive layer (`LLP 0012`, Option A).
//!
//! Why raw untyped storage + ISA-level `asm!` (never `Box<[AtomicU64]>` + mixed-width
//! `Atomic*::from_ptr` and never `&[u8]` / `&mut [u8]`):
//! - ECMAScript `SharedArrayBuffer` permits concurrent overlapping accesses of differing widths
//!   (e.g. `Uint8Array` / `DataView` racing `Int32Array` / `BigInt64Array`).
//! - Rust's C++20-derived `core::sync::atomic` model declares unsynchronized mixed-size atomic
//!   accesses Undefined Behavior.
//! - Allocating untyped 8-byte-aligned raw storage outside the Rust abstract machine and routing
//!   every 1/2/4/8-byte load, store, RMW, and racy byte copy through audited `aarch64`/`x86_64`
//!   hardware atomic instructions establishes an honest machine-level contract (documented in
//!   `TCB.md` §4.11). Under `cfg(miri)` or non-`aarch64`/non-`x86_64` targets, a single-granularity
//!   `AtomicU64` masked-CAS fallback keeps Miri and portable builds UB-free.
//!
//! @ref LLP 0012#42-untyped-raw-sharedbacking--audited-isa-level-primitive-layer — raw shared backing & ISA atomics

use crate::gc::OutOfMemory;
use core::ptr::NonNull;
use core::sync::atomic::{AtomicU64, Ordering};
use std::alloc::{Layout, alloc_zeroed, dealloc};

static NEXT_BACKING_ID: AtomicU64 = AtomicU64::new(1);

/// Untyped, 8-byte-aligned cross-thread shared byte backing (`SharedArrayBuffer`).
///
/// Holds ONLY raw storage + length + monotonic unique ID (zero `WaiterList` / `Condvar` /
/// host-callback dependencies inside `ibex-heap`).
pub struct SharedBacking {
    ptr: NonNull<u8>,
    byte_len: usize,
    alloc_size: usize,
    id: u64,
}

// SAFETY: `SharedBacking` owns a uniquely-allocated raw memory region whose bytes are accessed
// exclusively through the atomic ISA primitive layer below; never aliased as `&[u8]`/`&mut [u8]`.
unsafe impl Send for SharedBacking {}
unsafe impl Sync for SharedBacking {}

impl core::fmt::Debug for SharedBacking {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("SharedBacking")
            .field("id", &self.id)
            .field("byte_len", &self.byte_len)
            .finish()
    }
}

impl Drop for SharedBacking {
    fn drop(&mut self) {
        let layout = Layout::from_size_align(self.alloc_size, 8)
            .expect("SharedBacking alloc_size was validated at allocation");
        unsafe {
            dealloc(self.ptr.as_ptr(), layout);
        }
    }
}

impl SharedBacking {
    /// Allocate a zero-initialized, 8-byte-aligned untyped shared buffer of `byte_len` bytes.
    pub fn new(byte_len: usize) -> Result<Self, OutOfMemory> {
        // Round up to a positive multiple of 8 bytes (min 8 bytes so zero-length SABs still hold a
        // valid non-null 8-byte-aligned pointer for EPT liveness & portable AtomicU64 alignment).
        let alloc_size = if byte_len == 0 {
            8
        } else {
            byte_len
                .checked_add(7)
                .map(|n| n & !7)
                .ok_or(OutOfMemory)?
        };
        if alloc_size > isize::MAX as usize {
            return Err(OutOfMemory);
        }
        let layout = Layout::from_size_align(alloc_size, 8).map_err(|_| OutOfMemory)?;
        let raw = unsafe { alloc_zeroed(layout) };
        let ptr = NonNull::new(raw).ok_or(OutOfMemory)?;
        let id = NEXT_BACKING_ID.fetch_add(1, Ordering::Relaxed);
        Ok(Self {
            ptr,
            byte_len,
            alloc_size,
            id,
        })
    }

    /// Process-unique monotonic identifier (used by `ibex-shared-mem` waiter table; immune to address reuse).
    #[inline(always)]
    pub fn id(&self) -> u64 {
        self.id
    }

    /// Logical ES2024 `byteLength` of this shared buffer.
    #[inline(always)]
    pub fn byte_len(&self) -> usize {
        self.byte_len
    }

    /// Raw base pointer (always non-null and 8-byte aligned). Must ONLY be paired with
    /// `EPT_KIND_BUFFER_SHARED` and accessed through the atomic primitives in this module.
    #[inline(always)]
    pub fn as_raw_ptr(&self) -> *mut u8 {
        self.ptr.as_ptr()
    }

    #[inline(always)]
    fn check_aligned_range(&self, byte_offset: usize, width: usize) -> Option<*mut u8> {
        debug_assert!(width.is_power_of_two() && width <= 8);
        if (byte_offset & (width - 1)) != 0 {
            return None;
        }
        let end = byte_offset.checked_add(width)?;
        if end > self.byte_len {
            return None;
        }
        Some(unsafe { self.ptr.as_ptr().add(byte_offset) })
    }

    // ---- Bounds-checked Relaxed loads & stores ----

    #[inline(always)]
    pub fn load_relaxed_u8(&self, off: usize) -> Option<u8> {
        let p = self.check_aligned_range(off, 1)?;
        Some(unsafe { raw_load_relaxed_u8(p) })
    }

    #[inline(always)]
    pub fn load_relaxed_u16(&self, off: usize) -> Option<u16> {
        let p = self.check_aligned_range(off, 2)?;
        Some(unsafe { raw_load_relaxed_u16(p) })
    }

    #[inline(always)]
    pub fn load_relaxed_u32(&self, off: usize) -> Option<u32> {
        let p = self.check_aligned_range(off, 4)?;
        Some(unsafe { raw_load_relaxed_u32(p) })
    }

    #[inline(always)]
    pub fn load_relaxed_u64(&self, off: usize) -> Option<u64> {
        let p = self.check_aligned_range(off, 8)?;
        Some(unsafe { raw_load_relaxed_u64(p) })
    }

    #[inline(always)]
    pub fn store_relaxed_u8(&self, off: usize, val: u8) -> bool {
        let Some(p) = self.check_aligned_range(off, 1) else {
            return false;
        };
        unsafe { raw_store_relaxed_u8(p, val) };
        true
    }

    #[inline(always)]
    pub fn store_relaxed_u16(&self, off: usize, val: u16) -> bool {
        let Some(p) = self.check_aligned_range(off, 2) else {
            return false;
        };
        unsafe { raw_store_relaxed_u16(p, val) };
        true
    }

    #[inline(always)]
    pub fn store_relaxed_u32(&self, off: usize, val: u32) -> bool {
        let Some(p) = self.check_aligned_range(off, 4) else {
            return false;
        };
        unsafe { raw_store_relaxed_u32(p, val) };
        true
    }

    #[inline(always)]
    pub fn store_relaxed_u64(&self, off: usize, val: u64) -> bool {
        let Some(p) = self.check_aligned_range(off, 8) else {
            return false;
        };
        unsafe { raw_store_relaxed_u64(p, val) };
        true
    }

    // ---- Bounds-checked SeqCst loads, stores, and RMWs (`Atomics.*`) ----

    #[inline(always)]
    pub fn load_seqcst_u8(&self, off: usize) -> Option<u8> {
        Some(unsafe { raw_load_seqcst_u8(self.check_aligned_range(off, 1)?) })
    }
    #[inline(always)]
    pub fn load_seqcst_u16(&self, off: usize) -> Option<u16> {
        Some(unsafe { raw_load_seqcst_u16(self.check_aligned_range(off, 2)?) })
    }
    #[inline(always)]
    pub fn load_seqcst_u32(&self, off: usize) -> Option<u32> {
        Some(unsafe { raw_load_seqcst_u32(self.check_aligned_range(off, 4)?) })
    }
    #[inline(always)]
    pub fn load_seqcst_u64(&self, off: usize) -> Option<u64> {
        Some(unsafe { raw_load_seqcst_u64(self.check_aligned_range(off, 8)?) })
    }

    #[inline(always)]
    pub fn store_seqcst_u8(&self, off: usize, val: u8) -> bool {
        let Some(p) = self.check_aligned_range(off, 1) else {
            return false;
        };
        unsafe { raw_store_seqcst_u8(p, val) };
        true
    }
    #[inline(always)]
    pub fn store_seqcst_u16(&self, off: usize, val: u16) -> bool {
        let Some(p) = self.check_aligned_range(off, 2) else {
            return false;
        };
        unsafe { raw_store_seqcst_u16(p, val) };
        true
    }
    #[inline(always)]
    pub fn store_seqcst_u32(&self, off: usize, val: u32) -> bool {
        let Some(p) = self.check_aligned_range(off, 4) else {
            return false;
        };
        unsafe { raw_store_seqcst_u32(p, val) };
        true
    }
    #[inline(always)]
    pub fn store_seqcst_u64(&self, off: usize, val: u64) -> bool {
        let Some(p) = self.check_aligned_range(off, 8) else {
            return false;
        };
        unsafe { raw_store_seqcst_u64(p, val) };
        true
    }

    #[inline(always)]
    pub fn rmw_seqcst_u8(&self, off: usize, op: AtomicRmwOp, val: u8) -> Option<u8> {
        Some(unsafe { raw_rmw_seqcst_u8(self.check_aligned_range(off, 1)?, op, val) })
    }
    #[inline(always)]
    pub fn rmw_seqcst_u16(&self, off: usize, op: AtomicRmwOp, val: u16) -> Option<u16> {
        Some(unsafe { raw_rmw_seqcst_u16(self.check_aligned_range(off, 2)?, op, val) })
    }
    #[inline(always)]
    pub fn rmw_seqcst_u32(&self, off: usize, op: AtomicRmwOp, val: u32) -> Option<u32> {
        Some(unsafe { raw_rmw_seqcst_u32(self.check_aligned_range(off, 4)?, op, val) })
    }
    #[inline(always)]
    pub fn rmw_seqcst_u64(&self, off: usize, op: AtomicRmwOp, val: u64) -> Option<u64> {
        Some(unsafe { raw_rmw_seqcst_u64(self.check_aligned_range(off, 8)?, op, val) })
    }

    #[inline(always)]
    pub fn cmpxchg_seqcst_u8(&self, off: usize, expected: u8, replacement: u8) -> Option<u8> {
        Some(unsafe {
            raw_cmpxchg_seqcst_u8(self.check_aligned_range(off, 1)?, expected, replacement)
        })
    }
    #[inline(always)]
    pub fn cmpxchg_seqcst_u16(&self, off: usize, expected: u16, replacement: u16) -> Option<u16> {
        Some(unsafe {
            raw_cmpxchg_seqcst_u16(self.check_aligned_range(off, 2)?, expected, replacement)
        })
    }
    #[inline(always)]
    pub fn cmpxchg_seqcst_u32(&self, off: usize, expected: u32, replacement: u32) -> Option<u32> {
        Some(unsafe {
            raw_cmpxchg_seqcst_u32(self.check_aligned_range(off, 4)?, expected, replacement)
        })
    }
    #[inline(always)]
    pub fn cmpxchg_seqcst_u64(&self, off: usize, expected: u64, replacement: u64) -> Option<u64> {
        Some(unsafe {
            raw_cmpxchg_seqcst_u64(self.check_aligned_range(off, 8)?, expected, replacement)
        })
    }

    // ---- Bounds-checked racy byte copies (never touches Rust non-atomic memcpy) ----

    pub fn read_bytes_relaxed(&self, off: usize, dst: &mut [u8]) -> bool {
        let Some(end) = off.checked_add(dst.len()) else {
            return false;
        };
        if end > self.byte_len {
            return false;
        }
        unsafe { raw_copy_from_shared(self.ptr.as_ptr().add(off), dst.as_mut_ptr(), dst.len()) };
        true
    }

    pub fn write_bytes_relaxed(&self, off: usize, src: &[u8]) -> bool {
        let Some(end) = off.checked_add(src.len()) else {
            return false;
        };
        if end > self.byte_len {
            return false;
        }
        unsafe { raw_copy_to_shared(src.as_ptr(), self.ptr.as_ptr().add(off), src.len()) };
        true
    }

    pub fn fill_bytes_relaxed(&self, off: usize, len: usize, byte: u8) -> bool {
        let Some(end) = off.checked_add(len) else {
            return false;
        };
        if end > self.byte_len {
            return false;
        }
        unsafe { raw_fill_shared(self.ptr.as_ptr().add(off), len, byte) };
        true
    }

    pub fn copy_within_relaxed(&self, src_off: usize, dst_off: usize, len: usize) -> bool {
        let (Some(se), Some(de)) = (src_off.checked_add(len), dst_off.checked_add(len)) else {
            return false;
        };
        if se > self.byte_len || de > self.byte_len {
            return false;
        }
        unsafe {
            raw_copy_shared_to_shared(
                self.ptr.as_ptr().add(src_off),
                self.ptr.as_ptr().add(dst_off),
                len,
            );
        }
        true
    }

    pub fn copy_to_shared_relaxed(
        &self,
        src_off: usize,
        dst: &SharedBacking,
        dst_off: usize,
        len: usize,
    ) -> bool {
        let (Some(se), Some(de)) = (src_off.checked_add(len), dst_off.checked_add(len)) else {
            return false;
        };
        if se > self.byte_len || de > dst.byte_len {
            return false;
        }
        unsafe {
            raw_copy_shared_to_shared(
                self.ptr.as_ptr().add(src_off),
                dst.ptr.as_ptr().add(dst_off),
                len,
            );
        }
        true
    }
}

/// Atomic read-modify-write operation kind for `Atomics.{add, sub, and, or, xor, exchange}`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum AtomicRmwOp {
    Add,
    Sub,
    And,
    Or,
    Xor,
    Exchange,
}

// ============================================================================
// Racy byte-copy helpers built strictly over raw_load_relaxed_u8 / store_u8
// ============================================================================

/// Copy `len` bytes from shared raw memory `src` into private non-shared buffer `dst`.
///
/// # Safety
/// `src..src+len` must lie within a live `SharedBacking`; `dst..dst+len` must be valid writable memory.
#[inline]
pub unsafe fn raw_copy_from_shared(src: *const u8, dst: *mut u8, len: usize) {
    for i in 0..len {
        let b = unsafe { raw_load_relaxed_u8(src.add(i)) };
        unsafe { *dst.add(i) = b };
    }
}

/// Copy `len` bytes from private non-shared buffer `src` into shared raw memory `dst`.
///
/// # Safety
/// `src..src+len` must be valid readable memory; `dst..dst+len` must lie within a live `SharedBacking`.
#[inline]
pub unsafe fn raw_copy_to_shared(src: *const u8, dst: *mut u8, len: usize) {
    for i in 0..len {
        let b = unsafe { *src.add(i) };
        unsafe { raw_store_relaxed_u8(dst.add(i), b) };
    }
}

/// Copy `len` bytes between two (possibly overlapping!) shared raw memory ranges.
///
/// # Safety
/// Both `src..src+len` and `dst..dst+len` must lie within live `SharedBacking` allocations.
#[inline]
pub unsafe fn raw_copy_shared_to_shared(src: *const u8, dst: *mut u8, len: usize) {
    let src_addr = src as usize;
    let dst_addr = dst as usize;
    if dst_addr > src_addr && dst_addr < src_addr.saturating_add(len) {
        let mut i = len;
        while i > 0 {
            i -= 1;
            let b = unsafe { raw_load_relaxed_u8(src.add(i)) };
            unsafe { raw_store_relaxed_u8(dst.add(i), b) };
        }
    } else {
        for i in 0..len {
            let b = unsafe { raw_load_relaxed_u8(src.add(i)) };
            unsafe { raw_store_relaxed_u8(dst.add(i), b) };
        }
    }
}

/// Fill `len` bytes of shared raw memory with `byte` using relaxed atomic byte stores.
///
/// # Safety
/// `dst..dst+len` must lie within a live `SharedBacking`.
#[inline]
pub unsafe fn raw_fill_shared(dst: *mut u8, len: usize, byte: u8) {
    for i in 0..len {
        unsafe { raw_store_relaxed_u8(dst.add(i), byte) };
    }
}

// ============================================================================
// Architecture-specific ISA-level atomic primitive layer (TCB.md §4.11)
// ============================================================================

#[cfg(all(not(miri), target_arch = "aarch64"))]
#[allow(clippy::missing_safety_doc)]
mod isa {
    use super::AtomicRmwOp;
    use core::arch::asm;

    #[inline(always)]
    pub unsafe fn load_relaxed_u8(ptr: *const u8) -> u8 {
        let v: u32;
        unsafe {
            asm!("ldrb {v:w}, [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v as u8
    }

    #[inline(always)]
    pub unsafe fn load_relaxed_u16(ptr: *const u8) -> u16 {
        let v: u32;
        unsafe {
            asm!("ldrh {v:w}, [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v as u16
    }

    #[inline(always)]
    pub unsafe fn load_relaxed_u32(ptr: *const u8) -> u32 {
        let v: u32;
        unsafe {
            asm!("ldr {v:w}, [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v
    }

    #[inline(always)]
    pub unsafe fn load_relaxed_u64(ptr: *const u8) -> u64 {
        let v: u64;
        unsafe {
            asm!("ldr {v:x}, [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v
    }

    #[inline(always)]
    pub unsafe fn store_relaxed_u8(ptr: *mut u8, val: u8) {
        unsafe {
            asm!("strb {v:w}, [{p}]", p = in(reg) ptr, v = in(reg) val as u32, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_relaxed_u16(ptr: *mut u8, val: u16) {
        unsafe {
            asm!("strh {v:w}, [{p}]", p = in(reg) ptr, v = in(reg) val as u32, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_relaxed_u32(ptr: *mut u8, val: u32) {
        unsafe {
            asm!("str {v:w}, [{p}]", p = in(reg) ptr, v = in(reg) val, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_relaxed_u64(ptr: *mut u8, val: u64) {
        unsafe {
            asm!("str {v:x}, [{p}]", p = in(reg) ptr, v = in(reg) val, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn load_seqcst_u8(ptr: *const u8) -> u8 {
        let v: u32;
        unsafe {
            asm!("ldarb {v:w}, [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v as u8
    }

    #[inline(always)]
    pub unsafe fn load_seqcst_u16(ptr: *const u8) -> u16 {
        let v: u32;
        unsafe {
            asm!("ldarh {v:w}, [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v as u16
    }

    #[inline(always)]
    pub unsafe fn load_seqcst_u32(ptr: *const u8) -> u32 {
        let v: u32;
        unsafe {
            asm!("ldar {v:w}, [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v
    }

    #[inline(always)]
    pub unsafe fn load_seqcst_u64(ptr: *const u8) -> u64 {
        let v: u64;
        unsafe {
            asm!("ldar {v:x}, [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v
    }

    #[inline(always)]
    pub unsafe fn store_seqcst_u8(ptr: *mut u8, val: u8) {
        unsafe {
            asm!("stlrb {v:w}, [{p}]", p = in(reg) ptr, v = in(reg) val as u32, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_seqcst_u16(ptr: *mut u8, val: u16) {
        unsafe {
            asm!("stlrh {v:w}, [{p}]", p = in(reg) ptr, v = in(reg) val as u32, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_seqcst_u32(ptr: *mut u8, val: u32) {
        unsafe {
            asm!("stlr {v:w}, [{p}]", p = in(reg) ptr, v = in(reg) val, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_seqcst_u64(ptr: *mut u8, val: u64) {
        unsafe {
            asm!("stlr {v:x}, [{p}]", p = in(reg) ptr, v = in(reg) val, options(nostack, preserves_flags));
        }
    }

    macro_rules! aarch64_rmw_w {
        ($fn_name:ident, $ty:ty, $ld:literal, $st:literal) => {
            #[inline(always)]
            pub unsafe fn $fn_name(ptr: *mut u8, op: AtomicRmwOp, val: $ty) -> $ty {
                let v = val as u32;
                let old: u32;
                let _next: u32;
                let _status: u32;
                unsafe {
                    match op {
                        AtomicRmwOp::Add => asm!(
                            "2:",
                            concat!($ld, " {old:w}, [{p}]"),
                            "add {next:w}, {old:w}, {v:w}",
                            concat!($st, " {st:w}, {next:w}, [{p}]"),
                            "cbnz {st:w}, 2b",
                            p = in(reg) ptr, v = in(reg) v,
                            old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                            options(nostack)
                        ),
                        AtomicRmwOp::Sub => asm!(
                            "2:",
                            concat!($ld, " {old:w}, [{p}]"),
                            "sub {next:w}, {old:w}, {v:w}",
                            concat!($st, " {st:w}, {next:w}, [{p}]"),
                            "cbnz {st:w}, 2b",
                            p = in(reg) ptr, v = in(reg) v,
                            old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                            options(nostack)
                        ),
                        AtomicRmwOp::And => asm!(
                            "2:",
                            concat!($ld, " {old:w}, [{p}]"),
                            "and {next:w}, {old:w}, {v:w}",
                            concat!($st, " {st:w}, {next:w}, [{p}]"),
                            "cbnz {st:w}, 2b",
                            p = in(reg) ptr, v = in(reg) v,
                            old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                            options(nostack)
                        ),
                        AtomicRmwOp::Or => asm!(
                            "2:",
                            concat!($ld, " {old:w}, [{p}]"),
                            "orr {next:w}, {old:w}, {v:w}",
                            concat!($st, " {st:w}, {next:w}, [{p}]"),
                            "cbnz {st:w}, 2b",
                            p = in(reg) ptr, v = in(reg) v,
                            old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                            options(nostack)
                        ),
                        AtomicRmwOp::Xor => asm!(
                            "2:",
                            concat!($ld, " {old:w}, [{p}]"),
                            "eor {next:w}, {old:w}, {v:w}",
                            concat!($st, " {st:w}, {next:w}, [{p}]"),
                            "cbnz {st:w}, 2b",
                            p = in(reg) ptr, v = in(reg) v,
                            old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                            options(nostack)
                        ),
                        AtomicRmwOp::Exchange => asm!(
                            "2:",
                            concat!($ld, " {old:w}, [{p}]"),
                            concat!($st, " {st:w}, {v:w}, [{p}]"),
                            "cbnz {st:w}, 2b",
                            p = in(reg) ptr, v = in(reg) v,
                            old = out(reg) old, st = out(reg) _status,
                            options(nostack)
                        ),
                    }
                }
                old as $ty
            }
        };
    }

    aarch64_rmw_w!(rmw_seqcst_u8, u8, "ldaxrb", "stlxrb");
    aarch64_rmw_w!(rmw_seqcst_u16, u16, "ldaxrh", "stlxrh");
    aarch64_rmw_w!(rmw_seqcst_u32, u32, "ldaxr", "stlxr");

    #[inline(always)]
    pub unsafe fn rmw_seqcst_u64(ptr: *mut u8, op: AtomicRmwOp, val: u64) -> u64 {
        let old: u64;
        let _next: u64;
        let _status: u32;
        unsafe {
            match op {
                AtomicRmwOp::Add => asm!(
                    "2:",
                    "ldaxr {old:x}, [{p}]",
                    "add {next:x}, {old:x}, {v:x}",
                    "stlxr {st:w}, {next:x}, [{p}]",
                    "cbnz {st:w}, 2b",
                    p = in(reg) ptr, v = in(reg) val,
                    old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                    options(nostack)
                ),
                AtomicRmwOp::Sub => asm!(
                    "2:",
                    "ldaxr {old:x}, [{p}]",
                    "sub {next:x}, {old:x}, {v:x}",
                    "stlxr {st:w}, {next:x}, [{p}]",
                    "cbnz {st:w}, 2b",
                    p = in(reg) ptr, v = in(reg) val,
                    old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                    options(nostack)
                ),
                AtomicRmwOp::And => asm!(
                    "2:",
                    "ldaxr {old:x}, [{p}]",
                    "and {next:x}, {old:x}, {v:x}",
                    "stlxr {st:w}, {next:x}, [{p}]",
                    "cbnz {st:w}, 2b",
                    p = in(reg) ptr, v = in(reg) val,
                    old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                    options(nostack)
                ),
                AtomicRmwOp::Or => asm!(
                    "2:",
                    "ldaxr {old:x}, [{p}]",
                    "orr {next:x}, {old:x}, {v:x}",
                    "stlxr {st:w}, {next:x}, [{p}]",
                    "cbnz {st:w}, 2b",
                    p = in(reg) ptr, v = in(reg) val,
                    old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                    options(nostack)
                ),
                AtomicRmwOp::Xor => asm!(
                    "2:",
                    "ldaxr {old:x}, [{p}]",
                    "eor {next:x}, {old:x}, {v:x}",
                    "stlxr {st:w}, {next:x}, [{p}]",
                    "cbnz {st:w}, 2b",
                    p = in(reg) ptr, v = in(reg) val,
                    old = out(reg) old, next = out(reg) _next, st = out(reg) _status,
                    options(nostack)
                ),
                AtomicRmwOp::Exchange => asm!(
                    "2:",
                    "ldaxr {old:x}, [{p}]",
                    "stlxr {st:w}, {v:x}, [{p}]",
                    "cbnz {st:w}, 2b",
                    p = in(reg) ptr, v = in(reg) val,
                    old = out(reg) old, st = out(reg) _status,
                    options(nostack)
                ),
            }
        }
        old
    }

    macro_rules! aarch64_cmpxchg_w {
        ($fn_name:ident, $ty:ty, $ld:literal, $st:literal) => {
            #[inline(always)]
            pub unsafe fn $fn_name(ptr: *mut u8, expected: $ty, replacement: $ty) -> $ty {
                let old: u32;
                let _status: u32;
                unsafe {
                    asm!(
                        "2:",
                        concat!($ld, " {old:w}, [{p}]"),
                        "cmp {old:w}, {exp:w}",
                        "b.ne 3f",
                        concat!($st, " {st:w}, {rep:w}, [{p}]"),
                        "cbnz {st:w}, 2b",
                        "b 4f",
                        "3:",
                        "clrex",
                        "4:",
                        p = in(reg) ptr,
                        exp = in(reg) expected as u32,
                        rep = in(reg) replacement as u32,
                        old = out(reg) old,
                        st = out(reg) _status,
                        options(nostack)
                    );
                }
                old as $ty
            }
        };
    }

    aarch64_cmpxchg_w!(cmpxchg_seqcst_u8, u8, "ldaxrb", "stlxrb");
    aarch64_cmpxchg_w!(cmpxchg_seqcst_u16, u16, "ldaxrh", "stlxrh");
    aarch64_cmpxchg_w!(cmpxchg_seqcst_u32, u32, "ldaxr", "stlxr");

    #[inline(always)]
    pub unsafe fn cmpxchg_seqcst_u64(ptr: *mut u8, expected: u64, replacement: u64) -> u64 {
        let old: u64;
        let _status: u32;
        unsafe {
            asm!(
                "2:",
                "ldaxr {old:x}, [{p}]",
                "cmp {old:x}, {exp:x}",
                "b.ne 3f",
                "stlxr {st:w}, {rep:x}, [{p}]",
                "cbnz {st:w}, 2b",
                "b 4f",
                "3:",
                "clrex",
                "4:",
                p = in(reg) ptr,
                exp = in(reg) expected,
                rep = in(reg) replacement,
                old = out(reg) old,
                st = out(reg) _status,
                options(nostack)
            );
        }
        old
    }
}

#[cfg(all(not(miri), target_arch = "x86_64"))]
#[allow(clippy::missing_safety_doc)]
mod isa {
    use super::AtomicRmwOp;
    use core::arch::asm;

    #[inline(always)]
    pub unsafe fn load_relaxed_u8(ptr: *const u8) -> u8 {
        let v: u8;
        unsafe {
            asm!("mov {v}, byte ptr [{p}]", p = in(reg) ptr, v = out(reg_byte) v, options(nostack, preserves_flags));
        }
        v
    }

    #[inline(always)]
    pub unsafe fn load_relaxed_u16(ptr: *const u8) -> u16 {
        let v: u16;
        unsafe {
            asm!("mov {v:x}, word ptr [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v
    }

    #[inline(always)]
    pub unsafe fn load_relaxed_u32(ptr: *const u8) -> u32 {
        let v: u32;
        unsafe {
            asm!("mov {v:e}, dword ptr [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v
    }

    #[inline(always)]
    pub unsafe fn load_relaxed_u64(ptr: *const u8) -> u64 {
        let v: u64;
        unsafe {
            asm!("mov {v:r}, qword ptr [{p}]", p = in(reg) ptr, v = out(reg) v, options(nostack, preserves_flags));
        }
        v
    }

    #[inline(always)]
    pub unsafe fn store_relaxed_u8(ptr: *mut u8, val: u8) {
        unsafe {
            asm!("mov byte ptr [{p}], {v}", p = in(reg) ptr, v = in(reg_byte) val, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_relaxed_u16(ptr: *mut u8, val: u16) {
        unsafe {
            asm!("mov word ptr [{p}], {v:x}", p = in(reg) ptr, v = in(reg) val, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_relaxed_u32(ptr: *mut u8, val: u32) {
        unsafe {
            asm!("mov dword ptr [{p}], {v:e}", p = in(reg) ptr, v = in(reg) val, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn store_relaxed_u64(ptr: *mut u8, val: u64) {
        unsafe {
            asm!("mov qword ptr [{p}], {v:r}", p = in(reg) ptr, v = in(reg) val, options(nostack, preserves_flags));
        }
    }

    #[inline(always)]
    pub unsafe fn load_seqcst_u8(ptr: *const u8) -> u8 {
        unsafe { load_relaxed_u8(ptr) }
    }
    #[inline(always)]
    pub unsafe fn load_seqcst_u16(ptr: *const u8) -> u16 {
        unsafe { load_relaxed_u16(ptr) }
    }
    #[inline(always)]
    pub unsafe fn load_seqcst_u32(ptr: *const u8) -> u32 {
        unsafe { load_relaxed_u32(ptr) }
    }
    #[inline(always)]
    pub unsafe fn load_seqcst_u64(ptr: *const u8) -> u64 {
        unsafe { load_relaxed_u64(ptr) }
    }

    #[inline(always)]
    pub unsafe fn store_seqcst_u8(ptr: *mut u8, mut val: u8) {
        unsafe {
            asm!("xchg byte ptr [{p}], {v}", p = in(reg) ptr, v = inout(reg_byte) val, options(nostack, preserves_flags));
        }
        let _ = val;
    }

    #[inline(always)]
    pub unsafe fn store_seqcst_u16(ptr: *mut u8, mut val: u16) {
        unsafe {
            asm!("xchg word ptr [{p}], {v:x}", p = in(reg) ptr, v = inout(reg) val, options(nostack, preserves_flags));
        }
        let _ = val;
    }

    #[inline(always)]
    pub unsafe fn store_seqcst_u32(ptr: *mut u8, mut val: u32) {
        unsafe {
            asm!("xchg dword ptr [{p}], {v:e}", p = in(reg) ptr, v = inout(reg) val, options(nostack, preserves_flags));
        }
        let _ = val;
    }

    #[inline(always)]
    pub unsafe fn store_seqcst_u64(ptr: *mut u8, mut val: u64) {
        unsafe {
            asm!("xchg qword ptr [{p}], {v:r}", p = in(reg) ptr, v = inout(reg) val, options(nostack, preserves_flags));
        }
        let _ = val;
    }

    #[inline(always)]
    pub unsafe fn cmpxchg_seqcst_u8(ptr: *mut u8, mut expected: u8, replacement: u8) -> u8 {
        unsafe {
            asm!(
                "lock cmpxchg byte ptr [{p}], {rep}",
                p = in(reg) ptr,
                rep = in(reg_byte) replacement,
                inout("al") expected,
                options(nostack)
            );
        }
        expected
    }

    #[inline(always)]
    pub unsafe fn cmpxchg_seqcst_u16(ptr: *mut u8, mut expected: u16, replacement: u16) -> u16 {
        unsafe {
            asm!(
                "lock cmpxchg word ptr [{p}], {rep:x}",
                p = in(reg) ptr,
                rep = in(reg) replacement,
                inout("ax") expected,
                options(nostack)
            );
        }
        expected
    }

    #[inline(always)]
    pub unsafe fn cmpxchg_seqcst_u32(ptr: *mut u8, mut expected: u32, replacement: u32) -> u32 {
        unsafe {
            asm!(
                "lock cmpxchg dword ptr [{p}], {rep:e}",
                p = in(reg) ptr,
                rep = in(reg) replacement,
                inout("eax") expected,
                options(nostack)
            );
        }
        expected
    }

    #[inline(always)]
    pub unsafe fn cmpxchg_seqcst_u64(ptr: *mut u8, mut expected: u64, replacement: u64) -> u64 {
        unsafe {
            asm!(
                "lock cmpxchg qword ptr [{p}], {rep:r}",
                p = in(reg) ptr,
                rep = in(reg) replacement,
                inout("rax") expected,
                options(nostack)
            );
        }
        expected
    }

    #[inline(always)]
    pub unsafe fn rmw_seqcst_u8(ptr: *mut u8, op: AtomicRmwOp, val: u8) -> u8 {
        match op {
            AtomicRmwOp::Add => {
                let mut v = val;
                unsafe { asm!("lock xadd byte ptr [{p}], {v}", p = in(reg) ptr, v = inout(reg_byte) v, options(nostack)); }
                v
            }
            AtomicRmwOp::Sub => {
                let mut v = 0u8.wrapping_sub(val);
                unsafe { asm!("lock xadd byte ptr [{p}], {v}", p = in(reg) ptr, v = inout(reg_byte) v, options(nostack)); }
                v
            }
            AtomicRmwOp::Exchange => {
                let mut v = val;
                unsafe { asm!("xchg byte ptr [{p}], {v}", p = in(reg) ptr, v = inout(reg_byte) v, options(nostack, preserves_flags)); }
                v
            }
            AtomicRmwOp::And | AtomicRmwOp::Or | AtomicRmwOp::Xor => {
                let mut cur = unsafe { load_relaxed_u8(ptr) };
                loop {
                    let next = match op {
                        AtomicRmwOp::And => cur & val,
                        AtomicRmwOp::Or => cur | val,
                        AtomicRmwOp::Xor => cur ^ val,
                        _ => unreachable!(),
                    };
                    let prev = unsafe { cmpxchg_seqcst_u8(ptr, cur, next) };
                    if prev == cur {
                        return cur;
                    }
                    cur = prev;
                }
            }
        }
    }

    #[inline(always)]
    pub unsafe fn rmw_seqcst_u16(ptr: *mut u8, op: AtomicRmwOp, val: u16) -> u16 {
        match op {
            AtomicRmwOp::Add => {
                let mut v = val;
                unsafe { asm!("lock xadd word ptr [{p}], {v:x}", p = in(reg) ptr, v = inout(reg) v, options(nostack)); }
                v
            }
            AtomicRmwOp::Sub => {
                let mut v = 0u16.wrapping_sub(val);
                unsafe { asm!("lock xadd word ptr [{p}], {v:x}", p = in(reg) ptr, v = inout(reg) v, options(nostack)); }
                v
            }
            AtomicRmwOp::Exchange => {
                let mut v = val;
                unsafe { asm!("xchg word ptr [{p}], {v:x}", p = in(reg) ptr, v = inout(reg) v, options(nostack, preserves_flags)); }
                v
            }
            AtomicRmwOp::And | AtomicRmwOp::Or | AtomicRmwOp::Xor => {
                let mut cur = unsafe { load_relaxed_u16(ptr) };
                loop {
                    let next = match op {
                        AtomicRmwOp::And => cur & val,
                        AtomicRmwOp::Or => cur | val,
                        AtomicRmwOp::Xor => cur ^ val,
                        _ => unreachable!(),
                    };
                    let prev = unsafe { cmpxchg_seqcst_u16(ptr, cur, next) };
                    if prev == cur {
                        return cur;
                    }
                    cur = prev;
                }
            }
        }
    }

    #[inline(always)]
    pub unsafe fn rmw_seqcst_u32(ptr: *mut u8, op: AtomicRmwOp, val: u32) -> u32 {
        match op {
            AtomicRmwOp::Add => {
                let mut v = val;
                unsafe { asm!("lock xadd dword ptr [{p}], {v:e}", p = in(reg) ptr, v = inout(reg) v, options(nostack)); }
                v
            }
            AtomicRmwOp::Sub => {
                let mut v = 0u32.wrapping_sub(val);
                unsafe { asm!("lock xadd dword ptr [{p}], {v:e}", p = in(reg) ptr, v = inout(reg) v, options(nostack)); }
                v
            }
            AtomicRmwOp::Exchange => {
                let mut v = val;
                unsafe { asm!("xchg dword ptr [{p}], {v:e}", p = in(reg) ptr, v = inout(reg) v, options(nostack, preserves_flags)); }
                v
            }
            AtomicRmwOp::And | AtomicRmwOp::Or | AtomicRmwOp::Xor => {
                let mut cur = unsafe { load_relaxed_u32(ptr) };
                loop {
                    let next = match op {
                        AtomicRmwOp::And => cur & val,
                        AtomicRmwOp::Or => cur | val,
                        AtomicRmwOp::Xor => cur ^ val,
                        _ => unreachable!(),
                    };
                    let prev = unsafe { cmpxchg_seqcst_u32(ptr, cur, next) };
                    if prev == cur {
                        return cur;
                    }
                    cur = prev;
                }
            }
        }
    }

    #[inline(always)]
    pub unsafe fn rmw_seqcst_u64(ptr: *mut u8, op: AtomicRmwOp, val: u64) -> u64 {
        match op {
            AtomicRmwOp::Add => {
                let mut v = val;
                unsafe { asm!("lock xadd qword ptr [{p}], {v:r}", p = in(reg) ptr, v = inout(reg) v, options(nostack)); }
                v
            }
            AtomicRmwOp::Sub => {
                let mut v = 0u64.wrapping_sub(val);
                unsafe { asm!("lock xadd qword ptr [{p}], {v:r}", p = in(reg) ptr, v = inout(reg) v, options(nostack)); }
                v
            }
            AtomicRmwOp::Exchange => {
                let mut v = val;
                unsafe { asm!("xchg qword ptr [{p}], {v:r}", p = in(reg) ptr, v = inout(reg) v, options(nostack, preserves_flags)); }
                v
            }
            AtomicRmwOp::And | AtomicRmwOp::Or | AtomicRmwOp::Xor => {
                let mut cur = unsafe { load_relaxed_u64(ptr) };
                loop {
                    let next = match op {
                        AtomicRmwOp::And => cur & val,
                        AtomicRmwOp::Or => cur | val,
                        AtomicRmwOp::Xor => cur ^ val,
                        _ => unreachable!(),
                    };
                    let prev = unsafe { cmpxchg_seqcst_u64(ptr, cur, next) };
                    if prev == cur {
                        return cur;
                    }
                    cur = prev;
                }
            }
        }
    }
}

/// Portable & Miri-clean single-granularity `AtomicU64` masked-CAS fallback.
/// Guarantees every access uses the exact same 8-byte atomic width (zero mixed-size Rust UB).
#[cfg(not(all(not(miri), any(target_arch = "aarch64", target_arch = "x86_64"))))]
#[allow(clippy::missing_safety_doc)]
mod isa {
    use super::AtomicRmwOp;
    use core::sync::atomic::{AtomicU64, Ordering};

    #[inline(always)]
    unsafe fn word_and_shift(ptr: *const u8) -> (&'static AtomicU64, u32) {
        let addr = ptr as usize;
        let aligned_addr = addr & !7;
        let shift = ((addr & 7) * 8) as u32;
        let delta = addr - aligned_addr;
        // Preserve pointer provenance via `wrapping_sub` on the original pointer!
        let word_ptr = ptr.wrapping_sub(delta) as *const AtomicU64;
        (unsafe { &*word_ptr }, shift)
    }

    #[inline(always)]
    unsafe fn sub_load(ptr: *const u8, mask: u64, ord: Ordering) -> u64 {
        let (word, shift) = unsafe { word_and_shift(ptr) };
        (word.load(ord) >> shift) & mask
    }

    #[inline(always)]
    unsafe fn sub_store(ptr: *mut u8, mask: u64, val: u64, ord: Ordering) {
        let (word, shift) = unsafe { word_and_shift(ptr as *const u8) };
        let shifted_mask = mask << shift;
        let shifted_val = (val & mask) << shift;
        let mut cur = word.load(Ordering::Relaxed);
        loop {
            let next = (cur & !shifted_mask) | shifted_val;
            match word.compare_exchange_weak(cur, next, ord, Ordering::Relaxed) {
                Ok(_) => return,
                Err(actual) => cur = actual,
            }
        }
    }

    #[inline(always)]
    unsafe fn sub_rmw(ptr: *mut u8, mask: u64, op: AtomicRmwOp, val: u64) -> u64 {
        let (word, shift) = unsafe { word_and_shift(ptr as *const u8) };
        let shifted_mask = mask << shift;
        let mut cur = word.load(Ordering::Relaxed);
        loop {
            let old = (cur >> shift) & mask;
            let new_field = match op {
                AtomicRmwOp::Add => old.wrapping_add(val) & mask,
                AtomicRmwOp::Sub => old.wrapping_sub(val) & mask,
                AtomicRmwOp::And => (old & val) & mask,
                AtomicRmwOp::Or => (old | val) & mask,
                AtomicRmwOp::Xor => (old ^ val) & mask,
                AtomicRmwOp::Exchange => val & mask,
            };
            let next = (cur & !shifted_mask) | (new_field << shift);
            match word.compare_exchange_weak(cur, next, Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => return old,
                Err(actual) => cur = actual,
            }
        }
    }

    #[inline(always)]
    unsafe fn sub_cmpxchg(ptr: *mut u8, mask: u64, expected: u64, replacement: u64) -> u64 {
        let (word, shift) = unsafe { word_and_shift(ptr as *const u8) };
        let shifted_mask = mask << shift;
        let mut cur = word.load(Ordering::SeqCst);
        loop {
            let old = (cur >> shift) & mask;
            if old != (expected & mask) {
                return old;
            }
            let next = (cur & !shifted_mask) | ((replacement & mask) << shift);
            match word.compare_exchange_weak(cur, next, Ordering::SeqCst, Ordering::SeqCst) {
                Ok(_) => return old,
                Err(actual) => cur = actual,
            }
        }
    }

    pub unsafe fn load_relaxed_u8(p: *const u8) -> u8 { unsafe { sub_load(p, 0xff, Ordering::Relaxed) as u8 } }
    pub unsafe fn load_relaxed_u16(p: *const u8) -> u16 { unsafe { sub_load(p, 0xffff, Ordering::Relaxed) as u16 } }
    pub unsafe fn load_relaxed_u32(p: *const u8) -> u32 { unsafe { sub_load(p, 0xffff_ffff, Ordering::Relaxed) as u32 } }
    pub unsafe fn load_relaxed_u64(p: *const u8) -> u64 { unsafe { (*(p as *const AtomicU64)).load(Ordering::Relaxed) } }

    pub unsafe fn store_relaxed_u8(p: *mut u8, v: u8) { unsafe { sub_store(p, 0xff, v as u64, Ordering::Relaxed) } }
    pub unsafe fn store_relaxed_u16(p: *mut u8, v: u16) { unsafe { sub_store(p, 0xffff, v as u64, Ordering::Relaxed) } }
    pub unsafe fn store_relaxed_u32(p: *mut u8, v: u32) { unsafe { sub_store(p, 0xffff_ffff, v as u64, Ordering::Relaxed) } }
    pub unsafe fn store_relaxed_u64(p: *mut u8, v: u64) { unsafe { (*(p as *const AtomicU64)).store(v, Ordering::Relaxed) } }

    pub unsafe fn load_seqcst_u8(p: *const u8) -> u8 { unsafe { sub_load(p, 0xff, Ordering::SeqCst) as u8 } }
    pub unsafe fn load_seqcst_u16(p: *const u8) -> u16 { unsafe { sub_load(p, 0xffff, Ordering::SeqCst) as u16 } }
    pub unsafe fn load_seqcst_u32(p: *const u8) -> u32 { unsafe { sub_load(p, 0xffff_ffff, Ordering::SeqCst) as u32 } }
    pub unsafe fn load_seqcst_u64(p: *const u8) -> u64 { unsafe { (*(p as *const AtomicU64)).load(Ordering::SeqCst) } }

    pub unsafe fn store_seqcst_u8(p: *mut u8, v: u8) { unsafe { sub_store(p, 0xff, v as u64, Ordering::SeqCst) } }
    pub unsafe fn store_seqcst_u16(p: *mut u8, v: u16) { unsafe { sub_store(p, 0xffff, v as u64, Ordering::SeqCst) } }
    pub unsafe fn store_seqcst_u32(p: *mut u8, v: u32) { unsafe { sub_store(p, 0xffff_ffff, v as u64, Ordering::SeqCst) } }
    pub unsafe fn store_seqcst_u64(p: *mut u8, v: u64) { unsafe { (*(p as *const AtomicU64)).store(v, Ordering::SeqCst) } }

    pub unsafe fn rmw_seqcst_u8(p: *mut u8, op: AtomicRmwOp, v: u8) -> u8 { unsafe { sub_rmw(p, 0xff, op, v as u64) as u8 } }
    pub unsafe fn rmw_seqcst_u16(p: *mut u8, op: AtomicRmwOp, v: u16) -> u16 { unsafe { sub_rmw(p, 0xffff, op, v as u64) as u16 } }
    pub unsafe fn rmw_seqcst_u32(p: *mut u8, op: AtomicRmwOp, v: u32) -> u32 { unsafe { sub_rmw(p, 0xffff_ffff, op, v as u64) as u32 } }
    pub unsafe fn rmw_seqcst_u64(p: *mut u8, op: AtomicRmwOp, v: u64) -> u64 {
        let a = unsafe { &*(p as *const AtomicU64) };
        match op {
            AtomicRmwOp::Add => a.fetch_add(v, Ordering::SeqCst),
            AtomicRmwOp::Sub => a.fetch_sub(v, Ordering::SeqCst),
            AtomicRmwOp::And => a.fetch_and(v, Ordering::SeqCst),
            AtomicRmwOp::Or => a.fetch_or(v, Ordering::SeqCst),
            AtomicRmwOp::Xor => a.fetch_xor(v, Ordering::SeqCst),
            AtomicRmwOp::Exchange => a.swap(v, Ordering::SeqCst),
        }
    }

    pub unsafe fn cmpxchg_seqcst_u8(p: *mut u8, e: u8, r: u8) -> u8 { unsafe { sub_cmpxchg(p, 0xff, e as u64, r as u64) as u8 } }
    pub unsafe fn cmpxchg_seqcst_u16(p: *mut u8, e: u16, r: u16) -> u16 { unsafe { sub_cmpxchg(p, 0xffff, e as u64, r as u64) as u16 } }
    pub unsafe fn cmpxchg_seqcst_u32(p: *mut u8, e: u32, r: u32) -> u32 { unsafe { sub_cmpxchg(p, 0xffff_ffff, e as u64, r as u64) as u32 } }
    pub unsafe fn cmpxchg_seqcst_u64(p: *mut u8, e: u64, r: u64) -> u64 {
        let a = unsafe { &*(p as *const AtomicU64) };
        match a.compare_exchange(e, r, Ordering::SeqCst, Ordering::SeqCst) {
            Ok(v) | Err(v) => v,
        }
    }
}

pub use isa::{
    cmpxchg_seqcst_u8 as raw_cmpxchg_seqcst_u8,
    cmpxchg_seqcst_u16 as raw_cmpxchg_seqcst_u16,
    cmpxchg_seqcst_u32 as raw_cmpxchg_seqcst_u32,
    cmpxchg_seqcst_u64 as raw_cmpxchg_seqcst_u64,
    load_relaxed_u8 as raw_load_relaxed_u8,
    load_relaxed_u16 as raw_load_relaxed_u16,
    load_relaxed_u32 as raw_load_relaxed_u32,
    load_relaxed_u64 as raw_load_relaxed_u64,
    load_seqcst_u8 as raw_load_seqcst_u8,
    load_seqcst_u16 as raw_load_seqcst_u16,
    load_seqcst_u32 as raw_load_seqcst_u32,
    load_seqcst_u64 as raw_load_seqcst_u64,
    rmw_seqcst_u8 as raw_rmw_seqcst_u8,
    rmw_seqcst_u16 as raw_rmw_seqcst_u16,
    rmw_seqcst_u32 as raw_rmw_seqcst_u32,
    rmw_seqcst_u64 as raw_rmw_seqcst_u64,
    store_relaxed_u8 as raw_store_relaxed_u8,
    store_relaxed_u16 as raw_store_relaxed_u16,
    store_relaxed_u32 as raw_store_relaxed_u32,
    store_relaxed_u64 as raw_store_relaxed_u64,
    store_seqcst_u8 as raw_store_seqcst_u8,
    store_seqcst_u16 as raw_store_seqcst_u16,
    store_seqcst_u32 as raw_store_seqcst_u32,
    store_seqcst_u64 as raw_store_seqcst_u64,
};

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Arc;

    #[test]
    fn isa_primitives_all_widths_and_bounds() {
        let b = SharedBacking::new(32).unwrap();
        assert_eq!(b.byte_len(), 32);
        assert_eq!(b.as_raw_ptr() as usize & 7, 0);

        // u8 RMW & CAS
        assert!(b.store_seqcst_u8(3, 0x10));
        assert_eq!(b.rmw_seqcst_u8(3, AtomicRmwOp::Add, 0x05), Some(0x10));
        assert_eq!(b.rmw_seqcst_u8(3, AtomicRmwOp::Sub, 0x02), Some(0x15));
        assert_eq!(b.rmw_seqcst_u8(3, AtomicRmwOp::Or, 0x80), Some(0x13));
        assert_eq!(b.rmw_seqcst_u8(3, AtomicRmwOp::And, 0x8f), Some(0x93));
        assert_eq!(b.rmw_seqcst_u8(3, AtomicRmwOp::Xor, 0xff), Some(0x83));
        assert_eq!(b.rmw_seqcst_u8(3, AtomicRmwOp::Exchange, 0x42), Some(0x7c));
        assert_eq!(b.cmpxchg_seqcst_u8(3, 0x41, 0x99), Some(0x42));
        assert_eq!(b.cmpxchg_seqcst_u8(3, 0x42, 0x99), Some(0x42));
        assert_eq!(b.load_seqcst_u8(3), Some(0x99));

        // u16, u32, u64 RMW & CAS + alignment rejection
        assert_eq!(b.load_seqcst_u16(1), None);
        assert_eq!(b.load_seqcst_u32(2), None);
        assert_eq!(b.load_seqcst_u64(4), None);
        assert_eq!(b.load_seqcst_u64(32), None);

        assert!(b.store_seqcst_u16(4, 1000));
        assert_eq!(b.rmw_seqcst_u16(4, AtomicRmwOp::Add, 234), Some(1000));
        assert_eq!(b.cmpxchg_seqcst_u16(4, 1234, 5678), Some(1234));
        assert_eq!(b.load_relaxed_u16(4), Some(5678));

        assert!(b.store_seqcst_u32(8, 0x1234_5678));
        assert_eq!(b.rmw_seqcst_u32(8, AtomicRmwOp::Xor, 0xffff_0000), Some(0x1234_5678));
        assert_eq!(b.cmpxchg_seqcst_u32(8, 0xedcb_5678, 77), Some(0xedcb_5678));
        assert_eq!(b.load_seqcst_u32(8), Some(77));

        assert!(b.store_seqcst_u64(16, 0x0102_0304_0506_0708));
        assert_eq!(b.rmw_seqcst_u64(16, AtomicRmwOp::Add, 1), Some(0x0102_0304_0506_0708));
        assert_eq!(b.cmpxchg_seqcst_u64(16, 0x0102_0304_0506_0709, 42), Some(0x0102_0304_0506_0709));
        assert_eq!(b.load_seqcst_u64(16), Some(42));

        // Overlapping copy_within
        assert!(b.write_bytes_relaxed(0, b"abcdefgh"));
        assert!(b.copy_within_relaxed(0, 2, 6));
        let mut out = [0u8; 8];
        assert!(b.read_bytes_relaxed(0, &mut out));
        assert_eq!(&out, b"ababcdef");
    }

    #[test]
    fn multithread_mixed_width_and_rmw_stress() {
        let backing = Arc::new(SharedBacking::new(64).unwrap());
        let threads = 4usize;
        let iters = 25_000u32;
        let mut handles = Vec::new();
        for tid in 0..threads {
            let b = Arc::clone(&backing);
            handles.push(std::thread::spawn(move || {
                for i in 0..iters {
                    b.rmw_seqcst_u32(0, AtomicRmwOp::Add, 1);
                    b.rmw_seqcst_u64(8, AtomicRmwOp::Add, 1);
                    // Concurrent mixed-width writes on bytes [16..24] (ES2024 legal!)
                    if tid % 2 == 0 {
                        b.store_relaxed_u32(16, i);
                    } else {
                        b.store_relaxed_u8(16 + (i as usize & 3), (i & 0xff) as u8);
                        let _ = b.load_relaxed_u64(16);
                    }
                }
            }));
        }
        for h in handles {
            h.join().unwrap();
        }
        assert_eq!(backing.load_seqcst_u32(0), Some((threads as u32) * iters));
        assert_eq!(backing.load_seqcst_u64(8), Some((threads as u64) * (iters as u64)));
    }
}
