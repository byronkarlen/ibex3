//! Kernel-owned External Pointer Table (EPT) (`LLP 0014` `T1b` cage containment).
//!
//! Eliminates raw native host pointers (`data_ptr`) from all guest-cage cells
//! (`StringExternalCell`, `ArrayBufferCell`, `TypedArrayCell`, `BigIntCell`). Cage cells store
//! only an opaque 32-bit `ept_handle`:
//! - `0`: null / detached / empty
//! - `1 ..= 0x7fff_ffff`: GC-managed EPT entry at `gc_entries[(handle - 1) as usize]`
//! - `0x8000_0000 | idx`: turn-local O(1)-reset `HostArena` / borrowed-seam entry at `arena_entries[idx]`
//!
//! Every lookup validates bounds, non-null pointer, and `EptKind` tag, and returns BOTH
//! pointer and kernel-owned `byte_len` so cage-resident offsets/lengths are always clamped
//! against kernel truth.
//!
//! @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — External Pointer Table

use core::ptr::null_mut;

pub use crate::ept_core::{
    EPT_ARENA_BIT, EPT_FLAG_BORROWED, EPT_GEN_MASK, EPT_GEN_SHIFT, EPT_INDEX_MASK,
    EPT_KIND_BIGINT, EPT_KIND_BUFFER, EPT_KIND_BUFFER_RO, EPT_KIND_BUFFER_SHARED, EPT_KIND_EMPTY,
    EPT_KIND_STRING,
};
use crate::ept_core::{
    ept_arena_handle, ept_check_subslice_bounds, ept_decode_handle, ept_entry_generation,
    ept_entry_is_borrowed, ept_entry_is_live_kind, ept_entry_kind, ept_gc_handle,
    ept_next_nonzero_gen, ept_pack_arena_tag_flags, ept_pack_clear_tag_flags,
    ept_pack_gc_tag_flags, ept_validate_buffer_any_slot, ept_validate_buffer_ro_slot,
    ept_validate_mut_kind, ept_validate_slice_kind, ept_validate_slot,
};

/// Single 16-byte (on 64-bit) `#[repr(C)]` EPT slot shared verbatim between Rust (`ibex-heap`) and C (`dispatch_abi.h`).
#[repr(C)]
#[derive(Copy, Clone, Debug)]
pub struct EptEntry {
    pub ptr: *mut u8,
    pub byte_len: u32,
    /// Low 8 bits = `EPT_KIND_*`; bit 8 = `EPT_FLAG_BORROWED`; bits 16..24 = 8-bit generation (`1..=255`).
    pub tag_flags: u32,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<EptEntry>() == 16);

impl EptEntry {
    pub const EMPTY: Self = Self {
        ptr: null_mut(),
        byte_len: 0,
        tag_flags: EPT_KIND_EMPTY,
    };

    #[inline(always)]
    pub const fn kind(self) -> u32 {
        ept_entry_kind(self.tag_flags)
    }

    #[inline(always)]
    pub const fn generation(self) -> u32 {
        ept_entry_generation(self.tag_flags)
    }

    #[inline(always)]
    pub const fn is_live_kind(self, expected_kind: u32) -> bool {
        ept_entry_is_live_kind(!self.ptr.is_null(), self.tag_flags, expected_kind)
    }
}

/// Kernel-owned External Pointer Table kept completely outside the guest VA cage.
#[derive(Default)]
pub struct ExternalPointerTable {
    gc_entries: Vec<EptEntry>,
    arena_entries: Vec<EptEntry>,
}

impl ExternalPointerTable {
    #[inline]
    pub fn new() -> Self {
        Self::default()
    }

    #[inline(always)]
    pub const fn gc_handle(ext_id: u32, generation: u32) -> u32 {
        ept_gc_handle(ext_id, generation)
    }

    #[inline(always)]
    const fn next_nonzero_gen(prev_tag_flags: u32) -> u32 {
        ept_next_nonzero_gen(prev_tag_flags)
    }

    /// Register or update a GC-managed external slot `ext_id` and return its generation-tagged non-zero `ept_handle`.
    #[inline]
    pub fn set_gc_entry(&mut self, ext_id: u32, ptr: *mut u8, byte_len: usize, kind: u32) -> u32 {
        debug_assert!(ext_id <= EPT_INDEX_MASK);
        let idx = ext_id as usize;
        if idx >= self.gc_entries.len() {
            self.gc_entries.resize(idx + 1, EptEntry::EMPTY);
        }
        let next_gen = Self::next_nonzero_gen(self.gc_entries[idx].tag_flags);
        self.gc_entries[idx] = EptEntry {
            ptr,
            byte_len: byte_len.min(u32::MAX as usize) as u32,
            tag_flags: ept_pack_gc_tag_flags(kind, next_gen),
        };
        Self::gc_handle(ext_id, next_gen)
    }

    /// Return the current generation-tagged GC handle for a live `ext_id`, or `0` if empty/OOB.
    #[inline(always)]
    pub fn gc_entry_handle(&self, ext_id: u32) -> u32 {
        let Some(slot) = self.gc_entries.get(ext_id as usize) else {
            return 0;
        };
        if slot.ptr.is_null() || slot.kind() == EPT_KIND_EMPTY {
            return 0;
        }
        Self::gc_handle(ext_id, slot.generation())
    }

    /// Clear a GC-managed external slot (detach, sweep, or release), advancing its generation so stale handles never match.
    #[inline]
    pub fn clear_gc_entry(&mut self, ext_id: u32) {
        if let Some(slot) = self.gc_entries.get_mut(ext_id as usize) {
            let next_gen = Self::next_nonzero_gen(slot.tag_flags);
            *slot = EptEntry {
                ptr: null_mut(),
                byte_len: 0,
                tag_flags: ept_pack_clear_tag_flags(next_gen),
            };
        }
    }

    /// Truncate trailing dead slots after major-GC sweep to match `Heap::externals.len()`.
    #[inline]
    pub fn truncate_gc(&mut self, len: usize) {
        self.gc_entries.truncate(len);
    }

    /// Reset all GC-managed entries (e.g. before snapshot/template rebinding).
    #[inline]
    pub fn clear_all_gc(&mut self) {
        self.gc_entries.clear();
    }

    /// Register a turn-local `HostArena` owned slice in O(1).
    #[inline]
    pub fn push_arena_entry(&mut self, ptr: *const u8, byte_len: usize, kind: u32) -> u32 {
        let idx = self.arena_entries.len() as u32;
        debug_assert!((idx & EPT_ARENA_BIT) == 0);
        self.arena_entries.push(EptEntry {
            ptr: ptr as *mut u8,
            byte_len: byte_len.min(u32::MAX as usize) as u32,
            tag_flags: ept_pack_arena_tag_flags(kind, false),
        });
        ept_arena_handle(idx)
    }

    /// Register a host-borrowed zero-copy seam slice in O(1); invalidated on the next evacuating GC.
    #[inline]
    pub fn push_borrowed_arena_entry(&mut self, ptr: *const u8, byte_len: usize, kind: u32) -> u32 {
        let idx = self.arena_entries.len() as u32;
        debug_assert!((idx & EPT_ARENA_BIT) == 0);
        self.arena_entries.push(EptEntry {
            ptr: ptr as *mut u8,
            byte_len: byte_len.min(u32::MAX as usize) as u32,
            tag_flags: ept_pack_arena_tag_flags(kind, true),
        });
        ept_arena_handle(idx)
    }

    /// Invalidate all host-borrowed arena EPT slots immediately after an evacuating GC
    /// so borrowed slices freed by the host can never be dereferenced via forged handles.
    #[inline]
    pub fn clear_borrowed_arena(&mut self) {
        for slot in &mut self.arena_entries {
            if ept_entry_is_borrowed(slot.tag_flags) {
                *slot = EptEntry::EMPTY;
            }
        }
    }

    /// O(1) reset of all turn-local arena EPT handles on `end_host_arena` / `reset_from_template`.
    #[inline]
    pub fn clear_arena(&mut self) {
        self.arena_entries.clear();
    }

    /// Raw C ABI table pointer and entry count for GC-managed EPT slots.
    #[inline(always)]
    pub fn gc_raw_parts(&self) -> (*const EptEntry, u32) {
        (self.gc_entries.as_ptr(), self.gc_entries.len() as u32)
    }

    /// Raw C ABI table pointer and entry count for turn-local arena EPT slots.
    #[inline(always)]
    pub fn arena_raw_parts(&self) -> (*const EptEntry, u32) {
        (self.arena_entries.as_ptr(), self.arena_entries.len() as u32)
    }

    #[inline(always)]
    pub fn gc_len(&self) -> usize {
        self.gc_entries.len()
    }

    #[inline(always)]
    pub fn arena_len(&self) -> usize {
        self.arena_entries.len()
    }

    /// Total backing capacity of GC + arena EPT vectors in bytes (for `T2` aux accounting).
    #[inline(always)]
    pub fn capacity_bytes(&self) -> usize {
        self.gc_entries
            .capacity()
            .saturating_add(self.arena_entries.capacity())
            .saturating_mul(core::mem::size_of::<EptEntry>())
    }

    /// Bounds-checked, kind-checked, generation-checked read-only resolution returning `(*const u8, kernel_byte_len)`.
    #[inline(always)]
    pub fn resolve(&self, handle: u32, expected_kind: u32) -> Option<(*const u8, usize)> {
        let (ptr, len) = self.resolve_raw(handle, expected_kind)?;
        Some((ptr as *const u8, len))
    }

    /// Internal raw resolution checking exact `expected_kind`.
    #[inline(always)]
    fn resolve_raw(&self, handle: u32, expected_kind: u32) -> Option<(*mut u8, usize)> {
        let (is_arena, idx, hgen) = ept_decode_handle(handle)?;
        let entry = if is_arena {
            *self.arena_entries.get(idx)?
        } else {
            *self.gc_entries.get(idx)?
        };
        if !ept_validate_slot(
            is_arena,
            hgen,
            !entry.ptr.is_null(),
            entry.tag_flags,
            expected_kind,
        ) {
            return None;
        }
        Some((entry.ptr, entry.byte_len as usize))
    }

    /// Resolve a live buffer (`EPT_KIND_BUFFER` or `EPT_KIND_BUFFER_RO`) for read-only access.
    #[inline(always)]
    pub fn resolve_buffer_ro(&self, handle: u32) -> Option<(*const u8, usize)> {
        let (is_arena, idx, hgen) = ept_decode_handle(handle)?;
        let entry = if is_arena {
            *self.arena_entries.get(idx)?
        } else {
            *self.gc_entries.get(idx)?
        };
        if !ept_validate_buffer_ro_slot(is_arena, hgen, !entry.ptr.is_null(), entry.tag_flags) {
            return None;
        }
        Some((entry.ptr as *const u8, entry.byte_len as usize))
    }

    /// Resolve a live writable buffer (`EPT_KIND_BUFFER` ONLY — fails closed on `EPT_KIND_BUFFER_RO`
    /// and `EPT_KIND_BUFFER_SHARED`).
    #[inline(always)]
    pub fn resolve_buffer_rw(&self, handle: u32) -> Option<(*mut u8, usize)> {
        self.resolve_raw(handle, EPT_KIND_BUFFER)
    }

    /// Resolve a live cross-thread shared atomic buffer (`EPT_KIND_BUFFER_SHARED` ONLY).
    /// Returns raw pointer + kernel-owned `byte_len` for atomic ISA primitives; NEVER a Rust slice.
    ///
    /// @ref LLP 0012#41-reusing-arraybuffercell--narrow-waist-ept-segregation — raw shared buffer lookup
    #[inline(always)]
    pub fn resolve_buffer_shared(&self, handle: u32) -> Option<(*mut u8, usize)> {
        self.resolve_raw(handle, EPT_KIND_BUFFER_SHARED)
    }

    /// Check whether `handle` refers to ANY live attached buffer (`EPT_KIND_BUFFER`,
    /// `EPT_KIND_BUFFER_RO`, or `EPT_KIND_BUFFER_SHARED`).
    ///
    /// Splits "detached" from "sliceable" so `TypedArray` / `DataView` liveness checks do not
    /// silently treat live `SharedArrayBuffer` views as detached.
    #[inline(always)]
    pub fn is_buffer_attached(&self, handle: u32) -> bool {
        let Some((is_arena, idx, hgen)) = ept_decode_handle(handle) else {
            return false;
        };
        let Some(entry) = (if is_arena {
            self.arena_entries.get(idx).copied()
        } else {
            self.gc_entries.get(idx).copied()
        }) else {
            return false;
        };
        ept_validate_buffer_any_slot(is_arena, hgen, !entry.ptr.is_null(), entry.tag_flags)
    }

    /// Check whether `handle` resolves specifically to a live `SharedArrayBuffer` (`EPT_KIND_BUFFER_SHARED`).
    #[inline(always)]
    pub fn is_shared_buffer(&self, handle: u32) -> bool {
        self.resolve_buffer_shared(handle).is_some()
    }

    /// Check whether `handle` currently resolves to a live entry of `expected_kind`.
    #[inline(always)]
    pub fn is_live(&self, handle: u32, expected_kind: u32) -> bool {
        if expected_kind == EPT_KIND_BUFFER {
            self.resolve_buffer_ro(handle).is_some()
        } else {
            self.resolve(handle, expected_kind).is_some()
        }
    }

    /// Check whether `handle` resolves specifically to a live read-only shared buffer (`EPT_KIND_BUFFER_RO`).
    #[inline(always)]
    pub fn is_readonly_buffer(&self, handle: u32) -> bool {
        self.resolve(handle, EPT_KIND_BUFFER_RO).is_some()
    }

    /// Resolve a live immutable byte slice bounded by kernel-owned `byte_len`.
    ///
    /// When `expected_kind == EPT_KIND_BUFFER`, accepts both writable (`EPT_KIND_BUFFER`) and
    /// host-shared read-only (`EPT_KIND_BUFFER_RO`) buffers safely because the return type is `&[u8]`.
    /// Strictly fails closed on `EPT_KIND_BUFFER_SHARED` so concurrent shared memory can never
    /// be aliased as a Rust `&[u8]` slice.
    ///
    /// # Safety
    /// Live entries must point to valid readable backing storage for `entry.byte_len` bytes.
    #[inline(always)]
    pub unsafe fn resolve_slice(&self, handle: u32, expected_kind: u32) -> Option<&[u8]> {
        if !ept_validate_slice_kind(expected_kind) {
            return None;
        }
        let (ptr, len) = if expected_kind == EPT_KIND_BUFFER {
            self.resolve_buffer_ro(handle)?
        } else {
            self.resolve(handle, expected_kind)?
        };
        Some(unsafe { core::slice::from_raw_parts(ptr, len) })
    }

    /// Resolve a live mutable byte slice bounded by kernel-owned `byte_len`.
    ///
    /// Fails closed on `EPT_KIND_BUFFER_RO` and `EPT_KIND_BUFFER_SHARED`.
    ///
    /// # Safety
    /// Live entries must point to valid writable backing storage for `entry.byte_len` bytes,
    /// with no aliasing mutable slices.
    #[inline(always)]
    pub unsafe fn resolve_slice_mut(&mut self, handle: u32, expected_kind: u32) -> Option<&mut [u8]> {
        if !ept_validate_mut_kind(expected_kind) {
            return None;
        }
        let (ptr, len) = self.resolve_raw(handle, expected_kind)?;
        Some(unsafe { core::slice::from_raw_parts_mut(ptr, len) })
    }

    /// Resolve a checked immutable subslice `[byte_offset .. byte_offset + byte_len]` clamped strictly
    /// inside the kernel-owned entry length (cage-resident `byte_offset`/`byte_len` can never exceed EPT bounds).
    ///
    /// When `expected_kind == EPT_KIND_BUFFER`, accepts both `EPT_KIND_BUFFER` and `EPT_KIND_BUFFER_RO`.
    /// Strictly fails closed on `EPT_KIND_BUFFER_SHARED`.
    ///
    /// # Safety
    /// Same as [`Self::resolve_slice`].
    #[inline(always)]
    pub unsafe fn resolve_subslice(
        &self,
        handle: u32,
        expected_kind: u32,
        byte_offset: usize,
        byte_len: usize,
    ) -> Option<&[u8]> {
        if !ept_validate_slice_kind(expected_kind) {
            return None;
        }
        let (ptr, total_len) = if expected_kind == EPT_KIND_BUFFER {
            self.resolve_buffer_ro(handle)?
        } else {
            self.resolve(handle, expected_kind)?
        };
        let _end = ept_check_subslice_bounds(byte_offset, byte_len, total_len)?;
        Some(unsafe { core::slice::from_raw_parts(ptr.add(byte_offset), byte_len) })
    }

    /// Resolve a checked mutable subslice `[byte_offset .. byte_offset + byte_len]`.
    ///
    /// Fails closed on `EPT_KIND_BUFFER_RO`.
    ///
    /// # Safety
    /// Same as [`Self::resolve_slice_mut`].
    #[inline(always)]
    pub unsafe fn resolve_subslice_mut(
        &mut self,
        handle: u32,
        expected_kind: u32,
        byte_offset: usize,
        byte_len: usize,
    ) -> Option<&mut [u8]> {
        if !ept_validate_mut_kind(expected_kind) {
            return None;
        }
        let (ptr, total_len) = self.resolve_raw(handle, expected_kind)?;
        let _end = ept_check_subslice_bounds(byte_offset, byte_len, total_len)?;
        Some(unsafe { core::slice::from_raw_parts_mut(ptr.add(byte_offset), byte_len) })
    }
}

use crate::cell::{
    ArrayBufferCell, BigIntCell, CellHeader, CellKind, FLAG_EXTERNAL, StringExternalCell,
    TypedArrayCell, align8, cell_byte_size,
};
use crate::gc::{Heap, OutOfMemory};

impl Heap {
    /// Register a caller-borrowed zero-copy ASCII slice in the turn-local arena EPT (`ibex-seam`).
    ///
    /// # Safety
    /// Caller guarantees `bytes` remains pinned and immutable until the next minor/major GC or
    /// `end_host_arena`.
    #[inline]
    pub unsafe fn register_borrowed_arena_string(&mut self, bytes: &[u8]) -> u32 {
        let _ = self.begin_host_arena();
        self.ept
            .push_borrowed_arena_entry(bytes.as_ptr(), bytes.len(), EPT_KIND_STRING)
    }

    #[inline(always)]
    pub fn is_hardened_va_cage(&self) -> bool {
        self.cage.is_hardened_va()
    }

    #[inline(always)]
    pub fn reserved_va_len(&self) -> usize {
        self.cage.reserved_va_len()
    }

    #[inline(always)]
    pub fn cage_len(&self) -> usize {
        self.cage.len()
    }

    /// Zero out every live `TypedArrayCell` viewing `ab_ptr` across template, nursery, and active old space.
    pub fn detach_typed_arrays_for_buffer(&mut self, ab_ptr: ibex_value::HeapPtr32) {
        let base = self.cage.base_ptr();
        let old_start = if self.old_in_b { self.old_b_start } else { self.old_a_start };
        for (start, end) in [
            (8u32, self.template_ptr),
            (self.nursery_start, self.nursery_ptr),
            (old_start, self.old_ptr),
        ] {
            let mut off = start;
            while off < end {
                let p = unsafe { base.add(off as usize) };
                let hdr = unsafe { *(p as *const CellHeader) };
                let sz = unsafe { cell_byte_size(p) };
                if hdr.kind() == Some(CellKind::TypedArray) {
                    let ta = unsafe { &mut *(p as *mut TypedArrayCell) };
                    if ta.buffer == ab_ptr {
                        ta.header = CellHeader::new(CellKind::TypedArray, 0, hdr.aux(), 0);
                        ta.byte_offset = 0;
                        ta.byte_len = 0;
                        ta.ept_handle = 0;
                    }
                }
                off += align8(sz) as u32;
            }
        }
    }

    /// Rebind all GC-managed EPT entries and cell `ept_handle`s after snapshot/template restore.
    pub fn rebind_external_ptrs(&mut self) -> Result<(), OutOfMemory> {
        self.ept.clear_all_gc();
        self.ept.clear_arena();
        let base = self.cage.base_ptr();
        let old_start = if self.old_in_b {
            self.old_b_start
        } else {
            self.old_a_start
        };
        let ranges = [(8u32, self.template_ptr), (old_start, self.old_ptr)];
        for &(start, end) in &ranges {
            let mut off = start;
            while off < end {
                let p = unsafe { base.add(off as usize) };
                let hdr = unsafe { *(p as *const CellHeader) };
                let sz = unsafe { cell_byte_size(p) };
                match hdr.kind() {
                    Some(CellKind::StringExternal) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                        let cell = unsafe { &mut *(p as *mut StringExternalCell) };
                        let ext = self
                            .externals
                            .get_mut(cell.ext_id as usize)
                            .filter(|e| e.live)
                            .ok_or(OutOfMemory)?;
                        cell.ept_handle = self.ept.set_gc_entry(
                            cell.ext_id,
                            ext.data.as_ept_ptr(),
                            ext.data.byte_len(),
                            EPT_KIND_STRING,
                        );
                    }
                    Some(CellKind::ArrayBuffer) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                        let cell = unsafe { &mut *(p as *mut ArrayBufferCell) };
                        let ext = self
                            .externals
                            .get_mut(cell.ext_id as usize)
                            .filter(|e| e.live)
                            .ok_or(OutOfMemory)?;
                        let kind = ext.data.buffer_ept_kind();
                        cell.ept_handle = self.ept.set_gc_entry(
                            cell.ext_id,
                            ext.data.as_ept_ptr(),
                            ext.data.byte_len(),
                            kind,
                        );
                    }
                    Some(CellKind::BigInt) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                        let cell = unsafe { &mut *(p as *mut BigIntCell) };
                        let ext_id = cell.inline_i64 as u32;
                        let ext = self
                            .externals
                            .get_mut(ext_id as usize)
                            .filter(|e| e.live)
                            .ok_or(OutOfMemory)?;
                        cell.ept_handle = self.ept.set_gc_entry(
                            ext_id,
                            ext.data.as_ept_ptr(),
                            ext.data.byte_len(),
                            EPT_KIND_BIGINT,
                        );
                    }
                    _ => {}
                }
                off += align8(sz) as u32;
            }
        }
        for &(start, end) in &ranges {
            let mut off = start;
            while off < end {
                let p = unsafe { base.add(off as usize) };
                let hdr = unsafe { *(p as *const CellHeader) };
                let sz = unsafe { cell_byte_size(p) };
                if hdr.kind() == Some(CellKind::TypedArray) {
                    let ta = unsafe { &mut *(p as *mut TypedArrayCell) };
                    if !ta.buffer.is_null() {
                        let ab = unsafe {
                            &*(base.add(ta.buffer.raw() as usize) as *const ArrayBufferCell)
                        };
                        ta.ept_handle = ab.ept_handle;
                    }
                }
                off += align8(sz) as u32;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ept_rejects_null_oob_wrong_kind_stale_gen_and_subslice_overflow() {
        let mut ept = ExternalPointerTable::new();
        let mut buf = [1u8, 2, 3, 4, 5, 6, 7, 8];
        let mut buf2 = [9u8; 4];
        let buf_ptr = buf.as_mut_ptr();
        let buf2_ptr = buf2.as_mut_ptr();
        let h = ept.set_gc_entry(0, buf_ptr, buf.len(), EPT_KIND_BUFFER);
        assert_ne!(h, 0);
        assert_eq!(ept.resolve(0, EPT_KIND_BUFFER), None);
        assert_eq!(ept.resolve(1, EPT_KIND_BUFFER), None); // gen 0 is invalid
        assert_eq!(ept.resolve(h + 1, EPT_KIND_BUFFER), None); // OOB index
        assert_eq!(ept.resolve(h, EPT_KIND_STRING), None);
        assert_eq!(ept.resolve(h, EPT_KIND_BUFFER), Some((buf_ptr as *const u8, 8)));
        assert_eq!(ept.resolve_buffer_rw(h), Some((buf_ptr, 8)));
        unsafe {
            assert_eq!(
                ept.resolve_subslice(h, EPT_KIND_BUFFER, 2, 4),
                Some(&[3u8, 4, 5, 6][..])
            );
            assert_eq!(ept.resolve_subslice(h, EPT_KIND_BUFFER, 6, 4), None);
            assert_eq!(ept.resolve_subslice(h, EPT_KIND_BUFFER, usize::MAX, 1), None);
        }
        ept.clear_gc_entry(0);
        assert_eq!(ept.resolve(h, EPT_KIND_BUFFER), None);
        // Recycling slot 0 MUST assign a new generation so stale handle `h` never resolves!
        let h2 = ept.set_gc_entry(0, buf2_ptr, buf2.len(), EPT_KIND_BUFFER);
        assert_ne!(h, h2);
        assert_eq!(ept.resolve(h, EPT_KIND_BUFFER), None);
        assert_eq!(ept.resolve(h2, EPT_KIND_BUFFER), Some((buf2_ptr as *const u8, 4)));

        let ah = ept.push_arena_entry(buf_ptr as *const u8, 4, EPT_KIND_STRING);
        let bh = ept.push_borrowed_arena_entry(buf2_ptr as *const u8, 4, EPT_KIND_STRING);
        assert!((ah & EPT_ARENA_BIT) != 0 && (bh & EPT_ARENA_BIT) != 0);
        assert_eq!(ept.resolve(ah, EPT_KIND_STRING), Some((buf_ptr as *const u8, 4)));
        assert_eq!(ept.resolve(bh, EPT_KIND_STRING), Some((buf2_ptr as *const u8, 4)));
        assert_eq!(ept.resolve(ah, EPT_KIND_BUFFER), None);
        // Evacuating GC clears borrowed entries while preserving owned HostArena entries.
        ept.clear_borrowed_arena();
        assert_eq!(ept.resolve(bh, EPT_KIND_STRING), None);
        assert_eq!(ept.resolve(ah, EPT_KIND_STRING), Some((buf_ptr as *const u8, 4)));
        ept.clear_arena();
        assert_eq!(ept.resolve(ah, EPT_KIND_STRING), None);
    }

    #[test]
    fn ept_readonly_buffer_fails_closed_on_write_resolvers() {
        let mut ept = ExternalPointerTable::new();
        let buf = [10u8, 20, 30, 40];
        let h = ept.set_gc_entry(0, buf.as_ptr() as *mut u8, buf.len(), EPT_KIND_BUFFER_RO);
        assert!(ept.is_live(h, EPT_KIND_BUFFER));
        assert!(ept.is_readonly_buffer(h));
        assert_eq!(ept.resolve_buffer_ro(h), Some((buf.as_ptr(), 4)));
        assert_eq!(ept.resolve(h, EPT_KIND_BUFFER), None);
        assert_eq!(ept.resolve_buffer_rw(h), None);
        unsafe {
            assert_eq!(ept.resolve_subslice(h, EPT_KIND_BUFFER, 1, 2), Some(&[20u8, 30][..]));
            assert_eq!(ept.resolve_subslice_mut(h, EPT_KIND_BUFFER, 0, 4), None);
            assert_eq!(ept.resolve_subslice_mut(h, EPT_KIND_BUFFER_RO, 0, 4), None);
            assert_eq!(ept.resolve_slice_mut(h, EPT_KIND_BUFFER), None);
        }
    }

    #[test]
    fn ept_shared_atomic_buffer_forbids_all_slice_resolvers() {
        let mut ept = ExternalPointerTable::new();
        let mut buf = [0u8; 16];
        let h = ept.set_gc_entry(0, buf.as_mut_ptr(), buf.len(), EPT_KIND_BUFFER_SHARED);
        assert!(ept.is_buffer_attached(h));
        assert!(ept.is_shared_buffer(h));
        assert!(!ept.is_live(h, EPT_KIND_BUFFER));
        assert!(!ept.is_readonly_buffer(h));
        assert_eq!(ept.resolve_buffer_ro(h), None);
        assert_eq!(ept.resolve_buffer_rw(h), None);
        assert_eq!(ept.resolve_buffer_shared(h), Some((buf.as_mut_ptr(), 16)));
        unsafe {
            assert_eq!(ept.resolve_slice(h, EPT_KIND_BUFFER), None);
            assert_eq!(ept.resolve_slice(h, EPT_KIND_BUFFER_SHARED), None);
            assert_eq!(ept.resolve_subslice(h, EPT_KIND_BUFFER, 0, 8), None);
            assert_eq!(ept.resolve_subslice(h, EPT_KIND_BUFFER_SHARED, 0, 8), None);
            assert_eq!(ept.resolve_slice_mut(h, EPT_KIND_BUFFER), None);
            assert_eq!(ept.resolve_slice_mut(h, EPT_KIND_BUFFER_SHARED), None);
            assert_eq!(ept.resolve_subslice_mut(h, EPT_KIND_BUFFER, 0, 8), None);
            assert_eq!(ept.resolve_subslice_mut(h, EPT_KIND_BUFFER_SHARED, 0, 8), None);
        }
    }
}
