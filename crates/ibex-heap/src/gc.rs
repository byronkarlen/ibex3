//! Stop-the-world generational GC:
//! - Fixed template region `[0, TEMPLATE_END)` (index 0 is null sentinel)
//! - Contiguous bump-pointer young gen `[TEMPLATE_END, NURSERY_END)` with Cheney evacuation
//! - Compacting two-semi-space old gen `[NURSERY_END, cap)`
//! - External >16 KiB payload list swept on major GC
//! - `HostArena` copy-on-promotion on minor GC / turn end
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — generational GC and unified cap

use crate::cage::Cage;
use crate::cell::{
    ArrayBufferCell, ArrayCell, CellHeader, CellKind, ClosureCell, FLAG_EXTERNAL, FLAG_FORWARDED,
    FLAG_HOST_ARENA, FLAG_MARKED, FLAG_REMEMBERED, FLAG_TWO_BYTE, NativeFnCell, ObjectCell,
    SmallValueArrayCell, StringExternalCell, StringInlineCell, TypedArrayCell, UpvalCell, align8,
    cell_byte_size, string_inline_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

pub const DEFAULT_MAX_HEAP_BYTES: usize = 64 * 1024 * 1024;
pub const TEMPLATE_END: u32 = 64 * 1024;
pub const DEFAULT_NURSERY_BYTES: u32 = 2 * 1024 * 1024; // 2 MiB fast bump nursery
pub const LARGE_PAYLOAD_THRESHOLD: usize = 16 * 1024;

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct OutOfMemory;

impl core::fmt::Display for OutOfMemory {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "ibex3 realm heap limit exceeded")
    }
}

impl std::error::Error for OutOfMemory {}

/// Owned >16 KiB external allocation (strings, ArrayBuffers, large tables).
pub struct ExternalPayload {
    pub data: Box<[u8]>,
    pub marked: bool,
    pub live: bool,
}

/// Turn-scoped host arena backing zero-copy ASCII nursery strings and COW buffers.
pub struct HostArena {
    pub bytes: Vec<Box<[u8]>>,
    pub total_bytes: usize,
}

impl HostArena {
    pub fn new() -> Self {
        Self {
            bytes: Vec::new(),
            total_bytes: 0,
        }
    }

    pub fn push_bytes(&mut self, data: Box<[u8]>) -> (*const u8, usize) {
        let ptr = data.as_ptr();
        let len = data.len();
        self.total_bytes += len;
        self.bytes.push(data);
        (ptr, len)
    }
}

impl Default for HostArena {
    fn default() -> Self {
        Self::new()
    }
}

/// Generational heap state. Hot fields (`cage_base`, `nursery_ptr`, `nursery_limit`) are kept
/// accessible for `dispatch.c` inline bump allocation.
pub struct Heap {
    cage: Cage,
    pub max_heap_bytes: usize,
    pub template_ptr: u32,
    pub nursery_start: u32,
    pub nursery_end: u32,
    pub nursery_ptr: u32,
    // Two equal old-gen semi-spaces inside `[nursery_end, cage.len())` for exact stop-and-copy compaction.
    old_a_start: u32,
    old_b_start: u32,
    old_space_size: u32,
    old_in_b: bool,
    old_ptr: u32,
    old_limit: u32,
    /// Remembered old-gen cell offsets that may point into the nursery.
    remembered: Vec<u32>,
    /// External >16 KiB payloads tracked against the realm byte cap.
    externals: Vec<ExternalPayload>,
    external_bytes: usize,
    /// Auxiliary realm memory charged to the unified cap (register stack, shape/IC tables, etc.).
    aux_bytes: usize,
    /// Turn-scoped HostArena bytes currently active.
    host_arena: Option<HostArena>,
    /// Debug stress mode: collect on every allocation check.
    pub gc_stress: bool,
    pub minor_gcs: u64,
    pub major_gcs: u64,
}

impl Heap {
    pub fn new(max_heap_bytes: usize) -> Result<Self, &'static str> {
        let max_heap_bytes = max_heap_bytes.max(4 * 1024 * 1024);
        let nursery_size = DEFAULT_NURSERY_BYTES.min((max_heap_bytes / 8) as u32) & !4095;
        let nursery_start = TEMPLATE_END;
        let nursery_end = nursery_start + nursery_size;
        // Reserve room for template + nursery + two old-gen semi-spaces so major GC can compact in-cage.
        let old_space_size = ((max_heap_bytes as u32) & !4095).max(2 * 1024 * 1024);
        let cage_len = (nursery_end as usize) + 2 * (old_space_size as usize);
        let cage = Cage::reserve(cage_len)?;
        let old_a_start = nursery_end;
        let old_b_start = nursery_end + old_space_size;
        let gc_stress = std::env::var_os("IBEX_GC_STRESS").is_some_and(|v| v == "1");

        Ok(Self {
            cage,
            max_heap_bytes,
            template_ptr: 8, // offset 0 reserved as HeapPtr32::NULL sentinel
            nursery_start,
            nursery_end,
            nursery_ptr: nursery_start,
            old_a_start,
            old_b_start,
            old_space_size,
            old_in_b: false,
            old_ptr: old_a_start,
            old_limit: old_a_start + old_space_size,
            remembered: Vec::with_capacity(256),
            externals: Vec::new(),
            external_bytes: 0,
            aux_bytes: 0,
            host_arena: None,
            gc_stress,
            minor_gcs: 0,
            major_gcs: 0,
        })
    }

    #[inline(always)]
    pub fn cage_base(&self) -> *mut u8 {
        self.cage.base_ptr()
    }

    #[inline(always)]
    pub fn is_nursery(&self, ptr: HeapPtr32) -> bool {
        let off = ptr.0;
        off >= self.nursery_start && off < self.nursery_end
    }

    #[inline(always)]
    pub fn ptr_to_raw(&self, ptr: HeapPtr32) -> *mut u8 {
        debug_assert!(!ptr.is_null() && (ptr.0 as usize) < self.cage.len());
        // SAFETY: Valid in-cage offset.
        unsafe { self.cage.base_ptr().add(ptr.0 as usize) }
    }

    /// Unified realm byte accounting (live cage + external >16 KiB + HostArena + aux tables).
    #[inline]
    pub fn charged_bytes(&self) -> usize {
        let nursery_used = (self.nursery_ptr - self.nursery_start) as usize;
        let old_start = if self.old_in_b {
            self.old_b_start
        } else {
            self.old_a_start
        };
        let old_used = (self.old_ptr - old_start) as usize;
        let arena_bytes = self.host_arena.as_ref().map_or(0, |a| a.total_bytes);
        (self.template_ptr as usize)
            + nursery_used
            + old_used
            + self.external_bytes
            + arena_bytes
            + self.aux_bytes
    }

    pub fn charge_aux(&mut self, delta: usize) -> Result<(), OutOfMemory> {
        if self.charged_bytes().saturating_add(delta) > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        self.aux_bytes += delta;
        Ok(())
    }

    pub fn release_aux(&mut self, delta: usize) {
        self.aux_bytes = self.aux_bytes.saturating_sub(delta);
    }

    /// Generational write barrier: record old-gen container once per minor GC cycle.
    #[inline(always)]
    pub fn write_barrier_sv(&mut self, container: HeapPtr32, val: SmallValue) {
        if !self.is_nursery(container)
            && val.is_pointer()
            && let Some(p) = val.as_ptr()
            && self.is_nursery(p)
        {
            self.remember_container(container);
        }
    }

    #[inline(always)]
    pub fn write_barrier_ptr(&mut self, container: HeapPtr32, target: HeapPtr32) {
        if !self.is_nursery(container) && !target.is_null() && self.is_nursery(target) {
            self.remember_container(container);
        }
    }

    #[inline(always)]
    pub fn remember_container(&mut self, container: HeapPtr32) {
        unsafe {
            let hdr = self.cage.base_ptr().add(container.0 as usize) as *mut CellHeader;
            if ((*hdr).meta & FLAG_REMEMBERED) == 0 {
                (*hdr).meta |= FLAG_REMEMBERED;
                self.remembered.push(container.0);
            }
        }
    }

    /// Allocate in the immutable/template region `[8, TEMPLATE_END)` during realm boot.
    pub fn alloc_template(&mut self, size: usize) -> Result<HeapPtr32, OutOfMemory> {
        let size = align8(size) as u32;
        let next = self.template_ptr.checked_add(size).ok_or(OutOfMemory)?;
        if next > TEMPLATE_END {
            return Err(OutOfMemory);
        }
        let off = self.template_ptr;
        self.template_ptr = next;
        unsafe {
            core::ptr::write_bytes(self.cage.base_ptr().add(off as usize), 0, size as usize);
        }
        Ok(HeapPtr32::new(off))
    }

    /// Fast-path nursery bump allocation. Returns `None` if nursery is full (caller must collect).
    #[inline(always)]
    pub fn try_alloc_nursery(&mut self, size: usize) -> Option<HeapPtr32> {
        if self.gc_stress {
            return None;
        }
        let size = align8(size) as u32;
        let next = self.nursery_ptr.checked_add(size)?;
        if next <= self.nursery_end {
            let off = self.nursery_ptr;
            self.nursery_ptr = next;
            Some(HeapPtr32::new(off))
        } else {
            None
        }
    }

    /// Allocate directly in old gen (used during GC evacuation or for cells > nursery size).
    fn alloc_old_raw(&mut self, size: usize) -> Option<HeapPtr32> {
        let size = align8(size) as u32;
        let next = self.old_ptr.checked_add(size)?;
        if next <= self.old_limit {
            let off = self.old_ptr;
            self.old_ptr = next;
            Some(HeapPtr32::new(off))
        } else {
            None
        }
    }

    /// Allocate an external >16 KiB payload tracked against the realm cap,
    /// triggering a major GC to sweep dead external buffers before failing with OOM
    /// or letting dead large buffers inflate RSS past 24 MiB.
    pub fn alloc_external_gc(
        &mut self,
        data: Box<[u8]>,
        roots: &mut dyn RootVisitor,
    ) -> Result<(u32, *mut u8), OutOfMemory> {
        let high_water = (self.max_heap_bytes / 2).min(24 * 1024 * 1024);
        if self.charged_bytes().saturating_add(data.len()) > self.max_heap_bytes
            || (self.external_bytes > 0
                && self.external_bytes.saturating_add(data.len()) > high_water)
        {
            self.collect_major(roots)?;
        }
        self.alloc_external(data)
    }

    /// Allocate an external >16 KiB payload tracked against the realm cap.
    pub fn alloc_external(&mut self, data: Box<[u8]>) -> Result<(u32, *mut u8), OutOfMemory> {
        if self.charged_bytes().saturating_add(data.len()) > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        let len = data.len();
        let mut data = data;
        let ptr = data.as_mut_ptr();
        self.external_bytes += len;
        let id = self.externals.len() as u32;
        self.externals.push(ExternalPayload {
            data,
            marked: false,
            live: true,
        });
        Ok((id, ptr))
    }

    pub fn external_slice(&self, id: u32) -> Option<&[u8]> {
        self.externals
            .get(id as usize)
            .filter(|e| e.live)
            .map(|e| &*e.data)
    }

    pub fn begin_host_arena(&mut self) -> &mut HostArena {
        self.host_arena.get_or_insert_with(HostArena::new)
    }

    /// End the turn's `HostArena` safely: triggers a minor GC so any surviving `HostArena`
    /// strings copy-on-promote into old gen, then drops the arena cleanly.
    pub fn end_host_arena(&mut self, roots: &mut dyn RootVisitor) -> Result<(), OutOfMemory> {
        if self.host_arena.is_some() {
            self.collect_minor(roots)?;
            self.host_arena = None;
        }
        Ok(())
    }

    /// Allocate `size` bytes with automatic minor/major GC and hard byte-cap enforcement.
    ///
    /// Small cells (`<= nursery_size / 4`) bump-allocate in the fast young nursery.
    /// Large GC-traced arrays (`SmallValueArray` / `DoubleArray` > nursery_size / 4) allocate
    /// directly in old gen while staying strictly inside the unified `max_heap_bytes` cap.
    pub fn alloc_gc(
        &mut self,
        size: usize,
        roots: &mut dyn RootVisitor,
    ) -> Result<HeapPtr32, OutOfMemory> {
        let aligned = align8(size);
        let nursery_size = (self.nursery_end - self.nursery_start) as usize;
        if aligned > self.max_heap_bytes {
            return Err(OutOfMemory);
        }

        // Large in-cage GC cells (e.g. 8K–100K element arrays) allocate directly in old gen.
        if aligned > nursery_size / 4 {
            if !self.gc_stress
                && self.charged_bytes().saturating_add(aligned) <= self.max_heap_bytes
                && let Some(p) = self.alloc_old_raw(aligned)
            {
                return Ok(p);
            }
            self.collect_major(roots)?;
            if self.charged_bytes().saturating_add(aligned) <= self.max_heap_bytes
                && let Some(p) = self.alloc_old_raw(aligned)
            {
                return Ok(p);
            }
            return Err(OutOfMemory);
        }

        if !self.gc_stress
            && let Some(p) = self.try_alloc_nursery(aligned)
        {
            return Ok(p);
        }
        // Trigger minor GC (evacuates nursery into old gen).
        self.collect_minor(roots)?;
        if (self.nursery_ptr as usize) + aligned <= (self.nursery_end as usize)
            && self.charged_bytes() + aligned <= self.max_heap_bytes
        {
            let off = self.nursery_ptr;
            self.nursery_ptr += aligned as u32;
            return Ok(HeapPtr32::new(off));
        }
        // Still over budget -> run major compacting GC.
        self.collect_major(roots)?;
        if (self.nursery_ptr as usize) + aligned <= (self.nursery_end as usize)
            && self.charged_bytes() + aligned <= self.max_heap_bytes
        {
            let off = self.nursery_ptr;
            self.nursery_ptr += aligned as u32;
            return Ok(HeapPtr32::new(off));
        }
        Err(OutOfMemory)
    }

    /// Stop-the-world Cheney copying minor GC: evacuates all reachable nursery cells into old gen.
    /// Surviving `HostArena` strings copy-on-promote into regular old-gen strings!
    pub fn collect_minor(&mut self, roots: &mut dyn RootVisitor) -> Result<(), OutOfMemory> {
        self.minor_gcs += 1;
        let scan_start = self.old_ptr;
        let mut oom = false;

        // 1. Evacuate nursery pointers directly referenced by roots.
        {
            let mut evac = MinorEvac {
                heap: self,
                oom: &mut oom,
            };
            roots.visit_roots(&mut evac);
        }

        // 2. Evacuate nursery pointers referenced by remembered old-gen containers.
        let remembered = core::mem::take(&mut self.remembered);
        for old_off in remembered {
            unsafe {
                let hdr = self.cage.base_ptr().add(old_off as usize) as *mut CellHeader;
                (*hdr).meta &= !FLAG_REMEMBERED;
            }
            if oom {
                continue;
            }
            let mut evac = MinorEvac {
                heap: self,
                oom: &mut oom,
            };
            unsafe {
                scan_cell_pointers(evac.heap.cage_base(), HeapPtr32::new(old_off), &mut evac);
            }
        }

        // 3. Cheney scan newly evacuated old-gen objects until scan == old_ptr.
        let mut scan = scan_start;
        while scan < self.old_ptr && !oom {
            let cell_sz = unsafe { cell_byte_size(self.cage.base_ptr().add(scan as usize)) };
            {
                let mut evac = MinorEvac {
                    heap: self,
                    oom: &mut oom,
                };
                unsafe {
                    scan_cell_pointers(evac.heap.cage_base(), HeapPtr32::new(scan), &mut evac);
                }
            }
            scan += align8(cell_sz) as u32;
        }

        if oom {
            // Old gen filled during minor evacuation -> fall back to full major GC.
            return self.collect_major(roots);
        }

        // Reset nursery bump pointer! Dead nursery cells cost zero work.
        self.nursery_ptr = self.nursery_start;
        Ok(())
    }

    /// Stop-the-world compacting major GC: evacuates all reachable cells (nursery + from-space old)
    /// into the alternate old semi-space, sweeps unmarked external payloads, and advises OS on freed pages.
    pub fn collect_major(&mut self, roots: &mut dyn RootVisitor) -> Result<(), OutOfMemory> {
        self.major_gcs += 1;
        let (to_start, from_start) = if self.old_in_b {
            (self.old_a_start, self.old_b_start)
        } else {
            (self.old_b_start, self.old_a_start)
        };
        let prev_old_ptr = self.old_ptr;
        self.old_in_b = !self.old_in_b;
        self.old_ptr = to_start;
        self.old_limit = to_start + self.old_space_size;
        // Clear FLAG_REMEMBERED on any remaining remembered entries before wiping the list.
        for &old_off in &self.remembered {
            unsafe {
                let hdr = self.cage.base_ptr().add(old_off as usize) as *mut CellHeader;
                (*hdr).meta &= !FLAG_REMEMBERED;
            }
        }
        self.remembered.clear();
        for ext in &mut self.externals {
            ext.marked = false;
        }

        let mut oom = false;
        {
            let mut evac = MajorEvac {
                heap: self,
                oom: &mut oom,
            };
            roots.visit_roots(&mut evac);
        }

        // Also scan the template region `[8, template_ptr)` since templates can hold pointers to old-gen objects.
        let mut tscan = 8u32;
        while tscan < self.template_ptr && !oom {
            let cell_sz = unsafe { cell_byte_size(self.cage.base_ptr().add(tscan as usize)) };
            {
                let mut evac = MajorEvac {
                    heap: self,
                    oom: &mut oom,
                };
                unsafe {
                    scan_cell_pointers(evac.heap.cage_base(), HeapPtr32::new(tscan), &mut evac);
                }
            }
            tscan += align8(cell_sz) as u32;
        }

        // Cheney scan all evacuated cells in to-space.
        let mut scan = to_start;
        while scan < self.old_ptr && !oom {
            let cell_sz = unsafe { cell_byte_size(self.cage.base_ptr().add(scan as usize)) };
            {
                let mut evac = MajorEvac {
                    heap: self,
                    oom: &mut oom,
                };
                unsafe {
                    scan_cell_pointers(evac.heap.cage_base(), HeapPtr32::new(scan), &mut evac);
                }
            }
            scan += align8(cell_sz) as u32;
        }

        // Sweep unmarked external >16 KiB payloads.
        let mut new_ext_bytes = 0usize;
        for ext in &mut self.externals {
            if ext.live {
                if ext.marked {
                    new_ext_bytes += ext.data.len();
                } else {
                    ext.live = false;
                    ext.data = Box::new([]);
                }
            }
        }
        self.external_bytes = new_ext_bytes;

        // Release physical pages of the abandoned from-space back to the OS!
        if prev_old_ptr > from_start {
            self.cage
                .advise_dontneed(from_start as usize, (prev_old_ptr - from_start) as usize);
        }
        self.nursery_ptr = self.nursery_start;

        if oom || self.charged_bytes() > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        Ok(())
    }

    fn evacuate_cell(&mut self, ptr: HeapPtr32) -> Result<HeapPtr32, OutOfMemory> {
        let base = self.cage.base_ptr();
        let src = unsafe { base.add(ptr.0 as usize) };
        let hdr = unsafe { *(src as *const CellHeader) };
        if hdr.is_forwarded() {
            return Ok(HeapPtr32::new(hdr.extra));
        }

        // Copy-on-promotion for HostArena-backed nursery strings!
        if hdr.kind() == Some(CellKind::StringExternal) && (hdr.flags() & FLAG_HOST_ARENA) != 0 {
            let ext = unsafe { &*(src as *const StringExternalCell) };
            let byte_len = ext.byte_len as usize;
            let dst_off = if byte_len <= LARGE_PAYLOAD_THRESHOLD {
                let sz = string_inline_size(byte_len);
                let dst = self.alloc_old_raw(sz).ok_or(OutOfMemory)?;
                unsafe {
                    let dst_ptr = base.add(dst.0 as usize);
                    let s = dst_ptr as *mut StringInlineCell;
                    (*s).header = CellHeader::new(
                        CellKind::StringInline,
                        hdr.flags() & FLAG_TWO_BYTE,
                        0,
                        hdr.extra,
                    );
                    (*s).hash = ext.hash;
                    (*s).byte_len = ext.byte_len;
                    core::ptr::copy_nonoverlapping(
                        ext.data_ptr,
                        dst_ptr.add(core::mem::size_of::<StringInlineCell>()),
                        byte_len,
                    );
                }
                dst
            } else {
                // Large >16 KiB HostArena string promotes to an owned external payload.
                let slice = unsafe { core::slice::from_raw_parts(ext.data_ptr, byte_len) };
                let (ext_id, owned_ptr) = self.alloc_external(slice.to_vec().into_boxed_slice())?;
                self.externals[ext_id as usize].marked = true;
                let dst = self
                    .alloc_old_raw(core::mem::size_of::<StringExternalCell>())
                    .ok_or(OutOfMemory)?;
                unsafe {
                    let s = base.add(dst.0 as usize) as *mut StringExternalCell;
                    (*s).header = CellHeader::new(
                        CellKind::StringExternal,
                        (hdr.flags() & FLAG_TWO_BYTE) | FLAG_EXTERNAL,
                        0,
                        hdr.extra,
                    );
                    (*s).hash = ext.hash;
                    (*s).ext_id = ext_id;
                    (*s).data_ptr = owned_ptr;
                    (*s).byte_len = ext.byte_len;
                    (*s).pad = 0;
                }
                dst
            };
            unsafe {
                let fwd = src as *mut CellHeader;
                (*fwd).meta |= FLAG_FORWARDED;
                (*fwd).extra = dst_off.0;
            }
            return Ok(dst_off);
        }

        // Mark external payload if this cell owns one.
        match hdr.kind() {
            Some(CellKind::StringExternal) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                let ext = unsafe { &*(src as *const StringExternalCell) };
                if let Some(slot) = self.externals.get_mut(ext.ext_id as usize) {
                    slot.marked = true;
                }
            }
            Some(CellKind::ArrayBuffer) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                let ab = unsafe { &*(src as *const ArrayBufferCell) };
                if let Some(slot) = self.externals.get_mut(ab.ext_id as usize) {
                    slot.marked = true;
                }
            }
            _ => {}
        }

        let sz = unsafe { cell_byte_size(src) };
        let dst = self.alloc_old_raw(sz).ok_or(OutOfMemory)?;
        unsafe {
            core::ptr::copy_nonoverlapping(src, base.add(dst.0 as usize), sz);
            let fwd = src as *mut CellHeader;
            (*fwd).meta |= FLAG_FORWARDED;
            (*fwd).extra = dst.0;
        }
        Ok(dst)
    }
}

pub trait SlotVisitor {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32);
    fn visit_value(&mut self, slot: &mut Value) {
        if let Some(mut p) = slot.as_ptr()
            && !p.is_null()
        {
            let tag = slot.raw() & ibex_value::PTAG_MASK;
            self.visit_ptr(&mut p);
            *slot = Value(tag | (p.0 as u64));
        }
    }
    fn visit_small_value(&mut self, slot: &mut SmallValue) {
        if let Some(mut p) = slot.as_ptr()
            && !p.is_null()
        {
            let tag = slot.tag();
            self.visit_ptr(&mut p);
            *slot = SmallValue(p.0 | tag);
        }
    }
}

pub trait RootVisitor {
    fn visit_roots(&mut self, visitor: &mut dyn SlotVisitor);
}

struct MinorEvac<'a> {
    heap: &'a mut Heap,
    oom: &'a mut bool,
}

impl SlotVisitor for MinorEvac<'_> {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32) {
        if *self.oom || slot.is_null() || !self.heap.is_nursery(*slot) {
            return;
        }
        match self.heap.evacuate_cell(*slot) {
            Ok(new_ptr) => *slot = new_ptr,
            Err(OutOfMemory) => *self.oom = true,
        }
    }
}

struct MajorEvac<'a> {
    heap: &'a mut Heap,
    oom: &'a mut bool,
}

impl SlotVisitor for MajorEvac<'_> {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32) {
        if *self.oom || slot.is_null() || slot.0 < TEMPLATE_END {
            return;
        }
        // Only evacuate cells in nursery or old from-space (skip already-in-to-space cells).
        let to_start = if self.heap.old_in_b {
            self.heap.old_b_start
        } else {
            self.heap.old_a_start
        };
        let to_end = to_start + self.heap.old_space_size;
        if slot.0 >= to_start && slot.0 < to_end {
            return;
        }
        match self.heap.evacuate_cell(*slot) {
            Ok(new_ptr) => *slot = new_ptr,
            Err(OutOfMemory) => *self.oom = true,
        }
    }
}

/// Trace all in-cage pointer fields of a single cell.
///
/// # Safety
/// `cell` must point to a valid live cell inside `cage_base`.
unsafe fn scan_cell_pointers(cage_base: *mut u8, cell: HeapPtr32, v: &mut dyn SlotVisitor) {
    let p = unsafe { cage_base.add(cell.0 as usize) };
    let hdr = unsafe { *(p as *const CellHeader) };
    let _ = FLAG_MARKED;
    match hdr.kind().expect("valid cell kind") {
        CellKind::BoxedDouble | CellKind::StringInline | CellKind::StringExternal | CellKind::DoubleArray => {}
        CellKind::Object => {
            let obj = unsafe { &mut *(p as *mut ObjectCell) };
            v.visit_ptr(&mut obj.overflow);
            v.visit_ptr(&mut obj.proto);
            let cap = hdr.aux() as usize;
            let slots = unsafe {
                core::slice::from_raw_parts_mut(
                    p.add(core::mem::size_of::<ObjectCell>()) as *mut SmallValue,
                    cap,
                )
            };
            for s in slots {
                v.visit_small_value(s);
            }
        }
        CellKind::SmallValueArray | CellKind::DictStorage => {
            let arr = unsafe { &*(p as *const SmallValueArrayCell) };
            let len = arr.len as usize;
            let elems = unsafe {
                core::slice::from_raw_parts_mut(
                    p.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue,
                    len,
                )
            };
            for s in elems {
                v.visit_small_value(s);
            }
        }
        CellKind::Array => {
            let arr = unsafe { &mut *(p as *mut ArrayCell) };
            v.visit_ptr(&mut arr.proto);
            v.visit_ptr(&mut arr.storage);
            v.visit_ptr(&mut arr.props);
        }
        CellKind::Closure => {
            let cl = unsafe { &mut *(p as *mut ClosureCell) };
            v.visit_ptr(&mut cl.proto);
            v.visit_ptr(&mut cl.props);
            let n = hdr.aux() as usize;
            let upvals = unsafe {
                core::slice::from_raw_parts_mut(
                    p.add(core::mem::size_of::<ClosureCell>()) as *mut SmallValue,
                    n,
                )
            };
            for u in upvals {
                v.visit_small_value(u);
            }
        }
        CellKind::UpvalCell => {
            let uv = unsafe { &mut *(p as *mut UpvalCell) };
            v.visit_small_value(&mut uv.value);
        }
        CellKind::NativeFn => {
            let nf = unsafe { &mut *(p as *mut NativeFnCell) };
            v.visit_ptr(&mut nf.proto);
            v.visit_ptr(&mut nf.props);
            v.visit_ptr(&mut nf.name_str);
        }
        CellKind::ArrayBuffer => {}
        CellKind::TypedArray => {
            let ta = unsafe { &mut *(p as *mut TypedArrayCell) };
            v.visit_ptr(&mut ta.buffer);
            v.visit_ptr(&mut ta.proto);
        }
    }
}
