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
    ArrayBufferCell, BigIntCell, CellHeader, CellKind, CollectionCell, FLAG_EXTERNAL,
    FLAG_FORWARDED, FLAG_HOST_ARENA, FLAG_REMEMBERED, FLAG_TWO_BYTE, FLAG_WEAK_ENTRIES,
    NativeFnCell, SmallValueArrayCell, StringExternalCell, StringInlineCell, WeakRefCell, align8,
    cell_byte_size, string_inline_size,
};
use crate::ept::EPT_KIND_STRING;
use crate::ept::ExternalPointerTable;
pub use crate::external::{ExternalBacking, ExternalPayload};
pub use crate::gc_telemetry::scan_cell_pointers;
use crate::gc_telemetry::{HeapStats, PauseTelemetry, resolve_weak_refs_after_major};
use ibex_value::{HeapPtr32, SmallValue};
use std::time::Instant;

pub const DEFAULT_MAX_HEAP_BYTES: usize = 64 * 1024 * 1024;
pub const TEMPLATE_END: u32 = 64 * 1024;
pub const DEFAULT_NURSERY_BYTES: u32 = 4 * 1024 * 1024; // 4 MiB demand-paged fast bump nursery
pub const LARGE_PAYLOAD_THRESHOLD: usize = 16 * 1024;
const POISON_BYTE: u8 = 0xDE;

#[derive(Debug, Clone, Eq, PartialEq)]
pub struct OutOfMemory;

impl core::fmt::Display for OutOfMemory {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "ibex3 realm heap limit exceeded")
    }
}

impl std::error::Error for OutOfMemory {}

pub use crate::gc_telemetry::HostArena;

/// Generational heap state. Hot fields (`cage_base`, `nursery_ptr`, `nursery_limit`) are kept
/// accessible for `dispatch.c` inline bump allocation.
pub struct Heap {
    pub(crate) cage: Cage,
    pub max_heap_bytes: usize,
    pub template_ptr: u32,
    pub nursery_start: u32,
    pub nursery_end: u32,
    pub nursery_ptr: u32,
    // Two equal old-gen semi-spaces inside `[nursery_end, cage.len())` for exact stop-and-copy compaction.
    pub(crate) old_a_start: u32,
    pub(crate) old_b_start: u32,
    old_space_size: u32,
    pub(crate) old_in_b: bool,
    pub(crate) old_ptr: u32,
    old_limit: u32,
    /// Remembered old-gen cell offsets that may point into the nursery.
    remembered: Vec<u32>,
    remembered_charged_bytes: usize,
    /// External payloads tracked against the realm byte cap + O(1) slot freelist.
    pub(crate) externals: Vec<ExternalPayload>,
    pub(crate) external_free: Vec<u32>,
    pub(crate) external_gc_threshold: usize,
    pub(crate) external_gc_bytes: usize,
    pub(crate) external_bytes: usize,
    /// Host-shared read-only `Arc<[u8]>` bytes charged to `max_heap_bytes` without tripping `external_gc_bytes`.
    pub(crate) shared_external_bytes: usize,
    /// Opt-in `SharedArrayBuffer` (`Arc<SharedBacking>`) bytes charged to `max_heap_bytes` & `max_shared_bytes`.
    #[cfg(feature = "shared-memory")]
    pub(crate) shared_atomic_bytes: usize,
    /// Kernel-owned External Pointer Table (`LLP 0015` `T1b`) outside the guest VA cage.
    pub ept: ExternalPointerTable,
    /// Auxiliary realm memory charged to the unified cap (register stack, shape/IC tables, etc.).
    aux_bytes: usize,
    /// Turn-scoped HostArena bytes currently active.
    host_arena: Option<HostArena>,
    /// Sticky consistent-heap OOM latch (blocks further turn allocations, safe to inspect/reset).
    ///
    /// @ref LLP 0014.001#22-splitting-oom_latched-vs-terminal-corrupt--vmfrom_template — consistent OOM latch vs terminal corrupt
    oom_latched: bool,
    /// Set ONLY if major GC evacuation aborts mid-flight; permanently terminal (refuses reset/inspect).
    corrupt: bool,
    /// Test-only deterministic allocator fault injection during GC evacuation.
    #[cfg(test)]
    pub(crate) evac_fault: Option<EvacFault>,
    /// Debug stress mode: collect on every allocation check.
    pub gc_stress: bool,
    pub minor_gcs: u64,
    pub major_gcs: u64,
    minor_telemetry: PauseTelemetry,
    major_telemetry: PauseTelemetry,
}

#[cfg(test)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum EvacFault {
    /// Fail a single evacuation allocation after `remaining` successes (exercises minor -> major fallback).
    OnceAfter(usize),
    /// Fail every evacuation allocation after `remaining` successes (exercises terminal major GC OOM).
    StickyAfter(usize),
}

impl Heap {
    pub fn new(max_heap_bytes: usize) -> Result<Self, &'static str> {
        Self::new_with_hardened_va(max_heap_bytes, false)
    }

    /// Create a heap with optional 64-bit hardened 44 GiB (`4 GiB` cage + `40 GiB` `PROT_NONE` guard) VA cage (`LLP 0015` `T1b`).
    pub fn new_with_hardened_va(
        max_heap_bytes: usize,
        hardened_va: bool,
    ) -> Result<Self, &'static str> {
        let max_heap_bytes = max_heap_bytes.max(4 * 1024 * 1024);
        let nursery_size = DEFAULT_NURSERY_BYTES.min((max_heap_bytes / 8) as u32) & !4095;
        let nursery_start = TEMPLATE_END;
        let nursery_end = nursery_start + nursery_size;
        // Reserve room for template + nursery + two old-gen semi-spaces so major GC can compact in-cage.
        // Live heap memory is bounded by `max_heap_bytes` (`charged_bytes()` <= `max_heap_bytes`);
        // the second semi-space is virtual-only demand-paged VA released via `advise_dontneed` after major GC.
        let old_space_size = ((max_heap_bytes as u32) & !4095).max(2 * 1024 * 1024);
        let cage_len = (nursery_end as usize) + 2 * (old_space_size as usize);
        let cage = Cage::reserve_with_mode(cage_len, hardened_va)?;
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
            remembered_charged_bytes: 0,
            externals: Vec::new(),
            external_free: Vec::new(),
            external_gc_threshold: 4096,
            external_gc_bytes: (max_heap_bytes / 2).min(4 * 1024 * 1024),
            external_bytes: 0,
            shared_external_bytes: 0,
            #[cfg(feature = "shared-memory")]
            shared_atomic_bytes: 0,
            ept: ExternalPointerTable::new(),
            aux_bytes: 0,
            host_arena: None,
            oom_latched: false,
            corrupt: false,
            #[cfg(test)]
            evac_fault: None,
            gc_stress,
            minor_gcs: 0,
            major_gcs: 0,
            minor_telemetry: PauseTelemetry::default(),
            major_telemetry: PauseTelemetry::default(),
        })
    }

    /// Always-on separate minor/major GC pause telemetry snapshot.
    ///
    /// @ref LLP 0005.005#3-deterministic-weakref--always-on-minormajor-gc-pause-telemetry — Heap::stats()
    #[inline]
    pub fn stats(&self) -> HeapStats {
        HeapStats {
            minor_gc_count: self.minor_telemetry.count,
            minor_gc_total_ns: self.minor_telemetry.total_ns,
            minor_gc_total_us: self.minor_telemetry.total_us(),
            minor_gc_max_us: self.minor_telemetry.max_us,
            minor_gc_buckets: self.minor_telemetry.buckets,
            major_gc_count: self.major_telemetry.count,
            major_gc_total_ns: self.major_telemetry.total_ns,
            major_gc_total_us: self.major_telemetry.total_us(),
            major_gc_max_us: self.major_telemetry.max_us,
            major_gc_buckets: self.major_telemetry.buckets,
        }
    }

    /// Returns `true` if OOM is latched or mid-GC corruption terminally poisoned this heap.
    #[inline(always)]
    pub fn is_poisoned(&self) -> bool { self.oom_latched || self.corrupt }

    /// Returns `true` iff mid-GC evacuation aborted and left this heap terminally corrupt.
    #[inline(always)]
    pub fn is_corrupt(&self) -> bool { self.corrupt }

    /// Returns `true` iff a consistent-heap OOM latch is active (recoverable via template reset).
    #[inline(always)]
    pub fn is_oom_latched(&self) -> bool { self.oom_latched }

    #[inline(always)]
    fn active_old_start(&self) -> u32 { if self.old_in_b { self.old_b_start } else { self.old_a_start } }

    #[inline(always)]
    fn active_old_bounds(&self) -> (u32, u32) { let s = self.active_old_start(); (s, s + self.old_space_size) }

    /// Latch an uncatchable consistent-heap OOM for this turn (safe to inspect and reset from template).
    /// Leaves `nursery_ptr` intact as the true allocation watermark; `Vm::sync_state_from_heap`
    /// clamps `VmState.nursery_end = nursery_ptr` so inline C allocators miss immediately.
    pub fn latch_oom(&mut self) {
        self.oom_latched = true;
    }

    /// Terminally poison this heap after a mid-GC evacuation failure (cannot inspect or reset).
    pub fn poison(&mut self) {
        self.corrupt = true;
        // Clamp nursery_ptr to nursery_end so inline bump allocators immediately miss and hit alloc_gc.
        self.nursery_ptr = self.nursery_end;
    }

    #[cfg(test)]
    fn consume_evac_fault(&mut self) -> Result<(), OutOfMemory> {
        match self.evac_fault {
            None => Ok(()),
            Some(EvacFault::OnceAfter(0)) => {
                self.evac_fault = None;
                Err(OutOfMemory)
            }
            Some(EvacFault::OnceAfter(n)) => {
                self.evac_fault = Some(EvacFault::OnceAfter(n - 1));
                Ok(())
            }
            Some(EvacFault::StickyAfter(0)) => Err(OutOfMemory),
            Some(EvacFault::StickyAfter(n)) => {
                self.evac_fault = Some(EvacFault::StickyAfter(n - 1));
                Ok(())
            }
        }
    }

    #[inline(always)]
    pub fn cage_base(&self) -> *mut u8 {
        self.cage.base_ptr()
    }

    #[inline(always)]
    pub fn is_nursery(&self, ptr: HeapPtr32) -> bool {
        let off = ptr.raw();
        off >= self.nursery_start && off < self.nursery_end
    }

    #[inline(always)]
    pub(crate) fn raw_unchecked(&self, ptr: HeapPtr32) -> *mut u8 {
        debug_assert!(!ptr.is_null() && (ptr.raw() as usize) < self.cage.len());
        unsafe { self.cage.base_ptr().add(ptr.raw() as usize) }
    }

    #[inline(always)]
    fn clear_fresh_header(&self, off: u32) {
        if cfg!(debug_assertions) || self.gc_stress {
            unsafe {
                *(self.cage.base_ptr().add(off as usize) as *mut u64) = 0;
            }
        }
    }

    #[inline]
    fn poison_range(&self, start: u32, end: u32) {
        if end > start {
            unsafe {
                core::ptr::write_bytes(
                    self.cage.base_ptr().add(start as usize),
                    POISON_BYTE,
                    (end - start) as usize,
                );
            }
        }
    }

    /// @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — active-region & poison assertions
    #[inline(always)]
    pub fn ptr_to_raw(&self, ptr: HeapPtr32) -> *mut u8 {
        if cfg!(debug_assertions) || self.gc_stress {
            let off = ptr.raw();
            let old_start = self.active_old_start();
            let in_active = (off >= 8 && off < self.template_ptr)
                || (off >= self.nursery_start && off < self.nursery_ptr)
                || (off >= old_start && off < self.old_ptr);
            assert!(
                !ptr.is_null() && (off & 7) == 0 && in_active,
                "stale or invalid HeapPtr32(0x{off:x}): template=[8..0x{:x}), nursery=[0x{:x}..0x{:x}), old=[0x{:x}..0x{:x})",
                self.template_ptr,
                self.nursery_start,
                self.nursery_ptr,
                old_start,
                self.old_ptr,
            );
            let raw = unsafe { self.cage.base_ptr().add(off as usize) };
            let hdr = unsafe { *(raw as *const CellHeader) };
            assert!(
                (hdr.meta & 0xFF) != POISON_BYTE as u32 && !hdr.is_forwarded(),
                "stale read of poisoned/forwarded cell at HeapPtr32(0x{off:x}): meta=0x{:08x}, extra=0x{:08x}",
                hdr.meta,
                hdr.extra,
            );
            return raw;
        }
        // SAFETY: Valid in-cage offset.
        unsafe { self.cage.base_ptr().add(ptr.raw() as usize) }
    }

    /// Bytes currently charged to opt-in `SharedArrayBuffer` (`SharedAtomic`) payloads.
    #[inline(always)]
    pub fn shared_atomic_bytes(&self) -> usize {
        #[cfg(feature = "shared-memory")]
        {
            self.shared_atomic_bytes
        }
        #[cfg(not(feature = "shared-memory"))]
        {
            0
        }
    }

    /// Unified realm byte accounting (live cage + external >16 KiB + HostArena + aux tables).
    #[inline]
    pub fn charged_bytes(&self) -> usize {
        let nursery_used = (self.nursery_ptr - self.nursery_start) as usize;
        let old_start = self.active_old_start();
        let old_used = (self.old_ptr - old_start) as usize;
        let arena_bytes = self
            .host_arena
            .as_ref()
            .map_or(0, |a| a.allocated_bytes().max(a.total_bytes));
        (self.template_ptr as usize)
            + nursery_used
            + old_used
            + self.external_bytes
            + self.shared_external_bytes
            + self.shared_atomic_bytes()
            + arena_bytes
            + self.aux_bytes
    }

    pub fn charge_aux(&mut self, delta: usize) -> Result<(), OutOfMemory> {
        if self.is_poisoned() || self.charged_bytes().saturating_add(delta) > self.max_heap_bytes {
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
        if self.is_poisoned() {
            return;
        }
        unsafe {
            let hdr = self.cage.base_ptr().add(container.raw() as usize) as *mut CellHeader;
            if ((*hdr).meta & FLAG_REMEMBERED) == 0 {
                if self.remembered.len() == self.remembered.capacity() {
                    let next_cap = self.remembered.capacity().saturating_mul(2).max(256);
                    let next_bytes = next_cap.saturating_mul(core::mem::size_of::<u32>());
                    if next_bytes > self.remembered_charged_bytes {
                        let delta = next_bytes - self.remembered_charged_bytes;
                        if self.charge_aux(delta).is_err() {
                            self.latch_oom();
                            return;
                        }
                        self.remembered_charged_bytes = next_bytes;
                    }
                }
                (*hdr).meta |= FLAG_REMEMBERED;
                self.remembered.push(container.raw());
            }
        }
    }

    /// Allocate in the immutable/template region `[8, TEMPLATE_END)` during realm boot.
    pub fn alloc_template(&mut self, size: usize) -> Result<HeapPtr32, OutOfMemory> {
        if self.is_poisoned() {
            return Err(OutOfMemory);
        }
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
        Ok(unsafe { HeapPtr32::new_unchecked(off) })
    }

    /// Fast-path nursery bump allocation. Returns `None` if nursery is full (caller must collect).
    #[inline(always)]
    pub fn try_alloc_nursery(&mut self, size: usize) -> Option<HeapPtr32> {
        if self.is_poisoned() || self.gc_stress {
            return None;
        }
        let size = align8(size) as u32;
        let next = self.nursery_ptr.checked_add(size)?;
        if next <= self.nursery_end
            && self.charged_bytes().saturating_add(size as usize) <= self.max_heap_bytes
        {
            let off = self.nursery_ptr;
            self.nursery_ptr = next;
            self.clear_fresh_header(off);
            Some(unsafe { HeapPtr32::new_unchecked(off) })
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
            self.clear_fresh_header(off);
            Some(unsafe { HeapPtr32::new_unchecked(off) })
        } else {
            None
        }
    }

    #[inline]
    pub fn host_arena_bytes(&self) -> usize { self.host_arena.as_ref().map_or(0, |a| a.total_bytes) }
    pub fn is_in_host_arena(&self, ptr: *const u8) -> bool {
        let Some(a) = self.host_arena.as_ref() else { return false; };
        let p = ptr as usize;
        a.bytes.iter().any(|b| p >= b.as_ptr() as usize && p < b.as_ptr() as usize + b.len())
            || a.slabs.iter().any(|s| p >= s.as_ptr() as usize && p < s.as_ptr() as usize + s.len())
    }

    #[inline]
    pub fn begin_host_arena(&mut self) -> &mut HostArena {
        self.host_arena.get_or_insert_with(HostArena::new)
    }

    /// Cap-checked `HostArena` slice push enforcing `max_heap_bytes` before OS allocation.
    ///
    /// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — cap-checked HostArena
    pub fn host_arena_push_slice(&mut self, data: &[u8]) -> Result<(u32, usize), OutOfMemory> {
        if self.is_poisoned() { return Err(OutOfMemory); }
        let need = self.host_arena.as_ref().map_or_else(
            || if data.len() > 32 * 1024 { data.len() } else { 64 * 1024 },
            |a| a.additional_bytes_for_slice(data.len()),
        );
        if self.charged_bytes().saturating_add(need) > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        let (ptr, len) = self.host_arena.get_or_insert_with(HostArena::new).push_slice(data);
        let handle = self.ept.push_arena_entry(ptr, len, EPT_KIND_STRING);
        Ok((handle, len))
    }

    /// Cap-checked `HostArena` owned-buffer push enforcing `max_heap_bytes`.
    pub fn host_arena_push_bytes(&mut self, data: Box<[u8]>) -> Result<(u32, usize), OutOfMemory> {
        if self.is_poisoned() || self.charged_bytes().saturating_add(data.len()) > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        let (ptr, len) = self.host_arena.get_or_insert_with(HostArena::new).push_bytes(data);
        let handle = self.ept.push_arena_entry(ptr, len, EPT_KIND_STRING);
        Ok((handle, len))
    }

    /// End the turn's `HostArena` safely: triggers a minor GC so any surviving `HostArena`
    /// strings copy-on-promote into old gen, then drops the arena cleanly.
    pub fn end_host_arena(&mut self, roots: &mut dyn RootVisitor) -> Result<(), OutOfMemory> {
        if self.is_poisoned() {
            self.host_arena = None;
            self.ept.clear_arena();
            return Err(OutOfMemory);
        }
        if self.host_arena.is_some() {
            let res = self.collect_minor(roots);
            self.host_arena = None;
            self.ept.clear_arena();
            res?;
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
        if self.is_poisoned() {
            return Err(OutOfMemory);
        }
        let aligned = align8(size);
        let nursery_size = (self.nursery_end - self.nursery_start) as usize;
        if aligned > self.max_heap_bytes {
            self.latch_oom();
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
            self.latch_oom();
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
            self.clear_fresh_header(off);
            return Ok(HeapPtr32::new(off));
        }
        // Still over budget -> run major compacting GC.
        self.collect_major(roots)?;
        if (self.nursery_ptr as usize) + aligned <= (self.nursery_end as usize)
            && self.charged_bytes() + aligned <= self.max_heap_bytes
        {
            let off = self.nursery_ptr;
            self.nursery_ptr += aligned as u32;
            self.clear_fresh_header(off);
            return Ok(HeapPtr32::new(off));
        }
        self.latch_oom();
        Err(OutOfMemory)
    }

    /// Stop-the-world Cheney copying minor GC: evacuates all reachable nursery cells into old gen.
    /// Surviving `HostArena` strings copy-on-promote into regular old-gen strings!
    pub fn collect_minor(&mut self, roots: &mut dyn RootVisitor) -> Result<(), OutOfMemory> {
        if self.is_poisoned() {
            return Err(OutOfMemory);
        }
        let t0 = Instant::now();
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
        let mut weak_cells: Vec<u32> = Vec::new();
        let remembered = core::mem::take(&mut self.remembered);
        for old_off in remembered {
            let hdr = unsafe {
                let p = self.cage.base_ptr().add(old_off as usize) as *mut CellHeader;
                (*p).meta &= !FLAG_REMEMBERED;
                *p
            };
            if !oom {
                self.scan_minor_cell(old_off, hdr, &mut weak_cells, &mut oom);
            }
        }

        // 3. Cheney scan newly evacuated old-gen objects until scan == old_ptr.
        //    Track WeakMap/WeakSet cells encountered so we handle their weak keys cleanly!
        let mut scan = scan_start;
        while scan < self.old_ptr && !oom {
            let p = unsafe { self.cage.base_ptr().add(scan as usize) };
            let hdr = unsafe { *(p as *const CellHeader) };
            let cell_sz = unsafe { cell_byte_size(p) };
            self.scan_minor_cell(scan, hdr, &mut weak_cells, &mut oom);
            scan += align8(cell_sz) as u32;
        }

        // Ephemeron pass for minor GC on any promoted WeakMap/WeakSet:
        // update forwarded nursery keys & evacuate their values; tombstone dead nursery keys!
        if !oom && !weak_cells.is_empty() {
            let mut changed = true;
            while changed && !oom {
                changed = false;
                for &w_off in &weak_cells {
                    let wp = unsafe { self.cage.base_ptr().add(w_off as usize) };
                    let whdr = unsafe { *(wp as *const CellHeader) };
                    let is_map = whdr.kind() == Some(CellKind::WeakMap);
                    let entries_ptr = unsafe { (*(wp as *const CollectionCell)).entries };
                    if entries_ptr.is_null() {
                        continue;
                    }
                    let ep = unsafe { self.cage.base_ptr().add(entries_ptr.raw() as usize) };
                    let elen = unsafe { (*(ep as *const SmallValueArrayCell)).len as usize };
                    let step = if is_map { 2 } else { 1 };
                    let mut i = 0;
                    while i + step <= elen && !oom {
                        let k = unsafe {
                            *(ep.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                                .add(i)
                        };
                        let key_live = if let Some(kp) = k.as_ptr()
                            && !kp.is_null()
                        {
                            if self.is_nursery(kp) {
                                let kh = unsafe { *(self.cage.base_ptr().add(kp.raw() as usize) as *const CellHeader) };
                                if kh.is_forwarded() {
                                    let fwd = HeapPtr32::try_new(kh.extra).unwrap_or_else(|| panic!("corrupt/poisoned forwarding ptr 0x{:08x} (meta=0x{:08x})", kh.extra, kh.meta));
                                    unsafe {
                                        *(ep.add(core::mem::size_of::<SmallValueArrayCell>())
                                            as *mut SmallValue)
                                            .add(i) = SmallValue(fwd.raw() | k.tag());
                                    }
                                    true
                                } else {
                                    false
                                }
                            } else {
                                true
                            }
                        } else {
                            k.is_symbol()
                        };
                        if key_live && is_map {
                            let mut v = unsafe {
                                *(ep.add(core::mem::size_of::<SmallValueArrayCell>())
                                    as *const SmallValue)
                                    .add(i + 1)
                            };
                            let before = self.old_ptr;
                            {
                                let mut evac = MinorEvac {
                                    heap: self,
                                    oom: &mut oom,
                                };
                                evac.visit_small_value(&mut v);
                            }
                            unsafe {
                                *(ep.add(core::mem::size_of::<SmallValueArrayCell>())
                                    as *mut SmallValue)
                                    .add(i + 1) = v;
                            }
                            if self.old_ptr != before {
                                changed = true;
                            }
                        }
                        i += step;
                    }
                }
                while scan < self.old_ptr && !oom {
                    let p = unsafe { self.cage.base_ptr().add(scan as usize) };
                    let hdr = unsafe { *(p as *const CellHeader) };
                    let cell_sz = unsafe { cell_byte_size(p) };
                    if self.scan_minor_cell(scan, hdr, &mut weak_cells, &mut oom) {
                        changed = true;
                    }
                    scan += align8(cell_sz) as u32;
                }
            }
            // Clear dead nursery keys from WeakMap/WeakSet entries before resetting nursery!
            self.clear_dead_weak_entries(&weak_cells, |kp| self.is_nursery(kp));
        }

        if oom {
            // Old gen filled during minor evacuation -> escalate to full major GC using the
            // same pause start instant so the stop-the-world pause is recorded once (as major).
            return self.collect_major_inner(roots, false, t0).map(|_| ());
        }

        // Reset nursery bump pointer! Dead nursery cells cost zero work.
        // @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — poison evacuated nursery
        let old_nursery_ptr = self.nursery_ptr;
        self.nursery_ptr = self.nursery_start;
        if cfg!(debug_assertions) || self.gc_stress {
            self.poison_range(self.nursery_start, old_nursery_ptr);
        }
        if self.remembered_charged_bytes > 0 {
            self.release_aux(self.remembered_charged_bytes);
            self.remembered_charged_bytes = 0;
        }
        self.ept.clear_borrowed_arena();
        self.minor_gcs += 1;
        self.minor_telemetry.record(t0.elapsed().as_nanos() as u64);
        Ok(())
    }

    fn scan_minor_cell(
        &mut self,
        off: u32,
        hdr: CellHeader,
        weak_cells: &mut Vec<u32>,
        oom: &mut bool,
    ) -> bool {
        if matches!(hdr.kind(), Some(CellKind::WeakMap | CellKind::WeakSet)) {
            weak_cells.push(off);
            let p = unsafe { self.cage.base_ptr().add(off as usize) };
            let mut evac = MinorEvac { heap: self, oom };
            unsafe {
                let c = &mut *(p as *mut CollectionCell);
                evac.visit_ptr(&mut c.proto); evac.visit_ptr(&mut c.props); evac.visit_ptr(&mut c.hash_table);
                if !c.entries.is_null() {
                    let ep = evac.heap.cage_base().add(c.entries.raw() as usize) as *mut CellHeader;
                    (*ep).meta |= FLAG_WEAK_ENTRIES;
                    evac.visit_ptr(&mut c.entries);
                }
            }
            true
        } else {
            let mut evac = MinorEvac { heap: self, oom };
            unsafe { scan_cell_pointers(evac.heap.cage_base(), HeapPtr32::new(off), &mut evac) };
            false
        }
    }

    /// Stop-the-world compacting major GC: evacuates all reachable cells (nursery + from-space old)
    /// into the alternate old semi-space, sweeps unmarked external payloads, and advises OS on freed pages.
    /// Live `WeakRef` targets are treated as strong roots for 100% deterministic execution.
    pub fn collect_major(&mut self, roots: &mut dyn RootVisitor) -> Result<(), OutOfMemory> {
        self.collect_major_inner(roots, false, Instant::now()).map(|_| ())
    }

    /// Explicit between-turn checkpoint major GC that traces `WeakRef` targets weakly after the
    /// strong + ephemeron fixpoint and clears unmarked targets to `SmallValue::UNDEFINED`.
    /// Returns the number of `WeakRef` cells cleared.
    ///
    /// @ref LLP 0005.005#3-deterministic-weakref--always-on-minormajor-gc-pause-telemetry — deterministic WeakRef clearing checkpoint
    pub fn collect_major_clearing_weak_refs(
        &mut self,
        roots: &mut dyn RootVisitor,
    ) -> Result<usize, OutOfMemory> {
        self.collect_major_inner(roots, true, Instant::now())
    }

    fn collect_major_inner(
        &mut self,
        roots: &mut dyn RootVisitor,
        clear_weak_refs: bool,
        t0: Instant,
    ) -> Result<usize, OutOfMemory> {
        if self.is_poisoned() {
            return Err(OutOfMemory);
        }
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
        roots.begin_major_gc();
        {
            let mut evac = MajorEvac { heap: self, oom: &mut oom };
            roots.visit_roots(&mut evac);
        }

        // Also scan the template region `[8, template_ptr)` since templates can hold pointers to old-gen objects.
        let mut tscan = 8u32;
        while tscan < self.template_ptr && !oom {
            let p = unsafe { self.cage.base_ptr().add(tscan as usize) };
            let hdr = unsafe { *(p as *const CellHeader) };
            let cell_sz = unsafe { cell_byte_size(p) };
            let mut evac = MajorEvac { heap: self, oom: &mut oom };
            unsafe { scan_cell_pointers(evac.heap.cage_base(), HeapPtr32::new(tscan), &mut evac) };
            if hdr.kind() == Some(CellKind::NativeFn) {
                let nf = unsafe { &mut *(p as *mut NativeFnCell) };
                roots.on_live_native_fn(nf.header.extra, &mut nf.bound_cap, &mut evac);
                if nf.header.aux() != 0 {
                    roots.on_live_host_cap(nf.header.extra, nf.bound_cap, nf.header.aux());
                }
            }
            tscan += align8(cell_sz) as u32;
        }

        // Cheney scan all evacuated cells in to-space, deferring WeakMap/WeakSet keys to ephemeron fixpoint!
        let mut weak_cells: Vec<u32> = Vec::new();
        let mut weak_refs: Vec<u32> = Vec::new();
        let mut scan = to_start;
        while scan < self.old_ptr && !oom {
            let p = unsafe { self.cage.base_ptr().add(scan as usize) };
            let hdr = unsafe { *(p as *const CellHeader) };
            let cell_sz = unsafe { cell_byte_size(p) };
            self.scan_major_cell(
                scan,
                hdr,
                roots,
                &mut weak_cells,
                if clear_weak_refs { Some(&mut weak_refs) } else { None },
                &mut oom,
            );
            scan += align8(cell_sz) as u32;
        }

        // True ephemeron fixpoint convergence loop for WeakMap / WeakSet before advising from-space!
        if !oom && !weak_cells.is_empty() {
            let to_end = to_start + self.old_space_size;
            let mut changed = true;
            while changed && !oom {
                changed = false;
                for &w_off in &weak_cells {
                    let wp = unsafe { self.cage.base_ptr().add(w_off as usize) };
                    let is_map = unsafe { (*(wp as *const CellHeader)).kind() } == Some(CellKind::WeakMap);
                    let entries_ptr = unsafe { (*(wp as *const CollectionCell)).entries };
                    if entries_ptr.is_null() {
                        continue;
                    }
                    let ep = unsafe { self.cage.base_ptr().add(entries_ptr.raw() as usize) };
                    let elen = unsafe { (*(ep as *const SmallValueArrayCell)).len as usize };
                    let step = if is_map { 2 } else { 1 };
                    let mut i = 0;
                    while i + step <= elen && !oom {
                        let k = unsafe {
                            *(ep.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                                .add(i)
                        };
                        let key_live = if let Some(kp) = k.as_ptr()
                            && !kp.is_null()
                        {
                            let already_live = kp.raw() < TEMPLATE_END || (kp.raw() >= to_start && kp.raw() < to_end);
                            if already_live {
                                true
                            } else {
                                let kh = unsafe { *(self.cage.base_ptr().add(kp.raw() as usize) as *const CellHeader) };
                                if kh.is_forwarded() {
                                    let mut fwd = HeapPtr32::try_new(kh.extra).unwrap_or_else(|| panic!("corrupt/poisoned forwarding ptr 0x{:08x} (meta=0x{:08x})", kh.extra, kh.meta));
                                    if !(fwd.raw() >= to_start && fwd.raw() < to_end) {
                                        let fh = unsafe {
                                            *(self.cage.base_ptr().add(fwd.raw() as usize) as *const CellHeader)
                                        };
                                        if fh.is_forwarded() {
                                            fwd = HeapPtr32::try_new(fh.extra).unwrap_or_else(|| panic!("corrupt/poisoned forwarding ptr 0x{:08x} (meta=0x{:08x})", fh.extra, fh.meta));
                                        }
                                    }
                                    if fwd.raw() >= to_start && fwd.raw() < to_end {
                                        unsafe {
                                            *(ep.add(core::mem::size_of::<SmallValueArrayCell>())
                                                as *mut SmallValue)
                                                .add(i) = SmallValue(fwd.raw() | k.tag());
                                        }
                                        true
                                    } else {
                                        false
                                    }
                                } else {
                                    false
                                }
                            }
                        } else {
                            k.is_symbol()
                        };
                        if key_live && is_map {
                            let mut v = unsafe {
                                *(ep.add(core::mem::size_of::<SmallValueArrayCell>())
                                    as *const SmallValue)
                                    .add(i + 1)
                            };
                            let before = self.old_ptr;
                            {
                                let mut evac = MajorEvac {
                                    heap: self,
                                    oom: &mut oom,
                                };
                                evac.visit_small_value(&mut v);
                            }
                            unsafe {
                                *(ep.add(core::mem::size_of::<SmallValueArrayCell>())
                                    as *mut SmallValue)
                                    .add(i + 1) = v;
                            }
                            if self.old_ptr != before {
                                changed = true;
                            }
                        }
                        i += step;
                    }
                }
                while scan < self.old_ptr && !oom {
                    let p = unsafe { self.cage.base_ptr().add(scan as usize) };
                    let hdr = unsafe { *(p as *const CellHeader) };
                    let cell_sz = unsafe { cell_byte_size(p) };
                    if self.scan_major_cell(
                        scan,
                        hdr,
                        roots,
                        &mut weak_cells,
                        if clear_weak_refs { Some(&mut weak_refs) } else { None },
                        &mut oom,
                    ) {
                        changed = true;
                    }
                    scan += align8(cell_sz) as u32;
                }
            }
            // Clear dead entries whose keys were never forwarded to to-space!
            self.clear_dead_weak_entries(&weak_cells, |kp| {
                !(kp.raw() < TEMPLATE_END || (kp.raw() >= to_start && kp.raw() < to_end))
            });
        }

        let cleared_weak_refs = if !oom && clear_weak_refs && !weak_refs.is_empty() {
            let to_end = to_start + self.old_space_size;
            unsafe { resolve_weak_refs_after_major(self.cage.base_ptr(), &weak_refs, to_start, to_end) }
        } else {
            0
        };

        if oom {
            self.major_telemetry.record(t0.elapsed().as_nanos() as u64);
            // Evacuation aborted mid-flight after flipping spaces and forwarding earlier roots.
            // Preserve source state (do not sweep externals, advise from-space away, or rewind
            // nursery_ptr) and terminally poison this heap before returning OutOfMemory.
            roots.finish_major_gc(false);
            self.poison();
            return Err(OutOfMemory);
        }
        roots.finish_major_gc(true);
        self.ept.clear_borrowed_arena();
        if self.remembered_charged_bytes > 0 {
            self.release_aux(self.remembered_charged_bytes);
            self.remembered_charged_bytes = 0;
        }

        // Sweep unmarked external payloads, trim trailing dead slots, and rebuild O(1) freelist.
        let (mut new_ext_bytes, mut new_shared_bytes, mut live_count) = (0usize, 0usize, 0usize);
        #[cfg(feature = "shared-memory")]
        let mut new_shared_atomic_bytes = 0usize;
        for (i, ext) in self.externals.iter_mut().enumerate() {
            if ext.live && ext.marked {
                #[cfg(feature = "shared-memory")]
                if ext.data.is_shared_atomic() {
                    new_shared_atomic_bytes += ext.data.byte_len();
                } else if ext.data.is_shared() {
                    new_shared_bytes += ext.data.byte_len();
                } else {
                    new_ext_bytes += ext.data.byte_len();
                }
                #[cfg(not(feature = "shared-memory"))]
                if ext.data.is_shared() {
                    new_shared_bytes += ext.data.byte_len();
                } else {
                    new_ext_bytes += ext.data.byte_len();
                }
                live_count += 1;
            } else if ext.live {
                ext.live = false;
                ext.used_len = 0;
                ext.data = ExternalBacking::empty();
                self.ept.clear_gc_entry(i as u32);
            }
        }
        while self.externals.last().is_some_and(|e| !e.live) { self.externals.pop(); }
        self.ept.truncate_gc(self.externals.len());
        self.external_free.clear();
        for (i, ext) in self.externals.iter().enumerate() {
            if !ext.live { self.external_free.push(i as u32); }
        }
        self.external_bytes = new_ext_bytes;
        self.shared_external_bytes = new_shared_bytes;
        #[cfg(feature = "shared-memory")]
        {
            self.shared_atomic_bytes = new_shared_atomic_bytes;
        }
        self.external_gc_threshold = (live_count * 2).max(4096);
        self.external_gc_bytes = new_ext_bytes
            .saturating_mul(2)
            .max(4 * 1024 * 1024)
            .min(self.max_heap_bytes / 2);

        // Poison retired from-space & nursery in debug/stress mode; release OS pages in release!
        // @ref LLP 0005.001#tier-1--rootscope-scope-branded-handlescope-and-from-space-poisoning — poison retired semi-space
        let old_nursery_ptr = self.nursery_ptr;
        self.nursery_ptr = self.nursery_start;
        if cfg!(debug_assertions) || self.gc_stress {
            self.poison_range(from_start, prev_old_ptr);
            self.poison_range(self.nursery_start, old_nursery_ptr);
        } else if prev_old_ptr > from_start {
            self.cage
                .advise_dontneed(from_start as usize, (prev_old_ptr - from_start) as usize);
        }

        self.major_telemetry.record(t0.elapsed().as_nanos() as u64);
        if self.charged_bytes() > self.max_heap_bytes {
            self.latch_oom();
            return Err(OutOfMemory);
        }
        Ok(cleared_weak_refs)
    }

    /// Clear and compact dead weak collection entries after minor/major ephemeron fixpoints.
    ///
    /// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — post-fixpoint WeakMap/WeakSet in-place compaction
    fn clear_dead_weak_entries<F: Fn(HeapPtr32) -> bool>(&self, weak_cells: &[u32], is_dead: F) {
        let base = self.cage.base_ptr();
        for &w_off in weak_cells {
            let wp = unsafe { base.add(w_off as usize) };
            let is_map = unsafe { (*(wp as *const CellHeader)).kind() } == Some(CellKind::WeakMap);
            let entries_ptr = unsafe { (*(wp as *const CollectionCell)).entries };
            if entries_ptr.is_null() { continue; }
            let ep = unsafe { base.add(entries_ptr.raw() as usize) };
            let elen = unsafe { (*(ep as *const SmallValueArrayCell)).len as usize };
            let step = if is_map { 2 } else { 1 };
            let slots = unsafe {
                core::slice::from_raw_parts_mut(ep.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue, elen)
            };
            let (mut write, mut i) = (0usize, 0usize);
            while i + step <= elen {
                let keep = slots[i] != SmallValue::EMPTY
                    && slots[i].as_ptr().is_none_or(|kp| !kp.is_null() && !is_dead(kp));
                if keep {
                    if write != i {
                        slots[write] = slots[i];
                        if is_map { slots[write + 1] = slots[i + 1]; }
                    }
                    write += step;
                }
                i += step;
            }
            slots[write..elen].fill(SmallValue::EMPTY);
            unsafe {
                (*(ep as *mut SmallValueArrayCell)).len = write as u32;
                (*(wp as *mut CollectionCell)).header.extra = (write / step) as u32;
            }
        }
    }

    fn scan_major_cell(
        &mut self,
        off: u32,
        hdr: CellHeader,
        roots: &mut dyn RootVisitor,
        weak_cells: &mut Vec<u32>,
        weak_refs: Option<&mut Vec<u32>>,
        oom: &mut bool,
    ) -> bool {
        let p = unsafe { self.cage.base_ptr().add(off as usize) };
        if matches!(hdr.kind(), Some(CellKind::WeakMap | CellKind::WeakSet)) {
            weak_cells.push(off);
            let mut evac = MajorEvac { heap: self, oom };
            unsafe {
                let c = &mut *(p as *mut CollectionCell);
                evac.visit_ptr(&mut c.proto); evac.visit_ptr(&mut c.props); evac.visit_ptr(&mut c.hash_table);
                if !c.entries.is_null() {
                    let ep = evac.heap.cage_base().add(c.entries.offset() as usize) as *mut CellHeader;
                    (*ep).meta |= FLAG_WEAK_ENTRIES;
                    evac.visit_ptr(&mut c.entries);
                }
            }
            true
        } else if hdr.kind() == Some(CellKind::WeakRef)
            && let Some(wr_list) = weak_refs
        {
            wr_list.push(off);
            let mut evac = MajorEvac { heap: self, oom };
            unsafe {
                let wr = &mut *(p as *mut WeakRefCell);
                evac.visit_ptr(&mut wr.proto);
                evac.visit_ptr(&mut wr.props);
            }
            false
        } else {
            let mut evac = MajorEvac { heap: self, oom };
            unsafe { scan_cell_pointers(evac.heap.cage_base(), HeapPtr32::new(off), &mut evac) };
            if hdr.kind() == Some(CellKind::NativeFn) {
                let nf = unsafe { &mut *(p as *mut NativeFnCell) };
                roots.on_live_native_fn(nf.header.extra, &mut nf.bound_cap, &mut evac);
                if nf.header.aux() != 0 {
                    roots.on_live_host_cap(nf.header.extra, nf.bound_cap, nf.header.aux());
                }
            }
            false
        }
    }

    fn evacuate_cell(&mut self, ptr: HeapPtr32) -> Result<HeapPtr32, OutOfMemory> {
        let (to_start, to_end) = self.active_old_bounds();
        let base = self.cage.base_ptr();
        let src = self.raw_unchecked(ptr);
        let hdr = unsafe { *(src as *const CellHeader) };
        if hdr.is_forwarded() {
            let fwd = HeapPtr32::try_new(hdr.extra).unwrap_or_else(|| panic!("corrupt/poisoned forwarding ptr 0x{:08x} (meta=0x{:08x})", hdr.extra, hdr.meta));
            if fwd.raw() >= to_start && fwd.raw() < to_end {
                return Ok(fwd);
            }
            // Forwarded to old from-space during an aborted minor GC; follow into to-space.
            let final_dst = self.evacuate_cell(fwd)?;
            unsafe {
                let fwd_hdr = base.add(ptr.raw() as usize) as *mut CellHeader;
                (*fwd_hdr).extra = final_dst.raw();
            }
            return Ok(final_dst);
        }

        #[cfg(test)]
        self.consume_evac_fault()?;

        // Copy-on-promotion for HostArena-backed nursery strings!
        if hdr.kind() == Some(CellKind::StringExternal) && (hdr.flags() & FLAG_HOST_ARENA) != 0 {
            let ext = unsafe { &*(src as *const StringExternalCell) };
            let byte_len = ext.byte_len as usize;
            let src_ptr = self
                .ept
                .resolve(ext.ept_handle, EPT_KIND_STRING)
                .filter(|&(_, elen)| byte_len <= elen)
                .map(|(p, _)| p)
                .ok_or(OutOfMemory)?;
            let dst_off = if byte_len <= LARGE_PAYLOAD_THRESHOLD {
                let sz = string_inline_size(byte_len);
                let dst = self.alloc_old_raw(sz).ok_or(OutOfMemory)?;
                unsafe {
                    let dst_ptr = base.add(dst.raw() as usize);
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
                        src_ptr,
                        dst_ptr.add(core::mem::size_of::<StringInlineCell>()),
                        byte_len,
                    );
                }
                dst
            } else {
                // Large >16 KiB HostArena string promotes to an owned external payload.
                let cell_sz = align8(core::mem::size_of::<StringExternalCell>()) as u32;
                if self.old_ptr.checked_add(cell_sz).is_none_or(|n| n > self.old_limit) {
                    return Err(OutOfMemory);
                }
                let slice = unsafe { core::slice::from_raw_parts(src_ptr, byte_len) };
                let (ext_id, ept_handle) =
                    self.alloc_external(slice.to_vec().into_boxed_slice(), EPT_KIND_STRING)?;
                self.externals[ext_id as usize].marked = true;
                let dst = self
                    .alloc_old_raw(core::mem::size_of::<StringExternalCell>())
                    .ok_or(OutOfMemory)?;
                unsafe {
                    let s = base.add(dst.raw() as usize) as *mut StringExternalCell;
                    (*s).header = CellHeader::new(
                        CellKind::StringExternal,
                        (hdr.flags() & FLAG_TWO_BYTE) | FLAG_EXTERNAL,
                        0,
                        hdr.extra,
                    );
                    (*s).hash = ext.hash;
                    (*s).ext_id = ext_id;
                    (*s).ept_handle = ept_handle;
                    (*s).ept_pad = 0;
                    (*s).byte_len = ext.byte_len;
                    (*s).pad = 0;
                }
                dst
            };
            unsafe {
                let fwd = src as *mut CellHeader;
                (*fwd).meta |= FLAG_FORWARDED;
                (*fwd).extra = dst_off.raw();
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
            Some(CellKind::BigInt) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                let bi = unsafe { &*(src as *const BigIntCell) };
                let ext_id = bi.inline_i64 as u32;
                if let Some(slot) = self.externals.get_mut(ext_id as usize) {
                    slot.marked = true;
                }
            }
            _ => {}
        }

        let sz = unsafe { cell_byte_size(src) };
        let dst = self.alloc_old_raw(sz).ok_or(OutOfMemory)?;
        unsafe {
            core::ptr::copy_nonoverlapping(src, base.add(dst.raw() as usize), sz);
            let fwd = src as *mut CellHeader;
            (*fwd).meta |= FLAG_FORWARDED;
            (*fwd).extra = dst.raw();
        }
        Ok(dst)
    }

    /// Raw template region bytes `[0..template_ptr]` for `IBS0` snapshot serialization.
    ///
    /// @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — template region export
    pub fn template_snapshot(&self) -> &[u8] {
        unsafe { core::slice::from_raw_parts(self.cage.base_ptr(), self.template_ptr as usize) }
    }

    /// Starting offset of the specified old semi-space (`old_b_start` if `old_in_b`, else `old_a_start`).
    pub fn old_start_for(&self, old_in_b: bool) -> u32 {
        if old_in_b { self.old_b_start } else { self.old_a_start }
    }

    /// Active old semi-space snapshot `(old_start, old_in_b, bytes)` (call after `collect_major`).
    ///
    /// @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — compacted old-gen export
    pub fn old_space_snapshot(&self) -> (u32, bool, &[u8]) {
        let start = self.active_old_start();
        let len = (self.old_ptr - start) as usize;
        let bytes = unsafe { core::slice::from_raw_parts(self.cage.base_ptr().add(start as usize), len) };
        (start, self.old_in_b, bytes)
    }

    /// External payload table for `IBS0` snapshot serialization.
    pub fn externals_ref(&self) -> &[ExternalPayload] {
        &self.externals
    }

    /// Walk all live cells in template `[8..template_ptr)` and active old semi-space `[old_start..old_ptr)`.
    pub fn for_each_live_cell<F: FnMut(HeapPtr32, CellHeader, *const u8)>(&self, mut f: F) {
        let base = self.cage.base_ptr();
        for (start, end) in [(8u32, self.template_ptr), (self.active_old_start(), self.old_ptr)] {
            let mut off = start;
            while off < end {
                let p = unsafe { base.add(off as usize) };
                let hdr = unsafe { *(p as *const CellHeader) };
                let sz = unsafe { cell_byte_size(p) };
                f(HeapPtr32::new(off), hdr, p);
                off += align8(sz) as u32;
            }
        }
    }

    /// Restore compacted `IBS0` regions into this heap and rebind all raw `data_ptr` fields.
    ///
    /// @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — snapshot restore & pointer rebinding
    pub fn restore_snapshot_regions(
        &mut self,
        template: &[u8],
        old_in_b: bool,
        old_bytes: &[u8],
        externals: Vec<ExternalPayload>,
    ) -> Result<(), OutOfMemory> {
        let old_start = if old_in_b { self.old_b_start } else { self.old_a_start };
        self.restore_regions_inner(template, old_in_b, old_start, old_bytes, externals, None)
    }

    /// In-place zero-`mmap` reset from a `RealmTemplate`, relocating old-gen offsets if geometry differs.
    ///
    /// @ref LLP 0006.001#3-native-lockdown--fast-pooled-realmtemplate-reset-replacing-preludejs-shims--per-call-mmap — zero-mmap reset
    /// Restore compacted `RealmTemplate` regions in-place, reusing existing `self.externals`
    /// capacity and matching-length `Owned` buffers to eliminate per-reset `malloc`/`free`.
    ///
    /// @ref LLP 0007.013#21-realmtemplate-parallel-content-id-in-place-external-reuse--module-prefix-reuse-realm_templaters-gcrs — in-place template external buffer reuse
    pub fn restore_template_regions(
        &mut self,
        template: &[u8],
        saved_old_start: u32,
        old_bytes: &[u8],
        tmpl_externals: &[Option<std::sync::Arc<[u8]>>],
    ) -> Result<(), OutOfMemory> {
        if self.corrupt || template.len() > TEMPLATE_END as usize || old_bytes.len() > self.old_space_size as usize {
            return Err(OutOfMemory);
        }
        let ext_bytes: usize = tmpl_externals.iter().filter_map(|s| s.as_ref()).map(|b| b.len()).sum();
        if template.len() + old_bytes.len() + ext_bytes > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        self.externals.truncate(tmpl_externals.len());
        for (i, slot) in tmpl_externals.iter().enumerate() {
            match slot {
                Some(src) if i < self.externals.len() => {
                    let dst = &mut self.externals[i];
                    if let ExternalBacking::Owned(b) = &mut dst.data && b.len() == src.len() {
                        b.copy_from_slice(src);
                    } else {
                        dst.data = ExternalBacking::Owned(src.as_ref().to_vec().into_boxed_slice());
                    }
                    (dst.used_len, dst.marked, dst.live) = (src.len(), true, true);
                }
                Some(src) => self.externals.push(ExternalPayload {
                    data: ExternalBacking::Owned(src.as_ref().to_vec().into_boxed_slice()),
                    used_len: src.len(),
                    marked: true,
                    live: true,
                }),
                None if i < self.externals.len() => self.externals[i] = ExternalPayload::empty(),
                None => self.externals.push(ExternalPayload::empty()),
            }
        }
        let dst = self.old_a_start;
        let reloc = (saved_old_start != dst).then_some(saved_old_start);
        self.restore_regions_commit(template, false, dst, old_bytes, reloc, ext_bytes, 0, 0)
    }

    fn restore_regions_inner(
        &mut self,
        template: &[u8],
        old_in_b: bool,
        old_start: u32,
        old_bytes: &[u8],
        externals: Vec<ExternalPayload>,
        relocate_from: Option<u32>,
    ) -> Result<(), OutOfMemory> {
        if self.corrupt || template.len() > TEMPLATE_END as usize || old_bytes.len() > self.old_space_size as usize {
            return Err(OutOfMemory);
        }
        let (mut ext_bytes, mut shared_bytes) = (0usize, 0usize);
        #[cfg(feature = "shared-memory")]
        let mut shared_atomic = 0usize;
        #[cfg(not(feature = "shared-memory"))]
        let shared_atomic = 0usize;
        for e in externals.iter().filter(|e| e.live) {
            #[cfg(feature = "shared-memory")]
            if e.data.is_shared_atomic() { shared_atomic += e.data.byte_len(); continue; }
            if e.data.is_shared() { shared_bytes += e.data.byte_len(); } else { ext_bytes += e.data.byte_len(); }
        }
        if template.len() + old_bytes.len() + ext_bytes + shared_bytes + shared_atomic > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        self.externals = externals;
        self.restore_regions_commit(template, old_in_b, old_start, old_bytes, relocate_from, ext_bytes, shared_bytes, shared_atomic)
    }

    #[allow(clippy::too_many_arguments)]
    fn restore_regions_commit(
        &mut self,
        template: &[u8],
        old_in_b: bool,
        old_start: u32,
        old_bytes: &[u8],
        relocate_from: Option<u32>,
        ext_bytes: usize,
        shared_bytes: usize,
        shared_atomic: usize,
    ) -> Result<(), OutOfMemory> {
        assert!((template.len() & 7) == 0 && (old_bytes.len() & 7) == 0, "snapshot regions must be 8-byte aligned");
        unsafe {
            let base = self.cage.base_ptr();
            core::ptr::copy_nonoverlapping(template.as_ptr(), base, template.len());
            core::ptr::copy_nonoverlapping(old_bytes.as_ptr(), base.add(old_start as usize), old_bytes.len());
        }
        self.template_ptr = template.len() as u32;
        self.old_in_b = old_in_b;
        self.old_ptr = old_start + old_bytes.len() as u32;
        self.old_limit = old_start + self.old_space_size;
        self.nursery_ptr = self.nursery_start;
        self.remembered.clear();
        self.remembered_charged_bytes = 0;
        self.host_arena = None;
        self.ept.clear_arena();
        self.ept.clear_all_gc();
        self.aux_bytes = 0;
        self.external_free.clear();
        let mut live_ext = 0usize;
        for (i, e) in self.externals.iter().enumerate() {
            if e.live { live_ext += 1; } else { self.external_free.push(i as u32); }
        }
        self.external_gc_threshold = (live_ext * 2).max(4096);
        self.external_gc_bytes = (self.max_heap_bytes / 2).min(4 * 1024 * 1024);
        self.external_bytes = ext_bytes;
        self.shared_external_bytes = shared_bytes;
        #[cfg(feature = "shared-memory")]
        {
            self.shared_atomic_bytes = shared_atomic;
        }
        #[cfg(not(feature = "shared-memory"))]
        let _ = shared_atomic;
        if let Some(src_start) = relocate_from {
            let src_end = src_start + old_bytes.len() as u32;
            let base = self.cage.base_ptr();
            let mut reloc = RelocateVisitor { src_start, src_end, dst_start: old_start };
            for (start, end) in [(8u32, self.template_ptr), (old_start, self.old_ptr)] {
                let mut off = start;
                while off < end {
                    let p = unsafe { base.add(off as usize) };
                    let sz = unsafe { cell_byte_size(p) };
                    unsafe { scan_cell_pointers(base, HeapPtr32::new(off), &mut reloc) };
                    off += align8(sz) as u32;
                }
            }
        }
        if !self.externals.is_empty()
            && let Err(e) = self.rebind_external_ptrs()
        {
            self.poison();
            return Err(e);
        }
        self.oom_latched = false;
        Ok(())
    }
}

pub use crate::gc_telemetry::{RootVisitor, SlotVisitor};

struct RelocateVisitor { src_start: u32, src_end: u32, dst_start: u32 }
impl SlotVisitor for RelocateVisitor {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32) {
        let raw = slot.raw();
        if raw >= self.src_start && raw < self.src_end {
            *slot = HeapPtr32::new(raw - self.src_start + self.dst_start);
        }
    }
}

struct MinorEvac<'a> { heap: &'a mut Heap, oom: &'a mut bool }
impl SlotVisitor for MinorEvac<'_> {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32) {
        if *self.oom || slot.is_null() || !self.heap.is_nursery(*slot) { return; }
        match self.heap.evacuate_cell(*slot) {
            Ok(new_ptr) => *slot = new_ptr,
            Err(OutOfMemory) => *self.oom = true,
        }
    }
}

struct MajorEvac<'a> { heap: &'a mut Heap, oom: &'a mut bool }
impl SlotVisitor for MajorEvac<'_> {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32) {
        if *self.oom || slot.is_null() || slot.raw() < TEMPLATE_END { return; }
        let to_start = if self.heap.old_in_b { self.heap.old_b_start } else { self.heap.old_a_start };
        if slot.raw() >= to_start && slot.raw() < to_start + self.heap.old_space_size { return; }
        match self.heap.evacuate_cell(*slot) {
            Ok(new_ptr) => *slot = new_ptr,
            Err(OutOfMemory) => *self.oom = true,
        }
    }
}
