//! Always-on GC pause telemetry (`HeapStats`), cell pointer scanning, and deterministic
//! post-fixpoint `WeakRef` clearing helpers.
//!
//! @ref LLP 0005.005#3-deterministic-weakref--always-on-minormajor-gc-pause-telemetry — GC pause telemetry & WeakRef clearing

use crate::cell::{
    ArrayBufferCell, ArrayCell, CellHeader, CellKind, ClosureCell, CollectionCell, FLAG_MARKED,
    FLAG_WEAK_ENTRIES,
    NativeFnCell, ObjectCell, PromiseCell, ProxyCell, RegExpCell, SmallValueArrayCell,
    StringSliceCell, TypedArrayCell, UpvalCell, WeakRefCell,
};
use crate::gc::TEMPLATE_END;
use ibex_value::{HeapPtr32, SmallValue, Value};

pub trait SlotVisitor {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32);
    fn visit_value(&mut self, slot: &mut Value) {
        if let Some(mut p) = slot.as_ptr()
            && !p.is_null()
        {
            let tag = slot.raw() & ibex_value::PTAG_MASK;
            self.visit_ptr(&mut p);
            *slot = Value(tag | (p.raw() as u64));
        }
    }
    fn visit_small_value(&mut self, slot: &mut SmallValue) {
        if let Some(mut p) = slot.as_ptr()
            && !p.is_null()
        {
            let tag = slot.tag();
            self.visit_ptr(&mut p);
            *slot = SmallValue(p.raw() | tag);
        }
    }
}

pub trait RootVisitor {
    fn visit_roots(&mut self, visitor: &mut dyn SlotVisitor);
    fn begin_major_gc(&mut self) {}
    fn on_live_native_fn(
        &mut self,
        _builtin_id: u32,
        _bound_cap: &mut u32,
        _visitor: &mut dyn SlotVisitor,
    ) {
    }
    fn on_live_host_cap(&mut self, _builtin_id: u32, _slot: u32, _aux: u16) {}
    fn on_live_object_shape(&mut self, _shape_id: u32) {}
    fn finish_major_gc(&mut self, _commit: bool) {}
}

/// Number of fixed log2 microsecond histogram buckets for GC pause telemetry.
/// - Bucket `0`: `< 1 µs` (`0..1_000 ns`)
/// - Bucket `k` (`1..=22`): `[2^(k-1), 2^k) µs`
/// - Bucket `23`: `>= 2^22 µs` (`>= 4.194 s`)
pub const GC_HIST_BUCKETS: usize = 24;

/// Map a pause duration in whole microseconds to its fixed log2 histogram bucket (`0..24`).
#[inline]
pub const fn pause_bucket_index(us: u64) -> usize {
    if us == 0 {
        0
    } else {
        let idx = (64 - us.leading_zeros()) as usize;
        if idx >= GC_HIST_BUCKETS {
            GC_HIST_BUCKETS - 1
        } else {
            idx
        }
    }
}

/// Compact per-generation always-on GC pause accumulator (zero heap allocations).
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct PauseTelemetry {
    pub count: u64,
    pub total_ns: u64,
    pub max_us: u64,
    pub buckets: [u64; GC_HIST_BUCKETS],
}

impl PauseTelemetry {
    #[inline]
    pub fn record(&mut self, elapsed_ns: u64) {
        let us = elapsed_ns / 1_000;
        self.count = self.count.saturating_add(1);
        self.total_ns = self.total_ns.saturating_add(elapsed_ns);
        if us > self.max_us {
            self.max_us = us;
        }
        self.buckets[pause_bucket_index(us)] += 1;
    }

    #[inline]
    pub fn total_us(&self) -> u64 {
        self.total_ns / 1_000
    }
}

/// Always-on separate minor and major GC pause counters and log2 microsecond histograms
/// reported via `Heap::stats()`, `Vm::heap_stats()`, and `ibex3 --stats`.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct HeapStats {
    pub minor_gc_count: u64,
    pub minor_gc_total_ns: u64,
    pub minor_gc_total_us: u64,
    pub minor_gc_max_us: u64,
    pub minor_gc_buckets: [u64; GC_HIST_BUCKETS],
    pub major_gc_count: u64,
    pub major_gc_total_ns: u64,
    pub major_gc_total_us: u64,
    pub major_gc_max_us: u64,
    pub major_gc_buckets: [u64; GC_HIST_BUCKETS],
}

/// Trace all in-cage pointer fields of a single cell.
///
/// Note: `CellKind::WeakRef` traces `target` **strongly** here so allocation-triggered minor/major
/// GCs never clear `WeakRef` targets non-deterministically. Weak clearing runs ONLY in
/// `Heap::collect_major_clearing_weak_refs`.
///
/// # Safety
/// `cell` must point to a valid live cell inside `cage_base`.
pub unsafe fn scan_cell_pointers(cage_base: *mut u8, cell: HeapPtr32, v: &mut dyn SlotVisitor) {
    let p = unsafe { cage_base.add(cell.offset() as usize) };
    let hdr = unsafe { *(p as *const CellHeader) };
    let _ = FLAG_MARKED;
    match hdr.kind().expect("valid cell kind") {
        CellKind::BoxedDouble
        | CellKind::StringInline
        | CellKind::StringExternal
        | CellKind::DoubleArray => {}
        CellKind::StringSlice => {
            let s = unsafe { &mut *(p as *mut StringSliceCell) };
            v.visit_ptr(&mut s.parent);
        }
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
            if (hdr.flags() & FLAG_WEAK_ENTRIES) != 0 {
                return;
            }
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
        CellKind::ArrayBuffer => {
            let ab = unsafe { &mut *(p as *mut ArrayBufferCell) };
            v.visit_ptr(&mut ab.proto);
            v.visit_ptr(&mut ab.props);
        }
        CellKind::TypedArray => {
            let ta = unsafe { &mut *(p as *mut TypedArrayCell) };
            v.visit_ptr(&mut ta.buffer);
            v.visit_ptr(&mut ta.proto);
            v.visit_ptr(&mut ta.props);
        }
        CellKind::BigInt => {}
        CellKind::Promise => {
            let pr = unsafe { &mut *(p as *mut PromiseCell) };
            v.visit_ptr(&mut pr.proto);
            v.visit_small_value(&mut pr.result);
            v.visit_ptr(&mut pr.reactions);
            v.visit_ptr(&mut pr.props);
        }
        CellKind::Map | CellKind::Set => {
            let col = unsafe { &mut *(p as *mut CollectionCell) };
            v.visit_ptr(&mut col.proto);
            v.visit_ptr(&mut col.entries);
            v.visit_ptr(&mut col.props);
            v.visit_ptr(&mut col.hash_table);
        }
        CellKind::WeakMap | CellKind::WeakSet => {
            let col = unsafe { &mut *(p as *mut CollectionCell) };
            v.visit_ptr(&mut col.proto);
            v.visit_ptr(&mut col.props);
            v.visit_ptr(&mut col.hash_table);
            // Note: entries keys are weak and traced exclusively by the ephemeron pass!
            v.visit_ptr(&mut col.entries);
        }
        CellKind::RegExp => {
            let re = unsafe { &mut *(p as *mut RegExpCell) };
            v.visit_ptr(&mut re.proto);
            v.visit_ptr(&mut re.source);
            v.visit_small_value(&mut re.last_index);
            v.visit_ptr(&mut re.props);
        }
        CellKind::Proxy => {
            let px = unsafe { &mut *(p as *mut ProxyCell) };
            v.visit_ptr(&mut px.target);
            v.visit_ptr(&mut px.handler);
        }
        CellKind::WeakRef => {
            let wr = unsafe { &mut *(p as *mut WeakRefCell) };
            v.visit_ptr(&mut wr.proto);
            v.visit_small_value(&mut wr.target);
            v.visit_ptr(&mut wr.props);
        }
    }
}

/// Post-fixpoint pass for `Heap::collect_major_clearing_weak_refs`:
/// - Surviving (template or evacuated to-space) `WeakRef` targets are updated to their new address.
/// - Unmarked `WeakRef` targets are cleared to `SmallValue::UNDEFINED`.
///
/// Returns the number of `WeakRef` cells cleared during this checkpoint.
///
/// # Safety
/// Must be called after the major GC strong + ephemeron fixpoint has converged and BEFORE
/// from-space / nursery are poisoned or advised away.
pub(crate) unsafe fn resolve_weak_refs_after_major(
    cage_base: *mut u8,
    weak_refs: &[u32],
    to_start: u32,
    to_end: u32,
) -> usize {
    let mut cleared = 0usize;
    for &w_off in weak_refs {
        let wr = unsafe { &mut *(cage_base.add(w_off as usize) as *mut WeakRefCell) };
        let Some(tp) = wr.target.as_ptr() else {
            // Non-pointer target (already UNDEFINED or a non-registered Symbol) stays untouched.
            continue;
        };
        if tp.is_null() {
            continue;
        }
        let off = tp.offset();
        if off < TEMPLATE_END || (off >= to_start && off < to_end) {
            // Target already resides in template space or to-space -> survives!
            continue;
        }
        let hdr = unsafe { *(cage_base.add(off as usize) as *const CellHeader) };
        if hdr.is_forwarded() {
            let mut fwd = HeapPtr32::new(hdr.extra);
            let foff = fwd.offset();
            if !(foff >= to_start && foff < to_end) {
                let fh = unsafe { *(cage_base.add(foff as usize) as *const CellHeader) };
                if fh.is_forwarded() {
                    fwd = HeapPtr32::new(fh.extra);
                }
            }
            let final_off = fwd.offset();
            if final_off >= to_start && final_off < to_end {
                wr.target = SmallValue(final_off | wr.target.tag());
                continue;
            }
        }
        wr.target = SmallValue::UNDEFINED;
        cleared += 1;
    }
    cleared
}

/// Turn-scoped host arena backing zero-copy ASCII nursery strings and COW buffers.
pub struct HostArena {
    pub bytes: Vec<Box<[u8]>>,
    pub(crate) slabs: Vec<Vec<u8>>,
    pub total_bytes: usize,
    allocated_bytes: usize,
}

impl HostArena {
    pub fn new() -> Self {
        Self { bytes: Vec::new(), slabs: Vec::new(), total_bytes: 0, allocated_bytes: 0 }
    }

    #[inline]
    pub fn allocated_bytes(&self) -> usize { self.allocated_bytes }

    #[inline]
    pub(crate) fn additional_bytes_for_slice(&self, len: usize) -> usize {
        if len > 32 * 1024 {
            len
        } else if self.slabs.last().is_none_or(|s| s.capacity() - s.len() < len) {
            64 * 1024
        } else {
            0
        }
    }

    pub fn push_bytes(&mut self, data: Box<[u8]>) -> (*const u8, usize) {
        let ptr = data.as_ptr();
        let len = data.len();
        self.total_bytes += len;
        self.allocated_bytes += len;
        self.bytes.push(data);
        (ptr, len)
    }

    /// Copy `data` into a contiguous 64 KiB arena slab without per-string `malloc` overhead.
    /// Returned pointer stays pinned for the lifetime of this `HostArena` (slabs never reallocate).
    #[inline]
    pub fn push_slice(&mut self, data: &[u8]) -> (*const u8, usize) {
        let len = data.len();
        if len > 32 * 1024 {
            return self.push_bytes(data.to_vec().into_boxed_slice());
        }
        if self.slabs.last().is_none_or(|s| s.capacity() - s.len() < len) {
            self.slabs.push(Vec::with_capacity(64 * 1024));
            self.allocated_bytes += 64 * 1024;
        }
        let slab = self.slabs.last_mut().unwrap();
        let off = slab.len();
        slab.extend_from_slice(data);
        self.total_bytes += len;
        (unsafe { slab.as_ptr().add(off) }, len)
    }
}

impl Default for HostArena {
    fn default() -> Self {
        Self::new()
    }
}
