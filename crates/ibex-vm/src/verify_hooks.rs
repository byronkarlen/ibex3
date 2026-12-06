//! Tiny read-only VM inspection helpers used by opt-in `ibex-verify` oracles (`LLP 0018.001 §2.1`).
//!
//! Strictly off the per-opcode hot path — zero `dispatch*.c` touches and zero dependencies.
//!
//! @ref LLP 0018.001#21-tiny-read-only-vm-inspection-helpers-zero-hot-path-cost — pending_promise_summary, dict_mode_shape_count & own_global_keys

use crate::inspect_hooks::{
    HeapEdgeKind, HeapEdgeLabel, HeapGraphVisitor, HeapNodeInfo, HeapNodeRef, RawFrame,
    ResolvedFrame, RootCategory,
};
use crate::promise::PROMISE_PENDING;
use crate::shape::{PROP_ENUMERABLE, SHAPE_FLAG_DICT};
use crate::vm::Vm;
use ibex_heap::{
    CellHeader, CellKind, ClosureCell, ObjectCell, PromiseCell, SmallValueArrayCell, UpvalCell,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

/// Summary of rooted `PROMISE_PENDING` cells discovered at turn end.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PendingPromiseSummary {
    pub pending_count: usize,
    /// Declaration frames (`fn_name @ file:line:col`) of reaction closures attached to pending
    /// promises (unwrapping synthetic `<async_fulfilled>`/`<async_rejected>` wrappers to the
    /// underlying user `async function` declaration frame).
    pub reaction_frames: Vec<ResolvedFrame>,
}

struct PendingCollector {
    exclude_raw: Option<u32>,
    pending_ptrs: Vec<HeapPtr32>,
}

impl HeapGraphVisitor for PendingCollector {
    fn on_node(&mut self, info: HeapNodeInfo) {
        if let HeapNodeRef::Cell(ptr) = info.node_ref
            && self.exclude_raw != Some(ptr.raw())
        {
            self.pending_ptrs.push(ptr);
        }
    }
    fn on_root_edge(&mut self, _: RootCategory, _: HeapEdgeLabel<'_>, _: HeapNodeRef) {}
    fn on_edge(&mut self, _: HeapNodeRef, _: HeapEdgeKind, _: HeapEdgeLabel<'_>, _: HeapNodeRef) {}
}

impl Vm {
    /// Count reachable `PromiseCell`s still in `PROMISE_PENDING` state (excluding `exclude`, e.g.
    /// an intentionally returned value if configured) and unwrap any attached async reaction
    /// closures to the user `async function`'s declaration frame.
    pub fn pending_promise_summary(&mut self, exclude: Option<Value>) -> PendingPromiseSummary {
        let mut out = PendingPromiseSummary::default();
        if self.heap.is_corrupt() {
            return out;
        }
        self.sync_heap_from_state();
        let exclude_raw = exclude.and_then(|v| v.as_ptr()).map(HeapPtr32::raw);
        let mut collector = PendingCollector {
            exclude_raw,
            pending_ptrs: Vec::new(),
        };
        let _ = self.visit_heap_graph(false, &mut collector);

        for ptr in collector.pending_ptrs {
            let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() != Some(CellKind::Promise) || hdr.aux() != PROMISE_PENDING {
                continue;
            }
            out.pending_count += 1;
            self.collect_promise_reaction_frames(ptr, &mut out.reaction_frames);
        }

        // Also inspect uncollected live PROMISE_PENDING cells carrying attached reactions (e.g.
        // `await new Promise(() => {})` where the executor discarded `resolve`, leaving the inner
        // awaited promise unrooted in nursery or old-space while its `<async_fulfilled>` reaction
        // still holds the suspended user `async function`!).
        if out.pending_count > 0 && out.reaction_frames.is_empty() {
            let mut orphan_pending = Vec::new();
            self.heap.for_each_live_cell(|ptr, hdr, _| {
                if exclude_raw != Some(ptr.raw())
                    && hdr.kind() == Some(CellKind::Promise)
                    && hdr.aux() == PROMISE_PENDING
                {
                    orphan_pending.push(ptr);
                }
            });
            let base = self.heap.cage_base();
            let mut off = self.heap.nursery_start;
            while off < self.heap.nursery_ptr {
                let p = unsafe { base.add(off as usize) };
                let hdr = unsafe { *(p as *const CellHeader) };
                if hdr.kind().is_none() || hdr.is_forwarded() {
                    break;
                }
                if exclude_raw != Some(off)
                    && hdr.kind() == Some(CellKind::Promise)
                    && hdr.aux() == PROMISE_PENDING
                {
                    orphan_pending.push(HeapPtr32::new(off));
                }
                let sz = unsafe { ibex_heap::cell_byte_size(p) };
                let step = ibex_heap::align8(sz) as u32;
                if step == 0 {
                    break;
                }
                off = off.saturating_add(step);
            }
            for ptr in orphan_pending {
                self.collect_promise_reaction_frames(ptr, &mut out.reaction_frames);
            }
        }
        out
    }

    fn collect_promise_reaction_frames(&self, ptr: HeapPtr32, out: &mut Vec<ResolvedFrame>) {
        let pr = unsafe { &*(self.heap.ptr_to_raw(ptr) as *const PromiseCell) };
        if pr.reactions.is_null() {
            return;
        }
        let r_hdr = unsafe { *(self.heap.ptr_to_raw(pr.reactions) as *const CellHeader) };
        if r_hdr.kind() != Some(CellKind::SmallValueArray) {
            return;
        }
        let arr = unsafe { &*(self.heap.ptr_to_raw(pr.reactions) as *const SmallValueArrayCell) };
        let slots_base = unsafe {
            (self.heap.ptr_to_raw(pr.reactions) as *const u8)
                .add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue
        };
        let len = (arr.len as usize).min(arr.header.extra as usize);
        let mut i = 0;
        while i < len {
            // Triples: [onFulfilled, onRejected, childPromise]
            for offset in 0..2 {
                if i + offset >= len {
                    break;
                }
                let sv = unsafe { *slots_base.add(i + offset) };
                let val = self.unpack_small_value(sv);
                if let Some(frame) = self.resolve_reaction_closure_frame(val)
                    && !out.contains(&frame)
                {
                    out.push(frame);
                }
            }
            i += 3;
        }
    }

    fn resolve_reaction_closure_frame(&self, val: Value) -> Option<ResolvedFrame> {
        let ptr = val.as_ptr().filter(|p| !p.is_null() && val.is_object())?;
        let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Closure) {
            return None;
        }
        let cl = unsafe { &*(self.heap.ptr_to_raw(ptr) as *const ClosureCell) };
        let initial = self.resolve_frame(RawFrame {
            mod_id: cl.module_id,
            fn_id: cl.header.extra,
            pc: 0,
        });
        if initial.fn_name != "<async_fulfilled>" && initial.fn_name != "<async_rejected>" {
            return Some(initial);
        }
        // Unwrap synthetic `<async_fulfilled>`/`<async_rejected>` -> upval[0] `UpvalCell(step)`
        // -> `AsyncStep` closure -> upval[0] `ResumableDriver` closure (`resumable.rs:1348-1425`).
        if cl.header.aux() == 0 {
            return Some(initial);
        }
        let uv0_sv = unsafe {
            let base = (self.heap.ptr_to_raw(ptr) as *const u8)
                .add(core::mem::size_of::<ClosureCell>()) as *const SmallValue;
            *base
        };
        let step_cell_val = self.unpack_small_value(uv0_sv);
        let Some(step_cell_ptr) = step_cell_val.as_ptr().filter(|p| !p.is_null()) else {
            return Some(initial);
        };
        let step_cell_hdr = unsafe { *(self.heap.ptr_to_raw(step_cell_ptr) as *const CellHeader) };
        let step_val = if step_cell_hdr.kind() == Some(CellKind::UpvalCell) {
            let uv = unsafe { &*(self.heap.ptr_to_raw(step_cell_ptr) as *const UpvalCell) };
            self.unpack_small_value(uv.value)
        } else {
            step_cell_val
        };
        let Some(step_ptr) = step_val
            .as_ptr()
            .filter(|p| !p.is_null() && step_val.is_object())
        else {
            return Some(initial);
        };
        let step_hdr = unsafe { *(self.heap.ptr_to_raw(step_ptr) as *const CellHeader) };
        if step_hdr.kind() != Some(CellKind::Closure) || step_hdr.aux() == 0 {
            return Some(initial);
        }
        let driver_sv = unsafe {
            let base = (self.heap.ptr_to_raw(step_ptr) as *const u8)
                .add(core::mem::size_of::<ClosureCell>()) as *const SmallValue;
            *base
        };
        let driver_val = self.unpack_small_value(driver_sv);
        let Some(driver_ptr) = driver_val
            .as_ptr()
            .filter(|p| !p.is_null() && driver_val.is_object())
        else {
            return Some(initial);
        };
        let driver_hdr = unsafe { *(self.heap.ptr_to_raw(driver_ptr) as *const CellHeader) };
        if driver_hdr.kind() != Some(CellKind::Closure) {
            return Some(initial);
        }
        let driver_cl = unsafe { &*(self.heap.ptr_to_raw(driver_ptr) as *const ClosureCell) };
        Some(self.resolve_frame(RawFrame {
            mod_id: driver_cl.module_id,
            fn_id: driver_cl.header.extra,
            pc: 0,
        }))
    }

    /// Mark a rejected `Promise` value as observed by the host harness so it is not subsequently
    /// reported as an unhandled rejection by [`Self::take_unhandled_rejections`].
    pub fn mark_promise_rejection_observed(&mut self, promise: Value) {
        if self.heap.is_corrupt() {
            return;
        }
        if let Some(ptr) = promise
            .as_ptr()
            .filter(|p| !p.is_null() && promise.is_object())
        {
            let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() == Some(CellKind::Promise) {
                self.clear_unhandled_rejection(ptr);
            }
        }
    }

    /// Count dictionary-mode (`SHAPE_FLAG_DICT`) shapes currently in this realm's `ShapeTable`.
    pub fn dict_mode_shape_count(&self) -> usize {
        self.shapes
            .shapes
            .iter()
            .filter(|s| (s.flags & SHAPE_FLAG_DICT) != 0)
            .count()
    }

    /// Return all own enumerable string property names on `globalThis`.
    pub fn own_global_keys(&self) -> Vec<String> {
        let mut keys = Vec::new();
        if self.heap.is_corrupt() || self.roots.intrinsics.global_obj.is_null() {
            return keys;
        }
        let sh = unsafe {
            (*(self.heap.ptr_to_raw(self.roots.intrinsics.global_obj) as *const ObjectCell))
                .header
                .extra
        };
        for (atom, desc) in self.shapes.own_keys_in_order(sh) {
            if (desc.attrs & PROP_ENUMERABLE) == 0 {
                continue;
            }
            if (atom as usize) < self.roots.atoms.cells.len() && !self.roots.atoms.is_hidden_atom(atom) {
                keys.push(self.roots.atoms.get_str(atom).to_owned());
            }
        }
        keys
    }
}
