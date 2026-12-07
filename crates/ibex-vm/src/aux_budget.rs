//! Complete `T2` kernel-side vector accounting (`Heap::charge_aux`) for `ibex-vm`.
//!
//! Ensures every guest-growable Rust vector outside the GC cage (`VmRoots::handles`,
//! `VmRoots::microtasks`, `VmRoots::bound_callbacks`, `VmRoots::promise_settled`,
//! `VmRoots::combinator_remaining`, `RegExpCache`, and `ExternalPointerTable`) is bounded
//! by `Heap::max_heap_bytes` via `Heap::charge_aux` rather than allowing unbounded host RAM
//! growth under tight `max_heap_bytes`.
//!
//! @ref LLP 0015#6-phased-execution-plan — complete T2 kernel vector accounting

use crate::abi::DISPATCH_OOM;
use crate::callbacks::BoundCallback;
use crate::regexp::RegExpCache;
use crate::vm::{MicrotaskJob, Vm};
use ibex_heap::OutOfMemory;
use ibex_value::Value;

/// Compute total host-heap `preset_args` byte footprint across a slice of `BoundCallback`s
/// (invoked only on major-GC compaction / snapshot restore, keeping hot-path accounting O(1)).
pub(crate) fn bound_callbacks_preset_bytes(callbacks: &[BoundCallback]) -> usize {
    let mut total = 0usize;
    for cb in callbacks {
        if let BoundCallback::BoundFn { preset_args, .. } = cb {
            total = total
                .saturating_add(preset_args.capacity().saturating_mul(core::mem::size_of::<Value>()));
        }
    }
    total
}

impl RegExpCache {
    /// O(1) host-heap footprint of compiled RegExp programs and lookup maps.
    #[inline]
    pub fn approx_bytes(&self) -> usize {
        self.programs
            .capacity()
            .saturating_mul(core::mem::size_of::<usize>() * 2)
            .saturating_add(
                self.fast_table
                    .capacity()
                    .saturating_mul(core::mem::size_of::<crate::abi::RegExpFastEntry>()),
            )
            .saturating_add(self.by_key.capacity().saturating_mul(48))
            .saturating_add(self.by_hash.capacity().saturating_mul(32))
            .saturating_add(self.tracked_bytes)
    }
}

impl Vm {
    /// O(1) host-heap byte footprint of all guest-growable kernel vectors outside the GC cage.
    #[inline]
    pub fn kernel_aux_bytes_estimate(&self) -> usize {
        let mut total = self
            .roots
            .handles
            .capacity()
            .saturating_mul(core::mem::size_of::<Value>());
        total = total.saturating_add(
            self.roots
                .microtasks
                .capacity()
                .saturating_mul(core::mem::size_of::<MicrotaskJob>()),
        );
        total = total.saturating_add(
            self.roots
                .bound_callbacks
                .capacity()
                .saturating_mul(core::mem::size_of::<BoundCallback>()),
        );
        total = total.saturating_add(self.roots.bound_preset_bytes);
        total = total.saturating_add(self.roots.promise_settled.capacity());
        total = total.saturating_add(self.roots.combinator_remaining.capacity().saturating_mul(4));
        total = total.saturating_add(self.regexps.approx_bytes());
        total = total.saturating_add(self.heap.ept.capacity_bytes());
        total = total.saturating_add(
            self.roots
                .template_cache
                .capacity()
                .saturating_mul(core::mem::size_of::<((u32, String), Value)>())
                .saturating_add(self.roots.template_cache_bytes),
        );
        total
    }

    /// Reconcile `self.kernel_aux_charged_bytes` against `Heap::charge_aux` / `release_aux`.
    /// On OOM, latches `oom_latched` and `DISPATCH_OOM` so execution fails closed while remaining
    /// in-place recoverable across `RealmTemplate` resets (`LLP 0014.001`).
    pub fn sync_kernel_aux_bytes(&mut self) -> Result<(), OutOfMemory> {
        let current = self.kernel_aux_bytes_estimate();
        if current > self.kernel_aux_charged_bytes {
            let delta = current - self.kernel_aux_charged_bytes;
            if let Err(e) = self.heap.charge_aux(delta) {
                self.heap.latch_oom();
                self.state.status = DISPATCH_OOM;
                return Err(e);
            }
            self.kernel_aux_charged_bytes = current;
        } else if current < self.kernel_aux_charged_bytes {
            let diff = self.kernel_aux_charged_bytes - current;
            self.heap.release_aux(diff);
            self.kernel_aux_charged_bytes = current;
        }
        Ok(())
    }

    /// Returns `true` if either the Rust microtask queue or C staging buffer has pending jobs.
    #[inline(always)]
    pub(crate) fn has_pending_microtasks(&self) -> bool {
        !self.roots.microtasks.is_empty() || self.state.c_microtasks_len != 0
    }

    /// Purge all pending microtasks across both the Rust queue and C staging buffer.
    #[inline]
    pub(crate) fn clear_all_microtasks(&mut self) {
        self.roots.microtasks.clear();
        let len = (self.state.c_microtasks_len as usize).min(self.roots.c_microtasks.len());
        for job in &mut self.roots.c_microtasks[..len] {
            *job = crate::abi::CMicrotaskJob::default();
        }
        self.state.c_microtasks_len = 0;
    }

    /// Flush all C-staged `AwaitPromiseThen(572)` microtasks into `roots.microtasks` in strict FIFO order.
    ///
    /// @ref LLP 0007.021#25-pure-c-microtask-staging-queue-for-fulfilled-awaitpromisethen572-abirs-dispatch_abih-vmrs-promisers-dispatch_fast_w18c-dispatch_callincc — FIFO flush of C microtask staging queue
    pub(crate) fn flush_c_microtasks(&mut self) -> Result<(), OutOfMemory> {
        let len = (self.state.c_microtasks_len as usize).min(self.roots.c_microtasks.len());
        if len == 0 {
            return Ok(());
        }
        self.state.c_microtasks_len = 0;
        let mut staged = [crate::abi::CMicrotaskJob::default(); 64];
        staged[..len].copy_from_slice(&self.roots.c_microtasks[..len]);
        for slot in &mut self.roots.c_microtasks[..len] {
            *slot = crate::abi::CMicrotaskJob::default();
        }
        for job in &staged[..len] {
            self.enqueue_microtask_raw(MicrotaskJob {
                callback: job.callback,
                arg: job.arg,
                child: ibex_value::HeapPtr32::NULL,
                is_reject: false,
            })?;
        }
        Ok(())
    }

    /// Cap-checked microtask enqueue charging `VmRoots::microtasks` capacity growth to `Heap::charge_aux`.
    pub fn enqueue_microtask(&mut self, job: MicrotaskJob) -> Result<(), OutOfMemory> {
        if self.state.c_microtasks_len != 0 {
            self.flush_c_microtasks()?;
        }
        self.enqueue_microtask_raw(job)
    }

    fn enqueue_microtask_raw(&mut self, job: MicrotaskJob) -> Result<(), OutOfMemory> {
        if self.heap.is_poisoned() {
            self.state.status = DISPATCH_OOM;
            return Err(OutOfMemory);
        }
        if self.roots.microtasks.len() == self.roots.microtasks.capacity() {
            let grow_elems = self.roots.microtasks.capacity().max(16);
            let grow_bytes = grow_elems.saturating_mul(core::mem::size_of::<MicrotaskJob>());
            if self.heap.charged_bytes().saturating_add(grow_bytes) > self.heap.max_heap_bytes {
                self.heap.latch_oom();
                self.state.status = DISPATCH_OOM;
                return Err(OutOfMemory);
            }
        }
        let prev_cap = self.roots.microtasks.capacity();
        self.roots.microtasks.push_back(job);
        // @ref LLP 0007.010#3-fast-promiseresolve-promiseall-and-o1-enqueue_microtask-aux_budgetrs-shapers-object_fastrs-promise_es2024rs — skip aux sync when capacity unchanged
        if self.roots.microtasks.capacity() != prev_cap {
            self.sync_kernel_aux_bytes()?;
        }
        Ok(())
    }

    /// Executable C↔Rust heap well-formedness assertion invoked on every C→Rust slow-path
    /// transition under `IBEX_GC_STRESS=1` (`LLP 0015` §4.4).
    ///
    /// @ref LLP 0015#44-offline-reproducible-toolchain-phase-0-verus-spike--honest-tcbmd — executable heap-WF assertion
    pub fn assert_heap_wf(&self) {
        assert!(
            (self.heap.nursery_ptr & 7) == 0
                && self.heap.nursery_ptr >= self.heap.nursery_start
                && self.heap.nursery_ptr <= self.heap.nursery_end,
            "C/Rust nursery_ptr out of bounds or unaligned: ptr={} range=[{}, {}]",
            self.heap.nursery_ptr,
            self.heap.nursery_start,
            self.heap.nursery_end
        );
        assert_eq!(
            self.state.cage_base,
            self.heap.cage_base(),
            "C/Rust cage_base desync"
        );
        assert_eq!(
            self.state.nursery_start, self.heap.nursery_start,
            "C/Rust nursery_start desync"
        );
        assert!(
            self.state.nursery_end >= self.heap.nursery_start
                && self.state.nursery_end <= self.heap.nursery_end,
            "C/Rust nursery_end out of bounds: state={} heap=[{}, {}]",
            self.state.nursery_end,
            self.heap.nursery_start,
            self.heap.nursery_end
        );
        let (gc_ptr, gc_len) = self.heap.ept.gc_raw_parts();
        let (ar_ptr, ar_len) = self.heap.ept.arena_raw_parts();
        assert_eq!(
            self.state.ept_entries, gc_ptr,
            "C/Rust EPT gc_entries pointer desync"
        );
        assert_eq!(self.state.ept_len, gc_len, "C/Rust EPT gc_len desync");
        assert_eq!(
            self.state.arena_ept_entries, ar_ptr,
            "C/Rust EPT arena_entries pointer desync"
        );
        assert_eq!(
            self.state.arena_ept_len, ar_len,
            "C/Rust EPT arena_len desync"
        );
        let (cf_ptr, cf_len) = self.roots.cap_table.fast_raw_parts();
        assert_eq!(
            self.state.cap_fast_entries, cf_ptr,
            "C/Rust cap_fast_entries pointer desync"
        );
        assert_eq!(self.state.num_cap_fast, cf_len, "C/Rust num_cap_fast desync");
    }

    /// Single-active-context C dispatch entry (`LLP 0015` §4.2): derives `NonNull<Vm>` and
    /// `state_ptr` cleanly from `StateBox` immediately before crossing into C with no
    /// intervening `&mut self` re-borrows (used by `enter_closure_in`, `resume_with_fuel`,
    /// and `ibex_aot_dispatch_interpreted`).
    ///
    /// # Safety
    /// Caller must ensure `ip`, `regs`, `cage`, and `ics` are valid active VM pointers.
    #[inline]
    pub(crate) unsafe fn enter_c_dispatch(
        &mut self,
        ip: *const u8,
        regs: *mut u64,
        cage: *mut u8,
        ics: *mut crate::abi::Pic4,
        budget: u32,
    ) -> i32 {
        let vm_nn = core::ptr::NonNull::from(&mut *self);
        unsafe {
            let state_ptr = (*vm_nn.as_ptr()).state.as_ptr();
            (*state_ptr).vm_ptr = vm_nn.as_ptr().cast();
            crate::vm::ibex_dispatch_enter(state_ptr, ip, regs, cage, ics, budget)
        }
    }

    /// Single-active-context AOT function entry (`LLP 0015` §4.2).
    ///
    /// # Safety
    /// Caller must ensure `frame_ptr` and `out_ret` are valid pointers.
    #[inline]
    pub(crate) unsafe fn enter_aot_fn(
        &mut self,
        aot: crate::abi::IbexAotFn,
        frame_ptr: *mut crate::abi::CallFrame,
        out_ret: *mut u64,
    ) -> i32 {
        let vm_nn = core::ptr::NonNull::from(&mut *self);
        unsafe {
            let state_ptr = (*vm_nn.as_ptr()).state.as_ptr();
            (*state_ptr).vm_ptr = vm_nn.as_ptr().cast();
            aot(state_ptr, frame_ptr, out_ret)
        }
    }
}
