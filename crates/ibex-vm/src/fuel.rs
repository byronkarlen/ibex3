//! Deterministic fuel accounting and resumable pause/resume execution helpers for `Vm`.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — deterministic resumable fuel

use crate::abi::{
    DISPATCH_BUDGET, DISPATCH_OK, DISPATCH_OOM, DISPATCH_THROW, DISPATCH_VERIFY_ERR,
};
use crate::promise::DrainStepOutcome;
use crate::vm::{DEFAULT_FUEL_SLICE, RunOutcome, Vm, VmError};
use ibex_heap::{CellHeader, CellKind, ClosureCell};
use ibex_value::{HeapPtr32, Value};

pub(crate) const TURN_IDLE: u32 = 0;
pub(crate) const TURN_PAUSED_MODULE: u32 = 1;
pub(crate) const TURN_PAUSED_DRAIN_QUEUE: u32 = 2;
pub(crate) const TURN_PAUSED_DRAIN_FRAME: u32 = 3;

impl Vm {
    /// Exact deterministic fuel units spent in this VM so far (identical across x86_64 and arm64).
    #[inline]
    pub fn fuel_spent(&self) -> u64 {
        self.state.fuel_spent
    }

    /// Remaining fuel budget (`u64::MAX` means unlimited).
    #[inline]
    pub fn fuel_remaining(&self) -> u64 {
        self.state.fuel_remaining_u64
    }

    /// Set or add fuel budget (`u64::MAX` for unlimited).
    pub fn set_fuel_budget(&mut self, budget: u64) {
        self.restore_unlimited_after_drain = false;
        self.state.fuel_remaining_u64 = budget;
        self.state.fuel_remaining = budget.min(u32::MAX as u64) as u32;
    }

    /// Install or clear an optional wall-clock preemption deadline.
    ///
    /// Checked at every `ibex_slow_budget` refill and inside `charge_fuel`/`charge_runtime_fuel`
    /// (preempting tight loops, `JSON`, and `RegExp`). When `None`, execution is 100%
    /// deterministic fuel-only stepping with zero clock syscalls.
    ///
    /// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — wall-clock deadline preemption
    pub fn set_deadline(&mut self, deadline: Option<std::time::Instant>) {
        self.deadline = deadline;
        self.timed_out = false;
    }

    #[inline]
    pub fn deadline(&self) -> Option<std::time::Instant> {
        self.deadline
    }

    /// Returns `true` if the most recent execution was preempted by the wall-clock deadline.
    #[inline]
    pub fn timed_out(&self) -> bool {
        self.timed_out
    }

    /// Whether fuel or the wall-clock deadline stopped the most recent execution: the deadline
    /// fired, nested overdraw ran out, or dispatch recorded `DISPATCH_BUDGET`. An ordinary
    /// throw never sets it, even one raised after the turn's last fuel unit was spent.
    #[inline]
    pub fn budget_exhausted(&self) -> bool {
        self.timed_out
            || self.interrupted_abort
            || self.overdraw_exceeded
            || self.state.status == DISPATCH_BUDGET
    }

    /// Whether memory stopped the most recent execution: the heap is poisoned, the atom table is
    /// full, or dispatch recorded `DISPATCH_OOM`. An embedder reads this one predicate wherever
    /// it classifies a turn, since an allocation refused outside the heap (an atom interned by a
    /// guest `toString`) poisons nothing.
    #[inline]
    pub fn memory_exhausted(&self) -> bool {
        self.heap.is_poisoned() || self.roots.atoms.is_oom() || self.state.status == DISPATCH_OOM
    }

    /// Record `exc` as the pending throw of the dispatch loop, unless the turn has ended (see
    /// `end_turn_if_spent`): guest `catch` never observes an exhausted budget or memory.
    pub(crate) fn record_throw(&mut self, exc: Value) {
        if !self.end_turn_if_spent() {
            self.roots.pending_exception = exc;
            self.state.exception = exc;
            self.state.status = DISPATCH_THROW;
        }
    }

    /// Record `DISPATCH_BUDGET` if fuel or the deadline is spent, else `DISPATCH_OOM` if the
    /// heap is poisoned, the atom table is full or OOM was recorded, and say whether either
    /// holds. A slow path calls it before it throws and after it returns normally, since a
    /// helper may swallow a refused call and a frame entered after the refusal resets the status.
    pub(crate) fn end_turn_if_spent(&mut self) -> bool {
        if self.budget_exhausted() {
            self.state.status = DISPATCH_BUDGET;
        } else if self.memory_exhausted() {
            self.state.status = DISPATCH_OOM;
        } else {
            return false;
        }
        true
    }

    #[inline]
    pub fn check_deadline(&mut self) -> bool {
        if self.timed_out {
            return true;
        }
        if let Some(dl) = self.deadline
            && std::time::Instant::now() >= dl
        {
            self.timed_out = true;
            return true;
        }
        false
    }

    /// Total fuel currently available (active dispatch slice + reserve + bounded nested overdraw
    /// if inside synchronous Rust reentrancy), or `u64::MAX` if unlimited.
    #[inline]
    pub(crate) fn available_fuel(&self) -> u64 {
        if self.timed_out
            || self.interrupted_abort
            || self.poll_interrupt() == crate::interrupt::InterruptKind::Abort
            || self
                .deadline
                .is_some_and(|dl| std::time::Instant::now() >= dl)
        {
            return 0;
        }
        if self.state.fuel_remaining_u64 == u64::MAX {
            u64::MAX
        } else {
            let slice_left = self
                .state
                .fuel_budget_left
                .min(self.state.fuel_slice_granted) as u64;
            let base = self.state.fuel_remaining_u64.saturating_add(slice_left);
            if self.nested_rust_depth > 0 {
                let overdraw_avail = self
                    .nested_overdraw_cap
                    .saturating_sub(self.nested_overdraw_used);
                base.saturating_add(overdraw_avail)
            } else {
                base
            }
        }
    }

    /// Charge `units` of fuel from a Rust runtime helper that may be invoked either
    /// directly or from inside an active `dispatch.c` fuel slice (e.g. RegExp builtins).
    ///
    /// Every refusal records `DISPATCH_BUDGET` before it returns, so a helper that maps the
    /// error to a thrown value still ends the turn: guest `catch` never observes exhaustion.
    #[inline]
    pub fn charge_runtime_fuel(&mut self, units: u64) -> Result<(), VmError> {
        if self.check_deadline() || self.check_interrupt_abort() {
            self.mark_budget_exceeded();
            return Err(VmError::BudgetExceeded);
        }
        if self.state.fuel_remaining_u64 == u64::MAX {
            self.state.fuel_spent = self.state.fuel_spent.saturating_add(units);
            return Ok(());
        }
        let in_slice = self.state.fuel_slice_granted > 0;
        if in_slice {
            self.settle_fuel_slice();
        }
        let res = self.charge_fuel(units);
        if in_slice && res.is_ok() && self.take_fuel_slice() == 0 {
            if self.nested_rust_depth > 0 {
                if self.take_overdraw_slice() == 0 {
                    self.mark_budget_exceeded();
                    return Err(VmError::BudgetExceeded);
                }
            } else {
                self.install_unwind_sentinel_slice();
            }
        }
        res
    }

    /// Record `DISPATCH_BUDGET` pause state when a native runtime helper exhausts host fuel.
    pub(crate) fn mark_budget_exceeded(&mut self) {
        self.state.status = DISPATCH_BUDGET;
        self.state.fuel_budget_left = 0;
        self.state.fuel_slice_granted = 0;
        if self.last_stop_context.is_none()
            && self.last_pause_reason != Some(crate::interrupt::PauseReason::Interrupt)
        {
            let reason = self.classify_budget_stop_reason();
            self.record_stop_context(reason);
        }
        if self.roots.active_frames > 0 && !self.state.fp.is_null() && !self.state.funcs.is_null() {
            unsafe {
                let fp = &*self.state.fp;
                self.state.paused_regs = fp.regs;
                self.state.paused_ics = (*self.state.funcs.add(fp.fn_id as usize)).ics;
            }
        }
    }

    /// Charge `units` of deterministic fuel from Rust runtime helpers (microtasks, RegExp, JSON).
    #[inline]
    pub fn charge_fuel(&mut self, units: u64) -> Result<(), VmError> {
        if self.check_deadline() || self.check_interrupt_abort() {
            self.mark_budget_exceeded();
            return Err(VmError::BudgetExceeded);
        }
        if self.state.fuel_remaining_u64 == u64::MAX {
            self.state.fuel_spent = self.state.fuel_spent.saturating_add(units);
            return Ok(());
        }
        if self.state.fuel_remaining_u64 >= units {
            self.state.fuel_remaining_u64 -= units;
            self.state.fuel_spent = self.state.fuel_spent.saturating_add(units);
            return Ok(());
        }
        if self.nested_rust_depth > 0 {
            let rem = self.state.fuel_remaining_u64;
            let need = units - rem;
            if self.nested_overdraw_used.saturating_add(need) <= self.nested_overdraw_cap {
                self.pause_pending = true;
                self.state.fuel_remaining_u64 = 0;
                self.nested_overdraw_used += need;
                self.state.fuel_spent = self.state.fuel_spent.saturating_add(units);
                return Ok(());
            }
            self.overdraw_exceeded = true;
        }
        self.state.fuel_spent = self
            .state
            .fuel_spent
            .saturating_add(self.state.fuel_remaining_u64);
        self.state.fuel_remaining_u64 = 0;
        self.mark_budget_exceeded();
        Err(VmError::BudgetExceeded)
    }

    /// Grant a bounded overdraw slice while unwinding a synchronous Rust reentrant frame.
    ///
    /// @ref LLP 0005.001#tier-3--persistent-hostroot-hostpromise-bounded-overdraw-fuel-and-idle-drain-cratesibex-vmsrchostrs — bounded nested-frame fuel overdraw
    #[inline]
    pub(crate) fn take_overdraw_slice(&mut self) -> u32 {
        let avail = self
            .nested_overdraw_cap
            .saturating_sub(self.nested_overdraw_used);
        if avail == 0 {
            self.overdraw_exceeded = true;
            self.state.fuel_slice_granted = 0;
            self.state.fuel_budget_left = 0;
            return 0;
        }
        let grant = avail.min(DEFAULT_FUEL_SLICE as u64) as u32;
        self.pause_pending = true;
        self.nested_overdraw_used += grant as u64;
        self.overdraw_slice_active = true;
        self.state.fuel_slice_granted = grant;
        self.state.fuel_budget_left = grant;
        grant
    }

    /// Install a 1-unit sentinel slice when returning `DISPATCH_OK` from a nested frame back to an
    /// outer `dispatch.c` frame at fuel 0, so `dispatch.c` commits the call result and pauses on
    /// the next fuel check instead of underflowing `--budget`.
    #[inline]
    pub(crate) fn install_unwind_sentinel_slice(&mut self) {
        self.pause_pending = true;
        self.overdraw_slice_active = true;
        self.nested_overdraw_used = self.nested_overdraw_used.saturating_add(1);
        self.state.fuel_slice_granted = 1;
        self.state.fuel_budget_left = 1;
    }

    #[inline]
    pub(crate) fn reset_overdraw_flags(&mut self) {
        self.pause_pending = false;
        self.overdraw_slice_active = false;
        self.overdraw_exceeded = false;
    }

    #[inline]
    pub(crate) fn clear_overdraw_state(&mut self) {
        self.pause_pending = false;
        self.nested_overdraw_used = 0;
        self.overdraw_slice_active = false;
        self.overdraw_exceeded = false;
    }

    /// Apply `extra_fuel` during `resume_with_fuel`, repaying any accumulated nested-frame
    /// overdraw debt before crediting net fuel. Returns `true` if execution may proceed, or
    /// `false` if `extra_fuel` was fully absorbed by overdraw debt.
    #[inline]
    fn apply_resume_fuel(&mut self, extra_fuel: u64) -> bool {
        if self.state.fuel_remaining_u64 == u64::MAX {
            return true;
        }
        if self.nested_overdraw_used > 0 {
            if extra_fuel <= self.nested_overdraw_used {
                self.nested_overdraw_used -= extra_fuel;
                return false;
            }
            let net = extra_fuel - self.nested_overdraw_used;
            self.nested_overdraw_used = 0;
            self.state.fuel_remaining_u64 = self.state.fuel_remaining_u64.saturating_add(net);
        } else {
            self.state.fuel_remaining_u64 =
                self.state.fuel_remaining_u64.saturating_add(extra_fuel);
        }
        true
    }

    #[inline]
    pub(crate) fn take_fuel_slice(&mut self) -> u32 {
        self.overdraw_slice_active = false;
        if self.check_deadline() || self.check_interrupt_abort() {
            self.state.fuel_slice_granted = 0;
            self.state.fuel_budget_left = 0;
            return 0;
        }
        if self.allow_pause_active
            && self.nested_rust_depth == 0
            && self.poll_interrupt() == crate::interrupt::InterruptKind::Pause
        {
            self.last_pause_reason = Some(crate::interrupt::PauseReason::Interrupt);
            self.state.fuel_slice_granted = 0;
            self.state.fuel_budget_left = 0;
            return 0;
        }
        if self.state.fuel_remaining_u64 == u64::MAX {
            self.state.fuel_slice_granted = DEFAULT_FUEL_SLICE;
            self.state.fuel_budget_left = DEFAULT_FUEL_SLICE;
            return DEFAULT_FUEL_SLICE;
        }
        let grant = self.state.fuel_remaining_u64.min(DEFAULT_FUEL_SLICE as u64) as u32;
        self.state.fuel_remaining_u64 -= grant as u64;
        self.state.fuel_slice_granted = grant;
        self.state.fuel_budget_left = grant;
        grant
    }

    #[inline]
    pub(crate) fn settle_fuel_slice(&mut self) {
        let left = self
            .state
            .fuel_budget_left
            .min(self.state.fuel_slice_granted);
        let spent = (self.state.fuel_slice_granted - left) as u64;
        self.state.fuel_spent = self.state.fuel_spent.saturating_add(spent);
        if self.overdraw_slice_active {
            self.nested_overdraw_used = self.nested_overdraw_used.saturating_sub(left as u64);
            self.overdraw_slice_active = false;
        } else if self.state.fuel_remaining_u64 != u64::MAX {
            self.state.fuel_remaining_u64 =
                self.state.fuel_remaining_u64.saturating_add(left as u64);
        }
        self.state.fuel_slice_granted = 0;
        self.state.fuel_budget_left = 0;
    }

    /// Load and execute an `.ibc` module with resumable fuel stepping.
    /// Returns `Ok(RunOutcome::OutOfFuel)` if budget expires mid-execution or while draining
    /// microtasks; call `resume_with_fuel(extra)` to continue cleanly until `Completed`.
    pub fn run_module_stepped(&mut self, ibc_bytes: Vec<u8>) -> Result<RunOutcome, VmError> {
        self.sync_heap_from_state();
        let reentrant = self.roots.active_frames > 0;
        if !reentrant {
            self.clear_paused_turn();
            self.clear_overdraw_state();
            self.interrupted_abort = false;
            self.clear_diagnostics();
        }
        let prev_mod = self.active_module;
        let mod_id = self.load_module_id(ibc_bytes)?;
        let entry_fn = self.modules[mod_id as usize].entry_func;
        let code_ptr = match self.ensure_verified_in(mod_id, entry_fn) {
            Ok(p) => p,
            Err(e) => {
                if reentrant {
                    self.activate_module(prev_mod);
                }
                return Err(e);
            }
        };

        let cl_ptr = match self.alloc_gc(ibex_heap::closure_size(0)) {
            Ok(p) => p,
            Err(_) => {
                if reentrant {
                    self.activate_module(prev_mod);
                }
                return Err(VmError::OutOfMemory);
            }
        };
        unsafe {
            let cl = self.heap.ptr_to_raw(cl_ptr) as *mut ClosureCell;
            (*cl).header = CellHeader::new(CellKind::Closure, 0, 0, entry_fn);
            (*cl).proto = self.roots.intrinsics.function_proto;
            (*cl).instance_shape = 0;
            (*cl).props = HeapPtr32::NULL;
            (*cl).module_id = mod_id;
        }
        let closure_val = Value::from_object(cl_ptr);
        let this_val = Value::from_object(self.roots.intrinsics.global_obj);
        let outcome = self
            .enter_closure_inner(
                mod_id,
                entry_fn,
                code_ptr,
                closure_val,
                this_val,
                &[],
                !reentrant,
            )
            .map_err(|e| self.report_thrown(e));
        if reentrant {
            self.activate_module(prev_mod);
            return outcome;
        }
        match outcome {
            Ok(RunOutcome::OutOfFuel) => {
                self.state.pad0 = TURN_PAUSED_MODULE;
                Ok(RunOutcome::OutOfFuel)
            }
            Ok(RunOutcome::Completed(res)) => self.begin_drain_phase(res),
            Err(VmError::BudgetExceeded) => {
                self.clear_all_microtasks();
                self.clear_overdraw_state();
                Err(VmError::BudgetExceeded)
            }
            Err(e) => Err(e),
        }
    }

    /// Invoke any callable JS `Value` with resumable fuel stepping and optional wall-clock
    /// deadline preemption, sharing `run_module_stepped`'s pause/resume and microtask drain state
    /// machine (`allow_pause = true` at top-level `active_frames == 0`).
    ///
    /// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — Vm::call_value_stepped
    pub fn call_value_stepped(
        &mut self,
        callee: Value,
        this_val: Value,
        args: &[Value],
    ) -> Result<RunOutcome, VmError> {
        if self.heap.is_poisoned() {
            return Err(VmError::OutOfMemory);
        }
        self.sync_heap_from_state();
        let reentrant = self.roots.active_frames > 0;
        if !reentrant {
            self.clear_paused_turn();
            self.clear_overdraw_state();
            self.interrupted_abort = false;
            self.clear_diagnostics();
        }
        if self.check_deadline() || self.check_interrupt_abort() {
            let reason = self.classify_budget_stop_reason();
            self.record_stop_context(reason);
            return Err(VmError::BudgetExceeded);
        }
        if !callee.is_object() {
            let err = self.make_type_error("value is not a function");
            self.roots.pending_exception = err;
            return Err(VmError::Thrown(self.format_value(err)));
        }
        let prev_mod = self.active_module;
        let saved = self.push_root(callee);
        self.push_root(this_val);
        let arg_base = self.roots.handles.len();
        for &a in args {
            self.push_root(a);
        }
        let ptr = self.root_at(saved).as_ptr().unwrap();
        let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
        let outcome = match hdr.kind() {
            Some(CellKind::Closure) => {
                let (fn_id, mod_id) = unsafe {
                    let cl = &*(self.heap.ptr_to_raw(ptr) as *const ClosureCell);
                    (cl.header.extra, cl.module_id)
                };
                match self.ensure_verified_in(mod_id, fn_id) {
                    Ok(code_ptr) => {
                        let live_callee = self.root_at(saved);
                        let live_this = self.root_at(saved + 1);
                        let live_args: Vec<Value> = (0..args.len())
                            .map(|i| self.root_at(arg_base + i))
                            .collect();
                        self.pop_roots(saved);
                        self.enter_closure_inner(
                            mod_id,
                            fn_id,
                            code_ptr,
                            live_callee,
                            live_this,
                            &live_args,
                            !reentrant,
                        )
                        .map_err(|e| self.report_thrown(e))
                    }
                    Err(e) => {
                        self.pop_roots(saved);
                        Err(e)
                    }
                }
            }
            Some(CellKind::NativeFn) => {
                let (extra, aux, bound_cap, name_str) = unsafe {
                    let nf = &*(self.heap.ptr_to_raw(ptr) as *const ibex_heap::NativeFnCell);
                    (nf.header.extra, nf.header.aux(), nf.bound_cap, nf.name_str)
                };
                let bid = crate::builtins::BuiltinId::from_u32(extra);
                let live_this = self.root_at(saved + 1);
                let live_args: Vec<Value> = (0..args.len())
                    .map(|i| self.root_at(arg_base + i))
                    .collect();
                self.pop_roots(saved);
                match self.dispatch_native(bid, aux, name_str, live_this, &live_args, bound_cap) {
                    Ok(v) => Ok(RunOutcome::Completed(v)),
                    Err(exc) => {
                        if self.budget_exhausted() {
                            Err(VmError::BudgetExceeded)
                        } else if self.memory_exhausted() {
                            Err(VmError::OutOfMemory)
                        } else {
                            self.roots.pending_exception = exc;
                            Err(VmError::Thrown(self.format_thrown(exc)))
                        }
                    }
                }
            }
            Some(CellKind::Proxy) => {
                let live_this = self.root_at(saved + 1);
                let live_args: Vec<Value> = (0..args.len())
                    .map(|i| self.root_at(arg_base + i))
                    .collect();
                let res = crate::collections::proxy_apply(self, ptr, live_this, &live_args);
                self.pop_roots(saved);
                match res {
                    Ok(v) => Ok(RunOutcome::Completed(v)),
                    Err(exc) => {
                        if self.budget_exhausted() {
                            Err(VmError::BudgetExceeded)
                        } else if self.memory_exhausted() {
                            Err(VmError::OutOfMemory)
                        } else {
                            self.roots.pending_exception = exc;
                            Err(VmError::Thrown(self.format_thrown(exc)))
                        }
                    }
                }
            }
            _ => {
                self.pop_roots(saved);
                let err = self.make_type_error("value is not a function");
                self.roots.pending_exception = err;
                Err(VmError::Thrown(self.format_value(err)))
            }
        };
        if reentrant {
            self.activate_module(prev_mod);
            return outcome;
        }
        match outcome {
            Ok(RunOutcome::OutOfFuel) => {
                self.state.pad0 = TURN_PAUSED_MODULE;
                Ok(RunOutcome::OutOfFuel)
            }
            Ok(RunOutcome::Completed(res)) => self.begin_drain_phase(res),
            Err(VmError::BudgetExceeded) => {
                self.clear_all_microtasks();
                self.clear_overdraw_state();
                Err(VmError::BudgetExceeded)
            }
            Err(e) => Err(e),
        }
    }

    /// Resume a stepped call previously paused with `RunOutcome::OutOfFuel`, granting `extra_fuel`.
    pub fn resume_call_stepped(&mut self, extra_fuel: u64) -> Result<RunOutcome, VmError> {
        self.resume_with_fuel(extra_fuel)
    }

    /// Resume a module previously paused with `RunOutcome::OutOfFuel`, adding `extra_fuel` units.
    pub fn resume_with_fuel(&mut self, extra_fuel: u64) -> Result<RunOutcome, VmError> {
        if self.check_deadline() || self.check_interrupt_abort() {
            let reason = self.classify_budget_stop_reason();
            self.record_stop_context(reason);
            self.clear_all_microtasks();
            self.clear_paused_turn();
            return Err(VmError::BudgetExceeded);
        }
        self.last_pause_reason = None;
        let phase = if self.state.pad0 == TURN_IDLE
            && !self.state.paused_regs.is_null()
            && !self.state.cur_ip.is_null()
        {
            // Compatibility with callers (e.g. AOT stepped entry) that pause directly via
            // `enter_closure_inner(..., true)` without setting `pad0`.
            TURN_PAUSED_MODULE
        } else {
            self.state.pad0
        };

        match phase {
            TURN_IDLE => Err(VmError::Internal("no paused execution to resume".into())),
            TURN_PAUSED_DRAIN_QUEUE => {
                self.reset_overdraw_flags();
                if !self.apply_resume_fuel(extra_fuel) {
                    return Ok(RunOutcome::OutOfFuel);
                }
                self.continue_drain_phase()
            }
            TURN_PAUSED_MODULE | TURN_PAUSED_DRAIN_FRAME => {
                if self.state.paused_regs.is_null() || self.state.cur_ip.is_null() {
                    self.clear_paused_turn();
                    return Err(VmError::Internal("no paused execution to resume".into()));
                }
                self.reset_overdraw_flags();
                if !self.apply_resume_fuel(extra_fuel) {
                    return Ok(RunOutcome::OutOfFuel);
                }
                let prev_allow_pause = self.allow_pause_active;
                self.allow_pause_active = true;
                let slice = self.take_fuel_slice();
                if slice == 0 {
                    self.allow_pause_active = prev_allow_pause;
                    if self.timed_out || self.interrupted_abort || self.overdraw_exceeded {
                        let reason = self.classify_budget_stop_reason();
                        self.record_stop_context(reason);
                        self.clear_all_microtasks();
                        self.clear_paused_turn();
                        return Err(VmError::BudgetExceeded);
                    }
                    if self.last_pause_reason.is_none() {
                        self.last_pause_reason = Some(crate::interrupt::PauseReason::OutOfFuel);
                    }
                    return Ok(RunOutcome::OutOfFuel);
                }
                self.state.status = DISPATCH_OK;
                self.state.vm_ptr = (self as *mut Vm) as *mut core::ffi::c_void;
                if !self.state.fp.is_null() {
                    let cl_v = unsafe { (*self.state.fp).closure };
                    if let Some(p) = cl_v.as_ptr() {
                        let mid =
                            unsafe { (*(self.heap.ptr_to_raw(p) as *const ClosureCell)).module_id };
                        self.activate_module(mid);
                    }
                }
                self.sync_state_from_heap();

                let ip = self.state.cur_ip;
                let regs_ptr = self.state.paused_regs;
                let cage_ptr = self.state.cage_base;
                let ics_ptr = self.state.paused_ics;
                let status =
                    unsafe { self.enter_c_dispatch(ip, regs_ptr, cage_ptr, ics_ptr, slice) };
                self.allow_pause_active = prev_allow_pause;
                self.settle_fuel_slice();
                self.sync_heap_from_state();

                if phase == TURN_PAUSED_MODULE {
                    match status {
                        DISPATCH_BUDGET => {
                            if self.overdraw_exceeded || self.timed_out || self.interrupted_abort {
                                let reason = self.classify_budget_stop_reason();
                                self.record_stop_context(reason);
                                self.clear_all_microtasks();
                                self.clear_paused_turn();
                                return Err(VmError::BudgetExceeded);
                            }
                            if self.last_pause_reason.is_none() {
                                self.last_pause_reason =
                                    Some(crate::interrupt::PauseReason::OutOfFuel);
                            }
                            self.pause_pending = false;
                            self.state.pad0 = TURN_PAUSED_MODULE;
                            Ok(RunOutcome::OutOfFuel)
                        }
                        DISPATCH_OK => {
                            self.reset_paused_frames();
                            self.state.pad0 = TURN_IDLE;
                            let res = self.state.return_val;
                            self.begin_drain_phase(res)
                        }
                        DISPATCH_THROW => {
                            let exc = self.state.exception;
                            if self.last_throw_frames.is_empty()
                                || self.roots.last_throw_exc.raw() != exc.raw()
                            {
                                self.capture_throw_frames(exc);
                            }
                            self.reset_paused_frames();
                            self.state.pad0 = TURN_IDLE;
                            self.roots.pending_exception = exc;
                            let msg = self.format_thrown(exc);
                            Err(VmError::Thrown(msg))
                        }
                        DISPATCH_OOM => {
                            if self.last_stop_context.is_none() {
                                let src = self.classify_oom_source();
                                self.record_stop_context(crate::diagnostics::StopReason::Oom(src));
                            }
                            self.reset_paused_frames();
                            self.state.pad0 = TURN_IDLE;
                            Err(VmError::OutOfMemory)
                        }
                        DISPATCH_VERIFY_ERR => {
                            self.reset_paused_frames();
                            self.state.pad0 = TURN_IDLE;
                            Err(VmError::Verify("bytecode verification failed".into()))
                        }
                        other => {
                            self.reset_paused_frames();
                            self.state.pad0 = TURN_IDLE;
                            Err(VmError::Internal(format!(
                                "unexpected dispatch status {other}"
                            )))
                        }
                    }
                } else {
                    // Resuming a paused microtask JS closure frame!
                    match status {
                        DISPATCH_BUDGET => {
                            if self.overdraw_exceeded || self.timed_out || self.interrupted_abort {
                                let reason = self.classify_budget_stop_reason();
                                self.record_stop_context(reason);
                                self.clear_all_microtasks();
                                self.clear_paused_turn();
                                return Err(VmError::BudgetExceeded);
                            }
                            if self.last_pause_reason.is_none() {
                                self.last_pause_reason =
                                    Some(crate::interrupt::PauseReason::OutOfFuel);
                            }
                            self.pause_pending = false;
                            self.state.pad0 = TURN_PAUSED_DRAIN_FRAME;
                            Ok(RunOutcome::OutOfFuel)
                        }
                        DISPATCH_OK => {
                            self.reset_paused_frames();
                            let ret = self.state.return_val;
                            let base = self.state.pad1 as usize;
                            let child_val = self.root_at(base + 1);
                            self.set_root(base + 1, Value::UNDEFINED);
                            if child_val.is_object() {
                                let child_ptr = child_val.as_ptr().unwrap();
                                if let Some(h) = self.subsystems.promise
                                    && (h.resolve_promise)(self, child_ptr, ret).is_err()
                                {
                                    self.clear_paused_turn();
                                    return Err(VmError::OutOfMemory);
                                }
                            }
                            self.continue_drain_phase()
                        }
                        DISPATCH_THROW => {
                            self.reset_paused_frames();
                            let exc = self.state.exception;
                            self.state.status = DISPATCH_OK;
                            self.state.exception = Value::UNDEFINED;
                            let base = self.state.pad1 as usize;
                            let child_val = self.root_at(base + 1);
                            self.set_root(base + 1, Value::UNDEFINED);
                            if child_val.is_object() {
                                let child_ptr = child_val.as_ptr().unwrap();
                                if let Some(h) = self.subsystems.promise
                                    && (h.reject_promise)(self, child_ptr, exc).is_err()
                                {
                                    self.clear_paused_turn();
                                    return Err(VmError::OutOfMemory);
                                }
                                self.continue_drain_phase()
                            } else {
                                self.roots.pending_exception = exc;
                                let msg = self.format_thrown(exc);
                                self.clear_paused_turn();
                                Err(VmError::Thrown(msg))
                            }
                        }
                        DISPATCH_OOM => {
                            self.clear_paused_turn();
                            Err(VmError::OutOfMemory)
                        }
                        DISPATCH_VERIFY_ERR => {
                            self.clear_paused_turn();
                            Err(VmError::Verify("bytecode verification failed".into()))
                        }
                        other => {
                            self.clear_paused_turn();
                            Err(VmError::Internal(format!(
                                "unexpected dispatch status {other}"
                            )))
                        }
                    }
                }
            }
            _ => {
                self.clear_paused_turn();
                Err(VmError::Internal("no paused execution to resume".into()))
            }
        }
    }

    pub(crate) fn begin_drain_phase(&mut self, res: Value) -> Result<RunOutcome, VmError> {
        if !self.has_pending_microtasks() && !self.pause_pending {
            self.state.pad0 = TURN_IDLE;
            if self.restore_unlimited_after_drain {
                self.set_fuel_budget(u64::MAX);
            }
            return Ok(RunOutcome::Completed(res));
        }
        let base = self.roots.handles.len();
        self.state.pad1 = base as u32;
        self.push_root(res);
        self.push_root(Value::UNDEFINED); // slot for active microtask child promise
        self.state.pad0 = TURN_PAUSED_DRAIN_QUEUE;
        if self.pause_pending {
            self.pause_pending = false;
            return Ok(RunOutcome::OutOfFuel);
        }
        self.continue_drain_phase()
    }

    pub(crate) fn continue_drain_phase(&mut self) -> Result<RunOutcome, VmError> {
        let step_res = if let Some(h) = self.subsystems.promise {
            (h.drain_stepped)(self, true)
        } else {
            Ok(DrainStepOutcome::Done)
        };
        match step_res {
            Ok(DrainStepOutcome::Done) => {
                let base = self.state.pad1 as usize;
                let final_res = self.root_at(base);
                self.pop_roots(base);
                self.state.pad0 = TURN_IDLE;
                self.state.pad1 = 0;
                if self.restore_unlimited_after_drain {
                    self.set_fuel_budget(u64::MAX);
                }
                Ok(RunOutcome::Completed(final_res))
            }
            Ok(DrainStepOutcome::PausedQueue) => {
                self.state.pad0 = TURN_PAUSED_DRAIN_QUEUE;
                Ok(RunOutcome::OutOfFuel)
            }
            Ok(DrainStepOutcome::PausedFrame(child)) => {
                let base = self.state.pad1 as usize;
                let child_val = if child.is_null() {
                    Value::UNDEFINED
                } else {
                    Value::from_object(child)
                };
                self.set_root(base + 1, child_val);
                self.state.pad0 = TURN_PAUSED_DRAIN_FRAME;
                Ok(RunOutcome::OutOfFuel)
            }
            Err(e) => {
                if matches!(e, VmError::BudgetExceeded) {
                    self.clear_all_microtasks();
                }
                self.clear_paused_turn();
                Err(e)
            }
        }
    }

    pub(crate) fn clear_paused_turn(&mut self) {
        if matches!(
            self.state.pad0,
            TURN_PAUSED_DRAIN_QUEUE | TURN_PAUSED_DRAIN_FRAME
        ) {
            let base = self.state.pad1 as usize;
            if base <= self.roots.handles.len() {
                self.pop_roots(base);
            }
        }
        self.state.pad0 = TURN_IDLE;
        self.state.pad1 = 0;
        self.clear_overdraw_state();
        if self.restore_unlimited_after_drain {
            self.set_fuel_budget(u64::MAX);
        }
        self.reset_paused_frames();
    }

    /// Abandon a stepped paused turn cleanly (recording a [`crate::diagnostics::StopContext`]
    /// with live JS frames if none was recorded yet, purging pending microtasks, and resetting
    /// paused frames and drain handle roots back to `TURN_IDLE`).
    ///
    /// @ref LLP 0016.005#22-live-approval-gates--stepped-interrupthandlepause-cratesibex-agentsrcapprovalrs-srcdriverrs — clean stepped pause teardown
    pub fn abandon_paused_turn(&mut self, reason: Option<crate::diagnostics::StopReason>) {
        if let Some(r) = reason
            && self.last_stop_context.is_none()
        {
            self.record_stop_context(r);
        }
        self.clear_all_microtasks();
        self.clear_paused_turn();
    }

    #[inline]
    fn reset_paused_frames(&mut self) {
        self.roots.active_frames = 0;
        self.state.fp = self.state.frames_base;
        self.state.entry_fp = self.state.frames_base;
        self.state.cur_ip = core::ptr::null();
        self.state.paused_regs = core::ptr::null_mut();
        self.state.paused_ics = core::ptr::null_mut();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vm::VmConfig;
    use ibex_bc::{Emitter, FuncBuild, ModuleBuilder, Opcode};

    /// Build bytecode for:
    /// `globalThis.done = 0; queueMicrotask(() => { globalThis.done = 1 }); queueMicrotask(() => { globalThis.done = 2 });`
    fn build_two_microtasks_module() -> Vec<u8> {
        let mut mb = ModuleBuilder::new();
        let s_main = mb.intern_string("main");
        let s_cb1 = mb.intern_string("cb1");
        let s_cb2 = mb.intern_string("cb2");
        let s_done = mb.intern_string("done") as u16;
        let s_qm = mb.intern_string("queueMicrotask") as u16;

        // fn#0: () => { globalThis.done = 1; }
        let mut e1 = Emitter::new();
        e1.emit_u8_i32(Opcode::LoadI32, 0, 1);
        e1.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_done, 0);
        e1.emit_u8(Opcode::LoadUndef, 0);
        e1.emit_u8(Opcode::Ret, 0);
        let f1 = mb.add_function(FuncBuild {
            name_str: s_cb1,
            num_regs: 2,
            num_params: 0,
            num_ics: 1,
            num_upvalues: 0,
            flags: 0,
            code: e1.finish(),
            handlers: vec![],
        });

        // fn#1: () => { globalThis.done = 2; }
        let mut e2 = Emitter::new();
        e2.emit_u8_i32(Opcode::LoadI32, 0, 2);
        e2.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_done, 0);
        e2.emit_u8(Opcode::LoadUndef, 0);
        e2.emit_u8(Opcode::Ret, 0);
        let f2 = mb.add_function(FuncBuild {
            name_str: s_cb2,
            num_regs: 2,
            num_params: 0,
            num_ics: 1,
            num_upvalues: 0,
            flags: 0,
            code: e2.finish(),
            handlers: vec![],
        });

        // entry: globalThis.done = 0; queueMicrotask(f1); queueMicrotask(f2); return 42;
        let mut em = Emitter::new();
        em.emit_u8(Opcode::LoadZero, 0);
        em.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_done, 0);
        em.emit_u8_u16_u8(Opcode::GetGlobalById, 1, s_qm, 1);
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, f1, 0);
        em.emit_u8_u8_u8(Opcode::Call1, 3, 1, 2);
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, f2, 0);
        em.emit_u8_u8_u8(Opcode::Call1, 3, 1, 2);
        em.emit_u8_i32(Opcode::LoadI32, 0, 42);
        em.emit_u8(Opcode::Ret, 0);
        let fm = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 4,
            num_params: 0,
            num_ics: 2,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![],
        });
        mb.set_entry(fm as u32);
        mb.finish()
    }

    #[test]
    fn microtask_fuel_pause_and_resume_never_drops_jobs() {
        let bytes = build_two_microtasks_module();

        // Fuel = 1: pauses cleanly (OutOfFuel, NOT Err), then resume finishes BOTH jobs!
        let mut vm1 = Vm::new(VmConfig {
            fuel_budget: 1,
            ..VmConfig::default()
        })
        .unwrap();
        let out1 = vm1.run_module_stepped(bytes.clone()).unwrap();
        assert!(matches!(out1, RunOutcome::OutOfFuel));
        assert_eq!(vm1.get_global("done").as_f64(), Some(0.0));
        let done1 = vm1.resume_with_fuel(8).unwrap();
        assert!(matches!(done1, RunOutcome::Completed(v) if v.as_f64() == Some(42.0)));
        assert_eq!(vm1.get_global("done").as_f64(), Some(2.0));
        assert!(vm1.roots.microtasks.is_empty());
        // Calling resume after completion reports no paused execution.
        assert!(vm1.resume_with_fuel(1).is_err());

        // Fuel = 2: MUST pause before job2 completes (NOT return Completed with done=1!).
        let mut vm2 = Vm::new(VmConfig {
            fuel_budget: 2,
            ..VmConfig::default()
        })
        .unwrap();
        let out2 = vm2.run_module_stepped(bytes.clone()).unwrap();
        assert!(matches!(out2, RunOutcome::OutOfFuel));
        assert_eq!(vm2.get_global("done").as_f64(), Some(1.0));
        let done2 = vm2.resume_with_fuel(1).unwrap();
        assert!(matches!(done2, RunOutcome::Completed(v) if v.as_f64() == Some(42.0)));
        assert_eq!(vm2.get_global("done").as_f64(), Some(2.0));
        assert!(vm2.roots.microtasks.is_empty());

        // Fuel = 3: completes both jobs in one turn.
        let mut vm3 = Vm::new(VmConfig {
            fuel_budget: 3,
            ..VmConfig::default()
        })
        .unwrap();
        let out3 = vm3.run_module_stepped(bytes.clone()).unwrap();
        assert!(matches!(out3, RunOutcome::Completed(v) if v.as_f64() == Some(42.0)));
        assert_eq!(vm3.get_global("done").as_f64(), Some(2.0));

        // Fuel = 0 stepping 1 unit at a time finishes every queued job exactly once.
        let mut vm0 = Vm::new(VmConfig {
            fuel_budget: 0,
            ..VmConfig::default()
        })
        .unwrap();
        let mut out = vm0.run_module_stepped(bytes).unwrap();
        let mut steps = 0u32;
        while matches!(out, RunOutcome::OutOfFuel) {
            steps += 1;
            assert!(steps < 16);
            out = vm0.resume_with_fuel(1).unwrap();
        }
        assert!(matches!(out, RunOutcome::Completed(v) if v.as_f64() == Some(42.0)));
        assert_eq!(vm0.get_global("done").as_f64(), Some(2.0));
        assert!(vm0.roots.microtasks.is_empty());
    }
}
