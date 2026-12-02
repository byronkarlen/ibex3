//! Deterministic fuel accounting and resumable pause/resume execution helpers for `Vm`.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — deterministic resumable fuel

use crate::abi::{
    DISPATCH_BUDGET, DISPATCH_OK, DISPATCH_OOM, DISPATCH_THROW, DISPATCH_VERIFY_ERR, VmState,
};
use crate::vm::{DEFAULT_FUEL_SLICE, RunOutcome, Vm, VmError, ibex_dispatch_enter};
use ibex_heap::{CellHeader, CellKind, ClosureCell};
use ibex_value::{HeapPtr32, Value};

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
        self.state.fuel_remaining_u64 = budget;
        self.state.fuel_remaining = budget.min(u32::MAX as u64) as u32;
    }

    /// Charge `units` of deterministic fuel from Rust runtime helpers (microtasks, RegExp, JSON).
    #[inline]
    pub fn charge_fuel(&mut self, units: u64) -> Result<(), VmError> {
        if self.state.fuel_remaining_u64 == u64::MAX {
            self.state.fuel_spent = self.state.fuel_spent.saturating_add(units);
            return Ok(());
        }
        if self.state.fuel_remaining_u64 < units {
            self.state.fuel_spent = self
                .state
                .fuel_spent
                .saturating_add(self.state.fuel_remaining_u64);
            self.state.fuel_remaining_u64 = 0;
            return Err(VmError::BudgetExceeded);
        }
        self.state.fuel_remaining_u64 -= units;
        self.state.fuel_spent = self.state.fuel_spent.saturating_add(units);
        Ok(())
    }

    #[inline]
    pub(crate) fn take_fuel_slice(&mut self) -> u32 {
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
        let left = self.state.fuel_budget_left.min(self.state.fuel_slice_granted);
        let spent = (self.state.fuel_slice_granted - left) as u64;
        self.state.fuel_spent = self.state.fuel_spent.saturating_add(spent);
        if self.state.fuel_remaining_u64 != u64::MAX {
            self.state.fuel_remaining_u64 = self.state.fuel_remaining_u64.saturating_add(left as u64);
        }
        self.state.fuel_slice_granted = 0;
        self.state.fuel_budget_left = 0;
    }

    /// Load and execute an `.ibc` module with resumable fuel stepping.
    /// Returns `Ok(RunOutcome::OutOfFuel)` if budget expires mid-execution; call
    /// `resume_with_fuel(extra)` to continue from the exact paused bytecode instruction!
    pub fn run_module_stepped(&mut self, ibc_bytes: Vec<u8>) -> Result<RunOutcome, VmError> {
        self.load_module(ibc_bytes)?;
        let entry_fn = self.module.as_ref().unwrap().entry_func;
        let code_ptr = self.ensure_verified(entry_fn)?;

        let cl_ptr = self
            .alloc_gc(ibex_heap::closure_size(0))
            .map_err(|_| VmError::OutOfMemory)?;
        unsafe {
            let cl = self.heap.ptr_to_raw(cl_ptr) as *mut ClosureCell;
            (*cl).header = CellHeader::new(CellKind::Closure, 0, 0, entry_fn);
            (*cl).proto = self.roots.intrinsics.function_proto;
            (*cl).instance_shape = 0;
            (*cl).props = HeapPtr32::NULL;
            (*cl).module_id = 0;
        }
        let closure_val = Value::from_object(cl_ptr);
        let this_val = Value::from_object(self.roots.intrinsics.global_obj);
        match self.enter_closure_inner(entry_fn, code_ptr, closure_val, this_val, &[], true)? {
            RunOutcome::OutOfFuel => Ok(RunOutcome::OutOfFuel),
            RunOutcome::Completed(res) => {
                let saved = self.push_root(res);
                self.drain_microtasks()?;
                let final_res = self.root_at(saved);
                self.pop_roots(saved);
                Ok(RunOutcome::Completed(final_res))
            }
        }
    }

    /// Resume a module previously paused with `RunOutcome::OutOfFuel`, adding `extra_fuel` units.
    pub fn resume_with_fuel(&mut self, extra_fuel: u64) -> Result<RunOutcome, VmError> {
        if self.state.paused_regs.is_null() || self.state.cur_ip.is_null() {
            return Err(VmError::Internal("no paused execution to resume".into()));
        }
        if self.state.fuel_remaining_u64 != u64::MAX {
            self.state.fuel_remaining_u64 = self.state.fuel_remaining_u64.saturating_add(extra_fuel);
        }
        let slice = self.take_fuel_slice();
        if slice == 0 {
            return Ok(RunOutcome::OutOfFuel);
        }
        self.state.status = DISPATCH_OK;
        self.state.vm_ptr = (self as *mut Vm) as *mut core::ffi::c_void;
        self.sync_state_from_heap();

        let state_ptr: *mut VmState = &mut *self.state;
        let ip = self.state.cur_ip;
        let regs_ptr = self.state.paused_regs;
        let cage_ptr = self.state.cage_base;
        let ics_ptr = self.state.paused_ics;
        let status = unsafe {
            ibex_dispatch_enter(state_ptr, ip, regs_ptr, cage_ptr, ics_ptr, slice)
        };
        self.settle_fuel_slice();
        self.sync_heap_from_state();

        match status {
            DISPATCH_BUDGET => Ok(RunOutcome::OutOfFuel),
            DISPATCH_OK => {
                self.reset_paused_frames();
                let res = self.state.return_val;
                let saved = self.push_root(res);
                self.drain_microtasks()?;
                let final_res = self.root_at(saved);
                self.pop_roots(saved);
                Ok(RunOutcome::Completed(final_res))
            }
            DISPATCH_THROW => {
                self.reset_paused_frames();
                let exc = self.state.exception;
                self.roots.pending_exception = exc;
                let msg = self.format_value(exc);
                Err(VmError::Thrown(msg))
            }
            DISPATCH_OOM => {
                self.reset_paused_frames();
                Err(VmError::OutOfMemory)
            }
            DISPATCH_VERIFY_ERR => {
                self.reset_paused_frames();
                Err(VmError::Verify("bytecode verification failed".into()))
            }
            other => {
                self.reset_paused_frames();
                Err(VmError::Internal(format!("unexpected dispatch status {other}")))
            }
        }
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
