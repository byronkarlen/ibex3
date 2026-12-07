//! Cross-thread cooperative interruption (`InterruptHandle`) supporting both `Pause`
//! (preserving the live JS call stack for host inspection/resumption) and `Abort`
//! (uncatchable turn termination) with zero hot-path instructions in `dispatch.c`.
//!
//! @ref LLP 0014.001#21-interrupthandle-pause--abort-cratesibex-vmsrcinterruptrs — cross-thread InterruptHandle

use std::sync::Arc;
use std::sync::atomic::{AtomicU8, Ordering};

/// Requested cooperative interrupt action polled at cold VM safepoints.
#[repr(u8)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum InterruptKind {
    #[default]
    None = 0,
    /// Pause at the next top-level slice refill with the call stack intact (`RunOutcome::OutOfFuel`
    /// with `Vm::last_pause_reason() == Some(PauseReason::Interrupt)`), allowing the host to inspect
    /// frames and call `resume_with_fuel(...)` or abandon the turn.
    Pause = 1,
    /// Terminate the turn uncatchably (`VmError::BudgetExceeded` with `StopReason::Interrupted`).
    Abort = 2,
}

impl InterruptKind {
    #[inline]
    pub const fn from_u8(raw: u8) -> Self {
        match raw {
            1 => Self::Pause,
            2 => Self::Abort,
            _ => Self::None,
        }
    }
}

/// Reason a stepped top-level turn paused with `RunOutcome::OutOfFuel`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum PauseReason {
    OutOfFuel,
    Interrupt,
}

/// Cloneable, `Send + Sync` external interrupt token attached to a [`crate::Vm`].
///
/// Polled strictly at cold boundaries (`ibex_slow_budget`, `charge_fuel`, `charge_runtime_fuel`,
/// `dispatch_native`) via a single `Ordering::Relaxed` atomic load.
#[derive(Clone, Debug)]
pub struct InterruptHandle(Arc<AtomicU8>);

impl Default for InterruptHandle {
    fn default() -> Self {
        Self::new()
    }
}

impl InterruptHandle {
    #[inline]
    pub fn new() -> Self {
        Self(Arc::new(AtomicU8::new(InterruptKind::None as u8)))
    }

    /// Request a resumable pause at the next top-level safepoint (does not downgrade an active `Abort`).
    #[inline]
    pub fn request_pause(&self) {
        let _ = self.0.compare_exchange(
            InterruptKind::None as u8,
            InterruptKind::Pause as u8,
            Ordering::Release,
            Ordering::Relaxed,
        );
    }

    /// Request immediate uncatchable turn termination.
    #[inline]
    pub fn request_abort(&self) {
        self.0.store(InterruptKind::Abort as u8, Ordering::Release);
    }

    /// Clear any pending pause or abort request.
    #[inline]
    pub fn clear(&self) {
        self.0.store(InterruptKind::None as u8, Ordering::Release);
    }

    /// Atomically clear `Pause` back to `None` without ever erasing a concurrent `Abort`.
    /// Returns `true` if `Pause` was cleared (safe to resume), or `false` if `Abort` is set.
    #[inline]
    pub fn clear_if_paused(&self) -> bool {
        let cur = self.0.load(Ordering::Acquire);
        if cur == InterruptKind::Abort as u8 {
            return false;
        }
        if cur == InterruptKind::Pause as u8 {
            return self
                .0
                .compare_exchange(
                    InterruptKind::Pause as u8,
                    InterruptKind::None as u8,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                )
                .is_ok();
        }
        true
    }

    /// Read the current interrupt request state.
    #[inline(always)]
    pub fn state(&self) -> InterruptKind {
        InterruptKind::from_u8(self.0.load(Ordering::Relaxed))
    }

    /// Convenience predicate: `true` if `Pause` or `Abort` is requested.
    #[inline(always)]
    pub fn is_requested(&self) -> bool {
        self.0.load(Ordering::Relaxed) != InterruptKind::None as u8
    }
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<InterruptHandle>();
};

impl crate::vm::Vm {
    /// Attach or detach a cross-thread cooperative [`InterruptHandle`].
    pub fn set_interrupt_handle(&mut self, handle: Option<InterruptHandle>) {
        self.interrupt_handle = handle;
        self.interrupted_abort = false;
    }

    /// Borrow the currently attached [`InterruptHandle`], if any.
    #[inline]
    pub fn interrupt_handle(&self) -> Option<&InterruptHandle> {
        self.interrupt_handle.as_ref()
    }

    /// Reason the most recent stepped turn paused with `RunOutcome::OutOfFuel`.
    #[inline]
    pub fn last_pause_reason(&self) -> Option<PauseReason> {
        self.last_pause_reason
    }

    /// Returns `true` if the most recent turn was terminated by [`InterruptHandle::request_abort`].
    #[inline]
    pub fn interrupted_abort(&self) -> bool {
        self.interrupted_abort
    }

    /// Poll the attached [`InterruptHandle`] via a single relaxed atomic load.
    #[inline(always)]
    pub(crate) fn poll_interrupt(&self) -> InterruptKind {
        match self.interrupt_handle {
            Some(ref h) => h.state(),
            None => InterruptKind::None,
        }
    }

    /// Check whether an uncatchable abort interrupt has been requested and latch `interrupted_abort`.
    #[inline(always)]
    pub(crate) fn check_interrupt_abort(&mut self) -> bool {
        if self.interrupted_abort {
            return true;
        }
        if self.poll_interrupt() == InterruptKind::Abort {
            self.interrupted_abort = true;
            return true;
        }
        false
    }

    /// Cold budget-refill interrupt check called from `ibex_slow_budget`.
    /// Returns `Some(0)` if dispatch must stop immediately, `Some(grant)` for an overdraw slice,
    /// or `None` to continue with normal fuel slicing.
    pub(crate) fn handle_budget_interrupt(&mut self) -> Option<u32> {
        match self.poll_interrupt() {
            InterruptKind::None => None,
            InterruptKind::Abort => {
                self.interrupted_abort = true;
                self.state.fuel_slice_granted = 0;
                self.state.status = crate::abi::DISPATCH_BUDGET;
                Some(0)
            }
            InterruptKind::Pause => {
                // Only pause at top-level pausable frames: inside nested callbacks (e.g. sort
                // comparators) or non-pausable `call_value`, leave `Pause` pending rather than
                // escalating into `NestedOverdraw` or misreporting `out_of_fuel`.
                if self.allow_pause_active
                    && self.nested_rust_depth == 0
                    && self.state.entry_fp == self.state.frames_base
                {
                    self.last_pause_reason = Some(PauseReason::Interrupt);
                    self.state.fuel_slice_granted = 0;
                    self.state.status = crate::abi::DISPATCH_BUDGET;
                    Some(0)
                } else {
                    None
                }
            }
        }
    }
}
