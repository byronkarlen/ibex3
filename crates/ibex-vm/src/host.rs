//! Tier 3 host execution contract: persistent GC-traced `HostRoot`, host-settled `HostPromise`,
//! resumable idle microtask draining, turn-scoped cancellation, and deterministic `ArrayBuffer`
//! detachment.
//!
//! @ref LLP 0005.001#tier-3--persistent-hostroot-hostpromise-bounded-overdraw-fuel-and-idle-drain-cratesibex-vmsrchostrs — Exact3 host execution contract

use crate::fuel::{TURN_IDLE, TURN_PAUSED_DRAIN_FRAME, TURN_PAUSED_DRAIN_QUEUE, TURN_PAUSED_MODULE};
use crate::promise::{PROMISE_REJECTED, alloc_promise, resolve_promise, settle_promise};
use crate::vm::{RunOutcome, Vm, VmError};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, FLAG_EXTERNAL};
use ibex_value::Value;
use std::sync::Arc;

/// Deterministic or wall-clock time source for `Date.now()`, `new Date()`, and `Intl`.
///
/// @ref LLP 0005.005#2-deterministic-hostenv-complete-date-unicode-p-and-opt-in-icu4x-intl — deterministic HostEnv clock
#[derive(Clone, Default)]
pub enum HostClock {
    /// Real wall clock (`SystemTime::now()`).
    #[default]
    System,
    /// Fixed deterministic UTC epoch milliseconds (for replay and unit tests).
    Fixed(i64),
    /// Custom deterministic callback returning UTC epoch milliseconds.
    Callback(Arc<dyn Fn() -> i64 + Send + Sync>),
}

impl core::fmt::Debug for HostClock {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::System => f.write_str("HostClock::System"),
            Self::Fixed(ms) => f.debug_tuple("HostClock::Fixed").field(ms).finish(),
            Self::Callback(_) => f.write_str("HostClock::Callback(..)"),
        }
    }
}

impl HostClock {
    /// Read current UTC epoch milliseconds according to this clock source.
    pub fn now_ms(&self) -> i64 {
        match self {
            Self::System => std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.as_millis() as i64)
                .unwrap_or(0),
            Self::Fixed(ms) => *ms,
            Self::Callback(cb) => cb(),
        }
    }
}

/// Structured console log level delivered to [`HostConsole`] callbacks.
///
/// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — structured console sink
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ConsoleLevel {
    Log,
    Info,
    Warn,
    Error,
    Debug,
}

impl ConsoleLevel {
    #[inline]
    pub const fn from_bound_cap(tag: u32) -> Self {
        match tag {
            1 => Self::Info,
            2 => Self::Warn,
            3 => Self::Error,
            4 => Self::Debug,
            _ => Self::Log,
        }
    }

    #[inline]
    pub const fn prefix(self) -> &'static str {
        match self {
            Self::Log => "[log]",
            Self::Info => "[info]",
            Self::Warn => "[warn]",
            Self::Error => "[error]",
            Self::Debug => "[debug]",
        }
    }
}

/// Pluggable host entropy source outside the GC heap (snapshot-safe).
///
/// Backed into both JS `Math.random()` and `Vm::host_random_bytes(...)` so Exact3's
/// `SessionCrypto` and JS randomness share one deterministic, draw-counted entropy source.
///
/// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — unified HostEnv RNG
pub trait HostRngSource: Send + Sync {
    fn next_u64(&self) -> u64;
    fn fill_bytes(&self, dest: &mut [u8]) {
        let mut i = 0;
        while i < dest.len() {
            let word = self.next_u64().to_le_bytes();
            let take = (dest.len() - i).min(8);
            dest[i..i + take].copy_from_slice(&word[..take]);
            i += take;
        }
    }
}

struct FnRngSource<F, G> {
    next_u64_fn: F,
    fill_bytes_fn: Option<G>,
}

impl<F, G> HostRngSource for FnRngSource<F, G>
where
    F: Fn() -> u64 + Send + Sync,
    G: Fn(&mut [u8]) + Send + Sync,
{
    fn next_u64(&self) -> u64 {
        (self.next_u64_fn)()
    }
    fn fill_bytes(&self, dest: &mut [u8]) {
        if let Some(ref f) = self.fill_bytes_fn {
            f(dest);
        } else {
            let mut i = 0;
            while i < dest.len() {
                let word = (self.next_u64_fn)().to_le_bytes();
                let take = (dest.len() - i).min(8);
                dest[i..i + take].copy_from_slice(&word[..take]);
                i += take;
            }
        }
    }
}

/// Cloneable, snapshot-safe host RNG handle attached to [`HostEnv`].
#[derive(Clone)]
pub struct HostRng(pub Arc<dyn HostRngSource>);

impl core::fmt::Debug for HostRng {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HostRng(..)")
    }
}

impl HostRng {
    pub fn from_next_u64<F: Fn() -> u64 + Send + Sync + 'static>(f: F) -> Self {
        Self(Arc::new(FnRngSource::<F, fn(&mut [u8])> {
            next_u64_fn: f,
            fill_bytes_fn: None,
        }))
    }

    pub fn from_callbacks<F, G>(next_u64_fn: F, fill_bytes_fn: G) -> Self
    where
        F: Fn() -> u64 + Send + Sync + 'static,
        G: Fn(&mut [u8]) + Send + Sync + 'static,
    {
        Self(Arc::new(FnRngSource {
            next_u64_fn,
            fill_bytes_fn: Some(fill_bytes_fn),
        }))
    }

    #[inline]
    pub fn rng_next_u64(&self) -> u64 {
        self.0.next_u64()
    }

    #[inline]
    pub fn rng_fill_bytes(&self, dest: &mut [u8]) {
        self.0.fill_bytes(dest);
    }
}

/// Callback type for structured `console.*` output.
pub type HostConsoleCallback = Arc<dyn Fn(ConsoleLevel, &str) + Send + Sync>;

/// Cloneable, snapshot-safe structured `console.*` sink attached to [`HostEnv`].
#[derive(Clone)]
pub struct HostConsole(pub HostConsoleCallback);

impl core::fmt::Debug for HostConsole {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HostConsole(..)")
    }
}

impl HostConsole {
    pub fn new<F: Fn(ConsoleLevel, &str) + Send + Sync + 'static>(f: F) -> Self {
        Self(Arc::new(f))
    }

    #[inline]
    pub fn emit(&self, level: ConsoleLevel, msg: &str) {
        (self.0)(level, msg);
    }
}

/// Deterministic realm host environment inputs (clock, RNG, structured console sink, default
/// BCP 47 locale, and time zone offset) living strictly outside the GC heap (snapshot-safe).
///
/// @ref LLP 0005.005#2-deterministic-hostenv-complete-date-unicode-p-and-opt-in-icu4x-intl — realm HostEnv contract
/// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — unified HostEnv outside the heap
#[derive(Clone, Debug)]
pub struct HostEnv {
    pub clock: HostClock,
    pub default_locale: String,
    /// Local time zone offset in minutes east of UTC (e.g. `0` for UTC, `-480` for UTC-8,
    /// `+540` for UTC+9). JS `Date.prototype.getTimezoneOffset()` returns `-tz_offset_minutes`.
    pub tz_offset_minutes: i32,
    /// Optional pluggable RNG backing both `Math.random()` and `Vm::host_random_bytes`.
    pub rng: Option<HostRng>,
    /// Optional structured console callback capturing `console.{log,info,warn,error,debug}`.
    pub console: Option<HostConsole>,
}

impl HostEnv {
    /// Read current UTC epoch milliseconds from `self.clock`.
    #[inline]
    pub fn now_epoch_ms(&self) -> i64 {
        self.clock.now_ms()
    }
}

impl Default for HostEnv {
    fn default() -> Self {
        Self {
            clock: HostClock::System,
            default_locale: "en-US".to_string(),
            tz_offset_minutes: 0,
            rng: None,
            console: None,
        }
    }
}

/// Backing slot inside `VmRoots::host_roots`, traced on every minor and major GC.
#[derive(Copy, Clone, Debug)]
pub struct HostRootSlot {
    pub value: Value,
    pub generation: u32,
    pub turn_id: u32,
    pub live: bool,
    pub is_promise: bool,
}

/// Persistent, GC-traced, non-`Copy` handle to a JS value owned by the Rust host across turns.
///
/// Unpin explicitly via [`Vm::unpin_host_root`] or bulk-clear via [`Vm::unpin_turn_roots`] /
/// [`Vm::cancel_turn`]. Stale handles (e.g. after turn cancellation or unpinning) are detected
/// deterministically by generation counter checks.
///
/// @ref LLP 0005.001#tier-3--persistent-hostroot-hostpromise-bounded-overdraw-fuel-and-idle-drain-cratesibex-vmsrchostrs — persistent HostRoot
#[derive(Debug, Eq, PartialEq)]
pub struct HostRoot {
    pub index: u32,
    pub generation: u32,
    pub turn_id: u32,
}

impl HostRoot {
    #[inline]
    pub fn turn_id(&self) -> u32 {
        self.turn_id
    }
}

/// Host-owned handle to a pending JS `Promise` created via [`Vm::create_host_promise`].
///
/// Consumed (one-shot) by [`Vm::resolve_host_promise`] or [`Vm::reject_host_promise`],
/// delegating directly to `promise::resolve_promise` / `promise::settle_promise` so thenable
/// adoption, cycle checks, and microtask enqueuing match JS promises identically.
///
/// @ref LLP 0005.001#tier-3--persistent-hostroot-hostpromise-bounded-overdraw-fuel-and-idle-drain-cratesibex-vmsrchostrs — HostPromise
#[derive(Debug, Eq, PartialEq)]
pub struct HostPromise {
    root: HostRoot,
}

impl HostPromise {
    #[inline]
    pub fn turn_id(&self) -> u32 {
        self.root.turn_id
    }

    /// Borrow the underlying [`HostRoot`] (e.g., to inspect the pinned Promise value).
    #[inline]
    pub fn host_root(&self) -> &HostRoot {
        &self.root
    }
}

impl Vm {
    fn pin_host_root_inner(&mut self, val: Value, turn_id: u32, is_promise: bool) -> HostRoot {
        if let Some(idx) = self.roots.host_root_free.pop() {
            let slot = &mut self.roots.host_roots[idx as usize];
            debug_assert!(!slot.live);
            slot.value = val;
            slot.turn_id = turn_id;
            slot.live = true;
            slot.is_promise = is_promise;
            self.roots.live_host_roots += 1;
            HostRoot {
                index: idx,
                generation: slot.generation,
                turn_id,
            }
        } else {
            let idx = self.roots.host_roots.len() as u32;
            self.roots.host_roots.push(HostRootSlot {
                value: val,
                generation: 1,
                turn_id,
                live: true,
                is_promise,
            });
            self.roots.live_host_roots += 1;
            HostRoot {
                index: idx,
                generation: 1,
                turn_id,
            }
        }
    }

    pub(crate) fn unpin_host_root_slot(&mut self, idx: usize) -> bool {
        let Some(slot) = self.roots.host_roots.get_mut(idx) else {
            return false;
        };
        if !slot.live {
            return false;
        }
        slot.live = false;
        slot.is_promise = false;
        slot.value = Value::UNDEFINED;
        slot.generation = slot.generation.wrapping_add(1);
        self.roots.host_root_free.push(idx as u32);
        self.roots.live_host_roots -= 1;
        true
    }

    /// Number of currently live persistent `HostRoot` entries (including pending `HostPromise`s).
    #[inline]
    pub fn live_host_root_count(&self) -> usize {
        self.roots.live_host_roots
    }

    /// Pin a JS `Value` as a persistent GC-traced [`HostRoot`] associated with `turn_id`.
    #[must_use]
    pub fn pin_host_root(&mut self, val: Value, turn_id: u32) -> HostRoot {
        self.pin_host_root_inner(val, turn_id, false)
    }

    /// Read the current (possibly GC-relocated) `Value` of a live [`HostRoot`].
    /// Returns `None` if the root was already unpinned or invalidated by turn cancellation.
    #[inline]
    pub fn read_host_root(&self, root: &HostRoot) -> Option<Value> {
        let slot = self.roots.host_roots.get(root.index as usize)?;
        if slot.live && slot.generation == root.generation {
            Some(slot.value)
        } else {
            None
        }
    }

    /// Explicitly unpin a [`HostRoot`], returning `true` if it was live and `false` if already
    /// invalidated (e.g., by [`Vm::unpin_turn_roots`] or [`Vm::cancel_turn`]).
    pub fn unpin_host_root(&mut self, root: HostRoot) -> bool {
        let idx = root.index as usize;
        let matches = self
            .roots
            .host_roots
            .get(idx)
            .is_some_and(|s| s.live && s.generation == root.generation);
        if matches {
            self.unpin_host_root_slot(idx)
        } else {
            false
        }
    }

    /// Bulk-unpin all live [`HostRoot`] entries tagged with `turn_id`.
    /// Returns the number of unpinned roots.
    pub fn unpin_turn_roots(&mut self, turn_id: u32) -> usize {
        let mut count = 0usize;
        let len = self.roots.host_roots.len();
        for idx in 0..len {
            if self.roots.host_roots[idx].live && self.roots.host_roots[idx].turn_id == turn_id {
                self.unpin_host_root_slot(idx);
                count += 1;
            }
        }
        count
    }

    /// Allocate a real JS `Promise` cell and pin it with a host-owned [`HostPromise`] handle.
    #[must_use = "HostPromise must be resolved, rejected, or cancelled"]
    pub fn create_host_promise(&mut self, turn_id: u32) -> Result<(Value, HostPromise), VmError> {
        let ptr = alloc_promise(self).map_err(|_| VmError::OutOfMemory)?;
        let val = Value::from_object(ptr);
        let root = self.pin_host_root_inner(val, turn_id, true);
        Ok((val, HostPromise { root }))
    }

    /// Returns `true` if a JS module or frame is currently active or fuel-paused.
    #[inline]
    pub(crate) fn is_module_paused_or_active(&self) -> bool {
        self.state.pad0 == TURN_PAUSED_MODULE
            || !self.state.paused_regs.is_null()
            || self.roots.active_frames > 0
    }

    /// Fulfill/adopt `val` into a host-owned [`HostPromise`], unpinning its root only on success.
    ///
    /// Refuses settlement if a JS frame is active or fuel-paused without unpinning so the caller
    /// may retry after resuming. Returns `Err` if `hp` was already settled or cancelled.
    /// Delegates directly to `promise::resolve_promise` to preserve thenable adoption, one-shot
    /// semantics, and self-resolution cycle checks.
    pub fn resolve_host_promise(&mut self, hp: &HostPromise, val: Value) -> Result<(), VmError> {
        if self.is_module_paused_or_active() {
            return Err(VmError::Internal(
                "cannot settle HostPromise while JS module frame is active or fuel-paused".into(),
            ));
        }
        let Some(p_val) = self.read_host_root(&hp.root) else {
            return Err(VmError::Internal(
                "host promise already settled or cancelled".into(),
            ));
        };
        let mut scope = self.root_scope();
        let h_p = scope.root(p_val);
        let h_val = scope.root(val);
        let p_ptr = scope.get_ptr(h_p);
        let val_live = scope.get(h_val);
        resolve_promise(scope.vm(), p_ptr, val_live).map_err(|_| VmError::OutOfMemory)?;
        scope.vm().unpin_host_root_slot(hp.root.index as usize);
        Ok(())
    }

    /// Reject a host-owned [`HostPromise`] with `err`, unpinning its root only on success.
    ///
    /// Refuses settlement if a JS frame is active or fuel-paused without unpinning so the caller
    /// may retry after resuming. Returns `Err` if `hp` was already settled or cancelled.
    pub fn reject_host_promise(&mut self, hp: &HostPromise, err: Value) -> Result<(), VmError> {
        if self.is_module_paused_or_active() {
            return Err(VmError::Internal(
                "cannot settle HostPromise while JS module frame is active or fuel-paused".into(),
            ));
        }
        let Some(p_val) = self.read_host_root(&hp.root) else {
            return Err(VmError::Internal(
                "host promise already settled or cancelled".into(),
            ));
        };
        let mut scope = self.root_scope();
        let h_p = scope.root(p_val);
        let h_err = scope.root(err);
        let p_ptr = scope.get_ptr(h_p);
        let err_live = scope.get(h_err);
        settle_promise(scope.vm(), p_ptr, PROMISE_REJECTED, err_live)
            .map_err(|_| VmError::OutOfMemory)?;
        scope.vm().unpin_host_root_slot(hp.root.index as usize);
        Ok(())
    }

    /// Drain queued microtasks on an idle (or drain-paused) VM with resumable deterministic fuel.
    ///
    /// Reuses `fuel.rs`'s `begin_drain_phase` / `continue_drain_phase` state machine so host-settled
    /// `HostPromise` reactions step cleanly across `RunOutcome::OutOfFuel` boundaries. If the VM
    /// started with an unlimited (`u64::MAX`) fuel budget, unlimited budget is restored once the
    /// stepped drain completes (or aborts).
    pub fn drain_microtasks_stepped_with_fuel(&mut self, fuel: u64) -> Result<RunOutcome, VmError> {
        match self.state.pad0 {
            TURN_PAUSED_DRAIN_QUEUE | TURN_PAUSED_DRAIN_FRAME => self.resume_with_fuel(fuel),
            TURN_IDLE if !self.is_module_paused_or_active() => {
                self.clear_overdraw_state();
                if fuel == u64::MAX {
                    self.set_fuel_budget(u64::MAX);
                } else if self.state.fuel_remaining_u64 == u64::MAX {
                    self.set_fuel_budget(fuel);
                    self.restore_unlimited_after_drain = true;
                } else {
                    let next = self.state.fuel_remaining_u64.saturating_add(fuel);
                    self.set_fuel_budget(next);
                }
                self.begin_drain_phase(Value::UNDEFINED)
            }
            TURN_PAUSED_MODULE | TURN_IDLE => Err(VmError::Internal(
                "cannot drain microtasks while JS module frame is active or fuel-paused".into(),
            )),
            _ => Err(VmError::Internal("invalid VM turn phase".into())),
        }
    }

    /// Cancel all host-owned state for `turn_id`: rejects every pending [`HostPromise`] tagged
    /// with `turn_id` using `reason`, and unpins all remaining [`HostRoot`]s for `turn_id`.
    /// Returns the total number of host roots cleaned up.
    pub fn cancel_turn(&mut self, turn_id: u32, reason: Value) -> Result<usize, VmError> {
        let mut scope = self.root_scope();
        let h_reason = scope.root(reason);
        let mut count = 0usize;
        let len = scope.vm_ref().roots.host_roots.len();
        for idx in 0..len {
            let (matches, is_promise, val) = {
                let s = &scope.vm_ref().roots.host_roots[idx];
                (s.live && s.turn_id == turn_id, s.is_promise, s.value)
            };
            if !matches {
                continue;
            }
            scope.vm().unpin_host_root_slot(idx);
            count += 1;
            if is_promise
                && val.is_object()
                && let Some(p_ptr) = val.as_ptr()
            {
                let r = scope.get(h_reason);
                settle_promise(scope.vm(), p_ptr, PROMISE_REJECTED, r)
                    .map_err(|_| VmError::OutOfMemory)?;
            }
        }
        Ok(count)
    }

    /// Deterministically detach an `ArrayBuffer` (zeroing its `byteLength`, clearing `data_ptr`,
    /// and releasing any owned external payload so subsequent JS/TypedArray/seam reads safely
    /// observe a 0-length detached buffer).
    pub fn detach_array_buffer(&mut self, ab_val: Value) -> Result<(), VmError> {
        let _ = self.take_detached_array_buffer(ab_val)?;
        Ok(())
    }

    /// Deterministically detach an `ArrayBuffer` and return ownership of its external backing
    /// `Box<[u8]>` with zero copies (`Box::new([])` if already detached or empty).
    ///
    /// @ref LLP 0007#23-framebuffer--ringslab--single-writer-ping-pong-numeric--command-arena — zero-copy detach on publish
    pub fn take_detached_array_buffer(&mut self, ab_val: Value) -> Result<Box<[u8]>, VmError> {
        self.take_detached_array_buffer_with_hint(ab_val, None)
    }

    /// O(1) single-view fast path for `FrameBuffer::publish`: when `ab_val` has `<= 1` attached
    /// `TypedArray` views (`header.aux() <= 1`) and `sole_view_hint` points to that view, detaches
    /// the view in O(1) without scanning old-gen; falls back to full heap scan if JS created any
    /// derived `.subarray` or alias view (`header.aux() > 1`).
    pub fn take_detached_array_buffer_with_hint(
        &mut self,
        ab_val: Value,
        sole_view_hint: Option<Value>,
    ) -> Result<Box<[u8]>, VmError> {
        if self.heap.is_poisoned() {
            return Err(VmError::OutOfMemory);
        }
        let Some(ptr) = ab_val.as_ptr().filter(|_| ab_val.is_object()) else {
            return Err(VmError::Internal(
                "detach_array_buffer requires an ArrayBuffer object".into(),
            ));
        };
        let (is_ab, is_ext, view_count, ext_id) = unsafe {
            let ab = &*(self.heap.ptr_to_raw(ptr) as *const ArrayBufferCell);
            (
                ab.header.kind() == Some(CellKind::ArrayBuffer),
                (ab.header.flags() & FLAG_EXTERNAL) != 0,
                ab.header.aux(),
                ab.ext_id,
            )
        };
        if !is_ab {
            return Err(VmError::Internal(
                "detach_array_buffer requires an ArrayBuffer object".into(),
            ));
        }
        unsafe {
            let ab = self.heap.ptr_to_raw(ptr) as *mut ArrayBufferCell;
            (*ab).header = CellHeader::new(CellKind::ArrayBuffer, 0, 0, 0);
            (*ab).ext_id = 0;
            (*ab).pad = 0;
            (*ab).data_ptr = core::ptr::null_mut();
        }
        let mut fast_detached = view_count == 0;
        if !fast_detached
            && view_count == 1
            && let Some(ta_val) = sole_view_hint
            && ta_val.is_object()
            && let Some(ta_ptr) = ta_val.as_ptr()
            && !ta_ptr.is_null()
        {
            unsafe {
                let raw = self.heap.ptr_to_raw(ta_ptr);
                let hdr = *(raw as *const CellHeader);
                if hdr.kind() == Some(CellKind::TypedArray) {
                    let ta = &mut *(raw as *mut ibex_heap::TypedArrayCell);
                    if ta.buffer == ptr {
                        ta.header = CellHeader::new(CellKind::TypedArray, 0, hdr.aux(), 0);
                        ta.byte_offset = 0;
                        ta.byte_len = 0;
                        ta.data_ptr = core::ptr::null_mut();
                        fast_detached = true;
                    }
                }
            }
        }
        if !fast_detached {
            self.sync_heap_from_state();
            self.heap.detach_typed_arrays_for_buffer(ptr);
        }
        let taken = if is_ext {
            self.heap.take_external(ext_id).unwrap_or_else(|| Box::new([]))
        } else {
            Box::new([])
        };
        Ok(taken)
    }

    /// Convenience method forwarding to [`crate::snapshot::save_snapshot`].
    pub fn save_snapshot(&mut self) -> Result<Vec<u8>, VmError> {
        crate::snapshot::save_snapshot(self)
    }

    /// Total entropy draws performed across both JS `Math.random()` and `Vm::host_random_bytes`.
    ///
    /// @ref LLP 0006.001#2-phase-0-prerequisites-in-ibex3-explicit-exists-vs-to-build — entropy_draws accounting
    #[inline]
    pub fn entropy_draws(&self) -> u64 {
        self.entropy_draws
    }

    /// Reset the per-turn `entropy_draws` counter (e.g. between turns).
    #[inline]
    pub fn reset_entropy_draws(&mut self) {
        self.entropy_draws = 0;
    }

    #[inline]
    fn xorshift_next_u64(&mut self) -> u64 {
        let mut x = self.rng_state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.rng_state = x;
        x
    }

    /// Draw one `u64` from `HostEnv::rng` (or default deterministic xorshift64) and increment `entropy_draws`.
    pub fn host_random_u64(&mut self) -> u64 {
        self.entropy_draws = self.entropy_draws.saturating_add(1);
        if let Some(ref rng) = self.host_env.rng {
            rng.rng_next_u64()
        } else {
            self.xorshift_next_u64()
        }
    }

    /// Draw one uniform `[0, 1)` `f64` for `Math.random()`, incrementing `entropy_draws`.
    pub fn host_random_f64(&mut self) -> f64 {
        let x = self.host_random_u64();
        ((x >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
    }

    /// Fill `dest` with random bytes from `HostEnv::rng` (or default deterministic xorshift64),
    /// incrementing `entropy_draws` by 1.
    pub fn host_random_bytes(&mut self, dest: &mut [u8]) {
        self.entropy_draws = self.entropy_draws.saturating_add(1);
        if let Some(ref rng) = self.host_env.rng {
            rng.rng_fill_bytes(dest);
            return;
        }
        let mut i = 0;
        while i < dest.len() {
            let word = self.xorshift_next_u64().to_le_bytes();
            let take = (dest.len() - i).min(8);
            dest[i..i + take].copy_from_slice(&word[..take]);
            i += take;
        }
    }

    /// Unified native builtin dispatch routing `Math.random`, `console.*` / `print`, and
    /// `CapTable`-backed `HostCap`s while enforcing wall-clock deadlines and `AtomTable` caps.
    pub(crate) fn dispatch_native(
        &mut self,
        bid: crate::builtins::BuiltinId,
        cell_aux: u16,
        name_str: ibex_value::HeapPtr32,
        this_val: Value,
        args: &[Value],
        bound_cap: u32,
    ) -> Result<Value, Value> {
        if self.check_deadline() {
            self.mark_budget_exceeded();
            return Err(Value::UNDEFINED);
        }
        let res = match bid {
            crate::builtins::BuiltinId::MathRandom => Ok(Value::from_f64(self.host_random_f64())),
            crate::builtins::BuiltinId::Print => {
                let mut parts = Vec::with_capacity(args.len());
                for &a in args {
                    parts.push(self.format_value(a));
                }
                let line = parts.join(" ");
                let level = ConsoleLevel::from_bound_cap(bound_cap);
                if let Some(console) = self.host_env.console.clone() {
                    console.emit(level, &line);
                } else if let Some(mut sink) = self.print_sink.take() {
                    sink(&line);
                    self.print_sink = Some(sink);
                } else {
                    println!("{line}");
                }
                Ok(Value::UNDEFINED)
            }
            crate::builtins::BuiltinId::InvokeHostCap if cell_aux != 0 => {
                if self.profiler.is_none() {
                    self.invoke_host_cap(bound_cap, cell_aux, args)
                } else {
                    let callee = crate::inspect_hooks::NativeCallee {
                        builtin_id: bid,
                        bound_cap,
                        name_str,
                    };
                    if let Some(mut sink) = self.profiler.take() {
                        let now = std::time::Instant::now();
                        let fuel = self.live_fuel_spent();
                        sink.on_native_enter(self, callee, now, fuel);
                        self.profiler = Some(sink);
                    }
                    let out = self.invoke_host_cap(bound_cap, cell_aux, args);
                    if let Some(mut sink) = self.profiler.take() {
                        let now = std::time::Instant::now();
                        let fuel = self.live_fuel_spent();
                        sink.on_native_exit(self, callee, now, fuel);
                        self.profiler = Some(sink);
                    }
                    out
                }
            }
            _ => crate::inspect_hooks::call_native_profiled(
                self, bid, name_str, this_val, args, bound_cap,
            ),
        };
        if self.heap.is_poisoned() || self.roots.atoms.is_oom() || self.sync_atom_aux_bytes().is_err() {
            self.state.status = crate::abi::DISPATCH_OOM;
            return Err(Value::UNDEFINED);
        }
        if self.check_deadline() {
            self.mark_budget_exceeded();
            return Err(Value::UNDEFINED);
        }
        res
    }
}
