//! Deterministic virtual-time `TurnDriver`, unified async `HostPromise` driver,
//! turn-owned [`CancelToken`], `Condvar`-backed [`AsyncToolHost`], and stepped
//! `InterruptHandle::Pause` loop (`LLP 0014.002`, `LLP 0016.002`, `LLP 0016.005`).
//!
//! @ref LLP 0014.002#23-deterministic-virtual-time-turn-driver-cratesibex-agentsrcdriverrs — virtual-time TurnDriver
//! @ref LLP 0016.002#21-unified-async-turn-driver--unambiguous-timertool-rule-cratesibex-agentsrcdriverrs-srcsessionrs — unified async driver & timer/tool race
//! @ref LLP 0016.005#22-live-approval-gates--stepped-interrupthandlepause-cratesibex-agentsrcapprovalrs-srcdriverrs — stepped Pause/Resume handling

use crate::approval::ApprovalRequest;
use crate::artifacts::ArtifactHandleRecord;
use crate::json::JsonValue;
use crate::replay::{ReplayEvent, ReplayJournal, ReplayPayload};
use crate::tools::EffectClass;
use ibex_heap::{CellHeader, CellKind, PromiseCell};
use ibex_seam::handle::OpaqueHandleId;
use ibex_seam::{TypedSlab, TypedSlabSchema};
use ibex_value::Value;
use ibex_vm::promise::{PROMISE_FULFILLED, PROMISE_PENDING, PROMISE_REJECTED};
use ibex_vm::inspect_hooks::{RawFrame, ResolvedFrame};
use ibex_vm::{
    HostClock, HostPromise, HostRoot, InterruptHandle, InterruptKind, PauseReason, RunOutcome, Vm,
    VmError, alloc_external_native_fn, register_named_external_native,
};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

pub const MAX_VIRTUAL_TIMERS: usize = 256;
pub const DEFAULT_MAX_VIRTUAL_ADVANCE_MS: i64 = 3_600_000;
pub const DEFAULT_MAX_IN_FLIGHT: usize = 32;
pub const DEFAULT_MAX_QUEUED_CALLS: usize = 1024;
pub const DEFAULT_MAX_QUEUED_BYTES: usize = 8 * 1024 * 1024;
pub const AGENT_TIMER_NATIVE_NAME: &str = "ibex_agent_timers";

const OP_SET_TIMEOUT: u16 = 0;
const OP_CLEAR_TIMEOUT: u16 = 1;
const OP_SET_INTERVAL: u16 = 2;
const OP_CLEAR_INTERVAL: u16 = 3;

static NEXT_GLOBAL_CALL_ID: AtomicU64 = AtomicU64::new(1);

pub fn alloc_global_call_id() -> u64 {
    NEXT_GLOBAL_CALL_ID.fetch_add(1, Ordering::Relaxed)
}

/// Cooperative cancellation token attached to every in-flight async tool call.
#[derive(Clone, Debug, Default)]
pub struct CancelToken {
    cancelled: Arc<AtomicBool>,
}

impl CancelToken {
    pub fn new() -> Self {
        Self {
            cancelled: Arc::new(AtomicBool::new(false)),
        }
    }

    pub fn cancel(&self) {
        self.cancelled.store(true, Ordering::Release);
    }

    pub fn is_cancelled(&self) -> bool {
        self.cancelled.load(Ordering::Acquire)
    }
}

/// Owned tool return payload transported from an async host back to the VM thread.
pub enum AsyncReturnPayload {
    Json(JsonValue),
    Bytes(Vec<u8>),
    Artifact(OpaqueHandleId),
    /// Newly created host artifact bytes to insert into the session's `ArtifactStore` on VM thread.
    NewArtifact(ArtifactHandleRecord),
    Slab {
        slab: TypedSlab,
        schema: Arc<TypedSlabSchema>,
    },
    /// Replay-only lossless payload (including `ReplayValue` primitives `-0`/`NaN`/`BigInt`).
    Replay(ReplayPayload),
}

/// Owned async tool dispatch request queued by the driver and submitted to [`AsyncToolHost`].
#[derive(Clone, Debug)]
pub struct AsyncCallRequest {
    pub call_id: u64,
    pub call_seq: u64,
    pub turn_epoch: u64,
    pub idempotency_key: String,
    pub run_generation: u64,
    pub tool_name: String,
    pub effect_class: EffectClass,
    pub args: JsonValue,
    pub requested_args_sha256: String,
    pub effective_args_sha256: String,
    pub artifacts: Vec<(String, ArtifactHandleRecord)>,
    pub artifact_handle_ids: Vec<(String, OpaqueHandleId)>,
    pub input_artifact_taint: u64,
    pub cancel_token: CancelToken,
}

/// Settlement delivered from [`AsyncToolHost`] back to the VM thread.
pub struct AsyncCallReply {
    pub call_id: u64,
    pub run_generation: u64,
    pub outcome: Result<AsyncReturnPayload, AsyncCallError>,
    pub taint_bits: u64,
}

#[derive(Clone, Debug)]
pub struct AsyncCallError {
    pub message: String,
    pub cap_denied_reason: Option<String>,
}

/// Wait outcome returned by [`AsyncToolHost::recv_next`].
pub enum AsyncWaitStatus {
    Reply(AsyncCallReply),
    Timeout,
    Interrupted,
    Paused,
    Closed,
}

/// Embedder-pluggable async tool dispatcher used by BOTH Rust [`crate::AgentSession`] and
/// `ibex3-agent` (`LLP 0016.002 §2.1`).
pub trait AsyncToolHost: Send {
    fn submit(&mut self, req: AsyncCallRequest) -> Result<(), String>;
    fn recv_next(
        &mut self,
        wait_until: Option<Instant>,
        interrupt: Option<&InterruptHandle>,
    ) -> AsyncWaitStatus;
    fn cancel(&mut self, call_id: u64, reason: &str);
    /// Optional interactive approval prompt override (defaults to synchronous `ApprovalResolver`
    /// when `None` is returned).
    fn request_approval(
        &mut self,
        _req: &ApprovalRequest,
        _timeout: Duration,
        _interrupt: Option<&InterruptHandle>,
    ) -> Option<crate::approval::ApprovalDecision> {
        None
    }
}

/// Action returned by a [`PauseHandler`] when `InterruptHandle::Pause` triggers mid-turn.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum PauseAction {
    Resume,
    Abort,
}

/// Callback notified whenever `InterruptHandle::Pause` parks execution at a safepoint.
pub trait PauseHandler {
    fn on_pause(
        &mut self,
        frames: Vec<ResolvedFrame>,
        fuel_spent: u64,
        waiting_on_host: bool,
    ) -> PauseAction;
}

type CancelCallback = Box<dyn Fn(u64, &str) + Send + Sync>;

/// `Condvar`-backed in-process [`AsyncToolHost`] requiring zero extra OS file descriptors
/// (safe under `RLIMIT_NOFILE=0`!).
pub struct ChannelAsyncHost {
    submit_fn: Box<dyn Fn(AsyncCallRequest, AsyncReplySender) + Send + Sync>,
    cancel_fn: Option<CancelCallback>,
    shared: Arc<(Mutex<ChannelQueue>, Condvar)>,
}

#[derive(Default)]
struct ChannelQueue {
    replies: VecDeque<AsyncCallReply>,
    closed: bool,
}

/// Cloneable sender handle used by background async tool tasks to deliver [`AsyncCallReply`]s.
#[derive(Clone)]
pub struct AsyncReplySender {
    shared: Arc<(Mutex<ChannelQueue>, Condvar)>,
}

impl AsyncReplySender {
    pub fn send(&self, reply: AsyncCallReply) {
        let (lock, cv) = &*self.shared;
        let mut q = lock.lock().unwrap();
        q.replies.push_back(reply);
        cv.notify_all();
    }

    pub fn wake(&self) {
        let (_lock, cv) = &*self.shared;
        cv.notify_all();
    }
}

impl ChannelAsyncHost {
    pub fn new<F>(submit_fn: F) -> Self
    where
        F: Fn(AsyncCallRequest, AsyncReplySender) + Send + Sync + 'static,
    {
        Self {
            submit_fn: Box::new(submit_fn),
            cancel_fn: None,
            shared: Arc::new((Mutex::new(ChannelQueue::default()), Condvar::new())),
        }
    }

    pub fn with_cancel<C>(mut self, cancel_fn: C) -> Self
    where
        C: Fn(u64, &str) + Send + Sync + 'static,
    {
        self.cancel_fn = Some(Box::new(cancel_fn));
        self
    }

    pub fn reply_sender(&self) -> AsyncReplySender {
        AsyncReplySender {
            shared: Arc::clone(&self.shared),
        }
    }
}

impl AsyncToolHost for ChannelAsyncHost {
    fn submit(&mut self, req: AsyncCallRequest) -> Result<(), String> {
        let sender = self.reply_sender();
        (self.submit_fn)(req, sender);
        Ok(())
    }

    fn recv_next(
        &mut self,
        wait_until: Option<Instant>,
        interrupt: Option<&InterruptHandle>,
    ) -> AsyncWaitStatus {
        let (lock, cv) = &*self.shared;
        let mut q = lock.lock().unwrap();
        loop {
            if let Some(reply) = q.replies.pop_front() {
                return AsyncWaitStatus::Reply(reply);
            }
            if let Some(ih) = interrupt {
                match ih.state() {
                    InterruptKind::Abort => return AsyncWaitStatus::Interrupted,
                    InterruptKind::Pause => return AsyncWaitStatus::Paused,
                    InterruptKind::None => {}
                }
            }
            if q.closed {
                return AsyncWaitStatus::Closed;
            }
            let poll_cap = Duration::from_millis(5);
            let wait_dur = match wait_until {
                Some(dl) => {
                    let now = Instant::now();
                    if now >= dl {
                        return AsyncWaitStatus::Timeout;
                    }
                    (dl - now).min(poll_cap)
                }
                None => poll_cap,
            };
            let (guard, _) = cv.wait_timeout(q, wait_dur).unwrap();
            q = guard;
        }
    }

    fn cancel(&mut self, call_id: u64, reason: &str) {
        if let Some(ref f) = self.cancel_fn {
            f(call_id, reason);
        }
    }
}

/// Queued/in-flight async call tracked strictly on the VM owner thread.
pub struct TrackedAsyncCall {
    pub req: AsyncCallRequest,
    pub host_promise: HostPromise,
    pub requires_approval: bool,
    pub output_schema: Option<JsonValue>,
    pub meta_taints: u64,
    pub allows_declassify: bool,
}

#[derive(Debug)]
struct VirtualTimer {
    id: u32,
    due_ms: i64,
    interval_ms: Option<i64>,
    callback: HostRoot,
    args: Vec<HostRoot>,
}

/// Per-session deterministic virtual clock and bounded timer queue.
pub struct TurnDriver {
    clock_ms: Arc<AtomicI64>,
    initial_ms: i64,
    max_advance_ms: i64,
    next_timer_id: u32,
    timers: Vec<VirtualTimer>,
    replay_journal: Option<Arc<Mutex<ReplayJournal>>>,
}

impl TurnDriver {
    pub fn new(initial_ms: i64, max_advance_ms: i64) -> Self {
        Self {
            clock_ms: Arc::new(AtomicI64::new(initial_ms)),
            initial_ms,
            max_advance_ms: max_advance_ms.max(0),
            next_timer_id: 1,
            timers: Vec::new(),
            replay_journal: None,
        }
    }

    pub fn host_clock(&self) -> HostClock {
        let clk = Arc::clone(&self.clock_ms);
        HostClock::Callback(Arc::new(move || clk.load(Ordering::Relaxed)))
    }

    pub fn now_ms(&self) -> i64 {
        self.clock_ms.load(Ordering::Relaxed)
    }

    pub fn set_now_ms(&mut self, ms: i64) {
        self.clock_ms.store(ms, Ordering::Relaxed);
        self.initial_ms = ms;
    }

    pub fn advance_clock_to(&mut self, ms: i64) {
        if ms > self.now_ms() {
            self.clock_ms.store(ms, Ordering::Relaxed);
        }
    }

    pub fn state_snapshot(&self) -> (i64, i64, u32) {
        (self.now_ms(), self.initial_ms, self.next_timer_id)
    }

    pub fn restore_state(&mut self, now_ms: i64, initial_ms: i64, next_timer_id: u32) {
        self.clock_ms.store(now_ms, Ordering::Relaxed);
        self.initial_ms = initial_ms;
        self.next_timer_id = next_timer_id.max(1);
    }

    pub fn set_replay_journal(&mut self, journal: Option<Arc<Mutex<ReplayJournal>>>) {
        self.replay_journal = journal;
    }

    pub fn has_pending_timers(&self) -> bool {
        !self.timers.is_empty()
    }

    pub fn max_advance_ms(&self) -> i64 {
        self.max_advance_ms
    }

    pub fn next_timer_due_ms(&self) -> Option<(u32, i64)> {
        self.timers
            .iter()
            .min_by_key(|t| (t.due_ms, t.id))
            .map(|t| (t.id, t.due_ms))
    }

    pub fn clear_timers(&mut self, vm: &mut Vm) {
        for t in self.timers.drain(..) {
            vm.unpin_host_root(t.callback);
            for a in t.args {
                vm.unpin_host_root(a);
            }
        }
        self.next_timer_id = 1;
    }

    pub fn install_globals(vm: &mut Vm) -> Result<(), VmError> {
        let mod_id =
            register_named_external_native(vm, AGENT_TIMER_NATIVE_NAME, timer_native_dispatch);
        for &(name, op) in &[
            ("setTimeout", OP_SET_TIMEOUT),
            ("clearTimeout", OP_CLEAR_TIMEOUT),
            ("setInterval", OP_SET_INTERVAL),
            ("clearInterval", OP_CLEAR_INTERVAL),
        ] {
            let ptr =
                alloc_external_native_fn(vm, name, mod_id, op).map_err(|_| VmError::OutOfMemory)?;
            vm.set_global(name, Value::from_object(ptr))?;
        }
        Ok(())
    }

    pub fn external_native_entry() -> (&'static str, ibex_vm::ExternalNativeFn) {
        (AGENT_TIMER_NATIVE_NAME, timer_native_dispatch)
    }

    /// Fire either the specific `target_timer_id` (during causal offline replay) or the earliest
    /// due timer (`(due_ms, id)`), charging 1 fuel unit first and recording `TimerFire`.
    pub fn fire_one_timer_stepped(
        &mut self,
        vm: &mut Vm,
        max_clock: i64,
        target_timer_id: Option<(u32, i64)>,
        interrupt: Option<&InterruptHandle>,
        pause_handler: &mut Option<&mut dyn PauseHandler>,
    ) -> Result<bool, VmError> {
        let best_idx = if let Some((want_id, fired_ms)) = target_timer_id {
            if fired_ms > max_clock || fired_ms < self.now_ms() {
                return Ok(false);
            }
            match self.timers.iter().position(|t| t.id == want_id) {
                Some(idx) => idx,
                None => return Ok(false),
            }
        } else {
            let Some(idx) = self
                .timers
                .iter()
                .enumerate()
                .min_by_key(|(_, t)| (t.due_ms, t.id))
                .map(|(idx, _)| idx)
            else {
                return Ok(false);
            };
            if self.timers[idx].due_ms > max_clock {
                return Ok(false);
            }
            idx
        };

        vm.charge_fuel(1)?;

        let timer_id = self.timers[best_idx].id;
        let due_ms = target_timer_id
            .map(|(_, fired_ms)| fired_ms)
            .unwrap_or(self.timers[best_idx].due_ms);
        if due_ms > self.now_ms() {
            self.clock_ms.store(due_ms, Ordering::Relaxed);
        }
        let fired_at = self.now_ms();
        if let Some(ref journal) = self.replay_journal {
            let mut j = journal.lock().unwrap();
            let (seq, at_tick) = j.alloc_seq();
            j.push(ReplayEvent::TimerFire {
                seq,
                at_tick,
                timer_id,
                fired_at_ms: fired_at,
            });
        }

        let (cb_val, call_args, removed_roots) =
            if let Some(interval) = self.timers[best_idx].interval_ms {
                if let Some(next_due) = fired_at.checked_add(interval)
                    && next_due <= max_clock
                {
                    self.timers[best_idx].due_ms = next_due;
                    let cb_val = vm
                        .read_host_root(&self.timers[best_idx].callback)
                        .unwrap_or(Value::UNDEFINED);
                    let call_args: Vec<Value> = self.timers[best_idx]
                        .args
                        .iter()
                        .map(|r| vm.read_host_root(r).unwrap_or(Value::UNDEFINED))
                        .collect();
                    (cb_val, call_args, None)
                } else {
                    let t = self.timers.remove(best_idx);
                    let cb_val = vm.read_host_root(&t.callback).unwrap_or(Value::UNDEFINED);
                    let call_args: Vec<Value> = t
                        .args
                        .iter()
                        .map(|r| vm.read_host_root(r).unwrap_or(Value::UNDEFINED))
                        .collect();
                    (cb_val, call_args, Some((t.callback, t.args)))
                }
            } else {
                let t = self.timers.remove(best_idx);
                let cb_val = vm.read_host_root(&t.callback).unwrap_or(Value::UNDEFINED);
                let call_args: Vec<Value> = t
                    .args
                    .iter()
                    .map(|r| vm.read_host_root(r).unwrap_or(Value::UNDEFINED))
                    .collect();
                (cb_val, call_args, Some((t.callback, t.args)))
            };

        let call_res = with_active_driver_scope(vm, self, |vm| {
            run_stepped_with_pause(
                vm,
                interrupt,
                pause_handler,
                |vm| vm.call_value_stepped(cb_val, Value::UNDEFINED, &call_args),
            )
        });
        if let Some((cb_root, arg_roots)) = removed_roots {
            vm.unpin_host_root(cb_root);
            for r in arg_roots {
                vm.unpin_host_root(r);
            }
        }
        call_res?;
        Ok(true)
    }
}

/// Execute any stepped VM operation (`run_module_stepped`, `call_value_stepped`,
/// `drain_microtasks_stepped_with_fuel`), transparently handling `InterruptHandle::Pause`
/// safepoints via `pause_handler` without destroying the live call stack!
///
/// @ref LLP 0016.005#22-live-approval-gates--stepped-interrupthandlepause-cratesibex-agentsrcapprovalrs-srcdriverrs — stepped Pause/Resume loop
pub fn run_stepped_with_pause<F>(
    vm: &mut Vm,
    interrupt: Option<&InterruptHandle>,
    pause_handler: &mut Option<&mut dyn PauseHandler>,
    first_step: F,
) -> Result<Value, VmError>
where
    F: FnOnce(&mut Vm) -> Result<RunOutcome, VmError>,
{
    let mut outcome = first_step(vm)?;
    loop {
        match outcome {
            RunOutcome::Completed(v) => return Ok(v),
            RunOutcome::OutOfFuel => {
                if vm.last_pause_reason() == Some(PauseReason::Interrupt)
                    && let Some(ih) = interrupt
                    && ih.state() != InterruptKind::Abort
                    && let Some(handler) = pause_handler.as_deref_mut()
                {
                    let mut raw: Vec<RawFrame> = Vec::new();
                    vm.capture_raw_stack(&mut raw);
                    let frames: Vec<ResolvedFrame> =
                        raw.into_iter().map(|r| vm.resolve_frame(r)).collect();
                    let pause_started = Instant::now();
                    let action = handler.on_pause(frames, vm.fuel_spent(), false);
                    // Extend wall-clock deadline by time spent paused so human inspection never
                    // spuriously kills the turn!
                    if let Some(dl) = vm.deadline() {
                        vm.set_deadline(Some(dl + pause_started.elapsed()));
                    }
                    match action {
                        PauseAction::Resume => {
                            if !ih.clear_if_paused() {
                                vm.abandon_paused_turn(Some(ibex_vm::StopReason::Interrupted));
                                return Err(VmError::BudgetExceeded);
                            }
                            outcome = vm.resume_with_fuel(0)?;
                            continue;
                        }
                        PauseAction::Abort => {
                            ih.request_abort();
                            vm.abandon_paused_turn(Some(ibex_vm::StopReason::Interrupted));
                            return Err(VmError::BudgetExceeded);
                        }
                    }
                }
                // Non-pause OutOfFuel / DeadlineExceeded / Abort: tear down paused frame cleanly
                // while preserving the exact StopReason and live JS call stack!
                let reason = if interrupt.is_some_and(|ih| ih.state() == InterruptKind::Abort)
                    || vm.last_pause_reason() == Some(PauseReason::Interrupt)
                {
                    ibex_vm::StopReason::Interrupted
                } else if vm.deadline().is_some_and(|dl| Instant::now() >= dl) {
                    ibex_vm::StopReason::DeadlineExceeded
                } else {
                    ibex_vm::StopReason::OutOfFuel
                };
                vm.abandon_paused_turn(Some(reason));
                return Err(VmError::BudgetExceeded);
            }
        }
    }
}

/// Drain microtasks cleanly via stepped APIs so `InterruptHandle::Pause` works inside Promise `.then()`.
pub fn drain_microtasks_with_pause(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    interrupt: Option<&InterruptHandle>,
    pause_handler: &mut Option<&mut dyn PauseHandler>,
) -> Result<(), VmError> {
    with_active_driver_scope(vm, driver, |vm| {
        let mut outcome = vm.drain_microtasks_stepped_with_fuel(0)?;
        loop {
            match outcome {
                RunOutcome::Completed(_) => return Ok(()),
                RunOutcome::OutOfFuel => {
                    if vm.last_pause_reason() == Some(PauseReason::Interrupt)
                        && let Some(ih) = interrupt
                        && ih.state() != InterruptKind::Abort
                        && let Some(handler) = pause_handler.as_deref_mut()
                    {
                        let mut raw: Vec<RawFrame> = Vec::new();
                        vm.capture_raw_stack(&mut raw);
                        let frames: Vec<ResolvedFrame> =
                            raw.into_iter().map(|r| vm.resolve_frame(r)).collect();
                        let pause_started = Instant::now();
                        let action = handler.on_pause(frames, vm.fuel_spent(), false);
                        if let Some(dl) = vm.deadline() {
                            vm.set_deadline(Some(dl + pause_started.elapsed()));
                        }
                        match action {
                            PauseAction::Resume => {
                                if !ih.clear_if_paused() {
                                    vm.abandon_paused_turn(Some(ibex_vm::StopReason::Interrupted));
                                    return Err(VmError::BudgetExceeded);
                                }
                                outcome = vm.resume_with_fuel(0)?;
                                continue;
                            }
                            PauseAction::Abort => {
                                ih.request_abort();
                                vm.abandon_paused_turn(Some(ibex_vm::StopReason::Interrupted));
                                return Err(VmError::BudgetExceeded);
                            }
                        }
                    }
                    let reason = if interrupt.is_some_and(|ih| ih.state() == InterruptKind::Abort)
                        || vm.last_pause_reason() == Some(PauseReason::Interrupt)
                    {
                        ibex_vm::StopReason::Interrupted
                    } else if vm.deadline().is_some_and(|dl| Instant::now() >= dl) {
                        ibex_vm::StopReason::DeadlineExceeded
                    } else {
                        ibex_vm::StopReason::OutOfFuel
                    };
                    vm.abandon_paused_turn(Some(reason));
                    return Err(VmError::BudgetExceeded);
                }
            }
        }
    })
}

#[derive(Copy, Clone)]
struct ActiveDriverEntry {
    vm: *const Vm,
    driver: *mut TurnDriver,
}

thread_local! {
    static ACTIVE_DRIVER: RefCell<Option<ActiveDriverEntry>> = const { RefCell::new(None) };
}

struct ActiveDriverResetGuard {
    prev: Option<ActiveDriverEntry>,
}

impl Drop for ActiveDriverResetGuard {
    fn drop(&mut self) {
        ACTIVE_DRIVER.with(|slot| slot.replace(self.prev));
    }
}

pub fn with_active_driver_scope<R>(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    f: impl FnOnce(&mut Vm) -> R,
) -> R {
    let entry = ActiveDriverEntry {
        vm: vm as *const Vm,
        driver: driver as *mut TurnDriver,
    };
    let prev = ACTIVE_DRIVER.with(|slot| slot.replace(Some(entry)));
    let _reset = ActiveDriverResetGuard { prev };
    f(vm)
}

fn with_active_driver<R>(vm: &mut Vm, f: impl FnOnce(&mut Vm, &mut TurnDriver) -> R) -> Option<R> {
    let vm_ptr = vm as *const Vm;
    ACTIVE_DRIVER.with(|slot| {
        let entry = (*slot.borrow())?;
        if entry.vm != vm_ptr {
            return None;
        }
        Some(f(vm, unsafe { &mut *entry.driver }))
    })
}

fn timer_native_dispatch(
    vm: &mut Vm,
    _this: Value,
    args: &[Value],
    op_id: u16,
) -> Result<Value, Value> {
    match op_id {
        OP_SET_TIMEOUT => native_set_timer(vm, args, false),
        OP_SET_INTERVAL => native_set_timer(vm, args, true),
        OP_CLEAR_TIMEOUT | OP_CLEAR_INTERVAL => native_clear_timer(vm, args),
        _ => Err(vm.make_type_error("unknown agent timer op")),
    }
}

const MAX_TIMER_ARGS: usize = 32;

fn native_set_timer(vm: &mut Vm, args: &[Value], repeat: bool) -> Result<Value, Value> {
    let cb = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !ibex_vm::proxy::is_callable(vm, cb) {
        return Err(vm.make_type_error("timer callback must be a function"));
    }
    let delay_ms = args
        .get(1)
        .and_then(|v| v.as_f64())
        .filter(|n| n.is_finite() && *n > 0.0)
        .map(|n| n.trunc().min((i64::MAX / 2) as f64) as i64)
        .unwrap_or(0);

    let extra_args = if args.len() > 2 { &args[2..] } else { &[] };
    if extra_args.len() > MAX_TIMER_ARGS {
        return Err(vm.make_range_error("maximum virtual timer arguments exceeded (32)"));
    }
    if vm.charge_runtime_fuel((extra_args.len() as u64) + 1).is_err() {
        return Err(Value::UNDEFINED);
    }
    let res = with_active_driver(vm, |vm, driver| {
        if driver.timers.len() >= MAX_VIRTUAL_TIMERS {
            return Err("maximum concurrent virtual timers exceeded (256)");
        }
        let id = driver.next_timer_id;
        driver.next_timer_id = driver.next_timer_id.wrapping_add(1).max(1);
        let due_ms = driver.now_ms().saturating_add(delay_ms);
        let cb_root = vm.pin_host_root(cb, 0);
        let arg_roots: Vec<HostRoot> = extra_args
            .iter()
            .map(|&a| vm.pin_host_root(a, 0))
            .collect();
        driver.timers.push(VirtualTimer {
            id,
            due_ms,
            interval_ms: repeat.then_some(delay_ms.max(1)),
            callback: cb_root,
            args: arg_roots,
        });
        Ok(id)
    });

    match res {
        Some(Ok(id)) => Ok(Value::from_f64(id as f64)),
        Some(Err(msg)) => Err(vm.make_range_error(msg)),
        None => Err(vm.make_type_error("virtual timer driver is not active")),
    }
}

fn native_clear_timer(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let id = args
        .first()
        .and_then(|v| v.as_f64())
        .filter(|n| n.is_finite() && *n >= 1.0)
        .map(|n| n as u32)
        .unwrap_or(0);
    if id == 0 {
        return Ok(Value::UNDEFINED);
    }
    let _ = with_active_driver(vm, |vm, driver| {
        if let Some(pos) = driver.timers.iter().position(|t| t.id == id) {
            let t = driver.timers.remove(pos);
            vm.unpin_host_root(t.callback);
            for a in t.args {
                vm.unpin_host_root(a);
            }
        }
    });
    Ok(Value::UNDEFINED)
}

#[derive(Debug)]
pub enum PromisePoll {
    Pending,
    Fulfilled(Value),
    Rejected(Value),
    NotAPromise(Value),
}

pub fn poll_promise(vm: &Vm, val: Value) -> PromisePoll {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return PromisePoll::NotAPromise(val);
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Promise) {
        return PromisePoll::NotAPromise(val);
    }
    let pr = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const PromiseCell) };
    match pr.header.aux() {
        PROMISE_PENDING => PromisePoll::Pending,
        PROMISE_FULFILLED => PromisePoll::Fulfilled(vm.unpack_small_value(pr.result)),
        PROMISE_REJECTED => PromisePoll::Rejected(vm.unpack_small_value(pr.result)),
        _ => PromisePoll::Pending,
    }
}

/// Drive microtasks and virtual timers deterministically (used when no async host tools are pending).
pub fn drive_timers_and_microtasks(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    watched_promise: Option<&HostRoot>,
    interrupt: Option<&InterruptHandle>,
    pause_handler: &mut Option<&mut dyn PauseHandler>,
) -> Result<(), VmError> {
    let max_clock = driver.now_ms().saturating_add(driver.max_advance_ms);
    loop {
        drain_microtasks_with_pause(vm, driver, interrupt, pause_handler)?;
        if let Some(root) = watched_promise
            && let Some(val) = vm.read_host_root(root)
            && !matches!(poll_promise(vm, val), PromisePoll::Pending)
        {
            return Ok(());
        }
        if !driver.fire_one_timer_stepped(vm, max_clock, None, interrupt, pause_handler)? {
            return Ok(());
        }
    }
}
