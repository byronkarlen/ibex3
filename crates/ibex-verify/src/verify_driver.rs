//! Deterministic virtual-time `TurnDriver` (`setTimeout`, `clearTimeout`, `setInterval`,
//! `clearInterval`) AND unified late-completion `PendingHostPromise` settlement queue coupled
//! directly to `HostClock::Callback` (`LLP 0014.002 §2.3`, `LLP 0018.000 §2.1`).
//!
//! Zero real wall-clock sleeps: timers and async host promises advance a bounded deterministic
//! virtual clock and settle strictly at idle microtask boundaries (`host.rs:890-894`),
//! recording `ClockRead`, `TimerFire`, and `PromiseSettle { seq, settled_at_ms, fulfilled, value }`
//! in one place for both `HostModel` tools and the `ibex3-agent` worker RPC loop.
//!
//! @ref LLP 0014.002#23-deterministic-virtual-time-turn-driver-cratesibex-agentsrcdriverrs — deterministic virtual-time TurnDriver
//! @ref LLP 0018.000#21-library-level-async-host-promise-scheduling--recording-cratesibex-agent — unified late-completion PendingHostPromise queue, SchedulePolicy & ClockRead/PromiseSettle recording

use ibex_agent::{JsonValue, ReplayValue, validate_json_schema};
use crate::verify_replay::{PseudonymRedactor, ReplayEvent};
use crate::verify_tools::RedactorFn;
use ibex_heap::{CellHeader, CellKind, PromiseCell};
use ibex_value::Value;
use ibex_vm::promise::{PROMISE_FULFILLED, PROMISE_PENDING, PROMISE_REJECTED};
use ibex_vm::{
    HostClock, HostPromise, HostRoot, Vm, VmError, alloc_external_native_fn,
    register_named_external_native,
};
use std::cell::RefCell;
use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};
use std::sync::{Arc, Mutex};

pub const MAX_VIRTUAL_TIMERS: usize = 256;
pub const MAX_PENDING_HOST_PROMISES: usize = 256;
pub const DEFAULT_MAX_VIRTUAL_ADVANCE_MS: i64 = 3_600_000; // 1 hour virtual cap
pub const AGENT_TIMER_NATIVE_NAME: &str = "ibex_verify_timers";
const REDACTED_TAINTED_MARKER: &str = "[REDACTED:TAINTED]";

const OP_SET_TIMEOUT: u16 = 0;
const OP_CLEAR_TIMEOUT: u16 = 1;
const OP_SET_INTERVAL: u16 = 2;
const OP_CLEAR_INTERVAL: u16 = 3;

#[derive(Debug)]
struct VirtualTimer {
    id: u32,
    due_ms: i64,
    interval_ms: Option<i64>,
    callback: HostRoot,
    args: Vec<HostRoot>,
}

/// Metadata attached to a registered pending host promise for replay recording and validation.
#[derive(Clone, Default)]
pub struct PendingPromiseMeta {
    pub external_id: Option<u64>,
    pub taints: u64,
    pub record_tainted_outputs: bool,
    pub secret_redactor: Option<RedactorFn>,
    pub pseudonym_redactor: Option<PseudonymRedactor>,
    pub output_schema: Option<JsonValue>,
    pub validate_outputs: bool,
    pub lossy_flag: Option<Arc<AtomicBool>>,
    pub pseudonym_flag: Option<Arc<AtomicBool>>,
}

struct PendingHostPromise {
    seq: u64,
    tool: String,
    host_promise: HostPromise,
    /// Virtual timestamp when a simulated/local promise is ready; `None` while awaiting external RPC.
    ready_at_ms: Option<i64>,
    /// Settlement value (`Ok(ReplayValue)` or `Err(error_message)`); `None` while awaiting external RPC.
    outcome: Option<Result<ReplayValue, String>>,
    meta: PendingPromiseMeta,
}

/// Summary passed to [`SchedulePolicy::pick_promise`] describing a ready host promise.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadyPromiseInfo {
    pub seq: u64,
    pub tool: String,
    pub ready_at_ms: i64,
}

/// Pluggable host scheduling policy for [`drive_turn_with_policy`] (default FIFO; overridden by
/// `ibex-verify` host-schedule DST to explore legal completion & tied-timer orderings).
pub trait SchedulePolicy {
    /// Choose which index in `ready` (non-empty) settles next.
    fn pick_promise(&mut self, ready: &[ReadyPromiseInfo]) -> usize {
        let _ = ready;
        0
    }

    /// Choose which index in `tied_timer_ids` (non-empty, all sharing the same `due_ms`) fires next.
    fn pick_tied_timer(&mut self, tied_timer_ids: &[u32]) -> usize {
        let _ = tied_timer_ids;
        0
    }

    /// When `true` (used by host-schedule DST), all currently in-flight promises with available
    /// outcomes are eligible for `pick_promise` regardless of nominal `ready_at_ms` latency.
    fn allow_any_inflight_order(&self) -> bool {
        false
    }

    /// Optional hook checked before settling a promise or firing a timer; returning `true` stops
    /// the driver cleanly (used by `CrashRestartRunner` for idle-boundary crash cuts).
    fn should_stop(&mut self) -> bool {
        false
    }
}

/// Default deterministic FIFO / lowest-id policy.
#[derive(Copy, Clone, Debug, Default)]
pub struct FifoSchedulePolicy;
impl SchedulePolicy for FifoSchedulePolicy {}

/// Status returned by [`drive_turn_with_policy`].
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum DriveStatus {
    /// Watched promise settled, or no timers and no pending host promises remain.
    Done,
    /// Only external late-completing promises remain pending (caller should feed `complete_promise*`).
    WaitingExternal,
    /// Stopped early by `SchedulePolicy::should_stop()`.
    StoppedByPolicy,
}

/// One step on a unified offline replay timeline (`TimerFire` or `PromiseSettle`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayTimelineEvent {
    TimerFire {
        timer_id: u32,
        fired_at_ms: i64,
    },
    PromiseSettle {
        seq: u64,
        settled_at_ms: i64,
        fulfilled: bool,
        value: ReplayValue,
    },
}

/// Shared recorded `ClockRead` queue fed to [`TurnDriver::host_clock`] during offline replay.
#[derive(Default)]
pub struct ReplayClockQueue {
    pub reads: VecDeque<i64>,
    pub underflow: bool,
}

type SharedReplaySink = Arc<Mutex<Option<Arc<Mutex<Vec<ReplayEvent>>>>>>;
type SharedReplayClock = Arc<Mutex<Option<Arc<Mutex<ReplayClockQueue>>>>>;

/// Per-session deterministic virtual clock, bounded timer queue, and unified host-promise queue.
pub struct TurnDriver {
    clock_ms: Arc<AtomicI64>,
    initial_ms: i64,
    max_advance_ms: i64,
    next_timer_id: u32,
    timers: Vec<VirtualTimer>,
    pending_promises: Vec<PendingHostPromise>,
    replay_events: SharedReplaySink,
    replay_clock: SharedReplayClock,
    replay_timeline: Option<VecDeque<ReplayTimelineEvent>>,
    replay_divergence: Option<String>,
}

impl TurnDriver {
    pub fn new(initial_ms: i64, max_advance_ms: i64) -> Self {
        Self {
            clock_ms: Arc::new(AtomicI64::new(initial_ms)),
            initial_ms,
            max_advance_ms: max_advance_ms.max(0),
            next_timer_id: 1,
            timers: Vec::new(),
            pending_promises: Vec::new(),
            replay_events: Arc::new(Mutex::new(None)),
            replay_clock: Arc::new(Mutex::new(None)),
            replay_timeline: None,
            replay_divergence: None,
        }
    }

    /// Build a [`HostClock::Callback`] backed by this driver's virtual clock, automatically
    /// recording `ReplayEvent::ClockRead { now_ms }` when a replay sink is attached and consuming
    /// recorded timestamps when an offline replay clock queue is attached.
    pub fn host_clock(&self) -> HostClock {
        let clk = Arc::clone(&self.clock_ms);
        let sink_slot = Arc::clone(&self.replay_events);
        let replay_clk_slot = Arc::clone(&self.replay_clock);
        HostClock::Callback(Arc::new(move || {
            let now = if let Some(ref rq) = *replay_clk_slot.lock().unwrap() {
                let mut q = rq.lock().unwrap();
                if let Some(ts) = q.reads.pop_front() {
                    ts
                } else {
                    q.underflow = true;
                    clk.load(Ordering::Relaxed)
                }
            } else {
                clk.load(Ordering::Relaxed)
            };
            if let Some(ref sink) = *sink_slot.lock().unwrap() {
                sink.lock().unwrap().push(ReplayEvent::ClockRead { now_ms: now });
            }
            now
        }))
    }

    pub fn now_ms(&self) -> i64 {
        self.clock_ms.load(Ordering::Relaxed)
    }

    pub fn set_now_ms(&mut self, ms: i64) {
        self.clock_ms.store(ms, Ordering::Relaxed);
        self.initial_ms = ms;
    }

    pub fn state_snapshot(&self) -> (i64, i64, u32) {
        (self.now_ms(), self.initial_ms, self.next_timer_id)
    }

    pub fn restore_state(&mut self, now_ms: i64, initial_ms: i64, next_timer_id: u32) {
        self.clock_ms.store(now_ms, Ordering::Relaxed);
        self.initial_ms = initial_ms;
        self.next_timer_id = next_timer_id.max(1);
    }

    pub fn set_replay_sink(&mut self, sink: Option<Arc<Mutex<Vec<ReplayEvent>>>>) {
        *self.replay_events.lock().unwrap() = sink;
    }

    pub fn set_replay_clock(&mut self, queue: Option<Arc<Mutex<ReplayClockQueue>>>) {
        *self.replay_clock.lock().unwrap() = queue;
    }

    pub fn set_replay_timeline(&mut self, timeline: Option<VecDeque<ReplayTimelineEvent>>) {
        self.replay_timeline = timeline;
        self.replay_divergence = None;
    }

    pub fn take_replay_divergence(&mut self) -> Option<String> {
        self.replay_divergence.take()
    }

    pub fn has_unconsumed_replay_timeline(&self) -> bool {
        self.replay_timeline.as_ref().is_some_and(|q| !q.is_empty())
    }

    pub fn has_pending_timers(&self) -> bool {
        !self.timers.is_empty()
    }

    pub fn pending_timer_count(&self) -> usize {
        self.timers.len()
    }

    pub fn has_pending_promises(&self) -> bool {
        !self.pending_promises.is_empty()
    }

    pub fn pending_promise_count(&self) -> usize {
        self.pending_promises.len()
    }

    pub fn has_waiting_external_promises(&self) -> bool {
        self.pending_promises.iter().any(|p| p.outcome.is_none())
    }

    /// Register a pending host promise owned by this driver.
    pub fn register_pending_promise(
        &mut self,
        seq: u64,
        tool: String,
        host_promise: HostPromise,
        delay_ms: Option<i64>,
        outcome: Option<Result<ReplayValue, String>>,
        meta: PendingPromiseMeta,
    ) -> Result<(), String> {
        if self.pending_promises.len() >= MAX_PENDING_HOST_PROMISES {
            return Err(format!(
                "maximum concurrent pending host promises exceeded ({MAX_PENDING_HOST_PROMISES})"
            ));
        }
        let ready_at_ms = delay_ms.map(|d| self.now_ms().saturating_add(d.max(0)));
        self.pending_promises.push(PendingHostPromise {
            seq,
            tool,
            host_promise,
            ready_at_ms,
            outcome,
            meta,
        });
        Ok(())
    }

    /// Remove and return a pending promise by `seq` (e.g., if sending an external RPC frame failed).
    pub fn cancel_pending_promise(&mut self, vm: &mut Vm, seq: u64) -> bool {
        if let Some(pos) = self.pending_promises.iter().position(|p| p.seq == seq) {
            let p = self.pending_promises.remove(pos);
            vm.unpin_host_root(p.host_promise.into_host_root());
            true
        } else {
            false
        }
    }

    /// Supply a late-arriving external settlement by turn `seq`, marking it ready at `now_ms()`.
    pub fn complete_promise(&mut self, seq: u64, outcome: Result<ReplayValue, String>) -> bool {
        let now = self.now_ms();
        if let Some(p) = self.pending_promises.iter_mut().find(|p| p.seq == seq) {
            p.outcome = Some(outcome);
            p.ready_at_ms = Some(now);
            true
        } else {
            false
        }
    }

    /// Supply a late-arriving external settlement by host-assigned `external_id` (used by
    /// `ibex3-agent` worker RPC where `call_id` increases monotonically across turns).
    pub fn complete_promise_by_external_id(
        &mut self,
        external_id: u64,
        outcome: Result<ReplayValue, String>,
    ) -> bool {
        let now = self.now_ms();
        if let Some(p) = self
            .pending_promises
            .iter_mut()
            .find(|p| p.meta.external_id == Some(external_id))
        {
            p.outcome = Some(outcome);
            p.ready_at_ms = Some(now);
            true
        } else {
            false
        }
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

    pub fn reset_timer_id_if_idle(&mut self) {
        if self.timers.is_empty() {
            self.next_timer_id = 1;
        }
    }

    pub fn clear_pending_promises(&mut self, vm: &mut Vm) {
        for p in self.pending_promises.drain(..) {
            vm.unpin_host_root(p.host_promise.into_host_root());
        }
    }

    pub fn clear_all(&mut self, vm: &mut Vm) {
        self.clear_timers(vm);
        self.clear_pending_promises(vm);
    }

    /// Install `setTimeout`, `clearTimeout`, `setInterval`, `clearInterval` as named external
    /// natives (safe for `RealmTemplate` and `IBS0` v10 snapshots!).
    pub fn install_globals(vm: &mut Vm) -> Result<(), VmError> {
        let mod_id =
            register_named_external_native(vm, AGENT_TIMER_NATIVE_NAME, timer_native_dispatch);
        for &(name, op) in &[
            ("setTimeout", OP_SET_TIMEOUT),
            ("clearTimeout", OP_CLEAR_TIMEOUT),
            ("setInterval", OP_SET_INTERVAL),
            ("clearInterval", OP_CLEAR_INTERVAL),
        ] {
            let ptr = alloc_external_native_fn(vm, name, mod_id, op)
                .map_err(|_| VmError::OutOfMemory)?;
            vm.set_global(name, Value::from_object(ptr))?;
        }
        Ok(())
    }

    /// Named external dispatcher tuple for `VmConfig::external_natives` when restoring snapshots.
    pub fn external_native_entry() -> (&'static str, ibex_vm::ExternalNativeFn) {
        (AGENT_TIMER_NATIVE_NAME, timer_native_dispatch)
    }

    fn record_event(&self, ev: ReplayEvent) {
        if let Some(ref sink) = *self.replay_events.lock().unwrap() {
            sink.lock().unwrap().push(ev);
        }
    }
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

/// Safely expose `driver` to `setTimeout`/`clearTimeout` and `PendingAsync` tool callbacks for
/// the exact dynamic extent of `f(vm)`.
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

pub(crate) fn with_active_driver<R>(
    vm: &mut Vm,
    f: impl FnOnce(&mut Vm, &mut TurnDriver) -> R,
) -> Option<R> {
    let vm_ptr = vm as *const Vm;
    ACTIVE_DRIVER.with(|slot| {
        let entry = (*slot.borrow())?;
        if entry.vm != vm_ptr {
            return None;
        }
        // Safety: `with_active_driver_scope` guarantees `entry.driver` is uniquely borrowed and
        // live on this thread for the entire dynamic extent of the VM call on `entry.vm`.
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

fn settle_pending_promise(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    pending: PendingHostPromise,
    settled_at_ms: i64,
    outcome: Result<ReplayValue, String>,
) -> Result<(), VmError> {
    // Optional ToolMeta.output_schema enforcement on settled async payloads (`LLP 0018.004`).
    let outcome = match outcome {
        Ok(rv) => {
            if pending.meta.validate_outputs
                && let Some(ref schema) = pending.meta.output_schema
            {
                match replay_value_to_json_opt(&rv) {
                    Some(jv) => {
                        if let Err(msg) = validate_json_schema(schema, &jv) {
                            Err(format!(
                                "BOUNDARY_TOOL_OUTPUT_DRIFT: tools.{}: {msg}",
                                pending.tool
                            ))
                        } else {
                            Ok(rv)
                        }
                    }
                    None => Err(format!(
                        "BOUNDARY_TOOL_OUTPUT_DRIFT: tools.{}: non-JSON async payload cannot satisfy output_schema",
                        pending.tool
                    )),
                }
            } else {
                Ok(rv)
            }
        }
        Err(e) => Err(e),
    };

    let (fulfilled, rec_val, settle_js_res) = match outcome {
        Ok(rv) => {
            let recorded = if pending.meta.taints != 0 && !pending.meta.record_tainted_outputs {
                if let Some(ref ps) = pending.meta.pseudonym_redactor {
                    let (t, p, l) = ps.transform_replay_value_tainted(&rv);
                    if p && let Some(ref fl) = pending.meta.pseudonym_flag {
                        fl.store(true, Ordering::Relaxed);
                    }
                    if l && let Some(ref fl) = pending.meta.lossy_flag {
                        fl.store(true, Ordering::Relaxed);
                    }
                    t
                } else {
                    if let Some(ref fl) = pending.meta.lossy_flag {
                        fl.store(true, Ordering::Relaxed);
                    }
                    ReplayValue::String(REDACTED_TAINTED_MARKER.into())
                }
            } else if let Some(ref ps) = pending.meta.pseudonym_redactor {
                let (t, ch) = ps.transform_replay_value(&rv);
                if ch && let Some(ref fl) = pending.meta.pseudonym_flag {
                    fl.store(true, Ordering::Relaxed);
                }
                t
            } else if let Some(ref red) = pending.meta.secret_redactor {
                let t = rv.redact_strings(red.as_ref());
                if t != rv && let Some(ref fl) = pending.meta.lossy_flag {
                    fl.store(true, Ordering::Relaxed);
                }
                t
            } else {
                rv.clone()
            };
            let js_val = match rv.to_js(vm) {
                Ok(v) => Ok(v),
                Err(e) => {
                    vm.unpin_host_root(pending.host_promise.into_host_root());
                    return Err(if vm.memory_exhausted() || e.contains("out of memory") {
                        VmError::OutOfMemory
                    } else {
                        VmError::Internal(e)
                    });
                }
            };
            (true, recorded, js_val)
        }
        Err(err_msg) => {
            let rec_err = if pending.meta.taints != 0 && !pending.meta.record_tainted_outputs {
                if let Some(ref ps) = pending.meta.pseudonym_redactor {
                    let (t, p, l) = ps.transform_str_tainted(&err_msg);
                    if p && let Some(ref fl) = pending.meta.pseudonym_flag {
                        fl.store(true, Ordering::Relaxed);
                    }
                    if l && let Some(ref fl) = pending.meta.lossy_flag {
                        fl.store(true, Ordering::Relaxed);
                    }
                    t
                } else {
                    if let Some(ref fl) = pending.meta.lossy_flag {
                        fl.store(true, Ordering::Relaxed);
                    }
                    REDACTED_TAINTED_MARKER.to_owned()
                }
            } else if let Some(ref ps) = pending.meta.pseudonym_redactor {
                let (t, ch) = ps.transform_str(&err_msg);
                if ch && let Some(ref fl) = pending.meta.pseudonym_flag {
                    fl.store(true, Ordering::Relaxed);
                }
                t
            } else if let Some(ref red) = pending.meta.secret_redactor {
                let t = red(&err_msg);
                if t != err_msg && let Some(ref fl) = pending.meta.lossy_flag {
                    fl.store(true, Ordering::Relaxed);
                }
                t
            } else {
                err_msg.clone()
            };
            let proto = vm.roots.intrinsics.error_proto;
            let js_err = vm.make_error_with_proto(proto, "Error", &err_msg);
            (false, ReplayValue::String(rec_err), Err(js_err))
        }
    };

    let settle_res = match settle_js_res {
        Ok(v) => vm.resolve_host_promise(&pending.host_promise, v),
        Err(e) => vm.reject_host_promise(&pending.host_promise, e),
    };
    if let Err(e) = settle_res {
        vm.unpin_host_root(pending.host_promise.into_host_root());
        return Err(e);
    }

    driver.record_event(ReplayEvent::PromiseSettle {
        seq: pending.seq,
        settled_at_ms,
        fulfilled,
        value: rec_val,
    });
    Ok(())
}

fn fire_timer_at(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    best_idx: usize,
    max_clock: i64,
    forced_fired_at_ms: Option<i64>,
) -> Result<(), VmError> {
    let due_ms = forced_fired_at_ms.unwrap_or(driver.timers[best_idx].due_ms);
    let timer_id = driver.timers[best_idx].id;
    let now = driver.now_ms();
    if due_ms > now {
        driver.clock_ms.store(due_ms, Ordering::Relaxed);
    }
    let fired_at = forced_fired_at_ms.unwrap_or_else(|| driver.now_ms());
    driver.record_event(ReplayEvent::TimerFire {
        timer_id,
        fired_at_ms: fired_at,
    });

    let (cb_val, call_args, removed_roots) =
        if let Some(interval) = driver.timers[best_idx].interval_ms {
            if let Some(next_due) = fired_at.checked_add(interval)
                && (forced_fired_at_ms.is_some() || next_due <= max_clock)
            {
                driver.timers[best_idx].due_ms = next_due;
                let cb_val = vm
                    .read_host_root(&driver.timers[best_idx].callback)
                    .unwrap_or(Value::UNDEFINED);
                let call_args: Vec<Value> = driver.timers[best_idx]
                    .args
                    .iter()
                    .map(|r| vm.read_host_root(r).unwrap_or(Value::UNDEFINED))
                    .collect();
                (cb_val, call_args, None)
            } else {
                let t = driver.timers.remove(best_idx);
                let cb_val = vm.read_host_root(&t.callback).unwrap_or(Value::UNDEFINED);
                let call_args: Vec<Value> = t
                    .args
                    .iter()
                    .map(|r| vm.read_host_root(r).unwrap_or(Value::UNDEFINED))
                    .collect();
                (cb_val, call_args, Some((t.callback, t.args)))
            }
        } else {
            let t = driver.timers.remove(best_idx);
            let cb_val = vm.read_host_root(&t.callback).unwrap_or(Value::UNDEFINED);
            let call_args: Vec<Value> = t
                .args
                .iter()
                .map(|r| vm.read_host_root(r).unwrap_or(Value::UNDEFINED))
                .collect();
            (cb_val, call_args, Some((t.callback, t.args)))
        };

    let call_res = with_active_driver_scope(vm, driver, |vm| {
        vm.call_value(cb_val, Value::UNDEFINED, &call_args)
    });
    if let Some((cb_root, arg_roots)) = removed_roots {
        vm.unpin_host_root(cb_root);
        for r in arg_roots {
            vm.unpin_host_root(r);
        }
    }
    match call_res {
        Ok(_) => Ok(()),
        Err(exc) => {
            if vm.budget_exhausted() {
                return Err(VmError::BudgetExceeded);
            }
            if vm.memory_exhausted() {
                return Err(VmError::OutOfMemory);
            }
            vm.roots.pending_exception = exc;
            Err(VmError::Thrown(vm.format_value_inert(exc)))
        }
    }
}

/// Drive microtasks, virtual timers, and ready [`PendingHostPromise`]s deterministically using
/// `policy` (default [`FifoSchedulePolicy`]), returning [`DriveStatus::WaitingExternal`] if only
/// late-completing external RPC promises remain pending.
pub fn drive_turn_with_policy(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    watched_promise: Option<&HostRoot>,
    policy: &mut dyn SchedulePolicy,
) -> Result<DriveStatus, VmError> {
    let max_clock = driver.now_ms().saturating_add(driver.max_advance_ms);
    loop {
        with_active_driver_scope(vm, driver, |vm| vm.drain_microtasks())?;
        if let Some(root) = watched_promise
            && let Some(val) = vm.read_host_root(root)
            && !matches!(poll_promise(vm, val), PromisePoll::Pending)
        {
            return Ok(DriveStatus::Done);
        }
        if policy.should_stop() {
            return Ok(DriveStatus::StoppedByPolicy);
        }

        // Unified recorded timeline mode for exact offline replay (`LLP 0018.000 §2.1`).
        if let Some(ref mut timeline) = driver.replay_timeline {
            let Some(next_ev) = timeline.pop_front() else {
                return Ok(DriveStatus::Done);
            };
            match next_ev {
                ReplayTimelineEvent::TimerFire {
                    timer_id,
                    fired_at_ms,
                } => {
                    let Some(idx) = driver.timers.iter().position(|t| t.id == timer_id) else {
                        driver.replay_divergence = Some(format!(
                            "replay diverged: expected TimerFire(id={timer_id}, at={fired_at_ms}) but timer is not pending"
                        ));
                        return Ok(DriveStatus::Done);
                    };
                    vm.charge_fuel(1)?;
                    fire_timer_at(vm, driver, idx, max_clock, Some(fired_at_ms))?;
                    continue;
                }
                ReplayTimelineEvent::PromiseSettle {
                    seq,
                    settled_at_ms,
                    fulfilled,
                    value,
                } => {
                    let Some(idx) = driver.pending_promises.iter().position(|p| p.seq == seq) else {
                        driver.replay_divergence = Some(format!(
                            "replay diverged: expected PromiseSettle(seq={seq}) but promise is not pending"
                        ));
                        return Ok(DriveStatus::Done);
                    };
                    vm.charge_fuel(1)?;
                    if settled_at_ms > driver.now_ms() {
                        driver.clock_ms.store(settled_at_ms, Ordering::Relaxed);
                    }
                    let pending = driver.pending_promises.remove(idx);
                    let outcome = if fulfilled {
                        Ok(value)
                    } else {
                        Err(match value {
                            ReplayValue::String(s) => s,
                            other => format!("{other:?}"),
                        })
                    };
                    settle_pending_promise(vm, driver, pending, settled_at_ms, outcome)?;
                    continue;
                }
            }
        }

        // Live / DST mode: compare earliest ready host promise vs earliest due virtual timer.
        let min_promise_ms = driver
            .pending_promises
            .iter()
            .filter_map(|p| p.outcome.as_ref().and(p.ready_at_ms))
            .min();
        let min_timer_ms = driver.timers.iter().map(|t| t.due_ms).min();

        match (min_promise_ms, min_timer_ms) {
            (None, None) => {
                if driver.has_waiting_external_promises() {
                    return Ok(DriveStatus::WaitingExternal);
                }
                return Ok(DriveStatus::Done);
            }
            (Some(p_ms), Some(t_ms)) if p_ms <= t_ms => {
                if p_ms > max_clock {
                    if driver.has_waiting_external_promises() {
                        return Ok(DriveStatus::WaitingExternal);
                    }
                    return Ok(DriveStatus::Done);
                }
                vm.charge_fuel(1)?;
                if p_ms > driver.now_ms() {
                    driver.clock_ms.store(p_ms, Ordering::Relaxed);
                }
                let now = driver.now_ms();
                let any_order = policy.allow_any_inflight_order();
                let ready_indices: Vec<usize> = driver
                    .pending_promises
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| {
                        p.outcome.is_some()
                            && (any_order || p.ready_at_ms.is_some_and(|t| t <= now))
                    })
                    .map(|(i, _)| i)
                    .collect();
                let ready_infos: Vec<ReadyPromiseInfo> = ready_indices
                    .iter()
                    .map(|&i| ReadyPromiseInfo {
                        seq: driver.pending_promises[i].seq,
                        tool: driver.pending_promises[i].tool.clone(),
                        ready_at_ms: driver.pending_promises[i].ready_at_ms.unwrap_or(now),
                    })
                    .collect();
                let chosen_pos = policy
                    .pick_promise(&ready_infos)
                    .min(ready_indices.len().saturating_sub(1));
                let idx = ready_indices[chosen_pos];
                let mut pending = driver.pending_promises.remove(idx);
                let outcome = pending.outcome.take().unwrap();
                settle_pending_promise(vm, driver, pending, now, outcome)?;
            }
            (Some(p_ms), None) => {
                if p_ms > max_clock {
                    if driver.has_waiting_external_promises() {
                        return Ok(DriveStatus::WaitingExternal);
                    }
                    return Ok(DriveStatus::Done);
                }
                vm.charge_fuel(1)?;
                if p_ms > driver.now_ms() {
                    driver.clock_ms.store(p_ms, Ordering::Relaxed);
                }
                let now = driver.now_ms();
                let any_order = policy.allow_any_inflight_order();
                let ready_indices: Vec<usize> = driver
                    .pending_promises
                    .iter()
                    .enumerate()
                    .filter(|(_, p)| {
                        p.outcome.is_some()
                            && (any_order || p.ready_at_ms.is_some_and(|t| t <= now))
                    })
                    .map(|(i, _)| i)
                    .collect();
                let ready_infos: Vec<ReadyPromiseInfo> = ready_indices
                    .iter()
                    .map(|&i| ReadyPromiseInfo {
                        seq: driver.pending_promises[i].seq,
                        tool: driver.pending_promises[i].tool.clone(),
                        ready_at_ms: driver.pending_promises[i].ready_at_ms.unwrap_or(now),
                    })
                    .collect();
                let chosen_pos = policy
                    .pick_promise(&ready_infos)
                    .min(ready_indices.len().saturating_sub(1));
                let idx = ready_indices[chosen_pos];
                let mut pending = driver.pending_promises.remove(idx);
                let outcome = pending.outcome.take().unwrap();
                settle_pending_promise(vm, driver, pending, now, outcome)?;
            }
            (_, Some(t_ms)) => {
                if t_ms > max_clock {
                    if driver.has_waiting_external_promises() {
                        return Ok(DriveStatus::WaitingExternal);
                    }
                    return Ok(DriveStatus::Done);
                }
                // Collect all timers tied at `t_ms` (ordered deterministically by `id`).
                let mut tied: Vec<(usize, u32)> = driver
                    .timers
                    .iter()
                    .enumerate()
                    .filter(|(_, t)| t.due_ms == t_ms)
                    .map(|(i, t)| (i, t.id))
                    .collect();
                tied.sort_by_key(|&(_, id)| id);
                let tied_ids: Vec<u32> = tied.iter().map(|&(_, id)| id).collect();
                let pick = policy
                    .pick_tied_timer(&tied_ids)
                    .min(tied.len().saturating_sub(1));
                let best_idx = tied[pick].0;
                // Charge 1 fuel unit BEFORE advancing virtual clock or recording `TimerFire`.
                vm.charge_fuel(1)?;
                fire_timer_at(vm, driver, best_idx, max_clock, None)?;
            }
        }
    }
}

/// Drive microtasks, virtual timers, and ready pending host promises using default FIFO scheduling.
pub fn drive_timers_and_microtasks(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    watched_promise: Option<&HostRoot>,
) -> Result<(), VmError> {
    let mut fifo = FifoSchedulePolicy;
    drive_turn_with_policy(vm, driver, watched_promise, &mut fifo).map(|_| ())
}

fn replay_value_to_json_opt(rv: &ReplayValue) -> Option<JsonValue> {
    match rv {
        ReplayValue::Undefined | ReplayValue::Null => Some(JsonValue::Null),
        ReplayValue::Bool(b) => Some(JsonValue::Bool(*b)),
        ReplayValue::NumberBits(bits) => {
            let n = f64::from_bits(*bits);
            n.is_finite().then_some(JsonValue::Number(n))
        }
        ReplayValue::String(s) => Some(JsonValue::String(s.clone())),
        ReplayValue::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for it in items {
                out.push(replay_value_to_json_opt(it)?);
            }
            Some(JsonValue::Array(out))
        }
        ReplayValue::Object(entries) => {
            let mut map = std::collections::BTreeMap::new();
            for (k, v) in entries {
                map.insert(k.clone(), replay_value_to_json_opt(v)?);
            }
            Some(JsonValue::Object(map))
        }
        ReplayValue::BigInt(_) | ReplayValue::Bytes(_) => None,
    }
}
