//! Deterministic virtual-time `TurnDriver` (`setTimeout`, `clearTimeout`, `setInterval`,
//! `clearInterval`) coupled directly to `HostClock::Callback` (`LLP 0014.002 §2.3`).
//!
//! Zero real wall-clock sleeps: timers advance a bounded deterministic virtual clock and fire
//! strictly in `(due_ms, timer_id)` order, unblocking `AbortSignal.timeout(ms)` and async
//! `Promise.race` patterns while staying 100% reproducible under `ReplayBundle`.
//!
//! @ref LLP 0014.002#23-deterministic-virtual-time-turn-driver-cratesibex-agentsrcdriverrs — deterministic virtual-time TurnDriver

use crate::replay::ReplayEvent;
use ibex_heap::{CellHeader, CellKind, PromiseCell};
use ibex_value::Value;
use ibex_vm::promise::{PROMISE_FULFILLED, PROMISE_PENDING, PROMISE_REJECTED};
use ibex_vm::{
    HostClock, HostRoot, Vm, VmError, alloc_external_native_fn, register_named_external_native,
};
use std::cell::RefCell;
use std::sync::atomic::{AtomicI64, Ordering};
use std::sync::{Arc, Mutex};

pub const MAX_VIRTUAL_TIMERS: usize = 256;
pub const DEFAULT_MAX_VIRTUAL_ADVANCE_MS: i64 = 3_600_000; // 1 hour virtual cap
pub const AGENT_TIMER_NATIVE_NAME: &str = "ibex_agent_timers";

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

/// Per-session deterministic virtual clock and bounded timer queue.
pub struct TurnDriver {
    clock_ms: Arc<AtomicI64>,
    initial_ms: i64,
    max_advance_ms: i64,
    next_timer_id: u32,
    timers: Vec<VirtualTimer>,
    replay_events: Option<Arc<Mutex<Vec<ReplayEvent>>>>,
}

impl TurnDriver {
    pub fn new(initial_ms: i64, max_advance_ms: i64) -> Self {
        Self {
            clock_ms: Arc::new(AtomicI64::new(initial_ms)),
            initial_ms,
            max_advance_ms: max_advance_ms.max(0),
            next_timer_id: 1,
            timers: Vec::new(),
            replay_events: None,
        }
    }

    /// Build a [`HostClock::Callback`] backed by this driver's virtual clock.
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

    pub fn state_snapshot(&self) -> (i64, i64, u32) {
        (self.now_ms(), self.initial_ms, self.next_timer_id)
    }

    pub fn restore_state(&mut self, now_ms: i64, initial_ms: i64, next_timer_id: u32) {
        self.clock_ms.store(now_ms, Ordering::Relaxed);
        self.initial_ms = initial_ms;
        self.next_timer_id = next_timer_id.max(1);
    }

    pub fn set_replay_sink(&mut self, sink: Option<Arc<Mutex<Vec<ReplayEvent>>>>) {
        self.replay_events = sink;
    }

    pub fn has_pending_timers(&self) -> bool {
        !self.timers.is_empty()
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

    /// Install `setTimeout`, `clearTimeout`, `setInterval`, `clearInterval` as named external
    /// natives (safe for `RealmTemplate` and `IBS0` v10 snapshots!).
    pub fn install_globals(vm: &mut Vm) -> Result<(), VmError> {
        let mod_id = register_named_external_native(vm, AGENT_TIMER_NATIVE_NAME, timer_native_dispatch);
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

/// Safely expose `driver` to `setTimeout`/`clearTimeout` native callbacks for the exact dynamic
/// extent of `f(vm)`. Unlike a leaked guard, the lifetime of the `&mut TurnDriver` borrow is
/// strictly bound to this closure call and verified against the calling `Vm` pointer.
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

/// Drive microtasks and virtual timers deterministically until either `watched_promise` settles,
/// no timers remain, or the virtual clock cap / fuel / deadline is hit.
pub fn drive_timers_and_microtasks(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    watched_promise: Option<&HostRoot>,
) -> Result<(), VmError> {
    let max_clock = driver.now_ms().saturating_add(driver.max_advance_ms);
    loop {
        with_active_driver_scope(vm, driver, |vm| vm.drain_microtasks())?;
        if let Some(root) = watched_promise
            && let Some(val) = vm.read_host_root(root)
            && !matches!(poll_promise(vm, val), PromisePoll::Pending)
        {
            return Ok(());
        }
        // Pick earliest due timer (tie-breaking deterministically by lowest `id`).
        let Some(best_idx) = driver
            .timers
            .iter()
            .enumerate()
            .min_by_key(|(_, t)| (t.due_ms, t.id))
            .map(|(idx, _)| idx)
        else {
            return Ok(());
        };
        let due_ms = driver.timers[best_idx].due_ms;
        if due_ms > max_clock {
            return Ok(());
        }
        // Charge 1 fuel unit BEFORE advancing virtual clock or recording `TimerFire` so an
        // out-of-fuel abort never leaves phantom clock jumps or phantom replay events!
        vm.charge_fuel(1)?;

        let timer_id = driver.timers[best_idx].id;
        let now = driver.now_ms();
        if due_ms > now {
            driver.clock_ms.store(due_ms, Ordering::Relaxed);
        }
        let fired_at = driver.now_ms();
        if let Some(ref sink) = driver.replay_events {
            sink.lock().unwrap().push(ReplayEvent::TimerFire {
                timer_id,
                fired_at_ms: fired_at,
            });
        }

        let (cb_val, call_args, removed_roots) =
            if let Some(interval) = driver.timers[best_idx].interval_ms {
                if let Some(next_due) = fired_at.checked_add(interval)
                    && next_due <= max_clock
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
                    // Next firing would overflow `i64::MAX` or exceed `max_clock`: fire once and retire.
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
            Ok(_) => {}
            Err(exc) => {
                if vm.budget_exhausted() {
                    return Err(VmError::BudgetExceeded);
                }
                if vm.memory_exhausted() {
                    return Err(VmError::OutOfMemory);
                }
                vm.roots.pending_exception = exc;
                return Err(VmError::Thrown(vm.format_value_inert(exc)));
            }
        }
    }
}
