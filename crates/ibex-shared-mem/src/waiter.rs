//! Process-global futex-style waiter table for `Atomics.wait`, `Atomics.waitAsync`, and
//! `Atomics.notify` (`LLP 0012`).
//!
//! Lives 100% inside `ibex-shared-mem` (zero waiter/Condvar/wakeup types in `ibex-heap`).
//! Keyed by `(backing.id(), byte_offset)` where `backing.id()` is a process-unique monotonic
//! `u64` (immune to allocation-address reuse ABA).
//!
//! Single critical section (`WAITER_TABLE` mutex) governs:
//! - `Atomics.wait` enrollment and timeout/interrupt removal
//! - `Atomics.waitAsync` enrollment
//! - `Atomics.notify` FIFO wakeup & removal
//! - `WaiterRegistration::complete_timeout` atomic removal & timeout delivery
//! - `cancel_realm_waiters` teardown cleanup
//!
//! Therefore a timed-out or cancelled waiter can NEVER steal a subsequent `Atomics.notify(..., 1)`.
//!
//! @ref LLP 0012#52-lock-atomic-completion-protocol-notify-timeout-cancel — lock-atomic waiter protocol

use ibex_heap::SharedBacking;
use std::collections::{HashMap, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};
use std::time::{Duration, Instant};

/// Outcome delivered for an asynchronous `Atomics.waitAsync` promise.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum WaitResult {
    Ok,
    TimedOut,
}

impl WaitResult {
    #[inline]
    pub const fn as_js_str(self) -> &'static str {
        match self {
            Self::Ok => "ok",
            Self::TimedOut => "timed-out",
        }
    }
}

/// Host wakeup & timer hook for turn-driven `Atomics.waitAsync` integration.
pub trait SharedMemWakeup: Send + Sync {
    /// Called outside the waiter-table lock after at least one waiter completion has been
    /// pushed to the realm's ready queue. The host should schedule `drain_wait_async(&mut vm)`.
    fn on_ready(&self);

    /// Optional timer registration for finite-timeout `Atomics.waitAsync` calls.
    /// When `deadline` arrives, the host timer invokes `reg.complete_timeout()`.
    fn schedule_timeout(&self, reg: WaiterRegistration, deadline: Instant) {
        let _ = (reg, deadline);
    }
}

pub(crate) type ReadyQueue = Arc<Mutex<VecDeque<(u64, WaitResult)>>>;

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
struct WaiterKey {
    backing_id: u64,
    byte_offset: usize,
}

/// Opaque, `Send + Sync` registration handle passed to [`SharedMemWakeup::schedule_timeout`].
/// Invoking [`Self::complete_timeout`] atomically removes the waiter under the WaiterList lock
/// iff it has not already been woken or cancelled.
#[derive(Clone, Debug)]
pub struct WaiterRegistration {
    key: WaiterKey,
    waiter_id: u64,
}

impl WaiterRegistration {
    /// Complete this async waiter with [`WaitResult::TimedOut`] iff still queued.
    /// Returns `true` if this call won the race against `Atomics.notify` / realm teardown.
    pub fn complete_timeout(&self) -> bool {
        let wakeup_opt = {
            let mut tbl = waiter_table().lock().unwrap_or_else(|e| e.into_inner());
            let mut removed = None;
            let mut empty_bucket = false;
            if let Some(q) = tbl.queues.get_mut(&self.key) {
                if let Some(pos) = q.iter().position(|e| e.id == self.waiter_id) {
                    removed = q.remove(pos);
                }
                empty_bucket = q.is_empty();
            }
            if empty_bucket {
                tbl.queues.remove(&self.key);
            }
            match removed {
                Some(WaiterEntry {
                    kind:
                        WaiterKind::Async {
                            token,
                            ready_queue,
                            wakeup,
                            ..
                        },
                    ..
                }) => {
                    ready_queue
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .push_back((token, WaitResult::TimedOut));
                    Some(wakeup)
                }
                _ => None,
            }
        };
        if let Some(w_opt) = wakeup_opt {
            if let Some(w) = w_opt {
                w.on_ready();
            }
            true
        } else {
            false
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum WaitWidth {
    I32,
    I64,
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum SyncWaitState {
    Pending,
    Notified,
}

enum WaiterKind {
    Sync {
        cell: Arc<(Mutex<SyncWaitState>, Condvar)>,
    },
    Async {
        realm_id: u64,
        token: u64,
        ready_queue: ReadyQueue,
        wakeup: Option<Arc<dyn SharedMemWakeup>>,
        deadline: Option<Instant>,
    },
}

struct WaiterEntry {
    id: u64,
    kind: WaiterKind,
}

#[derive(Default)]
struct WaiterTable {
    queues: HashMap<WaiterKey, VecDeque<WaiterEntry>>,
}

static WAITER_TABLE: OnceLock<Mutex<WaiterTable>> = OnceLock::new();
static NEXT_WAITER_ID: AtomicU64 = AtomicU64::new(1);

#[inline]
fn waiter_table() -> &'static Mutex<WaiterTable> {
    WAITER_TABLE.get_or_init(|| Mutex::new(WaiterTable::default()))
}

#[inline]
fn load_expected(backing: &SharedBacking, offset: usize, width: WaitWidth) -> Option<i64> {
    match width {
        WaitWidth::I32 => backing.load_seqcst_u32(offset).map(|u| (u as i32) as i64),
        WaitWidth::I64 => backing.load_seqcst_u64(offset).map(|u| u as i64),
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(crate) enum SyncWaitOutcome {
    Ok,
    NotEqual,
    TimedOut,
}

/// Blocking `Atomics.wait` with cooperative interrupt polling and lock-atomic timeout removal.
pub(crate) fn wait_sync(
    backing: &SharedBacking,
    byte_offset: usize,
    expected: i64,
    width: WaitWidth,
    timeout: Option<Duration>,
    interrupt: Option<&Arc<AtomicBool>>,
) -> SyncWaitOutcome {
    let key = WaiterKey {
        backing_id: backing.id(),
        byte_offset,
    };
    let id = NEXT_WAITER_ID.fetch_add(1, Ordering::Relaxed);
    let cell = Arc::new((Mutex::new(SyncWaitState::Pending), Condvar::new()));

    {
        let mut tbl = waiter_table().lock().unwrap_or_else(|e| e.into_inner());
        let Some(cur) = load_expected(backing, byte_offset, width) else {
            return SyncWaitOutcome::NotEqual;
        };
        if cur != expected {
            return SyncWaitOutcome::NotEqual;
        }
        if timeout == Some(Duration::ZERO) {
            return SyncWaitOutcome::TimedOut;
        }
        tbl.queues.entry(key).or_default().push_back(WaiterEntry {
            id,
            kind: WaiterKind::Sync {
                cell: Arc::clone(&cell),
            },
        });
    }

    let deadline = timeout.and_then(|d| Instant::now().checked_add(d));
    let mut notified = false;
    {
        let (lock, cvar) = &*cell;
        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            if *st == SyncWaitState::Notified {
                notified = true;
                break;
            }
            if interrupt.is_some_and(|f| f.load(Ordering::Relaxed)) {
                break;
            }
            match deadline {
                Some(dl) => {
                    let now = Instant::now();
                    if now >= dl {
                        break;
                    }
                    let mut slice = dl.saturating_duration_since(now);
                    if interrupt.is_some() {
                        slice = slice.min(Duration::from_millis(5));
                    }
                    let (g, _) = cvar
                        .wait_timeout(st, slice)
                        .unwrap_or_else(|e| e.into_inner());
                    st = g;
                }
                None => {
                    if interrupt.is_some() {
                        let (g, _) = cvar
                            .wait_timeout(st, Duration::from_millis(5))
                            .unwrap_or_else(|e| e.into_inner());
                        st = g;
                    } else {
                        st = cvar.wait(st).unwrap_or_else(|e| e.into_inner());
                    }
                }
            }
        }
    }

    if notified {
        return SyncWaitOutcome::Ok;
    }

    // Timeout or interrupt: re-acquire WaiterTable lock to resolve the race atomically!
    let mut tbl = waiter_table().lock().unwrap_or_else(|e| e.into_inner());
    let mut still_queued = false;
    let mut empty_bucket = false;
    if let Some(q) = tbl.queues.get_mut(&key) {
        if let Some(pos) = q.iter().position(|e| e.id == id) {
            q.remove(pos);
            still_queued = true;
        }
        empty_bucket = q.is_empty();
    }
    if empty_bucket {
        tbl.queues.remove(&key);
    }
    if still_queued {
        SyncWaitOutcome::TimedOut
    } else {
        // A racing `Atomics.notify` already popped our entry before we re-acquired the lock!
        SyncWaitOutcome::Ok
    }
}

pub(crate) enum AsyncWaitOutcome {
    NotEqual,
    ImmediateTimedOut,
    Queued {
        reg: WaiterRegistration,
        deadline: Option<Instant>,
    },
}

/// Enroll an async waiter atomically under the WaiterTable lock.
#[allow(clippy::too_many_arguments)]
pub(crate) fn wait_async_register(
    backing: &SharedBacking,
    byte_offset: usize,
    expected: i64,
    width: WaitWidth,
    timeout: Option<Duration>,
    realm_id: u64,
    token: u64,
    ready_queue: ReadyQueue,
    wakeup: Option<Arc<dyn SharedMemWakeup>>,
) -> AsyncWaitOutcome {
    let key = WaiterKey {
        backing_id: backing.id(),
        byte_offset,
    };
    let mut tbl = waiter_table().lock().unwrap_or_else(|e| e.into_inner());
    let Some(cur) = load_expected(backing, byte_offset, width) else {
        return AsyncWaitOutcome::NotEqual;
    };
    if cur != expected {
        return AsyncWaitOutcome::NotEqual;
    }
    if timeout == Some(Duration::ZERO) {
        return AsyncWaitOutcome::ImmediateTimedOut;
    }
    let deadline = timeout.and_then(|d| Instant::now().checked_add(d));
    let waiter_id = NEXT_WAITER_ID.fetch_add(1, Ordering::Relaxed);
    tbl.queues.entry(key).or_default().push_back(WaiterEntry {
        id: waiter_id,
        kind: WaiterKind::Async {
            realm_id,
            token,
            ready_queue,
            wakeup,
            deadline,
        },
    });
    AsyncWaitOutcome::Queued {
        reg: WaiterRegistration { key, waiter_id },
        deadline,
    }
}

/// Wake up to `count` waiters in strict FIFO order on `(backing.id(), byte_offset)`.
pub(crate) fn notify(backing: &SharedBacking, byte_offset: usize, count: u32) -> u32 {
    if count == 0 {
        return 0;
    }
    let key = WaiterKey {
        backing_id: backing.id(),
        byte_offset,
    };
    let mut wakeups: Vec<Arc<dyn SharedMemWakeup>> = Vec::new();
    let mut woken = 0u32;
    {
        let mut tbl = waiter_table().lock().unwrap_or_else(|e| e.into_inner());
        let mut empty_bucket = false;
        if let Some(q) = tbl.queues.get_mut(&key) {
            while woken < count {
                let Some(entry) = q.pop_front() else {
                    break;
                };
                woken += 1;
                match entry.kind {
                    WaiterKind::Sync { cell } => {
                        let (lock, cvar) = &*cell;
                        let mut st = lock.lock().unwrap_or_else(|e| e.into_inner());
                        *st = SyncWaitState::Notified;
                        cvar.notify_one();
                    }
                    WaiterKind::Async {
                        token,
                        ready_queue,
                        wakeup,
                        ..
                    } => {
                        ready_queue
                            .lock()
                            .unwrap_or_else(|e| e.into_inner())
                            .push_back((token, WaitResult::Ok));
                        if let Some(w) = wakeup {
                            wakeups.push(w);
                        }
                    }
                }
            }
            empty_bucket = q.is_empty();
        }
        if empty_bucket {
            tbl.queues.remove(&key);
        }
    }
    for w in wakeups {
        w.on_ready();
    }
    woken
}

/// Atomically expire any overdue `Atomics.waitAsync` waiters belonging to `realm_id` under
/// the WaiterTable lock so polling hosts without a background timer thread still settle timeouts.
pub(crate) fn expire_overdue_for_realm(realm_id: u64) {
    let now = Instant::now();
    let mut tbl = waiter_table().lock().unwrap_or_else(|e| e.into_inner());
    tbl.queues.retain(|_, q| {
        let mut i = 0;
        while i < q.len() {
            let expired = matches!(
                &q[i].kind,
                WaiterKind::Async { realm_id: rid, deadline: Some(dl), .. }
                    if *rid == realm_id && now >= *dl
            );
            if expired {
                if let Some(WaiterEntry {
                    kind:
                        WaiterKind::Async {
                            token, ready_queue, ..
                        },
                    ..
                }) = q.remove(i)
                {
                    ready_queue
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .push_back((token, WaitResult::TimedOut));
                }
            } else {
                i += 1;
            }
        }
        !q.is_empty()
    });
}

/// Cancel and remove all pending async waiters belonging to `realm_id` (invoked on realm drop).
pub(crate) fn cancel_realm_waiters(realm_id: u64) {
    let mut tbl = waiter_table().lock().unwrap_or_else(|e| e.into_inner());
    tbl.queues.retain(|_, q| {
        q.retain(|e| {
            !matches!(
                e.kind,
                WaiterKind::Async { realm_id: rid, .. } if rid == realm_id
            )
        });
        !q.is_empty()
    });
}

/// Test/diagnostic helper: current queued waiter count at `(backing.id(), byte_offset)`.
#[cfg(test)]
#[allow(dead_code)]
pub(crate) fn queued_count(backing: &SharedBacking, byte_offset: usize) -> usize {
    let key = WaiterKey {
        backing_id: backing.id(),
        byte_offset,
    };
    let tbl = waiter_table().lock().unwrap_or_else(|e| e.into_inner());
    tbl.queues.get(&key).map_or(0, VecDeque::len)
}
