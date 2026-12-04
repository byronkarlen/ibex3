//! Thread-safe, refcounted, closable `NativeInbox` outliving `Vm`, with generation-fenced
//! async tokens and bounded per-event ring buffers (`CoalesceLatest` / `DropOldest` / `Reject`).
//!
//! @ref LLP 0011#layer-a--ibex3cratesibex-native-abi-opt-in-mechanism-0-bytes-in-bare-ibex-vm — closable inbox & bounded event rings

use crate::schema::OverflowPolicy;
use crate::wire::WirePayload;
use std::collections::{BTreeMap, VecDeque};
use std::sync::{Arc, Mutex};

/// Generation-fenced async completion token matching `IbexAsyncTokenC`.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq, Hash)]
pub struct IbexAsyncTokenC {
    pub session_id: u64,
    pub session_gen: u64,
    pub revocation_epoch: u64,
    pub op_id: u64,
}

#[derive(Clone)]
pub enum NativeInbound {
    AsyncResolve {
        token: IbexAsyncTokenC,
        payload: WirePayload,
    },
    AsyncReject {
        token: IbexAsyncTokenC,
        code: String,
        message: String,
    },
    Event {
        module_id: u32,
        event_id: u16,
        payload: WirePayload,
    },
}

struct EventRing {
    policy: OverflowPolicy,
    capacity: usize,
    queue: VecDeque<WirePayload>,
    dropped: u64,
}

struct InboxState {
    closed: bool,
    session_id: u64,
    session_gen: u64,
    revocation_epoch: u64,
    completions: VecDeque<NativeInbound>,
    event_rings: BTreeMap<(u32, u16), EventRing>,
    wake: Option<Arc<dyn Fn() + Send + Sync>>,
}

/// Thread-safe, closable host inbox safely shared across Swift/Kotlin background workers.
#[derive(Clone)]
pub struct NativeInbox {
    inner: Arc<Mutex<InboxState>>,
}

impl NativeInbox {
    pub fn new(session_id: u64, session_gen: u64, revocation_epoch: u64) -> Self {
        Self {
            inner: Arc::new(Mutex::new(InboxState {
                closed: false,
                session_id,
                session_gen,
                revocation_epoch,
                completions: VecDeque::new(),
                event_rings: BTreeMap::new(),
                wake: None,
            })),
        }
    }

    pub fn set_wake(&self, wake: Option<Arc<dyn Fn() + Send + Sync>>) {
        self.inner.lock().unwrap().wake = wake;
    }

    pub fn configure_event_ring(
        &self,
        module_id: u32,
        event_id: u16,
        policy: OverflowPolicy,
        capacity: u32,
    ) {
        let mut st = self.inner.lock().unwrap();
        st.event_rings.insert(
            (module_id, event_id),
            EventRing {
                policy,
                capacity: (capacity as usize).max(1),
                queue: VecDeque::new(),
                dropped: 0,
            },
        );
    }

    pub fn set_revocation_epoch(&self, epoch: u64) {
        let mut st = self.inner.lock().unwrap();
        st.revocation_epoch = epoch;
        st.completions.retain(|item| match item {
            NativeInbound::AsyncResolve { token, .. } | NativeInbound::AsyncReject { token, .. } => {
                token.revocation_epoch == epoch
            }
            NativeInbound::Event { .. } => false,
        });
        for ring in st.event_rings.values_mut() {
            ring.queue.clear();
        }
    }

    /// Close the inbox (called on `Vm::drop` or session retirement). Subsequent background
    /// resolutions/events drop cleanly with zero UAF!
    pub fn close(&self) {
        let mut st = self.inner.lock().unwrap();
        st.closed = true;
        st.completions.clear();
        for ring in st.event_rings.values_mut() {
            ring.queue.clear();
        }
        st.wake = None;
    }

    pub fn is_closed(&self) -> bool {
        self.inner.lock().unwrap().closed
    }

    pub fn has_pending(&self) -> bool {
        let st = self.inner.lock().unwrap();
        !st.completions.is_empty() || st.event_rings.values().any(|r| !r.queue.is_empty())
    }

    /// Post an async completion from any background Swift/Kotlin thread.
    /// Returns `false` if the inbox is closed or the token is stale/revoked.
    pub fn resolve_async(&self, token: IbexAsyncTokenC, payload: WirePayload) -> bool {
        let wake = {
            let mut st = self.inner.lock().unwrap();
            if st.closed
                || token.session_id != st.session_id
                || token.session_gen != st.session_gen
                || token.revocation_epoch != st.revocation_epoch
            {
                return false;
            }
            st.completions
                .push_back(NativeInbound::AsyncResolve { token, payload });
            st.wake.clone()
        };
        if let Some(w) = wake {
            w();
        }
        true
    }

    /// Post an async rejection from any background Swift/Kotlin thread.
    pub fn reject_async(&self, token: IbexAsyncTokenC, code: String, message: String) -> bool {
        let wake = {
            let mut st = self.inner.lock().unwrap();
            if st.closed
                || token.session_id != st.session_id
                || token.session_gen != st.session_gen
                || token.revocation_epoch != st.revocation_epoch
            {
                return false;
            }
            st.completions.push_back(NativeInbound::AsyncReject {
                token,
                code,
                message,
            });
            st.wake.clone()
        };
        if let Some(w) = wake {
            w();
        }
        true
    }

    /// Emit a native module event from any thread into its bounded per-event ring buffer.
    pub fn emit_event(&self, module_id: u32, event_id: u16, payload: WirePayload) -> bool {
        let wake = {
            let mut st = self.inner.lock().unwrap();
            if st.closed {
                return false;
            }
            let ring = st
                .event_rings
                .entry((module_id, event_id))
                .or_insert_with(|| EventRing {
                    policy: OverflowPolicy::DropOldest,
                    capacity: 64,
                    queue: VecDeque::new(),
                    dropped: 0,
                });
            match ring.policy {
                OverflowPolicy::CoalesceLatest => {
                    if !ring.queue.is_empty() {
                        ring.dropped += ring.queue.len() as u64;
                        ring.queue.clear();
                    }
                    ring.queue.push_back(payload);
                }
                OverflowPolicy::DropOldest => {
                    while ring.queue.len() >= ring.capacity {
                        ring.queue.pop_front();
                        ring.dropped += 1;
                    }
                    ring.queue.push_back(payload);
                }
                OverflowPolicy::Reject => {
                    if ring.queue.len() >= ring.capacity {
                        ring.dropped += 1;
                        return false;
                    }
                    ring.queue.push_back(payload);
                }
            }
            st.wake.clone()
        };
        if let Some(w) = wake {
            w();
        }
        true
    }

    pub fn dropped_event_count(&self, module_id: u32, event_id: u16) -> u64 {
        self.inner
            .lock()
            .unwrap()
            .event_rings
            .get(&(module_id, event_id))
            .map_or(0, |r| r.dropped)
    }

    /// Drain all pending completions and bounded events on the VM/session thread.
    pub fn drain(&self, out: &mut Vec<NativeInbound>) {
        let mut st = self.inner.lock().unwrap();
        out.extend(st.completions.drain(..));
        for (&(module_id, event_id), ring) in &mut st.event_rings {
            while let Some(payload) = ring.queue.pop_front() {
                out.push(NativeInbound::Event {
                    module_id,
                    event_id,
                    payload,
                });
            }
        }
    }
}
