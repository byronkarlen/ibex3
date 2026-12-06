//! Hardened bounded stdin reader & pre-spawned stdout writer threads for `ibex3-agent`
//! (`LLP 0016.005 §2.3`).
//!
//! Both threads are spawned in Stage 2 (AFTER Stage 1 FD close / env scrub and BEFORE Stage 3
//! `RLIMIT_NOFILE=0` + `seccomp-bpf` allowlist), signaling a startup ready barrier so no thread
//! is ever spawned after confinement.
//!
//! @ref LLP 0016.005#23-modular-ibex3-agent-worker-protocol-v1-cratesibex-agentsrcworkermodrsprotocolrsiors-srcbinibex3-agentrs — bounded I/O threads

use crate::json::JsonValue;
use ibex_vm::InterruptHandle;
use std::collections::VecDeque;
use std::io::{self, BufRead, BufReader, Write};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex, mpsc};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

pub const DEFAULT_MAX_FRAME_BYTES: usize = 8 * 1024 * 1024;
const MAX_INBOUND_FRAMES: usize = 64;
const MAX_INBOUND_BYTES: usize = 16 * 1024 * 1024;
const MAX_QUEUED_LOG_FRAMES: usize = 256;
const MAX_QUEUED_LOG_BYTES: usize = 256 * 1024;

#[derive(Debug)]
pub enum InboundFrame {
    Json(JsonValue),
    InvalidJson(String),
    Oversized(usize),
    Eof,
}

#[derive(Default)]
struct InboundQueue {
    frames: VecDeque<(InboundFrame, usize)>,
    queued_bytes: usize,
    eof: bool,
}

/// Bounded stdin NDJSON reader that rejects lines > `max_frame_bytes` BEFORE full allocation
/// and peeks `cancel`/`pause`/`abort` out-of-band so active turns wake immediately.
pub struct BoundedStdinReader {
    shared: Arc<(Mutex<InboundQueue>, Condvar)>,
    handle: Option<JoinHandle<()>>,
}

impl BoundedStdinReader {
    /// Spawn the bounded stdin NDJSON reader thread.
    ///
    /// When `abort_on_stdin_eof` is `true`, closing stdin (e.g. parent process `SIGKILL`)
    /// immediately calls `interrupt.request_abort()` so compute-bound JS turns and parked waits
    /// terminate promptly (`LLP 0017.001 §2.4`).
    ///
    /// @ref LLP 0017.001#24-cross-platform-parent-death-preemption-workeriors-binibex3-agentrs-sdk — opt-in abort-on-stdin-eof preemption
    pub fn spawn(
        max_frame_bytes: usize,
        interrupt: InterruptHandle,
        abort_on_stdin_eof: bool,
        peer_dead: Arc<AtomicBool>,
    ) -> Result<Self, String> {
        let shared = Arc::new((Mutex::new(InboundQueue::default()), Condvar::new()));
        let shared_w = Arc::clone(&shared);
        let (ready_tx, ready_rx) = mpsc::channel::<()>();

        let handle = thread::Builder::new()
            .name("ibex-agent-stdin".to_owned())
            .spawn(move || {
                // Signal ready BEFORE entering blocking read so Stage 3 seccomp sees initialized TLS.
                let _ = ready_tx.send(());
                let stdin = io::stdin();
                let mut reader = BufReader::with_capacity(64 * 1024, stdin.lock());
                let mut line_buf: Vec<u8> = Vec::with_capacity(4096);
                loop {
                    line_buf.clear();
                    let mut oversized = false;
                    let mut total_bytes = 0usize;
                    loop {
                        let available = match reader.fill_buf() {
                            Ok([]) => {
                                if total_bytes == 0 {
                                    if abort_on_stdin_eof {
                                        peer_dead.store(true, Ordering::SeqCst);
                                        interrupt.request_abort();
                                    }
                                    push_inbound(&shared_w, InboundFrame::Eof, 0, true, true);
                                    return;
                                }
                                break;
                            }
                            Ok(buf) => buf,
                            Err(_) => {
                                if abort_on_stdin_eof {
                                    peer_dead.store(true, Ordering::SeqCst);
                                    interrupt.request_abort();
                                }
                                push_inbound(&shared_w, InboundFrame::Eof, 0, true, true);
                                return;
                            }
                        };
                        if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
                            let take = nl_pos + 1;
                            total_bytes = total_bytes.saturating_add(nl_pos);
                            if !oversized && line_buf.len().saturating_add(nl_pos) <= max_frame_bytes
                            {
                                line_buf.extend_from_slice(&available[..nl_pos]);
                            } else {
                                oversized = true;
                            }
                            reader.consume(take);
                            break;
                        } else {
                            let len = available.len();
                            total_bytes = total_bytes.saturating_add(len);
                            if !oversized && line_buf.len().saturating_add(len) <= max_frame_bytes {
                                line_buf.extend_from_slice(available);
                            } else {
                                oversized = true;
                            }
                            reader.consume(len);
                        }
                    }

                    if oversized {
                        push_inbound(&shared_w, InboundFrame::Oversized(total_bytes), 0, false, false);
                        continue;
                    }
                    let line = match std::str::from_utf8(&line_buf) {
                        Ok(s) => s.trim(),
                        Err(_) => {
                            push_inbound(
                                &shared_w,
                                InboundFrame::InvalidJson("frame is not valid UTF-8".into()),
                                0,
                                false,
                                false,
                            );
                            continue;
                        }
                    };
                    if line.is_empty() {
                        continue;
                    }
                    let frame_bytes = line.len();
                    match JsonValue::parse_with_max_bytes(line, max_frame_bytes) {
                        Ok(j) => {
                            // Out-of-band peek for immediate preemption of active JS turns!
                            let mut is_preempt = false;
                            if let Some(ty) = j.get("type").and_then(JsonValue::as_str) {
                                match ty {
                                    "cancel" | "abort" => {
                                        interrupt.request_abort();
                                        is_preempt = true;
                                    }
                                    "pause" => {
                                        interrupt.request_pause();
                                        is_preempt = true;
                                    }
                                    _ => {}
                                }
                            }
                            push_inbound(
                                &shared_w,
                                InboundFrame::Json(j),
                                frame_bytes,
                                false,
                                is_preempt,
                            );
                        }
                        Err(e) => {
                            push_inbound(&shared_w, InboundFrame::InvalidJson(e), 0, false, false);
                        }
                    }
                }
            })
            .map_err(|e| format!("failed to spawn stdin reader thread: {e}"))?;

        ready_rx
            .recv()
            .map_err(|_| "stdin reader thread exited before ready barrier".to_owned())?;
        Ok(Self {
            shared,
            handle: Some(handle),
        })
    }

    /// Blocking pop of the next inbound frame (returns `Eof` when stdin closes).
    pub fn recv(&self) -> InboundFrame {
        let (lock, cv) = &*self.shared;
        let mut q = lock.lock().unwrap();
        loop {
            if let Some((f, bytes)) = q.frames.pop_front() {
                q.queued_bytes = q.queued_bytes.saturating_sub(bytes);
                cv.notify_all();
                return f;
            }
            if q.eof {
                return InboundFrame::Eof;
            }
            q = cv.wait(q).unwrap();
        }
    }

    /// Bounded wait for next frame, waking early on `deadline` or `interrupt`.
    pub fn recv_timeout(
        &self,
        deadline: Option<Instant>,
        interrupt: Option<&InterruptHandle>,
    ) -> Option<InboundFrame> {
        self.recv_timeout_inner(deadline, interrupt, true)
    }

    /// Bounded wait for approval decisions: wakes early on `deadline` or `Abort`, NOT `Pause`
    /// (preventing a 100% CPU spin if `pause` arrives while parked awaiting `approvalDecision`).
    pub fn recv_timeout_abort_only(
        &self,
        deadline: Option<Instant>,
        interrupt: Option<&InterruptHandle>,
    ) -> Option<InboundFrame> {
        self.recv_timeout_inner(deadline, interrupt, false)
    }

    fn recv_timeout_inner(
        &self,
        deadline: Option<Instant>,
        interrupt: Option<&InterruptHandle>,
        wake_on_pause: bool,
    ) -> Option<InboundFrame> {
        let (lock, cv) = &*self.shared;
        let mut q = lock.lock().unwrap();
        loop {
            if let Some((f, bytes)) = q.frames.pop_front() {
                q.queued_bytes = q.queued_bytes.saturating_sub(bytes);
                cv.notify_all();
                return Some(f);
            }
            if q.eof {
                return Some(InboundFrame::Eof);
            }
            if let Some(ih) = interrupt {
                let st = ih.state();
                if st == ibex_vm::InterruptKind::Abort
                    || (wake_on_pause && st == ibex_vm::InterruptKind::Pause)
                {
                    return None;
                }
            }
            let poll = Duration::from_millis(5);
            let wait_dur = match deadline {
                Some(dl) => {
                    let now = Instant::now();
                    if now >= dl {
                        return None;
                    }
                    (dl - now).min(poll)
                }
                None => poll,
            };
            let (guard, _) = cv.wait_timeout(q, wait_dur).unwrap();
            q = guard;
        }
    }

    /// Bounded wait for next frame that wakes on `deadline` or `InterruptKind::Abort` ONLY
    /// (never spinning on `InterruptKind::Pause`, safe for approval and pause wait loops).
    pub fn recv_abort_timeout(
        &self,
        deadline: Option<Instant>,
        interrupt: Option<&InterruptHandle>,
    ) -> Option<InboundFrame> {
        self.recv_timeout_inner(deadline, interrupt, false)
    }

    /// Push a frame back to the front of the queue (used when buffering out-of-order frames
    /// arriving while parked on approval or pause).
    pub fn push_front(&self, frame: InboundFrame) {
        let (lock, cv) = &*self.shared;
        let mut q = lock.lock().unwrap();
        q.frames.push_front((frame, 0));
        cv.notify_all();
    }

    /// Detach cleanly on shutdown (stdin thread may be blocked on `read(0)`).
    pub fn detach(mut self) {
        let _ = self.handle.take();
    }
}

fn push_inbound(
    shared: &Arc<(Mutex<InboundQueue>, Condvar)>,
    frame: InboundFrame,
    frame_bytes: usize,
    eof: bool,
    bypass_backpressure: bool,
) {
    let (lock, cv) = &**shared;
    let mut q = lock.lock().unwrap();
    if !bypass_backpressure {
        while !q.eof
            && (q.frames.len() >= MAX_INBOUND_FRAMES
                || (q.queued_bytes > 0
                    && q.queued_bytes.saturating_add(frame_bytes) > MAX_INBOUND_BYTES))
        {
            q = cv.wait(q).unwrap();
        }
    }
    if eof {
        q.eof = true;
    }
    q.queued_bytes = q.queued_bytes.saturating_add(frame_bytes);
    q.frames.push_back((frame, frame_bytes));
    cv.notify_all();
}

enum OutboundItem {
    Control(String),
    Log(String),
}

#[derive(Default)]
struct OutboundQueue {
    items: VecDeque<OutboundItem>,
    log_frames: usize,
    log_bytes: usize,
    closed: bool,
}

/// Pre-spawned dedicated stdout writer thread (`LLP 0016.005 §2.3`):
/// - Control/protocol frames are NEVER dropped and always written whole + flushed.
/// - Streaming `log` frames preserve causal FIFO order ahead of subsequent control frames
///   (`approvalRequired`, `runResult`), while remaining strictly bounded (`256` frames / `256 KiB`)
///   so excess logs drop cleanly under backpressure without delaying or dropping control frames!
pub struct BoundedStdoutWriter {
    shared: Arc<(Mutex<OutboundQueue>, Condvar)>,
    dropped_logs: Arc<AtomicU64>,
    handle: Option<JoinHandle<()>>,
}

impl BoundedStdoutWriter {
    pub fn spawn(
        abort_on_broken_pipe: Option<InterruptHandle>,
        peer_dead: Arc<AtomicBool>,
    ) -> Result<Self, String> {
        let shared = Arc::new((Mutex::new(OutboundQueue::default()), Condvar::new()));
        let shared_w = Arc::clone(&shared);
        let dropped_logs = Arc::new(AtomicU64::new(0));
        let (ready_tx, ready_rx) = mpsc::channel::<()>();

        let handle = thread::Builder::new()
            .name("ibex-agent-stdout".to_owned())
            .spawn(move || {
                let _ = ready_tx.send(());
                let stdout = io::stdout();
                let mut out = stdout.lock();
                let (lock, cv) = &*shared_w;
                loop {
                    let next_line = {
                        let mut q = lock.lock().unwrap();
                        loop {
                            if let Some(item) = q.items.pop_front() {
                                match item {
                                    OutboundItem::Control(line) => break Some(line),
                                    OutboundItem::Log(line) => {
                                        q.log_frames = q.log_frames.saturating_sub(1);
                                        q.log_bytes = q.log_bytes.saturating_sub(line.len());
                                        break Some(line);
                                    }
                                }
                            }
                            if q.closed {
                                break None;
                            }
                            q = cv.wait(q).unwrap();
                        }
                    };
                    let Some(line) = next_line else { break };
                    if out.write_all(line.as_bytes()).is_err()
                        || out.write_all(b"\n").is_err()
                        || out.flush().is_err()
                    {
                        if let Some(ref ih) = abort_on_broken_pipe {
                            peer_dead.store(true, Ordering::SeqCst);
                            ih.request_abort();
                        }
                        break;
                    }
                }
            })
            .map_err(|e| format!("failed to spawn stdout writer thread: {e}"))?;

        ready_rx
            .recv()
            .map_err(|_| "stdout writer thread exited before ready barrier".to_owned())?;
        Ok(Self {
            shared,
            dropped_logs,
            handle: Some(handle),
        })
    }

    /// Send a mandatory protocol/control frame (never dropped).
    pub fn send_control(&self, j: &JsonValue) {
        let line = j.to_json_string();
        let (lock, cv) = &*self.shared;
        let mut q = lock.lock().unwrap();
        q.items.push_back(OutboundItem::Control(line));
        cv.notify_one();
    }

    /// Enqueue an optional streaming `log` frame, dropping whole unsent frames if bounded queue is full.
    pub fn send_log(&self, j: &JsonValue) {
        let line = j.to_json_string();
        let (lock, cv) = &*self.shared;
        let mut q = lock.lock().unwrap();
        if q.log_frames >= MAX_QUEUED_LOG_FRAMES
            || q.log_bytes.saturating_add(line.len()) > MAX_QUEUED_LOG_BYTES
        {
            self.dropped_logs.fetch_add(1, Ordering::Relaxed);
            return;
        }
        q.log_frames += 1;
        q.log_bytes += line.len();
        q.items.push_back(OutboundItem::Log(line));
        cv.notify_one();
    }

    pub fn take_dropped_logs(&self) -> u64 {
        self.dropped_logs.swap(0, Ordering::Relaxed)
    }

    pub fn clone_log_handle(&self) -> StdoutLogEmitter {
        StdoutLogEmitter {
            shared: Arc::clone(&self.shared),
            dropped_logs: Arc::clone(&self.dropped_logs),
        }
    }

    pub fn shutdown(mut self) {
        {
            let (lock, cv) = &*self.shared;
            let mut q = lock.lock().unwrap();
            q.closed = true;
            cv.notify_all();
        }
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

#[derive(Clone)]
pub struct StdoutLogEmitter {
    shared: Arc<(Mutex<OutboundQueue>, Condvar)>,
    dropped_logs: Arc<AtomicU64>,
}

impl StdoutLogEmitter {
    pub fn emit_log(&self, run_id: &str, level: &str, message: &str) {
        let frame = JsonValue::object([
            ("type", JsonValue::String("log".into())),
            ("runId", JsonValue::String(run_id.to_owned())),
            ("level", JsonValue::String(level.to_owned())),
            ("message", JsonValue::String(message.to_owned())),
        ]);
        let line = frame.to_json_string();
        let (lock, cv) = &*self.shared;
        let mut q = lock.lock().unwrap();
        if q.log_frames >= MAX_QUEUED_LOG_FRAMES
            || q.log_bytes.saturating_add(line.len()) > MAX_QUEUED_LOG_BYTES
        {
            self.dropped_logs.fetch_add(1, Ordering::Relaxed);
            return;
        }
        q.log_frames += 1;
        q.log_bytes += line.len();
        q.items.push_back(OutboundItem::Log(line));
        cv.notify_one();
    }
}
