//! Unified single-threaded `EventLoop` for `ibex-standalone` (`LLP 0019`).
//!
//! Zero `tokio` / `mio` bytes in the default `cli` stub:
//! - Monotonic timer min-heap (`setTimeout`/`setInterval`/`setImmediate`, `.ref()`/`.unref()`).
//! - Channel (`std::sync::mpsc`) fed by lazy helper threads: live non-EOF `process.stdin` chunks
//!   (unblocking MCP `StdioServerTransport` & `node:readline`), real async `child_process.spawn`
//!   pipe readers, and — when `#[cfg(feature = "net")]` is enabled — the dedicated `tokio`/`hyper`
//!   networking thread.
//! - Rejects `--snapshot` (`IBS0`) capture whenever any live timer/stdin/child/net handle exists.

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::io::{self, Read};
#[cfg(not(unix))]
use std::process::Child;
use std::process::ChildStdin;
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicUsize, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::{Duration, Instant};

#[cfg(feature = "net")]
use crate::host::net_ops::NetEvent;
#[cfg(feature = "net")]
use crate::host::ws_ops::WsEvent;

/// Events delivered from background helper threads into the single-threaded VM turn loop.
pub enum HostEvent {
    StdinChunk(Vec<u8>),
    StdinEof,
    ChildStdout(u64, Vec<u8>),
    ChildStderr(u64, Vec<u8>),
    ChildExit(u64, i32),
    ChildError(u64, String),
    Signal(&'static str),
    #[cfg(feature = "net")]
    Net(NetEvent),
    #[cfg(feature = "net")]
    Ws(WsEvent),
    /// Embedder wake signal (e.g., inbound Contract `Call` or shutdown request).
    Wake,
}

#[derive(Eq, PartialEq)]
struct TimerHeapEntry {
    deadline: Instant,
    seq: u64,
    id: u64,
}

impl Ord for TimerHeapEntry {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.deadline
            .cmp(&other.deadline)
            .then_with(|| self.seq.cmp(&other.seq))
    }
}

impl PartialOrd for TimerHeapEntry {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

struct TimerMeta {
    interval_ms: Option<u64>,
    refed: bool,
}

pub struct ChildControl {
    pub stdin: Option<ChildStdin>,
    #[cfg(unix)]
    pub pid: u32,
    #[cfg(unix)]
    pub reaped: Arc<Mutex<bool>>,
    #[cfg(not(unix))]
    pub child: Arc<Mutex<Option<Child>>>,
}

pub struct EventLoop {
    tx: Sender<HostEvent>,
    rx: Receiver<HostEvent>,
    next_timer_id: u64,
    next_seq: u64,
    heap: BinaryHeap<Reverse<TimerHeapEntry>>,
    timers: HashMap<u64, TimerMeta>,
    cancelled: HashSet<u64>,
    ref_timers: usize,
    stdin_started: bool,
    stdin_refed: bool,
    stdin_eof: bool,
    next_child_id: u64,
    pub children: HashMap<u64, ChildControl>,
    active_net_handles: usize,
}

impl EventLoop {
    pub fn new() -> Self {
        let (tx, rx) = mpsc::channel();
        Self {
            tx,
            rx,
            next_timer_id: 1,
            next_seq: 1,
            heap: BinaryHeap::new(),
            timers: HashMap::new(),
            cancelled: HashSet::new(),
            ref_timers: 0,
            stdin_started: false,
            stdin_refed: false,
            stdin_eof: false,
            next_child_id: 1,
            children: HashMap::new(),
            active_net_handles: 0,
        }
    }

    pub fn reset(&mut self) {
        *self = Self::new();
    }

    pub fn sender(&self) -> Sender<HostEvent> {
        self.tx.clone()
    }

    pub fn schedule_timer(&mut self, delay_ms: u64, repeat: bool) -> u64 {
        const MAX_TIMER_DELAY_MS: u64 = i32::MAX as u64;
        let clamped_ms = delay_ms.min(MAX_TIMER_DELAY_MS);
        let id = self.next_timer_id;
        self.next_timer_id += 1;
        let seq = self.next_seq;
        self.next_seq += 1;
        let now = Instant::now();
        let deadline = now
            .checked_add(Duration::from_millis(clamped_ms))
            .unwrap_or(now);
        self.timers.insert(
            id,
            TimerMeta {
                interval_ms: if repeat { Some(clamped_ms.max(1)) } else { None },
                refed: true,
            },
        );
        self.ref_timers += 1;
        self.heap.push(Reverse(TimerHeapEntry { deadline, seq, id }));
        id
    }

    pub fn cancel_timer(&mut self, id: u64) {
        if let Some(meta) = self.timers.remove(&id) {
            if meta.refed {
                self.ref_timers = self.ref_timers.saturating_sub(1);
            }
            self.cancelled.insert(id);
        }
    }

    pub fn set_timer_ref(&mut self, id: u64, refed: bool) {
        if let Some(meta) = self.timers.get_mut(&id)
            && meta.refed != refed
        {
            meta.refed = refed;
            if refed {
                self.ref_timers += 1;
            } else {
                self.ref_timers = self.ref_timers.saturating_sub(1);
            }
        }
    }

    /// Pop all timers whose deadline is `<= now` (re-arming `setInterval` timers automatically).
    pub fn pop_due_timers(&mut self) -> Vec<u64> {
        let now = Instant::now();
        let mut due = Vec::new();
        while let Some(Reverse(top)) = self.heap.peek() {
            if top.deadline > now {
                break;
            }
            let Reverse(entry) = self.heap.pop().unwrap();
            if self.cancelled.remove(&entry.id) {
                continue;
            }
            let Some(meta) = self.timers.get(&entry.id) else {
                continue;
            };
            if let Some(ms) = meta.interval_ms {
                let seq = self.next_seq;
                self.next_seq += 1;
                let deadline = now
                    .checked_add(Duration::from_millis(ms.min(i32::MAX as u64)))
                    .unwrap_or(now);
                self.heap.push(Reverse(TimerHeapEntry {
                    deadline,
                    seq,
                    id: entry.id,
                }));
            } else {
                if meta.refed {
                    self.ref_timers = self.ref_timers.saturating_sub(1);
                }
                self.timers.remove(&entry.id);
            }
            due.push(entry.id);
        }
        due
    }

    pub fn next_timer_wait(&mut self) -> Option<Duration> {
        while let Some(Reverse(top)) = self.heap.peek() {
            if !self.timers.contains_key(&top.id) {
                let Reverse(e) = self.heap.pop().unwrap();
                self.cancelled.remove(&e.id);
                continue;
            }
            let now = Instant::now();
            return Some(top.deadline.saturating_duration_since(now));
        }
        None
    }

    /// Start the lazy incremental non-EOF `stdin` reader thread (reads chunks, never waits for EOF).
    pub fn start_stdin(&mut self) {
        if self.stdin_started {
            if !self.stdin_eof {
                self.stdin_refed = true;
            }
            return;
        }
        self.stdin_started = true;
        self.stdin_refed = true;
        let tx = self.tx.clone();
        thread::spawn(move || {
            let mut stdin = io::stdin();
            let mut buf = [0u8; 8192];
            loop {
                match stdin.read(&mut buf) {
                    Ok(0) => {
                        let _ = tx.send(HostEvent::StdinEof);
                        break;
                    }
                    Ok(n) => {
                        if tx.send(HostEvent::StdinChunk(buf[..n].to_vec())).is_err() {
                            break;
                        }
                    }
                    Err(ref e) if e.kind() == io::ErrorKind::Interrupted => continue,
                    Err(_) => {
                        let _ = tx.send(HostEvent::StdinEof);
                        break;
                    }
                }
            }
        });
    }

    pub fn set_stdin_ref(&mut self, refed: bool) {
        if !self.stdin_eof {
            self.stdin_refed = refed;
        }
    }

    pub fn mark_stdin_eof(&mut self) {
        self.stdin_eof = true;
        self.stdin_refed = false;
    }

    pub fn alloc_child_id(&mut self) -> u64 {
        let id = self.next_child_id;
        self.next_child_id += 1;
        id
    }

    pub fn inc_net(&mut self) {
        self.active_net_handles += 1;
    }

    pub fn dec_net(&mut self) {
        self.active_net_handles = self.active_net_handles.saturating_sub(1);
    }

    pub fn set_signal_watch(&mut self, sig: &str, active: bool) {
        let bit = match sig {
            "SIGINT" => 1usize,
            "SIGTERM" => 2usize,
            _ => return,
        };
        let prev = SIGNAL_WATCH_MASK.load(Ordering::Relaxed);
        let next = if active { prev | bit } else { prev & !bit };
        SIGNAL_WATCH_MASK.store(next, Ordering::Relaxed);
    }

    pub fn has_active_work(&self) -> bool {
        // Matching Node.js semantics, `process.on("SIGINT"|"SIGTERM")` does NOT ref the
        // event loop on its own — it intercepts signals while timers, stdin, children,
        // or network handles are active, and exits cleanly once real work finishes.
        self.ref_timers > 0
            || self.stdin_refed
            || !self.children.is_empty()
            || self.active_net_handles > 0
    }

    /// Reject `--snapshot` capture if any live timer, stdin stream, child, or net handle is open.
    pub fn check_snapshot_clean(&self) -> Result<(), String> {
        if !self.timers.is_empty()
            || self.stdin_started
            || !self.children.is_empty()
            || self.active_net_handles > 0
        {
            return Err(
                "cannot capture --snapshot while timers, stdin, child processes, or network requests are active"
                    .to_string(),
            );
        }
        Ok(())
    }

    /// Non-blocking drain of all currently queued `HostEvent`s.
    pub fn try_drain_events(&self) -> Vec<HostEvent> {
        let mut out = Vec::new();
        while let Ok(ev) = self.rx.try_recv() {
            out.push(ev);
        }
        out
    }

    /// Park until the next `HostEvent` arrives or the earliest timer deadline expires.
    pub fn wait_next(&mut self) -> Option<HostEvent> {
        let timeout = self.next_timer_wait().unwrap_or(Duration::from_millis(50));
        self.wait_next_bounded(timeout)
    }

    /// Park up to `min(max_wait, next_timer_wait)` for the next `HostEvent`.
    pub fn wait_next_bounded(&mut self, max_wait: Duration) -> Option<HostEvent> {
        let timeout = match self.next_timer_wait() {
            Some(t) => t.min(max_wait),
            None => max_wait,
        };
        match self.rx.recv_timeout(timeout) {
            Ok(ev) => Some(ev),
            Err(RecvTimeoutError::Timeout) | Err(RecvTimeoutError::Disconnected) => None,
        }
    }
}

impl Default for EventLoop {
    fn default() -> Self {
        Self::new()
    }
}

static SIGPIPE_IGNORED: AtomicBool = AtomicBool::new(false);
static SIGNAL_PIPE_WR: AtomicI32 = AtomicI32::new(-1);
static SIGNAL_WATCH_MASK: AtomicUsize = AtomicUsize::new(0);
static SIGNAL_TX: Mutex<Option<(Sender<HostEvent>, ibex_vm::InterruptHandle)>> = Mutex::new(None);

#[cfg(unix)]
extern "C" fn unix_signal_handler(sig: libc::c_int) {
    let fd = SIGNAL_PIPE_WR.load(Ordering::Relaxed);
    if fd >= 0 {
        let byte: u8 = if sig == libc::SIGINT { 1 } else { 2 };
        unsafe {
            let _ = libc::write(fd, &byte as *const u8 as *const libc::c_void, 1);
        }
    }
}

/// Ignore `SIGPIPE` on Unix so piped CLIs (`mycli | head -n 5`) receive `EPIPE` instead of aborting.
pub fn ignore_sigpipe_once() {
    if !SIGPIPE_IGNORED.swap(true, Ordering::Relaxed) {
        #[cfg(unix)]
        unsafe {
            libc::signal(libc::SIGPIPE, libc::SIG_IGN);
        }
    }
}

/// Wire Unix `SIGINT` / `SIGTERM` via an async-signal-safe self-pipe into `EventLoop` and `InterruptHandle`.
pub fn attach_signal_bridge(tx: Sender<HostEvent>, interrupt: ibex_vm::InterruptHandle) {
    *SIGNAL_TX.lock().unwrap() = Some((tx, interrupt));
    #[cfg(unix)]
    {
        if SIGNAL_PIPE_WR.load(Ordering::Relaxed) >= 0 {
            return;
        }
        let mut fds = [0i32; 2];
        if unsafe { libc::pipe(fds.as_mut_ptr()) } != 0 {
            return;
        }
        let (rd, wr) = (fds[0], fds[1]);
        unsafe {
            for fd in [rd, wr] {
                let fd_flags = libc::fcntl(fd, libc::F_GETFD);
                if fd_flags >= 0 {
                    libc::fcntl(fd, libc::F_SETFD, fd_flags | libc::FD_CLOEXEC);
                }
            }
            let flags = libc::fcntl(wr, libc::F_GETFL);
            if flags >= 0 {
                libc::fcntl(wr, libc::F_SETFL, flags | libc::O_NONBLOCK);
            }
        }
        if SIGNAL_PIPE_WR
            .compare_exchange(-1, wr, Ordering::SeqCst, Ordering::SeqCst)
            .is_err()
        {
            unsafe {
                libc::close(rd);
                libc::close(wr);
            }
            return;
        }
        unsafe {
            libc::signal(libc::SIGINT, unix_signal_handler as *const () as libc::sighandler_t);
            libc::signal(libc::SIGTERM, unix_signal_handler as *const () as libc::sighandler_t);
        }
        thread::spawn(move || {
            let mut buf = [0u8; 16];
            loop {
                let n = unsafe { libc::read(rd, buf.as_mut_ptr() as *mut libc::c_void, buf.len()) };
                if n <= 0 {
                    continue;
                }
                for &b in &buf[..n as usize] {
                    let (sig_name, bit, exit_code) = if b == 1 {
                        ("SIGINT", 1usize, 130)
                    } else {
                        ("SIGTERM", 2usize, 143)
                    };
                    let watched = (SIGNAL_WATCH_MASK.load(Ordering::Relaxed) & bit) != 0;
                    if let Some((ref tx, ref intr)) = *SIGNAL_TX.lock().unwrap() {
                        if watched {
                            let _ = tx.send(HostEvent::Signal(sig_name));
                        } else {
                            intr.request_abort();
                            crate::host::proc_ops::restore_tty_on_exit();
                            std::process::exit(exit_code);
                        }
                    }
                }
            }
        });
    }
}
