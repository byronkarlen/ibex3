//! Thread-pinned `VmPool` sharing an immutable `Arc<RealmTemplate>` over a bounded job
//! channel (`LLP 0014.001 §2.3` Option A — zero `unsafe impl Send for Vm`).
//!
//! Each worker thread owns its own `Vm` shell pinned permanently to that OS thread, resets
//! in place via `reset_from_template` (~33 µs, including automatic recovery from `oom_latched`),
//! and replaces the shell via `Vm::from_template` only if a terminal mid-GC `corrupt` fault occurs.
//!
//! @ref LLP 0014.002#24-agentsandbox-snippet-wrapping--vmpool — thread-pinned VmPool

use ibex_vm::{
    HostClock, HostConsole, InterruptHandle, RealmTemplate, Vm, VmConfig, VmError,
};
use std::sync::mpsc::{self, SyncSender};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

/// Bounded per-job execution request submitted to [`VmPool`].
pub struct PoolJob {
    pub ibc_bytes: Vec<u8>,
    pub fuel_budget: u64,
    pub timeout: Option<Duration>,
    pub now_ms: Option<i64>,
    pub interrupt: Option<InterruptHandle>,
    pub console: Option<HostConsole>,
}

/// Outcome of a single [`VmPool`] job execution.
#[derive(Debug)]
pub struct PoolJobOutcome {
    pub ok: bool,
    pub result_text: Option<String>,
    pub error: Option<String>,
    pub fuel_spent: u64,
}

struct WorkItem {
    job: PoolJob,
    reply: mpsc::Sender<PoolJobOutcome>,
}

/// Multi-threaded pool of thread-pinned `Vm` workers sharing one `Arc<RealmTemplate>`.
pub struct VmPool {
    tx: Option<SyncSender<WorkItem>>,
    workers: Vec<JoinHandle<()>>,
}

impl VmPool {
    /// Spawn `num_workers` OS threads, each owning a thread-pinned `Vm` initialized from `template`.
    pub fn new(
        template: Arc<RealmTemplate>,
        num_workers: usize,
        queue_bound: usize,
        max_heap_bytes: usize,
    ) -> Result<Self, VmError> {
        let n = num_workers.max(1);
        let bound = queue_bound.max(n);
        let (tx, rx) = mpsc::sync_channel::<WorkItem>(bound);
        let rx = Arc::new(Mutex::new(rx));
        let mut workers = Vec::with_capacity(n);

        let mut ready_rxs = Vec::with_capacity(n);

        for idx in 0..n {
            let tmpl = Arc::clone(&template);
            let rx_w = Arc::clone(&rx);
            let (ready_tx, ready_rx) = mpsc::channel::<Result<(), VmError>>();
            let builder = thread::Builder::new().name(format!("ibex-pool-{idx}"));
            let handle = builder
                .spawn(move || {
                    let make_cfg = || VmConfig {
                        max_heap_bytes,
                        ..VmConfig::default()
                    };
                    let mut vm = match Vm::from_template(&tmpl, make_cfg()) {
                        Ok(v) => {
                            let _ = ready_tx.send(Ok(()));
                            v
                        }
                        Err(e) => {
                            let _ = ready_tx.send(Err(e));
                            return;
                        }
                    };
                    loop {
                        let item = {
                            let guard = rx_w.lock().unwrap();
                            guard.recv()
                        };
                        let Ok(WorkItem { job, reply }) = item else {
                            break;
                        };
                        // Reset cleanly (recovering from oom_latched in place, or replacing corrupt shell).
                        if vm.heap.is_corrupt() {
                            match Vm::from_template(&tmpl, make_cfg()) {
                                Ok(fresh) => vm = fresh,
                                Err(e) => {
                                    let _ = reply.send(PoolJobOutcome {
                                        ok: false,
                                        result_text: None,
                                        error: Some(format!("pool shell rebuild failed: {e}")),
                                        fuel_spent: 0,
                                    });
                                    continue;
                                }
                            }
                        } else if let Err(e) = vm.reset_from_template(&tmpl) {
                            match Vm::from_template(&tmpl, make_cfg()) {
                                Ok(fresh) => vm = fresh,
                                Err(_) => {
                                    let _ = reply.send(PoolJobOutcome {
                                        ok: false,
                                        result_text: None,
                                        error: Some(format!("pool reset failed: {e}")),
                                        fuel_spent: 0,
                                    });
                                    continue;
                                }
                            }
                        }

                        vm.set_fuel_budget(job.fuel_budget);
                        vm.set_deadline(job.timeout.map(|d| std::time::Instant::now() + d));
                        vm.set_interrupt_handle(job.interrupt);
                        if let Some(ms) = job.now_ms {
                            vm.host_env_mut().clock = HostClock::Fixed(ms);
                            vm.host_env_mut().time_origin_ms = Some(ms as f64);
                        } else {
                            vm.host_env_mut().clock = HostClock::System;
                            vm.host_env_mut().time_origin_ms = None;
                        }
                        vm.host_env_mut().console = job.console;

                        let outcome = match vm.run_module(job.ibc_bytes) {
                            Ok(val) => PoolJobOutcome {
                                ok: true,
                                result_text: Some(ibex_vm::format_inspect(
                                    &vm,
                                    val,
                                    &ibex_vm::InspectFormatOptions::console(),
                                )),
                                error: None,
                                fuel_spent: vm.fuel_spent(),
                            },
                            Err(VmError::Thrown(_)) => PoolJobOutcome {
                                ok: false,
                                result_text: None,
                                error: Some(vm.inspect_pending_exception().format_with_stack()),
                                fuel_spent: vm.fuel_spent(),
                            },
                            Err(e) => PoolJobOutcome {
                                ok: false,
                                result_text: None,
                                error: Some(
                                    vm.last_stop_context()
                                        .map(|c| c.format_summary())
                                        .unwrap_or_else(|| e.to_string()),
                                ),
                                fuel_spent: vm.fuel_spent(),
                            },
                        };
                        vm.set_deadline(None);
                        vm.set_interrupt_handle(None);
                        vm.host_env_mut().console = None;
                        let _ = reply.send(outcome);
                    }
                })
                .map_err(|e| VmError::Internal(format!("failed to spawn pool thread: {e}")))?;
            workers.push(handle);
            ready_rxs.push(ready_rx);
        }

        let mut init_err: Option<VmError> = None;
        for rx in ready_rxs {
            match rx.recv() {
                Ok(Ok(())) => {}
                Ok(Err(e)) => {
                    if init_err.is_none() {
                        init_err = Some(e);
                    }
                }
                Err(_) => {
                    if init_err.is_none() {
                        init_err = Some(VmError::Internal(
                            "pool worker terminated during initialization".into(),
                        ));
                    }
                }
            }
        }
        if let Some(err) = init_err {
            drop(tx);
            for h in workers {
                let _ = h.join();
            }
            return Err(err);
        }

        Ok(Self {
            tx: Some(tx),
            workers,
        })
    }

    /// Submit one job to the pool and wait synchronously for its [`PoolJobOutcome`].
    pub fn execute(&self, job: PoolJob) -> Result<PoolJobOutcome, String> {
        let Some(ref tx) = self.tx else {
            return Err("VmPool is shut down".into());
        };
        let (reply_tx, reply_rx) = mpsc::channel();
        tx.send(WorkItem {
            job,
            reply: reply_tx,
        })
        .map_err(|_| "VmPool worker channel closed".to_owned())?;
        reply_rx
            .recv()
            .map_err(|_| "VmPool worker terminated without reply".to_owned())
    }
}

impl Drop for VmPool {
    fn drop(&mut self) {
        self.tx.take();
        for w in self.workers.drain(..) {
            let _ = w.join();
        }
    }
}
