//! Tool-enabled thread-pinned [`AgentPool`] for parallel speculative batch / `fork_batch`
//! execution (`LLP 0016.005 §2.1`), plus upgraded [`VmPool`].
//!
//! Each worker thread owns its own thread-pinned [`AgentSession`] (zero `unsafe impl Send for Vm`),
//! shares one immutable `Arc<RealmTemplate>` / [`Checkpoint`] and one `Arc<Mutex<CompileCache>>`,
//! defaults speculative branches to [`EffectMode::StageDryRun`] (preventing N× duplicate side
//! effects!), and derives a unique `session_id` and RNG seed per branch!
//!
//! @ref LLP 0016.005#21-tool-enabled-agentpool--safe-fork_batch-cratesibex-agentsrcpoolrs — AgentPool & safe fork_batch

use crate::json::JsonValue;
use crate::sandbox::{
    AgentError, AgentSandboxConfig, AgentTurnReport, PreparedTurn, TurnOptions,
};
use crate::session::{AgentSession, Checkpoint};
use crate::snippet::CompileCache;
use crate::tools::{EffectMode, TaskBudget, ToolRegistry};
use ibex_vm::{HostClock, HostConsole, InterruptHandle, RealmTemplate, Vm, VmConfig, VmError};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, SyncSender};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

const WORKER_STACK_BYTES: usize = 4 * 1024 * 1024;

/// Policy governing side effects and budgets across parallel speculative branches.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum BranchEffectPolicy {
    /// Default safe mode: `Effect`/`Idempotent` tools are staged without executing live!
    #[default]
    StageDryRun,
    /// Forbid `Effect` tools completely (throwing `CAP_DENIED`).
    ForbidEffects,
    /// Explicit opt-in: allow live writes across branches (each branch still gets a unique
    /// `session_id` and RNG seed so idempotency keys never collide).
    AllowLiveEffects,
}

/// One candidate branch submitted to [`AgentPool::eval_batch`] or [`AgentSession::fork_batch`].
#[derive(Clone)]
pub struct BranchSpec {
    pub source: String,
    pub filename: String,
    pub input: Option<JsonValue>,
    pub prepared: Option<PreparedTurn>,
    pub capture_checkpoint: bool,
    pub effect_policy: BranchEffectPolicy,
    /// Optional per-branch fuel override (defaults to pool/session config `fuel_budget`).
    pub fuel_budget: Option<u64>,
}

impl BranchSpec {
    pub fn new(source: impl Into<String>, filename: impl Into<String>) -> Self {
        Self {
            source: source.into(),
            filename: filename.into(),
            input: None,
            prepared: None,
            capture_checkpoint: false,
            effect_policy: BranchEffectPolicy::StageDryRun,
            fuel_budget: None,
        }
    }

    pub fn with_checkpoint(mut self) -> Self {
        self.capture_checkpoint = true;
        self
    }

    pub fn with_input(mut self, input: JsonValue) -> Self {
        self.input = Some(input);
        self
    }

    pub fn with_effect_policy(mut self, policy: BranchEffectPolicy) -> Self {
        self.effect_policy = policy;
        self
    }
}

/// Result of evaluating one parallel branch, including its derived branch identity and optional
/// post-branch [`Checkpoint`] ready for `AgentSession::adopt_checkpoint`.
pub struct BranchOutcome {
    pub branch_index: usize,
    pub branch_session_id: String,
    pub report: AgentTurnReport,
    pub checkpoint: Option<Checkpoint>,
}

struct AgentPoolTask {
    batch_id: u64,
    branch_index: usize,
    base_checkpoint: Option<Checkpoint>,
    spec: BranchSpec,
    shared_budget: Option<Arc<TaskBudget>>,
    reply: mpsc::Sender<BranchOutcome>,
}

/// Multi-threaded tool-enabled pool of thread-pinned [`AgentSession`] workers sharing an
/// immutable base [`Checkpoint`], `ToolRegistry`, and `CompileCache`.
pub struct AgentPool {
    tx: Option<SyncSender<AgentPoolTask>>,
    workers: Vec<JoinHandle<()>>,
    batch_counter: AtomicU64,
}

impl AgentPool {
    /// Spawn `num_workers` pinned threads initialized from `registry` + `config`, propagating
    /// any startup failure synchronously to the caller!
    pub fn new(
        registry: ToolRegistry,
        config: AgentSandboxConfig,
        num_workers: usize,
        queue_bound: usize,
    ) -> Result<Self, AgentError> {
        let mut bootstrap = AgentSession::new(
            registry.clone(),
            config.clone(),
            Arc::new(TaskBudget::default()),
        )?;
        let base_ckpt = bootstrap.checkpoint()?;
        let shared_cache = Arc::new(Mutex::new(CompileCache::new(config.compile_cache_capacity)));
        Self::from_checkpoint(base_ckpt, registry, config, shared_cache, num_workers, queue_bound)
    }

    /// Spawn `num_workers` pinned threads initialized from an existing [`Checkpoint`] and shared
    /// [`CompileCache`].
    pub fn from_checkpoint(
        base_checkpoint: Checkpoint,
        registry: ToolRegistry,
        config: AgentSandboxConfig,
        shared_cache: Arc<Mutex<CompileCache>>,
        num_workers: usize,
        queue_bound: usize,
    ) -> Result<Self, AgentError> {
        let n = num_workers.clamp(1, 32);
        let bound = queue_bound.max(n);
        let (tx, rx) = mpsc::sync_channel::<AgentPoolTask>(bound);
        let rx = Arc::new(Mutex::new(rx));
        let mut workers = Vec::with_capacity(n);

        for idx in 0..n {
            let ckpt0 = base_checkpoint.clone();
            let reg0 = registry.clone();
            let cfg0 = config.clone();
            let cache0 = Arc::clone(&shared_cache);
            let rx_w = Arc::clone(&rx);
            let (ready_tx, ready_rx) = mpsc::channel::<Result<(), String>>();

            let handle = thread::Builder::new()
                .name(format!("ibex-agent-pool-{idx}"))
                .stack_size(WORKER_STACK_BYTES)
                .spawn(move || {
                    let mut sess = match AgentSession::from_checkpoint_with_cache(
                        &ckpt0,
                        reg0.clone(),
                        cfg0.clone(),
                        Arc::new(TaskBudget::default()),
                        Arc::clone(&cache0),
                    ) {
                        Ok(s) => {
                            let _ = ready_tx.send(Ok(()));
                            s
                        }
                        Err(e) => {
                            let _ = ready_tx.send(Err(e.to_string()));
                            return;
                        }
                    };
                    loop {
                        let task = {
                            let guard = rx_w.lock().unwrap();
                            guard.recv()
                        };
                        let Ok(task) = task else { break };
                        let mut branch_ckpt = task.base_checkpoint.unwrap_or_else(|| ckpt0.clone());
                        let branch_sid = format!(
                            "{}#b{}-branch-{}",
                            cfg0.session_id, task.batch_id, task.branch_index
                        );
                        let derived_seed = crate::replay::sha256_hex(
                            format!(
                                "{:016x}|{}|{}|{}",
                                branch_ckpt.rng_state, branch_sid, task.batch_id, task.branch_index
                            )
                            .as_bytes(),
                        );
                        let seed_u64 = u64::from_str_radix(&derived_seed[..16], 16)
                            .unwrap_or(branch_ckpt.rng_state ^ (task.branch_index as u64 + 1))
                            .max(1);
                        branch_ckpt.rng_state = seed_u64;

                        let branch_fuel = task.spec.fuel_budget.unwrap_or(cfg0.fuel_budget);
                        let budget = task
                            .shared_budget
                            .unwrap_or_else(|| Arc::new(TaskBudget::default()));
                        // Fast zero-mmap branch rebind: resets heap, taint_mask, task_budget,
                        // session_id, fuel_budget, and artifacts cleanly while keeping `cache0`!
                        if let Err(e) = sess.rebind_for_pool_branch(
                            &branch_ckpt,
                            branch_sid.clone(),
                            branch_fuel,
                            budget,
                        ) {
                            let _ = task.reply.send(BranchOutcome {
                                branch_index: task.branch_index,
                                branch_session_id: branch_sid,
                                report: make_pool_err_report(e.to_string()),
                                checkpoint: None,
                            });
                            continue;
                        }

                        let mode = match task.spec.effect_policy {
                            BranchEffectPolicy::StageDryRun => crate::tools::EffectMode::StageDryRun,
                            BranchEffectPolicy::ForbidEffects => crate::tools::EffectMode::Forbid,
                            BranchEffectPolicy::AllowLiveEffects => crate::tools::EffectMode::Allow,
                        };
                        let opts = TurnOptions {
                            input: task.spec.input,
                            ..TurnOptions::default()
                        };
                        let report = if let Some(ref prep) = task.spec.prepared {
                            sess.eval_prepared_with_mode(prep, mode, opts)
                        } else {
                            sess.eval_with_mode(&task.spec.source, &task.spec.filename, mode, opts)
                        };

                        let post_ckpt = if task.spec.capture_checkpoint && report.ok {
                            sess.checkpoint().ok()
                        } else {
                            None
                        };
                        let _ = task.reply.send(BranchOutcome {
                            branch_index: task.branch_index,
                            branch_session_id: branch_sid,
                            report,
                            checkpoint: post_ckpt,
                        });
                    }
                })
                .map_err(|e| AgentError::InvalidConfig(format!("failed to spawn pool worker: {e}")))?;

            match ready_rx.recv() {
                Ok(Ok(())) => workers.push(handle),
                Ok(Err(msg)) => {
                    let _ = handle.join();
                    return Err(AgentError::InvalidConfig(format!(
                        "pool worker {idx} startup failed: {msg}"
                    )));
                }
                Err(_) => {
                    let _ = handle.join();
                    return Err(AgentError::InvalidConfig(format!(
                        "pool worker {idx} terminated during startup"
                    )));
                }
            }
        }
        Ok(Self {
            tx: Some(tx),
            workers,
            batch_counter: AtomicU64::new(0),
        })
    }

    /// Execute `branches` in parallel, preserving exact input index ordering in the returned `Vec`.
    pub fn eval_batch(
        &self,
        branches: Vec<BranchSpec>,
        shared_budget: Option<Arc<TaskBudget>>,
    ) -> Vec<BranchOutcome> {
        let Some(tx) = self.tx.as_ref() else {
            return Vec::new();
        };
        let batch_id = self.batch_counter.fetch_add(1, Ordering::Relaxed) + 1;
        let mut receivers = Vec::with_capacity(branches.len());
        for (idx, spec) in branches.into_iter().enumerate() {
            let (rtx, rrx) = mpsc::channel();
            let send_res = tx.send(AgentPoolTask {
                batch_id,
                branch_index: idx,
                base_checkpoint: None,
                spec,
                shared_budget: shared_budget.clone(),
                reply: rtx,
            });
            if send_res.is_ok() {
                receivers.push((idx, rrx));
            }
        }
        let mut results = Vec::with_capacity(receivers.len());
        for (idx, rrx) in receivers {
            match rrx.recv() {
                Ok(out) => results.push(out),
                Err(_) => results.push(BranchOutcome {
                    branch_index: idx,
                    branch_session_id: format!("branch-{idx}"),
                    report: make_pool_err_report("pool worker channel closed".into()),
                    checkpoint: None,
                }),
            }
        }
        results.sort_by_key(|o| o.branch_index);
        results
    }
}

impl Drop for AgentPool {
    fn drop(&mut self) {
        self.tx.take();
        for w in self.workers.drain(..) {
            let _ = w.join();
        }
    }
}

impl AgentSession {
    /// Capture ONE `Arc<RealmTemplate>` [`Checkpoint`] of the live session and evaluate `branches`
    /// in parallel across `num_workers` threads (`LLP 0016.005 §2.1`).
    ///
    /// Every branch defaults to [`BranchEffectPolicy::StageDryRun`] (preventing N× duplicate
    /// writes), receives a unique `session_id` + derived RNG seed, and can optionally return its
    /// post-branch [`Checkpoint`] to adopt via [`AgentSession::adopt_checkpoint`].
    pub fn fork_batch(
        &mut self,
        branches: Vec<BranchSpec>,
        num_workers: usize,
        share_task_budget: bool,
    ) -> Result<Vec<BranchOutcome>, AgentError> {
        let base_ckpt = self.checkpoint()?;
        let fork_id = self.next_fork_batch_id();
        let mut pool_cfg = self.config().clone();
        pool_cfg.session_id = format!("{}#fork-{}", pool_cfg.session_id, fork_id);
        let shared_cache = Arc::new(Mutex::new(CompileCache::new(
            pool_cfg.compile_cache_capacity,
        )));
        let pool = AgentPool::from_checkpoint(
            base_ckpt,
            self.registry().clone(),
            pool_cfg,
            shared_cache,
            num_workers.clamp(1, branches.len().max(1)),
            branches.len().max(1),
        )?;
        let budget = if share_task_budget {
            Some(self.task_budget())
        } else {
            None
        };
        Ok(pool.eval_batch(branches, budget))
    }
}

fn make_pool_err_report(msg: String) -> AgentTurnReport {
    AgentTurnReport {
        ok: false,
        result_json: None,
        result_summary: None,
        result_replay: None,
        result_artifact_id: None,
        logs: Vec::new(),
        logs_truncated: false,
        tool_calls: Vec::new(),
        staged_effects: Vec::new(),
        effect_ledger: Default::default(),
        manifest: None,
        preflight_diagnostics: Vec::new(),
        unhandled_rejections: Vec::new(),
        cancelled_dangling_calls: 0,
        fuel_spent: 0,
        heap_charged_bytes: 0,
        taint_mask: 0,
        error: Some(crate::sandbox::TurnError {
            kind: "pool_error".into(),
            message: msg,
            diagnostics: Vec::new(),
            thrown: None,
            stop_context: None,
        }),
        hint: None,
        trace: None,
        rendered: None,
    }
}

// ── Upgraded VmPool (preserving low-level raw-bytecode pool with Web Core external natives!) ──

/// Bounded per-job raw bytecode execution request submitted to [`VmPool`].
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

/// Low-level multi-threaded pool of thread-pinned `Vm` workers sharing one `Arc<RealmTemplate>`.
/// For tool-bearing sandboxes (`CapSlot` preludes), use [`AgentPool`] instead.
pub struct VmPool {
    tx: Option<SyncSender<WorkItem>>,
    workers: Vec<JoinHandle<()>>,
}

impl VmPool {
    pub fn new(
        template: Arc<RealmTemplate>,
        num_workers: usize,
        queue_bound: usize,
        max_heap_bytes: usize,
    ) -> Result<Self, VmError> {
        Self::new_with_hardened_va(
            template,
            num_workers,
            queue_bound,
            max_heap_bytes,
            cfg!(all(unix, target_pointer_width = "64", not(target_os = "ios"))),
        )
    }

    /// Spawn `num_workers` OS threads with explicit control over 44 GiB `hardened_va_cage` mode.
    pub fn new_with_hardened_va(
        template: Arc<RealmTemplate>,
        num_workers: usize,
        queue_bound: usize,
        max_heap_bytes: usize,
        hardened_va_cage: bool,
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
            let handle = thread::Builder::new()
                .name(format!("ibex-pool-{idx}"))
                .stack_size(WORKER_STACK_BYTES)
                .spawn(move || {
                    let make_cfg = || VmConfig {
                        max_heap_bytes,
                        hardened_va_cage,
                        external_natives: crate::web_core::agent_external_natives(
                            &crate::web_core::WebCoreProfile::default(),
                        ),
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
                        let _ = reply.send(outcome);
                    }
                })
                .map_err(|e| VmError::Internal(format!("failed to spawn pool worker: {e}")))?;
            workers.push(handle);
            ready_rxs.push(ready_rx);
        }

        let mut init_err: Option<VmError> = None;
        for (idx, rx) in ready_rxs.into_iter().enumerate() {
            match rx.recv() {
                Ok(Ok(())) => {}
                Ok(Err(e)) => {
                    if init_err.is_none() {
                        init_err = Some(e);
                    }
                }
                Err(_) => {
                    if init_err.is_none() {
                        init_err = Some(VmError::Internal(format!(
                            "pool worker {idx} exited during startup"
                        )));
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

    pub fn submit(&self, job: PoolJob) -> Result<PoolJobOutcome, VmError> {
        let tx = self
            .tx
            .as_ref()
            .ok_or_else(|| VmError::Internal("VmPool has shut down".into()))?;
        let (reply_tx, reply_rx) = mpsc::channel();
        tx.send(WorkItem {
            job,
            reply: reply_tx,
        })
        .map_err(|_| VmError::Internal("VmPool worker queue disconnected".into()))?;
        reply_rx
            .recv()
            .map_err(|_| VmError::Internal("VmPool worker dropped job".into()))
    }

    pub fn worker_count(&self) -> usize {
        self.workers.len()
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

#[allow(dead_code)]
fn _keep_effect_mode(_: EffectMode) {}
