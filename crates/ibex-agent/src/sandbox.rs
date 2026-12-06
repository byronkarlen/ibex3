//! Code Mode `AgentSandbox`, stateful `AgentSession`, quiescent `Checkpoint`/`rollback`/`fork`,
//! dry-run `plan()`, content-addressed `.ibc` compile cache, and lossless `ReplayBundle`
//! recording & offline replay (`LLP 0014.002` & `LLP 0014.003`).
//!
//! @ref LLP 0014.002#24-agentsandbox-snippet-wrapping--vmpool — AgentSandbox & AgentSession
//! @ref LLP 0014.003#21-quiescent-checkpoints-honest-heap-rollback--dry-run-plan — Checkpoint, rollback, fork & plan

use crate::driver::{
    DEFAULT_MAX_VIRTUAL_ADVANCE_MS, PromisePoll, TurnDriver, drive_timers_and_microtasks,
    poll_promise, with_active_driver_scope,
};
use crate::json::{JsonValue, js_to_json};
use crate::replay::{
    MAX_REPLAY_FUEL_BUDGET, MAX_REPLAY_HEAP_BYTES, REPLAY_FORMAT_VERSION, ReplayBundle,
    ReplayEvent, ReplayValue, sha256_hex,
};
use crate::tools::{
    EffectClass, EffectMode, StagedEffect, TaskBudget, ToolCallRecord, ToolError, ToolMeta,
    ToolOutcome, ToolRegistry, ToolRuntimeState,
};
use ibex_compile::{
    AdmitPolicy, CompileError, CompileLimits, CompileOptions, compile_module_with_exports,
};
use ibex_value::Value;
use ibex_vm::{
    CapSlot, ConsoleLevel, HostConsole, HostEnv, HostRng, InterruptHandle, RealmTemplate,
    StopContext, StopReason, ThrownReport, Vm, VmConfig, VmError, restore_snapshot_with_caps,
    save_snapshot_with_prelude_caps, summarize_value_shape,
};
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const MAX_LOG_ENTRIES: usize = 512;
const MAX_LOG_BYTES: usize = 256 * 1024;
const DEFAULT_COMPILE_CACHE_CAP: usize = 64;
const MAX_COMPILE_CACHE_BYTES: usize = 16 * 1024 * 1024;
const REDACTED_TAINTED_MARKER: &str = "[REDACTED:TAINTED]";

/// Host-supplied secret redaction hook applied to captured logs, replay errors, and tool outputs.
#[derive(Clone)]
pub struct SecretRedactor(pub Arc<dyn Fn(&str) -> String + Send + Sync>);

impl SecretRedactor {
    pub fn new(f: impl Fn(&str) -> String + Send + Sync + 'static) -> Self {
        Self(Arc::new(f))
    }

    pub fn redact(&self, s: &str) -> String {
        (self.0)(s)
    }
}

impl fmt::Debug for SecretRedactor {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SecretRedactor(<fn>)")
    }
}

/// Resource ceilings enforced by [`AgentSandbox::replay_with_limits`].
#[derive(Clone, Copy, Debug)]
pub struct ReplayLimits {
    pub max_heap_bytes: usize,
    pub max_fuel_budget: u64,
    pub timeout: Option<Duration>,
}

impl Default for ReplayLimits {
    fn default() -> Self {
        Self {
            max_heap_bytes: MAX_REPLAY_HEAP_BYTES,
            max_fuel_budget: MAX_REPLAY_FUEL_BUDGET,
            timeout: Some(Duration::from_secs(10)),
        }
    }
}

/// Configuration for [`AgentSandbox`] and [`AgentSession`].
#[derive(Clone, Debug)]
pub struct AgentSandboxConfig {
    pub max_heap_bytes: usize,
    pub fuel_budget: u64,
    pub timeout: Option<Duration>,
    pub initial_now_ms: i64,
    pub tz_offset_minutes: i32,
    pub seed: u64,
    pub enable_virtual_timers: bool,
    pub max_virtual_advance_ms: i64,
    pub is_typescript: bool,
    pub compile_limits: CompileLimits,
    pub admit_policy: Option<AdmitPolicy>,
    pub compile_cache_capacity: usize,
    /// When `false` (default), tainted tool outputs and tainted final results are redacted in `ReplayBundle`.
    pub record_tainted_outputs: bool,
    /// Optional secret redactor applied to console logs and `ReplayBundle` text payloads.
    pub secret_redactor: Option<SecretRedactor>,
}

impl Default for AgentSandboxConfig {
    fn default() -> Self {
        Self {
            max_heap_bytes: 32 * 1024 * 1024,
            fuel_budget: 2_000_000,
            timeout: Some(Duration::from_secs(5)),
            initial_now_ms: 1_700_000_000_000,
            tz_offset_minutes: 0,
            seed: 0x9e37_79b9_7f4a_7c15,
            enable_virtual_timers: true,
            max_virtual_advance_ms: DEFAULT_MAX_VIRTUAL_ADVANCE_MS,
            is_typescript: true,
            compile_limits: CompileLimits::default(),
            admit_policy: None,
            compile_cache_capacity: DEFAULT_COMPILE_CACHE_CAP,
            record_tainted_outputs: false,
            secret_redactor: None,
        }
    }
}

/// Captured console / print log line from a turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentLogEntry {
    pub level: ConsoleLevel,
    pub message: String,
}

/// Structured error produced by a turn.
#[derive(Clone, Debug)]
pub enum TurnError {
    Compile(CompileError),
    Thrown(ThrownReport),
    Stop(StopContext),
    UnhandledRejections {
        reports: Vec<ThrownReport>,
        overflow: usize,
    },
    Internal(String),
}

impl TurnError {
    pub fn summary(&self) -> String {
        match self {
            Self::Compile(e) => e.message.clone(),
            Self::Thrown(t) => t.format_with_stack(),
            Self::Stop(s) => s.format_summary(),
            Self::UnhandledRejections { reports, overflow } => {
                let first = reports
                    .first()
                    .map(|r| r.format_with_stack())
                    .unwrap_or_else(|| "unhandled promise rejection".to_owned());
                if *overflow > 0 {
                    format!("unhandled promise rejection: {first} (+{overflow} overflow)")
                } else {
                    format!("unhandled promise rejection: {first}")
                }
            }
            Self::Internal(m) => m.clone(),
        }
    }
}

/// Errors returned by sandbox/session lifecycle operations (`checkpoint`, `rollback`, `fork`, `replay`).
#[derive(Clone, Debug)]
pub enum AgentError {
    NotQuiescent(String),
    Vm(String),
    Replay(String),
    Policy(String),
}

impl fmt::Display for AgentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotQuiescent(m) => write!(f, "session is not quiescent: {m}"),
            Self::Vm(m) => write!(f, "vm error: {m}"),
            Self::Replay(m) => write!(f, "replay error: {m}"),
            Self::Policy(m) => write!(f, "policy error: {m}"),
        }
    }
}

impl std::error::Error for AgentError {}

/// Complete structured report for one agent code-execution turn.
#[derive(Clone, Debug)]
pub struct AgentTurnReport {
    pub ok: bool,
    pub exit_code: i32,
    pub result_summary: Option<String>,
    pub result_json: Option<JsonValue>,
    pub result_replay: Option<ReplayValue>,
    pub error: Option<TurnError>,
    pub logs: Vec<AgentLogEntry>,
    pub logs_truncated: bool,
    pub fuel_spent: u64,
    pub elapsed_ms: f64,
    pub taint_mask: u64,
    pub tool_calls: Vec<ToolCallRecord>,
    pub staged_effects: Vec<StagedEffect>,
    pub replay: Option<ReplayBundle>,
}

/// Quiescent turn-boundary session checkpoint (`IBS0` v10 + virtual clock + taint + prelude cap slots).
/// Intentionally omits [`TaskBudget`] so rollbacks can never refund task-wide quotas.
#[derive(Clone, Debug)]
pub struct Checkpoint {
    pub label: String,
    pub snapshot_bytes: Vec<u8>,
    pub cap_slots: Vec<(String, CapSlot)>,
    pub now_ms: i64,
    pub driver_initial_ms: i64,
    pub next_timer_id: u32,
    pub taint_mask: u64,
    pub rng_state: u64,
}

/// Dry-run output returned by [`AgentSession::plan`].
#[derive(Clone, Debug)]
pub struct IntendedEffectPlan {
    pub report: AgentTurnReport,
    pub staged_effects: Vec<StagedEffect>,
}

#[derive(Default)]
struct LogSinkInner {
    entries: Vec<AgentLogEntry>,
    bytes: usize,
    truncated: bool,
}

#[derive(Clone, Default)]
struct LogSink(Arc<Mutex<LogSinkInner>>);

impl LogSink {
    fn clear(&self) {
        let mut g = self.0.lock().unwrap();
        g.entries.clear();
        g.bytes = 0;
        g.truncated = false;
    }

    fn host_console(&self, redactor: Option<SecretRedactor>) -> HostConsole {
        let inner = Arc::clone(&self.0);
        HostConsole::new(move |level, raw_msg| {
            let redacted_owned;
            let msg = if let Some(ref red) = redactor {
                redacted_owned = red.redact(raw_msg);
                redacted_owned.as_str()
            } else {
                raw_msg
            };
            let mut g = inner.lock().unwrap();
            if g.entries.len() >= MAX_LOG_ENTRIES || g.bytes >= MAX_LOG_BYTES {
                g.truncated = true;
                return;
            }
            let rem = MAX_LOG_BYTES - g.bytes;
            let stored = if msg.len() > rem {
                g.truncated = true;
                let mut cut = rem;
                while cut > 0 && !msg.is_char_boundary(cut) {
                    cut -= 1;
                }
                msg[..cut].to_owned()
            } else {
                msg.to_owned()
            };
            g.bytes += stored.len();
            g.entries.push(AgentLogEntry {
                level,
                message: stored,
            });
        })
    }

    fn drain(&self) -> (Vec<AgentLogEntry>, bool) {
        let mut g = self.0.lock().unwrap();
        let entries = core::mem::take(&mut g.entries);
        let trunc = g.truncated;
        g.bytes = 0;
        g.truncated = false;
        (entries, trunc)
    }
}

/// Content-addressed FIFO-evicting `.ibc` bytecode cache bounded by entry count AND total bytes.
struct CompileCache {
    cap: usize,
    max_bytes: usize,
    total_bytes: usize,
    order: VecDeque<String>,
    map: HashMap<String, Vec<u8>>,
}

impl CompileCache {
    fn new(cap: usize) -> Self {
        Self {
            cap,
            max_bytes: MAX_COMPILE_CACHE_BYTES,
            total_bytes: 0,
            order: VecDeque::new(),
            map: HashMap::new(),
        }
    }

    fn get_or_compile(
        &mut self,
        source: &str,
        filename: &str,
        cfg: &AgentSandboxConfig,
    ) -> Result<Vec<u8>, CompileError> {
        let key = format!(
            "{}:{}:{}:{}",
            sha256_hex(source.as_bytes()),
            filename,
            cfg.is_typescript,
            cfg.admit_policy.is_some()
        );
        if self.cap > 0
            && let Some(cached) = self.map.get(&key)
        {
            return Ok(cached.clone());
        }
        let bytes = compile_agent_snippet(source, filename, cfg)?;
        if self.cap > 0 && bytes.len() <= self.max_bytes {
            while (self.order.len() >= self.cap
                || self.total_bytes.saturating_add(bytes.len()) > self.max_bytes)
                && let Some(old) = self.order.pop_front()
            {
                if let Some(removed) = self.map.remove(&old) {
                    self.total_bytes = self.total_bytes.saturating_sub(removed.len());
                }
            }
            self.total_bytes = self.total_bytes.saturating_add(bytes.len());
            self.order.push_back(key.clone());
            self.map.insert(key, bytes.clone());
        }
        Ok(bytes)
    }
}

/// Compile a user agent snippet into a private ES module exporting the turn's `Promise` as its
/// `default` export (`return_module_namespace: true`) — zero `globalThis` pollution, immune to
/// guest `globalThis` tampering, and 1-based line numbers preserved!
pub fn compile_agent_snippet(
    source: &str,
    filename: &str,
    cfg: &AgentSandboxConfig,
) -> Result<Vec<u8>, CompileError> {
    let opts = CompileOptions {
        is_typescript: cfg.is_typescript,
        is_script: false,
        filename: filename.to_owned(),
        return_module_namespace: true,
        admit_policy: cfg.admit_policy.clone(),
        limits: cfg.compile_limits.clone(),
        ..CompileOptions::default()
    };
    let trimmed = source.trim();
    // Single-expression convenience: try `return (<expr>)` when source has no semicolons/newlines/return.
    let try_expr = !trimmed.is_empty()
        && !trimmed.contains('\n')
        && !trimmed.contains(';')
        && !trimmed.starts_with("return ")
        && !trimmed.starts_with("throw ")
        && !trimmed.starts_with("const ")
        && !trimmed.starts_with("let ")
        && !trimmed.starts_with("var ")
        && !trimmed.starts_with("function ")
        && !trimmed.starts_with("class ")
        && !trimmed.starts_with("for ")
        && !trimmed.starts_with("while ")
        && !trimmed.starts_with("if ");
    if try_expr {
        let expr_wrapped = format!("export default (async () => {{ return ({trimmed}); }})();");
        if let Ok(bytes) = compile_module_with_exports(&expr_wrapped, &opts) {
            return Ok(bytes);
        }
    }
    // Keep opening wrapper on line 1 with zero extra newline so user line 1 == line 1!
    let stmt_wrapped = format!("export default (async () => {{{source}\n}})();");
    compile_module_with_exports(&stmt_wrapped, &opts)
}

/// Extract the exported `default` Promise from a `compile_agent_snippet` module namespace object
/// safely under `RootScope`.
pub fn extract_turn_promise(vm: &mut Vm, ns_val: Value) -> Value {
    let mut scope = vm.root_scope();
    let h_ns = scope.root(ns_val);
    let atom = scope.vm().roots.atoms.intern("default");
    let ns_live = scope.get(h_ns);
    ibex_vm::object::get_prop_by_atom(scope.vm(), ns_live, atom)
}

type SharedReplaySink = Arc<Mutex<Option<Arc<Mutex<Vec<ReplayEvent>>>>>>;

fn normalize_seed(seed: u64) -> u64 {
    if seed == 0 {
        0x9e37_79b9_7f4a_7c15
    } else {
        seed
    }
}

fn make_tracked_rng(state: Arc<AtomicU64>, replay_sink: SharedReplaySink) -> HostRng {
    HostRng::from_next_u64(move || {
        let mut x = state.load(Ordering::Relaxed);
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        state.store(x, Ordering::Relaxed);
        if let Some(ref rec) = *replay_sink.lock().unwrap() {
            rec.lock().unwrap().push(ReplayEvent::RngDraw { word: x });
        }
        x
    })
}

fn classify_turn_error(vm: &Vm, err: &VmError) -> (i32, TurnError) {
    match err {
        VmError::Thrown(_) => {
            let rep = vm.inspect_pending_exception();
            let code = if rep.is_cap_denied() { 6 } else { 1 };
            (code, TurnError::Thrown(rep))
        }
        VmError::BudgetExceeded => {
            if let Some(ctx) = vm.last_stop_context() {
                let code = match ctx.reason {
                    StopReason::DeadlineExceeded | StopReason::Interrupted => 4,
                    _ => 3,
                };
                (code, TurnError::Stop(ctx.clone()))
            } else {
                let code = if vm.timed_out() || vm.interrupted_abort() {
                    4
                } else {
                    3
                };
                (code, TurnError::Internal(err.to_string()))
            }
        }
        VmError::OutOfMemory => {
            if let Some(ctx) = vm.last_stop_context() {
                (5, TurnError::Stop(ctx.clone()))
            } else {
                (5, TurnError::Internal(err.to_string()))
            }
        }
        other => (2, TurnError::Internal(other.to_string())),
    }
}

/// Stateful multi-turn agent JS/TS session supporting persistent heap globals, JSON Schema tools,
/// deterministic virtual timers, quiescent `checkpoint`/`rollback`/`fork`, and dry-run `plan()`.
pub struct AgentSession {
    vm: Vm,
    config: AgentSandboxConfig,
    registry: ToolRegistry,
    tool_state: Arc<Mutex<ToolRuntimeState>>,
    cap_slots: Vec<(String, CapSlot)>,
    driver: TurnDriver,
    logs: LogSink,
    cache: CompileCache,
    task_budget: Arc<TaskBudget>,
    interrupt: Option<InterruptHandle>,
    rng_state: Arc<AtomicU64>,
    rng_replay_sink: SharedReplaySink,
}

impl AgentSession {
    /// Boot a fresh locked-down agent session with all tools installed under frozen `globalThis.tools`.
    pub fn new(
        config: AgentSandboxConfig,
        registry: ToolRegistry,
        task_budget: Arc<TaskBudget>,
    ) -> Result<Self, AgentError> {
        let logs = LogSink::default();
        let driver = TurnDriver::new(config.initial_now_ms, config.max_virtual_advance_ms);
        let init_seed = normalize_seed(config.seed);
        let rng_state = Arc::new(AtomicU64::new(init_seed));
        let rng_replay_sink: SharedReplaySink = Arc::new(Mutex::new(None));
        let rng = make_tracked_rng(Arc::clone(&rng_state), Arc::clone(&rng_replay_sink));
        let vm_cfg = VmConfig {
            max_heap_bytes: config.max_heap_bytes,
            fuel_budget: u64::MAX,
            lockdown: false,
            allow_eval: false,
            host_env: HostEnv {
                clock: driver.host_clock(),
                time_origin_ms: Some(config.initial_now_ms as f64),
                tz_offset_minutes: config.tz_offset_minutes,
                rng: Some(rng),
                console: Some(logs.host_console(config.secret_redactor.clone())),
                ..HostEnv::default()
            },
            external_natives: vec![TurnDriver::external_native_entry()],
            ..VmConfig::default()
        };
        let mut vm = Vm::new(vm_cfg).map_err(|e| AgentError::Vm(e.to_string()))?;
        vm.rng_state = init_seed;
        if config.enable_virtual_timers {
            TurnDriver::install_globals(&mut vm).map_err(|e| AgentError::Vm(e.to_string()))?;
        }
        let mut init_tool_state = ToolRuntimeState::new(Arc::clone(&task_budget));
        init_tool_state.record_tainted_outputs = config.record_tainted_outputs;
        init_tool_state.secret_redactor = config.secret_redactor.as_ref().map(|r| Arc::clone(&r.0));
        let tool_state = Arc::new(Mutex::new(init_tool_state));
        let cap_slots = registry
            .install_into_vm(&mut vm, Arc::clone(&tool_state))
            .map_err(|e| AgentError::Vm(e.to_string()))?;
        vm.lockdown_intrinsics();
        let cache_cap = config.compile_cache_capacity;
        Ok(Self {
            vm,
            config,
            registry,
            tool_state,
            cap_slots,
            driver,
            logs,
            cache: CompileCache::new(cache_cap),
            task_budget,
            interrupt: None,
            rng_state,
            rng_replay_sink,
        })
    }

    pub fn set_interrupt_handle(&mut self, handle: Option<InterruptHandle>) {
        self.interrupt = handle.clone();
        self.vm.set_interrupt_handle(handle);
    }

    pub fn vm(&self) -> &Vm {
        &self.vm
    }

    pub fn vm_mut(&mut self) -> &mut Vm {
        &mut self.vm
    }

    pub fn task_budget(&self) -> &Arc<TaskBudget> {
        &self.task_budget
    }

    pub fn emit_dts(&self) -> String {
        self.registry.emit_dts(&self.vm)
    }

    /// Clear any pending virtual timers left over from a previous turn so the session can become
    /// quiescent for `checkpoint()`, `fork()`, or `plan()`.
    pub fn clear_pending_timers(&mut self) {
        self.driver.clear_timers(&mut self.vm);
    }

    /// Evaluate JS/TS code inside this persistent session.
    pub fn eval(&mut self, source: &str) -> AgentTurnReport {
        self.eval_internal(source, "turn.ts", EffectMode::Allow, true, false)
    }

    /// Evaluate JS/TS code and also record a lossless [`ReplayBundle`] on the returned report.
    pub fn eval_with_record(&mut self, source: &str, filename: &str) -> AgentTurnReport {
        self.eval_internal(source, filename, EffectMode::Allow, true, true)
    }

    /// Capture a quiescent `IBS0` v10 checkpoint of the entire live JS heap, virtual clock, and
    /// taint mask. Refuses with [`AgentError::NotQuiescent`] if any frame, microtask, timer, or
    /// `HostRoot` is pending.
    pub fn checkpoint(&mut self, label: impl Into<String>) -> Result<Checkpoint, AgentError> {
        if self.vm.roots.active_frames > 0 {
            return Err(AgentError::NotQuiescent("active JS call frames".into()));
        }
        if !self.vm.roots.microtasks.is_empty() {
            return Err(AgentError::NotQuiescent("pending microtasks".into()));
        }
        if self.driver.has_pending_timers() {
            return Err(AgentError::NotQuiescent("pending virtual timers".into()));
        }
        if self.vm.roots.live_host_roots > 0 || !self.vm.abort_hooks.is_empty() {
            return Err(AgentError::NotQuiescent(
                "live HostRoot or AbortSignal hooks".into(),
            ));
        }
        let prelude_caps: Vec<CapSlot> = self.cap_slots.iter().map(|(_, s)| *s).collect();
        let snapshot_bytes = save_snapshot_with_prelude_caps(&mut self.vm, &prelude_caps)
            .map_err(|e| AgentError::Vm(e.to_string()))?;
        let taint_mask = self.tool_state.lock().unwrap().taint_mask;
        let (now_ms, driver_initial_ms, next_timer_id) = self.driver.state_snapshot();
        let rng_state = self.rng_state.load(Ordering::Relaxed);
        Ok(Checkpoint {
            label: label.into(),
            snapshot_bytes,
            cap_slots: self.cap_slots.clone(),
            now_ms,
            driver_initial_ms,
            next_timer_id,
            taint_mask,
            rng_state,
        })
    }

    /// Roll back this session's JS heap, virtual clock, and taint mask to `ckpt`, rebinding all
    /// tool capabilities while intentionally preserving spent [`TaskBudget`]. Transactional: if
    /// restore fails, the live session state is left untouched.
    pub fn rollback(&mut self, ckpt: &Checkpoint) -> Result<(), AgentError> {
        let bindings = self
            .registry
            .rebind_callbacks(&ckpt.cap_slots, Arc::clone(&self.tool_state))
            .map_err(AgentError::Policy)?;
        let new_rng_state = Arc::new(AtomicU64::new(normalize_seed(ckpt.rng_state)));
        let rng = make_tracked_rng(
            Arc::clone(&new_rng_state),
            Arc::clone(&self.rng_replay_sink),
        );
        let vm_cfg = VmConfig {
            max_heap_bytes: self.config.max_heap_bytes,
            fuel_budget: u64::MAX,
            lockdown: true,
            allow_eval: false,
            host_env: HostEnv {
                clock: self.driver.host_clock(),
                time_origin_ms: Some(self.config.initial_now_ms as f64),
                tz_offset_minutes: self.config.tz_offset_minutes,
                rng: Some(rng),
                console: Some(self.logs.host_console(self.config.secret_redactor.clone())),
                ..HostEnv::default()
            },
            external_natives: vec![TurnDriver::external_native_entry()],
            ..VmConfig::default()
        };
        let mut restored = restore_snapshot_with_caps(&ckpt.snapshot_bytes, vm_cfg, bindings)
            .map_err(|e| AgentError::Vm(e.to_string()))?;
        restored.rng_state = normalize_seed(ckpt.rng_state);
        restored.set_interrupt_handle(self.interrupt.clone());
        // Commit atomically only after snapshot restore succeeded!
        self.driver.clear_timers(&mut self.vm);
        self.driver
            .restore_state(ckpt.now_ms, ckpt.driver_initial_ms, ckpt.next_timer_id);
        self.rng_state = new_rng_state;
        self.vm = restored;
        self.cap_slots = ckpt.cap_slots.clone();
        // Monotonic taint latch: rolling back heap state never lowers taint already acquired.
        self.tool_state.lock().unwrap().taint_mask |= ckpt.taint_mask;
        Ok(())
    }

    /// Fork this quiescent session into a completely independent child [`AgentSession`] sharing
    /// the parent's [`TaskBudget`] so speculative branches cannot multiply task quotas.
    pub fn fork(&mut self) -> Result<Self, AgentError> {
        let ckpt = self.checkpoint("fork")?;
        let mut child = Self::new(
            self.config.clone(),
            self.registry.clone(),
            Arc::clone(&self.task_budget),
        )?;
        child.rollback(&ckpt)?;
        Ok(child)
    }

    /// Speculatively execute `source` with `EffectClass::Effect` tools forbidden (`CAP_DENIED`),
    /// rolling back the JS heap automatically on any failure while keeping [`TaskBudget`] spent
    /// and preserving taint monotonically so errors/logs cannot launder secrets!
    pub fn eval_with_heap_rollback(&mut self, source: &str) -> Result<AgentTurnReport, AgentError> {
        let ckpt = self.checkpoint("rollback_guard")?;
        let report = self.eval_internal(source, "speculative.ts", EffectMode::Forbid, true, false);
        // Never allow timers scheduled inside `EffectMode::Forbid` to escape into later turns.
        self.driver.clear_timers(&mut self.vm);
        if !report.ok {
            self.rollback(&ckpt)?;
            self.tool_state.lock().unwrap().taint_mask |= report.taint_mask;
        }
        Ok(report)
    }

    /// Dry-run `source` against a checkpoint: `EffectClass::Effect` tools are staged without
    /// execution, the heap is unconditionally rolled back, taint is preserved monotonically,
    /// and the intended effects are returned!
    pub fn plan(&mut self, source: &str) -> Result<IntendedEffectPlan, AgentError> {
        let ckpt = self.checkpoint("plan_guard")?;
        let report = self.eval_internal(source, "plan.ts", EffectMode::StageDryRun, true, false);
        let staged_effects = report.staged_effects.clone();
        self.rollback(&ckpt)?;
        self.tool_state.lock().unwrap().taint_mask |= report.taint_mask;
        Ok(IntendedEffectPlan {
            report,
            staged_effects,
        })
    }

    fn eval_internal(
        &mut self,
        source: &str,
        filename: &str,
        effect_mode: EffectMode,
        preserve_taint: bool,
        record_replay: bool,
    ) -> AgentTurnReport {
        let t0 = Instant::now();
        self.logs.clear();
        let initial_now_ms = self.driver.now_ms();
        let replay_sink = record_replay.then(|| Arc::new(Mutex::new(Vec::<ReplayEvent>::new())));
        self.driver.set_replay_sink(replay_sink.clone());
        *self.rng_replay_sink.lock().unwrap() = replay_sink.clone();

        {
            let mut st = self.tool_state.lock().unwrap();
            st.begin_turn(effect_mode, preserve_taint);
            st.replay_sink = replay_sink.clone();
        }

        let ibc = match self.cache.get_or_compile(source, filename, &self.config) {
            Ok(b) => b,
            Err(ce) => {
                self.driver.set_replay_sink(None);
                *self.rng_replay_sink.lock().unwrap() = None;
                self.tool_state.lock().unwrap().replay_sink = None;
                let (logs, logs_truncated) = self.logs.drain();
                return AgentTurnReport {
                    ok: false,
                    exit_code: 2,
                    result_summary: None,
                    result_json: None,
                    result_replay: None,
                    error: Some(TurnError::Compile(ce)),
                    logs,
                    logs_truncated,
                    fuel_spent: 0,
                    elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                    taint_mask: self.tool_state.lock().unwrap().taint_mask,
                    tool_calls: Vec::new(),
                    staged_effects: Vec::new(),
                    replay: None,
                };
            }
        };

        let reserved_fuel = self.task_budget.reserve_fuel(self.config.fuel_budget);
        self.vm.set_fuel_budget(reserved_fuel);
        self.vm
            .set_deadline(self.config.timeout.map(|d| Instant::now() + d));
        let fuel_before = self.vm.fuel_spent();

        let run_res =
            with_active_driver_scope(&mut self.vm, &mut self.driver, |vm| vm.run_module(ibc));

        let mut error: Option<TurnError> = None;
        let mut exit_code = 0i32;
        let mut result_val = Value::UNDEFINED;

        match run_res {
            Ok(ns_val) => {
                let promise_val = extract_turn_promise(&mut self.vm, ns_val);
                let root = self.vm.pin_host_root(promise_val, 0);
                let drive_res =
                    drive_timers_and_microtasks(&mut self.vm, &mut self.driver, Some(&root));
                let settled_val = self.vm.read_host_root(&root).unwrap_or(Value::UNDEFINED);
                self.vm.unpin_host_root(root);

                match drive_res {
                    Ok(()) => match poll_promise(&self.vm, settled_val) {
                        PromisePoll::Fulfilled(v) | PromisePoll::NotAPromise(v) => {
                            result_val = v;
                        }
                        PromisePoll::Rejected(reason) => {
                            let rep = self.vm.inspect_thrown(reason);
                            exit_code = if rep.is_cap_denied() { 6 } else { 1 };
                            error = Some(TurnError::Thrown(rep));
                        }
                        PromisePoll::Pending => {
                            exit_code = 1;
                            error = Some(TurnError::Internal(
                                "turn async promise remained pending with no active timers or tools"
                                    .into(),
                            ));
                        }
                    },
                    Err(e) => {
                        let (c, te) = classify_turn_error(&self.vm, &e);
                        exit_code = c;
                        error = Some(te);
                    }
                }
            }
            Err(e) => {
                let (c, te) = classify_turn_error(&self.vm, &e);
                exit_code = c;
                error = Some(te);
            }
        }

        // Check unhandled rejections BEFORE clearing timers so rejections remain attributed cleanly.
        let (unhandled_vals, overflow) = self.vm.take_unhandled_rejections();
        if error.is_none() && (!unhandled_vals.is_empty() || overflow > 0) {
            let reports: Vec<ThrownReport> = unhandled_vals
                .into_iter()
                .map(|v| self.vm.inspect_thrown(v))
                .collect();
            exit_code = if reports.iter().any(|r| r.is_cap_denied()) {
                6
            } else {
                1
            };
            error = Some(TurnError::UnhandledRejections { reports, overflow });
        }

        // Clean any leftover virtual timers on failure so subsequent checkpoints stay quiescent.
        if error.is_some() {
            self.driver.clear_timers(&mut self.vm);
        }

        let fuel_spent = self.vm.fuel_spent().saturating_sub(fuel_before);
        self.task_budget.reconcile_fuel(reserved_fuel, fuel_spent);

        let (result_summary, result_json, result_replay) = if error.is_none() {
            (
                Some(summarize_value_shape(&self.vm, result_val, 8 * 1024)),
                js_to_json(&self.vm, result_val).ok(),
                ReplayValue::from_js(&self.vm, result_val).ok(),
            )
        } else {
            (None, None, None)
        };

        self.driver.set_replay_sink(None);
        *self.rng_replay_sink.lock().unwrap() = None;
        let (taint_mask, tool_calls, staged_effects) = {
            let mut st = self.tool_state.lock().unwrap();
            st.replay_sink = None;
            (
                st.taint_mask,
                core::mem::take(&mut st.call_records),
                core::mem::take(&mut st.staged_effects),
            )
        };
        let (logs, logs_truncated) = self.logs.drain();

        let replay = replay_sink.map(|sink| {
            let mut events = sink.lock().unwrap().clone();
            if let Some(TurnError::Stop(ref s)) = error {
                events.push(ReplayEvent::StopAtFuel {
                    fuel_spent,
                    reason: s.reason.as_str().to_owned(),
                });
            }
            let rec_result = if taint_mask != 0 && !self.config.record_tainted_outputs {
                result_replay
                    .as_ref()
                    .map(|_| ReplayValue::String(REDACTED_TAINTED_MARKER.into()))
            } else if let Some(ref red) = self.config.secret_redactor {
                result_replay.as_ref().map(|rv| rv.redact_strings(red.0.as_ref()))
            } else {
                result_replay.clone()
            };
            let rec_err = error.as_ref().map(|e| {
                let s = e.summary();
                match self.config.secret_redactor {
                    Some(ref red) => red.redact(&s),
                    None => s,
                }
            });
            ReplayBundle {
                format_version: REPLAY_FORMAT_VERSION,
                source_sha256: sha256_hex(source.as_bytes()),
                source: source.to_owned(),
                filename: filename.to_owned(),
                is_typescript: self.config.is_typescript,
                initial_now_ms,
                tz_offset_minutes: self.config.tz_offset_minutes,
                fuel_budget: reserved_fuel,
                max_heap_bytes: self.config.max_heap_bytes,
                events,
                final_result: rec_result,
                final_error: rec_err,
                final_fuel_spent: fuel_spent,
                taint_mask,
            }
        });

        AgentTurnReport {
            ok: error.is_none(),
            exit_code,
            result_summary,
            result_json,
            result_replay,
            error,
            logs,
            logs_truncated,
            fuel_spent,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            taint_mask,
            tool_calls,
            staged_effects,
            replay,
        }
    }
}

/// Stateless/isolated per-turn agent sandbox backed by a reusable `Arc<RealmTemplate>` (~33 µs
/// resets) and content-addressed `.ibc` compile cache, plus offline [`ReplayBundle`] playback.
pub struct AgentSandbox {
    config: AgentSandboxConfig,
    registry: ToolRegistry,
    template: Arc<RealmTemplate>,
    prelude_slots: Vec<(String, CapSlot)>,
    vm: Vm,
    driver: TurnDriver,
    tool_state: Arc<Mutex<ToolRuntimeState>>,
    logs: LogSink,
    cache: CompileCache,
    task_budget: Arc<TaskBudget>,
}

impl AgentSandbox {
    pub fn new(config: AgentSandboxConfig, registry: ToolRegistry) -> Result<Self, AgentError> {
        let task_budget = Arc::new(TaskBudget::default());
        let logs = LogSink::default();
        let driver = TurnDriver::new(config.initial_now_ms, config.max_virtual_advance_ms);
        let init_seed = normalize_seed(config.seed);
        let rng_state = Arc::new(AtomicU64::new(init_seed));
        let rng_sink: SharedReplaySink = Arc::new(Mutex::new(None));
        let vm_cfg = VmConfig {
            max_heap_bytes: config.max_heap_bytes,
            fuel_budget: u64::MAX,
            lockdown: false,
            allow_eval: false,
            host_env: HostEnv {
                clock: driver.host_clock(),
                time_origin_ms: Some(config.initial_now_ms as f64),
                tz_offset_minutes: config.tz_offset_minutes,
                rng: Some(make_tracked_rng(rng_state, rng_sink)),
                console: Some(logs.host_console(config.secret_redactor.clone())),
                ..HostEnv::default()
            },
            external_natives: vec![TurnDriver::external_native_entry()],
            ..VmConfig::default()
        };
        let mut vm = Vm::new(vm_cfg).map_err(|e| AgentError::Vm(e.to_string()))?;
        vm.rng_state = init_seed;
        if config.enable_virtual_timers {
            TurnDriver::install_globals(&mut vm).map_err(|e| AgentError::Vm(e.to_string()))?;
        }
        let mut init_tool_state = ToolRuntimeState::new(Arc::clone(&task_budget));
        init_tool_state.record_tainted_outputs = config.record_tainted_outputs;
        init_tool_state.secret_redactor = config.secret_redactor.as_ref().map(|r| Arc::clone(&r.0));
        let tool_state = Arc::new(Mutex::new(init_tool_state));
        let prelude_slots = registry
            .install_into_vm(&mut vm, Arc::clone(&tool_state))
            .map_err(|e| AgentError::Vm(e.to_string()))?;
        vm.lockdown_intrinsics();
        let cap_vec: Vec<CapSlot> = prelude_slots.iter().map(|(_, s)| *s).collect();
        let template = Arc::new(
            vm.capture_realm_template_with_prelude_caps(Value::UNDEFINED, &cap_vec)
                .map_err(|e| AgentError::Vm(e.to_string()))?,
        );
        let cache_cap = config.compile_cache_capacity;
        Ok(Self {
            config,
            registry,
            template,
            prelude_slots,
            vm,
            driver,
            tool_state,
            logs,
            cache: CompileCache::new(cache_cap),
            task_budget,
        })
    }

    /// Borrow the immutable shared `Arc<RealmTemplate>` (e.g., to feed a [`crate::VmPool`]).
    pub fn template(&self) -> Arc<RealmTemplate> {
        Arc::clone(&self.template)
    }

    pub fn emit_dts(&self) -> String {
        self.registry.emit_dts(&self.vm)
    }

    /// Run one isolated turn on a freshly reset realm (~33 µs zero-`mmap` reset, automatically
    /// recovering from prior OOMs!).
    pub fn eval(&mut self, source: &str) -> AgentTurnReport {
        self.eval_isolated(source, "turn.ts", false)
    }

    /// Run one isolated turn and attach a complete lossless [`ReplayBundle`].
    pub fn eval_with_record(&mut self, source: &str, filename: &str) -> AgentTurnReport {
        self.eval_isolated(source, filename, true)
    }

    fn eval_isolated(&mut self, source: &str, filename: &str, record: bool) -> AgentTurnReport {
        let t0 = Instant::now();
        self.driver.clear_timers(&mut self.vm);
        self.driver.set_now_ms(self.config.initial_now_ms);
        let bindings = match self
            .registry
            .rebind_callbacks(&self.prelude_slots, Arc::clone(&self.tool_state))
        {
            Ok(b) => b,
            Err(e) => {
                return AgentTurnReport {
                    ok: false,
                    exit_code: 2,
                    result_summary: None,
                    result_json: None,
                    result_replay: None,
                    error: Some(TurnError::Internal(e)),
                    logs: Vec::new(),
                    logs_truncated: false,
                    fuel_spent: 0,
                    elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                    taint_mask: 0,
                    tool_calls: Vec::new(),
                    staged_effects: Vec::new(),
                    replay: None,
                };
            }
        };
        if self.vm.heap.is_corrupt() {
            let cfg = VmConfig {
                max_heap_bytes: self.config.max_heap_bytes,
                lockdown: true,
                allow_eval: false,
                external_natives: vec![TurnDriver::external_native_entry()],
                ..VmConfig::default()
            };
            match Vm::from_template_with_caps(&self.template, cfg, bindings) {
                Ok((fresh, _)) => self.vm = fresh,
                Err(e) => {
                    return AgentTurnReport {
                        ok: false,
                        exit_code: 5,
                        result_summary: None,
                        result_json: None,
                        result_replay: None,
                        error: Some(TurnError::Internal(e.to_string())),
                        logs: Vec::new(),
                        logs_truncated: false,
                        fuel_spent: 0,
                        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                        taint_mask: 0,
                        tool_calls: Vec::new(),
                        staged_effects: Vec::new(),
                        replay: None,
                    };
                }
            }
        } else if let Err(e) = self.vm.reset_from_template_with_caps(&self.template, bindings) {
            return AgentTurnReport {
                ok: false,
                exit_code: 5,
                result_summary: None,
                result_json: None,
                result_replay: None,
                error: Some(TurnError::Internal(e.to_string())),
                logs: Vec::new(),
                logs_truncated: false,
                fuel_spent: 0,
                elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                taint_mask: 0,
                tool_calls: Vec::new(),
                staged_effects: Vec::new(),
                replay: None,
            };
        }

        let replay_sink = record.then(|| Arc::new(Mutex::new(Vec::<ReplayEvent>::new())));
        let rng_state = Arc::new(AtomicU64::new(normalize_seed(self.config.seed)));
        let rng_sink: SharedReplaySink = Arc::new(Mutex::new(replay_sink.clone()));
        self.driver.set_replay_sink(replay_sink.clone());
        self.logs.clear();
        self.vm.host_env_mut().clock = self.driver.host_clock();
        self.vm.host_env_mut().time_origin_ms = Some(self.config.initial_now_ms as f64);
        self.vm.host_env_mut().tz_offset_minutes = self.config.tz_offset_minutes;
        self.vm.host_env_mut().rng = Some(make_tracked_rng(rng_state, Arc::clone(&rng_sink)));
        self.vm.host_env_mut().console =
            Some(self.logs.host_console(self.config.secret_redactor.clone()));
        // Reset per-turn TaskBudget so isolated `AgentSandbox::eval` turns never leak quota across turns.
        self.task_budget = Arc::new(TaskBudget::default());
        {
            let mut st = self.tool_state.lock().unwrap();
            st.task_budget = Arc::clone(&self.task_budget);
            st.begin_turn(EffectMode::Allow, false);
            st.replay_sink = replay_sink.clone();
        }

        let ibc = match self.cache.get_or_compile(source, filename, &self.config) {
            Ok(b) => b,
            Err(ce) => {
                self.driver.set_replay_sink(None);
                *rng_sink.lock().unwrap() = None;
                self.tool_state.lock().unwrap().replay_sink = None;
                let (logs, logs_truncated) = self.logs.drain();
                return AgentTurnReport {
                    ok: false,
                    exit_code: 2,
                    result_summary: None,
                    result_json: None,
                    result_replay: None,
                    error: Some(TurnError::Compile(ce)),
                    logs,
                    logs_truncated,
                    fuel_spent: 0,
                    elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                    taint_mask: 0,
                    tool_calls: Vec::new(),
                    staged_effects: Vec::new(),
                    replay: None,
                };
            }
        };

        self.vm.set_fuel_budget(self.config.fuel_budget);
        self.vm
            .set_deadline(self.config.timeout.map(|d| Instant::now() + d));
        let run_res =
            with_active_driver_scope(&mut self.vm, &mut self.driver, |vm| vm.run_module(ibc));

        let mut error: Option<TurnError> = None;
        let mut exit_code = 0i32;
        let mut result_val = Value::UNDEFINED;
        match run_res {
            Ok(ns_val) => {
                let promise_val = extract_turn_promise(&mut self.vm, ns_val);
                let root = self.vm.pin_host_root(promise_val, 0);
                let d_res =
                    drive_timers_and_microtasks(&mut self.vm, &mut self.driver, Some(&root));
                let settled = self.vm.read_host_root(&root).unwrap_or(Value::UNDEFINED);
                self.vm.unpin_host_root(root);
                match d_res {
                    Ok(()) => match poll_promise(&self.vm, settled) {
                        PromisePoll::Fulfilled(v) | PromisePoll::NotAPromise(v) => result_val = v,
                        PromisePoll::Rejected(r) => {
                            let rep = self.vm.inspect_thrown(r);
                            exit_code = if rep.is_cap_denied() { 6 } else { 1 };
                            error = Some(TurnError::Thrown(rep));
                        }
                        PromisePoll::Pending => {
                            exit_code = 1;
                            error = Some(TurnError::Internal("turn promise remained pending".into()));
                        }
                    },
                    Err(e) => {
                        let (c, te) = classify_turn_error(&self.vm, &e);
                        exit_code = c;
                        error = Some(te);
                    }
                }
            }
            Err(e) => {
                let (c, te) = classify_turn_error(&self.vm, &e);
                exit_code = c;
                error = Some(te);
            }
        }
        let (unhandled, overflow) = self.vm.take_unhandled_rejections();
        if error.is_none() && (!unhandled.is_empty() || overflow > 0) {
            let reports: Vec<ThrownReport> = unhandled
                .into_iter()
                .map(|v| self.vm.inspect_thrown(v))
                .collect();
            exit_code = if reports.iter().any(|r| r.is_cap_denied()) { 6 } else { 1 };
            error = Some(TurnError::UnhandledRejections { reports, overflow });
        }
        self.driver.clear_timers(&mut self.vm);
        *rng_sink.lock().unwrap() = None;

        let fuel_spent = self.vm.fuel_spent();
        self.task_budget.add_fuel(fuel_spent);
        let (result_summary, result_json, result_replay) = if error.is_none() {
            (
                Some(summarize_value_shape(&self.vm, result_val, 8 * 1024)),
                js_to_json(&self.vm, result_val).ok(),
                ReplayValue::from_js(&self.vm, result_val).ok(),
            )
        } else {
            (None, None, None)
        };
        let (taint_mask, tool_calls, staged_effects) = {
            let mut st = self.tool_state.lock().unwrap();
            st.replay_sink = None;
            (
                st.taint_mask,
                core::mem::take(&mut st.call_records),
                core::mem::take(&mut st.staged_effects),
            )
        };
        self.driver.set_replay_sink(None);
        let (logs, logs_truncated) = self.logs.drain();

        let replay = replay_sink.map(|sink| {
            let mut events = sink.lock().unwrap().clone();
            if let Some(TurnError::Stop(ref s)) = error {
                events.push(ReplayEvent::StopAtFuel {
                    fuel_spent,
                    reason: s.reason.as_str().to_owned(),
                });
            }
            let rec_result = if taint_mask != 0 && !self.config.record_tainted_outputs {
                result_replay
                    .as_ref()
                    .map(|_| ReplayValue::String(REDACTED_TAINTED_MARKER.into()))
            } else if let Some(ref red) = self.config.secret_redactor {
                result_replay.as_ref().map(|rv| rv.redact_strings(red.0.as_ref()))
            } else {
                result_replay.clone()
            };
            let rec_err = error.as_ref().map(|e| {
                let s = e.summary();
                match self.config.secret_redactor {
                    Some(ref red) => red.redact(&s),
                    None => s,
                }
            });
            ReplayBundle {
                format_version: REPLAY_FORMAT_VERSION,
                source_sha256: sha256_hex(source.as_bytes()),
                source: source.to_owned(),
                filename: filename.to_owned(),
                is_typescript: self.config.is_typescript,
                initial_now_ms: self.config.initial_now_ms,
                tz_offset_minutes: self.config.tz_offset_minutes,
                fuel_budget: self.config.fuel_budget,
                max_heap_bytes: self.config.max_heap_bytes,
                events,
                final_result: rec_result,
                final_error: rec_err,
                final_fuel_spent: fuel_spent,
                taint_mask,
            }
        });

        AgentTurnReport {
            ok: error.is_none(),
            exit_code,
            result_summary,
            result_json,
            result_replay,
            error,
            logs,
            logs_truncated,
            fuel_spent,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            taint_mask,
            tool_calls,
            staged_effects,
            replay,
        }
    }

    /// Deterministically replay a recorded [`ReplayBundle`] completely offline using conservative
    /// default resource ceilings (`ReplayLimits::default()`).
    pub fn replay(bundle: &ReplayBundle) -> Result<AgentTurnReport, AgentError> {
        Self::replay_with_limits(bundle, ReplayLimits::default())
    }

    /// Deterministically replay a recorded [`ReplayBundle`] offline with explicit host resource
    /// ceilings (`max_heap_bytes`, `max_fuel_budget`, `timeout`), verifying format version, source
    /// digest, exact tool call sequence/arguments, lossless return values, timer sequence, RNG
    /// consumption, result parity, and fuel parity.
    pub fn replay_with_limits(
        bundle: &ReplayBundle,
        limits: ReplayLimits,
    ) -> Result<AgentTurnReport, AgentError> {
        if bundle.format_version != REPLAY_FORMAT_VERSION {
            return Err(AgentError::Replay(format!(
                "unsupported replay format_version {} (expected {REPLAY_FORMAT_VERSION})",
                bundle.format_version
            )));
        }
        if bundle.max_heap_bytes == 0 || bundle.max_heap_bytes > limits.max_heap_bytes {
            return Err(AgentError::Replay(format!(
                "replay max_heap_bytes {} exceeds limit {}",
                bundle.max_heap_bytes, limits.max_heap_bytes
            )));
        }
        let actual_hash = sha256_hex(bundle.source.as_bytes());
        if actual_hash != bundle.source_sha256 {
            return Err(AgentError::Replay(format!(
                "source SHA-256 mismatch: expected {}, got {actual_hash}",
                bundle.source_sha256
            )));
        }
        // Extract recorded RNG draws, timers, ordered tool invocations, responses, and fuel stop.
        let mut rng_draws = VecDeque::new();
        let mut expected_timers: Vec<(u32, i64)> = Vec::new();
        let mut tool_names = Vec::new();
        let mut expected_invokes: VecDeque<(u64, String, ReplayValue)> = VecDeque::new();
        let mut sync_returns: HashMap<u64, (bool, ReplayValue)> = HashMap::new();
        let mut stop_fuel_cap: Option<u64> = None;
        for ev in &bundle.events {
            match ev {
                ReplayEvent::RngDraw { word } => rng_draws.push_back(*word),
                ReplayEvent::TimerFire {
                    timer_id,
                    fired_at_ms,
                } => expected_timers.push((*timer_id, *fired_at_ms)),
                ReplayEvent::CapInvoke { seq, tool, args } => {
                    if !tool_names.contains(tool) {
                        tool_names.push(tool.clone());
                    }
                    expected_invokes.push_back((*seq, tool.clone(), args.clone()));
                }
                ReplayEvent::SyncCapReturn { seq, ok, value } => {
                    sync_returns.insert(*seq, (*ok, value.clone()));
                }
                ReplayEvent::StopAtFuel { fuel_spent, .. } => {
                    stop_fuel_cap = Some(match stop_fuel_cap {
                        Some(cur) => cur.min(*fuel_spent),
                        None => *fuel_spent,
                    });
                }
                ReplayEvent::ClockRead { .. } | ReplayEvent::PromiseSettle { .. } => {
                    return Err(AgentError::Replay(
                        "unsupported ReplayEvent kind in offline replay".into(),
                    ));
                }
            }
        }
        let expected_invokes = Arc::new(Mutex::new(expected_invokes));
        let sync_returns = Arc::new(Mutex::new(sync_returns));
        let divergence: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));

        let mut registry = ToolRegistry::new();
        for name in tool_names {
            let expected = Arc::clone(&expected_invokes);
            let returns = Arc::clone(&sync_returns);
            let div = Arc::clone(&divergence);
            let tool_name = name.clone();
            let meta = ToolMeta {
                name: name.clone(),
                description: "replayed tool".into(),
                input_schema: JsonValue::Object(Default::default()),
                output_schema: None,
                effect: EffectClass::Read,
                taints: 0,
                forbids_taint: 0,
                max_calls_per_task: None,
                is_async: false,
            };
            registry
                .register(
                    meta,
                    Arc::new(move |vm, args| {
                        let next_expected = expected.lock().unwrap().pop_front();
                        let Some((seq, exp_tool, exp_args)) = next_expected else {
                            let msg = format!(
                                "replay diverged: unexpected extra tool call to '{tool_name}'"
                            );
                            *div.lock().unwrap() = Some(msg.clone());
                            return Err(ToolError::Failed(msg));
                        };
                        let actual_args = ReplayValue::from_json(&args);
                        if exp_tool != tool_name || exp_args != actual_args {
                            let msg = format!(
                                "replay diverged at seq #{seq}: expected {exp_tool}({exp_args:?}), got {tool_name}({actual_args:?})"
                            );
                            *div.lock().unwrap() = Some(msg.clone());
                            return Err(ToolError::Failed(msg));
                        }
                        let Some((ok, rv)) = returns.lock().unwrap().remove(&seq) else {
                            let msg = format!(
                                "replay diverged: missing recorded response for seq #{seq}"
                            );
                            *div.lock().unwrap() = Some(msg.clone());
                            return Err(ToolError::Failed(msg));
                        };
                        if !ok {
                            let msg = match rv {
                                ReplayValue::String(s) => s,
                                other => format!("{other:?}"),
                            };
                            return Err(ToolError::Failed(msg));
                        }
                        let js_val = rv.to_js(vm).map_err(ToolError::Failed)?;
                        Ok(ToolOutcome::RawJs(js_val))
                    }),
                )
                .map_err(AgentError::Replay)?;
        }

        let effective_fuel = match stop_fuel_cap {
            Some(stop_f) => bundle.fuel_budget.min(stop_f),
            None => bundle.fuel_budget,
        }
        .min(limits.max_fuel_budget);
        let cfg = AgentSandboxConfig {
            max_heap_bytes: bundle.max_heap_bytes.min(limits.max_heap_bytes),
            fuel_budget: effective_fuel,
            timeout: limits.timeout,
            initial_now_ms: bundle.initial_now_ms,
            tz_offset_minutes: bundle.tz_offset_minutes,
            is_typescript: bundle.is_typescript,
            ..AgentSandboxConfig::default()
        };
        let mut session = AgentSession::new(cfg, registry, Arc::new(TaskBudget::default()))?;
        let rng_queue = Arc::new(Mutex::new(rng_draws));
        let rng_underflow = Arc::new(Mutex::new(false));
        let rng_q_c = Arc::clone(&rng_queue);
        let rng_u_c = Arc::clone(&rng_underflow);
        session.vm.host_env_mut().rng = Some(HostRng::from_next_u64(move || {
            if let Some(word) = rng_q_c.lock().unwrap().pop_front() {
                word
            } else {
                *rng_u_c.lock().unwrap() = true;
                0
            }
        }));
        let report = session.eval_internal(
            &bundle.source,
            &bundle.filename,
            EffectMode::Allow,
            false,
            true,
        );
        let replayed_timers: Vec<(u32, i64)> = report
            .replay
            .as_ref()
            .map(|b| {
                b.events
                    .iter()
                    .filter_map(|e| match e {
                        ReplayEvent::TimerFire {
                            timer_id,
                            fired_at_ms,
                        } => Some((*timer_id, *fired_at_ms)),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();

        if let Some(msg) = divergence.lock().unwrap().take() {
            return Err(AgentError::Replay(msg));
        }
        if *rng_underflow.lock().unwrap() {
            return Err(AgentError::Replay(
                "replay diverged: guest drew more RNG words than recorded".into(),
            ));
        }
        if !rng_queue.lock().unwrap().is_empty() {
            return Err(AgentError::Replay(
                "replay diverged: unconsumed RNG words remaining at turn end".into(),
            ));
        }
        if replayed_timers != expected_timers {
            return Err(AgentError::Replay(format!(
                "replay diverged: timer sequence mismatch (expected {expected_timers:?}, got {replayed_timers:?})"
            )));
        }
        if !expected_invokes.lock().unwrap().is_empty() {
            return Err(AgentError::Replay(
                "replay diverged: unconsumed recorded tool calls remaining at turn end".into(),
            ));
        }
        if report.result_replay != bundle.final_result {
            return Err(AgentError::Replay(format!(
                "replay diverged: result mismatch (expected {:?}, got {:?})",
                bundle.final_result, report.result_replay
            )));
        }
        let actual_err = report.error.as_ref().map(TurnError::summary);
        if actual_err != bundle.final_error {
            return Err(AgentError::Replay(format!(
                "replay diverged: error mismatch (expected {:?}, got {:?})",
                bundle.final_error, actual_err
            )));
        }
        if report.fuel_spent != bundle.final_fuel_spent {
            return Err(AgentError::Replay(format!(
                "replay diverged: fuel_spent mismatch (expected {}, got {})",
                bundle.final_fuel_spent, report.fuel_spent
            )));
        }
        Ok(report)
    }
}
