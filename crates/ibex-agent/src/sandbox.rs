//! Core public configuration, report, error, and stateless [`AgentSandbox`] types
//! (`LLP 0014.002`, `LLP 0014.003`, `LLP 0016.000`).
//!
//! Slimmed and separated from [`crate::session::AgentSession`] and [`crate::snippet`]
//! so every module stays well below the 1,500-line structural cap.
//!
//! @ref LLP 0014.002#24-agentsandbox-snippet-wrapping--vmpool — AgentSandbox & AgentSandboxConfig
//! @ref LLP 0016.000#24-modular-split-of-cratesibex-agentsrc — modular split of sandbox.rs

use crate::approval::{ApprovalGate, ApprovalResolver, DEFAULT_APPROVAL_TIMEOUT};
use crate::artifacts::{ArtifactHandleRecord, ArtifactStore, RedactionPolicy};
use crate::driver::{
    AsyncToolHost, DEFAULT_MAX_IN_FLIGHT, DEFAULT_MAX_VIRTUAL_ADVANCE_MS, PauseHandler,
};
use crate::json::JsonValue;
use crate::preflight::{PreflightDiagnostic, StaticCapabilityManifest, TurnGrantPolicy};
use crate::replay::{
    EffectLedger, EffectSink, MAX_REPLAY_FUEL_BUDGET, MAX_REPLAY_HEAP_BYTES, ReplayBundle,
    ReplayDivergence, ReplayValue,
};
use crate::session::{AgentSession, Checkpoint};
use crate::snippet::{CompileCache, CompiledSnippet, digest_compile_limits, digest_admit_policy};
use crate::tools::{StagedEffect, TaskBudget, ToolCallRecord, ToolRegistry};
use crate::trace::{TurnTrace, render_turn_report};
use crate::web_core::{PreludeModule, WebCoreProfile, web_core_dts_fragment};
use crate::workspace::AgentWorkspace;
use ibex_compile::{AdmitPolicy, CompileDiagnostic, CompileError, CompileLimits};
use ibex_seam::handle::OpaqueHandleId;
use ibex_vm::{ConsoleLevel, InterruptHandle, RealmTemplate, StopContext, ThrownReport, VmError};
use std::collections::BTreeSet;
use std::fmt;
use std::sync::{Arc, Mutex};
use std::time::Duration;

pub const MAX_LOG_ENTRIES: usize = 512;
pub const MAX_LOG_BYTES: usize = 256 * 1024;
pub const DEFAULT_COMPILE_CACHE_CAP: usize = 64;
pub const DEFAULT_MAX_CHECKPOINTS: usize = 32;
pub const DEFAULT_MAX_INLINE_RESULT_BYTES: usize = 64 * 1024;
pub const REDACTED_TAINTED_MARKER: &str = "[REDACTED:TAINTED]";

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
#[derive(Clone)]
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
    /// Freeze `globalThis` during realm lockdown (`true` by default under `LLP 0016.000`).
    pub freeze_global_this: bool,
    /// Opt-in Web Core surface (`tier1`, `subtle_crypto`, `compression`, `deterministic_crypto_rng`).
    pub web_core: WebCoreProfile,
    /// Precompiled AOT `.ibc` prelude modules loaded and deep-frozen onto `globalThis.prelude`.
    pub prelude_ibcs: Vec<PreludeModule>,
    /// Globally unique host session identifier used in collision-free idempotency keys.
    pub session_id: String,
    /// Maximum concurrent in-flight async tool calls (`Promise.all` fan-out cap).
    pub max_in_flight: usize,
    /// Maximum number of retained in-memory checkpoints per session.
    pub max_checkpoints: usize,
    /// Turn-level capability grant policy (`All`, `Only(set)`, or `Manifest`).
    pub grant_policy: TurnGrantPolicy,
    /// When `true`, pre-flight warnings (except `W_MISSING_AWAIT`) also block execution.
    pub strict_preflight: bool,
    /// Validate tool return values against `ToolMeta.output_schema` when present.
    pub validate_tool_outputs: bool,
    /// Attach cold `ProfilerSink` hot-loop sampling, OOM shape census, and binding `StateDiff`.
    pub enable_turn_trace: bool,
    /// Retain oversized turn results in session scope register `$_` (`AgentSession` only).
    pub retain_oversized_result: bool,
    pub max_inline_result_bytes: usize,
    /// Explicit-flow taint-aware output redaction policy.
    pub redaction: RedactionPolicy,
    /// Approval timeout for parked human-in-the-loop approvals.
    pub approval_timeout: Duration,
    /// Optional live approval gate & synchronous approval resolver.
    pub approval_gate: Option<Arc<dyn ApprovalGate>>,
    pub approval_resolver: Option<Arc<dyn ApprovalResolver>>,
    /// Optional write-ahead effect sink invoked before dispatch and after settlement.
    pub effect_sink: Option<Arc<dyn EffectSink>>,
    /// When `false` (default), tainted tool outputs and tainted final results are redacted in `ReplayBundle`.
    pub record_tainted_outputs: bool,
    /// Optional secret redactor applied to console logs and `ReplayBundle` text payloads.
    pub secret_redactor: Option<SecretRedactor>,
    /// Reserve a 44 GiB `PROT_NONE` guard VA cage (`LLP 0015` `T1b`, default on 64-bit non-iOS Unix).
    pub hardened_va_cage: bool,
}

impl fmt::Debug for AgentSandboxConfig {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AgentSandboxConfig")
            .field("max_heap_bytes", &self.max_heap_bytes)
            .field("fuel_budget", &self.fuel_budget)
            .field("timeout", &self.timeout)
            .field("initial_now_ms", &self.initial_now_ms)
            .field("tz_offset_minutes", &self.tz_offset_minutes)
            .field("seed", &self.seed)
            .field("is_typescript", &self.is_typescript)
            .field("freeze_global_this", &self.freeze_global_this)
            .field("web_core", &self.web_core)
            .field("session_id", &self.session_id)
            .field("max_in_flight", &self.max_in_flight)
            .field("hardened_va_cage", &self.hardened_va_cage)
            .finish()
    }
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
            freeze_global_this: true,
            web_core: WebCoreProfile::default(),
            prelude_ibcs: Vec::new(),
            session_id: generate_default_session_id(),
            max_in_flight: DEFAULT_MAX_IN_FLIGHT,
            max_checkpoints: DEFAULT_MAX_CHECKPOINTS,
            grant_policy: TurnGrantPolicy::All,
            strict_preflight: false,
            validate_tool_outputs: true,
            enable_turn_trace: false,
            retain_oversized_result: false,
            max_inline_result_bytes: DEFAULT_MAX_INLINE_RESULT_BYTES,
            redaction: RedactionPolicy::default(),
            approval_timeout: DEFAULT_APPROVAL_TIMEOUT,
            approval_gate: None,
            approval_resolver: None,
            effect_sink: None,
            record_tainted_outputs: false,
            secret_redactor: None,
            hardened_va_cage: cfg!(all(unix, target_pointer_width = "64", not(target_os = "ios"))),
        }
    }
}

fn generate_default_session_id() -> String {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(1);
    let n = COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let ts = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0);
    format!("sess-{pid:x}-{ts:x}-{n:x}")
}

pub type StreamLogSink = Arc<dyn Fn(ConsoleLevel, &str) + Send + Sync>;

/// Per-turn execution overrides (`grant`, `input`, `trace`, `stream_log_sink`, `max_render_bytes`,
/// `result_schema`, `rollback_on_invalid_result`).
#[derive(Default)]
pub struct TurnOptions<'a> {
    pub input: Option<JsonValue>,
    pub grant_policy: Option<TurnGrantPolicy>,
    pub fuel_budget: Option<u64>,
    pub timeout: Option<Option<Duration>>,
    pub enable_trace: Option<bool>,
    pub max_render_bytes: Option<usize>,
    pub interrupt: Option<InterruptHandle>,
    pub async_host: Option<&'a mut dyn AsyncToolHost>,
    pub pause_handler: Option<&'a mut dyn PauseHandler>,
    pub stream_log_sink: Option<StreamLogSink>,
    /// Optional JSON Schema validated against the unredacted turn return value (`LLP 0017.002 §2.4`).
    pub result_schema: Option<JsonValue>,
    /// When `true` AND `result_schema` fails AND 0 `Effect`/`Idempotent` calls ran during the turn,
    /// roll back heap state automatically (NEVER rolls back after committed side effects!).
    pub rollback_on_invalid_result: bool,
}

/// Captured console / print log line from a turn.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentLogEntry {
    pub level: ConsoleLevel,
    pub message: String,
}

/// Shallow inert summary of one persisted binding in `__ibex$scope`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionBindingSummary {
    pub name: String,
    pub is_const: bool,
    pub summary: String,
    /// Purely structural inferred TypeScript type (zero scalar values, zero getter invocation).
    pub inferred_ts_type: String,
}

/// Structured error attached to a failed [`AgentTurnReport`].
#[derive(Clone, Debug)]
pub struct TurnError {
    pub kind: String,
    pub message: String,
    pub diagnostics: Vec<CompileDiagnostic>,
    pub thrown: Option<ThrownReport>,
    pub stop_context: Option<StopContext>,
}

/// Structured report returned by every sandbox/session turn.
#[derive(Clone, Debug)]
pub struct AgentTurnReport {
    pub ok: bool,
    pub result_json: Option<JsonValue>,
    pub result_summary: Option<String>,
    pub result_replay: Option<ReplayValue>,
    /// Populated when the turn returns an opaque `ArtifactRef` handle.
    pub result_artifact_id: Option<OpaqueHandleId>,
    pub logs: Vec<AgentLogEntry>,
    pub logs_truncated: bool,
    pub tool_calls: Vec<ToolCallRecord>,
    pub staged_effects: Vec<StagedEffect>,
    pub effect_ledger: EffectLedger,
    pub manifest: Option<StaticCapabilityManifest>,
    pub preflight_diagnostics: Vec<PreflightDiagnostic>,
    pub unhandled_rejections: Vec<String>,
    pub cancelled_dangling_calls: usize,
    pub fuel_spent: u64,
    pub heap_charged_bytes: usize,
    pub taint_mask: u64,
    pub error: Option<TurnError>,
    pub hint: Option<String>,
    pub trace: Option<TurnTrace>,
    pub rendered: Option<String>,
}

impl AgentTurnReport {
    /// Process-style structured exit code (`0` = ok, `1` = thrown/compile/preflight,
    /// `3` = out_of_fuel, `4` = deadline/abort, `5` = oom, `6` = cap_denied).
    pub fn exit_code(&self) -> u8 {
        if self.ok {
            return 0;
        }
        let Some(ref err) = self.error else {
            return 1;
        };
        if err.kind == "cap_denied" {
            return 6;
        }
        if let Some(ref sc) = err.stop_context {
            return match sc.reason {
                ibex_vm::StopReason::OutOfFuel | ibex_vm::StopReason::NestedOverdraw => 3,
                ibex_vm::StopReason::DeadlineExceeded | ibex_vm::StopReason::Interrupted => 4,
                ibex_vm::StopReason::Oom(_) => 5,
            };
        }
        match err.kind.as_str() {
            "out_of_fuel" | "nested_overdraw" => 3,
            "deadline_exceeded" | "aborted" | "interrupted" | "cancelled" => 4,
            "oom" => 5,
            _ => 1,
        }
    }

    /// Deterministic, redaction-aware, token-budgeted text rendering (`LLP 0016.003 §2.5`).
    pub fn render(&self, max_bytes: usize) -> String {
        render_turn_report(self, max_bytes, &RedactionPolicy::default())
    }

    pub fn render_with_redaction(&self, max_bytes: usize, redaction: &RedactionPolicy) -> String {
        render_turn_report(self, max_bytes, redaction)
    }
}

/// Lightweight, zero-heap-copy handle returned by `AgentSession::plan()` and consumed by
/// `AgentSession::commit_plan()` (`LLP 0017.000 §2.5`).
#[derive(Clone, Debug)]
pub struct PlanHandle {
    pub base_state_digest: String,
    pub expected_turn_count: u64,
    pub source: String,
    pub filename: String,
    pub input: Option<JsonValue>,
    /// Effective tool grant policy active during `plan()` (intersected on `commit_plan()` so
    /// committing can never widen the tool grant!).
    pub grant_policy: TurnGrantPolicy,
    /// Ordered `(tool_name, requested_args_sha256)` sequence staged during `plan()`.
    pub approved_effects: Vec<(String, String)>,
}

/// Output of `AgentSession::plan()` — dry-run execution where `Effect`/`Idempotent` tools are
/// staged without executing and the heap is rolled back cleanly after the turn.
#[derive(Clone, Debug)]
pub struct IntendedEffectPlan {
    pub report: AgentTurnReport,
    pub staged_effects: Vec<StagedEffect>,
    pub handle: PlanHandle,
}

/// Zero-fuel static check report returned by `AgentSession::check()` (`LLP 0017.002 §2.3`).
#[derive(Clone, Debug)]
pub struct CheckReport {
    pub ok: bool,
    pub manifest: Option<StaticCapabilityManifest>,
    pub preflight_diagnostics: Vec<PreflightDiagnostic>,
    pub compile_diagnostics: Vec<CompileDiagnostic>,
    pub declared_bindings: Vec<String>,
    pub error: Option<String>,
}

/// Per-blob host authority passed when importing a binary `IBXC` v2 checkpoint envelope
/// (`LLP 0017.000 §2.2`). Host authority dominates envelope claims:
/// `taint_mask = env_taint | min_taint_mask`, `guest_readable = env_readable && allow_guest_read`.
#[derive(Clone, Debug)]
pub struct ImportBlobAuthority {
    pub bytes: Arc<[u8]>,
    pub min_taint_mask: u64,
    pub allow_guest_read: bool,
}

/// Session-level host authority floors enforced on `IBXC` v2 checkpoint import (`LLP 0017.000 §2.2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ImportHostAuthority {
    pub min_taint_mask: u64,
    pub min_turn_epoch: u64,
}

/// Immutable compiled snippet handle (`LLP 0016.000 §2.6`) reusable across parameterized inputs.
#[derive(Clone, Debug)]
pub struct PreparedTurn {
    pub(crate) source: String,
    pub(crate) filename: String,
    pub(crate) stateful_session: bool,
    pub(crate) compiled: Arc<CompiledSnippet>,
    pub(crate) persisted_bindings_digest: String,
    pub(crate) registry_digest: String,
    pub(crate) workspace_digest: String,
    pub(crate) prelude_digest: String,
    pub(crate) web_core_fingerprint: String,
    pub(crate) limits_digest: String,
    pub(crate) admit_policy_digest: String,
    pub(crate) strict_preflight: bool,
}

impl PreparedTurn {
    pub fn filename(&self) -> &str {
        &self.filename
    }

    pub fn ibc_sha256(&self) -> &str {
        &self.compiled.ibc_sha256
    }

    pub fn manifest(&self) -> &StaticCapabilityManifest {
        &self.compiled.manifest
    }

    pub fn preflight_diagnostics(&self) -> &[PreflightDiagnostic] {
        &self.compiled.preflight_diagnostics
    }

    pub fn declared_bindings(&self) -> &[String] {
        &self.compiled.declared_bindings
    }
}

/// Errors returned by sandbox construction, checkpointing, replay, or durable resume APIs.
#[derive(Debug)]
pub enum AgentError {
    Vm(VmError),
    Compile(CompileError),
    NotQuiescent(String),
    FeatureNotEnabled(String),
    Snapshot(String),
    ReplayDiverged(ReplayDivergence),
    Replay(String),
    UnresolvedIndeterminateEffects(Vec<String>),
    OrphanedCommittedEffects {
        diverged_at_seq: u64,
        orphaned: Vec<String>,
    },
    BudgetExhausted(String),
    PlanStale(String),
    InvalidConfig(String),
}

impl fmt::Display for AgentError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Vm(e) => write!(f, "vm error: {e}"),
            Self::Compile(e) => write!(f, "compile error: {e}"),
            Self::NotQuiescent(m) => write!(f, "session not quiescent: {m}"),
            Self::FeatureNotEnabled(m) => write!(f, "feature not enabled: {m}"),
            Self::Snapshot(m) => write!(f, "snapshot error: {m}"),
            Self::ReplayDiverged(d) => write!(f, "{d}"),
            Self::Replay(m) => write!(f, "replay error: {m}"),
            Self::UnresolvedIndeterminateEffects(keys) => write!(
                f,
                "cannot resume with unresolved indeterminate effects: [{}]",
                keys.join(", ")
            ),
            Self::OrphanedCommittedEffects {
                diverged_at_seq,
                orphaned,
            } => write!(
                f,
                "resume diverged at call #{diverged_at_seq} leaving orphaned committed effects: [{}]",
                orphaned.join(", ")
            ),
            Self::BudgetExhausted(m) => write!(f, "budget exhausted: {m}"),
            Self::PlanStale(m) => write!(f, "plan stale: {m}"),
            Self::InvalidConfig(m) => write!(f, "invalid config: {m}"),
        }
    }
}

impl std::error::Error for AgentError {}

impl From<VmError> for AgentError {
    fn from(e: VmError) -> Self {
        Self::Vm(e)
    }
}

impl From<CompileError> for AgentError {
    fn from(e: CompileError) -> Self {
        Self::Compile(e)
    }
}

/// Stateless Code Mode sandbox sharing an immutable pre-warmed `Arc<RealmTemplate>` and
/// bounded [`CompileCache`]. Every `eval()` executes in a cleanly reset realm (~33 µs reset).
pub struct AgentSandbox {
    session: Mutex<AgentSession>,
    pub(crate) config: AgentSandboxConfig,
    pub(crate) registry: ToolRegistry,
    pub(crate) template: Arc<RealmTemplate>,
    pub(crate) cache: Arc<Mutex<CompileCache>>,
}

impl AgentSandbox {
    pub fn new(registry: ToolRegistry, config: AgentSandboxConfig) -> Result<Self, AgentError> {
        let cache = Arc::new(Mutex::new(CompileCache::new(config.compile_cache_capacity)));
        let session = AgentSession::new_with_shared_cache(
            registry.clone(),
            config.clone(),
            Arc::new(TaskBudget::default()),
            Arc::clone(&cache),
            false,
        )?;
        let template = session.base_template();
        Ok(Self {
            session: Mutex::new(session),
            config,
            registry,
            template,
            cache,
        })
    }

    pub fn config(&self) -> &AgentSandboxConfig {
        &self.config
    }

    pub fn registry(&self) -> &ToolRegistry {
        &self.registry
    }

    pub fn template(&self) -> Arc<RealmTemplate> {
        Arc::clone(&self.template)
    }

    pub fn shared_cache(&self) -> Arc<Mutex<CompileCache>> {
        Arc::clone(&self.cache)
    }

    pub fn put_module(&self, path: &str, source: impl Into<String>) -> Result<String, AgentError> {
        self.session.lock().unwrap().put_module(path, source)
    }

    pub fn put_artifact(&self, rec: ArtifactHandleRecord) -> Result<OpaqueHandleId, AgentError> {
        self.session.lock().unwrap().put_artifact(rec)
    }

    pub fn artifact_store(&self) -> Arc<Mutex<ArtifactStore>> {
        self.session.lock().unwrap().artifact_store()
    }

    pub fn workspace_snapshot(&self) -> AgentWorkspace {
        self.session.lock().unwrap().workspace().clone()
    }

    /// Generate live TypeScript ambient declarations (realm + Web Core + artifacts + tools).
    pub fn emit_dts(&self) -> String {
        self.session.lock().unwrap().emit_dts()
    }

    pub fn emit_dts_filtered(
        &self,
        prefix: Option<&str>,
        max_bytes: Option<usize>,
        compact: bool,
        visible_filter: Option<&BTreeSet<String>>,
    ) -> String {
        let mut s = self.session.lock().unwrap().emit_dts_filtered(
            prefix,
            max_bytes,
            compact,
            visible_filter,
        );
        if !compact && prefix.is_none() && max_bytes.is_none() {
            let wc = web_core_dts_fragment(&self.config.web_core);
            if !wc.is_empty() {
                s.push('\n');
                s.push_str(&wc);
            }
        }
        s
    }

    pub fn environment_card(&self) -> String {
        self.session.lock().unwrap().environment_card()
    }

    pub fn cache_stats(&self) -> (u64, u64) {
        let c = self.cache.lock().unwrap();
        (c.hits, c.misses)
    }

    /// Compile a stateless snippet once into a reusable [`PreparedTurn`].
    pub fn prepare(&self, source: &str, filename: &str) -> Result<PreparedTurn, AgentError> {
        self.session.lock().unwrap().prepare(source, filename)
    }

    /// Execute a [`PreparedTurn`] in a fresh reset realm with parameterized `input`.
    pub fn run_prepared(&self, prepared: &PreparedTurn, input: JsonValue) -> AgentTurnReport {
        let mut sess = self.session.lock().unwrap();
        if let Err(e) = sess.reset_stateless_for_fresh_turn() {
            return make_reset_error_report(e);
        }
        sess.run_prepared(prepared, input)
    }

    /// Evaluate a JS/TS snippet in a cleanly reset stateless realm.
    pub fn eval(&self, source: &str, filename: &str) -> AgentTurnReport {
        self.eval_with_options(source, filename, TurnOptions::default())
    }

    pub fn eval_with_interrupt(
        &self,
        source: &str,
        filename: &str,
        interrupt: Option<InterruptHandle>,
    ) -> AgentTurnReport {
        self.eval_with_options(
            source,
            filename,
            TurnOptions {
                interrupt,
                ..TurnOptions::default()
            },
        )
    }

    pub fn eval_with_options(
        &self,
        source: &str,
        filename: &str,
        opts: TurnOptions<'_>,
    ) -> AgentTurnReport {
        let mut sess = self.session.lock().unwrap();
        if let Err(e) = sess.reset_stateless_for_fresh_turn() {
            return make_reset_error_report(e);
        }
        sess.eval_with_options(source, filename, opts)
    }

    /// Evaluate a stateless snippet while recording a portable v2 causal [`ReplayBundle`].
    pub fn eval_with_record(
        &self,
        source: &str,
        filename: &str,
    ) -> (AgentTurnReport, ReplayBundle) {
        let mut sess = self.session.lock().unwrap();
        if let Err(e) = sess.reset_stateless_for_fresh_turn() {
            let report = make_reset_error_report(e);
            let bundle = ReplayBundle {
                format_version: crate::replay::REPLAY_FORMAT_VERSION,
                engine_abi_tag: crate::snippet::AGENT_COMPILER_ABI_TAG.to_owned(),
                source_sha256: crate::replay::sha256_hex(source.as_bytes()),
                ibc_sha256: String::new(),
                base_state_digest: sess.compute_base_state_digest(),
                source: source.to_owned(),
                filename: filename.to_owned(),
                is_typescript: self.config.is_typescript,
                stateful_session: false,
                initial_now_ms: self.config.initial_now_ms,
                tz_offset_minutes: self.config.tz_offset_minutes,
                seed: self.config.seed,
                fuel_budget: self.config.fuel_budget,
                max_heap_bytes: self.config.max_heap_bytes,
                workspace_modules: Default::default(),
                artifacts: Default::default(),
                base_checkpoint_envelope: None,
                events: Vec::new(),
                final_result: None,
                final_error: report.error.as_ref().map(|er| er.message.clone()),
                final_fuel_spent: 0,
                logs: Vec::new(),
                taint_mask: 0,
            };
            return (report, bundle);
        }
        sess.eval_with_record(source, filename)
    }

    /// Deterministically replay a recorded v2 [`ReplayBundle`] completely offline with zero live
    /// tool invocations and strict divergence verification (`LLP 0016.002 §2.2`).
    pub fn replay(&self, bundle: &ReplayBundle) -> Result<AgentTurnReport, AgentError> {
        crate::replay_exec::replay_bundle_offline_with_limits(
            bundle,
            &self.registry,
            &self.config,
            None,
            ReplayLimits::default(),
        )
    }

    /// Deterministically replay a recorded [`ReplayBundle`] offline with explicit host resource
    /// ceilings (`max_heap_bytes`, `max_fuel_budget`, `timeout`).
    pub fn replay_with_limits(
        bundle: &ReplayBundle,
        limits: ReplayLimits,
    ) -> Result<AgentTurnReport, AgentError> {
        crate::replay_exec::replay_bundle_offline_with_limits(
            bundle,
            &ToolRegistry::new(),
            &AgentSandboxConfig::default(),
            None,
            limits,
        )
    }

    /// Replay a recorded bundle anchored to an explicit starting [`Checkpoint`].
    pub fn replay_from_checkpoint(
        &self,
        bundle: &ReplayBundle,
        checkpoint: &Checkpoint,
    ) -> Result<AgentTurnReport, AgentError> {
        crate::replay_exec::replay_bundle_offline_with_limits(
            bundle,
            &self.registry,
            &self.config,
            Some(checkpoint),
            ReplayLimits::default(),
        )
    }
}

pub(crate) fn compute_config_limits_and_admit_digests(cfg: &AgentSandboxConfig) -> (String, String) {
    (
        digest_compile_limits(&cfg.compile_limits),
        digest_admit_policy(&cfg.admit_policy),
    )
}

fn make_reset_error_report(err: AgentError) -> AgentTurnReport {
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
        error: Some(TurnError {
            kind: "reset_error".into(),
            message: format!("stateless sandbox reset failed: {err}"),
            diagnostics: Vec::new(),
            thrown: None,
            stop_context: None,
        }),
        hint: None,
        trace: None,
        rendered: None,
    }
}
