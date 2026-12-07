//! Stateful [`AgentSession`], fast `Arc<RealmTemplate>` [`Checkpoint`] (+ versioned durable
//! `IBS0` envelope), transactional rollback with monotonic lineage authority, single-`Vm`
//! `fork()`, `PreparedTurn`, unified stepped async/approval/pause execution, and `eval_resuming`
//! (`LLP 0016.000`–`LLP 0016.005`).
//!
//! @ref LLP 0016.000#25-fast-arcrealmtemplate-checkpoints-monotonic-lineage-authority--single-vm-fork — fast Checkpoint, rollback & single-Vm fork
//! @ref LLP 0016.002#21-unified-async-turn-driver--unambiguous-timertool-rule-cratesibex-agentsrcdriverrs-srcsessionrs — unified async turn loop

use crate::approval::{ApprovalDecision, ApprovalRequest};
use crate::artifacts::{
    ARTIFACTS_DTS_FRAGMENT, ArtifactHandleRecord, ArtifactStore, get_session_scope_object,
    init_agent_realm_slot, install_artifacts_namespace, mint_artifact_ref_js,
    rebind_artifact_callbacks, recover_artifact_brand,
};
use crate::driver::{
    AsyncCallError, AsyncCallReply, AsyncReturnPayload, AsyncToolHost, AsyncWaitStatus,
    PauseAction, PauseHandler, PromisePoll, TrackedAsyncCall, TurnDriver,
    drain_microtasks_with_pause, drive_timers_and_microtasks, poll_promise, run_stepped_with_pause,
    with_active_driver_scope,
};
use crate::hints::{build_environment_card, runtime_error_hint};
use crate::json::{JsonValue, js_to_json, json_to_js, validate_json_schema_with_artifacts};
use crate::preflight::TurnGrantPolicy;
use crate::replay::{
    EffectReceiptStatus, REPLAY_FORMAT_VERSION, ReplayBundle, ReplayEvent, ReplayJournal,
    ReplayPayload, ReplayValue, ResumeOptions, canonical_args_sha256, sha256_hex,
};
use crate::replay_exec::ReplayAsyncHost;
use crate::sandbox::{
    AgentError, AgentLogEntry, AgentSandboxConfig, AgentTurnReport, IntendedEffectPlan,
    MAX_LOG_BYTES, MAX_LOG_ENTRIES, PreparedTurn, SessionBindingSummary, TurnError, TurnOptions,
    compute_config_limits_and_admit_digests,
};
use crate::snippet::{
    AGENT_COMPILER_ABI_TAG, CompileCache, CompileCacheKey, CompiledSnippet, SnippetCompileRequest,
    compile_agent_snippet, digest_binding_names, digest_tool_metas,
};
use crate::tools::{
    EffectMode, ResumeState, TaskBudget, ToolRegistry, ToolRuntimeState, alloc_vm_u8_array,
    materialize_replay_payload,
};
use crate::trace::{
    AgentFuelProfiler, StateDiff, TurnTrace, capture_oom_shape_census, render_turn_report,
};
use crate::web_core::{
    LivePreludeModuleMeta, WebCoreProfile, agent_external_natives, install_aot_preludes,
    install_web_core, introspect_live_preludes, lockdown_agent_realm, web_core_dts_fragment,
};
use crate::workspace::AgentWorkspace;
use ibex_heap::{CellHeader, CellKind, ObjectCell};
use ibex_seam::direct::{new_plain_object, set_plain_prop};
use ibex_seam::handle::{OpaqueHandleBrand, OpaqueHandleId, read_opaque_handle_js};
use ibex_value::Value;
use ibex_vm::object::{get_prop_by_atom, read_own_slot};
use ibex_vm::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use ibex_vm::{
    CapSlot, HostConsole, HostEnv, HostRng, InterruptHandle, RealmTemplate, StopReason, Vm,
    VmConfig, VmError, restore_snapshot_with_caps, save_snapshot_with_prelude_caps,
    summarize_value_shape,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const DEFAULT_SEED_NONZERO: u64 = 0x9e37_79b9_7f4a_7c15;

mod checkpoint;
mod exec;
mod inspect;
mod plan;
mod reply;
pub use checkpoint::{Checkpoint, CheckpointArtifactManifestEntry};
pub use inspect::{enumerate_global_chain, infer_ts_type_of_js};
use exec::TurnRunErr;
use reply::{extract_scope_cell_inert, store_result_register};

/// Unified stateful (or stateless) agent session owning one live `Vm`, private `__ibex$scope`,
/// `TurnDriver`, `AgentWorkspace`, `ArtifactStore`, and fast `Arc<RealmTemplate>` checkpoints.
pub struct AgentSession {
    vm: Vm,
    driver: TurnDriver,
    registry: ToolRegistry,
    config: AgentSandboxConfig,
    stateful_session: bool,
    tool_state: Arc<Mutex<ToolRuntimeState>>,
    tool_slots: Vec<(String, CapSlot)>,
    artifact_slots: Vec<(String, CapSlot)>,
    base_tool_slots: Vec<(String, CapSlot)>,
    base_artifact_slots: Vec<(String, CapSlot)>,
    adopted_checkpoint: bool,
    artifact_brand: OpaqueHandleBrand,
    artifact_store: Arc<Mutex<ArtifactStore>>,
    workspace: AgentWorkspace,
    session_binding_names: BTreeSet<String>,
    base_template: Arc<RealmTemplate>,
    cache: Arc<Mutex<CompileCache>>,
    rng_state: Arc<AtomicU64>,
    turn_count: u64,
    fork_counter: u64,
    base_state_chain: String,
    custom_rng: Option<HostRng>,
    live_preludes: Vec<LivePreludeModuleMeta>,
    global_env_names: Arc<BTreeSet<String>>,
}

impl AgentSession {
    pub fn new(
        registry: ToolRegistry,
        config: AgentSandboxConfig,
        task_budget: Arc<TaskBudget>,
    ) -> Result<Self, AgentError> {
        let cache = Arc::new(Mutex::new(CompileCache::new(config.compile_cache_capacity)));
        Self::new_with_shared_cache(registry, config, task_budget, cache, true)
    }

    pub fn new_with_shared_cache(
        registry: ToolRegistry,
        config: AgentSandboxConfig,
        task_budget: Arc<TaskBudget>,
        cache: Arc<Mutex<CompileCache>>,
        stateful_session: bool,
    ) -> Result<Self, AgentError> {
        config
            .web_core
            .validate_features()
            .map_err(AgentError::FeatureNotEnabled)?;

        let rng_seed = if config.seed == 0 {
            DEFAULT_SEED_NONZERO
        } else {
            config.seed
        };
        let rng_state = Arc::new(AtomicU64::new(rng_seed));
        let driver = TurnDriver::new(config.initial_now_ms, config.max_virtual_advance_ms);
        let artifact_store = Arc::new(Mutex::new(ArtifactStore::default()));
        let mut st = ToolRuntimeState::new(task_budget);
        st.session_id = config.session_id.clone();
        st.validate_outputs = config.validate_tool_outputs;
        st.approval_gate = config.approval_gate.clone();
        st.approval_resolver = config.approval_resolver.clone();
        st.effect_sink = config.effect_sink.clone();
        st.artifact_store = Some(Arc::clone(&artifact_store));
        st.record_tainted_outputs = config.record_tainted_outputs;
        st.secret_redactor = config.secret_redactor.clone();
        let tool_state = Arc::new(Mutex::new(st));

        // Unified `boot_agent_realm`: timers -> web_slot(3) -> web-core -> artifacts -> tools ->
        // AOT preludes -> lockdown -> capture base RealmTemplate!
        let mut vm = Vm::new(VmConfig {
            max_heap_bytes: config.max_heap_bytes,
            hardened_va_cage: config.hardened_va_cage,
            fuel_budget: u64::MAX,
            host_env: build_host_env(
                &driver,
                &config,
                Arc::clone(&rng_state),
                None,
                None,
                None,
            ),
            external_natives: agent_external_natives(&config.web_core),
            ..VmConfig::default()
        })?;

        if config.enable_virtual_timers {
            TurnDriver::install_globals(&mut vm)?;
        }
        let artifact_brand = init_agent_realm_slot(&mut vm)?;
        tool_state.lock().unwrap().artifact_brand = Some(artifact_brand);

        install_web_core(&mut vm, &config.web_core).map_err(AgentError::InvalidConfig)?;

        let artifact_slots = install_artifacts_namespace(
            &mut vm,
            artifact_brand,
            Arc::clone(&artifact_store),
            Arc::clone(&tool_state),
        )?;
        let tool_slots = registry.install_into_vm(&mut vm, Arc::clone(&tool_state))?;

        // Run AOT precompiled preludes with effectful tools disabled!
        if !config.prelude_ibcs.is_empty() {
            tool_state.lock().unwrap().effect_mode = EffectMode::Forbid;
            let pre_res = install_aot_preludes(&mut vm, &config.prelude_ibcs);
            tool_state.lock().unwrap().effect_mode = EffectMode::Allow;
            pre_res.map_err(AgentError::InvalidConfig)?;
        }

        lockdown_agent_realm(&mut vm, &config.web_core, config.freeze_global_this);
        let live_preludes = introspect_live_preludes(&vm);
        let global_env_names = Arc::new(enumerate_global_chain(&vm));

        let all_slots: Vec<CapSlot> = tool_slots
            .iter()
            .chain(artifact_slots.iter())
            .map(|(_, s)| *s)
            .collect();
        let base_template = Arc::new(
            vm.capture_realm_template_with_prelude_caps(Value::UNDEFINED, &all_slots)
                .map_err(|e| AgentError::Snapshot(format!("base template capture: {e}")))?,
        );

        let sess = Self {
            vm,
            driver,
            registry,
            config,
            stateful_session,
            tool_state,
            tool_slots: tool_slots.clone(),
            artifact_slots: artifact_slots.clone(),
            base_tool_slots: tool_slots,
            base_artifact_slots: artifact_slots,
            adopted_checkpoint: false,
            artifact_brand,
            artifact_store,
            workspace: AgentWorkspace::default(),
            session_binding_names: BTreeSet::new(),
            base_template,
            cache,
            rng_state,
            turn_count: 0,
            fork_counter: 0,
            base_state_chain: "genesis".to_owned(),
            custom_rng: None,
            live_preludes,
            global_env_names,
        };
        Ok(sess)
    }

    /// Single-`Vm` construction directly from a [`Checkpoint`] (`LLP 0016.000 §2.5`) — boots
    /// ONE `Vm`, never two!
    pub fn from_checkpoint(
        ckpt: &Checkpoint,
        registry: ToolRegistry,
        config: AgentSandboxConfig,
        task_budget: Arc<TaskBudget>,
    ) -> Result<Self, AgentError> {
        let mut cfg = config;
        cfg.max_heap_bytes = ckpt.max_heap_bytes;
        cfg.web_core = ckpt.web_core.clone();
        Self::from_checkpoint_inner(ckpt, registry, cfg, task_budget, None)
    }

    pub(crate) fn from_checkpoint_with_cache(
        ckpt: &Checkpoint,
        registry: ToolRegistry,
        config: AgentSandboxConfig,
        task_budget: Arc<TaskBudget>,
        shared_cache: Arc<Mutex<CompileCache>>,
    ) -> Result<Self, AgentError> {
        let mut cfg = config;
        cfg.max_heap_bytes = ckpt.max_heap_bytes;
        cfg.web_core = ckpt.web_core.clone();
        Self::from_checkpoint_inner(ckpt, registry, cfg, task_budget, Some(shared_cache))
    }

    pub(crate) fn from_checkpoint_with_registry(
        ckpt: &Checkpoint,
        registry: ToolRegistry,
        config: AgentSandboxConfig,
    ) -> Result<Self, AgentError> {
        Self::from_checkpoint_inner(
            ckpt,
            registry,
            config,
            Arc::new(TaskBudget::default()),
            None,
        )
    }

    fn from_checkpoint_inner(
        ckpt: &Checkpoint,
        registry: ToolRegistry,
        config: AgentSandboxConfig,
        task_budget: Arc<TaskBudget>,
        shared_cache: Option<Arc<Mutex<CompileCache>>>,
    ) -> Result<Self, AgentError> {
        config
            .web_core
            .validate_features()
            .map_err(AgentError::FeatureNotEnabled)?;
        let rng_state = Arc::new(AtomicU64::new(ckpt.rng_state.max(1)));
        let mut driver = TurnDriver::new(ckpt.driver_now_ms, config.max_virtual_advance_ms);
        driver.restore_state(
            ckpt.driver_now_ms,
            ckpt.driver_initial_ms,
            ckpt.driver_next_timer_id,
        );
        let artifact_store = Arc::new(Mutex::new(ckpt.artifact_store.clone()));
        let mut st = ToolRuntimeState::new(task_budget);
        st.session_id = config.session_id.clone();
        st.taint_mask = ckpt.taint_mask;
        st.turn_epoch = ckpt.turn_epoch;
        if ckpt.imported {
            st.branch_id = "import-1".to_owned();
        }
        st.validate_outputs = config.validate_tool_outputs;
        st.approval_gate = config.approval_gate.clone();
        st.approval_resolver = config.approval_resolver.clone();
        st.effect_sink = config.effect_sink.clone();
        st.artifact_store = Some(Arc::clone(&artifact_store));
        st.record_tainted_outputs = config.record_tainted_outputs;
        st.secret_redactor = config.secret_redactor.clone();
        let tool_state = Arc::new(Mutex::new(st));

        // First boot ONE Vm with placeholder artifact callbacks, recover the authentic brand
        // sentinel from `vm.web_slot(3)`, then immediately rebind with the real brand!
        let mut init_bindings = registry
            .rebind_callbacks(&ckpt.tool_slots, Arc::clone(&tool_state))
            .map_err(AgentError::Snapshot)?;
        for (_, slot) in &ckpt.artifact_slots {
            init_bindings.push((
                *slot,
                Box::new(|_vm: &mut Vm, _slot: CapSlot, _args: &[Value]| Ok(Value::UNDEFINED)),
            ));
        }

        let vm_cfg = VmConfig {
            max_heap_bytes: ckpt.max_heap_bytes,
            hardened_va_cage: config.hardened_va_cage,
            fuel_budget: u64::MAX,
            host_env: build_host_env(
                &driver,
                &config,
                Arc::clone(&rng_state),
                None,
                None,
                None,
            ),
            external_natives: agent_external_natives(&ckpt.web_core),
            ..VmConfig::default()
        };
        let (mut vm, _) = Vm::from_template_with_caps(&ckpt.template, vm_cfg, init_bindings)?;
        let artifact_brand = recover_artifact_brand(&mut vm).map_err(AgentError::Snapshot)?;
        tool_state.lock().unwrap().artifact_brand = Some(artifact_brand);

        // Rebind real artifact + tool callbacks cleanly via in-place reset (0 extra mmap!).
        let mut real_bindings = registry
            .rebind_callbacks(&ckpt.tool_slots, Arc::clone(&tool_state))
            .map_err(AgentError::Snapshot)?;
        real_bindings.extend(rebind_artifact_callbacks(
            &ckpt.artifact_slots,
            artifact_brand,
            Arc::clone(&artifact_store),
            Arc::clone(&tool_state),
        ));
        vm.reset_from_template_with_caps(&ckpt.template, real_bindings)?;
        let live_preludes = introspect_live_preludes(&vm);
        let global_env_names = Arc::new(enumerate_global_chain(&vm));

        let cache = shared_cache
            .unwrap_or_else(|| Arc::new(Mutex::new(CompileCache::new(config.compile_cache_capacity))));
        Ok(Self {
            vm,
            driver,
            registry,
            config,
            stateful_session: ckpt.is_stateful,
            tool_state,
            tool_slots: ckpt.tool_slots.clone(),
            artifact_slots: ckpt.artifact_slots.clone(),
            base_tool_slots: ckpt.tool_slots.clone(),
            base_artifact_slots: ckpt.artifact_slots.clone(),
            adopted_checkpoint: ckpt.imported,
            artifact_brand,
            artifact_store,
            workspace: ckpt.workspace.clone(),
            session_binding_names: ckpt.session_binding_names.clone(),
            base_template: Arc::clone(&ckpt.template),
            cache,
            rng_state,
            turn_count: 0,
            fork_counter: 0,
            base_state_chain: ckpt.base_state_chain.clone(),
            custom_rng: None,
            live_preludes,
            global_env_names,
        })
    }

    pub fn base_template(&self) -> Arc<RealmTemplate> {
        Arc::clone(&self.base_template)
    }

    pub fn config(&self) -> &AgentSandboxConfig {
        &self.config
    }

    pub fn registry(&self) -> &ToolRegistry {
        &self.registry
    }

    pub fn workspace(&self) -> &AgentWorkspace {
        &self.workspace
    }

    pub fn workspace_mut(&mut self) -> &mut AgentWorkspace {
        &mut self.workspace
    }

    pub fn put_module(&mut self, path: &str, source: impl Into<String>) -> Result<String, AgentError> {
        self.workspace
            .put_module(path, source)
            .map_err(AgentError::InvalidConfig)
    }

    pub fn remove_module(&mut self, path: &str) -> Result<bool, AgentError> {
        self.workspace
            .remove_module(path)
            .map_err(AgentError::InvalidConfig)
    }

    pub fn artifact_brand(&self) -> OpaqueHandleBrand {
        self.artifact_brand
    }

    pub fn artifact_store(&self) -> Arc<Mutex<ArtifactStore>> {
        Arc::clone(&self.artifact_store)
    }

    pub fn put_artifact(&self, rec: ArtifactHandleRecord) -> Result<OpaqueHandleId, AgentError> {
        self.artifact_store
            .lock()
            .unwrap()
            .put(rec)
            .map_err(AgentError::InvalidConfig)
    }

    pub fn taint_mask(&self) -> u64 {
        self.tool_state.lock().unwrap().taint_mask
    }

    pub fn turn_epoch(&self) -> u64 {
        self.tool_state.lock().unwrap().turn_epoch
    }

    pub fn task_budget(&self) -> Arc<TaskBudget> {
        Arc::clone(&self.tool_state.lock().unwrap().task_budget)
    }

    pub fn session_id(&self) -> String {
        self.tool_state.lock().unwrap().session_id.clone()
    }

    pub fn vm(&self) -> &Vm {
        &self.vm
    }

    pub fn cache_stats(&self) -> (u64, u64) {
        let c = self.cache.lock().unwrap();
        (c.hits, c.misses)
    }

    pub(crate) fn install_custom_rng(&mut self, rng: HostRng) {
        self.custom_rng = Some(rng);
    }

    pub fn compute_base_state_digest(&self) -> String {
        let prelude_dig = self.prelude_digest();
        let raw = format!(
            "{}|{}|{}|{}|{}|{}|{}|{}|{}",
            AGENT_COMPILER_ABI_TAG,
            self.config.web_core.fingerprint(),
            self.config.initial_now_ms,
            self.config.tz_offset_minutes,
            self.config.seed,
            prelude_dig,
            self.workspace.merkle_digest(),
            digest_binding_names(&self.session_binding_names),
            self.base_state_chain,
        );
        sha256_hex(raw.as_bytes())
    }

    pub(crate) fn advance_base_state_chain(&mut self, source: &str, report: &AgentTurnReport) {
        if !self.stateful_session {
            return;
        }
        let mut ledger_sig = String::new();
        for e in &report.effect_ledger.entries {
            ledger_sig.push_str(&e.tool);
            ledger_sig.push(':');
            ledger_sig.push_str(&e.requested_args_sha256);
            ledger_sig.push(':');
            ledger_sig.push_str(match &e.status {
                crate::replay::EffectReceiptStatus::Committed { .. } => "C",
                crate::replay::EffectReceiptStatus::Failed { .. } => "F",
                crate::replay::EffectReceiptStatus::NotDispatched => "N",
                crate::replay::EffectReceiptStatus::Indeterminate => "I",
                crate::replay::EffectReceiptStatus::Pending => "P",
            });
            ledger_sig.push(';');
        }
        let res_sig = report
            .result_json
            .as_ref()
            .map(JsonValue::to_json_string)
            .or_else(|| report.result_summary.clone())
            .unwrap_or_default();
        let err_sig = report
            .error
            .as_ref()
            .map(|e| format!("{}:{}", e.kind, e.message))
            .unwrap_or_default();
        let step = format!(
            "{}|turn:{}|src:{}|ok:{}|res:{}|err:{}|ws:{}|binds:{}|rng:{}|taint:{:x}|ledger:{}",
            self.base_state_chain,
            self.turn_count,
            sha256_hex(source.as_bytes()),
            report.ok,
            sha256_hex(res_sig.as_bytes()),
            sha256_hex(err_sig.as_bytes()),
            self.workspace.merkle_digest(),
            digest_binding_names(&self.session_binding_names),
            self.rng_state.load(Ordering::Relaxed),
            report.taint_mask,
            sha256_hex(ledger_sig.as_bytes()),
        );
        self.base_state_chain = sha256_hex(step.as_bytes());
    }

    /// Monotonically advance `turn_epoch` to at least `floor` (used when rebuilding a session
    /// on worker `initTools` so idempotency keys NEVER collide across registry replacements!).
    pub fn advance_turn_epoch_to(&mut self, floor: u64) {
        let mut st = self.tool_state.lock().unwrap();
        if st.turn_epoch < floor {
            st.turn_epoch = floor;
        }
    }

    fn prelude_digest(&self) -> String {
        if self.config.prelude_ibcs.is_empty() && self.live_preludes.is_empty() {
            return "none".to_owned();
        }
        let mut joined = String::new();
        for p in &self.config.prelude_ibcs {
            joined.push_str(&format!("cfg:{}={}\n", p.name, p.digest()));
        }
        for lp in &self.live_preludes {
            joined.push_str(&format!("live:{}:", lp.name));
            for e in &lp.exports {
                joined.push_str(&e.name);
                joined.push(',');
            }
            joined.push('\n');
        }
        sha256_hex(joined.as_bytes())
    }

    /// Compile a snippet once into an immutable [`PreparedTurn`].
    pub fn prepare(&self, source: &str, filename: &str) -> Result<PreparedTurn, AgentError> {
        let compiled = self.compile_or_cached(source, filename)?;
        let (limits_digest, admit_policy_digest) =
            compute_config_limits_and_admit_digests(&self.config);
        let allowed = self.tool_state.lock().unwrap().allowed_tools.clone();
        Ok(PreparedTurn {
            source: source.to_owned(),
            filename: filename.to_owned(),
            stateful_session: self.stateful_session,
            compiled: Arc::new(compiled),
            persisted_bindings_digest: digest_binding_names(&self.session_binding_names),
            registry_digest: digest_tool_metas(&self.registry.metas(), allowed.as_ref()),
            workspace_digest: self.workspace.merkle_digest(),
            prelude_digest: self.prelude_digest(),
            web_core_fingerprint: self.config.web_core.fingerprint(),
            limits_digest,
            admit_policy_digest,
            strict_preflight: self.config.strict_preflight,
        })
    }

    /// Execute a [`PreparedTurn`] with parameterized `input`, re-verifying compilation environment
    /// compatibility (recompiling transparently if session bindings/workspace/registry changed).
    pub fn run_prepared(&mut self, prepared: &PreparedTurn, input: JsonValue) -> AgentTurnReport {
        self.run_prepared_with_options(
            prepared,
            TurnOptions {
                input: Some(input),
                ..TurnOptions::default()
            },
        )
    }

    /// Execute a [`PreparedTurn`] with full [`TurnOptions`] (including `AsyncToolHost`,
    /// `PauseHandler`, `grant_policy`, `fuel_budget`, `timeout`, `stream_log_sink`).
    pub fn run_prepared_with_options(
        &mut self,
        prepared: &PreparedTurn,
        opts: TurnOptions<'_>,
    ) -> AgentTurnReport {
        self.eval_prepared_with_mode(prepared, EffectMode::Allow, opts)
    }

    pub(crate) fn eval_prepared_with_mode(
        &mut self,
        prepared: &PreparedTurn,
        effect_mode: EffectMode,
        opts: TurnOptions<'_>,
    ) -> AgentTurnReport {
        let allowed = self.tool_state.lock().unwrap().allowed_tools.clone();
        let (limits_digest, admit_policy_digest) =
            compute_config_limits_and_admit_digests(&self.config);
        let env_matches = prepared.stateful_session == self.stateful_session
            && prepared.persisted_bindings_digest
                == digest_binding_names(&self.session_binding_names)
            && prepared.registry_digest
                == digest_tool_metas(&self.registry.metas(), allowed.as_ref())
            && prepared.workspace_digest == self.workspace.merkle_digest()
            && prepared.prelude_digest == self.prelude_digest()
            && prepared.web_core_fingerprint == self.config.web_core.fingerprint()
            && prepared.limits_digest == limits_digest
            && prepared.admit_policy_digest == admit_policy_digest
            && prepared.strict_preflight == self.config.strict_preflight;

        let compiled = if env_matches {
            (*prepared.compiled).clone()
        } else {
            match self.compile_or_cached(&prepared.source, &prepared.filename) {
                Ok(c) => c,
                Err(e) => return self.make_compile_error_report(e),
            }
        };
        self.execute_compiled(
            compiled,
            &prepared.source,
            &prepared.filename,
            effect_mode,
            None,
            None,
            opts,
        )
    }

    pub fn eval(&mut self, source: &str, filename: &str) -> AgentTurnReport {
        self.eval_with_options(source, filename, TurnOptions::default())
    }

    pub fn eval_with_interrupt(
        &mut self,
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
        &mut self,
        source: &str,
        filename: &str,
        opts: TurnOptions<'_>,
    ) -> AgentTurnReport {
        let compiled = match self.compile_or_cached(source, filename) {
            Ok(c) => c,
            Err(e) => return self.make_compile_error_report(e),
        };
        self.execute_compiled(compiled, source, filename, EffectMode::Allow, None, None, opts)
    }

    /// Evaluate a turn with `EffectClass::Effect` tools forbidden, rolling back heap state
    /// automatically if the turn fails!
    pub fn eval_with_heap_rollback(
        &mut self,
        source: &str,
        filename: &str,
    ) -> Result<AgentTurnReport, AgentError> {
        self.eval_with_heap_rollback_with_options(source, filename, TurnOptions::default())
    }

    pub fn eval_with_heap_rollback_with_options(
        &mut self,
        source: &str,
        filename: &str,
        opts: TurnOptions<'_>,
    ) -> Result<AgentTurnReport, AgentError> {
        let ckpt = self.checkpoint()?;
        let compiled = match self.compile_or_cached(source, filename) {
            Ok(c) => c,
            Err(e) => return Ok(self.make_compile_error_report(e)),
        };
        let report = self.execute_compiled(
            compiled,
            source,
            filename,
            EffectMode::Forbid,
            None,
            None,
            opts,
        );
        if !report.ok {
            self.rollback(&ckpt)?;
        }
        Ok(report)
    }

    /// Internal helper for `AgentPool` branches: evaluates under an explicit [`EffectMode`]
    /// without rolling back the worker's post-branch heap (workers reset on next job anyway).
    pub(crate) fn eval_with_mode(
        &mut self,
        source: &str,
        filename: &str,
        effect_mode: EffectMode,
        opts: TurnOptions<'_>,
    ) -> AgentTurnReport {
        let compiled = match self.compile_or_cached(source, filename) {
            Ok(c) => c,
            Err(e) => return self.make_compile_error_report(e),
        };
        self.execute_compiled(compiled, source, filename, effect_mode, None, None, opts)
    }

    /// Evaluate a turn while recording a complete v2 causal [`ReplayBundle`].
    pub fn eval_with_record(
        &mut self,
        source: &str,
        filename: &str,
    ) -> (AgentTurnReport, ReplayBundle) {
        self.eval_with_record_and_options(source, filename, TurnOptions::default())
    }

    pub fn eval_with_record_and_options(
        &mut self,
        source: &str,
        filename: &str,
        opts: TurnOptions<'_>,
    ) -> (AgentTurnReport, ReplayBundle) {
        let base_state_digest = self.compute_base_state_digest();
        let journal = Arc::new(Mutex::new(ReplayJournal::new()));
        // Capture standalone pre-turn IBXC v2 checkpoint envelope + live artifact blobs for
        // multi-turn stateful recording (`LLP 0017.000 §2.2`), ONLY when the pre-turn session
        // is untainted (or `record_tainted_outputs` is opted in), preventing raw IBS0 heap
        // snapshots containing prior-turn secrets from leaking!
        let pre_turn_taint = self.taint_mask();
        let base_checkpoint_envelope = if self.stateful_session
            && (self.turn_count > 0 || self.adopted_checkpoint)
            && (self.config.record_tainted_outputs
                || (pre_turn_taint == 0 && !self.config.redaction.is_tainted(pre_turn_taint)))
        {
            if let Ok(ckpt) = self.checkpoint() {
                if let Ok(env_bytes) = ckpt.to_ibs0_bytes() {
                    let mut jg = journal.lock().unwrap();
                    for (_, rec) in ckpt.artifact_store.iter_live() {
                        // Never export blind (`!guest_readable`) or restricted tainted blobs!
                        if rec.guest_readable
                            && (rec.taint_mask == 0 || self.config.record_tainted_outputs)
                        {
                            jg.store_artifact_bytes(&rec.internal_sha256, &rec.bytes);
                        }
                    }
                    Some(env_bytes)
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        };
        let start_now_ms = self.driver.now_ms();
        let start_seed = self.rng_state.load(Ordering::Relaxed);

        let compiled = match self.compile_or_cached(source, filename) {
            Ok(c) => c,
            Err(e) => {
                let report = self.make_compile_error_report(e);
                let bundle = ReplayBundle {
                    format_version: REPLAY_FORMAT_VERSION,
                    engine_abi_tag: AGENT_COMPILER_ABI_TAG.to_owned(),
                    source_sha256: sha256_hex(source.as_bytes()),
                    ibc_sha256: String::new(),
                    base_state_digest,
                    source: source.to_owned(),
                    filename: filename.to_owned(),
                    is_typescript: self.config.is_typescript,
            stateful_session: self.stateful_session,
                    initial_now_ms: start_now_ms,
                    tz_offset_minutes: self.config.tz_offset_minutes,
                    seed: start_seed,
                    fuel_budget: self.config.fuel_budget,
                    max_heap_bytes: self.config.max_heap_bytes,
                    workspace_modules: self.workspace.to_source_map(),
                    artifacts: BTreeMap::new(),
                    base_checkpoint_envelope,
                    events: Vec::new(),
                    final_result: None,
                    final_error: report.error.as_ref().map(|e| e.message.clone()),
                    final_fuel_spent: 0,
                    logs: Vec::new(),
                    taint_mask: 0,
                };
                return (report, bundle);
            }
        };

        let ibc_sha256 = compiled.ibc_sha256.clone();
        let report = self.execute_compiled(
            compiled,
            source,
            filename,
            EffectMode::Allow,
            Some(Arc::clone(&journal)),
            None,
            opts,
        );
        let jg = journal.lock().unwrap();
        let redact_tainted = !self.config.record_tainted_outputs
            && (report.taint_mask != 0
                || (self.config.redaction.redact_replay_export
                    && self.config.redaction.is_tainted(report.taint_mask)));
        let rec_result = if redact_tainted {
            report
                .result_replay
                .as_ref()
                .map(|_| ReplayValue::String(crate::sandbox::REDACTED_TAINTED_MARKER.into()))
        } else if let Some(ref red) = self.config.secret_redactor {
            report
                .result_replay
                .as_ref()
                .map(|rv| rv.redact_strings(red.0.as_ref()))
        } else {
            report.result_replay.clone()
        };
        let rec_error = report.error.as_ref().map(|e| {
            if redact_tainted {
                crate::sandbox::REDACTED_TAINTED_MARKER.to_owned()
            } else if let Some(ref red) = self.config.secret_redactor {
                red.redact(&e.message)
            } else {
                e.message.clone()
            }
        });
        let rec_logs: Vec<String> = if redact_tainted {
            report
                .logs
                .iter()
                .map(|_| crate::sandbox::REDACTED_TAINTED_MARKER.to_owned())
                .collect()
        } else if let Some(ref red) = self.config.secret_redactor {
            report.logs.iter().map(|l| red.redact(&l.message)).collect()
        } else {
            report.logs.iter().map(|l| l.message.clone()).collect()
        };
        let rec_checkpoint = if redact_tainted {
            None
        } else {
            base_checkpoint_envelope
        };
        let bundle = ReplayBundle {
            format_version: REPLAY_FORMAT_VERSION,
            engine_abi_tag: AGENT_COMPILER_ABI_TAG.to_owned(),
            source_sha256: sha256_hex(source.as_bytes()),
            ibc_sha256,
            base_state_digest,
            source: source.to_owned(),
            filename: filename.to_owned(),
            is_typescript: self.config.is_typescript,
            stateful_session: self.stateful_session,
            initial_now_ms: start_now_ms,
            tz_offset_minutes: self.config.tz_offset_minutes,
            seed: start_seed,
            fuel_budget: self.config.fuel_budget,
            max_heap_bytes: self.config.max_heap_bytes,
            workspace_modules: self.workspace.to_source_map(),
            artifacts: jg.artifacts.clone(),
            base_checkpoint_envelope: rec_checkpoint,
            events: jg.events.clone(),
            final_result: rec_result,
            final_error: rec_error,
            final_fuel_spent: report.fuel_spent,
            logs: rec_logs,
            taint_mask: report.taint_mask,
        };
        (report, bundle)
    }

    /// Durable resumable turn execution (`LLP 0016.002 §2.3`):
    /// - Refuses loudly if `resume.ledger` has any unresolved `Indeterminate`/`Pending` effects.
    /// - Replays matched `Committed` receipts without duplicating side effects.
    /// - Fails closed with `AgentError::OrphanedCommittedEffects` if diverging before unconsumed
    ///   committed effects (under default `FailOnOrphanedCommitted`).
    /// - Bumps `turn_epoch` on clean frontier transition to live execution so new calls never
    ///   collide on idempotency keys.
    pub fn eval_resuming(
        &mut self,
        source: &str,
        filename: &str,
        resume: ResumeOptions,
        opts: TurnOptions<'_>,
    ) -> Result<AgentTurnReport, AgentError> {
        let unresolved = resume.ledger.unresolved_indeterminate_keys();
        if !unresolved.is_empty() {
            return Err(AgentError::UnresolvedIndeterminateEffects(unresolved));
        }
        // Verify ledger `base_state_digest` when provided so resuming against a mismatched
        // session state fails closed (`LLP 0017.000 §2.5`)!
        if !resume.ledger.base_state_digest.is_empty() {
            let actual = self.compute_base_state_digest();
            if actual != resume.ledger.base_state_digest {
                return Err(AgentError::ReplayDiverged(
                    crate::replay::ReplayDivergence::BaseStateMismatch {
                        expected: resume.ledger.base_state_digest.clone(),
                        actual,
                    },
                ));
            }
        }
        let compiled = match self.compile_or_cached(source, filename) {
            Ok(c) => c,
            Err(e) => return Ok(self.make_compile_error_report(e)),
        };
        {
            let mut st = self.tool_state.lock().unwrap();
            st.resume_state = Some(ResumeState::new(resume));
        }
        let report = self.execute_compiled(
            compiled,
            source,
            filename,
            EffectMode::Allow,
            None,
            None,
            opts,
        );
        let orphaned = {
            let mut st = self.tool_state.lock().unwrap();
            let mut err = st.resume_state.as_ref().and_then(|r| r.orphaned_error.clone());
            // Also catch early return that silently skipped trailing Committed Effect entries!
            if err.is_none()
                && report.ok
                && let Some(ref r) = st.resume_state
                && !r.diverged_to_live
                && r.options.divergence_policy == crate::replay::DivergencePolicy::FailOnOrphanedCommitted
            {
                let trailing: Vec<String> = r.options.ledger.entries[r.cursor..]
                    .iter()
                    .filter(|e| {
                        e.effect_class == crate::tools::EffectClass::Effect
                            && matches!(e.status, crate::replay::EffectReceiptStatus::Committed { .. })
                    })
                    .map(|e| e.idempotency_key.clone())
                    .collect();
                if !trailing.is_empty() {
                    err = Some((r.cursor as u64 + 1, trailing));
                }
            }
            st.resume_state = None;
            err
        };
        if let Some((diverged_at_seq, orphaned)) = orphaned {
            return Err(AgentError::OrphanedCommittedEffects {
                diverged_at_seq,
                orphaned,
            });
        }
        Ok(report)
    }

    /// Internal entry point used by [`crate::replay_exec::replay_bundle_offline`].
    pub(crate) fn eval_replay_internal(
        &mut self,
        source: &str,
        filename: &str,
        replay_host: &mut ReplayAsyncHost,
        replay_artifacts: &BTreeMap<String, Vec<u8>>,
        opts: TurnOptions<'_>,
    ) -> AgentTurnReport {
        let compiled = match self.compile_or_cached(source, filename) {
            Ok(c) => c,
            Err(e) => return self.make_compile_error_report(e),
        };
        self.execute_compiled(
            compiled,
            source,
            filename,
            EffectMode::Allow,
            None,
            Some((replay_host, replay_artifacts)),
            opts,
        )
    }

    fn compile_or_cached(
        &self,
        source: &str,
        filename: &str,
    ) -> Result<CompiledSnippet, ibex_compile::CompileError> {
        let allowed = self.tool_state.lock().unwrap().allowed_tools.clone();
        let metas = self.registry.metas();
        let (limits_digest, admit_policy_digest) =
            compute_config_limits_and_admit_digests(&self.config);
        let live_globals_owned = if !self.config.freeze_global_this {
            Some(enumerate_global_chain(&self.vm))
        } else {
            None
        };
        let global_env_names: &BTreeSet<String> = live_globals_owned
            .as_ref()
            .unwrap_or(&self.global_env_names);
        let global_env_digest = if self.config.freeze_global_this {
            String::new()
        } else {
            digest_binding_names(global_env_names)
        };
        let key = CompileCacheKey {
            source: source.to_owned(),
            filename: filename.to_owned(),
            is_typescript: self.config.is_typescript,
            stateful: self.stateful_session,
            persisted_bindings_digest: digest_binding_names(&self.session_binding_names),
            registry_digest: digest_tool_metas(&metas, allowed.as_ref()),
            workspace_digest: self.workspace.merkle_digest(),
            prelude_digest: self.prelude_digest(),
            web_core_fingerprint: self.config.web_core.fingerprint(),
            limits_digest,
            admit_policy_digest,
            strict_preflight: self.config.strict_preflight,
            freeze_global_this: self.config.freeze_global_this,
            global_env_digest,
            abi_tag: AGENT_COMPILER_ABI_TAG,
        };
        if let Some(hit) = self.cache.lock().unwrap().get(&key) {
            return Ok(hit);
        }
        let req = SnippetCompileRequest {
            source,
            filename,
            is_typescript: self.config.is_typescript,
            stateful_session: self.stateful_session,
            persisted_bindings: &self.session_binding_names,
            metas: &metas,
            visible_filter: allowed.as_ref(),
            workspace: &self.workspace,
            web_core: &self.config.web_core,
            global_env_names,
            freeze_global_this: self.config.freeze_global_this,
            live_preludes: &self.live_preludes,
            limits: &self.config.compile_limits,
            admit_policy: self.config.admit_policy.as_ref(),
            strict_preflight: self.config.strict_preflight,
        };
        let compiled = compile_agent_snippet(&req)?;
        self.cache.lock().unwrap().insert(key, compiled.clone());
        Ok(compiled)
    }

    fn make_compile_error_report(&self, err: ibex_compile::CompileError) -> AgentTurnReport {
        let msg = err.to_string();
        let diags = err.diagnostics.clone();
        let preflight_diagnostics = extract_preflight_from_compile_diags(&diags);
        let hint = preflight_diagnostics
            .iter()
            .find_map(|d| d.hint.clone())
            .or_else(|| {
                diags.first().and_then(|d| {
                    if d.code == "E_RESOLVE" {
                        Some("check available workspace modules via `describe` or `putModule`".to_owned())
                    } else {
                        None
                    }
                })
            });
        let mut report = AgentTurnReport {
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
            preflight_diagnostics,
            unhandled_rejections: Vec::new(),
            cancelled_dangling_calls: 0,
            fuel_spent: 0,
            heap_charged_bytes: self.vm.heap.charged_bytes(),
            taint_mask: self.taint_mask(),
            error: Some(TurnError {
                kind: "compile_error".into(),
                message: msg,
                diagnostics: diags,
                thrown: None,
                stop_context: None,
            }),
            hint,
            trace: None,
            rendered: None,
        };
        if self.config.enable_turn_trace {
            report.rendered = Some(render_turn_report(&report, 4096, &self.config.redaction));
        }
        report
    }

    pub(crate) fn next_fork_batch_id(&mut self) -> u64 {
        self.fork_counter = self.fork_counter.saturating_add(1);
        self.fork_counter
    }
}

pub(super) fn extract_preflight_from_compile_diags(
    diags: &[ibex_compile::CompileDiagnostic],
) -> Vec<crate::preflight::PreflightDiagnostic> {
    diags
        .iter()
        .filter(|d| {
            matches!(
                d.code.as_str(),
                "E_UNKNOWN_TOOL"
                    | "E_TOOL_ARITY"
                    | "E_TOOL_SCHEMA"
                    | "E_UNBOUND_IDENT"
                    | "E_UNKNOWN_PRELUDE_MEMBER"
                    | "W_MISSING_AWAIT"
                    | "W_UNKNOWN_OUTPUT_PROP"
                    | "W_FLOATING_TOOL_CALL"
            )
        })
        .map(|d| {
            let extracted_hint = d.message.split_once("; ").map(|(_, h)| h.to_owned());
            crate::preflight::PreflightDiagnostic {
                file: d.file.clone(),
                line: d.line,
                col: d.col,
                severity: if d.code.starts_with('W') {
                    crate::preflight::PreflightSeverity::Warning
                } else {
                    crate::preflight::PreflightSeverity::Error
                },
                code: d.code.clone(),
                message: d.message.clone(),
                hint: extracted_hint,
            }
        })
        .collect()
}

pub(super) fn derive_branch_seed(parent_seed: u64, session_id: &str, branch_idx: u64) -> u64 {
    let digest = sha256_hex(format!("{parent_seed:016x}|{session_id}|{branch_idx}").as_bytes());
    u64::from_str_radix(&digest[..16], 16)
        .unwrap_or(parent_seed ^ branch_idx.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .max(1)
}

fn xorshift_step(state: &AtomicU64) -> u64 {
    loop {
        let cur = state.load(Ordering::Relaxed).max(1);
        let mut x = cur;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let next = x.max(1);
        if state
            .compare_exchange_weak(cur, next, Ordering::Relaxed, Ordering::Relaxed)
            .is_ok()
        {
            return next;
        }
    }
}

/// Cryptographic OS entropy source for live Web Crypto (isolated from deterministic `Math.random`).
pub(crate) fn fill_os_random_bytes(dest: &mut [u8]) -> Result<(), String> {
    if dest.is_empty() {
        return Ok(());
    }
    #[cfg(target_os = "linux")]
    {
        let mut off = 0usize;
        while off < dest.len() {
            let n = unsafe {
                libc::getrandom(
                    dest[off..].as_mut_ptr() as *mut libc::c_void,
                    dest.len() - off,
                    0,
                )
            };
            if n < 0 {
                let err = std::io::Error::last_os_error();
                if err.kind() == std::io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(format!("OS getrandom failed: {err}"));
            }
            off += n as usize;
        }
        Ok(())
    }
    #[cfg(any(
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
    ))]
    {
        // FD-free CSPRNG matching `crates/ibex-vm/src/host.rs`: works even after Stage 3
        // `RLIMIT_NOFILE = 0` (`LLP 0017.001 §2.3`).
        // @ref LLP 0017.001#23-fix-live-macos-entropy-bug-sessionmodrs — FD-free arc4random_buf on Apple/BSD
        unsafe {
            libc::arc4random_buf(dest.as_mut_ptr() as *mut libc::c_void, dest.len());
        }
        Ok(())
    }
    #[cfg(not(any(
        target_os = "linux",
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "openbsd",
        target_os = "netbsd",
    )))]
    {
        use std::io::Read;
        let mut f = std::fs::File::open("/dev/urandom")
            .map_err(|e| format!("failed to open /dev/urandom: {e}"))?;
        f.read_exact(dest)
            .map_err(|e| format!("failed to read /dev/urandom: {e}"))
    }
}

pub(super) fn build_host_env(
    driver: &TurnDriver,
    config: &AgentSandboxConfig,
    rng_state: Arc<AtomicU64>,
    console: Option<HostConsole>,
    replay_journal: Option<Arc<Mutex<ReplayJournal>>>,
    custom_rng: Option<HostRng>,
) -> HostEnv {
    let rng = if let Some(r) = custom_rng {
        Some(r)
    } else {
        let state_u64 = Arc::clone(&rng_state);
        let journal_u64 = replay_journal.clone();
        let next_u64 = move || -> Result<u64, String> {
            let w = xorshift_step(&state_u64);
            if let Some(ref j) = journal_u64 {
                let mut jg = j.lock().unwrap();
                let (seq, at_tick) = jg.alloc_seq();
                jg.push(ReplayEvent::RngDraw {
                    seq,
                    at_tick,
                    word: w,
                });
            }
            Ok(w)
        };
        let det_crypto = config.web_core.deterministic_crypto_rng;
        let state_bytes = Arc::clone(&rng_state);
        let journal_bytes = replay_journal;
        let fill_bytes = move |dest: &mut [u8]| -> Result<(), String> {
            if det_crypto {
                let mut off = 0usize;
                while off < dest.len() {
                    let w = xorshift_step(&state_bytes);
                    if let Some(ref j) = journal_bytes {
                        let mut jg = j.lock().unwrap();
                        let (seq, at_tick) = jg.alloc_seq();
                        jg.push(ReplayEvent::RngDraw {
                            seq,
                            at_tick,
                            word: w,
                        });
                    }
                    let le = w.to_le_bytes();
                    let take = (dest.len() - off).min(8);
                    dest[off..off + take].copy_from_slice(&le[..take]);
                    off += take;
                }
                Ok(())
            } else {
                fill_os_random_bytes(dest)?;
                if let Some(ref j) = journal_bytes {
                    let mut jg = j.lock().unwrap();
                    let mut off = 0usize;
                    while off < dest.len() {
                        let mut buf = [0u8; 8];
                        let take = (dest.len() - off).min(8);
                        buf[..take].copy_from_slice(&dest[off..off + take]);
                        let (seq, at_tick) = jg.alloc_seq();
                        jg.push(ReplayEvent::RngDraw {
                            seq,
                            at_tick,
                            word: u64::from_le_bytes(buf),
                        });
                        off += take;
                    }
                }
                Ok(())
            }
        };
        Some(HostRng::from_callbacks(next_u64, fill_bytes))
    };

    let crypto_rng = match rng.clone() {
        Some(r) => ibex_vm::HostCryptoRng::Custom(r),
        None => ibex_vm::HostCryptoRng::OsCsprng,
    };

    HostEnv {
        clock: driver.host_clock(),
        time_origin_ms: Some(driver.now_ms() as f64),
        tz_offset_minutes: config.tz_offset_minutes,
        rng,
        crypto_rng,
        console,
        ..HostEnv::default()
    }
}

/// Keep `drive_timers_and_microtasks` reachable for simple synchronous helper tests.
#[allow(dead_code)]
pub(crate) fn _use_drive_timers() {
    let _ = drive_timers_and_microtasks;
}
