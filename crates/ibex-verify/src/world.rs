//! Unified `TestWorld`, resettable `HostModel` (including commit-tracked `KvHostModel`),
//! `ExecutionMode` (`LiveHostModel` | `StrictSeq` | `PureReplay`), and `TurnRecord`
//! (`LLP 0018.000 §2.2–§2.3`).
//!
//! Executes both compiled ES/TS modules (`return_module_namespace: true` + named export call)
//! and Code-Mode agent snippets against ~33 µs `RealmTemplate` resets with fresh per-trial
//! `HostModel::clone_box()` and `TaskBudget` isolation.
//!
//! @ref LLP 0018.000#22-testworld-hostmodel--hostboundary-cratesibex-verify — TestWorld & HostModel
//! @ref LLP 0018.000#23-three-part-witness--single-result-type — TurnRecord & ExecutionMode
//! @ref LLP 0018.002#24-unified-hostmodel-crash-at-commit--upgrade-runner-cratesibex-verifysrccrash_restartrs — CommitTrackedHostModel synchronous InterruptHandle::request_abort()

use crate::cap_boundary::{CapabilityExport, VerifyCapabilityResolver};
use crate::replay_mode::{
    ExpectedInvokesQueue, PendingSyncReturns, build_pure_replay_registry, build_strict_seq_replay,
};
use crate::scenario::{CodeSpec, HostConfig, HostJournal, Scenario};
use crate::verify_rt::{
    AgentLogEntry, AgentTurnReport, EffectMode, FifoSchedulePolicy, JsonValue, PendingAsyncSpec,
    PromisePoll, ReplayClockQueue, ReplayEvent, ReplayFidelity, ReplayToolSpec, ReplayValue,
    SchedulePolicy, TaskBudget, ToolError, ToolHandler, ToolOutcome, ToolRegistry,
    ToolRuntimeState, TurnDriver, TurnError, drive_turn_with_policy, poll_promise, sha256_hex,
    with_active_driver_scope,
};
use ibex_compile::{
    BoundaryCastScope, BoundaryReport, CompileOptions, compile_source,
    compile_source_with_boundary_report,
};
use ibex_inspect::{Profiler, ProfilerConfig};
use ibex_seam::direct::{new_plain_object, set_plain_prop};
use ibex_value::Value;
use ibex_vm::verify_hooks::PendingPromiseSummary;
use ibex_vm::{
    ConsoleLevel, HostConsole, HostEnv, HostRng, InterruptHandle, RealmTemplate, StopReason,
    ThrownReport, Vm, VmConfig, VmError,
};
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Instant;

/// Stable key identifying one host tool call within a turn (immune to unrelated `ddmin` edits).
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct CallKey {
    pub tool: String,
    /// 0-based invocation count of `tool` within the turn.
    pub occurrence: u32,
}

impl CallKey {
    pub fn new(tool: impl Into<String>, occurrence: u32) -> Self {
        Self {
            tool: tool.into(),
            occurrence,
        }
    }
}

/// Fault injected at a specific [`CallKey`] during DST or fault-site sweeps (`LLP 0018.002`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FaultKind {
    Error(String),
    Timeout,
    EmptyResult,
}

/// Optional response transformer invoked right after a `HostModel` tool executes (used by
/// `CanaryTaintChecker` to inject deterministic canaries cleanly at secret sources).
pub type ResponseHook =
    Arc<dyn Fn(&str, u32, ToolOutcome) -> ToolOutcome + Send + Sync>;

/// Optional streaming console observer invoked on EVERY `console.*` call BEFORE truncation.
pub type ConsoleHook = Arc<dyn Fn(ConsoleLevel, &str) + Send + Sync>;

/// Booted persistent VM bundle returned by [`TestWorld::boot_persistent_vm`].
pub type PersistentVmBundle = (Vm, TurnDriver, Box<dyn HostModel>, Arc<Mutex<ToolRuntimeState>>);

pub use crate::host_models::{HostModel, KvHostModel, StatelessHostModel};

/// Strictly sound execution mode for a [`TestWorld`] trial (`LLP 0018.000 §2.3`).
#[derive(Clone, Debug, Default)]
pub enum ExecutionMode {
    /// Complete execution against a freshly cloned `HostModel` (zero hybrid state histories).
    #[default]
    LiveHostModel,
    /// Exact offline sequential replay against a recorded [`HostJournal`].
    StrictSeq(HostJournal),
    /// Argument-keyed memoized replay permitted ONLY when every tool is `EffectClass::Pure`.
    PureReplay(HostJournal),
}

/// Per-trial options overriding `TestWorld` defaults.
pub struct TrialOptions {
    pub host_config: Option<HostConfig>,
    pub args_override: Option<Vec<ReplayValue>>,
    pub export_override: Option<String>,
    pub host_model_override: Option<Box<dyn HostModel>>,
    /// Optional declared tool specifications overriding `self.tool_specs` (used by offline
    /// `StrictSeq` witness replay so unused tools and taint/async policies stay intact!).
    pub tool_specs_override: Option<Vec<ReplayToolSpec>>,
    pub execution_mode: ExecutionMode,
    pub faults: HashMap<CallKey, FaultKind>,
    pub crash_after_commit: Option<u32>,
    pub validate_outputs: bool,
    pub install_contract_prelude: bool,
    pub attach_profiler: bool,
    pub response_hook: Option<ResponseHook>,
    pub console_hook: Option<ConsoleHook>,
    pub extra_allowed_globals: Vec<String>,
}

impl Default for TrialOptions {
    fn default() -> Self {
        Self {
            host_config: None,
            args_override: None,
            export_override: None,
            host_model_override: None,
            tool_specs_override: None,
            execution_mode: ExecutionMode::LiveHostModel,
            faults: HashMap::new(),
            crash_after_commit: None,
            validate_outputs: true,
            install_contract_prelude: false,
            attach_profiler: false,
            response_hook: None,
            console_hook: None,
            extra_allowed_globals: Vec::new(),
        }
    }
}

/// Post-turn quiescence & hygiene observations captured before the VM resets (`LLP 0018.001`).
#[derive(Clone, Debug, Default)]
pub struct HygieneSnapshot {
    pub hung_top_level_promise: bool,
    pub pending_promises: PendingPromiseSummary,
    pub unhandled_rejections: Vec<ThrownReport>,
    pub unhandled_rejections_overflow: usize,
    pub pending_timers: usize,
    pub pending_host_promises: usize,
    pub cap_live_delta: usize,
    pub added_globals: Vec<String>,
}

/// Unified single-trial verification outcome wrapping [`AgentTurnReport`] directly
/// (`LLP 0018.000 §2.3`).
#[derive(Clone, Debug)]
pub struct TurnRecord {
    pub report: AgentTurnReport,
    /// Non-`None` when the turn succeeded but strict lossless `ReplayValue::from_js_strict`
    /// could not serialize the return value (e.g. cyclic objects, symbols, closures, proxies).
    pub result_capture_error: Option<String>,
    pub host_state: ReplayValue,
    pub charged_bytes: usize,
    pub minor_gcs: u64,
    pub dict_mode_shapes: usize,
    pub hygiene: HygieneSnapshot,
    pub journal: HostJournal,
    pub commit_count: u32,
    pub crashed_at_commit: Option<u32>,
    pub folded_fuel: Option<BTreeMap<String, u64>>,
    pub replay_divergence: Option<String>,
}

/// Reusable deterministic verification harness compiling code once and resetting via ~33 µs
/// `RealmTemplate` across trials (`LLP 0018.000 §2.2`).
pub struct TestWorld {
    code: CodeSpec,
    ibc_bytes: Vec<u8>,
    source_sha256: String,
    ibc_sha256: String,
    host_config: HostConfig,
    host_model: Box<dyn HostModel>,
    tool_specs: Vec<ReplayToolSpec>,
    boundary_instrumented: bool,
    boundary_report: Option<BoundaryReport>,
    template: Arc<RealmTemplate>,
    vm_cache: RefCell<Option<Vm>>,
}

impl TestWorld {
    /// Compile `code` (uninstrumented) and capture a locked-down `RealmTemplate`.
    pub fn new(
        code: CodeSpec,
        host_model: Box<dyn HostModel>,
        host_config: HostConfig,
    ) -> Result<Self, String> {
        Self::build(code, host_model, host_config, false, BoundaryCastScope::TrustBoundaries)
    }

    /// Compile `code` with `--check-boundaries` truth checks enabled (`LLP 0018.004`).
    /// Marked `is_boundary_instrumented() == true` so cost envelopes & exact-fuel replay refuse it.
    pub fn new_checked(
        code: CodeSpec,
        host_model: Box<dyn HostModel>,
        host_config: HostConfig,
        scope: BoundaryCastScope,
    ) -> Result<Self, String> {
        Self::build(code, host_model, host_config, true, scope)
    }

    /// Construct a `TestWorld` from pre-compiled `.ibc` bytes (e.g. `compile_with_resolver`
    /// multi-file bundles carrying a `CapManifest` with `exact:*` virtual capability imports).
    pub fn from_ibc(
        ibc_bytes: Vec<u8>,
        code: CodeSpec,
        host_model: Box<dyn HostModel>,
        host_config: HostConfig,
        boundary_instrumented: bool,
    ) -> Result<Self, String> {
        let source_sha256 = sha256_hex(code.source().as_bytes());
        let ibc_sha256 = sha256_hex(&ibc_bytes);
        let template = build_base_template(&host_config)?;
        let tool_specs = collect_tool_specs(host_model.as_ref())?;
        Ok(Self {
            code,
            ibc_bytes,
            source_sha256,
            ibc_sha256,
            host_config,
            host_model,
            tool_specs,
            boundary_instrumented,
            boundary_report: None,
            template: Arc::new(template),
            vm_cache: RefCell::new(None),
        })
    }

    fn build(
        code: CodeSpec,
        host_model: Box<dyn HostModel>,
        host_config: HostConfig,
        check_boundaries: bool,
        boundary_cast_scope: BoundaryCastScope,
    ) -> Result<Self, String> {
        let (ibc_bytes, boundary_report) =
            compile_code_spec(&code, check_boundaries, boundary_cast_scope)?;
        let source_sha256 = sha256_hex(code.source().as_bytes());
        let ibc_sha256 = sha256_hex(&ibc_bytes);
        let template = build_base_template(&host_config)?;
        let tool_specs = collect_tool_specs(host_model.as_ref())?;
        Ok(Self {
            code,
            ibc_bytes,
            source_sha256,
            ibc_sha256,
            host_config,
            host_model,
            tool_specs,
            boundary_instrumented: check_boundaries,
            boundary_report,
            template: Arc::new(template),
            vm_cache: RefCell::new(None),
        })
    }

    pub fn code(&self) -> &CodeSpec {
        &self.code
    }

    pub fn ibc_bytes(&self) -> &[u8] {
        &self.ibc_bytes
    }

    pub fn source_sha256(&self) -> &str {
        &self.source_sha256
    }

    pub fn ibc_sha256(&self) -> &str {
        &self.ibc_sha256
    }

    pub fn host_config(&self) -> &HostConfig {
        &self.host_config
    }

    pub fn host_model(&self) -> &dyn HostModel {
        self.host_model.as_ref()
    }

    pub fn tool_specs(&self) -> &[ReplayToolSpec] {
        &self.tool_specs
    }

    pub fn is_boundary_instrumented(&self) -> bool {
        self.boundary_instrumented
    }

    pub fn boundary_report(&self) -> Option<&BoundaryReport> {
        self.boundary_report.as_ref()
    }

    pub fn scenario(&self) -> Scenario {
        Scenario {
            code: self.code.clone(),
            source_sha256: self.source_sha256.clone(),
            ibc_sha256: self.ibc_sha256.clone(),
            host_config: self.host_config.clone(),
            tool_specs: self.tool_specs.clone(),
            initial_host_state: self.host_model.state_snapshot(),
        }
    }

    /// Execute one default clean trial against a freshly cloned `HostModel` and `RealmTemplate`.
    pub fn run_trial(&self) -> Result<TurnRecord, String> {
        let mut policy = FifoSchedulePolicy;
        self.run_trial_with_options(TrialOptions::default(), &mut policy)
    }

    /// Execute one trial with explicit [`TrialOptions`] and pluggable [`SchedulePolicy`].
    pub fn run_trial_with_options(
        &self,
        opts: TrialOptions,
        policy: &mut dyn SchedulePolicy,
    ) -> Result<TurnRecord, String> {
        let start = Instant::now();
        let cfg = opts.host_config.unwrap_or_else(|| self.host_config.clone());
        let host_model: Box<dyn HostModel> = opts
            .host_model_override
            .unwrap_or_else(|| self.host_model.clone_box());

        let mut vm = self.acquire_vm(&cfg)?;
        let mut driver = TurnDriver::new(cfg.initial_now_ms, cfg.max_virtual_advance_ms);
        let events_sink: Arc<Mutex<Vec<ReplayEvent>>> = Arc::new(Mutex::new(Vec::new()));
        driver.set_replay_sink(Some(Arc::clone(&events_sink)));

        let logs: Arc<Mutex<Vec<AgentLogEntry>>> = Arc::new(Mutex::new(Vec::new()));
        let logs_truncated = Arc::new(AtomicBool::new(false));
        let logs_c = Arc::clone(&logs);
        let trunc_c = Arc::clone(&logs_truncated);
        let console_hook = opts.console_hook.clone();
        let console = HostConsole::new(move |level: ConsoleLevel, msg: &str| {
            if let Some(ref hook) = console_hook {
                hook(level, msg);
            }
            let mut g = logs_c.lock().unwrap();
            if g.len() < 1024 {
                g.push(AgentLogEntry {
                    level,
                    message: msg.to_owned(),
                });
            } else {
                trunc_c.store(true, Ordering::Relaxed);
            }
        });

        let rng_state = Arc::new(AtomicU64::new(normalize_seed(cfg.rng_seed)));
        let rng_sink = Arc::clone(&events_sink);

        // Execution mode setup (LiveHostModel vs StrictSeq vs PureReplay)
        let mut replay_divergence: Arc<Mutex<Option<String>>> = Arc::new(Mutex::new(None));
        let mut strict_clock_q: Option<Arc<Mutex<ReplayClockQueue>>> = None;
        let mut strict_rng_q: Option<Arc<Mutex<VecDeque<u64>>>> = None;
        let mut strict_rng_underflow: Option<Arc<Mutex<bool>>> = None;
        let mut strict_expected_invokes: Option<ExpectedInvokesQueue> = None;
        let mut strict_sync_returns: Option<PendingSyncReturns> = None;
        let mut effective_fuel = cfg.fuel_budget;

        let (registry, cap_exports): (ToolRegistry, Vec<CapabilityExport>) =
            match opts.execution_mode {
                ExecutionMode::LiveHostModel => {
                    let mut raw_reg = ToolRegistry::new();
                    host_model.register_tools(&mut raw_reg)?;
                    let occ_map: Arc<Mutex<HashMap<String, u32>>> =
                        Arc::new(Mutex::new(HashMap::new()));
                    let faults = Arc::new(opts.faults);
                    let wrapped_reg = wrap_registry_for_verify(
                        &raw_reg,
                        Arc::clone(&occ_map),
                        Arc::clone(&faults),
                        opts.response_hook.clone(),
                    )?;
                    let wrapped_caps: Vec<CapabilityExport> = host_model
                        .capability_exports()
                        .into_iter()
                        .map(|mut exp| {
                            exp.handler = wrap_handler(
                                exp.meta.name.clone(),
                                exp.meta.is_async,
                                exp.handler,
                                Arc::clone(&occ_map),
                                Arc::clone(&faults),
                                opts.response_hook.clone(),
                            );
                            exp
                        })
                        .collect();
                    (wrapped_reg, wrapped_caps)
                }
                ExecutionMode::StrictSeq(journal) => {
                    let specs = opts
                        .tool_specs_override
                        .as_deref()
                        .unwrap_or(&self.tool_specs);
                    let host_caps = host_model.capability_exports();
                    let setup = build_strict_seq_replay(&journal, specs, &host_caps)?;
                    strict_clock_q = Some(Arc::clone(&setup.clock_queue));
                    driver.set_replay_clock(Some(Arc::clone(&setup.clock_queue)));
                    driver.set_replay_timeline(Some(setup.timeline));
                    strict_rng_q = Some(setup.rng_queue);
                    strict_rng_underflow = Some(setup.rng_underflow);
                    strict_expected_invokes = Some(setup.expected_invokes);
                    strict_sync_returns = Some(setup.sync_returns);
                    replay_divergence = setup.divergence;
                    if let Some(stop_f) = setup.stop_fuel_cap {
                        effective_fuel = effective_fuel.min(stop_f);
                    }
                    (setup.registry, setup.cap_exports)
                }
                ExecutionMode::PureReplay(journal) => {
                    let specs = opts
                        .tool_specs_override
                        .as_deref()
                        .unwrap_or(&self.tool_specs);
                    let host_caps = host_model.capability_exports();
                    build_pure_replay_registry(&journal, specs, &host_caps)?
                }
            };

        // Wire HostEnv (clock, tz, RNG, console)
        let host_rng = if let (Some(rq), Some(ru)) = (&strict_rng_q, &strict_rng_underflow) {
            let rq_c = Arc::clone(rq);
            let ru_c = Arc::clone(ru);
            HostRng::from_next_u64(move || {
                if let Some(w) = rq_c.lock().unwrap().pop_front() {
                    w
                } else {
                    *ru_c.lock().unwrap() = true;
                    0
                }
            })
        } else {
            let st_c = Arc::clone(&rng_state);
            HostRng::from_next_u64(move || {
                let mut x = st_c.load(Ordering::Relaxed);
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                st_c.store(x, Ordering::Relaxed);
                rng_sink.lock().unwrap().push(ReplayEvent::RngDraw { word: x });
                x
            })
        };

        *vm.host_env_mut() = HostEnv {
            clock: driver.host_clock(),
            time_origin_ms: Some(cfg.initial_now_ms as f64),
            tz_offset_minutes: cfg.tz_offset_minutes,
            rng: Some(host_rng),
            console: Some(console),
            ..HostEnv::default()
        };
        vm.rng_state = normalize_seed(cfg.rng_seed);

        let task_budget = Arc::new(TaskBudget::default());
        let mut st = ToolRuntimeState::new(Arc::clone(&task_budget));
        st.capture_call_stacks = true;
        st.validate_outputs = opts.validate_outputs;
        st.record_tainted_outputs = true;
        st.replay_sink = Some(Arc::clone(&events_sink));
        st.begin_turn(EffectMode::Allow, false);
        let tool_state = Arc::new(Mutex::new(st));

        let _cap_slots = registry
            .install_into_vm(&mut vm, Arc::clone(&tool_state))
            .map_err(|e| format!("failed to install tools: {e}"))?;

        let minted_exact_caps = Arc::new(AtomicUsize::new(0));
        if !cap_exports.is_empty() {
            vm.set_cap_resolver(Box::new(VerifyCapabilityResolver::new(
                cap_exports,
                Arc::clone(&tool_state),
                Arc::clone(&minted_exact_caps),
            )));
        }

        if opts.install_contract_prelude {
            install_ibex_contract_prelude(&mut vm)?;
        }

        let baseline_cap_count = vm.cap_live_count();
        let mut baseline_globals: HashSet<String> = vm.own_global_keys().into_iter().collect();
        for g in &opts.extra_allowed_globals {
            baseline_globals.insert(g.clone());
        }

        let interrupt_handle = if let Some(c) = opts.crash_after_commit {
            let h = InterruptHandle::new();
            vm.set_interrupt_handle(Some(h.clone()));
            host_model.arm_crash_after_commit(Some(c), Some(h.clone()));
            Some(h)
        } else {
            vm.set_interrupt_handle(None);
            None
        };

        vm.clear_diagnostics();
        let fuel_before = vm.live_fuel_spent();
        let minor_gcs_before = vm.heap.stats().minor_gc_count;
        vm.set_fuel_budget(effective_fuel);

        if opts.attach_profiler {
            Profiler::attach(
                &mut vm,
                ProfilerConfig {
                    sample_interval_us: 100,
                    record_cpu: false,
                    record_fuel: true,
                    ..ProfilerConfig::default()
                },
            );
        }

        let export_name = opts.export_override.unwrap_or_else(|| match &self.code {
            CodeSpec::Module { export_name, .. } => export_name.clone(),
            CodeSpec::AgentSnippet { .. } => "default".into(),
        });
        let call_args = opts.args_override.unwrap_or_else(|| match &self.code {
            CodeSpec::Module { args, .. } => args.clone(),
            CodeSpec::AgentSnippet { .. } => Vec::new(),
        });

        let exec_res: Result<Value, VmError> = with_active_driver_scope(&mut vm, &mut driver, |vm| {
            let ns = vm.run_module(self.ibc_bytes.clone())?;
            match &self.code {
                CodeSpec::AgentSnippet { .. } => Ok(extract_turn_promise(vm, ns)),
                CodeSpec::Module { .. } => {
                    let mut scope = vm.root_scope();
                    let h_ns = scope.root(ns);
                    let atom = scope
                        .vm()
                        .try_intern_atom(&export_name)
                        .map_err(|_| VmError::OutOfMemory)?;
                    let live_ns = scope.get(h_ns);
                    let callee = ibex_vm::object::get_prop_result(scope.vm(), live_ns, atom, None)
                        .map_err(|exc| {
                            scope.vm().roots.pending_exception = exc;
                            VmError::Thrown(String::new())
                        })?;
                    let h_callee = scope.root(callee);
                    let mut arg_handles = Vec::with_capacity(call_args.len());
                    for a in &call_args {
                        let js_v = a
                            .to_js(scope.vm())
                            .map_err(|e| VmError::Internal(format!("arg marshal failed: {e}")))?;
                        arg_handles.push(scope.root(js_v));
                    }
                    let live_callee = scope.get(h_callee);
                    let live_args: Vec<Value> =
                        arg_handles.iter().map(|&h| scope.get(h)).collect();
                    match scope.vm().call_value(live_callee, Value::UNDEFINED, &live_args) {
                        Ok(v) => Ok(v),
                        Err(exc) => {
                            if scope.vm().state.status == ibex_vm::abi::DISPATCH_BUDGET
                                || scope.vm().interrupted_abort()
                            {
                                Err(VmError::BudgetExceeded)
                            } else if scope.vm().state.status == ibex_vm::abi::DISPATCH_OOM
                                || scope.vm().heap.is_poisoned()
                            {
                                Err(VmError::OutOfMemory)
                            } else {
                                scope.vm().roots.pending_exception = exc;
                                Err(VmError::Thrown(String::new()))
                            }
                        }
                    }
                }
            }
        });

        let mut ok = false;
        let mut exit_code = 0;
        let mut result_replay: Option<ReplayValue> = None;
        let mut result_capture_error: Option<String> = None;
        let mut result_json: Option<JsonValue> = None;
        let mut result_summary: Option<String> = None;
        let mut turn_error: Option<TurnError> = None;
        let mut hung_top_level_promise = false;
        let mut pinned_hung_root: Option<ibex_vm::HostRoot> = None;

        match exec_res {
            Ok(top_val) => {
                let top_root = vm.pin_host_root(top_val, 0);
                let is_promise = !matches!(poll_promise(&vm, top_val), PromisePoll::NotAPromise(_));
                let drive_res = if is_promise {
                    drive_turn_with_policy(&mut vm, &mut driver, Some(&top_root), policy)
                        .map(|_| ())
                } else {
                    // Sync return already completed: drain microtasks (so fire-and-forget
                    // rejections settle) without advancing future virtual timers so orphan
                    // `setTimeout`/`setInterval` handles are truthfully caught as leaked timers.
                    with_active_driver_scope(&mut vm, &mut driver, |vm| vm.drain_microtasks())
                };

                let final_val = vm.read_host_root(&top_root).unwrap_or(Value::UNDEFINED);

                match drive_res {
                    Ok(_) => match poll_promise(&vm, final_val) {
                        PromisePoll::Fulfilled(v) | PromisePoll::NotAPromise(v) => {
                            vm.unpin_host_root(top_root);
                            ok = true;
                            result_summary = Some(ibex_vm::format_inspect(
                                &vm,
                                v,
                                &ibex_vm::InspectFormatOptions::console(),
                            ));
                            result_json = crate::verify_rt::js_to_json(&vm, v).ok();
                            match ReplayValue::from_js_strict(&vm, v) {
                                Ok(rv) => result_replay = Some(rv),
                                Err(err) => result_capture_error = Some(err),
                            }
                        }
                        PromisePoll::Rejected(err_v) => {
                            vm.mark_promise_rejection_observed(final_val);
                            vm.unpin_host_root(top_root);
                            let rep = vm.inspect_thrown(err_v);
                            exit_code = if rep.is_cap_denied() { 6 } else { 1 };
                            turn_error = Some(TurnError::Thrown(rep));
                        }
                        PromisePoll::Pending => {
                            hung_top_level_promise = true;
                            pinned_hung_root = Some(top_root);
                            exit_code = 1;
                            turn_error = Some(TurnError::Internal(
                                "top-level turn promise remained pending after quiescence".into(),
                            ));
                        }
                    },
                    Err(e) => {
                        vm.unpin_host_root(top_root);
                        let (c, te) = classify_vm_error(&vm, &e);
                        exit_code = c;
                        turn_error = Some(te);
                    }
                }
            }
            Err(e) => {
                let (c, te) = classify_vm_error(&vm, &e);
                exit_code = c;
                turn_error = Some(te);
            }
        }

        let folded_fuel = if opts.attach_profiler {
            Profiler::detach(&mut vm).map(|p| p.fuel_stacks().clone())
        } else {
            None
        };

        let fuel_spent = vm.live_fuel_spent().saturating_sub(fuel_before);
        if matches!(turn_error, Some(TurnError::Stop(_))) {
            events_sink.lock().unwrap().push(ReplayEvent::StopAtFuel {
                fuel_spent,
                reason: turn_error
                    .as_ref()
                    .map(TurnError::summary)
                    .unwrap_or_else(|| "stopped".into()),
            });
        }

        // Capture hygiene snapshot BEFORE clearing timers/promises or resetting VM!
        let pending_timers = driver.pending_timer_count();
        let pending_host_promises = driver.pending_promise_count();
        let pending_promises = vm.pending_promise_summary(None);
        if let Some(root) = pinned_hung_root {
            vm.unpin_host_root(root);
        }
        let (unhandled_vals, unhandled_overflow) = vm.take_unhandled_rejections();
        let unhandled_rejections: Vec<ThrownReport> = unhandled_vals
            .into_iter()
            .map(|v| vm.inspect_thrown(v))
            .collect();
        let effective_baseline_caps =
            baseline_cap_count + minted_exact_caps.load(Ordering::Relaxed);
        let cap_live_delta = vm.cap_live_count().saturating_sub(effective_baseline_caps);
        let added_globals: Vec<String> = vm
            .own_global_keys()
            .into_iter()
            .filter(|k| !baseline_globals.contains(k))
            .collect();
        let hygiene = HygieneSnapshot {
            hung_top_level_promise,
            pending_promises,
            unhandled_rejections,
            unhandled_rejections_overflow: unhandled_overflow,
            pending_timers,
            pending_host_promises,
            cap_live_delta,
            added_globals,
        };

        let charged_bytes = vm.heap.charged_bytes();
        let minor_gcs = vm
            .heap
            .stats()
            .minor_gc_count
            .saturating_sub(minor_gcs_before);
        let dict_mode_shapes = vm.dict_mode_shape_count();

        // Check strict replay divergence invariants before clearing driver
        let mut final_div = replay_divergence.lock().unwrap().take();
        if final_div.is_none() {
            final_div = driver.take_replay_divergence();
        }
        if final_div.is_none() && driver.has_unconsumed_replay_timeline() {
            final_div = Some("unconsumed TimerFire/PromiseSettle timeline events remaining".into());
        }
        if final_div.is_none()
            && let Some(ref cq) = strict_clock_q
        {
            let g = cq.lock().unwrap();
            if g.underflow {
                final_div = Some("guest read clock more times than recorded".into());
            } else if !g.reads.is_empty() {
                final_div = Some("unconsumed recorded ClockRead events remaining".into());
            }
        }
        if final_div.is_none()
            && let (Some(rq), Some(ru)) = (&strict_rng_q, &strict_rng_underflow)
        {
            if *ru.lock().unwrap() {
                final_div = Some("guest drew more RNG words than recorded".into());
            } else if !rq.lock().unwrap().is_empty() {
                final_div = Some("unconsumed recorded RngDraw words remaining".into());
            }
        }
        if final_div.is_none()
            && let Some(ref exp) = strict_expected_invokes
            && !exp.lock().unwrap().is_empty()
        {
            final_div = Some("unconsumed recorded tool calls remaining".into());
        }
        if final_div.is_none()
            && let Some(ref sr) = strict_sync_returns
            && !sr.lock().unwrap().is_empty()
        {
            final_div = Some("unconsumed recorded SyncCapReturn events remaining".into());
        }

        driver.clear_all(&mut vm);
        vm.clear_cap_resolver();
        vm.set_interrupt_handle(None);
        drop(interrupt_handle);

        let crashed = host_model.crashed();
        let crashed_at_commit = if crashed { opts.crash_after_commit } else { None };
        let host_state = host_model
            .crashed_snapshot()
            .unwrap_or_else(|| host_model.state_snapshot());
        let commit_count = host_model.commit_count();

        // Unconditionally discard crashed, interrupted, or poisoned VMs!
        if !crashed && !vm.heap.is_poisoned() && !vm.interrupted_abort() {
            self.release_vm(vm);
        }

        let (taint_mask, mut tool_calls, staged_effects) = {
            let st_g = tool_state.lock().unwrap();
            (
                st_g.taint_mask,
                st_g.call_records.clone(),
                st_g.staged_effects.clone(),
            )
        };
        let captured_logs = core::mem::take(&mut *logs.lock().unwrap());
        let recorded_events = core::mem::take(&mut *events_sink.lock().unwrap());
        // Reconcile async PromiseSettle outcomes back onto ToolCallRecord.{ok, response}
        // so protocol / diff / perturb oracles observe real async fulfill vs reject states.
        for ev in &recorded_events {
            if let ReplayEvent::PromiseSettle {
                seq,
                fulfilled,
                value,
                ..
            } = ev
                && let Some(call) = tool_calls.iter_mut().find(|c| c.seq == *seq)
            {
                call.ok = *fulfilled;
                call.response = Some(value.clone());
            }
        }

        let report = AgentTurnReport {
            ok,
            exit_code,
            result_summary,
            result_json,
            result_replay,
            error: turn_error,
            logs: captured_logs,
            logs_truncated: logs_truncated.load(Ordering::Relaxed),
            fuel_spent,
            elapsed_ms: start.elapsed().as_secs_f64() * 1000.0,
            taint_mask,
            tool_calls,
            staged_effects,
        };

        Ok(TurnRecord {
            report,
            result_capture_error,
            host_state,
            charged_bytes,
            minor_gcs,
            dict_mode_shapes,
            hygiene,
            journal: HostJournal::new(ReplayFidelity::Faithful, recorded_events),
            commit_count,
            crashed_at_commit,
            folded_fuel,
            replay_divergence: final_div,
        })
    }

    /// Boot a fresh persistent VM + `TurnDriver` + `HostModel` for multi-turn stateful checks
    /// (`RetentionChecker` & `SeamRehearsal`, `LLP 0018.001 §2.3` & `0018.004 §2.4`).
    pub fn boot_persistent_vm(&self) -> Result<PersistentVmBundle, String> {
        let cfg = &self.host_config;
        let host_model = self.host_model.clone_box();
        let driver = TurnDriver::new(cfg.initial_now_ms, cfg.max_virtual_advance_ms);
        let rng_state = Arc::new(AtomicU64::new(normalize_seed(cfg.rng_seed)));
        let rng_c = Arc::clone(&rng_state);
        let host_rng = HostRng::from_next_u64(move || {
            let mut x = rng_c.load(Ordering::Relaxed);
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            rng_c.store(x, Ordering::Relaxed);
            x
        });
        let vm_cfg = VmConfig {
            max_heap_bytes: cfg.max_heap_bytes,
            fuel_budget: u64::MAX,
            lockdown: false,
            allow_eval: false,
            host_env: HostEnv {
                clock: driver.host_clock(),
                time_origin_ms: Some(cfg.initial_now_ms as f64),
                tz_offset_minutes: cfg.tz_offset_minutes,
                rng: Some(host_rng),
                console: Some(HostConsole::silent()),
                ..HostEnv::default()
            },
            external_natives: vec![TurnDriver::external_native_entry()],
            ..VmConfig::default()
        };
        let mut vm = Vm::new(vm_cfg).map_err(|e| format!("persistent VM boot failed: {e}"))?;
        vm.rng_state = normalize_seed(cfg.rng_seed);
        TurnDriver::install_globals(&mut vm).map_err(|e| e.to_string())?;

        let mut reg = ToolRegistry::new();
        host_model.register_tools(&mut reg)?;
        let tool_state = Arc::new(Mutex::new(ToolRuntimeState::new(Arc::new(
            TaskBudget::default(),
        ))));
        let _ = reg
            .install_into_vm(&mut vm, Arc::clone(&tool_state))
            .map_err(|e| e.to_string())?;
        let cap_exports = host_model.capability_exports();
        if !cap_exports.is_empty() {
            vm.set_cap_resolver(Box::new(VerifyCapabilityResolver::new(
                cap_exports,
                Arc::clone(&tool_state),
                Arc::new(AtomicUsize::new(0)),
            )));
        }
        vm.lockdown_intrinsics();
        Ok((vm, driver, host_model, tool_state))
    }

    fn acquire_vm(&self, cfg: &HostConfig) -> Result<Vm, String> {
        if let Some(mut vm) = self.vm_cache.borrow_mut().take()
            && !vm.heap.is_poisoned()
            && vm.heap.max_heap_bytes == cfg.max_heap_bytes
            && vm.reset_from_template(&self.template).is_ok()
        {
            return Ok(vm);
        }
        let vm_cfg = VmConfig {
            max_heap_bytes: cfg.max_heap_bytes.max(self.template.min_heap_bytes()),
            fuel_budget: u64::MAX,
            lockdown: false,
            allow_eval: false,
            host_env: HostEnv::sandboxed(cfg.initial_now_ms),
            external_natives: vec![TurnDriver::external_native_entry()],
            ..VmConfig::default()
        };
        let mut vm = Vm::new(vm_cfg).map_err(|e| format!("VM allocation failed: {e}"))?;
        vm.reset_from_template(&self.template)
            .map_err(|e| format!("RealmTemplate reset failed: {e}"))?;
        Ok(vm)
    }

    fn release_vm(&self, vm: Vm) {
        *self.vm_cache.borrow_mut() = Some(vm);
    }
}

fn build_base_template(cfg: &HostConfig) -> Result<RealmTemplate, String> {
    let vm_cfg = VmConfig {
        max_heap_bytes: cfg.max_heap_bytes,
        fuel_budget: u64::MAX,
        lockdown: false,
        allow_eval: false,
        host_env: HostEnv::sandboxed(cfg.initial_now_ms),
        external_natives: vec![TurnDriver::external_native_entry()],
        ..VmConfig::default()
    };
    let mut vm = Vm::new(vm_cfg).map_err(|e| format!("template VM boot failed: {e}"))?;
    TurnDriver::install_globals(&mut vm).map_err(|e| e.to_string())?;
    vm.lockdown_intrinsics();
    vm.capture_realm_template()
        .map_err(|e| format!("RealmTemplate capture failed: {e}"))
}

fn collect_tool_specs(host_model: &dyn HostModel) -> Result<Vec<ReplayToolSpec>, String> {
    let mut reg = ToolRegistry::new();
    host_model.register_tools(&mut reg)?;
    let mut specs = reg.tool_specs();
    for cap in host_model.capability_exports() {
        let expects_object_arg = cap
            .meta
            .input_schema
            .get("type")
            .and_then(JsonValue::as_str)
            == Some("object");
        specs.push(ReplayToolSpec {
            name: cap.meta.name,
            effect: cap.meta.effect,
            taints: cap.meta.taints,
            forbids_taint: cap.meta.forbids_taint,
            is_async: cap.meta.is_async,
            expects_object_arg,
        });
    }
    Ok(specs)
}

pub(crate) fn compile_code_spec(
    code: &CodeSpec,
    check_boundaries: bool,
    boundary_cast_scope: BoundaryCastScope,
) -> Result<(Vec<u8>, Option<BoundaryReport>), String> {
    let compile_one = |src: &str, opts: &CompileOptions| -> Result<(Vec<u8>, Option<BoundaryReport>), String> {
        if check_boundaries {
            let (bytes, rep) = compile_source_with_boundary_report(src, opts)
                .map_err(|e| format!("compile error in {}: {e}", opts.filename))?;
            Ok((bytes, Some(rep)))
        } else {
            let bytes = compile_source(src, opts)
                .map_err(|e| format!("compile error in {}: {e}", opts.filename))?;
            Ok((bytes, None))
        }
    };
    match code {
        CodeSpec::Module {
            source,
            filename,
            is_typescript,
            ..
        } => {
            let opts = CompileOptions {
                is_typescript: *is_typescript,
                is_script: false,
                filename: filename.clone(),
                return_module_namespace: true,
                check_boundaries,
                boundary_cast_scope,
                ..CompileOptions::default()
            };
            compile_one(source, &opts)
        }
        CodeSpec::AgentSnippet {
            source,
            filename,
            is_typescript,
        } => {
            let opts = CompileOptions {
                is_typescript: *is_typescript,
                is_script: false,
                filename: filename.clone(),
                return_module_namespace: true,
                check_boundaries,
                boundary_cast_scope,
                ..CompileOptions::default()
            };
            let trimmed = source.trim();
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
                let expr_wrapped =
                    format!("export default (async () => {{ return ({trimmed}); }})();");
                if let Ok(res) = compile_one(&expr_wrapped, &opts) {
                    return Ok(res);
                }
            }
            let stmt_wrapped = format!("export default (async () => {{{source}\n}})();");
            compile_one(&stmt_wrapped, &opts)
        }
    }
}

/// Compile a `CodeSpec` as a reusable single-load function module (`export default async function
/// __turn() { ... }` for snippets) so `RetentionChecker` calls `vm.call_value` repeatedly without
/// ever reloading modules (`LLP 0018.001 §2.3`).
pub(crate) fn compile_persistent_callable(code: &CodeSpec) -> Result<(Vec<u8>, String), String> {
    match code {
        CodeSpec::Module {
            source,
            filename,
            is_typescript,
            export_name,
            ..
        } => {
            let opts = CompileOptions {
                is_typescript: *is_typescript,
                is_script: false,
                filename: filename.clone(),
                return_module_namespace: true,
                ..CompileOptions::default()
            };
            let bytes = compile_source(source, &opts)
                .map_err(|e| format!("compile error in {filename}: {e}"))?;
            Ok((bytes, export_name.clone()))
        }
        CodeSpec::AgentSnippet {
            source,
            filename,
            is_typescript,
        } => {
            let opts = CompileOptions {
                is_typescript: *is_typescript,
                is_script: false,
                filename: filename.clone(),
                return_module_namespace: true,
                ..CompileOptions::default()
            };
            let wrapped = format!("export default async function __turn() {{{source}\n}}");
            let bytes = compile_source(&wrapped, &opts)
                .map_err(|e| format!("compile error in {filename}: {e}"))?;
            Ok((bytes, "default".into()))
        }
    }
}

fn wrap_handler(
    tool_name: String,
    is_async: bool,
    inner: ToolHandler,
    occ_map: Arc<Mutex<HashMap<String, u32>>>,
    faults: Arc<HashMap<CallKey, FaultKind>>,
    response_hook: Option<ResponseHook>,
) -> ToolHandler {
    Arc::new(move |vm, args| {
        let occ = {
            let mut g = occ_map.lock().unwrap();
            let entry = g.entry(tool_name.clone()).or_insert(0);
            let cur = *entry;
            *entry = cur.saturating_add(1);
            cur
        };
        let key = CallKey {
            tool: tool_name.clone(),
            occurrence: occ,
        };
        if let Some(fault) = faults.get(&key) {
            return match fault {
                FaultKind::Error(msg) => {
                    if is_async {
                        Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                            delay_ms: 0,
                            outcome: Err(msg.clone()),
                        }))
                    } else {
                        Err(ToolError::Failed(msg.clone()))
                    }
                }
                FaultKind::Timeout => {
                    if is_async {
                        Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                            delay_ms: 0,
                            outcome: Err("TOOL_TIMEOUT".into()),
                        }))
                    } else {
                        Err(ToolError::Failed("TOOL_TIMEOUT".into()))
                    }
                }
                FaultKind::EmptyResult => {
                    if is_async {
                        Ok(ToolOutcome::PendingAsync(PendingAsyncSpec::Local {
                            delay_ms: 0,
                            outcome: Ok(ReplayValue::Null),
                        }))
                    } else {
                        Ok(ToolOutcome::Sync(JsonValue::Null))
                    }
                }
            };
        }
        let outcome = inner(vm, args)?;
        if let Some(ref hook) = response_hook {
            Ok(hook(&tool_name, occ, outcome))
        } else {
            Ok(outcome)
        }
    })
}

fn wrap_registry_for_verify(
    raw: &ToolRegistry,
    occ_map: Arc<Mutex<HashMap<String, u32>>>,
    faults: Arc<HashMap<CallKey, FaultKind>>,
    response_hook: Option<ResponseHook>,
) -> Result<ToolRegistry, String> {
    let mut out = ToolRegistry::new();
    for (meta, handler) in raw.entries() {
        let wrapped = wrap_handler(
            meta.name.clone(),
            meta.is_async,
            handler,
            Arc::clone(&occ_map),
            Arc::clone(&faults),
            response_hook.clone(),
        );
        out.register(meta, wrapped)?;
    }
    Ok(out)
}

/// Trigger a synchronized major stop-and-copy GC cycle on `vm`.
pub(crate) fn vm_collect_major(vm: &mut Vm) -> Result<(), String> {
    vm.sync_heap_from_state();
    let res = vm.heap.collect_major(&mut vm.roots);
    vm.shapes.bump_proto_epoch();
    vm.sync_state_from_heap();
    res.map_err(|_| "major GC out of memory".to_owned())
}

fn js_is_truthy(vm: &Vm, val: Value) -> bool {
    if val.is_undefined() || val.is_null() {
        return false;
    }
    if let Some(b) = val.as_bool() {
        return b;
    }
    if let Some(n) = val.as_f64() {
        return n != 0.0 && !n.is_nan();
    }
    if val.is_string() {
        if let Some(ptr) = val.as_ptr() {
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::CellHeader) };
            return hdr.extra != 0;
        }
        return false;
    }
    if val.is_bigint() {
        if let Some(ptr) = val.as_ptr() {
            return ibex_vm::bigint::bigint_to_string(vm, ptr, 10) != "0";
        }
        return false;
    }
    true
}

/// Install lightweight guest runtime contract helpers `globalThis.ibex = { requires, ensures,
/// invariant }` (`LLP 0018.004 §2.3`).
pub(crate) fn install_ibex_contract_prelude(vm: &mut Vm) -> Result<(), String> {
    let obj = new_plain_object(vm, 4).map_err(|e| e.to_string())?;
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    for (name, prefix) in [
        ("requires", "IBEX_REQUIRES_FAILED"),
        ("ensures", "IBEX_CONTRACT_VIOLATION"),
        ("invariant", "IBEX_CONTRACT_VIOLATION"),
    ] {
        let pfx = prefix.to_owned();
        let (fn_val, _) = scope
            .vm()
            .mint_host_cap(
                name,
                Box::new(move |vm, _slot, args| {
                    let cond = args.first().copied().unwrap_or(Value::UNDEFINED);
                    let truthy = js_is_truthy(vm, cond);
                    if truthy {
                        return Ok(Value::UNDEFINED);
                    }
                    let msg = args
                        .get(1)
                        .filter(|v| v.is_string())
                        .and_then(|v| v.as_ptr())
                        .map(|p| unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, p) })
                        .unwrap_or_else(|| format!("{name} failed"));
                    Err(vm.make_type_error(&format!("{pfx}: {msg}")))
                }),
            )
            .map_err(|e| e.to_string())?;
        let h_fn = scope.root(fn_val);
        let live_obj = scope.get(h_obj);
        let live_fn = scope.get(h_fn);
        set_plain_prop(scope.vm(), live_obj, name, live_fn).map_err(|e| e.to_string())?;
    }
    let final_obj = scope.get(h_obj);
    if let Some(ptr) = final_obj.as_ptr() {
        ibex_vm::descriptor::freeze_object(scope.vm(), ptr);
    }
    scope
        .vm()
        .set_global("ibex", final_obj)
        .map_err(|e| e.to_string())
}

fn extract_turn_promise(vm: &mut Vm, ns_val: Value) -> Value {
    let mut scope = vm.root_scope();
    let h_ns = scope.root(ns_val);
    let atom = scope.vm().roots.atoms.intern("default");
    let ns_live = scope.get(h_ns);
    ibex_vm::object::get_prop_by_atom(scope.vm(), ns_live, atom)
}

fn normalize_seed(seed: u64) -> u64 {
    if seed == 0 {
        0x9e37_79b9_7f4a_7c15
    } else {
        seed
    }
}

fn classify_vm_error(vm: &Vm, err: &VmError) -> (i32, TurnError) {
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
                (
                    if vm.interrupted_abort() || vm.timed_out() {
                        4
                    } else {
                        3
                    },
                    TurnError::Internal(err.to_string()),
                )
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

pub(crate) fn replay_value_to_json(rv: &ReplayValue) -> Result<JsonValue, String> {
    match rv {
        ReplayValue::Null | ReplayValue::Undefined => Ok(JsonValue::Null),
        ReplayValue::Bool(b) => Ok(JsonValue::Bool(*b)),
        ReplayValue::NumberBits(bits) => {
            let n = f64::from_bits(*bits);
            if n.is_finite() {
                Ok(JsonValue::Number(n))
            } else {
                Err("non-finite number cannot convert to JsonValue".into())
            }
        }
        ReplayValue::String(s) => Ok(JsonValue::String(s.clone())),
        ReplayValue::BigInt(s) => Ok(JsonValue::String(s.clone())),
        ReplayValue::Bytes(b) => Ok(JsonValue::Array(
            b.iter().map(|&x| JsonValue::Number(x as f64)).collect(),
        )),
        ReplayValue::Array(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(replay_value_to_json(item)?);
            }
            Ok(JsonValue::Array(out))
        }
        ReplayValue::Object(entries) => {
            let mut map = BTreeMap::new();
            for (k, v) in entries {
                map.insert(k.clone(), replay_value_to_json(v)?);
            }
            Ok(JsonValue::Object(map))
        }
    }
}
