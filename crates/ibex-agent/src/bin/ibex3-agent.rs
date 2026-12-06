//! `ibex3-agent` — thin NDJSON stdio worker binary for polyglot (Python / TypeScript / Go / Rust)
//! AI agent harnesses (`LLP 0014.002 §2.5`).
//!
//! Security & protocol guarantees:
//! - Exclusive ownership of protocol `stdout`: guest `console.*` and `print()` are routed strictly
//!   into bounded `logs`, so untrusted guest code can NEVER spoof a `tool_call` frame.
//! - Dedicated stdin reader thread enforcing `max_request_bytes` and dispatching `cancel` directly
//!   to `InterruptHandle::request_abort()` to break out of synchronous infinite loops immediately.
//! - Non-blocking concurrent `HostPromise` tool RPC so `await Promise.all([tools.a(), tools.b()])`
//!   emits both `tool_call` frames concurrently and settles in exact arrival order.
//!
//! @ref LLP 0014.002#25-thin-ibex3-agent-ndjson-worker-binary-cratesibex-agentsrcbinibex3-agentrs — ibex3-agent NDJSON stdio worker

use ibex_agent::driver::{
    PromisePoll, TurnDriver, drive_timers_and_microtasks, poll_promise, with_active_driver_scope,
};
use ibex_agent::json::{JsonValue, js_to_json, json_to_js};
use ibex_agent::tools::{
    EffectClass, EffectMode, TaskBudget, ToolMeta, ToolOutcome, ToolRegistry, ToolRuntimeState,
};
use ibex_agent::sandbox::{compile_agent_snippet, extract_turn_promise};
use ibex_agent::{AgentSandboxConfig, Checkpoint};
use ibex_value::Value;
use ibex_vm::{
    CapSlot, ConsoleLevel, HostConsole, HostEnv, HostPromise, HostRng, InterruptHandle,
    StopReason, Vm, VmConfig, VmError, restore_snapshot_with_caps, save_snapshot_with_prelude_caps,
    summarize_value_shape,
};
use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead, BufReader, Write};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::{Duration, Instant};

const DEFAULT_MAX_REQUEST_BYTES: usize = 4 * 1024 * 1024;
const MAX_LOGS: usize = 512;
const MAX_LOG_BYTES: usize = 256 * 1024;
const MAX_PENDING_TOOL_CALLS: usize = 64;
const MAX_CHECKPOINTS: usize = 16;
const MAX_CHECKPOINTS_TOTAL_BYTES: usize = 64 * 1024 * 1024;
const STDIN_QUEUE_BOUND: usize = 64;
const MAX_CANCELLED_IDS: usize = 1024;
const MAX_TURN_FUEL_CEILING: u64 = 500_000_000;
const MAX_TURN_TIMEOUT_CEILING_MS: u64 = 300_000;

#[derive(Default)]
struct CancelTracker {
    ids: HashSet<String>,
}

impl CancelTracker {
    fn record(&mut self, target: String) {
        if target.is_empty() {
            return;
        }
        if self.ids.len() >= MAX_CANCELLED_IDS {
            self.ids.clear();
        }
        self.ids.insert(target);
    }

    fn take(&mut self, run_id: &str) -> bool {
        !run_id.is_empty() && self.ids.remove(run_id)
    }
}

#[derive(Debug)]
enum IncomingMsg {
    Frame(JsonValue),
    ParseError(String),
    Eof,
}

#[derive(Default)]
struct CapturedLogs {
    entries: Vec<(ConsoleLevel, String)>,
    bytes: usize,
    truncated: bool,
}

fn make_console(logs: Arc<Mutex<CapturedLogs>>) -> HostConsole {
    HostConsole::new(move |level, msg| {
        let mut g = logs.lock().unwrap();
        if g.entries.len() >= MAX_LOGS || g.bytes >= MAX_LOG_BYTES {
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
        g.entries.push((level, stored));
    })
}

fn level_str(l: ConsoleLevel) -> &'static str {
    match l {
        ConsoleLevel::Log => "log",
        ConsoleLevel::Info => "info",
        ConsoleLevel::Warn => "warn",
        ConsoleLevel::Error => "error",
        ConsoleLevel::Debug => "debug",
    }
}

fn send_frame(stdout: &Arc<Mutex<io::Stdout>>, frame: &JsonValue) -> io::Result<()> {
    let mut out = stdout.lock().unwrap();
    let line = frame.to_json_string();
    out.write_all(line.as_bytes())?;
    out.write_all(b"\n")?;
    out.flush()
}

fn parse_u64_mask(v: &JsonValue, field: &str) -> Result<u64, String> {
    if let Some(n) = v.as_u64() {
        return Ok(n);
    }
    if let Some(s) = v.as_str() {
        let trimmed = s.trim();
        if let Some(hex) = trimmed.strip_prefix("0x").or_else(|| trimmed.strip_prefix("0X")) {
            return u64::from_str_radix(hex, 16)
                .map_err(|e| format!("invalid hex {field} {s:?}: {e}"));
        }
        return trimmed
            .parse::<u64>()
            .map_err(|e| format!("invalid {field} {s:?}: {e}"));
    }
    Err(format!("{field} must be an unsigned integer or hex/decimal string"))
}

fn normalize_seed(seed: u64) -> u64 {
    if seed == 0 {
        0x9e37_79b9_7f4a_7c15
    } else {
        seed
    }
}

fn make_worker_rng(state: Arc<AtomicU64>) -> HostRng {
    HostRng::from_next_u64(move || {
        let mut x = state.load(Ordering::Relaxed);
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        state.store(x, Ordering::Relaxed);
        x
    })
}

fn parse_worker_args() -> Result<(AgentSandboxConfig, usize, u64, Duration), String> {
    let mut cfg = AgentSandboxConfig::default();
    let mut max_req = DEFAULT_MAX_REQUEST_BYTES;
    let mut fuel_ceiling = MAX_TURN_FUEL_CEILING;
    let mut timeout_ceiling = Duration::from_millis(MAX_TURN_TIMEOUT_CEILING_MS);
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                eprintln!(
                    "Usage: ibex3-agent [--max-heap-mb <n>] [--fuel <n>] [--timeout-ms <ms>] [--now-ms <i64>] [--seed <u64>] [--max-request-bytes <n>]"
                );
                std::process::exit(0);
            }
            "--max-heap-mb" => {
                i += 1;
                let mb: usize = args
                    .get(i)
                    .ok_or("--max-heap-mb requires a value")?
                    .parse()
                    .map_err(|e| format!("invalid --max-heap-mb: {e}"))?;
                cfg.max_heap_bytes = mb.clamp(1, 2047) * 1024 * 1024;
            }
            "--fuel" => {
                i += 1;
                cfg.fuel_budget = args
                    .get(i)
                    .ok_or("--fuel requires a value")?
                    .parse()
                    .map_err(|e| format!("invalid --fuel: {e}"))?;
                fuel_ceiling = cfg.fuel_budget;
            }
            "--timeout-ms" => {
                i += 1;
                let ms: u64 = args
                    .get(i)
                    .ok_or("--timeout-ms requires a value")?
                    .parse()
                    .map_err(|e| format!("invalid --timeout-ms: {e}"))?;
                cfg.timeout = Some(Duration::from_millis(ms));
                timeout_ceiling = Duration::from_millis(ms);
            }
            "--now-ms" => {
                i += 1;
                cfg.initial_now_ms = args
                    .get(i)
                    .ok_or("--now-ms requires a value")?
                    .parse()
                    .map_err(|e| format!("invalid --now-ms: {e}"))?;
            }
            "--seed" => {
                i += 1;
                cfg.seed = args
                    .get(i)
                    .ok_or("--seed requires a value")?
                    .parse()
                    .map_err(|e| format!("invalid --seed: {e}"))?;
            }
            "--max-request-bytes" => {
                i += 1;
                max_req = args
                    .get(i)
                    .ok_or("--max-request-bytes requires a value")?
                    .parse()
                    .map_err(|e| format!("invalid --max-request-bytes: {e}"))?;
            }
            other => return Err(format!("unknown option {other:?}")),
        }
        i += 1;
    }
    Ok((cfg, max_req, fuel_ceiling, timeout_ceiling))
}

struct WorkerState {
    cfg: AgentSandboxConfig,
    fuel_ceiling: u64,
    timeout_ceiling: Duration,
    vm: Vm,
    driver: TurnDriver,
    registry: ToolRegistry,
    tool_state: Arc<Mutex<ToolRuntimeState>>,
    cap_slots: Vec<(String, CapSlot)>,
    task_budget: Arc<TaskBudget>,
    logs: Arc<Mutex<CapturedLogs>>,
    interrupt: InterruptHandle,
    rng_state: Arc<AtomicU64>,
    pending_calls: Arc<Mutex<HashMap<u64, HostPromise>>>,
    next_call_id: Arc<AtomicU64>,
    active_run_id: Arc<Mutex<String>>,
    cancelled_runs: Arc<Mutex<CancelTracker>>,
    stdout: Arc<Mutex<io::Stdout>>,
    checkpoints: HashMap<String, Checkpoint>,
    next_ckpt_id: u64,
}

impl WorkerState {
    #[allow(clippy::too_many_arguments)]
    fn new(
        cfg: AgentSandboxConfig,
        fuel_ceiling: u64,
        timeout_ceiling: Duration,
        registry: ToolRegistry,
        interrupt: InterruptHandle,
        active_run_id: Arc<Mutex<String>>,
        cancelled_runs: Arc<Mutex<CancelTracker>>,
        stdout: Arc<Mutex<io::Stdout>>,
    ) -> Result<Self, String> {
        let logs = Arc::new(Mutex::new(CapturedLogs::default()));
        let driver = TurnDriver::new(cfg.initial_now_ms, cfg.max_virtual_advance_ms);
        let task_budget = Arc::new(TaskBudget::default());
        let tool_state = Arc::new(Mutex::new(ToolRuntimeState::new(Arc::clone(&task_budget))));
        let pending_calls = Arc::new(Mutex::new(HashMap::new()));
        let next_call_id = Arc::new(AtomicU64::new(1));
        let rng_state = Arc::new(AtomicU64::new(normalize_seed(cfg.seed)));
        let (vm, cap_slots) = Self::boot_and_lockdown_vm(
            &cfg,
            &driver,
            &logs,
            &interrupt,
            &rng_state,
            &registry,
            &tool_state,
        )?;
        Ok(Self {
            cfg,
            fuel_ceiling,
            timeout_ceiling,
            vm,
            driver,
            registry,
            tool_state,
            cap_slots,
            task_budget,
            logs,
            interrupt,
            rng_state,
            pending_calls,
            next_call_id,
            active_run_id,
            cancelled_runs,
            stdout,
            checkpoints: HashMap::new(),
            next_ckpt_id: 1,
        })
    }

    fn boot_vm(
        cfg: &AgentSandboxConfig,
        driver: &TurnDriver,
        logs: &Arc<Mutex<CapturedLogs>>,
        interrupt: &InterruptHandle,
        rng_state: &Arc<AtomicU64>,
    ) -> Result<Vm, String> {
        let init_seed = rng_state.load(Ordering::Relaxed);
        let rng = make_worker_rng(Arc::clone(rng_state));
        let vm_cfg = VmConfig {
            max_heap_bytes: cfg.max_heap_bytes,
            fuel_budget: u64::MAX,
            lockdown: false,
            allow_eval: false,
            host_env: HostEnv {
                clock: driver.host_clock(),
                time_origin_ms: Some(cfg.initial_now_ms as f64),
                tz_offset_minutes: cfg.tz_offset_minutes,
                rng: Some(rng),
                console: Some(make_console(Arc::clone(logs))),
                ..HostEnv::default()
            },
            external_natives: vec![TurnDriver::external_native_entry()],
            ..VmConfig::default()
        };
        let mut vm = Vm::new(vm_cfg).map_err(|e| e.to_string())?;
        vm.rng_state = init_seed;
        if cfg.enable_virtual_timers {
            TurnDriver::install_globals(&mut vm).map_err(|e| e.to_string())?;
        }
        vm.set_interrupt_handle(Some(interrupt.clone()));
        Ok(vm)
    }

    /// Transactionally boot a fresh VM, install `registry`, and lock down intrinsics BEFORE any
    /// state on `self` is committed (so a mid-install OOM can never leave an unlocked VM live).
    fn boot_and_lockdown_vm(
        cfg: &AgentSandboxConfig,
        driver: &TurnDriver,
        logs: &Arc<Mutex<CapturedLogs>>,
        interrupt: &InterruptHandle,
        rng_state: &Arc<AtomicU64>,
        registry: &ToolRegistry,
        tool_state: &Arc<Mutex<ToolRuntimeState>>,
    ) -> Result<(Vm, Vec<(String, CapSlot)>), String> {
        let mut vm = Self::boot_vm(cfg, driver, logs, interrupt, rng_state)?;
        let cap_slots = registry
            .install_into_vm(&mut vm, Arc::clone(tool_state))
            .map_err(|e| e.to_string())?;
        vm.lockdown_intrinsics();
        Ok((vm, cap_slots))
    }

    fn reset_realm_with_registry(&mut self, next_registry: Option<ToolRegistry>) -> Result<(), String> {
        let fresh_rng = Arc::new(AtomicU64::new(normalize_seed(self.cfg.seed)));
        let reg_ref = next_registry.as_ref().unwrap_or(&self.registry);
        let (fresh_vm, fresh_slots) = Self::boot_and_lockdown_vm(
            &self.cfg,
            &self.driver,
            &self.logs,
            &self.interrupt,
            &fresh_rng,
            reg_ref,
            &self.tool_state,
        )?;
        // Commit only after the replacement VM is completely installed and locked down!
        self.driver.clear_timers(&mut self.vm);
        self.pending_calls.lock().unwrap().clear();
        self.checkpoints.clear();
        self.driver.set_now_ms(self.cfg.initial_now_ms);
        self.rng_state = fresh_rng;
        self.vm = fresh_vm;
        self.cap_slots = fresh_slots;
        if let Some(reg) = next_registry {
            self.registry = reg;
        }
        self.tool_state.lock().unwrap().taint_mask = 0;
        Ok(())
    }

    fn reset_realm(&mut self) -> Result<(), String> {
        self.reset_realm_with_registry(None)
    }

    fn init_tools_from_json(&mut self, tools_arr: &[JsonValue]) -> Result<(), String> {
        let mut reg = ToolRegistry::new();
        for item in tools_arr {
            if item.as_object().is_none() {
                return Err("each entry in 'tools' must be a JSON object".into());
            }
            let name = item
                .get("name")
                .and_then(JsonValue::as_str)
                .ok_or("tool missing string 'name'")?
                .to_owned();
            let description = item
                .get("description")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .to_owned();
            let input_schema = item
                .get("inputSchema")
                .cloned()
                .unwrap_or_else(|| JsonValue::Object(Default::default()));
            let output_schema = item.get("outputSchema").cloned();
            let effect = match item.get("effect") {
                None | Some(JsonValue::Null) => EffectClass::Read,
                Some(v) => {
                    let s = v
                        .as_str()
                        .ok_or_else(|| format!("tool '{name}': 'effect' must be a string"))?;
                    EffectClass::from_str_opt(s)
                        .ok_or_else(|| format!("tool '{name}': unknown effect class {s:?}"))?
                }
            };
            let taints = match item.get("taints") {
                None | Some(JsonValue::Null) => 0,
                Some(v) => parse_u64_mask(v, "taints")?,
            };
            let forbids_taint = match item.get("forbidsTaint") {
                None | Some(JsonValue::Null) => 0,
                Some(v) => parse_u64_mask(v, "forbidsTaint")?,
            };
            let max_calls_per_task = match item.get("maxCalls") {
                None | Some(JsonValue::Null) => None,
                Some(v) => {
                    let n = v
                        .as_u64()
                        .ok_or_else(|| format!("tool '{name}': 'maxCalls' must be a non-negative integer"))?;
                    let c = u32::try_from(n).map_err(|_| {
                        format!("tool '{name}': 'maxCalls' ({n}) exceeds u32::MAX")
                    })?;
                    Some(c)
                }
            };
            let mut meta = ToolMeta::new(name.clone(), description, input_schema);
            meta.output_schema = output_schema;
            meta.effect = effect;
            meta.taints = taints;
            meta.forbids_taint = forbids_taint;
            meta.max_calls_per_task = max_calls_per_task;
            meta.is_async = true;

            let stdout = Arc::clone(&self.stdout);
            let pending = Arc::clone(&self.pending_calls);
            let next_id = Arc::clone(&self.next_call_id);
            let run_id_arc = Arc::clone(&self.active_run_id);
            let tool_name = name.clone();
            reg.register(
                meta,
                Arc::new(move |vm: &mut Vm, args: JsonValue| {
                    if pending.lock().unwrap().len() >= MAX_PENDING_TOOL_CALLS {
                        return Err(ibex_agent::ToolError::Denied {
                            reason: "too_many_pending_calls".into(),
                            message: format!(
                                "maximum concurrent pending tool calls exceeded ({MAX_PENDING_TOOL_CALLS})"
                            ),
                        });
                    }
                    let (js_promise, host_promise) = vm
                        .create_host_promise(1)
                        .map_err(|_| ibex_agent::ToolError::Failed("out of memory".into()))?;
                    let call_id = next_id.fetch_add(1, Ordering::Relaxed);
                    let rid = run_id_arc.lock().unwrap().clone();
                    let frame = JsonValue::object([
                        ("type", JsonValue::String("tool_call".into())),
                        ("id", JsonValue::String(rid)),
                        ("call_id", JsonValue::Number(call_id as f64)),
                        ("tool", JsonValue::String(tool_name.clone())),
                        ("args", args),
                    ]);
                    if let Err(e) = send_frame(&stdout, &frame) {
                        let _ = vm.unpin_host_root(host_promise.into_host_root());
                        return Err(ibex_agent::ToolError::Failed(format!(
                            "failed to write tool_call frame: {e}"
                        )));
                    }
                    pending.lock().unwrap().insert(call_id, host_promise);
                    Ok(ToolOutcome::Async(js_promise))
                }),
            )?;
        }
        self.reset_realm_with_registry(Some(reg))
    }

    fn checkpoint(&mut self, label: &str) -> Result<String, String> {
        if self.vm.roots.active_frames > 0
            || !self.vm.roots.microtasks.is_empty()
            || self.driver.has_pending_timers()
            || self.vm.roots.live_host_roots > 0
            || !self.pending_calls.lock().unwrap().is_empty()
        {
            return Err("not_quiescent: cannot checkpoint with active work, timers, or pending tool calls".into());
        }
        if self.checkpoints.len() >= MAX_CHECKPOINTS {
            return Err(format!(
                "checkpoint limit exceeded ({MAX_CHECKPOINTS}); drop an older checkpoint first"
            ));
        }
        let existing_bytes: usize = self
            .checkpoints
            .values()
            .map(|c| c.snapshot_bytes.len())
            .sum();
        let prelude_caps: Vec<CapSlot> = self.cap_slots.iter().map(|(_, s)| *s).collect();
        let snap = save_snapshot_with_prelude_caps(&mut self.vm, &prelude_caps)
            .map_err(|e| e.to_string())?;
        if existing_bytes.saturating_add(snap.len()) > MAX_CHECKPOINTS_TOTAL_BYTES {
            return Err(format!(
                "total checkpoint storage exceeds {} bytes; drop an older checkpoint first",
                MAX_CHECKPOINTS_TOTAL_BYTES
            ));
        }
        let id = format!("ckpt-{}", self.next_ckpt_id);
        self.next_ckpt_id += 1;
        let (now_ms, driver_initial_ms, next_timer_id) = self.driver.state_snapshot();
        self.checkpoints.insert(
            id.clone(),
            Checkpoint {
                label: label.to_owned(),
                snapshot_bytes: snap,
                cap_slots: self.cap_slots.clone(),
                now_ms,
                driver_initial_ms,
                next_timer_id,
                taint_mask: self.tool_state.lock().unwrap().taint_mask,
                rng_state: self.rng_state.load(Ordering::Relaxed),
            },
        );
        Ok(id)
    }

    fn drop_checkpoint(&mut self, ckpt_id: &str) -> Result<(), String> {
        if self.checkpoints.remove(ckpt_id).is_some() {
            Ok(())
        } else {
            Err(format!("unknown checkpoint '{ckpt_id}'"))
        }
    }

    fn rollback(&mut self, ckpt_id: &str) -> Result<(), String> {
        let Some(ckpt) = self.checkpoints.get(ckpt_id).cloned() else {
            return Err(format!("unknown checkpoint '{ckpt_id}'"));
        };
        let bindings = self
            .registry
            .rebind_callbacks(&ckpt.cap_slots, Arc::clone(&self.tool_state))?;
        let new_rng = Arc::new(AtomicU64::new(normalize_seed(ckpt.rng_state)));
        let vm_cfg = VmConfig {
            max_heap_bytes: self.cfg.max_heap_bytes,
            fuel_budget: u64::MAX,
            lockdown: true,
            allow_eval: false,
            host_env: HostEnv {
                clock: self.driver.host_clock(),
                time_origin_ms: Some(self.cfg.initial_now_ms as f64),
                tz_offset_minutes: self.cfg.tz_offset_minutes,
                rng: Some(make_worker_rng(Arc::clone(&new_rng))),
                console: Some(make_console(Arc::clone(&self.logs))),
                ..HostEnv::default()
            },
            external_natives: vec![TurnDriver::external_native_entry()],
            ..VmConfig::default()
        };
        let mut restored = restore_snapshot_with_caps(&ckpt.snapshot_bytes, vm_cfg, bindings)
            .map_err(|e| e.to_string())?;
        restored.rng_state = normalize_seed(ckpt.rng_state);
        restored.set_interrupt_handle(Some(self.interrupt.clone()));
        // Commit atomically only after restore succeeds!
        self.driver.clear_timers(&mut self.vm);
        self.pending_calls.lock().unwrap().clear();
        self.driver
            .restore_state(ckpt.now_ms, ckpt.driver_initial_ms, ckpt.next_timer_id);
        self.rng_state = new_rng;
        self.vm = restored;
        self.cap_slots = ckpt.cap_slots;
        self.tool_state.lock().unwrap().taint_mask |= ckpt.taint_mask;
        Ok(())
    }

    fn run_turn(
        &mut self,
        run_id: &str,
        code: &str,
        filename: &str,
        fuel_override: Option<u64>,
        timeout_ms_override: Option<u64>,
        rx: &mpsc::Receiver<IncomingMsg>,
    ) -> JsonValue {
        *self.active_run_id.lock().unwrap() = run_id.to_owned();
        let already_cancelled = self.cancelled_runs.lock().unwrap().take(run_id);
        if !already_cancelled {
            self.interrupt.clear();
        }
        {
            let mut l = self.logs.lock().unwrap();
            l.entries.clear();
            l.bytes = 0;
            l.truncated = false;
        }
        self.tool_state.lock().unwrap().begin_turn(EffectMode::Allow, true);

        if already_cancelled {
            self.interrupt.clear();
            *self.active_run_id.lock().unwrap() = String::new();
            return self.build_run_result(
                run_id,
                false,
                4,
                None,
                None,
                Some(JsonValue::object([
                    ("kind", JsonValue::String("stop".into())),
                    ("reason", JsonValue::String("interrupted".into())),
                    ("message", JsonValue::String("turn cancelled by host".into())),
                ])),
                0,
            );
        }

        let ibc = match compile_agent_snippet(code, filename, &self.cfg) {
            Ok(b) => b,
            Err(ce) => {
                *self.active_run_id.lock().unwrap() = String::new();
                return self.build_run_result(
                    run_id,
                    false,
                    2,
                    None,
                    None,
                    Some(JsonValue::object([
                        ("kind", JsonValue::String("compile".into())),
                        ("message", JsonValue::String(ce.message)),
                    ])),
                    0,
                );
            }
        };

        // Per-turn fuel and timeout overrides are clamped against explicit CLI / safety ceilings.
        let fuel = fuel_override
            .map(|f| f.min(self.fuel_ceiling))
            .unwrap_or(self.cfg.fuel_budget);
        self.vm.set_fuel_budget(fuel);
        let timeout = timeout_ms_override
            .map(|ms| Duration::from_millis(ms).min(self.timeout_ceiling))
            .or(self.cfg.timeout);
        let turn_deadline = timeout.map(|d| Instant::now() + d);
        self.vm.set_deadline(turn_deadline);
        let fuel0 = self.vm.fuel_spent();

        let run_res =
            with_active_driver_scope(&mut self.vm, &mut self.driver, |vm| vm.run_module(ibc));

        let mut ok = true;
        let mut exit_code = 0i32;
        let mut result_json = None;
        let mut result_summary = None;
        let mut err_obj: Option<JsonValue> = None;

        match run_res {
            Ok(ns_val) => {
                let promise_val = extract_turn_promise(&mut self.vm, ns_val);
                let root = self.vm.pin_host_root(promise_val, 0);
                'drive: loop {
                    if let Err(e) =
                        drive_timers_and_microtasks(&mut self.vm, &mut self.driver, Some(&root))
                    {
                        let (c, obj) = self.format_vm_err(&e);
                        ok = false;
                        exit_code = c;
                        err_obj = Some(obj);
                        break 'drive;
                    }
                    let cur = self.vm.read_host_root(&root).unwrap_or(Value::UNDEFINED);
                    match poll_promise(&self.vm, cur) {
                        PromisePoll::Fulfilled(v) | PromisePoll::NotAPromise(v) => {
                            result_summary = Some(summarize_value_shape(&self.vm, v, 8 * 1024));
                            result_json = js_to_json(&self.vm, v).ok();
                            break 'drive;
                        }
                        PromisePoll::Rejected(r) => {
                            let rep = self.vm.inspect_thrown(r);
                            ok = false;
                            exit_code = if rep.is_cap_denied() { 6 } else { 1 };
                            err_obj = Some(JsonValue::object([
                                (
                                    "kind",
                                    JsonValue::String(
                                        if rep.is_cap_denied() { "cap_denied" } else { "thrown" }
                                            .into(),
                                    ),
                                ),
                                ("summary", JsonValue::String(rep.summary.clone())),
                                ("stack", JsonValue::String(rep.format_with_stack())),
                            ]));
                            break 'drive;
                        }
                        PromisePoll::Pending => {
                            if self.pending_calls.lock().unwrap().is_empty() {
                                ok = false;
                                exit_code = 1;
                                err_obj = Some(JsonValue::object([
                                    ("kind", JsonValue::String("pending".into())),
                                    (
                                        "message",
                                        JsonValue::String(
                                            "async turn promise remained pending with no active tool calls or timers"
                                                .into(),
                                        ),
                                    ),
                                ]));
                                break 'drive;
                            }
                            if self.interrupt.is_requested() {
                                ok = false;
                                exit_code = 4;
                                err_obj = Some(JsonValue::object([
                                    ("kind", JsonValue::String("stop".into())),
                                    ("reason", JsonValue::String("interrupted".into())),
                                    ("message", JsonValue::String("turn cancelled by host".into())),
                                ]));
                                break 'drive;
                            }
                            // Wait for next `tool_result` or `cancel` frame, strictly bounded by `turn_deadline`!
                            let next_msg = if let Some(dl) = turn_deadline {
                                let Some(rem) = dl.checked_duration_since(Instant::now()) else {
                                    ok = false;
                                    exit_code = 4;
                                    err_obj = Some(JsonValue::object([
                                        ("kind", JsonValue::String("stop".into())),
                                        ("reason", JsonValue::String("deadline_exceeded".into())),
                                        (
                                            "message",
                                            JsonValue::String(
                                                "wall-clock deadline exceeded while awaiting tool_result"
                                                    .into(),
                                            ),
                                        ),
                                    ]));
                                    break 'drive;
                                };
                                match rx.recv_timeout(rem) {
                                    Ok(m) => Ok(m),
                                    Err(mpsc::RecvTimeoutError::Timeout) => {
                                        ok = false;
                                        exit_code = 4;
                                        err_obj = Some(JsonValue::object([
                                            ("kind", JsonValue::String("stop".into())),
                                            ("reason", JsonValue::String("deadline_exceeded".into())),
                                            (
                                                "message",
                                                JsonValue::String(
                                                    "wall-clock deadline exceeded while awaiting tool_result"
                                                        .into(),
                                                ),
                                            ),
                                        ]));
                                        break 'drive;
                                    }
                                    Err(mpsc::RecvTimeoutError::Disconnected) => Err(()),
                                }
                            } else {
                                rx.recv().map_err(|_| ())
                            };
                            match next_msg {
                                Ok(IncomingMsg::Frame(msg)) => {
                                    let ty = msg.get("type").and_then(JsonValue::as_str).unwrap_or("");
                                    let frame_id = msg
                                        .get("id")
                                        .and_then(JsonValue::as_str)
                                        .unwrap_or("")
                                        .to_owned();
                                    if ty == "cancel" {
                                        let target = msg
                                            .get("runId")
                                            .or_else(|| msg.get("targetId"))
                                            .and_then(JsonValue::as_str)
                                            .unwrap_or("");
                                        let _ = send_frame(
                                            &self.stdout,
                                            &JsonValue::object([
                                                ("type", JsonValue::String("cancel_ok".into())),
                                                ("id", JsonValue::String(frame_id)),
                                            ]),
                                        );
                                        if target.is_empty() || target == run_id {
                                            let _ = self.cancelled_runs.lock().unwrap().take(run_id);
                                            ok = false;
                                            exit_code = 4;
                                            err_obj = Some(JsonValue::object([
                                                ("kind", JsonValue::String("stop".into())),
                                                ("reason", JsonValue::String("interrupted".into())),
                                                (
                                                    "message",
                                                    JsonValue::String(
                                                        "turn cancelled by host".into(),
                                                    ),
                                                ),
                                            ]));
                                            break 'drive;
                                        }
                                    } else if ty == "tool_result" {
                                        let call_id = msg
                                            .get("call_id")
                                            .and_then(JsonValue::as_u64)
                                            .unwrap_or(0);
                                        let call_ok = msg
                                            .get("ok")
                                            .and_then(JsonValue::as_bool)
                                            .unwrap_or(true);
                                        if let Some(hp) =
                                            self.pending_calls.lock().unwrap().remove(&call_id)
                                        {
                                            if call_ok {
                                                let jv = msg
                                                    .get("value")
                                                    .cloned()
                                                    .unwrap_or(JsonValue::Null);
                                                match json_to_js(&mut self.vm, &jv) {
                                                    Ok(val) => {
                                                        if let Err(e) =
                                                            self.vm.resolve_host_promise(&hp, val)
                                                        {
                                                            let (c, obj) = self.format_vm_err(&e);
                                                            ok = false;
                                                            exit_code = c;
                                                            err_obj = Some(obj);
                                                            break 'drive;
                                                        }
                                                    }
                                                    Err(e) => {
                                                        let _ = self.vm.unpin_host_root(hp.into_host_root());
                                                        ok = false;
                                                        exit_code = if self.vm.heap.is_poisoned()
                                                            || e.contains("out of memory")
                                                        {
                                                            5
                                                        } else {
                                                            2
                                                        };
                                                        err_obj = Some(JsonValue::object([
                                                            ("kind", JsonValue::String("tool_result".into())),
                                                            ("message", JsonValue::String(e)),
                                                        ]));
                                                        break 'drive;
                                                    }
                                                }
                                            } else {
                                                let err_msg = msg
                                                    .get("error")
                                                    .and_then(JsonValue::as_str)
                                                    .unwrap_or("tool call failed");
                                                let proto = self.vm.roots.intrinsics.error_proto;
                                                let js_err = self.vm.make_error_with_proto(
                                                    proto, "Error", err_msg,
                                                );
                                                if let Err(e) =
                                                    self.vm.reject_host_promise(&hp, js_err)
                                                {
                                                    let (c, obj) = self.format_vm_err(&e);
                                                    ok = false;
                                                    exit_code = c;
                                                    err_obj = Some(obj);
                                                    break 'drive;
                                                }
                                            }
                                        }
                                    } else {
                                        let _ = send_frame(
                                            &self.stdout,
                                            &JsonValue::object([
                                                ("type", JsonValue::String("error".into())),
                                                ("id", JsonValue::String(frame_id)),
                                                ("code", JsonValue::String("busy".into())),
                                                (
                                                    "message",
                                                    JsonValue::String(format!(
                                                        "worker is busy awaiting tool_result; cannot process '{ty}'"
                                                    )),
                                                ),
                                            ]),
                                        );
                                    }
                                }
                                Ok(IncomingMsg::ParseError(e)) => {
                                    ok = false;
                                    exit_code = 2;
                                    err_obj = Some(JsonValue::object([
                                        ("kind", JsonValue::String("protocol".into())),
                                        ("message", JsonValue::String(e)),
                                    ]));
                                    break 'drive;
                                }
                                Ok(IncomingMsg::Eof) | Err(()) => {
                                    ok = false;
                                    exit_code = 4;
                                    err_obj = Some(JsonValue::object([
                                        ("kind", JsonValue::String("eof".into())),
                                        ("message", JsonValue::String("stdin closed".into())),
                                    ]));
                                    break 'drive;
                                }
                            }
                        }
                    }
                }
                self.vm.unpin_host_root(root);
            }
            Err(e) => {
                let (c, obj) = self.format_vm_err(&e);
                ok = false;
                exit_code = c;
                err_obj = Some(obj);
            }
        }

        // Drain unhandled rejections at turn end (matching AgentSession & unpinning tracked promises).
        let (unhandled_vals, overflow) = self.vm.take_unhandled_rejections();
        if ok && (!unhandled_vals.is_empty() || overflow > 0) {
            let reports: Vec<ibex_vm::ThrownReport> = unhandled_vals
                .into_iter()
                .map(|v| self.vm.inspect_thrown(v))
                .collect();
            ok = false;
            exit_code = if reports.iter().any(|r| r.is_cap_denied()) {
                6
            } else {
                1
            };
            let first_summary = reports
                .first()
                .map(|r| r.format_with_stack())
                .unwrap_or_else(|| "unhandled promise rejection".to_owned());
            err_obj = Some(JsonValue::object([
                ("kind", JsonValue::String("unhandled_rejection".into())),
                ("summary", JsonValue::String(first_summary)),
                ("count", JsonValue::Number((reports.len() + overflow) as f64)),
            ]));
            result_json = None;
            result_summary = None;
        }

        // Unconditionally clean pending host promises and lingering virtual timers at turn end
        // so background timer callbacks can never leak across turns or block checkpoints.
        self.pending_calls.lock().unwrap().clear();
        self.vm.unpin_turn_roots(1);
        self.driver.clear_timers(&mut self.vm);
        let _ = self.cancelled_runs.lock().unwrap().take(run_id);
        *self.active_run_id.lock().unwrap() = String::new();
        self.interrupt.clear();
        let fuel_spent = self.vm.fuel_spent().saturating_sub(fuel0);
        self.task_budget.add_fuel(fuel_spent);
        self.build_run_result(
            run_id,
            ok,
            exit_code,
            result_json,
            result_summary,
            err_obj,
            fuel_spent,
        )
    }

    fn format_vm_err(&self, e: &VmError) -> (i32, JsonValue) {
        match e {
            VmError::Thrown(_) => {
                let rep = self.vm.inspect_pending_exception();
                let code = if rep.is_cap_denied() { 6 } else { 1 };
                (
                    code,
                    JsonValue::object([
                        (
                            "kind",
                            JsonValue::String(
                                if rep.is_cap_denied() { "cap_denied" } else { "thrown" }.into(),
                            ),
                        ),
                        ("summary", JsonValue::String(rep.summary.clone())),
                        ("stack", JsonValue::String(rep.format_with_stack())),
                    ]),
                )
            }
            VmError::BudgetExceeded => {
                if let Some(ctx) = self.vm.last_stop_context() {
                    let code = match ctx.reason {
                        StopReason::DeadlineExceeded | StopReason::Interrupted => 4,
                        _ => 3,
                    };
                    (
                        code,
                        JsonValue::object([
                            ("kind", JsonValue::String("stop".into())),
                            ("reason", JsonValue::String(ctx.reason.as_str().into())),
                            ("message", JsonValue::String(ctx.format_summary())),
                        ]),
                    )
                } else {
                    let (code, reason) = if self.vm.timed_out() {
                        (4, "deadline_exceeded")
                    } else if self.vm.interrupted_abort() {
                        (4, "interrupted")
                    } else {
                        (3, "out_of_fuel")
                    };
                    (
                        code,
                        JsonValue::object([
                            ("kind", JsonValue::String("stop".into())),
                            ("reason", JsonValue::String(reason.into())),
                            ("message", JsonValue::String(e.to_string())),
                        ]),
                    )
                }
            }
            VmError::OutOfMemory => (
                5,
                JsonValue::object([
                    ("kind", JsonValue::String("stop".into())),
                    ("reason", JsonValue::String("out_of_memory".into())),
                    ("message", JsonValue::String(e.to_string())),
                ]),
            ),
            other => (
                2,
                JsonValue::object([
                    ("kind", JsonValue::String("vm".into())),
                    ("message", JsonValue::String(other.to_string())),
                ]),
            ),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn build_run_result(
        &self,
        run_id: &str,
        ok: bool,
        exit_code: i32,
        result_json: Option<JsonValue>,
        result_summary: Option<String>,
        error: Option<JsonValue>,
        fuel_spent: u64,
    ) -> JsonValue {
        let (logs, truncated) = {
            let mut l = self.logs.lock().unwrap();
            let entries = l
                .entries
                .drain(..)
                .map(|(lvl, msg)| {
                    JsonValue::object([
                        ("level", JsonValue::String(level_str(lvl).into())),
                        ("message", JsonValue::String(msg)),
                    ])
                })
                .collect::<Vec<_>>();
            let tr = l.truncated;
            l.bytes = 0;
            l.truncated = false;
            (entries, tr)
        };
        let taint = self.tool_state.lock().unwrap().taint_mask;
        JsonValue::object([
            ("type", JsonValue::String("run_result".into())),
            ("id", JsonValue::String(run_id.to_owned())),
            ("ok", JsonValue::Bool(ok)),
            ("exitCode", JsonValue::Number(exit_code as f64)),
            ("result", result_json.unwrap_or(JsonValue::Null)),
            (
                "resultSummary",
                result_summary.map(JsonValue::String).unwrap_or(JsonValue::Null),
            ),
            ("error", error.unwrap_or(JsonValue::Null)),
            ("logs", JsonValue::Array(logs)),
            ("logsTruncated", JsonValue::Bool(truncated)),
            ("fuelSpent", JsonValue::Number(fuel_spent as f64)),
            // `taintMaskHex` is the canonical lossless 64-bit representation (JSON Number loses precision > 2^53).
            ("taintMask", JsonValue::Number((taint & ((1u64 << 53) - 1)) as f64)),
            ("taintMaskHex", JsonValue::String(format!("0x{taint:x}"))),
        ])
    }
}

fn main() {
    let (cfg, max_req_bytes, fuel_ceiling, timeout_ceiling) = match parse_worker_args() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ibex3-agent: {e}");
            std::process::exit(2);
        }
    };

    let interrupt = InterruptHandle::new();
    let active_run_id = Arc::new(Mutex::new(String::new()));
    let cancelled_runs = Arc::new(Mutex::new(CancelTracker::default()));
    let stdout = Arc::new(Mutex::new(io::stdout()));
    let mut worker = match WorkerState::new(
        cfg,
        fuel_ceiling,
        timeout_ceiling,
        ToolRegistry::new(),
        interrupt.clone(),
        Arc::clone(&active_run_id),
        Arc::clone(&cancelled_runs),
        Arc::clone(&stdout),
    ) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("ibex3-agent: failed to initialize worker: {e}");
            std::process::exit(1);
        }
    };

    // Dedicated stdin reader thread: bounded queue (backpressure against frame floods), enforces
    // max_request_bytes, and triggers immediate InterruptHandle::request_abort() on `cancel`!
    let (tx, rx) = mpsc::sync_channel::<IncomingMsg>(STDIN_QUEUE_BOUND);
    let reader_interrupt = interrupt.clone();
    let reader_active = Arc::clone(&active_run_id);
    let reader_cancelled = Arc::clone(&cancelled_runs);
    let reader_stdout = Arc::clone(&stdout);
    std::thread::spawn(move || {
        let stdin = io::stdin();
        let mut reader = BufReader::new(stdin.lock());
        let mut buf = Vec::new();
        loop {
            buf.clear();
            let mut total = 0usize;
            let mut oversized = false;
            loop {
                let avail = match reader.fill_buf() {
                    Ok([]) => {
                        if total == 0 {
                            let _ = tx.send(IncomingMsg::Eof);
                            return;
                        }
                        break;
                    }
                    Ok(slice) => slice,
                    Err(e) => {
                        let _ = tx.send(IncomingMsg::ParseError(format!("stdin read error: {e}")));
                        let _ = tx.send(IncomingMsg::Eof);
                        return;
                    }
                };
                if let Some(nl) = avail.iter().position(|&b| b == b'\n') {
                    let take = nl + 1;
                    total += take;
                    if total > max_req_bytes {
                        oversized = true;
                    } else {
                        buf.extend_from_slice(&avail[..nl]);
                    }
                    reader.consume(take);
                    break;
                } else {
                    let n = avail.len();
                    total += n;
                    if total > max_req_bytes {
                        oversized = true;
                    } else {
                        buf.extend_from_slice(avail);
                    }
                    reader.consume(n);
                }
            }
            if oversized {
                if tx
                    .send(IncomingMsg::ParseError(format!(
                        "NDJSON frame exceeds max_request_bytes ({max_req_bytes})"
                    )))
                    .is_err()
                {
                    return;
                }
                continue;
            }
            let line = match std::str::from_utf8(&buf) {
                Ok(s) => s.trim(),
                Err(_) => {
                    if tx
                        .send(IncomingMsg::ParseError("invalid UTF-8 in NDJSON frame".into()))
                        .is_err()
                    {
                        return;
                    }
                    continue;
                }
            };
            if line.is_empty() {
                continue;
            }
            match JsonValue::parse(line) {
                Ok(val) => {
                    if val.get("type").and_then(JsonValue::as_str) == Some("cancel") {
                        let target = val
                            .get("runId")
                            .or_else(|| val.get("targetId"))
                            .and_then(JsonValue::as_str)
                            .unwrap_or("")
                            .to_owned();
                        let active = reader_active.lock().unwrap().clone();
                        if target.is_empty() || target == active {
                            reader_interrupt.request_abort();
                        }
                        if !target.is_empty() {
                            reader_cancelled.lock().unwrap().record(target);
                        }
                        // Never block on a full queue for an out-of-band cancel frame!
                        match tx.try_send(IncomingMsg::Frame(val)) {
                            Ok(()) => continue,
                            Err(mpsc::TrySendError::Full(IncomingMsg::Frame(dropped))) => {
                                let fid = dropped
                                    .get("id")
                                    .and_then(JsonValue::as_str)
                                    .unwrap_or("")
                                    .to_owned();
                                let _ = send_frame(
                                    &reader_stdout,
                                    &JsonValue::object([
                                        ("type", JsonValue::String("cancel_ok".into())),
                                        ("id", JsonValue::String(fid)),
                                    ]),
                                );
                                continue;
                            }
                            Err(mpsc::TrySendError::Full(_)) => continue,
                            Err(mpsc::TrySendError::Disconnected(_)) => return,
                        }
                    }
                    if tx.send(IncomingMsg::Frame(val)).is_err() {
                        return;
                    }
                }
                Err(e) => {
                    if tx
                        .send(IncomingMsg::ParseError(format!("invalid JSON: {e}")))
                        .is_err()
                    {
                        return;
                    }
                }
            }
        }
    });

    while let Ok(msg) = rx.recv() {
        let write_res: io::Result<()> = match msg {
            IncomingMsg::Eof => break,
            IncomingMsg::ParseError(e) => send_frame(
                &stdout,
                &JsonValue::object([
                    ("type", JsonValue::String("error".into())),
                    ("message", JsonValue::String(e)),
                ]),
            ),
            IncomingMsg::Frame(frame) => {
                let id = frame
                    .get("id")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("")
                    .to_owned();
                let ty = frame
                    .get("type")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("");
                match ty {
                    "describe" => {
                        let desc = worker.vm.describe_realm();
                        let dts = worker.registry.emit_dts(&worker.vm);
                        let resp = JsonValue::object([
                            ("type", JsonValue::String("describe_ok".into())),
                            ("id", JsonValue::String(id)),
                            ("dts", JsonValue::String(dts)),
                            (
                                "globals",
                                JsonValue::Array(
                                    desc.globals.into_iter().map(JsonValue::String).collect(),
                                ),
                            ),
                            ("lockedDown", JsonValue::Bool(desc.locked_down)),
                        ]);
                        send_frame(&stdout, &resp)
                    }
                    "init_tools" => {
                        let tools_res = frame
                            .get("tools")
                            .and_then(JsonValue::as_array)
                            .ok_or_else(|| "init_tools requires a 'tools' JSON array".to_owned());
                        match tools_res.and_then(|arr| worker.init_tools_from_json(arr)) {
                            Ok(()) => {
                                let dts = worker.registry.emit_dts(&worker.vm);
                                send_frame(
                                    &stdout,
                                    &JsonValue::object([
                                        ("type", JsonValue::String("init_tools_ok".into())),
                                        ("id", JsonValue::String(id)),
                                        ("dts", JsonValue::String(dts)),
                                    ]),
                                )
                            }
                            Err(e) => send_frame(
                                &stdout,
                                &JsonValue::object([
                                    ("type", JsonValue::String("error".into())),
                                    ("id", JsonValue::String(id)),
                                    ("message", JsonValue::String(e)),
                                ]),
                            ),
                        }
                    }
                    "run" => {
                        let code = frame
                            .get("code")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("");
                        let filename = frame
                            .get("filename")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("turn.ts");
                        let fuel = frame.get("fuel").and_then(JsonValue::as_u64);
                        let timeout_ms = frame.get("timeoutMs").and_then(JsonValue::as_u64);
                        let result =
                            worker.run_turn(&id, code, filename, fuel, timeout_ms, &rx);
                        send_frame(&stdout, &result)
                    }
                    "checkpoint" => {
                        let label = frame
                            .get("label")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("checkpoint");
                        match worker.checkpoint(label) {
                            Ok(cid) => send_frame(
                                &stdout,
                                &JsonValue::object([
                                    ("type", JsonValue::String("checkpoint_ok".into())),
                                    ("id", JsonValue::String(id)),
                                    ("checkpointId", JsonValue::String(cid)),
                                ]),
                            ),
                            Err(e) => send_frame(
                                &stdout,
                                &JsonValue::object([
                                    ("type", JsonValue::String("error".into())),
                                    ("id", JsonValue::String(id)),
                                    ("message", JsonValue::String(e)),
                                ]),
                            ),
                        }
                    }
                    "drop_checkpoint" => {
                        let cid = frame
                            .get("checkpointId")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("");
                        match worker.drop_checkpoint(cid) {
                            Ok(()) => send_frame(
                                &stdout,
                                &JsonValue::object([
                                    ("type", JsonValue::String("drop_checkpoint_ok".into())),
                                    ("id", JsonValue::String(id)),
                                ]),
                            ),
                            Err(e) => send_frame(
                                &stdout,
                                &JsonValue::object([
                                    ("type", JsonValue::String("error".into())),
                                    ("id", JsonValue::String(id)),
                                    ("message", JsonValue::String(e)),
                                ]),
                            ),
                        }
                    }
                    "rollback" => {
                        let cid = frame
                            .get("checkpointId")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("");
                        match worker.rollback(cid) {
                            Ok(()) => send_frame(
                                &stdout,
                                &JsonValue::object([
                                    ("type", JsonValue::String("rollback_ok".into())),
                                    ("id", JsonValue::String(id)),
                                ]),
                            ),
                            Err(e) => send_frame(
                                &stdout,
                                &JsonValue::object([
                                    ("type", JsonValue::String("error".into())),
                                    ("id", JsonValue::String(id)),
                                    ("message", JsonValue::String(e)),
                                ]),
                            ),
                        }
                    }
                    "reset" => match worker.reset_realm() {
                        Ok(()) => send_frame(
                            &stdout,
                            &JsonValue::object([
                                ("type", JsonValue::String("reset_ok".into())),
                                ("id", JsonValue::String(id)),
                            ]),
                        ),
                        Err(e) => send_frame(
                            &stdout,
                            &JsonValue::object([
                                ("type", JsonValue::String("error".into())),
                                ("id", JsonValue::String(id)),
                                ("message", JsonValue::String(e)),
                            ]),
                        ),
                    },
                    "tool_result" => {
                        // Ignore stray/late tool_result frames after a turn has already completed.
                        Ok(())
                    }
                    "cancel" => {
                        // Already handled asynchronously in the stdin reader thread.
                        send_frame(
                            &stdout,
                            &JsonValue::object([
                                ("type", JsonValue::String("cancel_ok".into())),
                                ("id", JsonValue::String(id)),
                            ]),
                        )
                    }
                    other => send_frame(
                        &stdout,
                        &JsonValue::object([
                            ("type", JsonValue::String("error".into())),
                            ("id", JsonValue::String(id)),
                            (
                                "message",
                                JsonValue::String(format!("unknown NDJSON command '{other}'")),
                            ),
                        ]),
                    ),
                }
            }
        };
        if write_res.is_err() {
            break;
        }
    }
}
