//! Verification tool registry, stack-capturing callback builder, output-schema enforcement,
//! and turn report (`LLP 0018.000 §2.1`, `LLP 0018.004 §2.1`).
//!
//! @ref LLP 0018.000#21-library-level-async-host-promise-scheduling--recording-cratesibex-agent — PendingAsync & per-call stack capture
//! @ref LLP 0018.004#21-runtime-toolmetaoutput_schema-validation-cratesibex-agentsrctoolsrs — runtime ToolMeta.output_schema enforcement

use crate::verify_driver::{PendingPromiseMeta, with_active_driver};
use crate::verify_replay::{PseudonymRedactor, ReplayEvent, ReplayToolSpec};
use ibex_agent::{
    AgentLogEntry, EffectClass, EffectMode, JsonValue, ReplayValue, StagedEffect, TaskBudget,
    ToolMeta, js_to_json, json_to_js, validate_json_schema,
};
use ibex_compile::CompileError;
use ibex_seam::direct::{new_plain_object, set_plain_prop};
use ibex_value::Value;
use ibex_vm::inspect_hooks::ResolvedFrame;
use ibex_vm::{CapCallback, CapSlot, StopContext, ThrownReport, Vm, VmError};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

/// Structured failure cause for a verification trial turn.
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

/// Per-trial execution summary returned inside `TurnRecord`.
#[derive(Clone, Debug)]
pub struct VerifyTurnReport {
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
}

/// Callback invoked once a late-completing external promise is registered on [`crate::TurnDriver`].
pub type OnAsyncRegistered = Box<dyn FnOnce(u64) -> Result<(), String> + Send>;

/// Deferred asynchronous tool completion owned and settled by [`crate::TurnDriver`].
pub enum PendingAsyncSpec {
    /// Completes deterministically in-process at `now_ms + delay_ms` (for `HostModel` & DST).
    Local {
        delay_ms: i64,
        outcome: Result<ReplayValue, String>,
    },
    /// Late-completing external promise (settled later via `TurnDriver::complete_promise*`, e.g.
    /// from the `ibex3-agent` worker RPC loop or offline replay timeline).
    External {
        external_id: Option<u64>,
        on_registered: Option<OnAsyncRegistered>,
    },
}

/// Result returned by a Rust tool handler.
pub enum ToolOutcome {
    /// Immediate synchronous return value.
    Sync(JsonValue),
    /// Lossless raw JS [`Value`] returned directly (used by deterministic `ReplayBundle` playback).
    RawJs(Value),
    /// Deferred asynchronous completion registered on the active [`crate::TurnDriver`].
    PendingAsync(PendingAsyncSpec),
}

/// Error returned by a Rust tool handler.
#[derive(Clone, Debug)]
pub enum ToolError {
    InvalidArgs(String),
    Denied { reason: String, message: String },
    Failed(String),
    /// Pre-formatted plain `Error` message (used by offline replay without re-prefixing).
    RawError(String),
    /// Pre-formatted `TypeError` message (used by offline replay without re-prefixing).
    RawTypeError(String),
}

/// Encode a synchronous tool error for `ReplayEvent::SyncCapReturn { ok: false, value }` while
/// preserving error class (`Error`, `TypeError`, or branded `CAP_DENIED`) across offline replay.
pub fn encode_replay_tool_error(
    kind: &str,
    message: String,
    reason: Option<&str>,
) -> ReplayValue {
    match kind {
        "type" => ReplayValue::Object(vec![
            ("__ibex_err".into(), ReplayValue::String("type".into())),
            ("message".into(), ReplayValue::String(message)),
        ]),
        "cap_denied" => ReplayValue::Object(vec![
            ("__ibex_err".into(), ReplayValue::String("cap_denied".into())),
            (
                "reason".into(),
                ReplayValue::String(reason.unwrap_or("denied").to_owned()),
            ),
            ("message".into(), ReplayValue::String(message)),
        ]),
        _ => ReplayValue::String(message),
    }
}

/// Decode a recorded `SyncCapReturn { ok: false, value }` back into a [`ToolError`] without
/// double-prefixing `tools.<name>: `.
pub fn decode_replay_tool_error(rv: ReplayValue) -> ToolError {
    if let ReplayValue::Object(ref entries) = rv {
        let mut kind = None;
        let mut message = None;
        let mut reason = None;
        for (k, v) in entries {
            if let ReplayValue::String(s) = v {
                match k.as_str() {
                    "__ibex_err" => kind = Some(s.as_str()),
                    "message" => message = Some(s.clone()),
                    "reason" => reason = Some(s.clone()),
                    _ => {}
                }
            }
        }
        if let (Some(k), Some(msg)) = (kind, message) {
            return match k {
                "type" => ToolError::RawTypeError(msg),
                "cap_denied" => ToolError::Denied {
                    reason: reason.unwrap_or_else(|| "denied".into()),
                    message: msg,
                },
                _ => ToolError::RawError(msg),
            };
        }
    }
    match rv {
        ReplayValue::String(s) => ToolError::RawError(s),
        other => ToolError::RawError(format!("{other:?}")),
    }
}

/// Rust callback implementing one agent tool.
pub type ToolHandler =
    Arc<dyn Fn(&mut Vm, JsonValue) -> Result<ToolOutcome, ToolError> + Send + Sync>;

#[derive(Clone, Debug)]
pub struct ToolCallRecord {
    pub seq: u64,
    pub tool: String,
    pub args: JsonValue,
    pub ok: bool,
    pub staged: bool,
    pub effect: EffectClass,
    /// Optional JS call stack captured at the invocation site when `capture_call_stacks` is enabled.
    pub stack: Vec<ResolvedFrame>,
    /// Optional recorded return/error value when captured by verification tooling.
    pub response: Option<ReplayValue>,
}

pub type RedactorFn = Arc<dyn Fn(&str) -> String + Send + Sync>;

/// Shared mutable policy/trace state referenced by bound tool capability closures.
pub struct ToolRuntimeState {
    pub taint_mask: u64,
    pub effect_mode: EffectMode,
    pub next_seq: u64,
    pub call_records: Vec<ToolCallRecord>,
    pub staged_effects: Vec<StagedEffect>,
    pub task_budget: Arc<TaskBudget>,
    pub replay_sink: Option<Arc<Mutex<Vec<ReplayEvent>>>>,
    pub record_tainted_outputs: bool,
    pub secret_redactor: Option<RedactorFn>,
    pub pseudonym_redactor: Option<PseudonymRedactor>,
    pub capture_call_stacks: bool,
    pub validate_outputs: bool,
    pub lossy_redaction: Arc<AtomicBool>,
    pub pseudonym_applied: Arc<AtomicBool>,
}

impl ToolRuntimeState {
    pub fn new(task_budget: Arc<TaskBudget>) -> Self {
        Self {
            taint_mask: 0,
            effect_mode: EffectMode::Allow,
            next_seq: 1,
            call_records: Vec::new(),
            staged_effects: Vec::new(),
            task_budget,
            replay_sink: None,
            record_tainted_outputs: false,
            secret_redactor: None,
            pseudonym_redactor: None,
            capture_call_stacks: false,
            validate_outputs: false,
            lossy_redaction: Arc::new(AtomicBool::new(false)),
            pseudonym_applied: Arc::new(AtomicBool::new(false)),
        }
    }

    pub fn begin_turn(&mut self, effect_mode: EffectMode, preserve_taint: bool) {
        if !preserve_taint {
            self.taint_mask = 0;
        }
        self.effect_mode = effect_mode;
        self.next_seq = 1;
        self.call_records.clear();
        self.staged_effects.clear();
        self.lossy_redaction.store(false, Ordering::Relaxed);
        self.pseudonym_applied.store(false, Ordering::Relaxed);
    }
}

#[derive(Clone)]
pub(crate) struct RegisteredTool {
    pub meta: ToolMeta,
    pub handler: ToolHandler,
}

/// Registry of typed JSON Schema tools backed by `CapTable` and generating live `.d.ts`.
#[derive(Clone, Default)]
pub struct ToolRegistry {
    tools: Vec<RegisteredTool>,
}

impl ToolRegistry {
    pub fn new() -> Self {
        Self { tools: Vec::new() }
    }

    pub fn register(&mut self, meta: ToolMeta, handler: ToolHandler) -> Result<(), String> {
        let mut chars = meta.name.chars();
        let valid_first = chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$');
        if !valid_first || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$') {
            return Err(format!("invalid tool identifier '{}'", meta.name));
        }
        if let Some(existing) = self.tools.iter_mut().find(|t| t.meta.name == meta.name) {
            existing.meta = meta;
            existing.handler = handler;
        } else {
            self.tools.push(RegisteredTool { meta, handler });
        }
        Ok(())
    }

    pub fn is_empty(&self) -> bool {
        self.tools.is_empty()
    }

    pub fn metas(&self) -> Vec<ToolMeta> {
        self.tools.iter().map(|t| t.meta.clone()).collect()
    }

    pub fn entries(&self) -> Vec<(ToolMeta, ToolHandler)> {
        self.tools
            .iter()
            .map(|t| (t.meta.clone(), Arc::clone(&t.handler)))
            .collect()
    }

    pub fn tool_specs(&self) -> Vec<ReplayToolSpec> {
        self.tools
            .iter()
            .map(|t| ReplayToolSpec {
                name: t.meta.name.clone(),
                effect: t.meta.effect,
                taints: t.meta.taints,
                forbids_taint: t.meta.forbids_taint,
                is_async: t.meta.is_async,
                expects_object_arg: t
                    .meta
                    .input_schema
                    .get("type")
                    .and_then(JsonValue::as_str)
                    == Some("object"),
            })
            .collect()
    }

    /// Build a `CapCallback` for a single registered tool bound to `runtime_state`.
    pub(crate) fn make_callback(
        tool: &RegisteredTool,
        state: Arc<Mutex<ToolRuntimeState>>,
    ) -> CapCallback {
        Self::build_callback(tool.meta.clone(), Arc::clone(&tool.handler), state)
    }

    /// Public helper allowing verification wrappers (e.g. `exact:*` `CapabilityResolver`) to
    /// build an identical policy/recording/stack-capturing `CapCallback` for any `(ToolMeta, ToolHandler)`.
    pub fn build_callback(
        meta: ToolMeta,
        handler: ToolHandler,
        state: Arc<Mutex<ToolRuntimeState>>,
    ) -> CapCallback {
        Box::new(move |vm: &mut Vm, _slot: CapSlot, args: &[Value]| {
            let raw_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let json_arg = if raw_arg.is_undefined() {
                if meta.input_schema.get("type").and_then(JsonValue::as_str) == Some("object") {
                    JsonValue::Object(Default::default())
                } else {
                    JsonValue::Null
                }
            } else {
                js_to_json(vm, raw_arg)
                    .map_err(|e| vm.make_type_error(&format!("tools.{}: invalid argument: {e}", meta.name)))?
            };

            if let Err(msg) = validate_json_schema(&meta.input_schema, &json_arg) {
                return Err(vm.make_type_error(&format!(
                    "tools.{}: argument schema violation: {msg}",
                    meta.name
                )));
            }

            let capture_stack = state.lock().unwrap().capture_call_stacks;
            let call_stack: Vec<ResolvedFrame> = if capture_stack {
                let mut raw = Vec::new();
                vm.capture_raw_stack(&mut raw);
                raw.into_iter().map(|r| vm.resolve_frame(r)).collect()
            } else {
                Vec::new()
            };

            let (
                seq,
                effect_mode,
                current_taint,
                replay_sink,
                record_tainted_outputs,
                secret_redactor,
                pseudonym_redactor,
                validate_outputs,
                lossy_flag,
                pseudonym_flag,
            ) = {
                let mut st = state.lock().unwrap();
                // 1. Check taint policy BEFORE touching external handlers or budgets!
                if meta.forbids_taint != 0 && (st.taint_mask & meta.forbids_taint) != 0 {
                    let blocked_bits = st.taint_mask & meta.forbids_taint;
                    let msg = format!(
                        "tools.{} blocked by taint policy (active=0x{:x}, forbidden=0x{:x})",
                        meta.name, blocked_bits, meta.forbids_taint
                    );
                    return Err(vm.make_cap_denied_error("taint_denied", &meta.name, &msg));
                }
                // 2. Check rollback / dry-run effect policy!
                match st.effect_mode {
                    EffectMode::Forbid if meta.effect == EffectClass::Effect => {
                        let msg = format!(
                            "tools.{} has effect='effect' and cannot run inside eval_with_heap_rollback",
                            meta.name
                        );
                        return Err(vm.make_cap_denied_error(
                            "rollback_forbids_effect",
                            &meta.name,
                            &msg,
                        ));
                    }
                    EffectMode::StageDryRun
                        if matches!(meta.effect, EffectClass::Effect | EffectClass::Idempotent) =>
                    {
                        if let Err(msg) = st
                            .task_budget
                            .try_consume_tool_call(&meta.name, meta.max_calls_per_task)
                        {
                            return Err(vm.make_cap_denied_error(
                                "budget_exceeded",
                                &meta.name,
                                &msg,
                            ));
                        }
                        if vm.charge_runtime_fuel(1).is_err() {
                            return Err(Value::UNDEFINED);
                        }
                        let seq = st.next_seq;
                        st.next_seq += 1;
                        st.taint_mask |= meta.taints;
                        st.staged_effects.push(StagedEffect {
                            seq,
                            tool: meta.name.clone(),
                            args: json_arg.clone(),
                            requested_args_sha256: ibex_agent::canonical_args_sha256(&json_arg, &[]),
                        });
                        st.call_records.push(ToolCallRecord {
                            seq,
                            tool: meta.name.clone(),
                            args: json_arg.clone(),
                            ok: true,
                            staged: true,
                            effect: meta.effect,
                            stack: call_stack,
                            response: None,
                        });
                        let staged_val = JsonValue::object([
                            ("staged", JsonValue::Bool(true)),
                            ("tool", JsonValue::String(meta.name.clone())),
                            ("args", json_arg),
                        ]);
                        drop(st);
                        let js_staged =
                            json_to_js(vm, &staged_val).map_err(|e| vm.make_type_error(&e))?;
                        if meta.is_async {
                            let mut scope = vm.root_scope();
                            let h_val = scope.root(js_staged);
                            let p_ptr = ibex_vm::promise::alloc_promise(scope.vm())
                                .map_err(|_| Value::UNDEFINED)?;
                            let h_p = scope.root(Value::from_object(p_ptr));
                            let live_p = scope.get_ptr(h_p);
                            let live_v = scope.get(h_val);
                            ibex_vm::promise::resolve_promise(scope.vm(), live_p, live_v)
                                .map_err(|_| Value::UNDEFINED)?;
                            return Ok(scope.get(h_p));
                        }
                        return Ok(js_staged);
                    }
                    _ => {}
                }
                // 3. Enforce task-wide call quota (survives heap rollback!).
                if let Err(msg) = st
                    .task_budget
                    .try_consume_tool_call(&meta.name, meta.max_calls_per_task)
                {
                    return Err(vm.make_cap_denied_error("budget_exceeded", &meta.name, &msg));
                }
                let seq = st.next_seq;
                st.next_seq += 1;
                // Latch taint BEFORE invoking the handler so re-entrant JS callbacks inside a
                // tool handler can never observe an untainted mask!
                st.taint_mask |= meta.taints;
                (
                    seq,
                    st.effect_mode,
                    st.taint_mask,
                    st.replay_sink.clone(),
                    st.record_tainted_outputs,
                    st.secret_redactor.clone(),
                    st.pseudonym_redactor.clone(),
                    st.validate_outputs,
                    Arc::clone(&st.lossy_redaction),
                    Arc::clone(&st.pseudonym_applied),
                )
            };
            let _ = (effect_mode, current_taint);

            // Charge deterministic fuel unit BEFORE recording CapInvoke so an OutOfFuel stop
            // here never leaves an orphan CapInvoke in the replay stream.
            if vm.charge_runtime_fuel(1).is_err() {
                return Err(Value::UNDEFINED);
            }

            if let Some(ref sink) = replay_sink {
                let raw_args = ReplayValue::from_json(&json_arg);
                let rec_args = if let Some(ref ps) = pseudonym_redactor {
                    let (t, ch) = ps.transform_replay_value(&raw_args);
                    if ch {
                        pseudonym_flag.store(true, Ordering::Relaxed);
                    }
                    t
                } else if let Some(ref red) = secret_redactor {
                    let t = raw_args.redact_strings(red.as_ref());
                    if t != raw_args {
                        lossy_flag.store(true, Ordering::Relaxed);
                    }
                    t
                } else {
                    raw_args
                };
                sink.lock().unwrap().push(ReplayEvent::CapInvoke {
                    seq,
                    tool: meta.name.clone(),
                    args: rec_args,
                });
            }

            let redact_rv = |rv: &ReplayValue| -> ReplayValue {
                if meta.taints != 0 && !record_tainted_outputs {
                    if let Some(ref ps) = pseudonym_redactor {
                        let (t, p, l) = ps.transform_replay_value_tainted(rv);
                        if p {
                            pseudonym_flag.store(true, Ordering::Relaxed);
                        }
                        if l {
                            lossy_flag.store(true, Ordering::Relaxed);
                        }
                        t
                    } else {
                        lossy_flag.store(true, Ordering::Relaxed);
                        ReplayValue::String("[REDACTED:TAINTED]".into())
                    }
                } else if let Some(ref ps) = pseudonym_redactor {
                    let (t, ch) = ps.transform_replay_value(rv);
                    if ch {
                        pseudonym_flag.store(true, Ordering::Relaxed);
                    }
                    t
                } else if let Some(ref red) = secret_redactor {
                    let t = rv.redact_strings(red.as_ref());
                    if &t != rv {
                        lossy_flag.store(true, Ordering::Relaxed);
                    }
                    t
                } else {
                    rv.clone()
                }
            };
            let redact_str = |s: &str| -> String {
                if meta.taints != 0 && !record_tainted_outputs {
                    if let Some(ref ps) = pseudonym_redactor {
                        let (t, p, l) = ps.transform_str_tainted(s);
                        if p {
                            pseudonym_flag.store(true, Ordering::Relaxed);
                        }
                        if l {
                            lossy_flag.store(true, Ordering::Relaxed);
                        }
                        t
                    } else {
                        lossy_flag.store(true, Ordering::Relaxed);
                        "[REDACTED:TAINTED]".to_owned()
                    }
                } else if let Some(ref ps) = pseudonym_redactor {
                    let (t, ch) = ps.transform_str(s);
                    if ch {
                        pseudonym_flag.store(true, Ordering::Relaxed);
                    }
                    t
                } else if let Some(ref red) = secret_redactor {
                    let t = red(s);
                    if t != s {
                        lossy_flag.store(true, Ordering::Relaxed);
                    }
                    t
                } else {
                    s.to_owned()
                }
            };

            let res = (handler)(vm, json_arg.clone());
            match res {
                Ok(ToolOutcome::Sync(out_json)) => {
                    if validate_outputs
                        && let Some(ref schema) = meta.output_schema
                        && let Err(msg) = validate_json_schema(schema, &out_json)
                    {
                        let full = format!("BOUNDARY_TOOL_OUTPUT_DRIFT: tools.{}: {msg}", meta.name);
                        {
                            let mut st = state.lock().unwrap();
                            st.call_records.push(ToolCallRecord {
                                seq,
                                tool: meta.name.clone(),
                                args: json_arg,
                                ok: false,
                                staged: false,
                                effect: meta.effect,
                                stack: call_stack,
                                response: Some(ReplayValue::String(full.clone())),
                            });
                        }
                        if let Some(ref sink) = replay_sink {
                            let rec_err = redact_str(&full);
                            sink.lock().unwrap().push(ReplayEvent::SyncCapReturn {
                                seq,
                                ok: false,
                                value: encode_replay_tool_error("type", rec_err, None),
                            });
                        }
                        return Err(vm.make_type_error(&full));
                    }
                    let rv = ReplayValue::from_json(&out_json);
                    {
                        let mut st = state.lock().unwrap();
                        st.taint_mask |= meta.taints;
                        st.call_records.push(ToolCallRecord {
                            seq,
                            tool: meta.name.clone(),
                            args: json_arg,
                            ok: true,
                            staged: false,
                            effect: meta.effect,
                            stack: call_stack,
                            response: Some(rv.clone()),
                        });
                    }
                    if let Some(ref sink) = replay_sink {
                        let rec_val = redact_rv(&rv);
                        sink.lock().unwrap().push(ReplayEvent::SyncCapReturn {
                            seq,
                            ok: true,
                            value: rec_val,
                        });
                    }
                    json_to_js(vm, &out_json).map_err(|e| vm.make_type_error(&e))
                }
                Ok(ToolOutcome::RawJs(raw_val)) => {
                    let resp = ReplayValue::from_js(vm, raw_val).ok();
                    if let Some(ref sink) = replay_sink {
                        let rec_val = match resp {
                            Some(ref rv) => redact_rv(rv),
                            None => {
                                lossy_flag.store(true, Ordering::Relaxed);
                                ReplayValue::Undefined
                            }
                        };
                        sink.lock().unwrap().push(ReplayEvent::SyncCapReturn {
                            seq,
                            ok: true,
                            value: rec_val,
                        });
                    }
                    {
                        let mut st = state.lock().unwrap();
                        st.taint_mask |= meta.taints;
                        st.call_records.push(ToolCallRecord {
                            seq,
                            tool: meta.name.clone(),
                            args: json_arg,
                            ok: true,
                            staged: false,
                            effect: meta.effect,
                            stack: call_stack,
                            response: resp,
                        });
                    }
                    Ok(raw_val)
                }
                Ok(ToolOutcome::PendingAsync(spec)) => {
                    let (delay_ms, outcome, external_id, on_registered) = match spec {
                        PendingAsyncSpec::Local { delay_ms, outcome } => {
                            (Some(delay_ms), Some(outcome), None, None)
                        }
                        PendingAsyncSpec::External {
                            external_id,
                            on_registered,
                        } => (None, None, external_id, on_registered),
                    };
                    let pmeta = PendingPromiseMeta {
                        external_id,
                        taints: meta.taints,
                        record_tainted_outputs,
                        secret_redactor: secret_redactor.clone(),
                        pseudonym_redactor: pseudonym_redactor.clone(),
                        output_schema: meta.output_schema.clone(),
                        validate_outputs,
                        lossy_flag: Some(Arc::clone(&lossy_flag)),
                        pseudonym_flag: Some(Arc::clone(&pseudonym_flag)),
                    };
                    let reg_res = with_active_driver(vm, |vm, driver| {
                        if driver.pending_promise_count() >= crate::verify_driver::MAX_PENDING_HOST_PROMISES
                        {
                            return Err((
                                true,
                                format!(
                                    "maximum concurrent pending host promises exceeded ({})",
                                    crate::verify_driver::MAX_PENDING_HOST_PROMISES
                                ),
                            ));
                        }
                        let (js_promise, host_promise) = vm
                            .create_host_promise(1)
                            .map_err(|_| (false, "out of memory".to_owned()))?;
                        if let Err(msg) = driver.register_pending_promise(
                            seq,
                            meta.name.clone(),
                            host_promise,
                            delay_ms,
                            outcome,
                            pmeta,
                        ) {
                            return Err((true, msg));
                        }
                        Ok(js_promise)
                    });
                    match reg_res {
                        Some(Ok(js_promise)) => {
                            if let Some(cb) = on_registered
                                && let Err(e) = cb(seq)
                            {
                                let _ = with_active_driver(vm, |vm, driver| {
                                    driver.cancel_pending_promise(vm, seq);
                                });
                                {
                                    let mut st = state.lock().unwrap();
                                    st.call_records.push(ToolCallRecord {
                                        seq,
                                        tool: meta.name.clone(),
                                        args: json_arg,
                                        ok: false,
                                        staged: false,
                                        effect: meta.effect,
                                        stack: call_stack,
                                        response: Some(ReplayValue::String(e.clone())),
                                    });
                                }
                                if let Some(ref sink) = replay_sink {
                                    let rec_err = redact_str(&e);
                                    sink.lock().unwrap().push(ReplayEvent::SyncCapReturn {
                                        seq,
                                        ok: false,
                                        value: encode_replay_tool_error("error", rec_err, None),
                                    });
                                }
                                let proto = vm.roots.intrinsics.error_proto;
                                return Err(vm.make_error_with_proto(proto, "Error", &e));
                            }
                            let mut st = state.lock().unwrap();
                            st.taint_mask |= meta.taints;
                            st.call_records.push(ToolCallRecord {
                                seq,
                                tool: meta.name.clone(),
                                args: json_arg,
                                ok: true,
                                staged: false,
                                effect: meta.effect,
                                stack: call_stack,
                                response: None,
                            });
                            Ok(js_promise)
                        }
                        Some(Err((true, msg))) => Err(vm.make_cap_denied_error(
                            "too_many_pending_calls",
                            &meta.name,
                            &msg,
                        )),
                        Some(Err((false, _))) => Err(Value::UNDEFINED),
                        None => Err(vm.make_type_error(
                            "async tool called without an active TurnDriver scope",
                        )),
                    }
                }
                Err(err) => {
                    let (err_kind, err_reason, err_msg, js_err) = match err {
                        ToolError::InvalidArgs(m) => {
                            let full = format!("tools.{}: {m}", meta.name);
                            ("type", None, full.clone(), vm.make_type_error(&full))
                        }
                        ToolError::Denied { reason, message } => {
                            let js = vm.make_cap_denied_error(&reason, &meta.name, &message);
                            ("cap_denied", Some(reason), message, js)
                        }
                        ToolError::Failed(m) => {
                            let full = format!("tools.{}: {m}", meta.name);
                            let proto = vm.roots.intrinsics.error_proto;
                            (
                                "error",
                                None,
                                full.clone(),
                                vm.make_error_with_proto(proto, "Error", &full),
                            )
                        }
                        ToolError::RawError(full) => {
                            let proto = vm.roots.intrinsics.error_proto;
                            (
                                "error",
                                None,
                                full.clone(),
                                vm.make_error_with_proto(proto, "Error", &full),
                            )
                        }
                        ToolError::RawTypeError(full) => {
                            ("type", None, full.clone(), vm.make_type_error(&full))
                        }
                    };
                    {
                        let mut st = state.lock().unwrap();
                        // Apply taint even on error so sensitive error payloads cannot bypass forbids_taint!
                        st.taint_mask |= meta.taints;
                        st.call_records.push(ToolCallRecord {
                            seq,
                            tool: meta.name.clone(),
                            args: json_arg,
                            ok: false,
                            staged: false,
                            effect: meta.effect,
                            stack: call_stack,
                            response: Some(ReplayValue::String(err_msg.clone())),
                        });
                    }
                    if let Some(ref sink) = replay_sink {
                        let rec_err = redact_str(&err_msg);
                        sink.lock().unwrap().push(ReplayEvent::SyncCapReturn {
                            seq,
                            ok: false,
                            value: encode_replay_tool_error(
                                err_kind,
                                rec_err,
                                err_reason.as_deref(),
                            ),
                        });
                    }
                    Err(js_err)
                }
            }
        })
    }

    /// Install all registered tools onto a frozen `globalThis.tools` namespace object using
    /// rebindable `CapSlot`s, returning `(tool_name, CapSlot)` pairs for checkpoint rebinding.
    pub fn install_into_vm(
        &self,
        vm: &mut Vm,
        state: Arc<Mutex<ToolRuntimeState>>,
    ) -> Result<Vec<(String, CapSlot)>, VmError> {
        let tools_obj = new_plain_object(vm, self.tools.len().min(64) as u16)
            .map_err(|_| VmError::OutOfMemory)?;
        let r_tools = vm.push_root(tools_obj);
        let mut slots = Vec::with_capacity(self.tools.len());
        for tool in &self.tools {
            let cb = Self::make_callback(tool, Arc::clone(&state));
            let (fn_val, slot) = match vm.mint_rebindable_cap(&tool.meta.name, cb) {
                Ok(pair) => pair,
                Err(e) => {
                    vm.pop_roots(r_tools);
                    return Err(e);
                }
            };
            let live_obj = vm.root_at(r_tools);
            if set_plain_prop(vm, live_obj, &tool.meta.name, fn_val).is_err() {
                vm.pop_roots(r_tools);
                return Err(VmError::OutOfMemory);
            }
            slots.push((tool.meta.name.clone(), slot));
        }
        let live_obj = vm.root_at(r_tools);
        if let Some(ptr) = live_obj.as_ptr() {
            ibex_vm::object::freeze_intrinsic(vm, ptr);
        }
        let live_obj = vm.root_at(r_tools);
        let set_res = vm.set_global("tools", live_obj);
        vm.pop_roots(r_tools);
        set_res?;
        Ok(slots)
    }

    /// Build fresh `(CapSlot, CapCallback)` rebinding pairs for checkpoint/template restore.
    pub fn rebind_callbacks(
        &self,
        slots: &[(String, CapSlot)],
        state: Arc<Mutex<ToolRuntimeState>>,
    ) -> Result<Vec<(CapSlot, CapCallback)>, String> {
        let mut bindings = Vec::with_capacity(slots.len());
        for (name, slot) in slots {
            let tool = self
                .tools
                .iter()
                .find(|t| &t.meta.name == name)
                .ok_or_else(|| format!("cannot rebind unknown tool '{name}'"))?;
            bindings.push((*slot, Self::make_callback(tool, Arc::clone(&state))));
        }
        Ok(bindings)
    }
}
