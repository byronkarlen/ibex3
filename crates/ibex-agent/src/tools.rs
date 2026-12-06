//! JSON Schema tool registry, live `.d.ts` generator, taint-tracked capability enforcement,
//! rollback-resistant [`TaskBudget`], and dry-run [`EffectClass`] staging (`LLP 0014.002`).
//!
//! Backed directly by `ibex-vm`'s existing generational `CapTable` (`mint_rebindable_cap`),
//! throwing frozen `LLP 0013` `CAP_DENIED` errors on taint, budget, or effect-policy violations.
//!
//! @ref LLP 0014.002#22-toolregistry-standard-json-schema-effect-classes-taint-latch--task-budgets — ToolRegistry, taint policies, TaskBudget & .d.ts emission
//! @ref LLP 0014.003#21-quiescent-checkpoints-honest-heap-rollback--dry-run-plan — TaskBudget & dry-run staging

use crate::json::{JsonValue, js_to_json, json_to_js, schema_to_ts, validate_json_schema};
use crate::replay::{ReplayEvent, ReplayValue};
use ibex_seam::direct::{new_plain_object, set_plain_prop};
use ibex_value::Value;
use ibex_vm::{CapCallback, CapSlot, Vm, VmError};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

/// Side-effect classification governing rollback and dry-run `plan()` behavior.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum EffectClass {
    /// Deterministic pure computation (safe to roll back and retry freely).
    Pure,
    /// External read without mutation (e.g., reading a file or querying a DB).
    #[default]
    Read,
    /// External write safe to retry idempotently.
    Idempotent,
    /// Non-idempotent external mutation (e.g., sending email, charging card, writing files).
    /// Refused under `eval_with_heap_rollback` and staged without execution under `plan()`.
    Effect,
}

impl EffectClass {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Pure => "pure",
            Self::Read => "read",
            Self::Idempotent => "idempotent",
            Self::Effect => "effect",
        }
    }

    pub fn from_str_opt(s: &str) -> Option<Self> {
        match s {
            "pure" => Some(Self::Pure),
            "read" => Some(Self::Read),
            "idempotent" => Some(Self::Idempotent),
            "effect" => Some(Self::Effect),
            _ => None,
        }
    }
}

/// JSON Schema + policy metadata for one host tool exposed under `globalThis.tools.<name>`.
#[derive(Clone, Debug)]
pub struct ToolMeta {
    pub name: String,
    pub description: String,
    pub input_schema: JsonValue,
    pub output_schema: Option<JsonValue>,
    pub effect: EffectClass,
    /// Bitmask ORed into the turn/session `taint_mask` whenever this tool returns data.
    pub taints: u64,
    /// Bitmask of taint bits that MUST be zero before calling this tool (else frozen `CAP_DENIED`).
    pub forbids_taint: u64,
    /// Optional hard cap on calls across the entire task (survives heap rollbacks!).
    pub max_calls_per_task: Option<u32>,
    /// Whether the tool returns a `Promise` (affects generated `.d.ts` return type).
    pub is_async: bool,
}

impl ToolMeta {
    pub fn new(name: impl Into<String>, description: impl Into<String>, input_schema: JsonValue) -> Self {
        Self {
            name: name.into(),
            description: description.into(),
            input_schema,
            output_schema: None,
            effect: EffectClass::Read,
            taints: 0,
            forbids_taint: 0,
            max_calls_per_task: None,
            is_async: false,
        }
    }
}

/// Result returned by a Rust tool handler.
pub enum ToolOutcome {
    /// Immediate synchronous return value.
    Sync(JsonValue),
    /// Lossless raw JS [`Value`] returned directly (used by deterministic `ReplayBundle` playback).
    RawJs(Value),
    /// Asynchronous JS `Promise` value (typically created via `vm.create_host_promise(...)`)
    /// that the host settles concurrently while guest code continues.
    Async(Value),
}

/// Error returned by a Rust tool handler.
#[derive(Clone, Debug)]
pub enum ToolError {
    InvalidArgs(String),
    Denied { reason: String, message: String },
    Failed(String),
}

/// Rust callback implementing one agent tool.
pub type ToolHandler =
    Arc<dyn Fn(&mut Vm, JsonValue) -> Result<ToolOutcome, ToolError> + Send + Sync>;

/// Task-wide budget that intentionally lives OUTSIDE the JS heap and `Checkpoint` so
/// speculative rollbacks can never refund spent fuel or tool-call quotas (`LLP 0014.003 §2.3`).
#[derive(Debug)]
pub struct TaskBudget {
    pub max_total_fuel: u64,
    pub total_fuel_used: AtomicU64,
    pub max_total_tool_calls: u32,
    tool_calls: Mutex<HashMap<String, u32>>,
    total_tool_calls: AtomicU64,
}

impl Default for TaskBudget {
    fn default() -> Self {
        Self::new(u64::MAX, u32::MAX)
    }
}

impl TaskBudget {
    pub fn new(max_total_fuel: u64, max_total_tool_calls: u32) -> Self {
        Self {
            max_total_fuel,
            total_fuel_used: AtomicU64::new(0),
            max_total_tool_calls,
            tool_calls: Mutex::new(HashMap::new()),
            total_tool_calls: AtomicU64::new(0),
        }
    }

    pub fn add_fuel(&self, spent: u64) {
        let _ = self
            .total_fuel_used
            .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                Some(cur.saturating_add(spent))
            });
    }

    pub fn fuel_used(&self) -> u64 {
        self.total_fuel_used.load(Ordering::Acquire)
    }

    pub fn remaining_fuel(&self, per_turn_cap: u64) -> u64 {
        if self.max_total_fuel == u64::MAX {
            return per_turn_cap;
        }
        let rem = self.max_total_fuel.saturating_sub(self.fuel_used());
        rem.min(per_turn_cap)
    }

    /// Atomically reserve up to `per_turn_cap` fuel from the shared task budget so concurrent
    /// forked sessions cannot race past `max_total_fuel`. Reconcile after the turn via
    /// [`Self::reconcile_fuel`].
    pub fn reserve_fuel(&self, per_turn_cap: u64) -> u64 {
        if self.max_total_fuel == u64::MAX {
            return per_turn_cap;
        }
        let mut granted = 0u64;
        let _ = self
            .total_fuel_used
            .try_update(Ordering::AcqRel, Ordering::Acquire, |used| {
                let rem = self.max_total_fuel.saturating_sub(used);
                granted = rem.min(per_turn_cap);
                Some(used.saturating_add(granted))
            });
        granted
    }

    /// Reconcile a prior [`Self::reserve_fuel`] reservation against the actual `spent` fuel.
    pub fn reconcile_fuel(&self, reserved: u64, spent: u64) {
        if self.max_total_fuel == u64::MAX {
            self.add_fuel(spent);
            return;
        }
        if spent < reserved {
            let refund = reserved - spent;
            let _ = self
                .total_fuel_used
                .try_update(Ordering::AcqRel, Ordering::Acquire, |used| {
                    Some(used.saturating_sub(refund))
                });
        } else if spent > reserved {
            self.add_fuel(spent - reserved);
        }
    }

    pub fn try_consume_tool_call(&self, name: &str, per_tool_max: Option<u32>) -> Result<(), String> {
        let mut counts = self.tool_calls.lock().unwrap();
        let total = self.total_tool_calls.load(Ordering::Relaxed);
        if total >= self.max_total_tool_calls as u64 {
            return Err(format!(
                "task tool-call budget exceeded ({}/{})",
                total, self.max_total_tool_calls
            ));
        }
        let cur = counts.get(name).copied().unwrap_or(0);
        if let Some(limit) = per_tool_max
            && cur >= limit
        {
            return Err(format!(
                "tool '{name}' per-task call limit exceeded ({cur}/{limit})"
            ));
        }
        counts.insert(name.to_owned(), cur + 1);
        self.total_tool_calls.fetch_add(1, Ordering::Relaxed);
        Ok(())
    }

    pub fn tool_call_count(&self, name: &str) -> u32 {
        self.tool_calls.lock().unwrap().get(name).copied().unwrap_or(0)
    }
}

/// Recorded tool invocation during a turn.
#[derive(Clone, Debug)]
pub struct ToolCallRecord {
    pub seq: u64,
    pub tool: String,
    pub args: JsonValue,
    pub ok: bool,
    pub staged: bool,
    pub effect: EffectClass,
}

/// Staged external mutation captured during dry-run `plan()` without executing the handler.
#[derive(Clone, Debug)]
pub struct StagedEffect {
    pub seq: u64,
    pub tool: String,
    pub args: JsonValue,
}

/// Execution mode for `EffectClass::Effect` tools.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum EffectMode {
    #[default]
    Allow,
    /// Refuse `Effect`-class tools with frozen `CAP_DENIED` (`eval_with_heap_rollback`).
    Forbid,
    /// Stage `Effect`-class tools into `staged_effects` without invoking the handler (`plan()`).
    StageDryRun,
}

/// Callback type used to scrub secrets from recorded tool payloads and logs.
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

    /// Build a `CapCallback` for a single registered tool bound to `runtime_state`.
    pub(crate) fn make_callback(
        tool: &RegisteredTool,
        state: Arc<Mutex<ToolRuntimeState>>,
    ) -> CapCallback {
        let meta = tool.meta.clone();
        let handler = Arc::clone(&tool.handler);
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

            let (
                seq,
                effect_mode,
                current_taint,
                replay_sink,
                record_tainted_outputs,
                secret_redactor,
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
                        });
                        st.call_records.push(ToolCallRecord {
                            seq,
                            tool: meta.name.clone(),
                            args: json_arg.clone(),
                            ok: true,
                            staged: true,
                            effect: meta.effect,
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
                )
            };
            let _ = (effect_mode, current_taint);

            if let Some(ref sink) = replay_sink {
                let mut rec_args = ReplayValue::from_json(&json_arg);
                if let Some(ref red) = secret_redactor {
                    rec_args = rec_args.redact_strings(red.as_ref());
                }
                sink.lock().unwrap().push(ReplayEvent::CapInvoke {
                    seq,
                    tool: meta.name.clone(),
                    args: rec_args,
                });
            }

            // Charge deterministic fuel unit per tool call.
            if vm.charge_runtime_fuel(1).is_err() {
                return Err(Value::UNDEFINED);
            }

            let res = (handler)(vm, json_arg.clone());
            match res {
                Ok(ToolOutcome::Sync(out_json)) => {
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
                        });
                    }
                    if let Some(ref sink) = replay_sink {
                        let rec_val = if meta.taints != 0 && !record_tainted_outputs {
                            ReplayValue::String("[REDACTED:TAINTED]".into())
                        } else {
                            let rv = ReplayValue::from_json(&out_json);
                            match secret_redactor {
                                Some(ref red) => rv.redact_strings(red.as_ref()),
                                None => rv,
                            }
                        };
                        sink.lock().unwrap().push(ReplayEvent::SyncCapReturn {
                            seq,
                            ok: true,
                            value: rec_val,
                        });
                    }
                    json_to_js(vm, &out_json).map_err(|e| vm.make_type_error(&e))
                }
                Ok(ToolOutcome::RawJs(raw_val)) => {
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
                        });
                    }
                    Ok(raw_val)
                }
                Ok(ToolOutcome::Async(js_promise)) => {
                    let mut st = state.lock().unwrap();
                    st.taint_mask |= meta.taints;
                    st.call_records.push(ToolCallRecord {
                        seq,
                        tool: meta.name.clone(),
                        args: json_arg,
                        ok: true,
                        staged: false,
                        effect: meta.effect,
                    });
                    Ok(js_promise)
                }
                Err(err) => {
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
                        });
                    }
                    let (err_msg, js_err) = match err {
                        ToolError::InvalidArgs(m) => {
                            let full = format!("tools.{}: {m}", meta.name);
                            (full.clone(), vm.make_type_error(&full))
                        }
                        ToolError::Denied { reason, message } => {
                            (message.clone(), vm.make_cap_denied_error(&reason, &meta.name, &message))
                        }
                        ToolError::Failed(m) => {
                            let full = format!("tools.{}: {m}", meta.name);
                            let proto = vm.roots.intrinsics.error_proto;
                            (full.clone(), vm.make_error_with_proto(proto, "Error", &full))
                        }
                    };
                    if let Some(ref sink) = replay_sink {
                        let rec_err = if meta.taints != 0 && !record_tainted_outputs {
                            "[REDACTED:TAINTED]".to_owned()
                        } else if let Some(ref red) = secret_redactor {
                            red(&err_msg)
                        } else {
                            err_msg
                        };
                        sink.lock().unwrap().push(ReplayEvent::SyncCapReturn {
                            seq,
                            ok: false,
                            value: ReplayValue::String(rec_err),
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

    /// Generate a truthful TypeScript `.d.ts` ambient declaration string directly from the
    /// live `Vm::describe_realm()` plus all registered JSON Schema tools.
    pub fn emit_dts(&self, vm: &Vm) -> String {
        let desc = vm.describe_realm();
        let mut out = String::new();
        out.push_str("// Generated from live ibex3 realm (do not hand-edit)\n");
        out.push_str(&format!(
            "// lockedDown={} maxHeapBytes={} runtimeProfiles=[{}]\n\n",
            desc.locked_down,
            desc.max_heap_bytes,
            desc.runtime_profiles.join(", ")
        ));
        if desc.globals.iter().any(|g| g == "setTimeout") {
            out.push_str("declare function setTimeout(cb: (...args: unknown[]) => void, ms?: number, ...args: unknown[]): number;\n");
            out.push_str("declare function clearTimeout(id: number): void;\n");
            out.push_str("declare function setInterval(cb: (...args: unknown[]) => void, ms?: number, ...args: unknown[]): number;\n");
            out.push_str("declare function clearInterval(id: number): void;\n\n");
        }
        out.push_str("declare const tools: {\n");
        for tool in &self.tools {
            let m = &tool.meta;
            let param_ts = schema_to_ts(&m.input_schema);
            let ret_inner = m
                .output_schema
                .as_ref()
                .map(schema_to_ts)
                .unwrap_or_else(|| "unknown".to_owned());
            let ret_ts = if m.is_async {
                format!("Promise<{ret_inner}>")
            } else {
                ret_inner
            };
            out.push_str(&format!(
                "  /** {} [effect: {}] */\n",
                m.description.replace("*/", "* /"),
                m.effect.as_str()
            ));
            out.push_str(&format!(
                "  readonly {}: (input: {}) => {};\n",
                m.name, param_ts, ret_ts
            ));
        }
        out.push_str("};\n");
        out
    }
}
