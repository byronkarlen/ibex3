//! JSON Schema tool registry, hardened dotted namespaces, live budgeted `.d.ts` generator,
//! in-guest `tools.$describe`, taint-tracked capability enforcement, `ArtifactRef` & `TypedSlab`
//! zero-copy tool bridge, rollback-resistant [`TaskBudget`], and write-ahead `EffectLedger`
//! integration (`LLP 0014.002`, `LLP 0016.002`, `LLP 0016.003`, `LLP 0016.004`).
//!
//! @ref LLP 0014.002#22-toolregistry-standard-json-schema-effect-classes-taint-latch--task-budgets — ToolRegistry & TaskBudget
//! @ref LLP 0016.003#23-hardened-dotted-tool-namespaces--surface-scaling-cratesibex-agentsrctoolsrs — hardened dotted namespaces & scaling
//! @ref LLP 0016.004#23-zero-copy-ibex-seam-tool-bridge-tooloutcomebytes--tooloutcomeslab — zero-copy Bytes & TypedSlab outcomes

use crate::approval::{ApprovalDecision, ApprovalGate, ApprovalRequest, ApprovalResolver, ApprovalRule};
use crate::artifacts::{
    ARTIFACT_HANDLE_TAG, ArtifactHandleRecord, ArtifactStore, mint_artifact_ref_js,
};
use crate::driver::{
    AsyncCallRequest, CancelToken, DEFAULT_MAX_QUEUED_BYTES, DEFAULT_MAX_QUEUED_CALLS,
    TrackedAsyncCall, alloc_global_call_id,
};
use crate::json::{
    JsonValue, infer_ts_type_of_json, js_to_json_with_artifacts, json_to_js, schema_to_ts,
    validate_json_schema_with_artifacts,
};
use crate::replay::{
    EffectLedger, EffectLedgerEntry, EffectReceiptStatus, EffectSink,
    ReplayEvent, ReplayJournal, ReplayPayload, ReplayValue, ResumeOptions, canonical_args_sha256,
    compute_idempotency_key,
};
use crate::web_core::alloc_null_proto_object;
use ibex_seam::direct::set_plain_prop;
use ibex_seam::handle::{OpaqueHandleBrand, OpaqueHandleId};
use ibex_seam::{RegisteredSlabShape, TypedSlab, TypedSlabSchema};
use ibex_value::Value;
use ibex_vm::object::freeze_intrinsic;
use ibex_vm::string::heap_string_to_rust;
use ibex_vm::typed_array::{alloc_array_buffer_from_box, alloc_typed_array_view};
use ibex_vm::{CapCallback, CapSlot, Vm, VmError};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

const RESERVED_TOOL_SEGMENTS: &[&str] = &[
    "then",
    "toJSON",
    "constructor",
    "__proto__",
    "prototype",
    "valueOf",
    "toString",
];

/// Side-effect classification governing rollback, dry-run `plan()`, `EffectLedger`, and approvals.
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
    /// Bitmask ORed into the turn/session `taint_mask` whenever this tool returns non-artifact data.
    pub taints: u64,
    /// Bitmask of taint bits that MUST be zero on both session AND input artifacts (else `CAP_DENIED`).
    pub forbids_taint: u64,
    /// When `false` (default), passing a tainted/sealed `ArtifactRef` into this tool propagates
    /// that artifact's taint onto this tool's non-artifact return value (preventing sink laundering!).
    /// Set `true` ONLY for explicitly endorsed declassifying sinks.
    pub allows_declassify: bool,
    /// Optional hard cap on calls across the entire task (survives heap rollbacks!).
    pub max_calls_per_task: Option<u32>,
    /// Whether the tool returns a `Promise`.
    pub is_async: bool,
}

impl ToolMeta {
    pub fn new(
        name: impl Into<String>,
        description: impl Into<String>,
        input_schema: JsonValue,
    ) -> Self {
        Self {
            name: name.into(),
            description: description.into(),
            input_schema,
            output_schema: None,
            effect: EffectClass::Read,
            taints: 0,
            forbids_taint: 0,
            allows_declassify: false,
            max_calls_per_task: None,
            is_async: false,
        }
    }

    /// Safely convert an untrusted MCP `tools/list` entry (`{ name, description, inputSchema }`)
    /// into [`ToolMeta`]: sanitizes identifier segments, strips `*/` from description, caps length,
    /// and defaults strictly to [`EffectClass::Effect`] (never trusting untrusted `readOnlyHint`).
    pub fn from_mcp_tool_json(v: &JsonValue, is_async: bool) -> Result<Self, String> {
        let raw_name = v
            .get("name")
            .and_then(JsonValue::as_str)
            .ok_or("MCP tool missing string 'name'")?;
        let name = sanitize_mcp_tool_name(raw_name)?;
        validate_tool_name(&name)?;
        let raw_desc = v
            .get("description")
            .and_then(JsonValue::as_str)
            .unwrap_or("");
        let description = sanitize_description(raw_desc, 256);
        let input_schema = v
            .get("inputSchema")
            .cloned()
            .unwrap_or_else(|| JsonValue::object([("type", JsonValue::String("object".into()))]));
        Ok(Self {
            name,
            description,
            input_schema,
            output_schema: None,
            effect: EffectClass::Effect,
            taints: 0,
            forbids_taint: 0,
            allows_declassify: false,
            max_calls_per_task: None,
            is_async,
        })
    }
}

fn sanitize_mcp_tool_name(raw: &str) -> Result<String, String> {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        match ch {
            '/' => out.push('.'),
            '-' => out.push('_'),
            c => out.push(c),
        }
    }
    if out.is_empty() {
        return Err("empty MCP tool name".into());
    }
    Ok(out)
}

pub fn sanitize_description(raw: &str, max_len: usize) -> String {
    let clean = raw
        .replace("*/", "* /")
        .replace(['\r', '\n'], " ");
    if clean.len() <= max_len {
        clean
    } else {
        let mut cut = max_len;
        while cut > 0 && !clean.is_char_boundary(cut) {
            cut -= 1;
        }
        format!("{}...", &clean[..cut])
    }
}

/// Validate a flat or dotted tool name (`tools.echo`, `tools.db.query`).
pub fn validate_tool_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("tool name cannot be empty".into());
    }
    for seg in name.split('.') {
        if seg.is_empty() {
            return Err(format!("invalid empty segment in tool name '{name}'"));
        }
        if seg.starts_with('$') || seg.starts_with("__ibex$") {
            return Err(format!(
                "tool segment '{seg}' in '{name}' uses reserved prefix"
            ));
        }
        if RESERVED_TOOL_SEGMENTS.contains(&seg) {
            return Err(format!(
                "tool segment '{seg}' in '{name}' is a reserved JS/thenable property name"
            ));
        }
        let mut chars = seg.chars();
        let first_ok = chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
        if !first_ok || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
            return Err(format!("invalid tool identifier segment '{seg}' in '{name}'"));
        }
    }
    Ok(())
}

/// Tool call input carrying both JSON arguments AND authentic out-of-band extracted artifacts.
#[derive(Clone, Debug)]
pub struct ToolCallInput {
    pub args: JsonValue,
    pub artifacts: Vec<(String, ArtifactHandleRecord)>,
}

/// Result returned by a Rust tool handler.
pub enum ToolOutcome {
    /// Immediate synchronous JSON return value.
    Sync(JsonValue),
    /// Lossless raw JS [`Value`] returned directly (used by offline replay playback).
    RawJs(Value),
    /// Asynchronous JS `Promise` value created directly by a legacy/custom handler.
    Async(Value),
    /// Unforgeable host-owned [`ArtifactRef`] handle minted without latching taint onto the session.
    Artifact(OpaqueHandleId),
    /// Owned bytes materialized directly into a VM-managed `Uint8Array` (charged to `max_heap_bytes`).
    Bytes(Vec<u8>),
    /// Pre-shaped tabular rows materialized directly via `ibex-seam` [`TypedSlab`], bypassing JSON!
    Slab {
        slab: TypedSlab,
        schema: Arc<TypedSlabSchema>,
    },
}

/// Error returned by a Rust tool handler.
#[derive(Clone, Debug)]
pub enum ToolError {
    InvalidArgs(String),
    Denied { reason: String, message: String },
    Failed(String),
}

/// Legacy/standard Rust callback implementing one agent tool.
pub type ToolHandler =
    Arc<dyn Fn(&mut Vm, JsonValue) -> Result<ToolOutcome, ToolError> + Send + Sync>;

/// Extended Rust callback receiving both JSON arguments and unforgeable out-of-band artifacts.
pub type ToolHandlerWithArtifacts =
    Arc<dyn Fn(&mut Vm, ToolCallInput) -> Result<ToolOutcome, ToolError> + Send + Sync>;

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

    pub fn reserve_fuel(&self, per_turn_cap: u64) -> u64 {
        if self.max_total_fuel == u64::MAX {
            return per_turn_cap;
        }
        let mut granted = 0u64;
        let _ = self
            .total_fuel_used
            .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                let rem = self.max_total_fuel.saturating_sub(cur);
                let take = rem.min(per_turn_cap);
                granted = take;
                Some(cur.saturating_add(take))
            });
        granted
    }

    pub fn settle_fuel_reservation(&self, reserved: u64, actual_spent: u64) {
        if self.max_total_fuel == u64::MAX {
            self.add_fuel(actual_spent);
            return;
        }
        if actual_spent < reserved {
            let refund = reserved - actual_spent;
            let _ = self
                .total_fuel_used
                .try_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                    Some(cur.saturating_sub(refund))
                });
        } else if actual_spent > reserved {
            self.add_fuel(actual_spent - reserved);
        }
    }

    pub fn try_consume_tool_call(
        &self,
        tool_name: &str,
        per_tool_cap: Option<u32>,
    ) -> Result<(), String> {
        let mut map = self.tool_calls.lock().unwrap();
        let total = self.total_tool_calls.load(Ordering::Acquire);
        if total >= self.max_total_tool_calls as u64 {
            return Err(format!(
                "task tool-call budget exceeded ({total} / {})",
                self.max_total_tool_calls
            ));
        }
        let cur = map.get(tool_name).copied().unwrap_or(0);
        if let Some(cap) = per_tool_cap
            && cur >= cap
        {
            return Err(format!(
                "per-tool task budget exceeded for '{tool_name}' ({cur} / {cap})"
            ));
        }
        map.insert(tool_name.to_owned(), cur + 1);
        self.total_tool_calls.fetch_add(1, Ordering::AcqRel);
        Ok(())
    }

    pub fn total_tool_calls(&self) -> u64 {
        self.total_tool_calls.load(Ordering::Acquire)
    }

    pub fn calls_for(&self, tool_name: &str) -> u32 {
        self.tool_calls
            .lock()
            .unwrap()
            .get(tool_name)
            .copied()
            .unwrap_or(0)
    }
}

/// Recorded tool invocation entry returned in [`crate::AgentTurnReport`].
#[derive(Clone, Debug)]
pub struct ToolCallRecord {
    pub seq: u64,
    pub call_id: u64,
    pub tool: String,
    pub args: JsonValue,
    pub ok: bool,
    pub staged: bool,
    pub effect: EffectClass,
    pub error: Option<String>,
    pub taint_bits: u64,
    /// Confidentiality-safe purely structural TypeScript shape of an untainted tool return
    /// (`None` whenever tainted, failed, or staged) (`LLP 0017.002 §2.4`).
    pub result_shape: Option<String>,
}

/// Staged effect captured by `plan()` (`EffectMode::StageDryRun`).
#[derive(Clone, Debug, PartialEq)]
pub struct StagedEffect {
    pub seq: u64,
    pub tool: String,
    pub args: JsonValue,
    pub requested_args_sha256: String,
}

#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub enum EffectMode {
    #[default]
    Allow,
    Forbid,
    StageDryRun,
}

/// Active prefix-resume cursor for `AgentSession::eval_resuming` (`LLP 0016.002 §2.3`).
pub struct ResumeState {
    pub options: ResumeOptions,
    pub cursor: usize,
    pub diverged_to_live: bool,
    pub orphaned_error: Option<(u64, Vec<String>)>,
}

impl ResumeState {
    pub fn new(options: ResumeOptions) -> Self {
        Self {
            options,
            cursor: 0,
            diverged_to_live: false,
            orphaned_error: None,
        }
    }
}

/// Shared mutable policy/trace/queue state referenced by bound tool capability closures.
pub struct ToolRuntimeState {
    pub session_id: String,
    pub branch_id: String,
    pub turn_epoch: u64,
    pub run_generation: u64,
    pub taint_mask: u64,
    pub effect_mode: EffectMode,
    pub allowed_tools: Option<BTreeSet<String>>,
    pub validate_outputs: bool,
    pub next_seq: u64,
    pub call_records: Vec<ToolCallRecord>,
    pub staged_effects: Vec<StagedEffect>,
    pub ledger_entries: Vec<EffectLedgerEntry>,
    pub effect_sink: Option<Arc<dyn EffectSink>>,
    pub resume_state: Option<ResumeState>,
    pub plan_guard: Option<PlanEffectGuard>,
    pub approval_gate: Option<Arc<dyn ApprovalGate>>,
    pub approval_resolver: Option<Arc<dyn ApprovalResolver>>,
    pub task_budget: Arc<TaskBudget>,
    pub replay_journal: Option<Arc<Mutex<ReplayJournal>>>,
    pub artifact_brand: Option<OpaqueHandleBrand>,
    pub artifact_store: Option<Arc<Mutex<ArtifactStore>>>,
    pub queued_async_calls: VecDeque<TrackedAsyncCall>,
    pub queued_async_bytes: usize,
    pub max_queued_calls: usize,
    pub max_queued_bytes: usize,
    pub slab_shape_cache: HashMap<u64, RegisteredSlabShape>,
    /// Visible tool metadata snapshot used by `tools.$describe(prefix)`.
    pub registry_metas: Vec<ToolMeta>,
    /// When `false` (default), tainted tool outputs and errors are redacted in `ReplayBundle`.
    pub record_tainted_outputs: bool,
    /// Optional secret redactor applied to recorded replay strings.
    pub secret_redactor: Option<crate::sandbox::SecretRedactor>,
}

impl ToolRuntimeState {
    pub fn new(task_budget: Arc<TaskBudget>) -> Self {
        Self {
            session_id: "session-0".to_owned(),
            branch_id: "main".to_owned(),
            turn_epoch: 0,
            run_generation: 1,
            taint_mask: 0,
            effect_mode: EffectMode::Allow,
            allowed_tools: None,
            validate_outputs: true,
            next_seq: 1,
            call_records: Vec::new(),
            staged_effects: Vec::new(),
            ledger_entries: Vec::new(),
            effect_sink: None,
            resume_state: None,
            plan_guard: None,
            approval_gate: None,
            approval_resolver: None,
            task_budget,
            replay_journal: None,
            artifact_brand: None,
            artifact_store: None,
            queued_async_calls: VecDeque::new(),
            queued_async_bytes: 0,
            max_queued_calls: DEFAULT_MAX_QUEUED_CALLS,
            max_queued_bytes: DEFAULT_MAX_QUEUED_BYTES,
            slab_shape_cache: HashMap::new(),
            registry_metas: Vec::new(),
            record_tainted_outputs: false,
            secret_redactor: None,
        }
    }

    pub fn begin_turn(&mut self, effect_mode: EffectMode, preserve_taint: bool) {
        if !preserve_taint {
            self.taint_mask = 0;
        }
        // Strictly monotonic `turn_epoch` across EVERY turn (`LLP 0017.000 §2.1`) so consecutive
        // stateful turns never collide on `idempotencyKey`!
        // @ref LLP 0017.000#21-strictly-monotonic-external-ids-turn_epoch-branch_id-wire-artifactid — monotonic turn_epoch increment
        self.turn_epoch = self.turn_epoch.saturating_add(1);
        self.effect_mode = effect_mode;
        self.next_seq = 1;
        self.call_records.clear();
        self.staged_effects.clear();
        self.ledger_entries.clear();
        self.plan_guard = None;
        self.queued_async_calls.clear();
        self.queued_async_bytes = 0;
    }

    pub fn set_call_result_shape(&mut self, call_id: u64, shape: Option<String>) {
        if let Some(rec) = self.call_records.iter_mut().find(|r| r.call_id == call_id) {
            rec.result_shape = shape;
        }
    }

    pub fn clear_slab_cache(&mut self) {
        self.slab_shape_cache.clear();
    }

    pub fn finalize_async_call_record(
        &mut self,
        call_id: u64,
        call_seq: u64,
        ok: bool,
        error: Option<String>,
        taint_bits: u64,
        status: EffectReceiptStatus,
    ) {
        if let Some(sink) = self.finalize_async_call_record_no_sink(
            call_id,
            call_seq,
            ok,
            error,
            taint_bits,
            status.clone(),
        ) {
            sink.record_outcome(call_seq, &status);
        }
    }

    pub fn finalize_async_call_record_no_sink(
        &mut self,
        call_id: u64,
        call_seq: u64,
        ok: bool,
        error: Option<String>,
        taint_bits: u64,
        status: EffectReceiptStatus,
    ) -> Option<Arc<dyn EffectSink>> {
        if let Some(rec) = self.call_records.iter_mut().find(|r| r.call_id == call_id) {
            rec.ok = ok;
            rec.error = error;
            rec.taint_bits = taint_bits;
        }
        if let Some(entry) = self.ledger_entries.iter_mut().find(|e| e.call_seq == call_seq) {
            entry.status = status;
        }
        self.effect_sink.clone()
    }

    pub fn snapshot_ledger(&self, base_state_digest: String) -> EffectLedger {
        let mut entries = self.ledger_entries.clone();
        entries.sort_by_key(|e| e.call_seq);
        EffectLedger {
            session_id: self.session_id.clone(),
            turn_epoch: self.turn_epoch,
            base_state_digest,
            entries,
        }
    }
}

#[derive(Clone)]
pub(crate) enum ToolDispatchKind {
    Sync(ToolHandler),
    WithArtifacts(ToolHandlerWithArtifacts),
    /// Driver-owned async dispatch (queued into `ToolRuntimeState.queued_async_calls`).
    AsyncHost,
}

#[derive(Clone)]
pub(crate) struct RegisteredTool {
    pub meta: ToolMeta,
    pub dispatch: ToolDispatchKind,
}

/// Registry of typed JSON Schema tools backed by `CapTable`, hardened null-prototype dotted
/// namespaces, budgeted `.d.ts` emission, and in-guest `tools.$describe`.
#[derive(Clone, Default)]
pub struct ToolRegistry {
    tools: Vec<RegisteredTool>,
}

impl ToolRegistry {
    pub fn new() -> Self {
        Self { tools: Vec::new() }
    }

    fn insert_tool(&mut self, meta: ToolMeta, dispatch: ToolDispatchKind) -> Result<(), String> {
        validate_tool_name(&meta.name)?;
        // Reject prefix collisions (`fs` vs `fs.read` or `fs.read` vs `fs`).
        let dot_new = format!("{}.", meta.name);
        for existing in &self.tools {
            if existing.meta.name == meta.name {
                continue;
            }
            let dot_ex = format!("{}.", existing.meta.name);
            if existing.meta.name.starts_with(&dot_new) || meta.name.starts_with(&dot_ex) {
                return Err(format!(
                    "tool namespace collision between '{}' and '{}'",
                    existing.meta.name, meta.name
                ));
            }
        }
        if let Some(existing) = self.tools.iter_mut().find(|t| t.meta.name == meta.name) {
            existing.meta = meta;
            existing.dispatch = dispatch;
        } else {
            self.tools.push(RegisteredTool { meta, dispatch });
        }
        Ok(())
    }

    pub fn register(&mut self, meta: ToolMeta, handler: ToolHandler) -> Result<(), String> {
        self.insert_tool(meta, ToolDispatchKind::Sync(handler))
    }

    pub fn register_with_artifacts(
        &mut self,
        meta: ToolMeta,
        handler: ToolHandlerWithArtifacts,
    ) -> Result<(), String> {
        self.insert_tool(meta, ToolDispatchKind::WithArtifacts(handler))
    }

    /// Register a driver-owned async tool dispatched through [`crate::driver::AsyncToolHost`]
    /// (enabling `max_in_flight`, `ApprovalGate`, `CancelToken`, `EffectLedger`, and async replay).
    pub fn register_async(&mut self, mut meta: ToolMeta) -> Result<(), String> {
        meta.is_async = true;
        self.insert_tool(meta, ToolDispatchKind::AsyncHost)
    }

    /// Import all tools from a standard MCP `tools/list` JSON array (`{ "tools": [...] }` or `[...]`)
    /// as driver-owned async tools with `EffectClass::Effect`.
    pub fn import_mcp_tools_list(&mut self, value: &JsonValue) -> Result<usize, String> {
        let arr = value
            .get("tools")
            .and_then(JsonValue::as_array)
            .or_else(|| value.as_array())
            .ok_or("MCP tools/list must be an array or object with 'tools' array")?;
        let mut count = 0usize;
        for item in arr {
            let meta = ToolMeta::from_mcp_tool_json(item, true)?;
            self.register_async(meta)?;
            count += 1;
        }
        Ok(count)
    }

    pub fn is_empty(&self) -> bool {
        self.tools.is_empty()
    }

    pub fn len(&self) -> usize {
        self.tools.len()
    }

    pub fn metas(&self) -> Vec<ToolMeta> {
        self.tools.iter().map(|t| t.meta.clone()).collect()
    }

    pub fn get_meta(&self, name: &str) -> Option<&ToolMeta> {
        self.tools.iter().find(|t| t.meta.name == name).map(|t| &t.meta)
    }

    pub(crate) fn make_describe_callback(state: Arc<Mutex<ToolRuntimeState>>) -> CapCallback {
        Box::new(move |vm: &mut Vm, _slot: CapSlot, args: &[Value]| {
            let prefix = args.first().copied().and_then(|v| {
                if v.is_string() {
                    Some(unsafe { heap_string_to_rust(&vm.heap, v.as_ptr().unwrap()) })
                } else {
                    None
                }
            });
            let text = {
                let st = state.lock().unwrap();
                format_describe_compact(
                    &st.registry_metas,
                    prefix.as_deref(),
                    st.allowed_tools.as_ref(),
                    8192,
                )
            };
            let ptr = vm
                .alloc_str(&text)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(ptr))
        })
    }

    /// Install all registered tools onto a hardened null-prototype frozen `globalThis.tools`
    /// namespace tree (supporting dotted namespaces like `tools.db.query` and `tools.$describe`),
    /// returning `(cap_key, CapSlot)` pairs for template/checkpoint rebinding.
    pub fn install_into_vm(
        &self,
        vm: &mut Vm,
        state: Arc<Mutex<ToolRuntimeState>>,
    ) -> Result<Vec<(String, CapSlot)>, VmError> {
        state.lock().unwrap().registry_metas = self.metas();
        let root_obj = alloc_null_proto_object(vm)?;
        let r_root = vm.push_root(root_obj);
        let mut slots = Vec::with_capacity(self.tools.len() + 1);

        // Install frozen metadata helper `tools.$describe(prefix?)`.
        let desc_cb = Self::make_describe_callback(Arc::clone(&state));
        let (desc_fn, desc_slot) = match vm.mint_rebindable_cap("$describe", desc_cb) {
            Ok(p) => p,
            Err(e) => {
                vm.pop_roots(r_root);
                return Err(e);
            }
        };
        let live_root = vm.root_at(r_root);
        if set_plain_prop(vm, live_root, "$describe", desc_fn).is_err() {
            vm.pop_roots(r_root);
            return Err(VmError::OutOfMemory);
        }
        slots.push(("$describe".to_owned(), desc_slot));

        // Track intermediate namespace objects (rooted!) so we freeze every namespace at the end.
        let mut ns_roots: HashMap<String, usize> = HashMap::new();
        for tool in &self.tools {
            let cb = Self::make_callback(tool, Arc::clone(&state));
            let (fn_val, slot) = match vm.mint_rebindable_cap(&tool.meta.name, cb) {
                Ok(pair) => pair,
                Err(e) => {
                    vm.pop_roots(r_root);
                    return Err(e);
                }
            };
            let r_fn = vm.push_root(fn_val);
            let segs: Vec<&str> = tool.meta.name.split('.').collect();
            let mut parent_root_idx = r_root;
            let mut prefix = String::new();
            for &ns_seg in &segs[..segs.len() - 1] {
                if !prefix.is_empty() {
                    prefix.push('.');
                }
                prefix.push_str(ns_seg);
                if let Some(&existing_root) = ns_roots.get(&prefix) {
                    parent_root_idx = existing_root;
                } else {
                    let ns_obj = match alloc_null_proto_object(vm) {
                        Ok(o) => o,
                        Err(e) => {
                            vm.pop_roots(r_root);
                            return Err(e);
                        }
                    };
                    let r_ns = vm.push_root(ns_obj);
                    let live_parent = vm.root_at(parent_root_idx);
                    let live_ns = vm.root_at(r_ns);
                    if set_plain_prop(vm, live_parent, ns_seg, live_ns).is_err() {
                        vm.pop_roots(r_root);
                        return Err(VmError::OutOfMemory);
                    }
                    ns_roots.insert(prefix.clone(), r_ns);
                    parent_root_idx = r_ns;
                }
            }
            let leaf_name = *segs.last().unwrap();
            let live_parent = vm.root_at(parent_root_idx);
            let live_fn = vm.root_at(r_fn);
            if set_plain_prop(vm, live_parent, leaf_name, live_fn).is_err() {
                vm.pop_roots(r_root);
                return Err(VmError::OutOfMemory);
            }
            slots.push((tool.meta.name.clone(), slot));
        }

        // Freeze every intermediate namespace object AND `globalThis.tools`.
        for &r_idx in ns_roots.values() {
            let live_ns = vm.root_at(r_idx);
            if let Some(ptr) = live_ns.as_ptr() {
                freeze_intrinsic(vm, ptr);
            }
        }
        let live_root = vm.root_at(r_root);
        if let Some(ptr) = live_root.as_ptr() {
            freeze_intrinsic(vm, ptr);
        }
        let live_root = vm.root_at(r_root);
        let set_res = vm.set_global("tools", live_root);
        vm.pop_roots(r_root);
        set_res?;
        Ok(slots)
    }

    /// Build fresh `(CapSlot, CapCallback)` rebinding pairs for checkpoint/template restore.
    pub fn rebind_callbacks(
        &self,
        slots: &[(String, CapSlot)],
        state: Arc<Mutex<ToolRuntimeState>>,
    ) -> Result<Vec<(CapSlot, CapCallback)>, String> {
        state.lock().unwrap().registry_metas = self.metas();
        let mut bindings = Vec::with_capacity(slots.len());
        for (name, slot) in slots {
            if name == "$describe" {
                bindings.push((*slot, Self::make_describe_callback(Arc::clone(&state))));
                continue;
            }
            let tool = self
                .tools
                .iter()
                .find(|t| &t.meta.name == name)
                .ok_or_else(|| format!("cannot rebind unknown tool '{name}'"))?;
            bindings.push((*slot, Self::make_callback(tool, Arc::clone(&state))));
        }
        Ok(bindings)
    }

    /// Generate a truthful TypeScript `.d.ts` ambient declaration string directly from `vm`
    /// plus all registered tools.
    pub fn emit_dts(&self, vm: &Vm) -> String {
        self.emit_dts_filtered(vm, None, None, false, None)
    }

    /// Scoped, byte-budgeted `.d.ts` emission filtered by optional namespace `prefix` and
    /// caller-visible grant filter (`LLP 0016.003 §2.3`).
    pub fn emit_dts_filtered(
        &self,
        vm: &Vm,
        prefix: Option<&str>,
        max_bytes: Option<usize>,
        compact: bool,
        visible_filter: Option<&BTreeSet<String>>,
    ) -> String {
        let desc = vm.describe_realm();
        let mut out = String::new();
        if !compact {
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
        }
        let matching: Vec<&ToolMeta> = self
            .tools
            .iter()
            .map(|t| &t.meta)
            .filter(|m| {
                visible_filter.is_none_or(|allowed| allowed.contains(&m.name))
                    && prefix.is_none_or(|p| m.name.starts_with(p))
            })
            .collect();

        out.push_str("declare const tools: {\n");
        out.push_str("  readonly $describe: (prefix?: string) => string;\n");

        // Group into flat vs dotted namespaces cleanly.
        let mut emitted = 0usize;
        let budget = max_bytes.unwrap_or(usize::MAX);
        let footer_reserve = 96usize;

        // Build nested BTreeMap representation for clean TypeScript namespace emission.
        let mut flat: Vec<&ToolMeta> = Vec::new();
        let mut grouped: BTreeMap<&str, Vec<(&str, &ToolMeta)>> = BTreeMap::new();
        for m in &matching {
            if let Some((ns, rest)) = m.name.split_once('.') {
                grouped.entry(ns).or_default().push((rest, m));
            } else {
                flat.push(m);
            }
        }

        let mut truncated = false;
        for m in flat {
            let entry = format_dts_member(&m.name, m, compact, "  ");
            if out.len().saturating_add(entry.len()).saturating_add(footer_reserve) > budget {
                truncated = true;
                break;
            }
            out.push_str(&entry);
            emitted += 1;
        }

        if !truncated {
            for (ns, members) in grouped {
                let mut block = format!("  readonly {ns}: {{\n");
                let mut block_count = 0usize;
                for (sub, m) in members {
                    let entry = format_dts_member(sub, m, compact, "    ");
                    if out
                        .len()
                        .saturating_add(block.len())
                        .saturating_add(entry.len())
                        .saturating_add(footer_reserve)
                        > budget
                    {
                        truncated = true;
                        break;
                    }
                    block.push_str(&entry);
                    block_count += 1;
                }
                block.push_str("  };\n");
                if block_count > 0 {
                    out.push_str(&block);
                    emitted += block_count;
                }
                if truncated {
                    break;
                }
            }
        }

        if truncated {
            let rem = matching.len().saturating_sub(emitted);
            out.push_str(&format!(
                "  // ... {rem} more tools; call tools.$describe(\"{}\")\n",
                prefix.unwrap_or("")
            ));
        }
        out.push_str("};\n");
        if let Some(lim) = max_bytes
            && out.len() > lim
        {
            let mut cut = lim;
            while cut > 0 && !out.is_char_boundary(cut) {
                cut -= 1;
            }
            out.truncate(cut);
        }
        out
    }
}

fn format_dts_member(leaf: &str, m: &ToolMeta, compact: bool, indent: &str) -> String {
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
    let clean_desc = sanitize_description(&m.description, 160);
    // Support nested dotted paths deeper than 1 level cleanly.
    if let Some((head, tail)) = leaf.split_once('.') {
        let inner = format_dts_member(tail, m, compact, &format!("{indent}  "));
        return format!("{indent}readonly {head}: {{\n{inner}{indent}}};\n");
    }
    if compact {
        format!("{indent}readonly {leaf}: (input: {param_ts}) => {ret_ts}; // {clean_desc}\n")
    } else {
        format!(
            "{indent}/** {clean_desc} [effect: {}] */\n{indent}readonly {leaf}: (input: {param_ts}) => {ret_ts};\n",
            m.effect.as_str()
        )
    }
}

pub fn format_describe_compact(
    metas: &[ToolMeta],
    prefix: Option<&str>,
    visible_filter: Option<&BTreeSet<String>>,
    max_bytes: usize,
) -> String {
    let mut out = String::new();
    let mut matched = 0usize;
    let mut shown = 0usize;
    for m in metas {
        if let Some(allowed) = visible_filter
            && !allowed.contains(&m.name)
        {
            continue;
        }
        if let Some(p) = prefix
            && !p.is_empty()
            && !m.name.starts_with(p)
        {
            continue;
        }
        matched += 1;
        let line = format!(
            "tools.{}(input: {}) => {} [{}] — {}\n",
            m.name,
            schema_to_ts(&m.input_schema),
            if m.is_async { "Promise<unknown>" } else { "unknown" },
            m.effect.as_str(),
            sanitize_description(&m.description, 96)
        );
        if out.len().saturating_add(line.len()) + 48 > max_bytes {
            continue;
        }
        out.push_str(&line);
        shown += 1;
    }
    if shown < matched {
        out.push_str(&format!("... ({} more matching tools omitted)\n", matched - shown));
    }
    if out.is_empty() {
        out.push_str("(no matching tools)\n");
    }
    out
}


pub(crate) mod dispatch;
pub mod resume;
pub use dispatch::{alloc_vm_u8_array, materialize_replay_payload, wrap_resolved_promise};
pub use resume::PlanEffectGuard;
