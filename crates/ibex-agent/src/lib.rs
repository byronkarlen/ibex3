//! `ibex-agent` — opt-in Code Mode agent sandbox, source-faithful Oxc snippet compiler with
//! live write-through session scope, opt-in Web Core & AOT preludes, in-memory virtual module
//! workspace, unified async driver & causal v2 replay, crash-safe `EffectLedger`, static
//! capability manifests & pre-flight validation, unforgeable `ArtifactRef` & zero-copy seam
//! bridge, tool-enabled `AgentPool`, live approvals & stepped `Pause`/`Resume`, and hardened
//! `ibex3-agent` NDJSON v1 worker (`LLP 0014` & `LLP 0016`).
//!
//! Links **0 bytes** into default `ibex-vm` / `ibex3` mobile runtimes when omitted.

pub mod approval;
pub mod artifact_json;
pub mod artifacts;
pub mod driver;
pub mod hints;
pub mod json;
pub mod os_sandbox;
pub mod pool;
pub mod preflight;
pub mod replay;
pub mod replay_exec;
pub mod replay_ledger;
pub mod sandbox;
pub mod session;
pub mod snippet;
pub mod tools;
pub mod trace;
pub mod web_core;
pub mod worker;
pub mod workspace;

pub use approval::{
    ApprovalDecision, ApprovalGate, ApprovalRequest, ApprovalResolver, ApprovalRule,
    DEFAULT_APPROVAL_TIMEOUT, EffectApprovalGate,
};
pub use artifacts::{
    AGENT_REALM_SLOT, ARTIFACT_HANDLE_TAG, ArtifactHandleRecord, ArtifactStore, RedactionPolicy,
};
pub use driver::{
    AsyncCallError, AsyncCallReply, AsyncCallRequest, AsyncReplySender, AsyncReturnPayload,
    AsyncToolHost, AsyncWaitStatus, CancelToken, ChannelAsyncHost, DEFAULT_MAX_IN_FLIGHT,
    DEFAULT_MAX_VIRTUAL_ADVANCE_MS, MAX_VIRTUAL_TIMERS, PauseAction, PauseHandler, TurnDriver,
};
pub use hints::{absent_global_hint, build_environment_card, closest_tool_name, levenshtein};
pub use json::{
    JsonValue, PreflightValue, SchemaCheckVerdict, base64_decode, base64_encode, js_to_json,
    js_to_json_with_artifacts, json_to_js, schema_to_ts, validate_json_schema,
    validate_json_schema_tri,
};
pub use os_sandbox::{OsSandboxLevel, OsSandboxMode};
pub use pool::{
    AgentPool, BranchEffectPolicy, BranchOutcome, BranchSpec, PoolJob, PoolJobOutcome, VmPool,
};
pub use preflight::{
    PreflightDiagnostic, PreflightReport, PreflightSeverity, StaticCapabilityManifest,
    TurnGrantPolicy,
};
pub use replay::{
    DivergencePolicy, EffectLedger, EffectLedgerEntry, EffectReceiptStatus, EffectSink,
    REPLAY_FORMAT_VERSION, ReplayBundle, ReplayDivergence, ReplayEvent, ReplayJournal,
    ReplayPayload, ReplayValue, ResumeOptions, canonical_args_sha256, compute_idempotency_key,
    sha256_hex,
};
pub use replay_exec::replay_bundle_offline;
pub use sandbox::{
    AgentError, AgentLogEntry, AgentSandbox, AgentSandboxConfig, AgentTurnReport, CheckReport,
    ImportBlobAuthority, ImportHostAuthority, IntendedEffectPlan, PlanHandle, PreparedTurn,
    ReplayLimits, SecretRedactor, SessionBindingSummary, TurnError, TurnOptions,
};
pub use session::{AgentSession, Checkpoint, CheckpointArtifactManifestEntry};
pub use snippet::{CompileCache, CompiledSnippet};
pub use tools::{
    EffectClass, EffectMode, PlanEffectGuard, StagedEffect, TaskBudget, ToolCallInput,
    ToolCallRecord, ToolError, ToolHandler, ToolHandlerWithArtifacts, ToolMeta, ToolOutcome,
    ToolRegistry, ToolRuntimeState, validate_tool_name,
};
pub use trace::{FuelHotspot, HeapShapeSummary, StateDiff, TurnTrace, render_turn_report};
pub use web_core::{
    LivePreludeModuleMeta, PreludeExportMeta, PreludeModule, WebCoreProfile, agent_external_natives,
};
pub use workspace::{AgentWorkspace, WorkspaceModule};
