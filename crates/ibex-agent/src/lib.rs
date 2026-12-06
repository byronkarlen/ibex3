//! `ibex-agent` — opt-in Code Mode agent sandbox, JSON Schema tool registry, live `.d.ts`
//! generator, taint-tracked capability policy, deterministic virtual-time `TurnDriver`,
//! quiescent `Checkpoint`/`rollback`/`fork` + dry-run `plan()`, lossless `ReplayBundle`,
//! and thread-pinned `VmPool`.
//!
//! Links **0 bytes** into default `ibex-vm` / `ibex3` mobile runtimes when omitted.
//!
//! @ref LLP 0014.002#1-summary — opt-in ibex-agent sandbox crate
//! @ref LLP 0014.003#1-summary — quiescent checkpoints, rollback & deterministic replay

pub mod driver;
pub mod json;
pub mod pool;
pub mod replay;
pub mod sandbox;
pub mod tools;

pub use driver::{DEFAULT_MAX_VIRTUAL_ADVANCE_MS, MAX_VIRTUAL_TIMERS, TurnDriver};
pub use json::{JsonValue, js_to_json, json_to_js, schema_to_ts, validate_json_schema};
pub use pool::{PoolJob, PoolJobOutcome, VmPool};
pub use replay::{REPLAY_FORMAT_VERSION, ReplayBundle, ReplayEvent, ReplayValue, sha256_hex};
pub use sandbox::{
    AgentError, AgentLogEntry, AgentSandbox, AgentSandboxConfig, AgentSession, AgentTurnReport,
    Checkpoint, IntendedEffectPlan, ReplayLimits, SecretRedactor, TurnError,
};
pub use tools::{
    EffectClass, EffectMode, StagedEffect, TaskBudget, ToolCallRecord, ToolError, ToolHandler,
    ToolMeta, ToolOutcome, ToolRegistry, ToolRuntimeState,
};
