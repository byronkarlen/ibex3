//! Unified verification runtime re-exports bridging `ibex-agent` core data types with
//! `ibex-verify` deterministic scheduling, stack-capturing tool dispatch, and replay v2 events.

pub use crate::verify_driver::{
    DEFAULT_MAX_VIRTUAL_ADVANCE_MS, DriveStatus, FifoSchedulePolicy, MAX_PENDING_HOST_PROMISES,
    MAX_VIRTUAL_TIMERS, PendingPromiseMeta, PromisePoll, ReadyPromiseInfo, ReplayClockQueue,
    ReplayTimelineEvent, SchedulePolicy, TurnDriver, drive_timers_and_microtasks,
    drive_turn_with_policy, poll_promise, with_active_driver_scope,
};
pub use crate::verify_replay::{
    PseudonymRedactor, ReplayEvent, ReplayFidelity, ReplayToolSpec,
};
pub use crate::verify_tools::{
    PendingAsyncSpec, ToolCallRecord, ToolError, ToolHandler, ToolOutcome, ToolRegistry,
    ToolRuntimeState, TurnError, VerifyTurnReport as AgentTurnReport, decode_replay_tool_error,
    encode_replay_tool_error,
};
pub use ibex_agent::{
    AgentLogEntry, EffectClass, EffectMode, JsonValue, REPLAY_FORMAT_VERSION, ReplayValue,
    StagedEffect, TaskBudget, ToolMeta, js_to_json, json_to_js, sha256_hex, validate_json_schema,
};
