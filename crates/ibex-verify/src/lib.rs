//! `ibex-verify` — opt-in developer-confidence verification suite built on `ibex3`'s
//! deterministic sandbox, ~33 µs `RealmTemplate` resets, and async-event-complete recording
//! (`LLP 0018`, `LLP 0018.000`–`LLP 0018.004`).
//!
//! Links **0 bytes** into default `ibex-vm` / mobile `ibex3` binaries and introduces **0** new
//! third-party Rust dependencies.
//!
//! @ref LLP 0018#1-summary--question — developer-confidence verification suite
//! @ref LLP 0018.000#1-summary — TestWorld, HostModel, three-part witness & ddmin shrinker

pub mod authority;
pub mod canary;
pub mod cap_boundary;
pub mod capture;
pub mod cost;
pub mod crash_restart;
pub mod diff;
pub mod explore;
pub mod fault_sweep;
pub mod host_models;
pub mod hygiene;
pub mod perturb;
pub mod protocol;
mod replay_mode;
pub mod report;
pub mod retention;
pub mod scenario;
pub mod seam_rehearsal;
pub mod shrink;
pub mod sim;
pub mod verify_driver;
pub mod verify_replay;
pub mod verify_rt;
pub mod verify_tools;
pub mod world;

pub use verify_rt::{
    AgentTurnReport, DriveStatus, FifoSchedulePolicy, PendingAsyncSpec, PromisePoll,
    PseudonymRedactor, ReadyPromiseInfo, ReplayClockQueue, ReplayEvent, ReplayFidelity,
    ReplayTimelineEvent, ReplayToolSpec, SchedulePolicy, ToolCallRecord, ToolError, ToolHandler,
    ToolOutcome, ToolRegistry, ToolRuntimeState, TurnDriver, decode_replay_tool_error,
    drive_timers_and_microtasks, drive_turn_with_policy, encode_replay_tool_error, poll_promise,
    with_active_driver_scope,
};

pub use authority::{
    AuthorityDiffPolicy, AuthorityDiffReport, RuntimeAuthorityDiff, StaticManifestDiff,
    diff_runtime_authority, diff_static_cap_manifests,
};
pub use canary::{
    CanaryConfig, CanaryEncoding, CanaryLeak, CanaryReport, CanarySpec, run_canary_check,
};
pub use cap_boundary::{CapabilityExport, VerifyCapabilityResolver};
pub use capture::{ExportOptions, VerifyWitnessOutcome, export_verified_regression, verify_witness_offline};
pub use cost::{
    ComplexityClass, CostEnvelopeConfig, ScalingConfig, ScalingReport, ScalingSample,
    check_cost_envelope, check_scaling, check_scaling_with_args,
};
pub use crash_restart::{
    CommitCutResult, CrashRestartConfig, CrashRestartReport, UpgradeRehearsalConfig,
    UpgradeRehearsalReport, check_pure_honesty, check_read_only_honesty, run_crash_restart,
    run_upgrade_rehearsal,
};
pub use diff::{
    DiffPolicy, DiffReport, FirstDivergence, ScenarioDiff, compare_turn_records,
    diff_replay_values, diff_worlds, diff_worlds_pure_corpus, normalize_replay_value,
};
pub use explore::{
    ExploreConfig, ExploreReport, ValueDomain, explore_domain, generate_adversarial_corpus,
};
pub use fault_sweep::{
    FaultSiteClassification, FaultSiteResult, FaultSweepConfig, FaultSweepReport,
    StateInvariantFn, run_fault_sweep,
};
pub use hygiene::{HygieneConfig, check_quiescence, check_quiescence_with_handles};
pub use perturb::{
    ADVERSARIAL_CLOCKS_MS, ADVERSARIAL_RNG_SEEDS, ADVERSARIAL_TZ_OFFSETS, PerturbationConfig,
    PerturbationReport, run_perturbation_sweep,
};
pub use protocol::{EffectRule, ProtocolOracle, check_effect_rules};
pub use report::{Finding, Severity, SourceSpan, VerifyReport};
pub use retention::{
    GrowingRetainer, PathStats, RetainerHistogram, RetentionConfig, RetentionReport,
    check_retention, check_retention_with_args,
};
pub use scenario::{CodeSpec, Expect, HostConfig, HostJournal, Scenario, WitnessArtifact};
pub use seam_rehearsal::{
    SeamRehearsalReport, rehearse_detached_buffer_retention, rehearse_handle_revocation,
    rehearse_typed_slab_roundtrip,
};
pub use shrink::{ddmin_slice, shrink_replay_value};
pub use sim::{
    HostScript, HostScheduleExplorer, ScheduleExploreConfig, ScheduleExploreReport,
    ScheduleStrategy, ScriptSchedulePolicy, run_host_script,
};
pub use world::{
    CallKey, ExecutionMode, FaultKind, HostModel, HygieneSnapshot, KvHostModel, ResponseHook,
    StatelessHostModel, TestWorld, TrialOptions, TurnRecord,
};
