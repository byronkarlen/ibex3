//! Invariant-driven single-fault capability site sweep (`LLP 0018.002 §2.3`).
//!
//! Discovers all `CallKey` invocations on a clean baseline run, injects single faults at each site,
//! and classifies outcomes against an **explicit user-supplied state invariant** (`InvariantViolated`,
//! `UnhandledRejection`, `Propagated`, `Handled`, or advisory `Info`-only `UnclassifiedStateDiff`
//! when no explicit invariant is provided — zero false-positive transaction errors!).
//!
//! @ref LLP 0018.002#23-invariant-driven-fault-site-sweep-cratesibex-verifysrcfault_sweeprs — FaultSiteSweep

use crate::report::{Finding, SourceSpan};
use crate::scenario::WitnessArtifact;
use crate::world::{CallKey, FaultKind, TestWorld, TrialOptions, TurnRecord};
use crate::verify_rt::{FifoSchedulePolicy, JsonValue, ReplayValue, TurnError};
use ibex_vm::inspect_hooks::ResolvedFrame;
use std::collections::HashMap;

/// Outcome classification for injecting a fault at one capability call site.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FaultSiteClassification {
    /// Turn threw/rejected cleanly and user state invariant held.
    Propagated,
    /// Turn recovered cleanly and user state invariant held.
    Handled,
    /// Fault triggered an unhandled Promise rejection (`Error`).
    UnhandledRejection,
    /// Fault left the top-level promise permanently hung (`Error`).
    HungPromise,
    /// Fault triggered a VM stop (`OutOfFuel` retry loop, `OutOfMemory`, etc., `Error`).
    RuntimeStop(String),
    /// Fault violated the explicit user-supplied state invariant (`Error`).
    InvariantViolated(String),
    /// No explicit invariant was supplied and `host_state` differed from both initial and baseline
    /// success states — reported strictly as advisory `Info` (never a false-positive `Error`).
    UnclassifiedStateDiff,
}

impl FaultSiteClassification {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Propagated => "propagated",
            Self::Handled => "handled",
            Self::UnhandledRejection => "unhandled_rejection",
            Self::HungPromise => "hung_promise",
            Self::RuntimeStop(_) => "runtime_stop",
            Self::InvariantViolated(_) => "invariant_violated",
            Self::UnclassifiedStateDiff => "unclassified_state_diff",
        }
    }
}

/// Per-site outcome row from [`run_fault_sweep`].
#[derive(Clone, Debug)]
pub struct FaultSiteResult {
    pub call_key: CallKey,
    pub span: Option<SourceSpan>,
    pub stack: Vec<ResolvedFrame>,
    pub classification: FaultSiteClassification,
    pub host_state: ReplayValue,
    pub witness: Option<WitnessArtifact>,
}

/// Configuration for [`run_fault_sweep`].
#[derive(Clone, Debug)]
pub struct FaultSweepConfig {
    pub fault_kind: FaultKind,
    /// Optional filter restricting which tools receive injected faults (`empty` = all tools).
    pub only_tools: Vec<String>,
}

impl Default for FaultSweepConfig {
    fn default() -> Self {
        Self {
            fault_kind: FaultKind::Error("INJECTED_FAULT".into()),
            only_tools: Vec::new(),
        }
    }
}

/// Aggregate result of [`run_fault_sweep`].
#[derive(Clone, Debug)]
pub struct FaultSweepReport {
    pub sites_tested: usize,
    pub total_fuel: u64,
    pub sites: Vec<FaultSiteResult>,
    pub findings: Vec<Finding>,
}

/// Optional state invariant predicate: `(initial_host_state, after_fault_state, record)`.
pub type StateInvariantFn<'a> =
    &'a dyn Fn(&ReplayValue, &ReplayValue, &TurnRecord) -> Result<(), String>;

/// Run a clean baseline trial to discover all `CallKey`s, then inject `cfg.fault_kind` at each
/// site individually in fresh `TestWorld` trials.
pub fn run_fault_sweep(
    world: &TestWorld,
    cfg: &FaultSweepConfig,
    state_invariant: Option<StateInvariantFn<'_>>,
) -> Result<FaultSweepReport, String> {
    let initial_state = world.host_model().state_snapshot();
    let baseline = world.run_trial()?;
    let mut total_fuel = baseline.report.fuel_spent;
    if !baseline.report.ok {
        return Err(format!(
            "fault sweep baseline failed (refusing silent 0-site pass): {}",
            baseline
                .report
                .error
                .as_ref()
                .map(TurnError::summary)
                .unwrap_or_else(|| "unknown error".into())
        ));
    }
    let baseline_state = baseline.host_state.clone();

    // Build stable CallKey list from baseline calls.
    let mut occ_counts: HashMap<String, u32> = HashMap::new();
    let mut discovered: Vec<(CallKey, Vec<ResolvedFrame>)> = Vec::new();
    for call in &baseline.report.tool_calls {
        let occ = occ_counts.entry(call.tool.clone()).or_insert(0);
        let key = CallKey::new(call.tool.clone(), *occ);
        *occ = occ.saturating_add(1);
        if cfg.only_tools.is_empty() || cfg.only_tools.contains(&call.tool) {
            discovered.push((key, call.stack.clone()));
        }
    }

    let mut sites = Vec::with_capacity(discovered.len());
    let mut findings = Vec::new();

    for (key, call_stack) in discovered {
        let mut faults = HashMap::new();
        faults.insert(key.clone(), cfg.fault_kind.clone());
        let mut policy = FifoSchedulePolicy;
        // When injecting FaultKind::EmptyResult (null), disable ToolMeta.output_schema enforcement
        // so the guest code itself receives null instead of the mock-drift guard short-circuiting it.
        let validate_outputs = !matches!(cfg.fault_kind, FaultKind::EmptyResult);
        let rec = world.run_trial_with_options(
            TrialOptions {
                faults,
                validate_outputs,
                ..TrialOptions::default()
            },
            &mut policy,
        )?;
        total_fuel = total_fuel.saturating_add(rec.report.fuel_spent);

        let span = call_stack.last().and_then(SourceSpan::from_frame);
        let witness = WitnessArtifact {
            scenario: world.scenario(),
            journal: rec.journal.clone(),
            expect: None,
        };

        let classification = if !rec.hygiene.unhandled_rejections.is_empty()
            || rec.hygiene.unhandled_rejections_overflow > 0
        {
            FaultSiteClassification::UnhandledRejection
        } else if rec.hygiene.hung_top_level_promise {
            FaultSiteClassification::HungPromise
        } else if let Some(TurnError::Stop(ref ctx)) = rec.report.error {
            FaultSiteClassification::RuntimeStop(ctx.reason.as_str().to_owned())
        } else if let Some(inv) = state_invariant {
            match inv(&initial_state, &rec.host_state, &rec) {
                Ok(()) => {
                    if rec.report.ok {
                        FaultSiteClassification::Handled
                    } else {
                        FaultSiteClassification::Propagated
                    }
                }
                Err(msg) => FaultSiteClassification::InvariantViolated(msg),
            }
        } else if rec.host_state != initial_state && rec.host_state != baseline_state {
            FaultSiteClassification::UnclassifiedStateDiff
        } else if rec.report.ok {
            FaultSiteClassification::Handled
        } else {
            FaultSiteClassification::Propagated
        };

        match &classification {
            FaultSiteClassification::UnhandledRejection => {
                findings.push(
                    Finding::error(
                        "fault_sweep",
                        "FAULT_UNHANDLED_REJECTION",
                        format!(
                            "fault at {}#{} caused an unhandled Promise rejection",
                            key.tool, key.occurrence
                        ),
                    )
                    .with_span(span.clone())
                    .with_stack(call_stack.clone())
                    .with_witness(Some(witness.clone()))
                    .with_details(JsonValue::object([
                        ("tool", JsonValue::String(key.tool.clone())),
                        ("occurrence", JsonValue::Number(key.occurrence as f64)),
                        (
                            "classification",
                            JsonValue::String(classification.as_str().into()),
                        ),
                    ])),
                );
            }
            FaultSiteClassification::HungPromise => {
                findings.push(
                    Finding::error(
                        "fault_sweep",
                        "FAULT_HUNG_PROMISE",
                        format!(
                            "fault at {}#{} left the top-level Promise permanently hung",
                            key.tool, key.occurrence
                        ),
                    )
                    .with_span(span.clone())
                    .with_stack(call_stack.clone())
                    .with_witness(Some(witness.clone()))
                    .with_details(JsonValue::object([
                        ("tool", JsonValue::String(key.tool.clone())),
                        ("occurrence", JsonValue::Number(key.occurrence as f64)),
                        (
                            "classification",
                            JsonValue::String(classification.as_str().into()),
                        ),
                    ])),
                );
            }
            FaultSiteClassification::RuntimeStop(reason) => {
                findings.push(
                    Finding::error(
                        "fault_sweep",
                        "FAULT_RUNTIME_STOP",
                        format!(
                            "fault at {}#{} triggered VM stop ({reason}, e.g. retry loop OutOfFuel or OOM)",
                            key.tool, key.occurrence
                        ),
                    )
                    .with_span(span.clone())
                    .with_stack(call_stack.clone())
                    .with_witness(Some(witness.clone()))
                    .with_details(JsonValue::object([
                        ("tool", JsonValue::String(key.tool.clone())),
                        ("occurrence", JsonValue::Number(key.occurrence as f64)),
                        ("stopReason", JsonValue::String(reason.clone())),
                    ])),
                );
            }
            FaultSiteClassification::InvariantViolated(msg) => {
                findings.push(
                    Finding::error(
                        "fault_sweep",
                        "FAULT_INVARIANT_VIOLATED",
                        format!(
                            "fault at {}#{} violated state invariant: {msg}",
                            key.tool, key.occurrence
                        ),
                    )
                    .with_span(span.clone())
                    .with_stack(call_stack.clone())
                    .with_witness(Some(witness.clone()))
                    .with_details(JsonValue::object([
                        ("tool", JsonValue::String(key.tool.clone())),
                        ("occurrence", JsonValue::Number(key.occurrence as f64)),
                        ("reason", JsonValue::String(msg.clone())),
                        ("hostState", rec.host_state.to_json_tagged()),
                    ])),
                );
            }
            FaultSiteClassification::UnclassifiedStateDiff => {
                findings.push(
                    Finding::info(
                        "fault_sweep",
                        "FAULT_UNCLASSIFIED_STATE_DIFF",
                        format!(
                            "advisory: fault at {}#{} left intermediate durable state (supply a state invariant to classify)",
                            key.tool, key.occurrence
                        ),
                    )
                    .with_span(span.clone())
                    .with_stack(call_stack.clone())
                    .with_details(JsonValue::object([
                        ("tool", JsonValue::String(key.tool.clone())),
                        ("occurrence", JsonValue::Number(key.occurrence as f64)),
                        ("hostState", rec.host_state.to_json_tagged()),
                    ])),
                );
            }
            FaultSiteClassification::Handled | FaultSiteClassification::Propagated => {}
        }

        sites.push(FaultSiteResult {
            call_key: key,
            span,
            stack: call_stack,
            classification,
            host_state: rec.host_state,
            witness: Some(witness),
        });
    }

    Ok(FaultSweepReport {
        sites_tested: sites.len(),
        total_fuel,
        sites,
        findings,
    })
}
