//! Calendar, timezone & RNG hidden-input perturbation sweep (`LLP 0018.002 §2.5`).
//!
//! Re-runs a scenario across adversarial clocks, timezones, and RNG seeds; on divergence,
//! attributes `HIDDEN_INPUT_DEPENDENCE` at the **first differing observable** (`CapInvoke` with
//! captured JS stack, return value, or throw) alongside the preceding `ClockRead` / `RngDraw`
//! journal event indices and values.
//!
//! @ref LLP 0018.002#25-calendar--hidden-input-perturbation-cratesibex-verifysrcperturbrs — PerturbationSweep

use crate::report::{Finding, SourceSpan};
use crate::scenario::WitnessArtifact;
use crate::world::{TestWorld, TrialOptions, TurnRecord};
use crate::verify_rt::{FifoSchedulePolicy, JsonValue, ReplayEvent, TurnError};
use ibex_vm::inspect_hooks::ResolvedFrame;

/// Canonical adversarial UTC epoch milliseconds (`LLP 0018.002 §2.5`).
pub const ADVERSARIAL_CLOCKS_MS: &[(&str, i64)] = &[
    ("epoch_0", 0),
    ("pre_1970", -86_400_000),
    ("leap_2024_02_29", 1_709_251_199_999),
    ("non_leap_2025_02_28", 1_740_787_199_999),
    ("month_end_2026_01_31", 1_769_903_999_999),
    ("year_end_2026_12_31", 1_798_761_599_999),
    ("y2038_overflow", 2_147_483_648_000),
];

/// Canonical adversarial timezone offsets east of UTC in minutes.
pub const ADVERSARIAL_TZ_OFFSETS: &[i32] = &[-720, -480, -300, 0, 330, 540, 840];

/// Canonical distinct RNG seeds.
pub const ADVERSARIAL_RNG_SEEDS: &[u64] = &[
    0x0000_0000_0000_0001,
    0x1234_5678_9abc_def0,
    0xfedc_ba98_7654_3210,
];

/// Configuration for [`run_perturbation_sweep`].
#[derive(Clone, Debug)]
pub struct PerturbationConfig {
    pub sweep_clocks: bool,
    pub sweep_timezones: bool,
    pub sweep_rng_seeds: bool,
    pub custom_clocks: Vec<(String, i64)>,
    pub custom_tzs: Vec<i32>,
    pub custom_seeds: Vec<u64>,
}

impl Default for PerturbationConfig {
    fn default() -> Self {
        Self {
            sweep_clocks: true,
            sweep_timezones: true,
            sweep_rng_seeds: true,
            custom_clocks: Vec::new(),
            custom_tzs: Vec::new(),
            custom_seeds: Vec::new(),
        }
    }
}

/// Summary of [`run_perturbation_sweep`].
#[derive(Clone, Debug)]
pub struct PerturbationReport {
    pub trials_run: usize,
    pub total_fuel: u64,
    pub findings: Vec<Finding>,
}

fn find_first_divergence_observable(
    base: &TurnRecord,
    alt: &TurnRecord,
) -> Option<(String, Option<u64>, Vec<ResolvedFrame>)> {
    // 1. Compare ordered CapInvoke transcripts first for pinpoint stack attribution!
    let n = base.report.tool_calls.len().min(alt.report.tool_calls.len());
    for i in 0..n {
        let a = &base.report.tool_calls[i];
        let b = &alt.report.tool_calls[i];
        if a.tool != b.tool || a.args != b.args || a.ok != b.ok {
            return Some((
                format!(
                    "first differing CapInvoke at index {i}: baseline={}({:?}) vs perturbed={}({:?})",
                    a.tool, a.args, b.tool, b.args
                ),
                Some(b.seq),
                b.stack.clone(),
            ));
        }
    }
    if base.report.tool_calls.len() != alt.report.tool_calls.len() {
        let extra = alt
            .report
            .tool_calls
            .get(n)
            .or_else(|| base.report.tool_calls.get(n));
        let stack = extra.map(|c| c.stack.clone()).unwrap_or_default();
        let seq = extra.map(|c| c.seq);
        return Some((
            format!(
                "differing CapInvoke count: baseline={} vs perturbed={}",
                base.report.tool_calls.len(),
                alt.report.tool_calls.len()
            ),
            seq,
            stack,
        ));
    }

    // 2. Compare ok / error throw status and semantic error identity.
    if base.report.ok != alt.report.ok {
        let err_stack = match alt.report.error.as_ref().or(base.report.error.as_ref()) {
            Some(TurnError::Thrown(rep)) => rep.vm_frames.clone(),
            Some(TurnError::Stop(ctx)) => ctx.frames.clone(),
            _ => Vec::new(),
        };
        let detail = alt
            .report
            .error
            .as_ref()
            .or(base.report.error.as_ref())
            .map(TurnError::summary)
            .unwrap_or_else(|| "status mismatch".into());
        return Some((
            format!(
                "turn status diverged (baseline ok={}, perturbed ok={}): {detail}",
                base.report.ok, alt.report.ok
            ),
            None,
            err_stack,
        ));
    } else if !base.report.ok {
        let base_sem = base
            .report
            .error
            .as_ref()
            .map(crate::diff::semantic_error_identity);
        let alt_sem = alt
            .report
            .error
            .as_ref()
            .map(crate::diff::semantic_error_identity);
        if base_sem != alt_sem {
            let err_stack = match alt.report.error.as_ref().or(base.report.error.as_ref()) {
                Some(TurnError::Thrown(rep)) => rep.vm_frames.clone(),
                Some(TurnError::Stop(ctx)) => ctx.frames.clone(),
                _ => Vec::new(),
            };
            return Some((
                format!(
                    "thrown/stop error diverged: baseline={:?} vs perturbed={:?}",
                    base.report.error.as_ref().map(TurnError::summary),
                    alt.report.error.as_ref().map(TurnError::summary),
                ),
                None,
                err_stack,
            ));
        }
    }

    // 3. Compare final return ReplayValue (fail closed if unrepresentable, e.g. Date/Error/cycle)
    //    and durable host state.
    if base.report.ok
        && (base.result_capture_error.is_some() || alt.result_capture_error.is_some())
    {
        if base.report.result_summary != alt.report.result_summary {
            return Some((
                format!(
                    "unrepresentable return summary diverged: baseline={:?} vs perturbed={:?}",
                    base.report.result_summary, alt.report.result_summary
                ),
                None,
                Vec::new(),
            ));
        }
        return Some((
            format!(
                "return value could not be serialized losslessly for invariance check (baseline={:?}, perturbed={:?})",
                base.result_capture_error, alt.result_capture_error
            ),
            None,
            Vec::new(),
        ));
    }
    if base.report.result_replay != alt.report.result_replay {
        return Some((
            format!(
                "return value diverged: baseline={:?} vs perturbed={:?}",
                base.report.result_replay, alt.report.result_replay
            ),
            None,
            Vec::new(),
        ));
    }
    if base.host_state != alt.host_state {
        return Some((
            format!(
                "durable host state diverged: baseline={:?} vs perturbed={:?}",
                base.host_state, alt.host_state
            ),
            None,
            Vec::new(),
        ));
    }
    None
}

fn collect_preceding_hidden_reads(
    events: &[ReplayEvent],
    before_cap_seq: Option<u64>,
) -> (Vec<JsonValue>, Vec<JsonValue>) {
    let mut clock_reads = Vec::new();
    let mut rng_draws = Vec::new();
    for (idx, ev) in events.iter().enumerate() {
        match ev {
            ReplayEvent::CapInvoke { seq, .. } if Some(*seq) == before_cap_seq => break,
            ReplayEvent::ClockRead { now_ms } => {
                clock_reads.push(JsonValue::object([
                    ("eventIndex", JsonValue::Number(idx as f64)),
                    ("nowMs", JsonValue::Number(*now_ms as f64)),
                ]));
            }
            ReplayEvent::RngDraw { word } => {
                rng_draws.push(JsonValue::object([
                    ("eventIndex", JsonValue::Number(idx as f64)),
                    ("word", JsonValue::String(word.to_string())),
                ]));
            }
            _ => {}
        }
    }
    (clock_reads, rng_draws)
}

/// Sweep adversarial clocks, timezones, and RNG seeds on `world` to expose hidden input
/// dependencies (`HIDDEN_INPUT_DEPENDENCE`).
pub fn run_perturbation_sweep(
    world: &TestWorld,
    cfg: &PerturbationConfig,
) -> Result<PerturbationReport, String> {
    let base_cfg = world.host_config().clone();
    let baseline = world.run_trial()?;
    let mut trials_run = 1usize;
    let mut total_fuel = baseline.report.fuel_spent;
    let mut findings = Vec::new();

    let mut cases: Vec<(String, crate::scenario::HostConfig)> = Vec::new();
    if cfg.sweep_clocks {
        for &(label, ms) in ADVERSARIAL_CLOCKS_MS {
            if ms != base_cfg.initial_now_ms {
                let mut c = base_cfg.clone();
                c.initial_now_ms = ms;
                cases.push((format!("clock:{label}({ms})"), c));
            }
        }
        for (label, ms) in &cfg.custom_clocks {
            let mut c = base_cfg.clone();
            c.initial_now_ms = *ms;
            cases.push((format!("clock:{label}({ms})"), c));
        }
    }
    if cfg.sweep_timezones {
        let tzs = if cfg.custom_tzs.is_empty() {
            ADVERSARIAL_TZ_OFFSETS.to_vec()
        } else {
            cfg.custom_tzs.clone()
        };
        for tz in tzs {
            if tz != base_cfg.tz_offset_minutes {
                let mut c = base_cfg.clone();
                c.tz_offset_minutes = tz;
                cases.push((format!("tz:{tz}m"), c));
            }
        }
    }
    if cfg.sweep_rng_seeds {
        let seeds = if cfg.custom_seeds.is_empty() {
            ADVERSARIAL_RNG_SEEDS.to_vec()
        } else {
            cfg.custom_seeds.clone()
        };
        for s in seeds {
            if s != base_cfg.rng_seed {
                let mut c = base_cfg.clone();
                c.rng_seed = s;
                cases.push((format!("rng:{s}"), c));
            }
        }
    }

    for (label, alt_cfg) in cases {
        let mut policy = FifoSchedulePolicy;
        let alt = world.run_trial_with_options(
            TrialOptions {
                host_config: Some(alt_cfg.clone()),
                ..TrialOptions::default()
            },
            &mut policy,
        )?;
        trials_run += 1;
        total_fuel = total_fuel.saturating_add(alt.report.fuel_spent);

        if let Some((reason, cap_seq, stack)) = find_first_divergence_observable(&baseline, &alt) {
            let (clock_reads, rng_draws) =
                collect_preceding_hidden_reads(&alt.journal.events, cap_seq);
            let span = stack.last().and_then(SourceSpan::from_frame);
            let mut scenario = world.scenario();
            scenario.host_config = alt_cfg;
            let witness = WitnessArtifact {
                scenario,
                journal: alt.journal.clone(),
                expect: None,
            };
            findings.push(
                Finding::error(
                    "perturb",
                    "HIDDEN_INPUT_DEPENDENCE",
                    format!(
                        "perturbation [{label}] changed outcome: {reason} (preceding ClockReads={}, RngDraws={})",
                        clock_reads.len(),
                        rng_draws.len()
                    ),
                )
                .with_span(span)
                .with_stack(stack)
                .with_witness(Some(witness))
                .with_details(JsonValue::object([
                    ("perturbation", JsonValue::String(label)),
                    ("clockReads", JsonValue::Array(clock_reads)),
                    ("rngDraws", JsonValue::Array(rng_draws)),
                ])),
            );
        }
    }

    Ok(PerturbationReport {
        trials_run,
        total_fuel,
        findings,
    })
}
