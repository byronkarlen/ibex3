//! Deterministic cost-envelope & geometric asymptotic scaling driver (`LLP 0018.001 §2.4`).
//!
//! Strictly refuses boundary-instrumented `.ibc` builds (`LLP 0018.004 §1`), enforces version-pinned
//! `fuel_spent`, per-tool `CapInvoke` (N+1 query detection), `charged_bytes`, `minor_gcs`, and
//! advisory `SHAPE_FLAG_DICT` decay diagnostics, and attributes super-linear fuel growth directly
//! via `ibex_inspect::Profiler` `.folded` stack diffs.
//!
//! @ref LLP 0018.001#24-deterministic-cost-envelope-driver-cratesibex-verifysrccostrs — CostEnvelopeChecker & geometric scaling attribution

use crate::report::Finding;
use crate::world::{TestWorld, TrialOptions, TurnRecord};
use crate::verify_rt::{FifoSchedulePolicy, JsonValue, ReplayValue};
use std::collections::BTreeMap;

/// Declared asymptotic upper bound checked by [`check_scaling`].
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ComplexityClass {
    O1,
    ON,
    ONLogN,
    ON2,
}

impl ComplexityClass {
    pub const fn max_exponent(self) -> f64 {
        match self {
            Self::O1 => 0.35,
            Self::ON => 1.35,
            Self::ONLogN => 1.45,
            Self::ON2 => 2.35,
        }
    }

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::O1 => "O(1)",
            Self::ON => "O(N)",
            Self::ONLogN => "O(N log N)",
            Self::ON2 => "O(N^2)",
        }
    }

    pub fn from_str_opt(s: &str) -> Option<Self> {
        match s.to_ascii_lowercase().as_str() {
            "o1" | "o(1)" => Some(Self::O1),
            "on" | "o(n)" => Some(Self::ON),
            "onlogn" | "o(nlogn)" | "o(n log n)" => Some(Self::ONLogN),
            "on2" | "o(n2)" | "o(n^2)" => Some(Self::ON2),
            _ => None,
        }
    }
}

/// Absolute deterministic cost ceilings checked on one uninstrumented [`TurnRecord`].
#[derive(Clone, Debug, Default)]
pub struct CostEnvelopeConfig {
    pub max_fuel: Option<u64>,
    /// Per-tool invocation ceiling (N+1 query detector), e.g. `("kv_get", 2)`.
    pub max_cap_calls: BTreeMap<String, u32>,
    pub max_charged_bytes: Option<usize>,
    pub max_minor_gcs: Option<u64>,
    /// Emit advisory `Warning` (`COST_SHAPE_DICT_DECAY`) when dictionary-mode shapes are created.
    pub warn_on_dict_shape_decay: bool,
    /// Optional baseline dictionary-mode shape count to subtract (default `0`).
    pub baseline_dict_shapes: usize,
}

/// Evaluate deterministic cost ceilings on `record`. Refuses boundary-instrumented worlds.
pub fn check_cost_envelope(
    world: &TestWorld,
    record: &TurnRecord,
    cfg: &CostEnvelopeConfig,
) -> Result<Vec<Finding>, String> {
    if world.is_boundary_instrumented() {
        return Err(
            "COST_INSTRUMENTED_BUILD_REFUSED: cost envelopes must run on uninstrumented .ibc builds (not --check-boundaries)"
                .into(),
        );
    }
    let mut findings = Vec::new();

    if let Some(limit) = cfg.max_fuel
        && record.report.fuel_spent > limit
    {
        findings.push(
            Finding::error(
                "cost",
                "COST_FUEL_EXCEEDED",
                format!(
                    "fuel_spent {} exceeded ceiling {} (ibc_sha256={})",
                    record.report.fuel_spent,
                    limit,
                    world.ibc_sha256()
                ),
            )
            .with_details(JsonValue::object([
                ("fuelSpent", JsonValue::Number(record.report.fuel_spent as f64)),
                ("maxFuel", JsonValue::Number(limit as f64)),
                ("ibcSha256", JsonValue::String(world.ibc_sha256().into())),
            ])),
        );
    }

    if !cfg.max_cap_calls.is_empty() {
        let mut counts: BTreeMap<String, u32> = BTreeMap::new();
        for call in &record.report.tool_calls {
            *counts.entry(call.tool.clone()).or_insert(0) += 1;
        }
        for (tool, &limit) in &cfg.max_cap_calls {
            let actual = counts.get(tool).copied().unwrap_or(0);
            if actual > limit {
                let first_stack = record
                    .report
                    .tool_calls
                    .iter()
                    .find(|c| &c.tool == tool)
                    .map(|c| c.stack.clone())
                    .unwrap_or_default();
                findings.push(
                    Finding::error(
                        "cost",
                        "COST_CAP_CALLS_EXCEEDED",
                        format!(
                            "tool '{tool}' called {actual} times, exceeding ceiling {limit} (potential N+1 query)"
                        ),
                    )
                    .with_stack(first_stack)
                    .with_details(JsonValue::object([
                        ("tool", JsonValue::String(tool.clone())),
                        ("actualCalls", JsonValue::Number(actual as f64)),
                        ("maxCalls", JsonValue::Number(limit as f64)),
                    ])),
                );
            }
        }
    }

    if let Some(limit) = cfg.max_charged_bytes
        && record.charged_bytes > limit
    {
        findings.push(
            Finding::error(
                "cost",
                "COST_CHARGED_BYTES_EXCEEDED",
                format!(
                    "charged_bytes {} exceeded ceiling {}",
                    record.charged_bytes, limit
                ),
            )
            .with_details(JsonValue::object([
                ("chargedBytes", JsonValue::Number(record.charged_bytes as f64)),
                ("maxChargedBytes", JsonValue::Number(limit as f64)),
            ])),
        );
    }

    if let Some(limit) = cfg.max_minor_gcs
        && record.minor_gcs > limit
    {
        findings.push(
            Finding::error(
                "cost",
                "COST_MINOR_GCS_EXCEEDED",
                format!("minor_gcs {} exceeded ceiling {}", record.minor_gcs, limit),
            )
            .with_details(JsonValue::object([
                ("minorGcs", JsonValue::Number(record.minor_gcs as f64)),
                ("maxMinorGcs", JsonValue::Number(limit as f64)),
            ])),
        );
    }

    if cfg.warn_on_dict_shape_decay && record.dict_mode_shapes > cfg.baseline_dict_shapes {
        let added = record.dict_mode_shapes - cfg.baseline_dict_shapes;
        findings.push(
            Finding::warning(
                "cost",
                "COST_SHAPE_DICT_DECAY",
                format!(
                    "advisory: {added} dictionary-mode hidden-class shape(s) created (e.g. dynamic delete/megamorphic mutations)"
                ),
            )
            .with_details(JsonValue::object([
                (
                    "dictModeShapes",
                    JsonValue::Number(record.dict_mode_shapes as f64),
                ),
                ("addedDictShapes", JsonValue::Number(added as f64)),
            ])),
        );
    }

    Ok(findings)
}

/// Configuration for geometric scaling complexity checks ([`check_scaling`]).
#[derive(Clone, Debug)]
pub struct ScalingConfig {
    pub sizes: Vec<usize>,
    pub expected_fuel: ComplexityClass,
    pub expected_cap_calls: Option<ComplexityClass>,
}

impl Default for ScalingConfig {
    fn default() -> Self {
        Self {
            sizes: vec![16, 32, 64, 128, 256],
            expected_fuel: ComplexityClass::ONLogN,
            expected_cap_calls: None,
        }
    }
}

/// Single measured data point from [`check_scaling`].
#[derive(Clone, Debug)]
pub struct ScalingSample {
    pub size: usize,
    pub fuel_spent: u64,
    pub cap_calls: usize,
}

/// Summary of geometric asymptotic scaling runs + profiler attribution.
#[derive(Clone, Debug)]
pub struct ScalingReport {
    pub samples: Vec<ScalingSample>,
    pub fuel_exponent: f64,
    pub cap_calls_exponent: f64,
    pub attributed_hotspot: Option<String>,
    pub findings: Vec<Finding>,
}

/// Fit an empirical log-log scaling exponent over the upper half of `(size, metric)` samples.
fn fit_upper_log_log_slope(points: &[(usize, f64)]) -> f64 {
    if points.len() < 2 {
        return 0.0;
    }
    let start = points.len() / 2;
    let slice = &points[start.min(points.len() - 2)..];
    let has_pos = slice.iter().any(|&(n, y)| n > 0 && y > 0.0);
    if !has_pos {
        return 0.0;
    }
    let has_zero = slice.iter().any(|&(n, y)| n > 0 && y == 0.0);
    let mut xs = Vec::with_capacity(slice.len());
    let mut ys = Vec::with_capacity(slice.len());
    for &(n, y) in slice {
        if n > 0 && (y > 0.0 || (has_zero && y >= 0.0)) {
            xs.push((n as f64).ln());
            ys.push(if has_zero { (y + 1.0).ln() } else { y.ln() });
        }
    }
    if xs.len() < 2 {
        return 0.0;
    }
    let n = xs.len() as f64;
    let mean_x = xs.iter().sum::<f64>() / n;
    let mean_y = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut den = 0.0;
    for (x, y) in xs.iter().zip(ys.iter()) {
        let dx = x - mean_x;
        num += dx * (y - mean_y);
        den += dx * dx;
    }
    if den <= 1e-12 { 0.0 } else { num / den }
}

/// Run geometric workload sizes on `world` (passing `[Number(size)]` as default args) and check
/// empirical log-log exponents for `fuel_spent` and `total_cap_calls`, attributing fuel violations
/// via `ibex_inspect::Profiler` `.folded` stack diffs.
pub fn check_scaling(world: &TestWorld, cfg: &ScalingConfig) -> Result<ScalingReport, String> {
    check_scaling_with_args(world, cfg, |n| {
        vec![ReplayValue::NumberBits((n as f64).to_bits())]
    })
}

/// Variant of [`check_scaling`] with custom argument synthesis for each size `n`.
pub fn check_scaling_with_args(
    world: &TestWorld,
    cfg: &ScalingConfig,
    mut make_args: impl FnMut(usize) -> Vec<ReplayValue>,
) -> Result<ScalingReport, String> {
    if world.is_boundary_instrumented() {
        return Err(
            "COST_INSTRUMENTED_BUILD_REFUSED: scaling checks must run on uninstrumented .ibc builds"
                .into(),
        );
    }
    if matches!(world.code(), crate::scenario::CodeSpec::AgentSnippet { .. }) {
        return Err(
            "COST_SCALING_REQUIRES_MODULE: check_scaling requires a module export (AgentSnippet ignores size arguments)"
                .into(),
        );
    }
    if cfg.sizes.contains(&0) {
        return Err("check_scaling requires strictly positive geometric sizes (> 0)".into());
    }
    let mut sizes = cfg.sizes.clone();
    sizes.sort_unstable();
    sizes.dedup();
    if sizes.len() < 2 {
        return Err("check_scaling requires at least 2 distinct positive geometric sizes".into());
    }

    let mut samples = Vec::with_capacity(sizes.len());
    for &n in &sizes {
        let mut policy = FifoSchedulePolicy;
        let rec = world.run_trial_with_options(
            TrialOptions {
                args_override: Some(make_args(n)),
                ..TrialOptions::default()
            },
            &mut policy,
        )?;
        if !rec.report.ok {
            return Err(format!(
                "scaling trial failed at N={n}: {}",
                rec.report
                    .error
                    .as_ref()
                    .map(|e| e.summary())
                    .unwrap_or_else(|| "unknown error".into())
            ));
        }
        samples.push(ScalingSample {
            size: n,
            fuel_spent: rec.report.fuel_spent,
            cap_calls: rec.report.tool_calls.len(),
        });
    }

    let fuel_pts: Vec<(usize, f64)> = samples
        .iter()
        .map(|s| (s.size, s.fuel_spent as f64))
        .collect();
    let cap_pts: Vec<(usize, f64)> = samples
        .iter()
        .map(|s| (s.size, s.cap_calls as f64))
        .collect();
    let fuel_exponent = fit_upper_log_log_slope(&fuel_pts);
    let cap_calls_exponent = fit_upper_log_log_slope(&cap_pts);

    let mut findings = Vec::new();
    let mut attributed_hotspot: Option<String> = None;

    if fuel_exponent > cfg.expected_fuel.max_exponent() {
        // Attach ibex_inspect::Profiler at mid and max sizes and diff `.folded` fuel stacks!
        let mid_idx = sizes.len() / 2;
        let lo_n = sizes[mid_idx.saturating_sub(1)];
        let hi_n = *sizes.last().unwrap();
        let mut p1 = FifoSchedulePolicy;
        let r_lo = world.run_trial_with_options(
            TrialOptions {
                args_override: Some(make_args(lo_n)),
                attach_profiler: true,
                ..TrialOptions::default()
            },
            &mut p1,
        )?;
        let mut p2 = FifoSchedulePolicy;
        let r_hi = world.run_trial_with_options(
            TrialOptions {
                args_override: Some(make_args(hi_n)),
                attach_profiler: true,
                ..TrialOptions::default()
            },
            &mut p2,
        )?;

        if let (Some(f_lo), Some(f_hi)) = (&r_lo.folded_fuel, &r_hi.folded_fuel) {
            let mut best: Option<(String, u64, f64)> = None;
            let size_ratio = (hi_n as f64) / (lo_n.max(1) as f64);
            for (stack, &hi_fuel) in f_hi {
                let lo_fuel = f_lo.get(stack).copied().unwrap_or(0);
                let delta = hi_fuel.saturating_sub(lo_fuel);
                let growth_exp = if lo_fuel > 0 && size_ratio > 1.0 {
                    ((hi_fuel as f64) / (lo_fuel as f64)).ln() / size_ratio.ln()
                } else {
                    fuel_exponent
                };
                let leaf = stack.rsplit(';').next().unwrap_or(stack).to_owned();
                let better = match &best {
                    None => true,
                    Some((_, b_delta, _)) => delta > *b_delta,
                };
                if better && delta > 0 {
                    best = Some((leaf, delta, growth_exp));
                }
            }
            if let Some((leaf, _, _)) = best {
                attributed_hotspot = Some(leaf);
            }
        }

        let hotspot_text = attributed_hotspot
            .as_deref()
            .unwrap_or("<unattributed>");
        findings.push(
            Finding::error(
                "cost",
                "COST_SCALING_EXCEEDED",
                format!(
                    "fuel scaling exponent {:.2} exceeded {} ceiling ({:.2}); hottest frame: {hotspot_text}",
                    fuel_exponent,
                    cfg.expected_fuel.as_str(),
                    cfg.expected_fuel.max_exponent()
                ),
            )
            .with_details(JsonValue::object([
                ("fuelExponent", JsonValue::Number(fuel_exponent)),
                (
                    "expected",
                    JsonValue::String(cfg.expected_fuel.as_str().into()),
                ),
                (
                    "hotspot",
                    JsonValue::String(hotspot_text.to_owned()),
                ),
                (
                    "samples",
                    JsonValue::Array(
                        samples
                            .iter()
                            .map(|s| {
                                JsonValue::object([
                                    ("n", JsonValue::Number(s.size as f64)),
                                    ("fuel", JsonValue::Number(s.fuel_spent as f64)),
                                    ("capCalls", JsonValue::Number(s.cap_calls as f64)),
                                ])
                            })
                            .collect(),
                    ),
                ),
            ])),
        );
    }

    if let Some(expected_caps) = cfg.expected_cap_calls
        && cap_calls_exponent > expected_caps.max_exponent()
    {
        findings.push(
            Finding::error(
                "cost",
                "COST_CAP_SCALING_EXCEEDED",
                format!(
                    "capability call scaling exponent {:.2} exceeded {} ceiling ({:.2})",
                    cap_calls_exponent,
                    expected_caps.as_str(),
                    expected_caps.max_exponent()
                ),
            )
            .with_details(JsonValue::object([
                ("capCallsExponent", JsonValue::Number(cap_calls_exponent)),
                (
                    "expected",
                    JsonValue::String(expected_caps.as_str().into()),
                ),
            ])),
        );
    }

    Ok(ScalingReport {
        samples,
        fuel_exponent,
        cap_calls_exponent,
        attributed_hotspot,
        findings,
    })
}
