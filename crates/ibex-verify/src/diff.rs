//! Sound twin behavioral diff engine (`LLP 0018.003 §2.1`).
//!
//! Runs `old_world` and `new_world` in separate fresh `RealmTemplate`s against independently
//! cloned `HostModel` instances (or a verified pure-only `PureReplay` corpus — never a hybrid
//! `HostModelFallback`!), diffs canonicalized outputs, errors, ordered capability transcripts,
//! durable host state, and hygiene, and locates the exact first diverging `CapInvoke` in O(1)
//! pass using per-call captured `Vec<ResolvedFrame>` stacks.
//!
//! @ref LLP 0018.003#21-sound-twin-behavioral-diff-cratesibex-verifysrcdiffrs — BehavioralDiffer & O(1)-pass FirstDivergence

use crate::hygiene::{HygieneConfig, check_quiescence};
use crate::report::{Finding, SourceSpan};
use crate::scenario::{HostJournal, Scenario};
use crate::world::{ExecutionMode, TestWorld, TrialOptions, TurnRecord};
use crate::verify_rt::{EffectClass, FifoSchedulePolicy, JsonValue, ReplayValue, ToolCallRecord, TurnError};
use ibex_vm::inspect_hooks::ResolvedFrame;
use std::collections::HashSet;

/// Stack-frame-independent semantic error identity so identical throwing code across different
/// filenames or shifted line numbers compares equal (`LLP 0018.003 §2.1`).
pub(crate) fn semantic_error_identity(err: &TurnError) -> String {
    match err {
        TurnError::Thrown(rep) => format!(
            "thrown|brand={}|code={}|reason={}|summary={}",
            rep.cap_denied_branded,
            rep.code.as_deref().unwrap_or(""),
            rep.cap_reason.as_deref().unwrap_or(""),
            rep.summary,
        ),
        TurnError::Stop(ctx) => format!("stop|reason={}", ctx.reason.as_str()),
        TurnError::Compile(ce) => format!("compile|{ce}"),
        TurnError::UnhandledRejections { reports, overflow } => {
            let mut parts: Vec<String> = reports
                .iter()
                .map(|r| {
                    format!(
                        "{}:{}:{}",
                        r.cap_denied_branded,
                        r.code.as_deref().unwrap_or(""),
                        r.summary
                    )
                })
                .collect();
            parts.sort();
            format!("unhandled|overflow={overflow}|{}", parts.join(";"))
        }
        TurnError::Internal(s) => format!("internal|{s}"),
    }
}

/// Normalization & comparison policy for [`diff_worlds`].
#[derive(Clone, Debug)]
pub struct DiffPolicy {
    /// Sort object keys canonically before comparing `ReplayValue`s (default `true`).
    pub canonicalize_object_keys: bool,
    /// JSON paths ignored during value diffing (e.g. `"$.meta.requestId"`, `"$.timestamp"`).
    pub ignore_paths: Vec<String>,
    /// Treat `NaN` == `NaN` when comparing numbers (default `true`).
    pub nan_equal: bool,
    /// Treat `-0.0` == `+0.0` when comparing numbers (default `false`: distinguishes `-0`).
    pub ignore_neg_zero: bool,
    /// When `true`, compares `Pure`/`Read` capability calls as multisets while ALWAYS comparing
    /// `Idempotent`/`Effect` calls in exact order (default `false`).
    pub ignore_read_call_order: bool,
    /// Advisory fuel-regression warning ratio (default `2.0`; suppressed automatically if either
    /// build is `--check-boundaries` instrumented).
    pub fuel_warn_ratio: f64,
    /// Also diff post-turn quiescence hygiene findings (default `true`).
    pub check_hygiene: bool,
    pub hygiene_config: HygieneConfig,
}

impl Default for DiffPolicy {
    fn default() -> Self {
        Self {
            canonicalize_object_keys: true,
            ignore_paths: Vec::new(),
            nan_equal: true,
            ignore_neg_zero: false,
            ignore_read_call_order: false,
            fuel_warn_ratio: 2.0,
            check_hygiene: true,
            hygiene_config: HygieneConfig::default(),
        }
    }
}

/// Exact first diverging capability call located in a single linear pass (`LLP 0018.003 §2.1`).
#[derive(Clone, Debug)]
pub struct FirstDivergence {
    pub call_index: usize,
    pub old_call: Option<ToolCallRecord>,
    pub new_call: Option<ToolCallRecord>,
    pub old_stack: Vec<ResolvedFrame>,
    pub new_stack: Vec<ResolvedFrame>,
    pub reason: String,
}

/// Diff outcome for one scenario.
#[derive(Clone, Debug)]
pub struct ScenarioDiff {
    pub scenario_index: usize,
    pub equivalent: bool,
    pub value_diffs: Vec<String>,
    pub host_state_diffs: Vec<String>,
    pub first_divergence: Option<FirstDivergence>,
    pub old_fuel: u64,
    pub new_fuel: u64,
    pub findings: Vec<Finding>,
}

/// Aggregate twin behavioral diff report across all scenarios.
#[derive(Clone, Debug)]
pub struct DiffReport {
    pub scenarios_run: usize,
    pub equivalent_count: usize,
    pub diverged_count: usize,
    pub scenario_diffs: Vec<ScenarioDiff>,
    pub findings: Vec<Finding>,
}

/// Normalize a `ReplayValue` according to `policy` (canonical key sorting + ignored paths)
/// rooted at `"$"`.
pub fn normalize_replay_value(val: &ReplayValue, policy: &DiffPolicy) -> ReplayValue {
    normalize_replay_value_at(val, "$", policy)
}

/// Normalize a `ReplayValue` rooted at an arbitrary path prefix (`"$"`, `"$host"`, `"$call"`).
pub fn normalize_replay_value_at(
    val: &ReplayValue,
    root: &str,
    policy: &DiffPolicy,
) -> ReplayValue {
    let ignore: HashSet<&str> = policy.ignore_paths.iter().map(String::as_str).collect();
    normalize_inner(val, root, policy, &ignore)
}

fn normalize_inner(
    val: &ReplayValue,
    path: &str,
    policy: &DiffPolicy,
    ignore: &HashSet<&str>,
) -> ReplayValue {
    if ignore.contains(path) {
        return ReplayValue::String("<IGNORED>".into());
    }
    match val {
        ReplayValue::NumberBits(bits) => {
            let n = f64::from_bits(*bits);
            if policy.nan_equal && n.is_nan() {
                ReplayValue::NumberBits(0x7ff8_0000_0000_0000)
            } else if policy.ignore_neg_zero && n == 0.0 {
                ReplayValue::NumberBits(0.0f64.to_bits())
            } else {
                ReplayValue::NumberBits(*bits)
            }
        }
        ReplayValue::Array(items) => ReplayValue::Array(
            items
                .iter()
                .enumerate()
                .map(|(i, item)| {
                    let child = format!("{path}[{i}]");
                    normalize_inner(item, &child, policy, ignore)
                })
                .collect(),
        ),
        ReplayValue::Object(entries) => {
            let mut out: Vec<(String, ReplayValue)> = entries
                .iter()
                .filter_map(|(k, v)| {
                    let child = format!("{path}.{k}");
                    if ignore.contains(child.as_str()) {
                        None
                    } else {
                        Some((k.clone(), normalize_inner(v, &child, policy, ignore)))
                    }
                })
                .collect();
            if policy.canonicalize_object_keys {
                out.sort_by(|a, b| a.0.cmp(&b.0));
            }
            ReplayValue::Object(out)
        }
        other => other.clone(),
    }
}

/// Produce human-readable JSON-path diffs between two already-normalized `ReplayValue`s
/// (using default policy semantics).
pub fn diff_replay_values(old: &ReplayValue, new: &ReplayValue, path: &str, out: &mut Vec<String>) {
    diff_replay_values_with_policy(old, new, path, &DiffPolicy::default(), out);
}

/// Policy-aware structural diff enforcing `nan_equal` and `canonicalize_object_keys`.
pub fn diff_replay_values_with_policy(
    old: &ReplayValue,
    new: &ReplayValue,
    path: &str,
    policy: &DiffPolicy,
    out: &mut Vec<String>,
) {
    match (old, new) {
        (ReplayValue::NumberBits(a), ReplayValue::NumberBits(b)) => {
            let fa = f64::from_bits(*a);
            let fb = f64::from_bits(*b);
            if fa.is_nan() && fb.is_nan() {
                if !policy.nan_equal {
                    out.push(format!("{path}: NaN != NaN (nan_equal=false)"));
                }
                return;
            }
            if a != b {
                out.push(format!("{path}: {old:?} -> {new:?}"));
            }
            return;
        }
        (ReplayValue::Object(a), ReplayValue::Object(b)) => {
            if !policy.canonicalize_object_keys {
                let a_keys: Vec<&str> = a.iter().map(|(k, _)| k.as_str()).collect();
                let b_keys: Vec<&str> = b.iter().map(|(k, _)| k.as_str()).collect();
                if a_keys != b_keys {
                    out.push(format!(
                        "{path}.<key_order>: {a_keys:?} -> {b_keys:?}"
                    ));
                }
            }
            let mut keys: Vec<&str> = a
                .iter()
                .map(|(k, _)| k.as_str())
                .chain(b.iter().map(|(k, _)| k.as_str()))
                .collect();
            keys.sort();
            keys.dedup();
            for k in keys {
                let va = a.iter().find(|(ak, _)| ak == k).map(|(_, v)| v);
                let vb = b.iter().find(|(bk, _)| bk == k).map(|(_, v)| v);
                let child = format!("{path}.{k}");
                match (va, vb) {
                    (Some(x), Some(y)) => {
                        diff_replay_values_with_policy(x, y, &child, policy, out)
                    }
                    (Some(x), None) => out.push(format!("{child}: removed (was {x:?})")),
                    (None, Some(y)) => out.push(format!("{child}: added ({y:?})")),
                    (None, None) => {}
                }
            }
            return;
        }
        (ReplayValue::Array(a), ReplayValue::Array(b)) => {
            if a.len() != b.len() {
                out.push(format!("{path}.length: {} -> {}", a.len(), b.len()));
            }
            let n = a.len().min(b.len());
            for i in 0..n {
                let child = format!("{path}[{i}]");
                diff_replay_values_with_policy(&a[i], &b[i], &child, policy, out);
            }
            return;
        }
        _ => {}
    }
    if old != new {
        out.push(format!("{path}: {old:?} -> {new:?}"));
    }
}

fn canonical_call_sig(c: &ToolCallRecord, policy: &DiffPolicy) -> (String, ReplayValue, bool) {
    let args = normalize_replay_value_at(&ReplayValue::from_json(&c.args), "$call", policy);
    (c.tool.clone(), args, c.ok)
}

fn split_read_mutation_epochs(
    calls: &[ToolCallRecord],
) -> Vec<(Vec<&ToolCallRecord>, Option<&ToolCallRecord>)> {
    let mut epochs: Vec<(Vec<&ToolCallRecord>, Option<&ToolCallRecord>)> = Vec::new();
    let mut cur_reads: Vec<&ToolCallRecord> = Vec::new();
    for c in calls {
        if matches!(c.effect, EffectClass::Idempotent | EffectClass::Effect) {
            epochs.push((core::mem::take(&mut cur_reads), Some(c)));
        } else {
            cur_reads.push(c);
        }
    }
    epochs.push((cur_reads, None));
    epochs
}

fn find_first_call_divergence(
    old_calls: &[ToolCallRecord],
    new_calls: &[ToolCallRecord],
    policy: &DiffPolicy,
) -> Option<FirstDivergence> {
    if policy.ignore_read_call_order {
        // Partition calls into inter-mutation epochs so reads may reorder ONLY within an epoch,
        // never across an Idempotent / Effect mutation barrier!
        let old_epochs = split_read_mutation_epochs(old_calls);
        let new_epochs = split_read_mutation_epochs(new_calls);
        let common = old_epochs.len().min(new_epochs.len());
        for ep in 0..common {
            let (ref o_reads, o_mut) = old_epochs[ep];
            let (ref n_reads, n_mut) = new_epochs[ep];

            let mut old_r: Vec<(String, String, bool, &ToolCallRecord)> = o_reads
                .iter()
                .map(|&c| {
                    let (t, a, ok) = canonical_call_sig(c, policy);
                    (t, a.to_json_tagged().to_json_string(), ok, c)
                })
                .collect();
            let mut new_r: Vec<(String, String, bool, &ToolCallRecord)> = n_reads
                .iter()
                .map(|&c| {
                    let (t, a, ok) = canonical_call_sig(c, policy);
                    (t, a.to_json_tagged().to_json_string(), ok, c)
                })
                .collect();
            old_r.sort_by(|a, b| (&a.0, &a.1, a.2).cmp(&(&b.0, &b.1, b.2)));
            new_r.sort_by(|a, b| (&a.0, &a.1, a.2).cmp(&(&b.0, &b.1, b.2)));
            let r = old_r.len().min(new_r.len());
            for i in 0..r {
                if (old_r[i].0.as_str(), old_r[i].1.as_str(), old_r[i].2)
                    != (new_r[i].0.as_str(), new_r[i].1.as_str(), new_r[i].2)
                {
                    return Some(FirstDivergence {
                        call_index: i,
                        old_call: Some(old_r[i].3.clone()),
                        new_call: Some(new_r[i].3.clone()),
                        old_stack: old_r[i].3.stack.clone(),
                        new_stack: new_r[i].3.stack.clone(),
                        reason: format!(
                            "epoch #{ep} read call multiset diverged: old={} vs new={}",
                            old_r[i].0, new_r[i].0
                        ),
                    });
                }
            }
            if old_r.len() != new_r.len() {
                let old_c = old_r.get(r).map(|x| x.3.clone());
                let new_c = new_r.get(r).map(|x| x.3.clone());
                return Some(FirstDivergence {
                    call_index: r,
                    old_stack: old_c.as_ref().map(|c| c.stack.clone()).unwrap_or_default(),
                    new_stack: new_c.as_ref().map(|c| c.stack.clone()).unwrap_or_default(),
                    old_call: old_c,
                    new_call: new_c,
                    reason: format!(
                        "epoch #{ep} read call count diverged: old={} vs new={}",
                        old_r.len(),
                        new_r.len()
                    ),
                });
            }

            match (o_mut, n_mut) {
                (Some(om), Some(nm)) => {
                    if canonical_call_sig(om, policy) != canonical_call_sig(nm, policy) {
                        return Some(FirstDivergence {
                            call_index: ep,
                            old_call: Some(om.clone()),
                            new_call: Some(nm.clone()),
                            old_stack: om.stack.clone(),
                            new_stack: nm.stack.clone(),
                            reason: format!(
                                "mutating call #{ep} diverged: old={}({:?}) vs new={}({:?})",
                                om.tool, om.args, nm.tool, nm.args
                            ),
                        });
                    }
                }
                (Some(om), None) => {
                    return Some(FirstDivergence {
                        call_index: ep,
                        old_stack: om.stack.clone(),
                        new_stack: Vec::new(),
                        old_call: Some(om.clone()),
                        new_call: None,
                        reason: format!(
                            "mutating call count diverged: old has extra {}({:?})",
                            om.tool, om.args
                        ),
                    });
                }
                (None, Some(nm)) => {
                    return Some(FirstDivergence {
                        call_index: ep,
                        old_stack: Vec::new(),
                        new_stack: nm.stack.clone(),
                        old_call: None,
                        new_call: Some(nm.clone()),
                        reason: format!(
                            "mutating call count diverged: new has extra {}({:?})",
                            nm.tool, nm.args
                        ),
                    });
                }
                (None, None) => {}
            }
        }
        return None;
    }

    // Strict ordered linear O(1)-pass comparison across all calls.
    let n = old_calls.len().min(new_calls.len());
    for i in 0..n {
        if canonical_call_sig(&old_calls[i], policy) != canonical_call_sig(&new_calls[i], policy) {
            return Some(FirstDivergence {
                call_index: i,
                old_call: Some(old_calls[i].clone()),
                new_call: Some(new_calls[i].clone()),
                old_stack: old_calls[i].stack.clone(),
                new_stack: new_calls[i].stack.clone(),
                reason: format!(
                    "call #{i} diverged: old={}({:?}) vs new={}({:?})",
                    old_calls[i].tool, old_calls[i].args, new_calls[i].tool, new_calls[i].args
                ),
            });
        }
    }
    if old_calls.len() != new_calls.len() {
        let old_c = old_calls.get(n).cloned();
        let new_c = new_calls.get(n).cloned();
        return Some(FirstDivergence {
            call_index: n,
            old_stack: old_c.as_ref().map(|c| c.stack.clone()).unwrap_or_default(),
            new_stack: new_c.as_ref().map(|c| c.stack.clone()).unwrap_or_default(),
            old_call: old_c,
            new_call: new_c,
            reason: format!(
                "call count diverged: old={} vs new={}",
                old_calls.len(),
                new_calls.len()
            ),
        });
    }
    None
}

/// Compare two already-executed [`TurnRecord`]s (shared core for both live-model & pure-corpus diffs).
pub fn compare_turn_records(
    scenario_index: usize,
    old: &TurnRecord,
    new: &TurnRecord,
    policy: &DiffPolicy,
    either_instrumented: bool,
) -> ScenarioDiff {
    let mut findings = Vec::new();
    let mut value_diffs = Vec::new();
    let mut host_state_diffs = Vec::new();

    // 1. Outcome / throw status.
    if old.report.ok != new.report.ok {
        let old_err = old.report.error.as_ref().map(|e| e.summary());
        let new_err = new.report.error.as_ref().map(|e| e.summary());
        findings.push(
            Finding::error(
                "diff",
                "DIFF_STATUS_MISMATCH",
                format!(
                    "scenario #{scenario_index}: status changed (old ok={}, new ok={}; old_err={old_err:?}, new_err={new_err:?})",
                    old.report.ok, new.report.ok
                ),
            )
            .with_details(JsonValue::object([
                ("scenarioIndex", JsonValue::Number(scenario_index as f64)),
                ("oldOk", JsonValue::Bool(old.report.ok)),
                ("newOk", JsonValue::Bool(new.report.ok)),
            ])),
        );
    } else if !old.report.ok {
        let old_sem = old.report.error.as_ref().map(semantic_error_identity);
        let new_sem = new.report.error.as_ref().map(semantic_error_identity);
        if old_sem != new_sem {
            let old_err = old.report.error.as_ref().map(|e| e.summary());
            let new_err = new.report.error.as_ref().map(|e| e.summary());
            findings.push(Finding::error(
                "diff",
                "DIFF_ERROR_MISMATCH",
                format!(
                    "scenario #{scenario_index}: error changed ({old_err:?} -> {new_err:?})"
                ),
            ));
        }
    }

    // 2. Canonicalized return value diff (refuse false pass if either return failed strict capture!).
    if old.report.ok && new.report.ok {
        if old.result_capture_error.is_some() || new.result_capture_error.is_some() {
            findings.push(
                Finding::error(
                    "diff",
                    "DIFF_RESULT_UNREPRESENTABLE",
                    format!(
                        "scenario #{scenario_index}: return value could not be serialized losslessly for diffing (old={:?}, new={:?})",
                        old.result_capture_error, new.result_capture_error
                    ),
                )
                .with_details(JsonValue::object([
                    ("scenarioIndex", JsonValue::Number(scenario_index as f64)),
                    (
                        "oldCaptureError",
                        old.result_capture_error
                            .as_ref()
                            .map_or(JsonValue::Null, |s| JsonValue::String(s.clone())),
                    ),
                    (
                        "newCaptureError",
                        new.result_capture_error
                            .as_ref()
                            .map_or(JsonValue::Null, |s| JsonValue::String(s.clone())),
                    ),
                ])),
            );
        } else {
            let a = old
                .report
                .result_replay
                .as_ref()
                .map(|v| normalize_replay_value(v, policy))
                .unwrap_or(ReplayValue::Undefined);
            let b = new
                .report
                .result_replay
                .as_ref()
                .map(|v| normalize_replay_value(v, policy))
                .unwrap_or(ReplayValue::Undefined);
            diff_replay_values_with_policy(&a, &b, "$", policy, &mut value_diffs);
            if !value_diffs.is_empty() {
                findings.push(
                    Finding::error(
                        "diff",
                        "DIFF_VALUE_MISMATCH",
                        format!(
                            "scenario #{scenario_index}: return value diverged at {}",
                            value_diffs.join("; ")
                        ),
                    )
                    .with_details(JsonValue::object([
                        ("scenarioIndex", JsonValue::Number(scenario_index as f64)),
                        (
                            "diffs",
                            JsonValue::Array(
                                value_diffs.iter().cloned().map(JsonValue::String).collect(),
                            ),
                        ),
                    ])),
                );
            }
        }
    }

    // 3. Durable host state diff.
    let ha = normalize_replay_value_at(&old.host_state, "$host", policy);
    let hb = normalize_replay_value_at(&new.host_state, "$host", policy);
    diff_replay_values_with_policy(&ha, &hb, "$host", policy, &mut host_state_diffs);
    if !host_state_diffs.is_empty() {
        findings.push(
            Finding::error(
                "diff",
                "DIFF_HOST_STATE_MISMATCH",
                format!(
                    "scenario #{scenario_index}: durable host state diverged at {}",
                    host_state_diffs.join("; ")
                ),
            )
            .with_details(JsonValue::object([
                ("scenarioIndex", JsonValue::Number(scenario_index as f64)),
                (
                    "diffs",
                    JsonValue::Array(
                        host_state_diffs
                            .iter()
                            .cloned()
                            .map(JsonValue::String)
                            .collect(),
                    ),
                ),
            ])),
        );
    }

    // 4. O(1)-pass capability call transcript divergence + JS stacks on both old and new.
    let first_divergence =
        find_first_call_divergence(&old.report.tool_calls, &new.report.tool_calls, policy);
    if let Some(ref div) = first_divergence {
        let primary_stack = if !div.new_stack.is_empty() {
            div.new_stack.clone()
        } else {
            div.old_stack.clone()
        };
        let span = primary_stack.last().and_then(SourceSpan::from_frame);
        let fmt_frames = |fs: &[ResolvedFrame]| -> JsonValue {
            JsonValue::Array(
                fs.iter()
                    .map(|f| {
                        JsonValue::String(format!(
                            "{} ({}:{}:{})",
                            f.fn_name, f.source_file, f.line, f.col
                        ))
                    })
                    .collect(),
            )
        };
        findings.push(
            Finding::error(
                "diff",
                "DIFF_CALL_TRANSCRIPT_MISMATCH",
                format!("scenario #{scenario_index}: {}", div.reason),
            )
            .with_span(span)
            .with_stack(primary_stack)
            .with_details(JsonValue::object([
                ("scenarioIndex", JsonValue::Number(scenario_index as f64)),
                ("callIndex", JsonValue::Number(div.call_index as f64)),
                ("oldStack", fmt_frames(&div.old_stack)),
                ("newStack", fmt_frames(&div.new_stack)),
            ])),
        );
    }

    // 5. Turn hygiene regression (new introduced a hygiene error absent in old).
    if policy.check_hygiene {
        let old_hygiene = check_quiescence(old, &policy.hygiene_config);
        let new_hygiene = check_quiescence(new, &policy.hygiene_config);
        let old_codes: HashSet<&str> = old_hygiene.iter().map(|f| f.code.as_str()).collect();
        for nf in new_hygiene {
            if !old_codes.contains(nf.code.as_str()) {
                findings.push(nf);
            }
        }
    }

    // 6. Advisory fuel regression warning (suppressed if either build is boundary-instrumented!).
    if !either_instrumented && policy.fuel_warn_ratio > 0.0 && old.report.fuel_spent > 0 {
        let ratio = (new.report.fuel_spent as f64) / (old.report.fuel_spent as f64);
        if ratio > policy.fuel_warn_ratio {
            findings.push(
                Finding::warning(
                    "diff",
                    "DIFF_FUEL_REGRESSION",
                    format!(
                        "scenario #{scenario_index}: advisory fuel ratio {:.2}x ({} -> {}) exceeded {:.2}x",
                        ratio, old.report.fuel_spent, new.report.fuel_spent, policy.fuel_warn_ratio
                    ),
                )
                .with_details(JsonValue::object([
                    ("oldFuel", JsonValue::Number(old.report.fuel_spent as f64)),
                    ("newFuel", JsonValue::Number(new.report.fuel_spent as f64)),
                    ("ratio", JsonValue::Number(ratio)),
                ])),
            );
        }
    }

    let equivalent = !findings
        .iter()
        .any(|f| f.severity == crate::report::Severity::Error);
    ScenarioDiff {
        scenario_index,
        equivalent,
        value_diffs,
        host_state_diffs,
        first_divergence,
        old_fuel: old.report.fuel_spent,
        new_fuel: new.report.fuel_spent,
        findings,
    }
}

/// Run twin behavioral diff across `scenarios` (executing both `old_world` and `new_world` against
/// independently cloned `HostModel`s with identical inputs, clock, TZ, and RNG seed).
pub fn diff_worlds(
    old_world: &TestWorld,
    new_world: &TestWorld,
    scenarios: &[Scenario],
    policy: &DiffPolicy,
) -> Result<DiffReport, String> {
    let either_instrumented =
        old_world.is_boundary_instrumented() || new_world.is_boundary_instrumented();
    let mut scenario_diffs = Vec::with_capacity(scenarios.len());
    let mut all_findings = Vec::new();
    let mut eq_count = 0usize;
    let mut div_count = 0usize;

    for (idx, sc) in scenarios.iter().enumerate() {
        let (export_override, args_override) = match &sc.code {
            crate::scenario::CodeSpec::Module {
                export_name, args, ..
            } => (Some(export_name.clone()), Some(args.clone())),
            crate::scenario::CodeSpec::AgentSnippet { .. } => (None, None),
        };
        let old_model = old_world.host_model().clone_box();
        if sc.initial_host_state != ReplayValue::Null {
            old_model.load_state_snapshot(&sc.initial_host_state)?;
        }
        let new_model = new_world.host_model().clone_box();
        if sc.initial_host_state != ReplayValue::Null {
            new_model.load_state_snapshot(&sc.initial_host_state)?;
        }

        let mut p1 = FifoSchedulePolicy;
        let old_rec = old_world.run_trial_with_options(
            TrialOptions {
                host_config: Some(sc.host_config.clone()),
                export_override: export_override.clone(),
                args_override: args_override.clone(),
                host_model_override: Some(old_model),
                execution_mode: ExecutionMode::LiveHostModel,
                ..TrialOptions::default()
            },
            &mut p1,
        )?;

        let mut p2 = FifoSchedulePolicy;
        let new_rec = new_world.run_trial_with_options(
            TrialOptions {
                host_config: Some(sc.host_config.clone()),
                export_override,
                args_override,
                host_model_override: Some(new_model),
                execution_mode: ExecutionMode::LiveHostModel,
                ..TrialOptions::default()
            },
            &mut p2,
        )?;

        let sdiff = compare_turn_records(idx, &old_rec, &new_rec, policy, either_instrumented);
        if sdiff.equivalent {
            eq_count += 1;
        } else {
            div_count += 1;
        }
        all_findings.extend(sdiff.findings.clone());
        scenario_diffs.push(sdiff);
    }

    Ok(DiffReport {
        scenarios_run: scenarios.len(),
        equivalent_count: eq_count,
        diverged_count: div_count,
        scenario_diffs,
        findings: all_findings,
    })
}

/// Pure-corpus twin behavioral diff using [`ExecutionMode::PureReplay`] (refuses loudly if any
/// tool in the corpus is not declared `EffectClass::Pure`).
pub fn diff_worlds_pure_corpus(
    old_world: &TestWorld,
    new_world: &TestWorld,
    corpus: &[(Scenario, HostJournal)],
    policy: &DiffPolicy,
) -> Result<DiffReport, String> {
    let either_instrumented =
        old_world.is_boundary_instrumented() || new_world.is_boundary_instrumented();
    let mut scenario_diffs = Vec::with_capacity(corpus.len());
    let mut all_findings = Vec::new();
    let mut eq_count = 0usize;
    let mut div_count = 0usize;

    for (idx, (sc, journal)) in corpus.iter().enumerate() {
        let (export_override, args_override) = match &sc.code {
            crate::scenario::CodeSpec::Module {
                export_name, args, ..
            } => (Some(export_name.clone()), Some(args.clone())),
            crate::scenario::CodeSpec::AgentSnippet { .. } => (None, None),
        };
        let mut p1 = FifoSchedulePolicy;
        let old_rec = old_world.run_trial_with_options(
            TrialOptions {
                host_config: Some(sc.host_config.clone()),
                export_override: export_override.clone(),
                args_override: args_override.clone(),
                execution_mode: ExecutionMode::PureReplay(journal.clone()),
                ..TrialOptions::default()
            },
            &mut p1,
        )?;
        let mut p2 = FifoSchedulePolicy;
        let new_rec = new_world.run_trial_with_options(
            TrialOptions {
                host_config: Some(sc.host_config.clone()),
                export_override,
                args_override,
                execution_mode: ExecutionMode::PureReplay(journal.clone()),
                ..TrialOptions::default()
            },
            &mut p2,
        )?;

        let sdiff = compare_turn_records(idx, &old_rec, &new_rec, policy, either_instrumented);
        if sdiff.equivalent {
            eq_count += 1;
        } else {
            div_count += 1;
        }
        all_findings.extend(sdiff.findings.clone());
        scenario_diffs.push(sdiff);
    }

    Ok(DiffReport {
        scenarios_run: corpus.len(),
        equivalent_count: eq_count,
        diverged_count: div_count,
        scenario_diffs,
        findings: all_findings,
    })
}
