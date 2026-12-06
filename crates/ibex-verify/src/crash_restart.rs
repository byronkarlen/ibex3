//! Unified `HostModel` crash-at-commit retry rehearsal, `v1 -> v2` OTA durable-state upgrade
//! migration rehearsal, and `Pure`/`Read` honesty checks (`LLP 0018.002 §2.4`).
//!
//! Uses `CommitTrackedHostModel` atomic snapshot `D_c` + latched `crashed = true` + synchronous
//! `InterruptHandle::request_abort()` (polled at `crates/ibex-vm/src/host.rs:1227-1230` so zero
//! guest `catch`/`finally` instructions execute after durable commit `c`), unconditionally
//! discarding the crashed VM before restarting a fresh `RealmTemplate` against `D_c`.
//!
//! @ref LLP 0018.002#24-unified-hostmodel-crash-at-commit--upgrade-runner-cratesibex-verifysrccrash_restartrs — CrashRestartRunner, UpgradeRehearsal & Pure/Read honesty

use crate::report::Finding;
use crate::world::{TestWorld, TrialOptions, TurnRecord};
use crate::verify_rt::{EffectClass, FifoSchedulePolicy, JsonValue, ReplayValue};

/// Configuration for single-version crash-at-commit retry rehearsal ([`run_crash_restart`]).
#[derive(Clone, Debug)]
pub struct CrashRestartConfig {
    /// Optional explicit export to call on restart (`None` = re-run the same entry point).
    pub retry_export: Option<String>,
    /// Assert final host state after crash+restart equals clean baseline `D_golden` (default `true`).
    pub require_state_convergence: bool,
}

impl Default for CrashRestartConfig {
    fn default() -> Self {
        Self::idempotent()
    }
}

impl CrashRestartConfig {
    pub fn idempotent() -> Self {
        Self {
            retry_export: None,
            require_state_convergence: true,
        }
    }
}

/// Per-commit-cut summary produced by [`run_crash_restart`] and [`run_upgrade_rehearsal`].
#[derive(Clone, Debug)]
pub struct CommitCutResult {
    pub commit_index: u32,
    pub crashed_state: ReplayValue,
    pub resumed_state: ReplayValue,
    pub resumed_ok: bool,
    pub converged: bool,
}

/// Summary of [`run_crash_restart`].
#[derive(Clone, Debug)]
pub struct CrashRestartReport {
    pub baseline_commits: u32,
    pub golden_state: ReplayValue,
    pub cuts: Vec<CommitCutResult>,
    pub total_fuel: u64,
    pub findings: Vec<Finding>,
}

/// Optional invariant checked after crash-restart convergence: `(golden_state, resumed_record)`.
pub type CrashInvariantFn<'a> = &'a dyn Fn(&ReplayValue, &TurnRecord) -> Result<(), String>;

/// Run single-version crash-at-commit retry rehearsal across every durable commit `1..=M`.
pub fn run_crash_restart(
    world: &TestWorld,
    cfg: &CrashRestartConfig,
    invariant: Option<CrashInvariantFn<'_>>,
) -> Result<CrashRestartReport, String> {
    let initial_state = world.host_model().state_snapshot();
    let baseline = world.run_trial()?;
    let mut total_fuel = baseline.report.fuel_spent;
    if !baseline.report.ok {
        return Err(format!(
            "crash-restart baseline failed: {}",
            baseline
                .report
                .error
                .as_ref()
                .map(|e| e.summary())
                .unwrap_or_else(|| "unknown error".into())
        ));
    }
    let m = baseline.commit_count;
    let golden_state = baseline.host_state.clone();
    if m == 0 && golden_state != initial_state {
        return Err(
            "HostModel mutated durable state with 0 tracked commits (ensure CommitTrackedHostModel)"
                .into(),
        );
    }
    let mut cuts = Vec::with_capacity(m as usize);
    let mut findings = Vec::new();

    for c in 1..=m {
        let mut p1 = FifoSchedulePolicy;
        let crash_rec = world.run_trial_with_options(
            TrialOptions {
                crash_after_commit: Some(c),
                ..TrialOptions::default()
            },
            &mut p1,
        )?;
        total_fuel = total_fuel.saturating_add(crash_rec.report.fuel_spent);
        if crash_rec.crashed_at_commit != Some(c) {
            return Err(format!(
                "HostModel did not trigger crash_after_commit({c}) (ensure CommitTrackedHostModel)"
            ));
        }
        let d_c = crash_rec.host_state.clone();

        // Boot a completely fresh HostModel populated strictly with D_c and discard the crashed VM!
        let resumed_model = world.host_model().clone_box();
        resumed_model.load_state_snapshot(&d_c)?;
        if resumed_model.state_snapshot() != d_c {
            return Err(format!(
                "HostModel::load_state_snapshot did not restore durable snapshot at commit #{c}"
            ));
        }

        let mut p2 = FifoSchedulePolicy;
        let resume_rec = world.run_trial_with_options(
            TrialOptions {
                export_override: cfg.retry_export.clone(),
                host_model_override: Some(resumed_model),
                ..TrialOptions::default()
            },
            &mut p2,
        )?;
        total_fuel = total_fuel.saturating_add(resume_rec.report.fuel_spent);

        let converged = resume_rec.report.ok && resume_rec.host_state == golden_state;
        if !resume_rec.report.ok {
            let err_msg = resume_rec
                .report
                .error
                .as_ref()
                .map(|e| e.summary())
                .unwrap_or_else(|| "unknown error".into());
            findings.push(
                Finding::error(
                    "crash_restart",
                    "CRASH_RETRY_FAILED",
                    format!("restart after durable commit #{c} failed: {err_msg}"),
                )
                .with_details(JsonValue::object([
                    ("commitIndex", JsonValue::Number(c as f64)),
                    ("crashedState", d_c.to_json_tagged()),
                    ("resumedState", resume_rec.host_state.to_json_tagged()),
                ])),
            );
        } else if cfg.require_state_convergence && !converged {
            findings.push(
                Finding::error(
                    "crash_restart",
                    "CRASH_NON_IDEMPOTENT_RETRY",
                    format!(
                        "restart after durable commit #{c} diverged from golden state (non-idempotent retry)"
                    ),
                )
                .with_details(JsonValue::object([
                    ("commitIndex", JsonValue::Number(c as f64)),
                    ("crashedState", d_c.to_json_tagged()),
                    ("goldenState", golden_state.to_json_tagged()),
                    ("resumedState", resume_rec.host_state.to_json_tagged()),
                ])),
            );
        }

        if let Some(inv) = invariant
            && let Err(msg) = inv(&golden_state, &resume_rec)
        {
            findings.push(
                Finding::error(
                    "crash_restart",
                    "CRASH_INVARIANT_VIOLATED",
                    format!("restart after durable commit #{c} violated invariant: {msg}"),
                )
                .with_details(JsonValue::object([
                    ("commitIndex", JsonValue::Number(c as f64)),
                    ("reason", JsonValue::String(msg)),
                ])),
            );
        }

        cuts.push(CommitCutResult {
            commit_index: c,
            crashed_state: d_c,
            resumed_state: resume_rec.host_state,
            resumed_ok: resume_rec.report.ok,
            converged,
        });
    }

    Ok(CrashRestartReport {
        baseline_commits: m,
        golden_state,
        cuts,
        total_fuel,
        findings,
    })
}

/// Configuration for `v1 -> v2` OTA durable-state upgrade rehearsal ([`run_upgrade_rehearsal`]).
#[derive(Clone, Debug, Default)]
pub struct UpgradeRehearsalConfig {
    /// Optional export on `v2_world` to run after migration succeeds to validate migrated state.
    pub v2_verify_export: Option<String>,
}

/// Summary of [`run_upgrade_rehearsal`].
#[derive(Clone, Debug)]
pub struct UpgradeRehearsalReport {
    pub v1_state: ReplayValue,
    pub golden_v2_state: ReplayValue,
    pub migration_commits: u32,
    pub cuts: Vec<CommitCutResult>,
    pub total_fuel: u64,
    pub findings: Vec<Finding>,
}

/// Run `v1` setup -> obtain `D_v1` -> run clean `v2` migration to obtain golden `D_v2` and commit
/// count `M` -> sweep crash-after-commit `1..=M` restarting `v2` from `D_c` and verifying
/// convergence to `D_v2` (`UPGRADE_NON_IDEMPOTENT_MIGRATION` on mismatch).
pub fn run_upgrade_rehearsal(
    v1_world: &TestWorld,
    v2_world: &TestWorld,
    cfg: &UpgradeRehearsalConfig,
) -> Result<UpgradeRehearsalReport, String> {
    // 1. Run v1 setup to produce durable state D_v1.
    let v1_rec = v1_world.run_trial()?;
    let mut total_fuel = v1_rec.report.fuel_spent;
    if !v1_rec.report.ok {
        return Err(format!(
            "upgrade v1 setup failed: {}",
            v1_rec
                .report
                .error
                .as_ref()
                .map(|e| e.summary())
                .unwrap_or_else(|| "unknown error".into())
        ));
    }
    let d_v1 = v1_rec.host_state.clone();

    // 2. Run clean v2 migration on a clone of D_v1 -> golden D_v2 + commit count M.
    let m_clean = v2_world.host_model().clone_box();
    m_clean.load_state_snapshot(&d_v1)?;
    if m_clean.state_snapshot() != d_v1 {
        return Err("HostModel::load_state_snapshot did not restore v1 durable snapshot".into());
    }
    let mut p_clean = FifoSchedulePolicy;
    let v2_clean = v2_world.run_trial_with_options(
        TrialOptions {
            host_model_override: Some(m_clean),
            ..TrialOptions::default()
        },
        &mut p_clean,
    )?;
    total_fuel = total_fuel.saturating_add(v2_clean.report.fuel_spent);
    if !v2_clean.report.ok {
        return Err(format!(
            "clean v2 migration failed: {}",
            v2_clean
                .report
                .error
                .as_ref()
                .map(|e| e.summary())
                .unwrap_or_else(|| "unknown error".into())
        ));
    }
    let golden_v2_state = v2_clean.host_state.clone();
    let migration_commits = v2_clean.commit_count;
    if migration_commits == 0 && golden_v2_state != d_v1 {
        return Err(
            "v2 migration mutated durable state with 0 tracked commits (ensure CommitTrackedHostModel)"
                .into(),
        );
    }

    let mut cuts = Vec::with_capacity(migration_commits as usize);
    let mut findings = Vec::new();

    // 3. Sweep crash-after-commit c = 1..=M and restart v2 against D_c!
    for c in 1..=migration_commits {
        let m_crash = v2_world.host_model().clone_box();
        m_crash.load_state_snapshot(&d_v1)?;
        let mut p1 = FifoSchedulePolicy;
        let crash_rec = v2_world.run_trial_with_options(
            TrialOptions {
                host_model_override: Some(m_crash),
                crash_after_commit: Some(c),
                ..TrialOptions::default()
            },
            &mut p1,
        )?;
        total_fuel = total_fuel.saturating_add(crash_rec.report.fuel_spent);
        if crash_rec.crashed_at_commit != Some(c) {
            return Err(format!(
                "HostModel did not trigger crash_after_commit({c}) during upgrade rehearsal (ensure CommitTrackedHostModel)"
            ));
        }
        let d_c = crash_rec.host_state.clone();

        let m_resume = v2_world.host_model().clone_box();
        m_resume.load_state_snapshot(&d_c)?;
        if m_resume.state_snapshot() != d_c {
            return Err(format!(
                "HostModel::load_state_snapshot did not restore upgrade snapshot at commit #{c}"
            ));
        }
        let mut p2 = FifoSchedulePolicy;
        let resume_rec = v2_world.run_trial_with_options(
            TrialOptions {
                host_model_override: Some(m_resume),
                ..TrialOptions::default()
            },
            &mut p2,
        )?;
        total_fuel = total_fuel.saturating_add(resume_rec.report.fuel_spent);

        let mut verify_ok = true;
        let mut verify_err: Option<String> = None;
        if resume_rec.report.ok
            && let Some(ref verify_exp) = cfg.v2_verify_export
        {
            let m_ver = v2_world.host_model().clone_box();
            m_ver.load_state_snapshot(&resume_rec.host_state)?;
            let mut p3 = FifoSchedulePolicy;
            let ver_rec = v2_world.run_trial_with_options(
                TrialOptions {
                    export_override: Some(verify_exp.clone()),
                    host_model_override: Some(m_ver),
                    ..TrialOptions::default()
                },
                &mut p3,
            )?;
            total_fuel = total_fuel.saturating_add(ver_rec.report.fuel_spent);
            if !ver_rec.report.ok {
                verify_ok = false;
                verify_err = ver_rec.report.error.as_ref().map(|e| e.summary());
            }
        }

        let converged =
            resume_rec.report.ok && verify_ok && resume_rec.host_state == golden_v2_state;
        if !converged {
            let detail_msg = if !resume_rec.report.ok {
                format!(
                    "v2 migration restart after commit #{c} threw: {}",
                    resume_rec
                        .report
                        .error
                        .as_ref()
                        .map(|e| e.summary())
                        .unwrap_or_else(|| "unknown error".into())
                )
            } else if !verify_ok {
                format!(
                    "v2 verification after crash-commit #{c} failed: {}",
                    verify_err.unwrap_or_else(|| "unknown error".into())
                )
            } else {
                format!(
                    "v1->v2 migration is non-idempotent: crashing after commit #{c} and restarting diverged from golden v2 state"
                )
            };
            findings.push(
                Finding::error("upgrade", "UPGRADE_NON_IDEMPOTENT_MIGRATION", detail_msg)
                    .with_details(JsonValue::object([
                        ("commitIndex", JsonValue::Number(c as f64)),
                        ("v1State", d_v1.to_json_tagged()),
                        ("crashedState", d_c.to_json_tagged()),
                        ("goldenV2State", golden_v2_state.to_json_tagged()),
                        ("resumedState", resume_rec.host_state.to_json_tagged()),
                    ])),
            );
        }

        cuts.push(CommitCutResult {
            commit_index: c,
            crashed_state: d_c,
            resumed_state: resume_rec.host_state,
            resumed_ok: resume_rec.report.ok && verify_ok,
            converged,
        });
    }

    Ok(UpgradeRehearsalReport {
        v1_state: d_v1,
        golden_v2_state,
        migration_commits,
        cuts,
        total_fuel,
        findings,
    })
}

/// Verify a module/entry declared `Pure`: runs twin trials with distinct `(now_ms, tz, rng_seed)`
/// and asserts zero host capability calls, bit-identical return `ReplayValue`, and unchanged
/// `HostModel::state_snapshot()` (`LLP 0018.002 §2.4`).
pub fn check_pure_honesty(world: &TestWorld) -> Result<Vec<Finding>, String> {
    let initial_state = world.host_model().state_snapshot();
    let r1 = world.run_trial()?;
    let mut cfg2 = world.host_config().clone();
    cfg2.initial_now_ms = cfg2.initial_now_ms.wrapping_add(86_400_000 * 37 + 1234);
    cfg2.tz_offset_minutes = if cfg2.tz_offset_minutes == 0 { -480 } else { 0 };
    cfg2.rng_seed ^= 0xa5a5_5a5a_f0f0_0f0f;
    let mut p2 = FifoSchedulePolicy;
    let r2 = world.run_trial_with_options(
        TrialOptions {
            host_config: Some(cfg2),
            ..TrialOptions::default()
        },
        &mut p2,
    )?;

    let mut findings = Vec::new();
    if !r1.report.tool_calls.is_empty() || !r2.report.tool_calls.is_empty() {
        let first = r1
            .report
            .tool_calls
            .first()
            .or_else(|| r2.report.tool_calls.first())
            .unwrap();
        findings.push(
            Finding::error(
                "honesty",
                "PURE_CAP_INVOKED",
                format!(
                    "function declared Pure invoked host capability '{}'",
                    first.tool
                ),
            )
            .with_stack(first.stack.clone()),
        );
    }
    let err_diverged = !r1.report.ok
        && !r2.report.ok
        && r1
            .report
            .error
            .as_ref()
            .map(crate::diff::semantic_error_identity)
            != r2
                .report
                .error
                .as_ref()
                .map(crate::diff::semantic_error_identity);
    let unrepresentable = r1.report.ok
        && r2.report.ok
        && (r1.result_capture_error.is_some() || r2.result_capture_error.is_some());
    if r1.report.result_replay != r2.report.result_replay
        || r1.report.ok != r2.report.ok
        || err_diverged
        || unrepresentable
        || r1.host_state != initial_state
        || r2.host_state != initial_state
    {
        findings.push(Finding::error(
            "honesty",
            "PURE_NON_DETERMINISTIC",
            if unrepresentable {
                "function declared Pure returned an unrepresentable JS object (e.g. Date/Error/cycle) that cannot be proven invariant"
            } else {
                "function declared Pure produced different outputs, errors, or host state under distinct clock/tz/RNG"
            },
        ));
    }
    Ok(findings)
}

/// Verify a module/entry declared `Read`-only: asserts zero `Idempotent`/`Effect` tool calls and
/// unchanged `HostModel::state_snapshot()` (`LLP 0018.002 §2.4`).
pub fn check_read_only_honesty(world: &TestWorld) -> Result<Vec<Finding>, String> {
    let initial_state = world.host_model().state_snapshot();
    let rec = world.run_trial()?;
    let mut findings = Vec::new();
    if !rec.report.ok {
        findings.push(Finding::error(
            "honesty",
            "READ_ONLY_TURN_FAILED",
            format!(
                "function declared Read-only failed during verification: {}",
                rec.report
                    .error
                    .as_ref()
                    .map(|e| e.summary())
                    .unwrap_or_else(|| "unknown error".into())
            ),
        ));
    }
    for call in &rec.report.tool_calls {
        if matches!(call.effect, EffectClass::Idempotent | EffectClass::Effect) {
            findings.push(
                Finding::error(
                    "honesty",
                    "READ_ONLY_MUTATING_CALL",
                    format!(
                        "function declared Read-only invoked mutating capability '{}' (effect={})",
                        call.tool,
                        call.effect.as_str()
                    ),
                )
                .with_stack(call.stack.clone()),
            );
        }
    }
    if rec.host_state != initial_state {
        findings.push(Finding::error(
            "honesty",
            "READ_ONLY_STATE_MUTATED",
            "function declared Read-only mutated durable HostModel state",
        ));
    }
    Ok(findings)
}
