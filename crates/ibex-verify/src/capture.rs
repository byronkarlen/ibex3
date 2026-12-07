//! Verified regression capture export (`LLP 0018.003 §2.4`).
//!
//! Serializes a self-contained three-part [`WitnessArtifact`] (`Scenario`, `HostJournal`, `Expect`)
//! preserving explicit [`ReplayFidelity`] and immediately runs offline `StrictSeq` verification
//! before writing so dead or non-reproducible captures are rejected loudly.
//!
//! @ref LLP 0018.003#24-verified-regression-capture-export-cratesibex-verifysrccapturers — export_verified_regression

use crate::scenario::{Expect, WitnessArtifact};
use crate::world::{ExecutionMode, StatelessHostModel, TestWorld, TrialOptions};
use crate::verify_rt::{FifoSchedulePolicy, ReplayFidelity, sha256_hex};
use std::path::Path;

/// Policy controlling [`export_verified_regression`].
#[derive(Clone, Debug, Default)]
pub struct ExportOptions {
    /// Permit exporting a witness marked [`ReplayFidelity::Unreplayable`] (default `false`).
    pub allow_unreplayable: bool,
    /// Check exact `fuel_for_ibc` equality when `ibc_sha256` matches (default `true`).
    pub check_fuel_parity: bool,
}

impl ExportOptions {
    pub fn strict() -> Self {
        Self {
            allow_unreplayable: false,
            check_fuel_parity: true,
        }
    }
}

/// Result of offline witness verification.
#[derive(Clone, Debug)]
pub struct VerifyWitnessOutcome {
    pub fidelity: ReplayFidelity,
    pub fuel_spent: u64,
    pub result_matched: bool,
    pub fuel_checked: bool,
}

/// Verify a [`WitnessArtifact`] offline in [`ExecutionMode::StrictSeq`] respecting
/// [`ReplayFidelity`] semantics (`LLP 0018.003 §2.4`).
pub fn verify_witness_offline(
    witness: &WitnessArtifact,
    opts: &ExportOptions,
) -> Result<VerifyWitnessOutcome, String> {
    match &witness.journal.fidelity {
        ReplayFidelity::Faithful => {}
        ReplayFidelity::Pseudonymized => {}
        ReplayFidelity::Unreplayable { reason } if !opts.allow_unreplayable => {
            return Err(format!(
                "refusing Unreplayable witness (set allow_unreplayable=true to override): {reason}"
            ));
        }
        ReplayFidelity::Unreplayable { .. } => {}
    }

    let src = witness.scenario.code.source();
    if !witness.scenario.source_sha256.is_empty() && !src.is_empty() {
        let actual = sha256_hex(src.as_bytes());
        if actual != witness.scenario.source_sha256 {
            return Err(format!(
                "witness source_sha256 mismatch: expected {}, got {actual}",
                witness.scenario.source_sha256
            ));
        }
    }

    let world = TestWorld::new(
        witness.scenario.code.clone(),
        Box::new(StatelessHostModel),
        witness.scenario.host_config.clone(),
    )?;

    let mut policy = FifoSchedulePolicy;
    let rec = world.run_trial_with_options(
        TrialOptions {
            host_config: Some(witness.scenario.host_config.clone()),
            tool_specs_override: Some(witness.scenario.tool_specs.clone()),
            install_contract_prelude: src.contains("ibex."),
            execution_mode: ExecutionMode::StrictSeq(witness.journal.clone()),
            ..TrialOptions::default()
        },
        &mut policy,
    )?;

    if let Some(div) = rec.replay_divergence {
        return Err(format!("witness StrictSeq verification diverged: {div}"));
    }

    let mut fuel_checked = false;
    if let Some(ref exp) = witness.expect {
        if rec.report.result_replay != exp.result {
            return Err(format!(
                "witness result mismatch: expected {:?}, got {:?}",
                exp.result, rec.report.result_replay
            ));
        }
        let actual_err = rec.report.error.as_ref().map(|e| e.summary());
        if actual_err != exp.error {
            return Err(format!(
                "witness error mismatch: expected {:?}, got {:?}",
                exp.error, actual_err
            ));
        }
        if witness.journal.events.is_empty() {
            let expected_actual = &witness.scenario.initial_host_state;
            if &exp.host_state != expected_actual {
                return Err(format!(
                    "witness hostState mismatch: expected {:?}, got {:?}",
                    exp.host_state, expected_actual
                ));
            }
        } else if exp.host_state != ibex_agent::replay::ReplayValue::Null {
            return Err(format!(
                "witness expect.hostState {:?} is unverifiable offline with StatelessHostModel (non-empty journal requires a stateful HostModel)",
                exp.host_state
            ));
        }
        if opts.check_fuel_parity
            && let Some((ref expected_ibc, expected_fuel)) = exp.fuel_for_ibc
            && expected_ibc == world.ibc_sha256()
        {
            fuel_checked = true;
            if rec.report.fuel_spent != expected_fuel {
                return Err(format!(
                    "witness fuel mismatch for matching ibc_sha256 {expected_ibc}: expected {expected_fuel}, got {}",
                    rec.report.fuel_spent
                ));
            }
        }
    }

    Ok(VerifyWitnessOutcome {
        fidelity: witness.journal.fidelity.clone(),
        fuel_spent: rec.report.fuel_spent,
        result_matched: true,
        fuel_checked,
    })
}

/// Build a three-part [`WitnessArtifact`] from a completed trial and verify it offline before
/// writing JSON to `out_path`.
pub fn export_verified_regression(
    witness: &WitnessArtifact,
    out_path: &Path,
    opts: &ExportOptions,
) -> Result<VerifyWitnessOutcome, String> {
    let mut final_witness = witness.clone();
    // For Pseudonymized captures without an explicit Expect, validate deterministic replay and
    // record the transformed baseline explicitly (`LLP 0018.003 §2.4`).
    if final_witness.journal.fidelity == ReplayFidelity::Pseudonymized
        && final_witness.expect.is_none()
    {
        let world = TestWorld::new(
            final_witness.scenario.code.clone(),
            Box::new(StatelessHostModel),
            final_witness.scenario.host_config.clone(),
        )?;
        let mut policy = FifoSchedulePolicy;
        let src = final_witness.scenario.code.source();
        let rec = world.run_trial_with_options(
            TrialOptions {
                host_config: Some(final_witness.scenario.host_config.clone()),
                tool_specs_override: Some(final_witness.scenario.tool_specs.clone()),
                install_contract_prelude: src.contains("ibex."),
                execution_mode: ExecutionMode::StrictSeq(final_witness.journal.clone()),
                ..TrialOptions::default()
            },
            &mut policy,
        )?;
        if let Some(div) = rec.replay_divergence {
            return Err(format!(
                "pseudonymized witness failed deterministic baseline verification: {div}"
            ));
        }
        final_witness.expect = Some(Expect {
            result: rec.report.result_replay,
            error: rec.report.error.as_ref().map(|e| e.summary()),
            host_state: rec.host_state,
            fuel_for_ibc: Some((world.ibc_sha256().to_owned(), rec.report.fuel_spent)),
        });
    }

    let outcome = verify_witness_offline(&final_witness, opts)?;
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent).map_err(|e| format!("failed to create dir: {e}"))?;
    }
    std::fs::write(out_path, final_witness.to_json_string())
        .map_err(|e| format!("failed to write witness to {}: {e}", out_path.display()))?;
    Ok(outcome)
}
