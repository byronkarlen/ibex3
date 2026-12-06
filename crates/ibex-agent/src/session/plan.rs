//! Dry-run `plan()` and live-read effect-guarded `commit_plan()` (`LLP 0017.000 §2.5`).
//!
//! `plan()` stages `Effect`/`Idempotent` calls, rolls back the heap (~33 µs), and returns a
//! compact [`PlanHandle`] (ZERO retained heap checkpoints!). `commit_plan()` verifies session
//! freshness (`base_state_digest` + `turn_count`), runs `Read`/`Pure` tools LIVE against fresh
//! current state, and guards every `Effect`/`Idempotent` call via [`PlanEffectGuard`] BEFORE
//! dispatch so stale-read divergence fails closed with `plan_diverged`!
//!
//! @ref LLP 0017.000#25-host-authoritative-repair-and-resume--live-read-effect-guarded-commitplan — live-read effect-guarded plan/commitPlan

use super::*;
use crate::sandbox::PlanHandle;
use crate::tools::PlanEffectGuard;

impl AgentSession {
    /// Dry-run plan: executes the snippet with `Effect`/`Idempotent` tools staged instead of
    /// executed, then rolls back heap state cleanly and returns a lightweight [`PlanHandle`].
    pub fn plan(
        &mut self,
        source: &str,
        filename: &str,
    ) -> Result<IntendedEffectPlan, AgentError> {
        self.plan_with_options(source, filename, TurnOptions::default())
    }

    pub fn plan_with_options(
        &mut self,
        source: &str,
        filename: &str,
        opts: TurnOptions<'_>,
    ) -> Result<IntendedEffectPlan, AgentError> {
        let pre_base_digest = self.compute_base_state_digest();
        let pre_turn_count = self.turn_count;
        let saved_input = opts.input.clone();
        let effective_grant = opts
            .grant_policy
            .clone()
            .unwrap_or_else(|| self.config.grant_policy.clone());
        let ckpt = self.checkpoint()?;
        let compiled = match self.compile_or_cached(source, filename) {
            Ok(c) => c,
            Err(e) => {
                let report = self.make_compile_error_report(e);
                return Ok(IntendedEffectPlan {
                    staged_effects: Vec::new(),
                    handle: PlanHandle {
                        base_state_digest: pre_base_digest,
                        expected_turn_count: pre_turn_count,
                        source: source.to_owned(),
                        filename: filename.to_owned(),
                        input: saved_input,
                        grant_policy: effective_grant,
                        approved_effects: Vec::new(),
                    },
                    report,
                });
            }
        };
        let report = self.execute_compiled(
            compiled,
            source,
            filename,
            EffectMode::StageDryRun,
            None,
            None,
            opts,
        );
        let staged_effects = report.staged_effects.clone();
        let approved_effects: Vec<(String, String)> = staged_effects
            .iter()
            .map(|e| (e.tool.clone(), e.requested_args_sha256.clone()))
            .collect();
        self.rollback(&ckpt)?;
        // Restore `turn_count` to pre-plan value so `commit_plan()` detects real intervening turns
        // rather than treating `plan()` itself as a mutation!
        self.turn_count = pre_turn_count;
        Ok(IntendedEffectPlan {
            report,
            staged_effects,
            handle: PlanHandle {
                base_state_digest: pre_base_digest,
                expected_turn_count: pre_turn_count,
                source: source.to_owned(),
                filename: filename.to_owned(),
                input: saved_input,
                grant_policy: effective_grant,
                approved_effects,
            },
        })
    }

    /// Execute a previously approved [`PlanHandle`] with live `Read`/`Pure` execution and strict
    /// pre-dispatch [`PlanEffectGuard`] enforcement on every `Effect`/`Idempotent` call!
    pub fn commit_plan(
        &mut self,
        handle: &PlanHandle,
        mut opts: TurnOptions<'_>,
    ) -> Result<AgentTurnReport, AgentError> {
        let cur_digest = self.compute_base_state_digest();
        if cur_digest != handle.base_state_digest || self.turn_count != handle.expected_turn_count {
            return Err(AgentError::PlanStale(format!(
                "session state changed since plan() (expected turn_count={}, digest={:.12}; current turn_count={}, digest={:.12})",
                handle.expected_turn_count,
                handle.base_state_digest,
                self.turn_count,
                cur_digest
            )));
        }
        if opts.input.is_none() {
            opts.input = handle.input.clone();
        }
        let compiled = match self.compile_or_cached(&handle.source, &handle.filename) {
            Ok(c) => c,
            Err(e) => return Ok(self.make_compile_error_report(e)),
        };
        // Intersect `handle.grant_policy` with `opts.grant_policy` so `commit_plan()` can NEVER
        // widen the tool grant beyond what was allowed during `plan()`!
        let commit_grant = opts
            .grant_policy
            .clone()
            .unwrap_or_else(|| self.config.grant_policy.clone());
        opts.grant_policy = Some(intersect_grant_policies(
            &handle.grant_policy,
            &commit_grant,
            &compiled.manifest.tools,
        ));
        let pre_commit_ckpt = self.checkpoint().ok();
        let guard = PlanEffectGuard::new(handle.approved_effects.clone());
        let report = self.execute_compiled_with_plan_guard(
            compiled,
            &handle.source,
            &handle.filename,
            EffectMode::Allow,
            None,
            None,
            Some(guard),
            opts,
        );
        if !report.ok {
            let has_side_effects = report.tool_calls.iter().any(|c| {
                !c.staged
                    && matches!(
                        c.effect,
                        crate::tools::EffectClass::Effect | crate::tools::EffectClass::Idempotent
                    )
            });
            if !has_side_effects
                && let Some(ref ckpt) = pre_commit_ckpt
            {
                let _ = self.rollback(ckpt);
            }
        }
        Ok(report)
    }
}

fn intersect_grant_policies(
    plan_grant: &TurnGrantPolicy,
    commit_grant: &TurnGrantPolicy,
    manifest_tools: &BTreeSet<String>,
) -> TurnGrantPolicy {
    match (plan_grant, commit_grant) {
        (TurnGrantPolicy::All, other) | (other, TurnGrantPolicy::All) => other.clone(),
        (TurnGrantPolicy::Only(a), TurnGrantPolicy::Only(b)) => {
            TurnGrantPolicy::Only(a.intersection(b).cloned().collect())
        }
        (TurnGrantPolicy::Manifest { reject_open: r1 }, TurnGrantPolicy::Manifest { reject_open: r2 }) => {
            TurnGrantPolicy::Manifest {
                reject_open: *r1 || *r2,
            }
        }
        (TurnGrantPolicy::Only(set), TurnGrantPolicy::Manifest { .. })
        | (TurnGrantPolicy::Manifest { .. }, TurnGrantPolicy::Only(set)) => {
            TurnGrantPolicy::Only(set.intersection(manifest_tools).cloned().collect())
        }
    }
}
