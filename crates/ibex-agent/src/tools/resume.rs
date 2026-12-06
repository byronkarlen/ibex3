//! Effect-ledger prefix resume matching and live-read `PlanEffectGuard` verification
//! extracted from `tools/dispatch.rs` (`LLP 0017.000 §2.1, §2.3, §2.5`).
//!
//! @ref LLP 0017.000#21-strictly-monotonic-external-ids-turn_epoch-branch_id-wire-artifactid — cumulative multi-attempt resume receipts
//! @ref LLP 0017.000#25-host-authoritative-repair-and-resume--live-read-effect-guarded-commitplan — PlanEffectGuard live-read verification

use crate::replay::{
    DivergencePolicy, EffectLedgerEntry, EffectReceiptStatus, ReplayPayload,
};
use crate::tools::{EffectClass, ToolMeta, ToolRuntimeState};

/// Live-read effect guard installed during `AgentSession::commit_plan()` (`LLP 0017.000 §2.5`).
///
/// `Read` and `Pure` tools execute LIVE against fresh current state; every `Effect` and
/// `Idempotent` tool call is checked against `approved_effects[cursor]` BEFORE dispatch.
/// If a live read changed and caused different side effects, execution fails closed with
/// authentic `FLAG_CAP_DENIED` (`plan_diverged`) before executing the unapproved effect.
#[derive(Clone, Debug)]
pub struct PlanEffectGuard {
    /// Ordered `(tool_name, requested_args_sha256)` pairs approved by `plan()`.
    pub approved_effects: Vec<(String, String)>,
    pub cursor: usize,
    pub diverged_reason: Option<String>,
}

impl PlanEffectGuard {
    pub fn new(approved_effects: Vec<(String, String)>) -> Self {
        Self {
            approved_effects,
            cursor: 0,
            diverged_reason: None,
        }
    }

    /// Verify an `Effect`/`Idempotent` call against the approved plan sequence.
    pub fn check_effect(
        &mut self,
        tool_name: &str,
        requested_args_sha256: &str,
    ) -> Result<(), String> {
        // Latch the first divergence so guest `try/catch` can NEVER continue executing effects!
        if let Some(ref prior) = self.diverged_reason {
            return Err(prior.clone());
        }
        let Some((exp_tool, exp_sha)) = self.approved_effects.get(self.cursor) else {
            let msg = format!(
                "commitPlan diverged: unexpected extra effect tools.{tool_name} (plan approved {} effect(s))",
                self.approved_effects.len()
            );
            self.diverged_reason = Some(msg.clone());
            return Err(msg);
        };
        if exp_tool != tool_name || exp_sha != requested_args_sha256 {
            let msg = format!(
                "commitPlan diverged at effect #{}: planned tools.{exp_tool} (args {exp_sha:.12}), live execution attempted tools.{tool_name} (args {requested_args_sha256:.12})",
                self.cursor + 1
            );
            self.diverged_reason = Some(msg.clone());
            return Err(msg);
        }
        self.cursor += 1;
        Ok(())
    }
}

/// Result of matching a tool invocation against an active [`crate::tools::ResumeState`] prefix.
pub(crate) enum ResumeMatch {
    None,
    Committed {
        payload: ReplayPayload,
        taint_bits: u64,
        entry: EffectLedgerEntry,
    },
    Failed {
        error: String,
        cap_denied_reason: Option<String>,
        entry: EffectLedgerEntry,
    },
    ReuseIdemKey(String),
    OrphanedCommitted {
        div_seq: u64,
        orphans: Vec<String>,
    },
}

/// Match an incoming tool call against `st.resume_state` (if active and not yet live).
///
/// Key invariants (`LLP 0017.000 §2.1`):
/// - NEVER rewinds `st.turn_epoch`; bumps `st.turn_epoch` on frontier transition or divergence.
/// - Returns the full matched [`EffectLedgerEntry`] on `Committed`/`Failed` so the caller
///   appends it to `st.ledger_entries`, keeping multi-attempt repair ledgers cumulative!
pub(crate) fn match_resume_prefix(
    st: &mut ToolRuntimeState,
    meta: &ToolMeta,
    requested_args_sha256: &str,
) -> ResumeMatch {
    let Some(ref mut resume) = st.resume_state else {
        return ResumeMatch::None;
    };
    if resume.diverged_to_live {
        return ResumeMatch::None;
    }
    let should_match = matches!(meta.effect, EffectClass::Effect | EffectClass::Idempotent)
        || resume.options.replay_reads;
    if !should_match {
        return ResumeMatch::None;
    }
    // Advance past any skipped Read/Pure entries when !replay_reads.
    while !resume.options.replay_reads
        && resume.cursor < resume.options.ledger.entries.len()
        && !matches!(
            resume.options.ledger.entries[resume.cursor].effect_class,
            EffectClass::Effect | EffectClass::Idempotent
        )
    {
        resume.cursor += 1;
    }
    let Some(entry) = resume.options.ledger.entries.get(resume.cursor).cloned() else {
        // Reached clean frontier: switch live under bumped monotonic turn_epoch!
        resume.diverged_to_live = true;
        st.turn_epoch = st.turn_epoch.saturating_add(1);
        return ResumeMatch::None;
    };

    if entry.tool == meta.name && entry.requested_args_sha256 == requested_args_sha256 {
        match entry.status.clone() {
            EffectReceiptStatus::Committed {
                payload,
                taint_bits,
            } => {
                resume.cursor += 1;
                ResumeMatch::Committed {
                    payload,
                    taint_bits,
                    entry,
                }
            }
            EffectReceiptStatus::Failed {
                error,
                cap_denied_reason,
            } => {
                // Only replay a historical failure when later Committed/Pending/Indeterminate
                // entries exist in the ledger (i.e., JS caught this error and moved on to commit
                // later effects). When `Failed` is at the turn frontier (no later committed
                // effects), transition live under a bumped monotonic `turn_epoch` so retrying a
                // transient tool failure executes step N live without re-running step 1..N-1!
                let has_later_committed = resume.options.ledger.entries[resume.cursor + 1..]
                    .iter()
                    .any(|e| {
                        matches!(
                            e.status,
                            EffectReceiptStatus::Committed { .. }
                                | EffectReceiptStatus::Pending
                                | EffectReceiptStatus::Indeterminate
                        )
                    });
                resume.cursor += 1;
                if has_later_committed {
                    ResumeMatch::Failed {
                        error,
                        cap_denied_reason,
                        entry,
                    }
                } else {
                    resume.diverged_to_live = true;
                    st.turn_epoch = st.turn_epoch.saturating_add(1);
                    ResumeMatch::None
                }
            }
            EffectReceiptStatus::Pending | EffectReceiptStatus::Indeterminate => {
                // Check if later committed non-idempotent Effects exist before going live!
                let orphans = remaining_committed_effects(
                    &resume.options.ledger.entries[resume.cursor + 1..],
                );
                if !orphans.is_empty()
                    && resume.options.divergence_policy
                        == DivergencePolicy::FailOnOrphanedCommitted
                {
                    let div_seq = entry.call_seq;
                    resume.orphaned_error = Some((div_seq, orphans.clone()));
                    return ResumeMatch::OrphanedCommitted { div_seq, orphans };
                }
                // Reuse original idempotency key so deduplicating hosts never double-execute!
                resume.cursor += 1;
                resume.diverged_to_live = true;
                ResumeMatch::ReuseIdemKey(entry.idempotency_key)
            }
            EffectReceiptStatus::NotDispatched => {
                let orphans = remaining_committed_effects(
                    &resume.options.ledger.entries[resume.cursor + 1..],
                );
                if !orphans.is_empty()
                    && resume.options.divergence_policy
                        == DivergencePolicy::FailOnOrphanedCommitted
                {
                    let div_seq = entry.call_seq;
                    resume.orphaned_error = Some((div_seq, orphans.clone()));
                    return ResumeMatch::OrphanedCommitted { div_seq, orphans };
                }
                resume.cursor += 1;
                resume.diverged_to_live = true;
                st.turn_epoch = st.turn_epoch.saturating_add(1);
                ResumeMatch::None
            }
        }
    } else {
        // Diverged! Check for orphaned committed Effects in remaining suffix!
        let orphans = remaining_committed_effects(&resume.options.ledger.entries[resume.cursor..]);
        if !orphans.is_empty()
            && resume.options.divergence_policy == DivergencePolicy::FailOnOrphanedCommitted
        {
            let div_seq = entry.call_seq;
            resume.orphaned_error = Some((div_seq, orphans.clone()));
            return ResumeMatch::OrphanedCommitted { div_seq, orphans };
        }
        resume.diverged_to_live = true;
        st.turn_epoch = st.turn_epoch.saturating_add(1);
        ResumeMatch::None
    }
}

fn remaining_committed_effects(entries: &[EffectLedgerEntry]) -> Vec<String> {
    entries
        .iter()
        .filter(|e| {
            e.effect_class == EffectClass::Effect
                && matches!(e.status, EffectReceiptStatus::Committed { .. })
        })
        .map(|e| format!("{}#{}", e.tool, e.call_seq))
        .collect()
}
