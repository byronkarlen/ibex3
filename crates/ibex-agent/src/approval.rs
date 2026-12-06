//! Live human-in-the-loop approval gates (`LLP 0016.005 §2.2`).
//!
//! Approval decisions are single-use, bound to `(run_generation, call_id)`, and re-validated
//! against `input_schema`, grants, and taint policy before dispatch (zero TOCTOU).
//!
//! @ref LLP 0016.005#22-live-approval-gates--stepped-interrupthandlepause-cratesibex-agentsrcapprovalrs-srcdriverrs — ApprovalGate & ApprovalDecision

use crate::json::JsonValue;
use crate::tools::EffectClass;
use std::collections::BTreeSet;
use std::sync::Arc;
use std::time::Duration;

pub const DEFAULT_APPROVAL_TIMEOUT: Duration = Duration::from_secs(60);

/// Immutable request presented to an [`ApprovalGate`] and human/host approver.
#[derive(Clone, Debug)]
pub struct ApprovalRequest {
    pub approval_id: u64,
    pub call_id: u64,
    pub call_seq: u64,
    pub run_generation: u64,
    pub tool: String,
    pub effect_class: EffectClass,
    pub args: JsonValue,
    pub requested_args_sha256: String,
    pub artifact_paths: Vec<String>,
    pub taint_mask: u64,
}

/// Static policy evaluation outcome before dispatching an admitted tool call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ApprovalRule {
    /// Proceed immediately without human/host confirmation.
    Allow,
    /// Immediately deny with unforgeable `FLAG_CAP_DENIED`.
    Deny(String),
    /// Pause the async call and request explicit confirmation via host/callback.
    RequireApproval,
}

/// Single-use host/human response to an [`ApprovalRequest`].
#[derive(Clone, Debug, PartialEq)]
pub enum ApprovalDecision {
    Approve,
    /// Approve with modified arguments; re-validated against `input_schema` and taint rules
    /// immediately before execution (zero TOCTOU).
    ApproveWithArgs(JsonValue),
    Deny(String),
}

/// Policy deciding whether a tool call may proceed, must be denied, or requires live approval.
pub trait ApprovalGate: Send + Sync {
    fn evaluate(&self, req: &ApprovalRequest) -> ApprovalRule;
}

/// Host handler resolving [`ApprovalRule::RequireApproval`] requests (for in-process Rust
/// embedders; `ibex3-agent` resolves approvals asynchronously over NDJSON `approvalRequired` /
/// `approvalDecision` frames).
pub trait ApprovalResolver: Send + Sync {
    fn resolve(&self, req: &ApprovalRequest) -> ApprovalDecision;
}

impl<F> ApprovalResolver for F
where
    F: Fn(&ApprovalRequest) -> ApprovalDecision + Send + Sync,
{
    fn resolve(&self, req: &ApprovalRequest) -> ApprovalDecision {
        (self)(req)
    }
}

/// Built-in [`ApprovalGate`] gating tools by [`EffectClass`] and/or explicit tool-name sets.
#[derive(Clone, Debug)]
pub struct EffectApprovalGate {
    pub require_for_effect: bool,
    pub require_for_idempotent: bool,
    pub require_tools: BTreeSet<String>,
    pub deny_tools: BTreeSet<String>,
}

impl Default for EffectApprovalGate {
    fn default() -> Self {
        Self {
            require_for_effect: true,
            require_for_idempotent: false,
            require_tools: BTreeSet::new(),
            deny_tools: BTreeSet::new(),
        }
    }
}

impl EffectApprovalGate {
    pub fn require_writes() -> Arc<Self> {
        Arc::new(Self::default())
    }
}

impl ApprovalGate for EffectApprovalGate {
    fn evaluate(&self, req: &ApprovalRequest) -> ApprovalRule {
        if self.deny_tools.contains(&req.tool) {
            return ApprovalRule::Deny(format!("tool '{}' denied by approval policy", req.tool));
        }
        if self.require_tools.contains(&req.tool) {
            return ApprovalRule::RequireApproval;
        }
        match req.effect_class {
            EffectClass::Effect if self.require_for_effect => ApprovalRule::RequireApproval,
            EffectClass::Idempotent if self.require_for_idempotent => ApprovalRule::RequireApproval,
            _ => ApprovalRule::Allow,
        }
    }
}
