//! Durable [`EffectLedger`], write-ahead [`EffectSink`], [`ResumeOptions`],
//! [`ReplayDivergence`], and digest/hex helpers split out of [`crate::replay`] so every source
//! module stays comfortably under the 1,500-line structural cap (`LLP 0016.002 §2.3`).

use crate::artifacts::RedactionPolicy;
use crate::json::JsonValue;
use crate::replay::{ReplayPayload, ReplayValue};
use crate::tools::EffectClass;
use std::collections::BTreeMap;

/// Durable receipt state for one admitted tool call (`LLP 0016.002 §2.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EffectReceiptStatus {
    /// Intent written ahead of dispatch; outcome not yet finalized.
    Pending,
    /// Queued in `max_in_flight` and cancelled before ever being submitted to the host.
    NotDispatched,
    /// Effect committed and returned a recorded payload.
    Committed {
        payload: ReplayPayload,
        taint_bits: u64,
    },
    /// Call failed with a known error before committing.
    Failed {
        error: String,
        cap_denied_reason: Option<String>,
    },
    /// Call was submitted to the host, but the turn stopped/crashed before acknowledgement.
    Indeterminate,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EffectLedgerEntry {
    pub call_seq: u64,
    pub idempotency_key: String,
    pub tool: String,
    pub effect_class: EffectClass,
    pub requested_args_sha256: String,
    pub effective_args_sha256: String,
    pub is_async: bool,
    pub status: EffectReceiptStatus,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EffectLedger {
    pub session_id: String,
    pub turn_epoch: u64,
    pub base_state_digest: String,
    pub entries: Vec<EffectLedgerEntry>,
}

impl EffectLedger {
    pub fn unresolved_indeterminate_keys(&self) -> Vec<String> {
        self.entries
            .iter()
            .filter(|e| {
                matches!(e.effect_class, EffectClass::Effect | EffectClass::Idempotent)
                    && matches!(
                        e.status,
                        EffectReceiptStatus::Indeterminate | EffectReceiptStatus::Pending
                    )
            })
            .map(|e| e.idempotency_key.clone())
            .collect()
    }

    /// Serialize this ledger to a canonical camelCase JSON value, honoring `redaction` and
    /// `record_tainted_outputs` so tainted payloads are never leaked in `runResult.effectLedger`
    /// (`LLP 0017.000 §2.5`).
    pub fn to_json_value(
        &self,
        redaction: &RedactionPolicy,
        record_tainted_outputs: bool,
        turn_taint_mask: u64,
    ) -> JsonValue {
        let entries: Vec<JsonValue> = self
            .entries
            .iter()
            .map(|e| {
                let mut m = BTreeMap::new();
                m.insert("callSeq".into(), JsonValue::Number(e.call_seq as f64));
                m.insert(
                    "idempotencyKey".into(),
                    JsonValue::String(e.idempotency_key.clone()),
                );
                m.insert("tool".into(), JsonValue::String(e.tool.clone()));
                m.insert(
                    "effectClass".into(),
                    JsonValue::String(e.effect_class.as_str().into()),
                );
                m.insert(
                    "requestedArgsSha256".into(),
                    JsonValue::String(e.requested_args_sha256.clone()),
                );
                m.insert(
                    "effectiveArgsSha256".into(),
                    JsonValue::String(e.effective_args_sha256.clone()),
                );
                m.insert("isAsync".into(), JsonValue::Bool(e.is_async));
                match &e.status {
                    EffectReceiptStatus::Pending => {
                        m.insert("status".into(), JsonValue::String("pending".into()));
                    }
                    EffectReceiptStatus::NotDispatched => {
                        m.insert("status".into(), JsonValue::String("not_dispatched".into()));
                    }
                    EffectReceiptStatus::Indeterminate => {
                        m.insert("status".into(), JsonValue::String("indeterminate".into()));
                    }
                    EffectReceiptStatus::Committed {
                        payload,
                        taint_bits,
                    } => {
                        m.insert("status".into(), JsonValue::String("committed".into()));
                        m.insert(
                            "taintMaskHex".into(),
                            JsonValue::String(format!("0x{taint_bits:x}")),
                        );
                        let eff_taint = *taint_bits | turn_taint_mask;
                        let must_redact = (eff_taint != 0 && !record_tainted_outputs)
                            || (redaction.redact_result && redaction.is_tainted(eff_taint));
                        if must_redact && !matches!(payload, ReplayPayload::Artifact { .. }) {
                            // Never emit a fake string placeholder that `eval_resuming` would
                            // replay as a genuine tool result! Mark redacted explicitly.
                            m.insert("payloadRedacted".into(), JsonValue::Bool(true));
                        } else {
                            m.insert("payload".into(), payload.to_json());
                        }
                    }
                    EffectReceiptStatus::Failed {
                        error,
                        cap_denied_reason,
                    } => {
                        m.insert("status".into(), JsonValue::String("failed".into()));
                        let redact_err = (redaction.redact_errors
                            && redaction.is_tainted(turn_taint_mask))
                            || (turn_taint_mask != 0 && !record_tainted_outputs);
                        let safe_err = if redact_err {
                            redaction.placeholder.clone()
                        } else {
                            error.clone()
                        };
                        m.insert("error".into(), JsonValue::String(safe_err));
                        if let Some(r) = cap_denied_reason {
                            m.insert("capDeniedReason".into(), JsonValue::String(r.clone()));
                        }
                    }
                }
                JsonValue::Object(m)
            })
            .collect();
        JsonValue::object([
            ("sessionId", JsonValue::String(self.session_id.clone())),
            ("turnEpoch", JsonValue::Number(self.turn_epoch as f64)),
            (
                "baseStateDigest",
                JsonValue::String(self.base_state_digest.clone()),
            ),
            ("entries", JsonValue::Array(entries)),
        ])
    }

    /// Parse a camelCase JSON `effectLedger` object (from `runResult.effectLedger` or host
    /// `EffectLedgerRecorder`) into a typed [`EffectLedger`].
    pub fn from_json_value(j: &JsonValue) -> Result<Self, String> {
        let session_id = j
            .get("sessionId")
            .and_then(JsonValue::as_str)
            .unwrap_or("")
            .to_owned();
        let turn_epoch = j.get("turnEpoch").and_then(JsonValue::as_u64).unwrap_or(0);
        let base_state_digest = j
            .get("baseStateDigest")
            .and_then(JsonValue::as_str)
            .unwrap_or("")
            .to_owned();
        let arr = j
            .get("entries")
            .and_then(JsonValue::as_array)
            .ok_or_else(|| "effectLedger requires an 'entries' array".to_owned())?;
        let mut entries = Vec::with_capacity(arr.len());
        for (idx, item) in arr.iter().enumerate() {
            let call_seq = item
                .get("callSeq")
                .and_then(JsonValue::as_u64)
                .unwrap_or((idx + 1) as u64);
            let idempotency_key = item
                .get("idempotencyKey")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .to_owned();
            let tool = item
                .get("tool")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| format!("ledger entry #{idx} missing 'tool'"))?
                .to_owned();
            let effect_class = item
                .get("effectClass")
                .and_then(JsonValue::as_str)
                .and_then(EffectClass::from_str_opt)
                .unwrap_or(EffectClass::Effect);
            let requested_args_sha256 = item
                .get("requestedArgsSha256")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| format!("ledger entry #{idx} missing 'requestedArgsSha256'"))?
                .to_owned();
            let effective_args_sha256 = item
                .get("effectiveArgsSha256")
                .and_then(JsonValue::as_str)
                .unwrap_or(&requested_args_sha256)
                .to_owned();
            let is_async = item
                .get("isAsync")
                .and_then(JsonValue::as_bool)
                .unwrap_or(true);
            let status_str = item
                .get("status")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| format!("ledger entry #{idx} missing 'status'"))?;
            let status = match status_str {
                "pending" => EffectReceiptStatus::Pending,
                "not_dispatched" => EffectReceiptStatus::NotDispatched,
                "indeterminate" => EffectReceiptStatus::Indeterminate,
                "committed" => {
                    if item
                        .get("payloadRedacted")
                        .and_then(JsonValue::as_bool)
                        .unwrap_or(false)
                    {
                        return Err(format!(
                            "ledger entry #{idx} ('{tool}') has a redacted payload; host must supply the unredacted payload before resuming"
                        ));
                    }
                    let taint_bits = if let Some(h) = item.get("taintMaskHex").and_then(JsonValue::as_str) {
                        parse_hex_u64(h)?
                    } else {
                        item.get("taintBits").and_then(JsonValue::as_u64).unwrap_or(0)
                    };
                    let payload = if let Some(p) = item.get("payload") {
                        ReplayPayload::from_json_tagged(p)?
                    } else if let Some(r) = item.get("result") {
                        ReplayPayload::from_json(r)
                    } else {
                        ReplayPayload::Value(ReplayValue::Undefined)
                    };
                    EffectReceiptStatus::Committed {
                        payload,
                        taint_bits,
                    }
                }
                "failed" => {
                    let error = item
                        .get("error")
                        .and_then(JsonValue::as_str)
                        .unwrap_or("tool call failed")
                        .to_owned();
                    let cap_denied_reason = item
                        .get("capDeniedReason")
                        .and_then(JsonValue::as_str)
                        .map(ToOwned::to_owned);
                    EffectReceiptStatus::Failed {
                        error,
                        cap_denied_reason,
                    }
                }
                other => {
                    return Err(format!("ledger entry #{idx} unknown status '{other}'"));
                }
            };
            entries.push(EffectLedgerEntry {
                call_seq,
                idempotency_key,
                tool,
                effect_class,
                requested_args_sha256,
                effective_args_sha256,
                is_async,
                status,
            });
        }
        Ok(Self {
            session_id,
            turn_epoch,
            base_state_digest,
            entries,
        })
    }
}

/// Write-ahead sink invoked synchronously BEFORE tool dispatch (`record_intent`) and AFTER
/// settlement (`record_outcome`), enabling crash-safe durable recovery across worker death.
///
/// @ref LLP 0016.002#23-crash-safe-effectledger-write-ahead-effectsink--safe-resume_from — write-ahead EffectSink
pub trait EffectSink: Send + Sync {
    fn record_intent(&self, entry: &EffectLedgerEntry);
    fn record_outcome(&self, call_seq: u64, status: &EffectReceiptStatus);
}

/// Policy controlling behavior when `eval_resuming` diverges while unmatched `Committed`
/// `Effect` entries remain later in the ledger.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub enum DivergencePolicy {
    /// Fail closed (`AgentError::OrphanedCommittedEffects`) rather than risking duplicate writes.
    #[default]
    FailOnOrphanedCommitted,
    /// Explicitly allow switching to live execution under a fresh `turn_epoch` even with orphans.
    GoLiveWithOrphans,
}

#[derive(Clone, Debug)]
pub struct ResumeOptions {
    pub ledger: EffectLedger,
    pub replay_reads: bool,
    pub divergence_policy: DivergencePolicy,
}

/// Structured divergence diagnostics returned on offline replay mismatch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayDivergence {
    BaseStateMismatch {
        expected: String,
        actual: String,
    },
    ToolCallMismatch {
        call_seq: u64,
        expected_tool: String,
        actual_tool: String,
        expected_args_sha256: String,
        actual_args_sha256: String,
    },
    UnexpectedExtraCall {
        call_seq: u64,
        tool: String,
    },
    UnconsumedEvents {
        remaining: usize,
    },
    MissingArtifact {
        sha256: String,
    },
    FinalResultMismatch,
}

impl std::fmt::Display for ReplayDivergence {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::BaseStateMismatch { expected, actual } => write!(
                f,
                "replay base state mismatch (expected {expected}, actual {actual})"
            ),
            Self::ToolCallMismatch {
                call_seq,
                expected_tool,
                actual_tool,
                expected_args_sha256,
                actual_args_sha256,
            } => write!(
                f,
                "replay diverged at call #{call_seq}: expected {expected_tool}({expected_args_sha256}), got {actual_tool}({actual_args_sha256})"
            ),
            Self::UnexpectedExtraCall { call_seq, tool } => {
                write!(f, "replay encountered unexpected extra call #{call_seq} to '{tool}'")
            }
            Self::UnconsumedEvents { remaining } => {
                write!(f, "replay finished with {remaining} unconsumed journal event(s)")
            }
            Self::MissingArtifact { sha256 } => {
                write!(f, "replay missing artifact bytes for digest {sha256}")
            }
            Self::FinalResultMismatch => {
                write!(f, "replay final result did not match recorded bundle")
            }
        }
    }
}

pub fn parse_hex_u64(s: &str) -> Result<u64, String> {
    let trimmed = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")).unwrap_or(s);
    u64::from_str_radix(trimmed, 16).map_err(|_| format!("invalid hex u64 '{s}'"))
}

/// Deterministic canonical digest of tool arguments plus out-of-band artifact digests.
pub fn canonical_args_sha256(args: &JsonValue, artifact_digests: &[(String, String)]) -> String {
    let mut buf = args.to_json_string();
    if !artifact_digests.is_empty() {
        buf.push_str("\0artifacts:");
        for (path, digest) in artifact_digests {
            buf.push_str(path);
            buf.push('=');
            buf.push_str(digest);
            buf.push(';');
        }
    }
    sha256_hex(buf.as_bytes())
}

/// Compute a collision-free idempotency key bound to lineage, branch, turn epoch, call seq,
/// tool name, and canonical args digest (`LLP 0016.002 §2.3`).
pub fn compute_idempotency_key(
    session_id: &str,
    branch_id: &str,
    turn_epoch: u64,
    call_seq: u64,
    tool: &str,
    requested_args_sha256: &str,
) -> String {
    let raw = format!(
        "{session_id}|{branch_id}|{turn_epoch}|{call_seq}|{tool}|{requested_args_sha256}"
    );
    sha256_hex(raw.as_bytes())
}

pub fn sha256_hex(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(bytes);
    hex_encode(&h.finalize())
}

pub(crate) fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0xf) as usize] as char);
    }
    out
}

pub(crate) fn hex_decode(s: &str) -> Result<Vec<u8>, String> {
    if !s.len().is_multiple_of(2) {
        return Err("odd hex length".into());
    }
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for i in (0..bytes.len()).step_by(2) {
        let hi = hex_nibble(bytes[i])?;
        let lo = hex_nibble(bytes[i + 1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

fn hex_nibble(b: u8) -> Result<u8, String> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(format!("invalid hex digit '{}'", b as char)),
    }
}
