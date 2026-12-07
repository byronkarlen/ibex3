//! Durable [`EffectLedger`], write-ahead [`EffectSink`], [`ResumeOptions`],
//! [`ReplayDivergence`], and digest/hex helpers split out of [`crate::replay`] so every source
//! module stays comfortably under the 1,500-line structural cap (`LLP 0016.002 §2.3`).

use crate::json::JsonValue;
use crate::replay::ReplayPayload;
use crate::tools::EffectClass;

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
    #[cfg(feature = "subtle-crypto")]
    if let Some(digest) = ibex_web_core::try_sha256_hw(bytes) {
        return hex_encode(&digest);
    }
    use sha2::{Digest, Sha256};
    let mut h = Sha256::new();
    h.update(bytes);
    hex_encode(&h.finalize())
}

pub(crate) fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = Vec::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize]);
        out.push(HEX[(b & 0x0f) as usize]);
    }
    // SAFETY: `HEX` contains only ASCII bytes.
    unsafe { String::from_utf8_unchecked(out) }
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

#[cfg(test)]
mod wave5_tests {
    use super::*;
    use crate::json::{
        JsonValue, base64_decode, base64_encode, js_to_json, js_to_json_with_artifacts, json_to_js,
    };
    use crate::replay::ReplayValue;
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_seam::handle::{OpaqueHandleBrand, OpaqueHandleId, mint_opaque_handle_js};
    use ibex_vm::{Vm, VmConfig};

    #[test]
    fn sha256_hex_matches_reference_and_base64_handles_all_edges() {
        use sha2::{Digest, Sha256};
        for len in [0usize, 1, 55, 56, 63, 64, 65, 129, 1024] {
            let data: Vec<u8> = (0..len).map(|i| ((i * 31 + 7) & 0xff) as u8).collect();
            let got = sha256_hex(&data);
            let mut h = Sha256::new();
            h.update(&data);
            let want = hex_encode(&h.finalize());
            assert_eq!(got, want, "sha256_hex mismatch at len={len}");

            let b64 = base64_encode(&data);
            assert_eq!(base64_decode(&b64, len).unwrap(), data);
        }
        // Whitespace-containing base64 + padding validation + max_bytes cap
        assert_eq!(base64_decode(" SGVs\r\nbG8= \n", 16).unwrap(), b"Hello");
        assert!(base64_decode("AB=C", 16).is_err());
        assert!(base64_decode("AAAA==AA", 16).is_err());
        assert!(base64_decode("SGVsbG8=", 4).is_err());
    }

    #[test]
    fn js_json_with_artifacts_packed_double_and_replay_roundtrip() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let brand = OpaqueHandleBrand::register_in_vm(&mut vm);
        let hid = OpaqueHandleId {
            id: 42,
            generation: 1,
            tag: 1,
            account_partition_epoch: 0,
        };
        let h_val = mint_opaque_handle_js(&mut vm, brand, hid).unwrap();
        let r_h = vm.push_root(h_val);
        let ibc = compile_source(
            r#"
            globalThis.pd = [1.5, -0, NaN, Infinity, 42];
            globalThis.makePayload = (h) => ({ "a/b~c": [1, h], text: "hi \"there\"\n", n: -12345 });
            globalThis.cyc = {}; globalThis.cyc.self = globalThis.cyc;
            "#,
            &CompileOptions::default(),
        )
        .unwrap();
        vm.run_module(ibc).unwrap();
        let mk = vm.get_global("makePayload");
        let h_live = vm.root_at(r_h);
        let payload = vm.call_value(mk, ibex_value::Value::UNDEFINED, &[h_live]).unwrap();
        vm.pop_roots(r_h);

        let (jv, arts) = js_to_json_with_artifacts(&vm, payload, Some(brand), Some(1)).unwrap();
        assert_eq!(arts, vec![("/a~1b~0c/1".to_owned(), hid)]);
        let wire = jv.to_json_string();
        assert_eq!(JsonValue::parse(&wire).unwrap(), jv);
        let back_js = json_to_js(&mut vm, &jv).unwrap();
        assert_eq!(js_to_json(&vm, back_js).unwrap(), jv);

        let pd_val = vm.get_global("pd");
        let pd_json = js_to_json(&vm, pd_val).unwrap();
        assert_eq!(
            pd_json,
            JsonValue::Array(vec![
                JsonValue::Number(1.5),
                JsonValue::Number(-0.0),
                JsonValue::Null,
                JsonValue::Null,
                JsonValue::Number(42.0),
            ])
        );
        let rv = ReplayValue::from_js(&vm, pd_val).unwrap();
        let rv_js = rv.to_js(&mut vm).unwrap();
        assert_eq!(ReplayValue::from_js(&vm, rv_js).unwrap(), rv);

        let cyc = vm.get_global("cyc");
        assert!(js_to_json(&vm, cyc).is_err());
        assert!(ReplayValue::from_js(&vm, cyc).is_err());
    }
}
