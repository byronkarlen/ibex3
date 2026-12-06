//! Canonical `camelCase` NDJSON v1 wire protocol helpers (`protocolVersion: 1`)
//! for `ibex3-agent` (`LLP 0016.005 §2.3`).
//!
//! Encodes 64-bit taint masks losslessly as hex strings (`taintMaskHex`) alongside safe fields
//! so JavaScript clients never lose bits above `Number.MAX_SAFE_INTEGER`.

use crate::approval::ApprovalRequest;
use crate::driver::AsyncCallRequest;
use crate::json::JsonValue;
use crate::os_sandbox::OsSandboxLevel;
use crate::preflight::{PreflightDiagnostic, StaticCapabilityManifest};
use crate::sandbox::{AgentTurnReport, CheckReport, SessionBindingSummary};
use crate::session::CheckpointArtifactManifestEntry;
use crate::tools::{EffectClass, ToolMeta, ToolRegistry};
use crate::trace::console_level_str;
use ibex_compile::CompileDiagnostic;
use ibex_vm::inspect_hooks::ResolvedFrame;
use std::collections::BTreeMap;

pub const WORKER_PROTOCOL_VERSION: u32 = 1;

pub fn make_error_frame(id: Option<&str>, code: &str, message: &str) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("type".into(), JsonValue::String("error".into()));
    if let Some(rid) = id {
        m.insert("id".into(), JsonValue::String(rid.to_owned()));
    }
    m.insert("code".into(), JsonValue::String(code.to_owned()));
    m.insert("message".into(), JsonValue::String(message.to_owned()));
    JsonValue::Object(m)
}

pub fn make_ok_frame(id: Option<&str>, kind: &str, extra: Vec<(&str, JsonValue)>) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("type".into(), JsonValue::String(kind.to_owned()));
    if let Some(rid) = id {
        m.insert("id".into(), JsonValue::String(rid.to_owned()));
    }
    m.insert("ok".into(), JsonValue::Bool(true));
    for (k, v) in extra {
        m.insert(k.to_owned(), v);
    }
    JsonValue::Object(m)
}

pub fn compile_diag_to_json(d: &CompileDiagnostic) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("file".into(), JsonValue::String(d.file.clone()));
    m.insert("line".into(), JsonValue::Number(d.line as f64));
    m.insert("col".into(), JsonValue::Number(d.col as f64));
    m.insert("code".into(), JsonValue::String(d.code.clone()));
    m.insert("message".into(), JsonValue::String(d.message.clone()));
    if let Some(ref sl) = d.source_line {
        m.insert("sourceLine".into(), JsonValue::String(sl.clone()));
    }
    JsonValue::Object(m)
}

pub fn preflight_diag_to_json(d: &PreflightDiagnostic) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("file".into(), JsonValue::String(d.file.clone()));
    m.insert("line".into(), JsonValue::Number(d.line as f64));
    m.insert("col".into(), JsonValue::Number(d.col as f64));
    m.insert(
        "severity".into(),
        JsonValue::String(d.severity.as_str().to_owned()),
    );
    m.insert("code".into(), JsonValue::String(d.code.clone()));
    m.insert("message".into(), JsonValue::String(d.message.clone()));
    if let Some(ref h) = d.hint {
        m.insert("hint".into(), JsonValue::String(h.clone()));
    }
    JsonValue::Object(m)
}

pub fn frame_to_json(f: &ResolvedFrame) -> JsonValue {
    JsonValue::object([
        ("fnName", JsonValue::String(f.fn_name.clone())),
        ("sourceFile", JsonValue::String(f.source_file.clone())),
        ("line", JsonValue::Number(f.line as f64)),
        ("col", JsonValue::Number(f.col as f64)),
    ])
}

pub fn manifest_to_json(m: &StaticCapabilityManifest) -> JsonValue {
    let mut out = BTreeMap::new();
    out.insert(
        "tools".into(),
        JsonValue::Array(m.tools.iter().cloned().map(JsonValue::String).collect()),
    );
    out.insert(
        "maxEffect".into(),
        match m.max_effect {
            Some(e) => JsonValue::String(e.as_str().into()),
            None => JsonValue::Null,
        },
    );
    out.insert("open".into(), JsonValue::Bool(m.open));
    if !m.open_reasons.is_empty() {
        out.insert(
            "openReasons".into(),
            JsonValue::Array(
                m.open_reasons
                    .iter()
                    .cloned()
                    .map(JsonValue::String)
                    .collect(),
            ),
        );
    }
    JsonValue::Object(out)
}

pub fn make_tool_call_frame(
    run_id: &str,
    req: &AsyncCallRequest,
    wire_artifact_ids: &[Option<u64>],
) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("type".into(), JsonValue::String("toolCall".into()));
    m.insert("runId".into(), JsonValue::String(run_id.to_owned()));
    m.insert("callId".into(), JsonValue::Number(req.call_id as f64));
    m.insert("callSeq".into(), JsonValue::Number(req.call_seq as f64));
    m.insert("turnEpoch".into(), JsonValue::Number(req.turn_epoch as f64));
    m.insert(
        "runGeneration".into(),
        JsonValue::Number(req.run_generation as f64),
    );
    m.insert(
        "idempotencyKey".into(),
        JsonValue::String(req.idempotency_key.clone()),
    );
    m.insert(
        "requestedArgsSha256".into(),
        JsonValue::String(req.requested_args_sha256.clone()),
    );
    m.insert(
        "effectiveArgsSha256".into(),
        JsonValue::String(req.effective_args_sha256.clone()),
    );
    m.insert("tool".into(), JsonValue::String(req.tool_name.clone()));
    m.insert(
        "effectClass".into(),
        JsonValue::String(req.effect_class.as_str().into()),
    );
    m.insert("args".into(), req.args.clone());
    if !req.artifacts.is_empty() {
        let arts = req
            .artifacts
            .iter()
            .enumerate()
            .map(|(idx, (path, rec))| {
                let mut am = BTreeMap::new();
                if let Some(Some(wid)) = wire_artifact_ids.get(idx) {
                    am.insert("artifactId".into(), JsonValue::Number(*wid as f64));
                }
                am.insert("path".into(), JsonValue::String(path.clone()));
                am.insert("sha256".into(), JsonValue::String(rec.internal_sha256.clone()));
                am.insert("byteLength".into(), JsonValue::Number(rec.bytes.len() as f64));
                am.insert("mediaType".into(), JsonValue::String(rec.media_type.clone()));
                am.insert(
                    "taintMaskHex".into(),
                    JsonValue::String(format!("0x{:x}", rec.taint_mask)),
                );
                am.insert("guestReadable".into(), JsonValue::Bool(rec.guest_readable));
                JsonValue::Object(am)
            })
            .collect();
        m.insert("artifacts".into(), JsonValue::Array(arts));
    }
    JsonValue::Object(m)
}

pub fn make_cancel_tool_frame(run_id: &str, call_id: u64, reason: &str) -> JsonValue {
    JsonValue::object([
        ("type", JsonValue::String("cancelTool".into())),
        ("runId", JsonValue::String(run_id.to_owned())),
        ("callId", JsonValue::Number(call_id as f64)),
        ("reason", JsonValue::String(reason.to_owned())),
    ])
}

pub fn make_approval_required_frame(run_id: &str, req: &ApprovalRequest) -> JsonValue {
    JsonValue::object([
        ("type", JsonValue::String("approvalRequired".into())),
        ("runId", JsonValue::String(run_id.to_owned())),
        ("approvalId", JsonValue::Number(req.approval_id as f64)),
        ("callId", JsonValue::Number(req.call_id as f64)),
        ("callSeq", JsonValue::Number(req.call_seq as f64)),
        ("tool", JsonValue::String(req.tool.clone())),
        ("effectClass", JsonValue::String(req.effect_class.as_str().into())),
        ("args", req.args.clone()),
        (
            "taintMaskHex",
            JsonValue::String(format!("0x{:x}", req.taint_mask)),
        ),
    ])
}

pub fn make_paused_frame(
    run_id: &str,
    frames: &[ResolvedFrame],
    fuel_spent: u64,
    waiting_on_host: bool,
) -> JsonValue {
    JsonValue::object([
        ("type", JsonValue::String("paused".into())),
        ("runId", JsonValue::String(run_id.to_owned())),
        ("fuelSpent", JsonValue::Number(fuel_spent as f64)),
        ("waitingOnHost", JsonValue::Bool(waiting_on_host)),
        (
            "frames",
            JsonValue::Array(frames.iter().map(frame_to_json).collect()),
        ),
    ])
}

pub struct RunResultWireExtras<'a> {
    pub dropped_logs: u64,
    pub replay_bundle_json: Option<String>,
    pub public_result_artifact_id: Option<u64>,
    pub turn_epoch: u64,
    pub base_state_digest: &'a str,
    pub plan_id: Option<&'a str>,
    pub pre_turn_checkpoint_id: Option<&'a str>,
    pub effect_ledger: Option<JsonValue>,
}

pub fn turn_report_to_run_result_frame(
    run_id: &str,
    report: &AgentTurnReport,
    extras: RunResultWireExtras<'_>,
) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("type".into(), JsonValue::String("runResult".into()));
    m.insert("runId".into(), JsonValue::String(run_id.to_owned()));
    m.insert("ok".into(), JsonValue::Bool(report.ok));
    m.insert("exitCode".into(), JsonValue::Number(report.exit_code() as f64));
    m.insert("turnEpoch".into(), JsonValue::Number(extras.turn_epoch as f64));
    m.insert(
        "baseStateDigest".into(),
        JsonValue::String(extras.base_state_digest.to_owned()),
    );
    if let Some(pid) = extras.plan_id {
        m.insert("planId".into(), JsonValue::String(pid.to_owned()));
    }
    if let Some(cid) = extras.pre_turn_checkpoint_id {
        m.insert(
            "preTurnCheckpointId".into(),
            JsonValue::String(cid.to_owned()),
        );
    }
    if let Some(ref j) = report.result_json {
        if let Some(pub_id) = extras.public_result_artifact_id
            && let JsonValue::Object(mut obj) = j.clone()
            && obj.contains_key("artifactId")
        {
            obj.insert("artifactId".into(), JsonValue::Number(pub_id as f64));
            m.insert("result".into(), JsonValue::Object(obj));
        } else {
            m.insert("result".into(), j.clone());
        }
    }
    if let Some(ref s) = report.result_summary {
        m.insert("resultSummary".into(), JsonValue::String(s.clone()));
    }
    if let Some(pub_id) = extras.public_result_artifact_id {
        m.insert("resultArtifactId".into(), JsonValue::Number(pub_id as f64));
    }
    m.insert("fuelSpent".into(), JsonValue::Number(report.fuel_spent as f64));
    m.insert(
        "heapChargedBytes".into(),
        JsonValue::Number(report.heap_charged_bytes as f64),
    );
    m.insert(
        "taintMaskHex".into(),
        JsonValue::String(format!("0x{:x}", report.taint_mask)),
    );
    m.insert(
        "droppedLogs".into(),
        JsonValue::Number(extras.dropped_logs as f64),
    );
    m.insert(
        "cancelledDanglingCalls".into(),
        JsonValue::Number(report.cancelled_dangling_calls as f64),
    );
    m.insert(
        "logs".into(),
        JsonValue::Array(
            report
                .logs
                .iter()
                .map(|l| {
                    JsonValue::object([
                        ("level", JsonValue::String(console_level_str(l.level).into())),
                        ("message", JsonValue::String(l.message.clone())),
                    ])
                })
                .collect(),
        ),
    );
    m.insert("logsTruncated".into(), JsonValue::Bool(report.logs_truncated));
    m.insert(
        "toolCalls".into(),
        JsonValue::Array(
            report
                .tool_calls
                .iter()
                .map(|c| {
                    let mut cm = BTreeMap::new();
                    cm.insert("seq".into(), JsonValue::Number(c.seq as f64));
                    cm.insert("callId".into(), JsonValue::Number(c.call_id as f64));
                    cm.insert("tool".into(), JsonValue::String(c.tool.clone()));
                    cm.insert("ok".into(), JsonValue::Bool(c.ok));
                    cm.insert("staged".into(), JsonValue::Bool(c.staged));
                    cm.insert("effect".into(), JsonValue::String(c.effect.as_str().into()));
                    if let Some(ref e) = c.error {
                        cm.insert("error".into(), JsonValue::String(e.clone()));
                    }
                    if let Some(ref sh) = c.result_shape {
                        cm.insert("resultShape".into(), JsonValue::String(sh.clone()));
                    }
                    JsonValue::Object(cm)
                })
                .collect(),
        ),
    );
    if !report.staged_effects.is_empty() {
        m.insert(
            "stagedEffects".into(),
            JsonValue::Array(
                report
                    .staged_effects
                    .iter()
                    .map(|s| {
                        JsonValue::object([
                            ("seq", JsonValue::Number(s.seq as f64)),
                            ("tool", JsonValue::String(s.tool.clone())),
                            ("args", s.args.clone()),
                        ])
                    })
                    .collect(),
            ),
        );
    }
    if let Some(ref man) = report.manifest {
        m.insert("manifest".into(), manifest_to_json(man));
    }
    if !report.preflight_diagnostics.is_empty() {
        m.insert(
            "preflightDiagnostics".into(),
            JsonValue::Array(
                report
                    .preflight_diagnostics
                    .iter()
                    .map(preflight_diag_to_json)
                    .collect(),
            ),
        );
    }
    if let Some(ref h) = report.hint {
        m.insert("hint".into(), JsonValue::String(h.clone()));
    }
    if let Some(ref rendered) = report.rendered {
        m.insert("rendered".into(), JsonValue::String(rendered.clone()));
    }
    if let Some(ref tr) = report.trace {
        let mut tm = BTreeMap::new();
        tm.insert(
            "fuelHotspots".into(),
            JsonValue::Array(
                tr.fuel_hotspots
                    .iter()
                    .map(|h| {
                        JsonValue::object([
                            ("fnName", JsonValue::String(h.fn_name.clone())),
                            ("sourceFile", JsonValue::String(h.source_file.clone())),
                            ("line", JsonValue::Number(h.line as f64)),
                            ("col", JsonValue::Number(h.col as f64)),
                            ("samples", JsonValue::Number(h.samples as f64)),
                        ])
                    })
                    .collect(),
            ),
        );
        tm.insert(
            "oomShapes".into(),
            JsonValue::Array(
                tr.oom_shapes
                    .iter()
                    .map(|s| {
                        JsonValue::object([
                            ("shape", JsonValue::String(s.shape_label.clone())),
                            ("count", JsonValue::Number(s.count as f64)),
                            ("approxBytes", JsonValue::Number(s.approx_bytes as f64)),
                        ])
                    })
                    .collect(),
            ),
        );
        tm.insert(
            "stateDiff".into(),
            JsonValue::object([
                (
                    "added",
                    JsonValue::Array(
                        tr.state_diff
                            .added
                            .iter()
                            .cloned()
                            .map(JsonValue::String)
                            .collect(),
                    ),
                ),
                (
                    "changed",
                    JsonValue::Array(
                        tr.state_diff
                            .changed
                            .iter()
                            .cloned()
                            .map(JsonValue::String)
                            .collect(),
                    ),
                ),
                (
                    "removed",
                    JsonValue::Array(
                        tr.state_diff
                            .removed
                            .iter()
                            .cloned()
                            .map(JsonValue::String)
                            .collect(),
                    ),
                ),
            ]),
        );
        tm.insert(
            "retainedInRegister".into(),
            JsonValue::Bool(tr.retained_in_register),
        );
        m.insert("trace".into(), JsonValue::Object(tm));
    }
    if let Some(ref err) = report.error {
        let mut em = BTreeMap::new();
        em.insert("kind".into(), JsonValue::String(err.kind.clone()));
        em.insert("message".into(), JsonValue::String(err.message.clone()));
        if !err.diagnostics.is_empty() {
            em.insert(
                "diagnostics".into(),
                JsonValue::Array(err.diagnostics.iter().map(compile_diag_to_json).collect()),
            );
        }
        if let Some(ref th) = err.thrown {
            em.insert("capDenied".into(), JsonValue::Bool(th.is_cap_denied()));
            if let Some(ref r) = th.cap_reason {
                em.insert("capReason".into(), JsonValue::String(r.clone()));
            }
            if !th.vm_frames.is_empty() {
                em.insert(
                    "vmFrames".into(),
                    JsonValue::Array(th.vm_frames.iter().map(frame_to_json).collect()),
                );
            }
        }
        m.insert("error".into(), JsonValue::Object(em));
    }
    if let Some(bundle_str) = extras.replay_bundle_json {
        m.insert("replayBundle".into(), JsonValue::String(bundle_str));
    }
    if let Some(ledger_val) = extras.effect_ledger {
        m.insert("effectLedger".into(), ledger_val);
    }
    JsonValue::Object(m)
}

/// Parse an `initTools` array accepting BOTH native ibex3 tool descriptors (including lossless
/// 64-bit hex taint masks `taintsHex` / `forbidsTaintHex`) AND standard MCP `tools/list` shapes.
pub fn parse_init_tools(arr: &[JsonValue]) -> Result<ToolRegistry, String> {
    let mut reg = ToolRegistry::new();
    for item in arr {
        let mut meta = ToolMeta::from_mcp_tool_json(item, true)?;
        if let Some(eff_v) = item.get("effect") {
            let eff_s = eff_v
                .as_str()
                .ok_or_else(|| format!("tool '{}': effect must be a string", meta.name))?;
            meta.effect = EffectClass::from_str_opt(eff_s)
                .ok_or_else(|| format!("tool '{}': unknown effect '{eff_s}'", meta.name))?;
        }
        if let Some(th) = item.get("taintsHex") {
            let s = th
                .as_str()
                .ok_or_else(|| format!("tool '{}': taintsHex must be a hex string", meta.name))?;
            meta.taints = crate::replay::parse_hex_u64(s)
                .map_err(|e| format!("tool '{}': invalid taintsHex: {e}", meta.name))?;
        } else if let Some(t) = item.get("taints") {
            meta.taints = t
                .as_u64()
                .ok_or_else(|| format!("tool '{}': taints must be an unsigned integer", meta.name))?;
        }
        if let Some(fth) = item.get("forbidsTaintHex") {
            let s = fth.as_str().ok_or_else(|| {
                format!("tool '{}': forbidsTaintHex must be a hex string", meta.name)
            })?;
            meta.forbids_taint = crate::replay::parse_hex_u64(s)
                .map_err(|e| format!("tool '{}': invalid forbidsTaintHex: {e}", meta.name))?;
        } else if let Some(ft) = item.get("forbidsTaint") {
            meta.forbids_taint = ft.as_u64().ok_or_else(|| {
                format!(
                    "tool '{}': forbidsTaint must be an unsigned integer",
                    meta.name
                )
            })?;
        }
        if let Some(ad) = item.get("allowsDeclassify") {
            meta.allows_declassify = ad.as_bool().ok_or_else(|| {
                format!("tool '{}': allowsDeclassify must be a boolean", meta.name)
            })?;
        }
        if let Some(cap) = item.get("maxCallsPerTask") {
            let n = cap.as_u64().ok_or_else(|| {
                format!(
                    "tool '{}': maxCallsPerTask must be an unsigned integer",
                    meta.name
                )
            })?;
            meta.max_calls_per_task = Some(n.min(u32::MAX as u64) as u32);
        }
        if let Some(os) = item.get("outputSchema")
            && !matches!(os, JsonValue::Null)
        {
            meta.output_schema = Some(os.clone());
        }
        reg.register_async(meta)?;
    }
    Ok(reg)
}

#[allow(clippy::too_many_arguments)]
pub fn make_describe_frame(
    id: Option<&str>,
    sandbox_level: OsSandboxLevel,
    max_frame_bytes: usize,
    web_core_labels: &[String],
    environment_card: &str,
    dts: &str,
    workspace_paths: &[String],
    session_id: &str,
    bindings: &[SessionBindingSummary],
    base_state_digest: &str,
    turn_epoch: u64,
) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("type".into(), JsonValue::String("describeResult".into()));
    if let Some(rid) = id {
        m.insert("id".into(), JsonValue::String(rid.to_owned()));
    }
    m.insert(
        "protocolVersion".into(),
        JsonValue::Number(WORKER_PROTOCOL_VERSION as f64),
    );
    m.insert("sessionId".into(), JsonValue::String(session_id.to_owned()));
    m.insert(
        "baseStateDigest".into(),
        JsonValue::String(base_state_digest.to_owned()),
    );
    m.insert("turnEpoch".into(), JsonValue::Number(turn_epoch as f64));
    m.insert(
        "sandboxOsActive".into(),
        JsonValue::Bool(sandbox_level.is_active()),
    );
    m.insert(
        "sandboxOsLevel".into(),
        JsonValue::String(sandbox_level.as_str().into()),
    );
    m.insert(
        "maxFrameBytes".into(),
        JsonValue::Number(max_frame_bytes as f64),
    );
    m.insert(
        "webCore".into(),
        JsonValue::Array(
            web_core_labels
                .iter()
                .cloned()
                .map(JsonValue::String)
                .collect(),
        ),
    );
    m.insert(
        "environmentCard".into(),
        JsonValue::String(environment_card.to_owned()),
    );
    m.insert("dts".into(), JsonValue::String(dts.to_owned()));
    m.insert(
        "workspaceModules".into(),
        JsonValue::Array(
            workspace_paths
                .iter()
                .cloned()
                .map(JsonValue::String)
                .collect(),
        ),
    );
    m.insert(
        "bindings".into(),
        JsonValue::Array(
            bindings
                .iter()
                .map(|b| {
                    JsonValue::object([
                        ("name", JsonValue::String(b.name.clone())),
                        ("isConst", JsonValue::Bool(b.is_const)),
                        ("summary", JsonValue::String(b.summary.clone())),
                        ("inferredTsType", JsonValue::String(b.inferred_ts_type.clone())),
                    ])
                })
                .collect(),
        ),
    );
    JsonValue::Object(m)
}

pub fn make_check_result_frame(id: Option<&str>, rep: &CheckReport) -> JsonValue {
    let mut m = BTreeMap::new();
    m.insert("type".into(), JsonValue::String("checkResult".into()));
    if let Some(rid) = id {
        m.insert("id".into(), JsonValue::String(rid.to_owned()));
    }
    m.insert("ok".into(), JsonValue::Bool(rep.ok));
    if let Some(ref man) = rep.manifest {
        m.insert("manifest".into(), manifest_to_json(man));
    }
    m.insert(
        "preflightDiagnostics".into(),
        JsonValue::Array(
            rep.preflight_diagnostics
                .iter()
                .map(preflight_diag_to_json)
                .collect(),
        ),
    );
    if !rep.compile_diagnostics.is_empty() {
        m.insert(
            "compileDiagnostics".into(),
            JsonValue::Array(
                rep.compile_diagnostics
                    .iter()
                    .map(compile_diag_to_json)
                    .collect(),
            ),
        );
    }
    m.insert(
        "declaredBindings".into(),
        JsonValue::Array(
            rep.declared_bindings
                .iter()
                .cloned()
                .map(JsonValue::String)
                .collect(),
        ),
    );
    if let Some(ref err) = rep.error {
        m.insert("error".into(), JsonValue::String(err.clone()));
    }
    JsonValue::Object(m)
}

pub fn artifact_manifest_to_json(
    entries: &[(CheckpointArtifactManifestEntry, Option<u64>)],
) -> JsonValue {
    JsonValue::Array(
        entries
            .iter()
            .map(|(e, wire_id)| {
                let mut m = BTreeMap::new();
                if let Some(aid) = wire_id {
                    m.insert("artifactId".into(), JsonValue::Number(*aid as f64));
                }
                m.insert("sha256".into(), JsonValue::String(e.sha256.clone()));
                m.insert("byteLength".into(), JsonValue::Number(e.byte_length as f64));
                m.insert("mediaType".into(), JsonValue::String(e.media_type.clone()));
                if let Some(ref lbl) = e.label {
                    m.insert("label".into(), JsonValue::String(lbl.clone()));
                }
                m.insert(
                    "taintMaskHex".into(),
                    JsonValue::String(format!("0x{:x}", e.taint_mask)),
                );
                m.insert("guestReadable".into(), JsonValue::Bool(e.guest_readable));
                JsonValue::Object(m)
            })
            .collect(),
    )
}
