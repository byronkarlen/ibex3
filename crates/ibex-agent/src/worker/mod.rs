//! Unified `ibex3-agent` NDJSON v1 worker runtime built directly over [`crate::AgentSession`],
//! [`crate::driver::AsyncToolHost`], and [`crate::os_sandbox`] (`LLP 0016.005 §2.3–2.4`).
//!
//! Host process ALWAYS remains authoritative over tool execution, grants, and aggregate budgets
//! across worker respawns.

pub mod io;
pub mod protocol;

use crate::approval::{ApprovalDecision, ApprovalRequest, EffectApprovalGate};
use crate::artifacts::ArtifactHandleRecord;
use crate::driver::{
    AsyncCallError, AsyncCallReply, AsyncCallRequest, AsyncReturnPayload, AsyncToolHost,
    AsyncWaitStatus, PauseAction, PauseHandler,
};
use crate::json::{JsonValue, base64_decode};
use crate::os_sandbox::{
    OsSandboxLevel, OsSandboxMode, apply_stage1_single_threaded, apply_stage3_post_threads,
};
use crate::preflight::TurnGrantPolicy;
use crate::replay::{ReplayBundle, parse_hex_u64};
use crate::sandbox::{AgentSandboxConfig, PreparedTurn, ReplayLimits, TurnOptions};
use crate::session::{AgentSession, Checkpoint};
use crate::tools::{TaskBudget, ToolRegistry};
use crate::worker::io::{BoundedStdinReader, BoundedStdoutWriter, DEFAULT_MAX_FRAME_BYTES, InboundFrame};
use crate::worker::protocol::{
    make_approval_required_frame, make_cancel_tool_frame, make_describe_frame, make_error_frame,
    make_ok_frame, make_paused_frame, make_tool_call_frame, parse_init_tools,
    turn_report_to_run_result_frame,
};
use crate::trace::console_level_str;
use ibex_seam::handle::OpaqueHandleId;
use ibex_vm::inspect_hooks::ResolvedFrame;
use ibex_vm::{InterruptHandle, InterruptKind};
use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;
use std::time::{Duration, Instant};

pub const MAX_TURN_FUEL_CEILING: u64 = 500_000_000;
pub const MAX_TURN_TIMEOUT_CEILING_MS: u64 = 300_000;

/// Startup configuration for [`run_worker`].
pub struct WorkerConfig {
    pub sandbox_config: AgentSandboxConfig,
    pub task_budget: Arc<TaskBudget>,
    pub max_frame_bytes: usize,
    pub os_sandbox: OsSandboxMode,
    /// Hard upper bound on per-turn NDJSON `fuel` / `fuelBudget` overrides.
    pub fuel_ceiling: u64,
    /// Hard upper bound on per-turn NDJSON `timeoutMs` overrides.
    pub timeout_ceiling: Duration,
}

impl Default for WorkerConfig {
    fn default() -> Self {
        Self {
            sandbox_config: AgentSandboxConfig::default(),
            task_budget: Arc::new(TaskBudget::default()),
            max_frame_bytes: DEFAULT_MAX_FRAME_BYTES,
            os_sandbox: OsSandboxMode::Off,
            fuel_ceiling: MAX_TURN_FUEL_CEILING,
            timeout_ceiling: Duration::from_millis(MAX_TURN_TIMEOUT_CEILING_MS),
        }
    }
}

const MAX_ACTIVE_UPLOADS: usize = 16;
const MAX_AGGREGATE_UPLOAD_BYTES: usize = 64 * 1024 * 1024;
const MAX_PREPARED_TURNS: usize = 64;

struct ChunkedArtifactUpload {
    media_type: String,
    label: Option<String>,
    taint_mask: u64,
    guest_readable: bool,
    buf: Vec<u8>,
}

/// NDJSON implementation of [`AsyncToolHost`] + [`PauseHandler`] bridging `AgentSession` to stdio.
struct NdjsonTurnBridge<'a> {
    run_id: String,
    stdin: &'a BoundedStdinReader,
    stdout: &'a BoundedStdoutWriter,
    deferred_frames: Vec<InboundFrame>,
    artifact_handles: &'a HashMap<u64, OpaqueHandleId>,
    submitted_generations: HashMap<u64, u64>,
    fatal_oversized: bool,
}

impl<'a> NdjsonTurnBridge<'a> {
    fn new(
        run_id: String,
        stdin: &'a BoundedStdinReader,
        stdout: &'a BoundedStdoutWriter,
        artifact_handles: &'a HashMap<u64, OpaqueHandleId>,
    ) -> Self {
        Self {
            run_id,
            stdin,
            stdout,
            deferred_frames: Vec::new(),
            artifact_handles,
            submitted_generations: HashMap::new(),
            fatal_oversized: false,
        }
    }

    fn flush_deferred_to_stdin(&mut self) {
        for f in self.deferred_frames.drain(..).rev() {
            self.stdin.push_front(f);
        }
    }

    fn parse_tool_result(&self, j: &JsonValue) -> Option<AsyncCallReply> {
        let call_id = j.get("callId").and_then(JsonValue::as_u64)?;
        let run_generation = j
            .get("runGeneration")
            .and_then(JsonValue::as_u64)
            .filter(|&g| g != 0)
            .unwrap_or_else(|| self.submitted_generations.get(&call_id).copied().unwrap_or(0));
        let ok = j.get("ok").and_then(JsonValue::as_bool).unwrap_or(true);
        // Strictly reject malformed explicit taint classifications instead of downgrading to 0!
        let taint_bits = match parse_optional_taint_bits(j) {
            Ok(bits) => bits,
            Err(e) => {
                return Some(AsyncCallReply {
                    call_id,
                    run_generation,
                    outcome: Err(AsyncCallError {
                        message: format!("invalid toolResult taint classification: {e}"),
                        cap_denied_reason: None,
                    }),
                    taint_bits: 0,
                });
            }
        };
        let outcome = if ok {
            if let Some(b64) = j.get("bytesBase64").and_then(JsonValue::as_str) {
                match base64_decode(b64, 16 * 1024 * 1024) {
                    Ok(bytes) => Ok(AsyncReturnPayload::Bytes(bytes)),
                    Err(e) => Err(AsyncCallError {
                        message: format!("invalid bytesBase64: {e}"),
                        cap_denied_reason: None,
                    }),
                }
            } else if let Some(aid) = j.get("artifactId").and_then(JsonValue::as_u64) {
                match self.artifact_handles.get(&aid).copied() {
                    Some(hid) => Ok(AsyncReturnPayload::Artifact(hid)),
                    None => Err(AsyncCallError {
                        message: format!("unknown artifactId {aid}"),
                        cap_denied_reason: None,
                    }),
                }
            } else {
                let val = j
                    .get("result")
                    .or_else(|| j.get("value"))
                    .cloned()
                    .unwrap_or(JsonValue::Null);
                Ok(AsyncReturnPayload::Json(val))
            }
        } else {
            let denied = j.get("denied").and_then(JsonValue::as_bool).unwrap_or(false);
            let reason = j
                .get("capDeniedReason")
                .and_then(JsonValue::as_str)
                .map(ToOwned::to_owned)
                .or_else(|| denied.then(|| "host_denied".to_owned()));
            let msg = j
                .get("error")
                .and_then(JsonValue::as_str)
                .unwrap_or("tool call failed")
                .to_owned();
            Err(AsyncCallError {
                message: msg,
                cap_denied_reason: reason,
            })
        };
        Some(AsyncCallReply {
            call_id,
            run_generation,
            outcome,
            taint_bits,
        })
    }
}

impl AsyncToolHost for NdjsonTurnBridge<'_> {
    fn submit(&mut self, req: AsyncCallRequest) -> Result<(), String> {
        self.submitted_generations
            .insert(req.call_id, req.run_generation);
        let frame = make_tool_call_frame(&self.run_id, &req);
        self.stdout.send_control(&frame);
        Ok(())
    }

    fn recv_next(
        &mut self,
        wait_until: Option<Instant>,
        interrupt: Option<&InterruptHandle>,
    ) -> AsyncWaitStatus {
        loop {
            if let Some(ih) = interrupt {
                match ih.state() {
                    InterruptKind::Abort => return AsyncWaitStatus::Interrupted,
                    InterruptKind::Pause => return AsyncWaitStatus::Paused,
                    InterruptKind::None => {}
                }
            }
            match self.stdin.recv_timeout(wait_until, interrupt) {
                None => {
                    if let Some(ih) = interrupt {
                        match ih.state() {
                            InterruptKind::Abort => return AsyncWaitStatus::Interrupted,
                            InterruptKind::Pause => return AsyncWaitStatus::Paused,
                            InterruptKind::None => {}
                        }
                    }
                    return AsyncWaitStatus::Timeout;
                }
                Some(InboundFrame::Eof) => return AsyncWaitStatus::Closed,
                Some(InboundFrame::Oversized(n)) => {
                    self.fatal_oversized = true;
                    self.stdout.send_control(&make_error_frame(
                        Some(&self.run_id),
                        "frame_too_large",
                        &format!("inbound frame ({n} bytes) exceeded maxFrameBytes during active run"),
                    ));
                    return AsyncWaitStatus::Interrupted;
                }
                Some(InboundFrame::InvalidJson(e)) => {
                    self.stdout.send_control(&make_error_frame(
                        Some(&self.run_id),
                        "invalid_json",
                        &e,
                    ));
                }
                Some(InboundFrame::Json(j)) => {
                    let ty = j.get("type").and_then(JsonValue::as_str).unwrap_or("");
                    match ty {
                        "toolResult" => {
                            if let Some(reply) = self.parse_tool_result(&j) {
                                return AsyncWaitStatus::Reply(reply);
                            }
                        }
                        "cancel" | "abort" => return AsyncWaitStatus::Interrupted,
                        "pause" => return AsyncWaitStatus::Paused,
                        _ => {
                            let req_id = j.get("id").and_then(JsonValue::as_str);
                            self.stdout.send_control(&make_error_frame(
                                req_id,
                                "worker_busy",
                                &format!("cannot execute '{ty}' while run '{}' is active", self.run_id),
                            ));
                        }
                    }
                }
            }
        }
    }

    fn cancel(&mut self, call_id: u64, reason: &str) {
        let frame = make_cancel_tool_frame(&self.run_id, call_id, reason);
        self.stdout.send_control(&frame);
    }

    fn request_approval(
        &mut self,
        req: &ApprovalRequest,
        timeout: Duration,
        interrupt: Option<&InterruptHandle>,
    ) -> Option<ApprovalDecision> {
        self.stdout
            .send_control(&make_approval_required_frame(&self.run_id, req));
        let deadline = Instant::now() + timeout;
        let decision = loop {
            match self.stdin.recv_timeout_abort_only(Some(deadline), interrupt) {
                None => {
                    if let Some(ih) = interrupt
                        && ih.state() == InterruptKind::Abort
                    {
                        break Some(ApprovalDecision::Deny("aborted while awaiting approval".into()));
                    }
                    if Instant::now() >= deadline {
                        break Some(ApprovalDecision::Deny("approval timed out".into()));
                    }
                }
                Some(InboundFrame::Eof) => {
                    break Some(ApprovalDecision::Deny("host disconnected".into()));
                }
                Some(InboundFrame::Oversized(_)) => {
                    self.fatal_oversized = true;
                    break Some(ApprovalDecision::Deny("oversized frame".into()));
                }
                Some(InboundFrame::InvalidJson(e)) => {
                    self.stdout
                        .send_control(&make_error_frame(Some(&self.run_id), "invalid_json", &e));
                }
                Some(InboundFrame::Json(j)) => {
                    let ty = j.get("type").and_then(JsonValue::as_str).unwrap_or("");
                    match ty {
                        "approvalDecision" => {
                            let aid = j.get("approvalId").and_then(JsonValue::as_u64).unwrap_or(0);
                            if aid != req.approval_id {
                                continue;
                            }
                            let dec = j.get("decision").and_then(JsonValue::as_str).unwrap_or("deny");
                            break match dec {
                                "approve" => {
                                    if let Some(ov) = j.get("overrideArgs").or_else(|| j.get("args"))
                                        && !matches!(ov, JsonValue::Null)
                                    {
                                        Some(ApprovalDecision::ApproveWithArgs(ov.clone()))
                                    } else {
                                        Some(ApprovalDecision::Approve)
                                    }
                                }
                                "approveWithArgs" => {
                                    // Preserve explicit JSON `null` so it reaches schema validation;
                                    // reject missing overrideArgs cleanly instead of silently approving!
                                    if let Some(ov) = j.get("overrideArgs").or_else(|| j.get("args"))
                                    {
                                        Some(ApprovalDecision::ApproveWithArgs(ov.clone()))
                                    } else {
                                        Some(ApprovalDecision::Deny(
                                            "approveWithArgs missing overrideArgs".into(),
                                        ))
                                    }
                                }
                                "deny" => {
                                    let reason = j
                                        .get("reason")
                                        .and_then(JsonValue::as_str)
                                        .unwrap_or("denied by host")
                                        .to_owned();
                                    Some(ApprovalDecision::Deny(reason))
                                }
                                other => Some(ApprovalDecision::Deny(format!(
                                    "malformed approval decision '{other}'"
                                ))),
                            };
                        }
                        "cancel" | "abort" => {
                            break Some(ApprovalDecision::Deny("cancelled".into()));
                        }
                        "pause" => {
                            // Remain parked cleanly on approvalDecision; any pending Pause flag
                            // will be handled once the approval resolves.
                        }
                        "toolResult" => {
                            // Buffer concurrent toolResult arriving while parked on approval!
                            self.deferred_frames.push(InboundFrame::Json(j));
                        }
                        _ => {
                            let req_id = j.get("id").and_then(JsonValue::as_str);
                            self.stdout.send_control(&make_error_frame(
                                req_id,
                                "worker_awaiting_approval",
                                "worker is parked awaiting approvalDecision",
                            ));
                        }
                    }
                }
            }
        };
        // Immediately restore buffered toolResult frames onto stdin front so `recv_next`
        // drains them on the very next poll (eliminating concurrent approval+toolResult deadlocks)!
        self.flush_deferred_to_stdin();
        decision
    }
}

impl PauseHandler for NdjsonTurnBridge<'_> {
    fn on_pause(
        &mut self,
        frames: Vec<ResolvedFrame>,
        fuel_spent: u64,
        waiting_on_host: bool,
    ) -> PauseAction {
        self.stdout.send_control(&make_paused_frame(
            &self.run_id,
            &frames,
            fuel_spent,
            waiting_on_host,
        ));
        let action = loop {
            match self.stdin.recv() {
                InboundFrame::Eof | InboundFrame::Oversized(_) => break PauseAction::Abort,
                InboundFrame::InvalidJson(e) => {
                    self.stdout
                        .send_control(&make_error_frame(Some(&self.run_id), "invalid_json", &e));
                }
                InboundFrame::Json(j) => {
                    let ty = j.get("type").and_then(JsonValue::as_str).unwrap_or("");
                    match ty {
                        "resume" => break PauseAction::Resume,
                        "abort" | "cancel" => break PauseAction::Abort,
                        "pause" => {
                            // Ignore duplicate pause frame already peeked out-of-band by BoundedStdinReader!
                        }
                        "toolResult" => {
                            // Buffer toolResult until resumed (`resolve_host_promise` refuses while paused!).
                            self.deferred_frames.push(InboundFrame::Json(j));
                        }
                        _ => {
                            let req_id = j.get("id").and_then(JsonValue::as_str);
                            self.stdout.send_control(&make_error_frame(
                                req_id,
                                "worker_paused",
                                "worker is paused; send 'resume' or 'abort'",
                            ));
                        }
                    }
                }
            }
        };
        self.flush_deferred_to_stdin();
        action
    }
}

/// Run the full `ibex3-agent` NDJSON v1 stdio event loop.
pub fn run_worker(mut cfg: WorkerConfig) -> Result<(), String> {
    // Stage 1: Single-threaded OS hardening BEFORE spawning ANY threads!
    apply_stage1_single_threaded(cfg.os_sandbox)?;

    // Stage 2: Spawn bounded stdin reader + stdout writer threads (both hit ready barrier!).
    let interrupt = InterruptHandle::new();
    let stdin = BoundedStdinReader::spawn(cfg.max_frame_bytes, interrupt.clone())?;
    let stdout = BoundedStdoutWriter::spawn()?;

    // Stage 3: Lock down RLIMIT_NOFILE=0 + Linux x86_64 seccomp-bpf allowlist!
    let sandbox_level: OsSandboxLevel = apply_stage3_post_threads(cfg.os_sandbox)?;

    let mut session = AgentSession::new(
        ToolRegistry::new(),
        cfg.sandbox_config.clone(),
        Arc::clone(&cfg.task_budget),
    )
    .map_err(|e| format!("failed to boot initial AgentSession: {e}"))?;

    let mut checkpoints: HashMap<String, (Checkpoint, HashMap<u64, OpaqueHandleId>)> =
        HashMap::new();
    let mut next_ckpt_id = 1u64;
    let mut prepared_turns: HashMap<String, PreparedTurn> = HashMap::new();
    let mut next_prep_id = 1u64;
    let mut artifact_handles: HashMap<u64, OpaqueHandleId> = HashMap::new();
    let mut next_art_pub_id = 1u64;
    let mut uploads: HashMap<String, ChunkedArtifactUpload> = HashMap::new();
    let mut next_upload_id = 1u64;

    loop {
        match stdin.recv() {
            InboundFrame::Eof => break,
            InboundFrame::Oversized(n) => {
                stdout.send_control(&make_error_frame(
                    None,
                    "frame_too_large",
                    &format!("frame ({n} bytes) exceeded maxFrameBytes ({})", cfg.max_frame_bytes),
                ));
                continue;
            }
            InboundFrame::InvalidJson(e) => {
                stdout.send_control(&make_error_frame(None, "invalid_json", &e));
                continue;
            }
            InboundFrame::Json(j) => {
                let req_id = j
                    .get("id")
                    .or_else(|| j.get("runId"))
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned);
                let ty = j
                    .get("type")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("");
                match ty {
                    "describe" => {
                        let card = session.environment_card();
                        let dts = session.emit_dts();
                        let ws_paths = session.workspace().paths();
                        let wc_labels = session.config().web_core.labels();
                        let frame = make_describe_frame(
                            req_id.as_deref(),
                            sandbox_level,
                            cfg.max_frame_bytes,
                            &wc_labels,
                            &card,
                            &dts,
                            &ws_paths,
                            &session.session_id(),
                        );
                        stdout.send_control(&frame);
                    }
                    "initTools" => {
                        let Some(arr) = j.get("tools").and_then(JsonValue::as_array) else {
                            stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "invalid_request",
                                "initTools requires a 'tools' array",
                            ));
                            continue;
                        };
                        match parse_init_tools(arr) {
                            Ok(reg) => {
                                // Optional approval policy on `initTools`.
                                if let Some(ap) = j.get("approvalPolicy").and_then(JsonValue::as_object)
                                {
                                    let gate = EffectApprovalGate {
                                        require_for_effect: ap
                                            .get("requireForEffect")
                                            .and_then(JsonValue::as_bool)
                                            .unwrap_or(false),
                                        require_for_idempotent: ap
                                            .get("requireForIdempotent")
                                            .and_then(JsonValue::as_bool)
                                            .unwrap_or(false),
                                        require_tools: ap
                                            .get("requireTools")
                                            .and_then(JsonValue::as_array)
                                            .map(|a| {
                                                a.iter()
                                                    .filter_map(JsonValue::as_str)
                                                    .map(ToOwned::to_owned)
                                                    .collect()
                                            })
                                            .unwrap_or_default(),
                                        deny_tools: ap
                                            .get("denyTools")
                                            .and_then(JsonValue::as_array)
                                            .map(|a| {
                                                a.iter()
                                                    .filter_map(JsonValue::as_str)
                                                    .map(ToOwned::to_owned)
                                                    .collect()
                                            })
                                            .unwrap_or_default(),
                                    };
                                    cfg.sandbox_config.approval_gate = Some(Arc::new(gate));
                                } else {
                                    cfg.sandbox_config.approval_gate = None;
                                }
                                let prev_ws = session.workspace().clone();
                                match AgentSession::new(
                                    reg,
                                    cfg.sandbox_config.clone(),
                                    Arc::clone(&cfg.task_budget),
                                ) {
                                    Ok(mut fresh) => {
                                        for (p, src) in prev_ws.to_source_map() {
                                            let _ = fresh.put_module(&p, src);
                                        }
                                        session = fresh;
                                        checkpoints.clear();
                                        prepared_turns.clear();
                                        artifact_handles.clear();
                                        uploads.clear();
                                        stdout.send_control(&make_ok_frame(
                                            req_id.as_deref(),
                                            "initToolsResult",
                                            vec![
                                                ("toolCount", JsonValue::Number(session.registry().len() as f64)),
                                                ("dts", JsonValue::String(session.emit_dts())),
                                            ],
                                        ));
                                    }
                                    Err(e) => stdout.send_control(&make_error_frame(
                                        req_id.as_deref(),
                                        "init_failed",
                                        &e.to_string(),
                                    )),
                                }
                            }
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "invalid_tools",
                                &e,
                            )),
                        }
                    }
                    "putModule" => {
                        let path = j.get("path").and_then(JsonValue::as_str).unwrap_or("");
                        let source = j.get("source").and_then(JsonValue::as_str).unwrap_or("");
                        match session.put_module(path, source) {
                            Ok(norm) => stdout.send_control(&make_ok_frame(
                                req_id.as_deref(),
                                "putModuleResult",
                                vec![("path", JsonValue::String(norm))],
                            )),
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "workspace_error",
                                &e.to_string(),
                            )),
                        }
                    }
                    "removeModule" => {
                        let path = j.get("path").and_then(JsonValue::as_str).unwrap_or("");
                        match session.remove_module(path) {
                            Ok(removed) => stdout.send_control(&make_ok_frame(
                                req_id.as_deref(),
                                "removeModuleResult",
                                vec![("removed", JsonValue::Bool(removed))],
                            )),
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "workspace_error",
                                &e.to_string(),
                            )),
                        }
                    }
                    "artifactPut" => {
                        let b64 = j.get("bytesBase64").and_then(JsonValue::as_str);
                        let text = j.get("text").and_then(JsonValue::as_str);
                        let bytes = match (b64, text) {
                            (Some(b), _) => match base64_decode(b, 32 * 1024 * 1024) {
                                Ok(v) => v,
                                Err(e) => {
                                    stdout.send_control(&make_error_frame(
                                        req_id.as_deref(),
                                        "invalid_artifact",
                                        &e,
                                    ));
                                    continue;
                                }
                            },
                            (None, Some(t)) => t.as_bytes().to_vec(),
                            (None, None) => {
                                stdout.send_control(&make_error_frame(
                                    req_id.as_deref(),
                                    "invalid_request",
                                    "artifactPut requires 'bytesBase64' or 'text'",
                                ));
                                continue;
                            }
                        };
                        let media_type = j
                            .get("mediaType")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("application/octet-stream");
                        let label = j
                            .get("label")
                            .and_then(JsonValue::as_str)
                            .map(ToOwned::to_owned);
                        let taint_mask = match parse_optional_taint_bits(&j) {
                            Ok(bits) => bits,
                            Err(e) => {
                                stdout.send_control(&make_error_frame(
                                    req_id.as_deref(),
                                    "invalid_artifact",
                                    &e,
                                ));
                                continue;
                            }
                        };
                        let guest_readable = match parse_optional_bool(&j, "guestReadable", true) {
                            Ok(b) => b,
                            Err(e) => {
                                stdout.send_control(&make_error_frame(
                                    req_id.as_deref(),
                                    "invalid_artifact",
                                    &e,
                                ));
                                continue;
                            }
                        };
                        let rec = ArtifactHandleRecord::new(
                            bytes,
                            media_type,
                            label,
                            taint_mask,
                            guest_readable,
                        );
                        let sha = rec.internal_sha256.clone();
                        let len = rec.bytes.len();
                        match session.put_artifact(rec) {
                            Ok(hid) => {
                                let pub_id = next_art_pub_id;
                                next_art_pub_id += 1;
                                artifact_handles.insert(pub_id, hid);
                                stdout.send_control(&make_ok_frame(
                                    req_id.as_deref(),
                                    "artifactPutResult",
                                    vec![
                                        ("artifactId", JsonValue::Number(pub_id as f64)),
                                        ("byteLength", JsonValue::Number(len as f64)),
                                        ("sha256", JsonValue::String(sha)),
                                    ],
                                ));
                            }
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "artifact_error",
                                &e.to_string(),
                            )),
                        }
                    }
                    "artifactPutBegin" => {
                        if uploads.len() >= MAX_ACTIVE_UPLOADS {
                            stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "upload_limit",
                                "maximum concurrent chunked artifact uploads reached",
                            ));
                            continue;
                        }
                        let taint_mask = match parse_optional_taint_bits(&j) {
                            Ok(bits) => bits,
                            Err(e) => {
                                stdout.send_control(&make_error_frame(
                                    req_id.as_deref(),
                                    "invalid_artifact",
                                    &e,
                                ));
                                continue;
                            }
                        };
                        let guest_readable = match parse_optional_bool(&j, "guestReadable", true) {
                            Ok(b) => b,
                            Err(e) => {
                                stdout.send_control(&make_error_frame(
                                    req_id.as_deref(),
                                    "invalid_artifact",
                                    &e,
                                ));
                                continue;
                            }
                        };
                        let uid = format!("up-{}", next_upload_id);
                        next_upload_id += 1;
                        uploads.insert(
                            uid.clone(),
                            ChunkedArtifactUpload {
                                media_type: j
                                    .get("mediaType")
                                    .and_then(JsonValue::as_str)
                                    .unwrap_or("application/octet-stream")
                                    .to_owned(),
                                label: j
                                    .get("label")
                                    .and_then(JsonValue::as_str)
                                    .map(ToOwned::to_owned),
                                taint_mask,
                                guest_readable,
                                buf: Vec::new(),
                            },
                        );
                        stdout.send_control(&make_ok_frame(
                            req_id.as_deref(),
                            "artifactPutBeginResult",
                            vec![("uploadId", JsonValue::String(uid))],
                        ));
                    }
                    "artifactPutChunk" => {
                        let uid = j.get("uploadId").and_then(JsonValue::as_str).unwrap_or("");
                        let b64 = j.get("bytesBase64").and_then(JsonValue::as_str).unwrap_or("");
                        let agg_bytes: usize = uploads.values().map(|u| u.buf.len()).sum();
                        let Some(up) = uploads.get_mut(uid) else {
                            stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "unknown_upload",
                                "unknown uploadId",
                            ));
                            continue;
                        };
                        match base64_decode(b64, 16 * 1024 * 1024) {
                            Ok(chunk) => {
                                if up.buf.len().saturating_add(chunk.len()) > 64 * 1024 * 1024
                                    || agg_bytes.saturating_add(chunk.len())
                                        > MAX_AGGREGATE_UPLOAD_BYTES
                                {
                                    uploads.remove(uid);
                                    stdout.send_control(&make_error_frame(
                                        req_id.as_deref(),
                                        "artifact_too_large",
                                        "chunked artifact exceeds 64 MiB limit",
                                    ));
                                    continue;
                                }
                                up.buf.extend_from_slice(&chunk);
                                stdout.send_control(&make_ok_frame(
                                    req_id.as_deref(),
                                    "artifactPutChunkResult",
                                    vec![("receivedBytes", JsonValue::Number(up.buf.len() as f64))],
                                ));
                            }
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "invalid_chunk",
                                &e,
                            )),
                        }
                    }
                    "artifactPutFinish" => {
                        let uid = j.get("uploadId").and_then(JsonValue::as_str).unwrap_or("");
                        let Some(up) = uploads.remove(uid) else {
                            stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "unknown_upload",
                                "unknown uploadId",
                            ));
                            continue;
                        };
                        let rec = ArtifactHandleRecord::new(
                            up.buf,
                            up.media_type,
                            up.label,
                            up.taint_mask,
                            up.guest_readable,
                        );
                        let sha = rec.internal_sha256.clone();
                        let len = rec.bytes.len();
                        match session.put_artifact(rec) {
                            Ok(hid) => {
                                let pub_id = next_art_pub_id;
                                next_art_pub_id += 1;
                                artifact_handles.insert(pub_id, hid);
                                stdout.send_control(&make_ok_frame(
                                    req_id.as_deref(),
                                    "artifactPutFinishResult",
                                    vec![
                                        ("artifactId", JsonValue::Number(pub_id as f64)),
                                        ("byteLength", JsonValue::Number(len as f64)),
                                        ("sha256", JsonValue::String(sha)),
                                    ],
                                ));
                            }
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "artifact_error",
                                &e.to_string(),
                            )),
                        }
                    }
                    "artifactMeta" => {
                        let aid = j.get("artifactId").and_then(JsonValue::as_u64).unwrap_or(0);
                        let info = artifact_handles
                            .get(&aid)
                            .and_then(|&hid| session.artifact_store().lock().unwrap().get(hid).cloned());
                        match info {
                            Some(rec) => stdout.send_control(&make_ok_frame(
                                req_id.as_deref(),
                                "artifactMetaResult",
                                vec![
                                    ("artifactId", JsonValue::Number(aid as f64)),
                                    ("byteLength", JsonValue::Number(rec.bytes.len() as f64)),
                                    ("mediaType", JsonValue::String(rec.media_type)),
                                    ("sha256", JsonValue::String(rec.internal_sha256)),
                                    ("guestReadable", JsonValue::Bool(rec.guest_readable)),
                                    (
                                        "taintMaskHex",
                                        JsonValue::String(format!("0x{:x}", rec.taint_mask)),
                                    ),
                                ],
                            )),
                            None => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "unknown_artifact",
                                "unknown artifactId",
                            )),
                        }
                    }
                    "prepare" => {
                        if prepared_turns.len() >= MAX_PREPARED_TURNS {
                            stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "prepared_limit",
                                "maximum retained prepared turns reached; reset session to clear",
                            ));
                            continue;
                        }
                        let source = j.get("code").and_then(JsonValue::as_str).unwrap_or("");
                        let filename = j
                            .get("filename")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("turn.ts");
                        match session.prepare(source, filename) {
                            Ok(prep) => {
                                let pid = format!("prep-{}", next_prep_id);
                                next_prep_id += 1;
                                let sha = prep.ibc_sha256().to_owned();
                                let man = protocol::manifest_to_json(prep.manifest());
                                prepared_turns.insert(pid.clone(), prep);
                                stdout.send_control(&make_ok_frame(
                                    req_id.as_deref(),
                                    "prepareResult",
                                    vec![
                                        ("preparedId", JsonValue::String(pid)),
                                        ("ibcSha256", JsonValue::String(sha)),
                                        ("manifest", man),
                                    ],
                                ));
                            }
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "compile_error",
                                &e.to_string(),
                            )),
                        }
                    }
                    "run" | "runPrepared" | "plan" | "evalWithHeapRollback" => {
                        let run_id = req_id.clone().unwrap_or_else(|| ty.to_owned());
                        let prep_opt = if ty == "runPrepared" {
                            let pid = j.get("preparedId").and_then(JsonValue::as_str).unwrap_or("");
                            match prepared_turns.get(pid).cloned() {
                                Some(p) => Some(p),
                                None => {
                                    stdout.send_control(&make_error_frame(
                                        Some(&run_id),
                                        "unknown_prepared",
                                        "unknown preparedId",
                                    ));
                                    continue;
                                }
                            }
                        } else {
                            None
                        };
                        let source = j.get("code").and_then(JsonValue::as_str).unwrap_or("");
                        let filename = j
                            .get("filename")
                            .and_then(JsonValue::as_str)
                            .unwrap_or("turn.ts");
                        let record = j.get("record").and_then(JsonValue::as_bool).unwrap_or(false);
                        let stream_logs = j
                            .get("streamLogs")
                            .and_then(JsonValue::as_bool)
                            .unwrap_or(false);
                        let enable_trace = j.get("trace").and_then(JsonValue::as_bool);
                        let max_render_bytes = j
                            .get("maxRenderBytes")
                            .and_then(JsonValue::as_u64)
                            .map(|n| n as usize);
                        let input = j.get("input").cloned();
                        let grant_policy = match parse_grant_policy(&j) {
                            Ok(gp) => gp,
                            Err(e) => {
                                stdout.send_control(&make_error_frame(
                                    Some(&run_id),
                                    "invalid_request",
                                    &e,
                                ));
                                continue;
                            }
                        };
                        let fuel_budget = j
                            .get("fuelBudget")
                            .or_else(|| j.get("fuel"))
                            .and_then(JsonValue::as_u64)
                            .map(|f| f.min(cfg.fuel_ceiling));
                        let timeout = j.get("timeoutMs").and_then(JsonValue::as_u64).map(|ms| {
                            if ms == 0 {
                                cfg.sandbox_config.timeout.map(|d| d.min(cfg.timeout_ceiling))
                            } else {
                                Some(Duration::from_millis(ms).min(cfg.timeout_ceiling))
                            }
                        });

                        let _ = stdout.take_dropped_logs();
                        let stream_sink = if stream_logs {
                            let emitter = stdout.clone_log_handle();
                            let rid = run_id.clone();
                            Some(Arc::new(move |level: ibex_vm::ConsoleLevel, msg: &str| {
                                emitter.emit_log(&rid, console_level_str(level), msg);
                            }) as Arc<dyn Fn(ibex_vm::ConsoleLevel, &str) + Send + Sync>)
                        } else {
                            None
                        };

                        // Unified async NDJSON host + pause + approval bridge across ALL run modes!
                        let mut bridge = NdjsonTurnBridge::new(
                            run_id.clone(),
                            &stdin,
                            &stdout,
                            &artifact_handles,
                        );
                        let exec_res: Result<(crate::sandbox::AgentTurnReport, Option<String>), (&str, String)> = {
                            struct NdjsonPause<'p> {
                                run_id: String,
                                stdin: &'p BoundedStdinReader,
                                stdout: &'p BoundedStdoutWriter,
                            }
                            impl PauseHandler for NdjsonPause<'_> {
                                fn on_pause(
                                    &mut self,
                                    frames: Vec<ResolvedFrame>,
                                    fuel_spent: u64,
                                    waiting_on_host: bool,
                                ) -> PauseAction {
                                    self.stdout.send_control(&make_paused_frame(
                                        &self.run_id,
                                        &frames,
                                        fuel_spent,
                                        waiting_on_host,
                                    ));
                                    let mut buffered = Vec::new();
                                    let action = loop {
                                        match self.stdin.recv() {
                                            InboundFrame::Eof | InboundFrame::Oversized(_) => {
                                                break PauseAction::Abort;
                                            }
                                            InboundFrame::InvalidJson(e) => {
                                                self.stdout.send_control(&make_error_frame(
                                                    Some(&self.run_id),
                                                    "invalid_json",
                                                    &e,
                                                ));
                                            }
                                            InboundFrame::Json(j) => {
                                                let t = j
                                                    .get("type")
                                                    .and_then(JsonValue::as_str)
                                                    .unwrap_or("");
                                                match t {
                                                    "resume" => break PauseAction::Resume,
                                                    "abort" | "cancel" => break PauseAction::Abort,
                                                    "pause" => {
                                                        // Ignore duplicate out-of-band pause frame!
                                                    }
                                                    "toolResult" => {
                                                        buffered.push(InboundFrame::Json(j));
                                                    }
                                                    _ => {
                                                        let id = j.get("id").and_then(JsonValue::as_str);
                                                        self.stdout.send_control(&make_error_frame(
                                                            id,
                                                            "worker_paused",
                                                            "worker is paused; send 'resume' or 'abort'",
                                                        ));
                                                    }
                                                }
                                            }
                                        }
                                    };
                                    for b in buffered.into_iter().rev() {
                                        self.stdin.push_front(b);
                                    }
                                    action
                                }
                            }
                            let mut pauser = NdjsonPause {
                                run_id: run_id.clone(),
                                stdin: &stdin,
                                stdout: &stdout,
                            };
                            let opts = TurnOptions {
                                input,
                                grant_policy,
                                fuel_budget,
                                timeout,
                                enable_trace,
                                max_render_bytes,
                                interrupt: Some(interrupt.clone()),
                                async_host: Some(&mut bridge),
                                pause_handler: Some(&mut pauser),
                                stream_log_sink: stream_sink,
                            };
                            match ty {
                                "runPrepared" => {
                                    let prep = prep_opt.as_ref().unwrap();
                                    Ok((session.run_prepared_with_options(prep, opts), None))
                                }
                                "plan" => session
                                    .plan_with_options(source, filename, opts)
                                    .map(|p| (p.report, None))
                                    .map_err(|e| ("plan_error", e.to_string())),
                                "evalWithHeapRollback" => session
                                    .eval_with_heap_rollback_with_options(source, filename, opts)
                                    .map(|r| (r, None))
                                    .map_err(|e| ("rollback_error", e.to_string())),
                                _ if record => {
                                    let (rep, bundle) =
                                        session.eval_with_record_and_options(source, filename, opts);
                                    let red = &session.config().redaction;
                                    let must_redact = (!session.config().record_tainted_outputs
                                        && (rep.taint_mask != 0
                                            || bundle_has_sensitive_artifact(&bundle, red)))
                                        || (red.redact_replay_export
                                            && (red.is_tainted(rep.taint_mask)
                                                || bundle_has_sensitive_artifact(&bundle, red)));
                                    let b_str = if must_redact {
                                        bundle.to_redacted_audit_json(&red.placeholder)
                                    } else {
                                        bundle.to_json_string()
                                    };
                                    Ok((rep, Some(b_str)))
                                }
                                _ => Ok((session.eval_with_options(source, filename, opts), None)),
                            }
                        };
                        let fatal = bridge.fatal_oversized;
                        // Discard stale deferred frames and reset interrupt after turn ends cleanly!
                        drop(bridge);
                        interrupt.clear();
                        let dropped = stdout.take_dropped_logs();
                        match exec_res {
                            Ok((report, bundle_str)) => {
                                // Register guest-returned ArtifactRef in `artifact_handles` so
                                // `artifactMeta` works uniformly on returned artifact IDs!
                                let pub_art_id = report.result_artifact_id.map(|hid| {
                                    if let Some((&existing, _)) =
                                        artifact_handles.iter().find(|(_, v)| **v == hid)
                                    {
                                        existing
                                    } else {
                                        let pid = next_art_pub_id;
                                        next_art_pub_id += 1;
                                        artifact_handles.insert(pid, hid);
                                        pid
                                    }
                                });
                                stdout.send_control(&turn_report_to_run_result_frame(
                                    &run_id,
                                    &report,
                                    dropped,
                                    bundle_str,
                                    pub_art_id,
                                ));
                            }
                            Err((code, msg)) => {
                                stdout.send_control(&make_error_frame(Some(&run_id), code, &msg));
                            }
                        }
                        if fatal {
                            break;
                        }
                    }
                    "replay" => {
                        let run_id = req_id.clone().unwrap_or_else(|| "replay".into());
                        let bundle_str = j.get("bundle").and_then(JsonValue::as_str).unwrap_or("");
                        let remaining_fuel = cfg.task_budget.remaining_fuel(cfg.fuel_ceiling);
                        if remaining_fuel == 0 {
                            stdout.send_control(&make_error_frame(
                                Some(&run_id),
                                "budget_exceeded",
                                "task fuel budget exhausted before replay",
                            ));
                            continue;
                        }
                        let limits = ReplayLimits {
                            max_heap_bytes: session.config().max_heap_bytes,
                            max_fuel_budget: remaining_fuel,
                            timeout: Some(cfg.timeout_ceiling),
                        };
                        match ReplayBundle::from_json_str(bundle_str) {
                            Ok(bundle) => {
                                match crate::replay_exec::replay_bundle_offline_with_limits(
                                    &bundle,
                                    session.registry(),
                                    session.config(),
                                    None,
                                    limits,
                                ) {
                                    Ok(rep) => {
                                        cfg.task_budget.add_fuel(rep.fuel_spent);
                                        stdout.send_control(&turn_report_to_run_result_frame(
                                            &run_id, &rep, 0, None, None,
                                        ));
                                    }
                                    Err(e) => stdout.send_control(&make_error_frame(
                                        Some(&run_id),
                                        "replay_error",
                                        &e.to_string(),
                                    )),
                                }
                            }
                            Err(e) => stdout.send_control(&make_error_frame(
                                Some(&run_id),
                                "invalid_bundle",
                                &e,
                            )),
                        }
                    }
                    "checkpoint" => {
                        if checkpoints.len() >= session.config().max_checkpoints {
                            stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "checkpoint_limit",
                                "maximum retained checkpoints reached; call dropCheckpoint first",
                            ));
                            continue;
                        }
                        match session.checkpoint() {
                            Ok(ckpt) => {
                                let cid = format!("ckpt-{}", next_ckpt_id);
                                next_ckpt_id += 1;
                                checkpoints.insert(cid.clone(), (ckpt, artifact_handles.clone()));
                                stdout.send_control(&make_ok_frame(
                                    req_id.as_deref(),
                                    "checkpointResult",
                                    vec![("checkpointId", JsonValue::String(cid))],
                                ));
                            }
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "checkpoint_error",
                                &e.to_string(),
                            )),
                        }
                    }
                    "dropCheckpoint" => {
                        let cid = j.get("checkpointId").and_then(JsonValue::as_str).unwrap_or("");
                        let dropped = checkpoints.remove(cid).is_some();
                        stdout.send_control(&make_ok_frame(
                            req_id.as_deref(),
                            "dropCheckpointResult",
                            vec![("dropped", JsonValue::Bool(dropped))],
                        ));
                    }
                    "rollback" => {
                        let cid = j.get("checkpointId").and_then(JsonValue::as_str).unwrap_or("");
                        let Some((ckpt, saved_handles)) = checkpoints.get(cid).cloned() else {
                            stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "unknown_checkpoint",
                                &format!("unknown checkpointId '{cid}'"),
                            ));
                            continue;
                        };
                        match session.rollback(&ckpt) {
                            Ok(()) => {
                                artifact_handles = saved_handles;
                                stdout.send_control(&make_ok_frame(
                                    req_id.as_deref(),
                                    "rollbackResult",
                                    vec![("checkpointId", JsonValue::String(cid.to_owned()))],
                                ));
                            }
                            Err(e) => stdout.send_control(&make_error_frame(
                                req_id.as_deref(),
                                "rollback_error",
                                &e.to_string(),
                            )),
                        }
                    }
                    "reset" => match session.reset() {
                        Ok(()) => {
                            checkpoints.clear();
                            prepared_turns.clear();
                            artifact_handles.clear();
                            uploads.clear();
                            stdout.send_control(&make_ok_frame(
                                req_id.as_deref(),
                                "resetResult",
                                vec![],
                            ));
                        }
                        Err(e) => stdout.send_control(&make_error_frame(
                            req_id.as_deref(),
                            "reset_error",
                            &e.to_string(),
                        )),
                    },
                    "toolResult" => {
                        // Silently drop late toolResult arriving after a turn already ended/cancelled!
                    }
                    "cancel" | "pause" | "resume" | "abort" => {
                        // Clear out-of-band interrupt flag so idle/late control frames never
                        // poison the next turn! Only emit `controlAck` if caller asked for ack.
                        interrupt.clear();
                        if j.get("ack").and_then(JsonValue::as_bool) == Some(true) {
                            stdout.send_control(&make_ok_frame(
                                req_id.as_deref(),
                                "controlAck",
                                vec![("action", JsonValue::String(ty.to_owned()))],
                            ));
                        }
                    }
                    other => {
                        stdout.send_control(&make_error_frame(
                            req_id.as_deref(),
                            "unknown_command",
                            &format!("unknown worker command '{other}'"),
                        ));
                    }
                }
            }
        }
    }

    stdout.shutdown();
    stdin.detach();
    Ok(())
}

fn parse_optional_taint_bits(j: &JsonValue) -> Result<u64, String> {
    if let Some(v) = j.get("taintMaskHex") {
        let s = v
            .as_str()
            .ok_or_else(|| "taintMaskHex must be a hex string".to_owned())?;
        return parse_hex_u64(s);
    }
    if let Some(v) = j.get("taintBits") {
        return v
            .as_u64()
            .ok_or_else(|| "taintBits must be an unsigned integer".to_owned());
    }
    Ok(0)
}

fn parse_optional_bool(j: &JsonValue, key: &str, default: bool) -> Result<bool, String> {
    match j.get(key) {
        None => Ok(default),
        Some(v) => v
            .as_bool()
            .ok_or_else(|| format!("'{key}' must be a boolean")),
    }
}

fn bundle_has_sensitive_artifact(
    bundle: &ReplayBundle,
    red: &crate::artifacts::RedactionPolicy,
) -> bool {
    for ev in &bundle.events {
        match ev {
            crate::replay::ReplayEvent::SyncCapReturn {
                payload:
                    crate::replay::ReplayPayload::Artifact {
                        taint_mask,
                        guest_readable,
                        ..
                    },
                taint_bits,
                ..
            }
            | crate::replay::ReplayEvent::PromiseSettle {
                payload:
                    crate::replay::ReplayPayload::Artifact {
                        taint_mask,
                        guest_readable,
                        ..
                    },
                taint_bits,
                ..
            } if !guest_readable || red.is_tainted(*taint_mask | *taint_bits) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn parse_tool_name_array(arr: &[JsonValue]) -> Result<BTreeSet<String>, String> {
    let mut set = BTreeSet::new();
    for item in arr {
        let s = item
            .as_str()
            .ok_or_else(|| "grant tool allowlist must contain only strings".to_owned())?;
        set.insert(s.to_owned());
    }
    Ok(set)
}

fn parse_grant_policy(j: &JsonValue) -> Result<Option<TurnGrantPolicy>, String> {
    let Some(grant) = j.get("grant").or_else(|| j.get("grantPolicy")) else {
        return Ok(None);
    };
    if matches!(grant, JsonValue::Null) {
        return Ok(None);
    }
    match grant {
        JsonValue::String(s) if s == "all" => Ok(Some(TurnGrantPolicy::All)),
        JsonValue::String(s) if s == "manifest" => Ok(Some(TurnGrantPolicy::Manifest {
            reject_open: parse_optional_bool(j, "rejectOpenManifest", false)?,
        })),
        JsonValue::Array(arr) => Ok(Some(TurnGrantPolicy::Only(parse_tool_name_array(arr)?))),
        JsonValue::Object(map) => {
            if let Some(only) = map.get("only") {
                let arr = only
                    .as_array()
                    .ok_or_else(|| "grant.only must be an array of tool names".to_owned())?;
                return Ok(Some(TurnGrantPolicy::Only(parse_tool_name_array(arr)?)));
            }
            let mode = map
                .get("mode")
                .and_then(JsonValue::as_str)
                .ok_or_else(|| "grantPolicy object requires 'mode' or 'only'".to_owned())?;
            match mode {
                "all" => Ok(Some(TurnGrantPolicy::All)),
                "manifest" => {
                    let reject_open = match map.get("rejectOpen") {
                        None => false,
                        Some(v) => v
                            .as_bool()
                            .ok_or_else(|| "grantPolicy.rejectOpen must be a boolean".to_owned())?,
                    };
                    Ok(Some(TurnGrantPolicy::Manifest { reject_open }))
                }
                "only" => {
                    let arr = map
                        .get("tools")
                        .and_then(JsonValue::as_array)
                        .ok_or_else(|| {
                            "grantPolicy mode 'only' requires a 'tools' string array".to_owned()
                        })?;
                    Ok(Some(TurnGrantPolicy::Only(parse_tool_name_array(arr)?)))
                }
                other => Err(format!("unknown grantPolicy mode '{other}'")),
            }
        }
        _ => Err("invalid grant/grantPolicy value".to_owned()),
    }
}
