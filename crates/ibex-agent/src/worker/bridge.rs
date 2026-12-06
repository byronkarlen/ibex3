//! Active-turn NDJSON async tool & pause bridges (`NdjsonTurnBridge`, `NdjsonPause`)
//! supporting mid-turn `artifactGet` readback and monotonic wire `artifactId` stamping
//! (`LLP 0016.005`, `LLP 0017.000 §2.3–2.4`).
//!
//! @ref LLP 0017.000#24-idle--mid-turn-chunked-artifactget--single-chunked-checkpoint-transfer — mid-turn artifactGet and wire artifactId stamping

use crate::approval::{ApprovalDecision, ApprovalRequest};
use crate::artifacts::ArtifactStore;
use crate::driver::{
    AsyncCallError, AsyncCallReply, AsyncCallRequest, AsyncReturnPayload, AsyncToolHost,
    AsyncWaitStatus, PauseAction, PauseHandler,
};
use crate::json::{JsonValue, base64_decode};
use crate::worker::io::{BoundedStdinReader, BoundedStdoutWriter, InboundFrame};
use crate::worker::protocol::{
    make_approval_required_frame, make_cancel_tool_frame, make_error_frame, make_paused_frame,
    make_tool_call_frame,
};
use crate::worker::{WireArtifactTable, parse_optional_taint_bits, serve_artifact_get};
use ibex_vm::inspect_hooks::ResolvedFrame;
use ibex_vm::{InterruptHandle, InterruptKind};
use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// NDJSON implementation of [`AsyncToolHost`] bridging `AgentSession` to stdio during a turn.
pub(crate) struct NdjsonTurnBridge<'a> {
    pub(crate) run_id: String,
    stdin: &'a BoundedStdinReader,
    stdout: &'a BoundedStdoutWriter,
    deferred_frames: Vec<InboundFrame>,
    wire_artifacts: Arc<Mutex<WireArtifactTable>>,
    artifact_store: Arc<Mutex<ArtifactStore>>,
    submitted_generations: HashMap<u64, u64>,
    pub(crate) fatal_oversized: bool,
}

impl<'a> NdjsonTurnBridge<'a> {
    pub(crate) fn new(
        run_id: String,
        stdin: &'a BoundedStdinReader,
        stdout: &'a BoundedStdoutWriter,
        wire_artifacts: Arc<Mutex<WireArtifactTable>>,
        artifact_store: Arc<Mutex<ArtifactStore>>,
    ) -> Self {
        Self {
            run_id,
            stdin,
            stdout,
            deferred_frames: Vec::new(),
            wire_artifacts,
            artifact_store,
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
                let store = self.artifact_store.lock().unwrap();
                match self.wire_artifacts.lock().unwrap().lookup_live(aid, &store) {
                    Some((hid, _)) => Ok(AsyncReturnPayload::Artifact(hid)),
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
        let wire_ids: Vec<Option<u64>> = {
            let store = self.artifact_store.lock().unwrap();
            let mut wa = self.wire_artifacts.lock().unwrap();
            req.artifacts
                .iter()
                .map(|(art_path, _)| {
                    req.artifact_handle_ids
                        .iter()
                        .find(|(p, _)| p == art_path)
                        .and_then(|(_, hid)| store.get(*hid).map(|r| wa.register(*hid, r.uid)))
                })
                .collect()
        };
        let frame = make_tool_call_frame(&self.run_id, &req, &wire_ids);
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
                        &format!(
                            "inbound frame ({n} bytes) exceeded maxFrameBytes during active run"
                        ),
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
                        "artifactGet" => {
                            // Mid-turn read-only artifact download (`LLP 0017.000 §2.4`)!
                            let req_id = j.get("id").and_then(JsonValue::as_str);
                            let resp = serve_artifact_get(
                                req_id,
                                &j,
                                &self.wire_artifacts,
                                &self.artifact_store,
                            );
                            self.stdout.send_control(&resp);
                        }
                        "cancel" | "abort" => return AsyncWaitStatus::Interrupted,
                        "pause" => return AsyncWaitStatus::Paused,
                        _ => {
                            let req_id = j.get("id").and_then(JsonValue::as_str);
                            self.stdout.send_control(&make_error_frame(
                                req_id,
                                "worker_busy",
                                &format!(
                                    "cannot execute '{ty}' while run '{}' is active",
                                    self.run_id
                                ),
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
            match self.stdin.recv_abort_timeout(Some(deadline), interrupt) {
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
                        "artifactGet" => {
                            let req_id = j.get("id").and_then(JsonValue::as_str);
                            let resp = serve_artifact_get(
                                req_id,
                                &j,
                                &self.wire_artifacts,
                                &self.artifact_store,
                            );
                            self.stdout.send_control(&resp);
                        }
                        "cancel" | "abort" => {
                            break Some(ApprovalDecision::Deny("cancelled".into()));
                        }
                        "toolResult" => {
                            if self.deferred_frames.len() < 256 {
                                self.deferred_frames.push(InboundFrame::Json(j));
                            }
                        }
                        "pause" => {
                            if let Some(ih) = interrupt
                                && ih.state() == InterruptKind::Pause
                            {
                                ih.clear();
                            }
                            let req_id = j.get("id").and_then(JsonValue::as_str);
                            self.stdout.send_control(&make_error_frame(
                                req_id,
                                "worker_awaiting_approval",
                                "worker is parked awaiting approvalDecision",
                            ));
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
        self.flush_deferred_to_stdin();
        decision
    }
}

/// NDJSON implementation of [`PauseHandler`] servicing `resume`, `abort`, and read-only
/// `artifactGet` while the VM is paused.
pub(crate) struct NdjsonPause<'p> {
    pub(crate) run_id: String,
    pub(crate) stdin: &'p BoundedStdinReader,
    pub(crate) stdout: &'p BoundedStdoutWriter,
    pub(crate) wire_artifacts: Arc<Mutex<WireArtifactTable>>,
    pub(crate) artifact_store: Arc<Mutex<ArtifactStore>>,
    pub(crate) interrupt: InterruptHandle,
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
            match self.stdin.recv_abort_timeout(None, Some(&self.interrupt)) {
                None | Some(InboundFrame::Eof | InboundFrame::Oversized(_)) => {
                    break PauseAction::Abort;
                }
                Some(InboundFrame::InvalidJson(e)) => {
                    self.stdout
                        .send_control(&make_error_frame(Some(&self.run_id), "invalid_json", &e));
                }
                Some(InboundFrame::Json(j)) => {
                    let t = j.get("type").and_then(JsonValue::as_str).unwrap_or("");
                    match t {
                        "resume" => break PauseAction::Resume,
                        "abort" | "cancel" => break PauseAction::Abort,
                        "pause" => {}
                        "artifactGet" => {
                            let req_id = j.get("id").and_then(JsonValue::as_str);
                            let resp = serve_artifact_get(
                                req_id,
                                &j,
                                &self.wire_artifacts,
                                &self.artifact_store,
                            );
                            self.stdout.send_control(&resp);
                        }
                        "toolResult" => {
                            if buffered.len() < 256 {
                                buffered.push(InboundFrame::Json(j));
                            }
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
