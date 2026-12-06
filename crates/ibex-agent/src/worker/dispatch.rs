//! Idle command dispatcher for `ibex3-agent` NDJSON v1 worker (`LLP 0016.005`, `LLP 0017.000`, `LLP 0017.002`).

use crate::approval::EffectApprovalGate;
use crate::json::JsonValue;
use crate::os_sandbox::OsSandboxLevel;
use crate::preflight::TurnGrantPolicy;
use crate::replay::{DivergencePolicy, EffectLedger, ReplayBundle, ResumeOptions};
use crate::sandbox::{AgentError, AgentTurnReport, PlanHandle, ReplayLimits, TurnOptions};
use crate::session::AgentSession;
use crate::trace::console_level_str;
use crate::worker::bridge::{NdjsonPause, NdjsonTurnBridge};
use crate::worker::io::{BoundedStdinReader, BoundedStdoutWriter};
use crate::worker::protocol::{
    RunResultWireExtras, make_check_result_frame, make_describe_frame, make_error_frame,
    make_ok_frame, manifest_to_json, parse_init_tools, preflight_diag_to_json,
    turn_report_to_run_result_frame,
};
use crate::worker::transfer::{
    handle_artifact_put, handle_artifact_put_begin, handle_artifact_put_chunk,
    handle_artifact_put_finish, handle_export_checkpoint, handle_export_checkpoint_chunk,
    handle_import_checkpoint_begin, handle_import_checkpoint_chunk,
    handle_import_checkpoint_finish, handle_import_checkpoint_single,
};
use crate::worker::{
    MAX_PLANS, MAX_PREPARED_TURNS, WorkerConfig, WorkerState, parse_optional_bool,
    serve_artifact_get,
};
use ibex_vm::InterruptHandle;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::time::Duration;

/// Handle one top-level NDJSON command frame. Returns `true` if the worker loop should terminate.
#[allow(clippy::too_many_arguments)]
pub(crate) fn handle_command(
    j: &JsonValue,
    cfg: &mut WorkerConfig,
    sandbox_level: OsSandboxLevel,
    stdin: &BoundedStdinReader,
    stdout: &BoundedStdoutWriter,
    interrupt: &InterruptHandle,
    peer_dead: &Arc<AtomicBool>,
    state: &mut WorkerState,
) -> bool {
    let req_id = j
        .get("id")
        .or_else(|| j.get("runId"))
        .and_then(JsonValue::as_str)
        .map(ToOwned::to_owned);
    let ty = j.get("type").and_then(JsonValue::as_str).unwrap_or("");

    match ty {
        "describe" => {
            let dts_prefix = j.get("dtsPrefix").and_then(JsonValue::as_str);
            let dts_max_bytes = j
                .get("dtsMaxBytes")
                .and_then(JsonValue::as_u64)
                .map(|n| n as usize);
            let dts_compact = j
                .get("dtsCompact")
                .and_then(JsonValue::as_bool)
                .unwrap_or(false);
            let dts_tools: Option<BTreeSet<String>> = j
                .get("dtsTools")
                .and_then(JsonValue::as_array)
                .map(|arr| {
                    arr.iter()
                        .filter_map(JsonValue::as_str)
                        .map(ToOwned::to_owned)
                        .collect()
                });
            let dts = if dts_prefix.is_some()
                || dts_max_bytes.is_some()
                || dts_compact
                || dts_tools.is_some()
            {
                state.session.emit_dts_filtered(
                    dts_prefix,
                    dts_max_bytes,
                    dts_compact,
                    dts_tools.as_ref(),
                )
            } else {
                state.session.emit_dts()
            };
            let card = state.session.environment_card();
            let ws_paths = state.session.workspace().paths();
            let wc_labels = state.session.config().web_core.labels();
            let bindings = state.session.bindings();
            let base_digest = state.session.compute_base_state_digest();
            let turn_epoch = state.session.turn_epoch();
            let frame = make_describe_frame(
                req_id.as_deref(),
                sandbox_level,
                cfg.max_frame_bytes,
                &wc_labels,
                &card,
                &dts,
                &ws_paths,
                &state.session.session_id(),
                &bindings,
                &base_digest,
                turn_epoch,
            );
            stdout.send_control(&frame);
        }
        "check" => {
            let source = j.get("code").and_then(JsonValue::as_str).unwrap_or("");
            let filename = j
                .get("filename")
                .and_then(JsonValue::as_str)
                .unwrap_or("turn.ts");
            let rep = state.session.check(source, filename);
            stdout.send_control(&make_check_result_frame(req_id.as_deref(), &rep));
        }
        "initTools" => {
            let Some(arr) = j.get("tools").and_then(JsonValue::as_array) else {
                stdout.send_control(&make_error_frame(
                    req_id.as_deref(),
                    "invalid_request",
                    "initTools requires a 'tools' array",
                ));
                return false;
            };
            match parse_init_tools(arr) {
                Ok(reg) => {
                    if let Some(ap) = j.get("approvalPolicy").and_then(JsonValue::as_object) {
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
                    let prev_ws = state.session.workspace().clone();
                    let prev_turn_epoch = state.session.turn_epoch();
                    match AgentSession::new(
                        reg,
                        cfg.sandbox_config.clone(),
                        Arc::clone(&cfg.task_budget),
                    ) {
                        Ok(mut fresh) => {
                            // Never rewind `turn_epoch` across `initTools` re-initialization!
                            fresh.advance_turn_epoch_to(prev_turn_epoch.saturating_add(1));
                            for (p, src) in prev_ws.to_source_map() {
                                let _ = fresh.put_module(&p, src);
                            }
                            state.session = fresh;
                            state.checkpoints.clear();
                            state.prepared_turns.clear();
                            state.plans.clear();
                            state.plan_order.clear();
                            state.wire_artifacts.lock().unwrap().clear_mappings();
                            state.uploads.clear();
                            state.exports.clear();
                            state.imports.clear();
                            stdout.send_control(&make_ok_frame(
                                req_id.as_deref(),
                                "initToolsResult",
                                vec![
                                    (
                                        "toolCount",
                                        JsonValue::Number(state.session.registry().len() as f64),
                                    ),
                                    ("dts", JsonValue::String(state.session.emit_dts())),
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
            match state.session.put_module(path, source) {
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
            match state.session.remove_module(path) {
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
        "artifactPut" => handle_artifact_put(req_id.as_deref(), j, stdout, state),
        "artifactPutBegin" => handle_artifact_put_begin(req_id.as_deref(), j, stdout, state),
        "artifactPutChunk" => handle_artifact_put_chunk(req_id.as_deref(), j, stdout, state),
        "artifactPutFinish" => handle_artifact_put_finish(req_id.as_deref(), j, stdout, state),
        "artifactMeta" => {
            let aid = j.get("artifactId").and_then(JsonValue::as_u64).unwrap_or(0);
            let info = {
                let store_arc = state.session.artifact_store();
                let store = store_arc.lock().unwrap();
                state
                    .wire_artifacts
                    .lock()
                    .unwrap()
                    .lookup_live(aid, &store)
                    .map(|(_, rec)| rec)
            };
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
        "artifactGet" => {
            let resp = serve_artifact_get(
                req_id.as_deref(),
                j,
                &state.wire_artifacts,
                &state.session.artifact_store(),
            );
            stdout.send_control(&resp);
        }
        "prepare" => {
            if state.prepared_turns.len() >= MAX_PREPARED_TURNS {
                stdout.send_control(&make_error_frame(
                    req_id.as_deref(),
                    "prepared_limit",
                    "maximum retained prepared turns reached; reset session to clear",
                ));
                return false;
            }
            let source = j.get("code").and_then(JsonValue::as_str).unwrap_or("");
            let filename = j
                .get("filename")
                .and_then(JsonValue::as_str)
                .unwrap_or("turn.ts");
            match state.session.prepare(source, filename) {
                Ok(prep) => {
                    let pid = format!("prep-{}", state.next_prep_id);
                    state.next_prep_id += 1;
                    let sha = prep.ibc_sha256().to_owned();
                    let man = manifest_to_json(prep.manifest());
                    let preflight_diags = JsonValue::Array(
                        prep.preflight_diagnostics()
                            .iter()
                            .map(preflight_diag_to_json)
                            .collect(),
                    );
                    let declared_bindings = JsonValue::Array(
                        prep.declared_bindings()
                            .iter()
                            .cloned()
                            .map(JsonValue::String)
                            .collect(),
                    );
                    state.prepared_turns.insert(pid.clone(), prep);
                    stdout.send_control(&make_ok_frame(
                        req_id.as_deref(),
                        "prepareResult",
                        vec![
                            ("preparedId", JsonValue::String(pid)),
                            ("ibcSha256", JsonValue::String(sha)),
                            ("manifest", man),
                            ("preflightDiagnostics", preflight_diags),
                            ("declaredBindings", declared_bindings),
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
        "run" | "runPrepared" | "plan" | "commitPlan" | "evalWithHeapRollback" => {
            return handle_run_variant(
                ty, req_id, j, cfg, stdin, stdout, interrupt, peer_dead, state,
            );
        }
        "replay" => {
            let run_id = req_id.unwrap_or_else(|| "replay".into());
            let bundle_str = j.get("bundle").and_then(JsonValue::as_str).unwrap_or("");
            let remaining_fuel = cfg.task_budget.remaining_fuel(cfg.fuel_ceiling);
            if remaining_fuel == 0 {
                stdout.send_control(&make_error_frame(
                    Some(&run_id),
                    "budget_exceeded",
                    "task fuel budget exhausted before replay",
                ));
                return false;
            }
            let limits = ReplayLimits {
                max_heap_bytes: state.session.config().max_heap_bytes,
                max_fuel_budget: remaining_fuel,
                timeout: Some(cfg.timeout_ceiling),
            };
            match ReplayBundle::from_json_str(bundle_str) {
                Ok(bundle) => match crate::replay_exec::replay_bundle_offline_with_limits(
                    &bundle,
                    state.session.registry(),
                    state.session.config(),
                    None,
                    limits,
                ) {
                    Ok(rep) => {
                        cfg.task_budget.add_fuel(rep.fuel_spent);
                        let dig = state.session.compute_base_state_digest();
                        stdout.send_control(&turn_report_to_run_result_frame(
                            &run_id,
                            &rep,
                            RunResultWireExtras {
                                dropped_logs: 0,
                                replay_bundle_json: None,
                                public_result_artifact_id: None,
                                turn_epoch: state.session.turn_epoch(),
                                base_state_digest: &dig,
                                plan_id: None,
                                pre_turn_checkpoint_id: None,
                                effect_ledger: None,
                            },
                        ));
                    }
                    Err(e) => stdout.send_control(&make_error_frame(
                        Some(&run_id),
                        "replay_error",
                        &e.to_string(),
                    )),
                },
                Err(e) => stdout.send_control(&make_error_frame(
                    Some(&run_id),
                    "invalid_bundle",
                    &e,
                )),
            }
        }
        "checkpoint" => {
            if state.checkpoints.len() >= state.session.config().max_checkpoints {
                stdout.send_control(&make_error_frame(
                    req_id.as_deref(),
                    "checkpoint_limit",
                    "maximum retained checkpoints reached; call dropCheckpoint first",
                ));
                return false;
            }
            match state.session.checkpoint() {
                Ok(ckpt) => {
                    let cid = format!("ckpt-{}", state.next_ckpt_id);
                    state.next_ckpt_id += 1;
                    let te = ckpt.turn_epoch();
                    let bsd = ckpt.base_state_digest().to_owned();
                    state.checkpoints.insert(cid.clone(), ckpt);
                    stdout.send_control(&make_ok_frame(
                        req_id.as_deref(),
                        "checkpointResult",
                        vec![
                            ("checkpointId", JsonValue::String(cid)),
                            ("turnEpoch", JsonValue::Number(te as f64)),
                            ("baseStateDigest", JsonValue::String(bsd)),
                        ],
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
            let dropped = state.checkpoints.remove(cid).is_some();
            stdout.send_control(&make_ok_frame(
                req_id.as_deref(),
                "dropCheckpointResult",
                vec![("dropped", JsonValue::Bool(dropped))],
            ));
        }
        "rollback" => {
            let cid = j.get("checkpointId").and_then(JsonValue::as_str).unwrap_or("");
            let Some(ckpt) = state.checkpoints.get(cid).cloned() else {
                stdout.send_control(&make_error_frame(
                    req_id.as_deref(),
                    "unknown_checkpoint",
                    &format!("unknown checkpointId '{cid}'"),
                ));
                return false;
            };
            match state.session.rollback(&ckpt) {
                Ok(()) => {
                    state.reconcile_wire_artifacts();
                    stdout.send_control(&make_ok_frame(
                        req_id.as_deref(),
                        "rollbackResult",
                        vec![
                            ("checkpointId", JsonValue::String(cid.to_owned())),
                            (
                                "turnEpoch",
                                JsonValue::Number(state.session.turn_epoch() as f64),
                            ),
                            (
                                "baseStateDigest",
                                JsonValue::String(state.session.compute_base_state_digest()),
                            ),
                        ],
                    ));
                }
                Err(e) => stdout.send_control(&make_error_frame(
                    req_id.as_deref(),
                    "rollback_error",
                    &e.to_string(),
                )),
            }
        }
        "exportCheckpoint" => handle_export_checkpoint(req_id.as_deref(), j, stdout, state),
        "exportCheckpointChunk" => {
            handle_export_checkpoint_chunk(req_id.as_deref(), j, stdout, state)
        }
        "importCheckpoint" => handle_import_checkpoint_single(req_id.as_deref(), j, stdout, state),
        "importCheckpointBegin" => {
            handle_import_checkpoint_begin(req_id.as_deref(), stdout, state)
        }
        "importCheckpointChunk" => {
            handle_import_checkpoint_chunk(req_id.as_deref(), j, stdout, state)
        }
        "importCheckpointFinish" => {
            handle_import_checkpoint_finish(req_id.as_deref(), j, stdout, state)
        }
        "reset" => match state.session.reset() {
            Ok(()) => {
                state.checkpoints.clear();
                state.prepared_turns.clear();
                state.plans.clear();
                state.plan_order.clear();
                state.wire_artifacts.lock().unwrap().clear_mappings();
                state.uploads.clear();
                state.exports.clear();
                state.imports.clear();
                stdout.send_control(&make_ok_frame(req_id.as_deref(), "resetResult", vec![]));
            }
            Err(e) => stdout.send_control(&make_error_frame(
                req_id.as_deref(),
                "reset_error",
                &e.to_string(),
            )),
        },
        "toolResult" => {}
        "cancel" | "pause" | "resume" | "abort" => {
            if !peer_dead.load(Ordering::SeqCst) {
                interrupt.clear();
            }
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
    false
}

#[allow(clippy::too_many_arguments)]
fn handle_run_variant(
    ty: &str,
    req_id: Option<String>,
    j: &JsonValue,
    cfg: &WorkerConfig,
    stdin: &BoundedStdinReader,
    stdout: &BoundedStdoutWriter,
    interrupt: &InterruptHandle,
    peer_dead: &Arc<AtomicBool>,
    state: &mut WorkerState,
) -> bool {
    let run_id = req_id.unwrap_or_else(|| ty.to_owned());
    let prep_opt = if ty == "runPrepared" {
        let pid = j.get("preparedId").and_then(JsonValue::as_str).unwrap_or("");
        match state.prepared_turns.get(pid).cloned() {
            Some(p) => Some(p),
            None => {
                stdout.send_control(&make_error_frame(
                    Some(&run_id),
                    "unknown_prepared",
                    "unknown preparedId",
                ));
                return false;
            }
        }
    } else {
        None
    };

    let plan_opt: Option<PlanHandle> = if ty == "commitPlan" {
        let pid = j.get("planId").and_then(JsonValue::as_str).unwrap_or("");
        match state.plans.get(pid).cloned() {
            Some(h) => Some(h),
            None => {
                stdout.send_control(&make_error_frame(
                    Some(&run_id),
                    "unknown_plan",
                    &format!("unknown planId '{pid}'"),
                ));
                return false;
            }
        }
    } else {
        None
    };

    // Optional `resume` spec on `"run"` (`LLP 0017.000 §2.5`).
    let resume_spec: Option<(Option<String>, ResumeOptions)> = if ty == "run"
        && let Some(res_obj) = j.get("resume")
        && !matches!(res_obj, JsonValue::Null)
    {
        let from_ckpt = res_obj
            .get("fromCheckpoint")
            .and_then(JsonValue::as_str)
            .map(ToOwned::to_owned);
        let Some(ledger_val) = res_obj.get("ledger") else {
            stdout.send_control(&make_error_frame(
                Some(&run_id),
                "invalid_request",
                "resume requires a 'ledger' object",
            ));
            return false;
        };
        let ledger = match EffectLedger::from_json_value(ledger_val) {
            Ok(l) => l,
            Err(e) => {
                stdout.send_control(&make_error_frame(
                    Some(&run_id),
                    "invalid_ledger",
                    &e,
                ));
                return false;
            }
        };
        let replay_reads = res_obj
            .get("replayReads")
            .and_then(JsonValue::as_bool)
            .unwrap_or(false);
        let divergence_policy = match res_obj
            .get("divergencePolicy")
            .and_then(JsonValue::as_str)
            .unwrap_or("failOnOrphanedCommitted")
        {
            "failOnOrphanedCommitted" => DivergencePolicy::FailOnOrphanedCommitted,
            "goLiveWithOrphans" => DivergencePolicy::GoLiveWithOrphans,
            other => {
                stdout.send_control(&make_error_frame(
                    Some(&run_id),
                    "invalid_request",
                    &format!("unknown divergencePolicy '{other}'"),
                ));
                return false;
            }
        };
        Some((
            from_ckpt,
            ResumeOptions {
                ledger,
                replay_reads,
                divergence_policy,
            },
        ))
    } else {
        None
    };

    // Validate ALL request parameters BEFORE mutating session state (fromCheckpoint rollback)
    // or allocating checkpoint capacity (autoCheckpoint)!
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
    let result_schema = j
        .get("resultSchema")
        .filter(|v| !matches!(v, JsonValue::Null))
        .cloned();
    let rollback_on_invalid_result = j
        .get("rollbackOnInvalidResult")
        .and_then(JsonValue::as_bool)
        .unwrap_or(false);
    let grant_policy = match parse_grant_policy(j) {
        Ok(gp) => gp,
        Err(e) => {
            stdout.send_control(&make_error_frame(Some(&run_id), "invalid_request", &e));
            return false;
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

    // If `resume.fromCheckpoint` is specified, roll back atomically BEFORE executing!
    if let Some((Some(ref cid), _)) = resume_spec {
        let Some(ckpt) = state.checkpoints.get(cid).cloned() else {
            stdout.send_control(&make_error_frame(
                Some(&run_id),
                "unknown_checkpoint",
                &format!("resume.fromCheckpoint unknown checkpointId '{cid}'"),
            ));
            return false;
        };
        if let Err(e) = state.session.rollback(&ckpt) {
            stdout.send_control(&make_error_frame(
                Some(&run_id),
                "rollback_error",
                &e.to_string(),
            ));
            return false;
        }
        state.reconcile_wire_artifacts();
    }

    // Optional `autoCheckpoint: true` captures a ~33 µs pre-turn checkpoint for atomic repair-and-resume!
    let auto_checkpoint = j
        .get("autoCheckpoint")
        .and_then(JsonValue::as_bool)
        .unwrap_or(false);
    let pre_turn_ckpt_id: Option<String> = if auto_checkpoint && ty == "run" {
        if state.checkpoints.len() >= state.session.config().max_checkpoints {
            stdout.send_control(&make_error_frame(
                Some(&run_id),
                "checkpoint_limit",
                "maximum retained checkpoints reached; cannot satisfy autoCheckpoint",
            ));
            return false;
        }
        match state.session.checkpoint() {
            Ok(ckpt) => {
                let cid = format!("ckpt-{}", state.next_ckpt_id);
                state.next_ckpt_id += 1;
                state.checkpoints.insert(cid.clone(), ckpt);
                Some(cid)
            }
            Err(e) => {
                stdout.send_control(&make_error_frame(
                    Some(&run_id),
                    "checkpoint_error",
                    &e.to_string(),
                ));
                return false;
            }
        }
    } else {
        None
    };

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

    let store_arc = state.session.artifact_store();
    let mut bridge = NdjsonTurnBridge::new(
        run_id.clone(),
        stdin,
        stdout,
        Arc::clone(&state.wire_artifacts),
        Arc::clone(&store_arc),
    );
    let mut pauser = NdjsonPause {
        run_id: run_id.clone(),
        stdin,
        stdout,
        wire_artifacts: Arc::clone(&state.wire_artifacts),
        artifact_store: store_arc,
        interrupt: interrupt.clone(),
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
        result_schema,
        rollback_on_invalid_result,
    };

    type RunExecOut = (AgentTurnReport, Option<String>, Option<PlanHandle>);
    let exec_res: Result<RunExecOut, (&str, String)> = match ty {
        "runPrepared" => {
            let prep = prep_opt.as_ref().unwrap();
            Ok((state.session.run_prepared_with_options(prep, opts), None, None))
        }
        "plan" => state
            .session
            .plan_with_options(source, filename, opts)
            .map(|p| (p.report, None, Some(p.handle)))
            .map_err(|e| ("plan_error", e.to_string())),
        "commitPlan" => {
            let handle = plan_opt.as_ref().unwrap();
            state
                .session
                .commit_plan(handle, opts)
                .map(|r| (r, None, None))
                .map_err(|e| match e {
                    AgentError::PlanStale(m) => ("plan_stale", m),
                    other => ("commit_plan_error", other.to_string()),
                })
        }
        "evalWithHeapRollback" => state
            .session
            .eval_with_heap_rollback_with_options(source, filename, opts)
            .map(|r| (r, None, None))
            .map_err(|e| ("rollback_error", e.to_string())),
        _ if resume_spec.is_some() => {
            let (_, res_opts) = resume_spec.unwrap();
            state
                .session
                .eval_resuming(source, filename, res_opts, opts)
                .map(|r| (r, None, None))
                .map_err(|e| match e {
                    AgentError::UnresolvedIndeterminateEffects(_) => {
                        ("unresolved_indeterminate_effects", e.to_string())
                    }
                    AgentError::OrphanedCommittedEffects { .. } => {
                        ("orphaned_committed_effects", e.to_string())
                    }
                    AgentError::ReplayDiverged(_) => ("resume_base_mismatch", e.to_string()),
                    other => ("resume_error", other.to_string()),
                })
        }
        _ if record => {
            let (rep, bundle) = state
                .session
                .eval_with_record_and_options(source, filename, opts);
            let red = &state.session.config().redaction;
            let must_redact = (!state.session.config().record_tainted_outputs
                && (rep.taint_mask != 0 || bundle_has_sensitive_artifact(&bundle, red)))
                || (red.redact_replay_export
                    && (red.is_tainted(rep.taint_mask)
                        || bundle_has_sensitive_artifact(&bundle, red)));
            let b_str = if must_redact {
                bundle.to_redacted_audit_json(&red.placeholder)
            } else {
                bundle.to_json_string()
            };
            Ok((rep, Some(b_str), None))
        }
        _ => Ok((state.session.eval_with_options(source, filename, opts), None, None)),
    };

    let fatal = bridge.fatal_oversized || (cfg.abort_on_stdin_eof && peer_dead.load(Ordering::SeqCst));
    drop(bridge);
    drop(pauser);
    if !peer_dead.load(Ordering::SeqCst) {
        interrupt.clear();
    }
    let dropped = stdout.take_dropped_logs();

    // After rollback-capable modes (`plan`, `commitPlan`, `evalWithHeapRollback`, or
    // `rollbackOnInvalidResult`), reconcile wire artifact handles with live store so stale IDs never alias!
    if matches!(ty, "plan" | "commitPlan" | "evalWithHeapRollback") || rollback_on_invalid_result {
        state.reconcile_wire_artifacts();
    }

    match exec_res {
        Ok((report, bundle_str, plan_handle_opt)) => {
            let plan_id = plan_handle_opt.map(|h| {
                let pid = format!("plan-{}", state.next_plan_id);
                state.next_plan_id += 1;
                while state.plans.len() >= MAX_PLANS {
                    if let Some(old) = state.plan_order.pop_front() {
                        state.plans.remove(&old);
                    } else {
                        break;
                    }
                }
                state.plan_order.push_back(pid.clone());
                state.plans.insert(pid.clone(), h);
                pid
            });
            // Only publish a wire `resultArtifactId` if that handle is STILL LIVE in the active store!
            let pub_art_id = report.result_artifact_id.and_then(|hid| {
                let store_arc = state.session.artifact_store();
                let store = store_arc.lock().unwrap();
                store
                    .get(hid)
                    .map(|rec| state.wire_artifacts.lock().unwrap().register(hid, rec.uid))
            });
            let effect_ledger_json = if !report.ok && !report.effect_ledger.entries.is_empty() {
                Some(report.effect_ledger.to_json_value(
                    &state.session.config().redaction,
                    state.session.config().record_tainted_outputs,
                    report.taint_mask,
                ))
            } else {
                None
            };
            let base_digest = state.session.compute_base_state_digest();
            let turn_epoch = state.session.turn_epoch();
            stdout.send_control(&turn_report_to_run_result_frame(
                &run_id,
                &report,
                RunResultWireExtras {
                    dropped_logs: dropped,
                    replay_bundle_json: bundle_str,
                    public_result_artifact_id: pub_art_id,
                    turn_epoch,
                    base_state_digest: &base_digest,
                    plan_id: plan_id.as_deref(),
                    pre_turn_checkpoint_id: pre_turn_ckpt_id.as_deref(),
                    effect_ledger: effect_ledger_json,
                },
            ));
        }
        Err((code, msg)) => {
            stdout.send_control(&make_error_frame(Some(&run_id), code, &msg));
        }
    }
    fatal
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
                        Some(v) => v.as_bool().ok_or_else(|| {
                            "grantPolicy.rejectOpen must be a boolean".to_owned()
                        })?,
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
