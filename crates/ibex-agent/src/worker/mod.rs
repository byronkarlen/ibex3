//! Unified `ibex3-agent` NDJSON v1 worker runtime built directly over [`crate::AgentSession`],
//! [`crate::driver::AsyncToolHost`], and [`crate::os_sandbox`] (`LLP 0016.005`, `LLP 0017.000`).
//!
//! Host process ALWAYS remains authoritative over tool execution, grants, and aggregate budgets
//! across worker respawns.
//!
//! @ref LLP 0017.000#21-strictly-monotonic-external-ids-turn_epoch-branch_id-wire-artifactid — monotonic non-rewinding WireArtifactTable
//! @ref LLP 0017.000#23-upfront-modular-splits-keeping-every-file-well-under-1500-lines — modular worker split

mod bridge;
mod dispatch;
pub mod io;
pub mod protocol;
mod transfer;

use crate::artifacts::ArtifactStore;
use crate::json::{JsonValue, base64_encode};
use crate::os_sandbox::{
    OsSandboxLevel, OsSandboxMode, apply_stage1_single_threaded, apply_stage3_post_threads,
};
use crate::replay::parse_hex_u64;
use crate::sandbox::{AgentSandboxConfig, PlanHandle, PreparedTurn};
use crate::session::{AgentSession, Checkpoint};
use crate::tools::{TaskBudget, ToolRegistry};
use crate::worker::io::{
    BoundedStdinReader, BoundedStdoutWriter, DEFAULT_MAX_FRAME_BYTES, InboundFrame,
};
use crate::worker::protocol::{make_error_frame, make_ok_frame};
use ibex_seam::handle::OpaqueHandleId;
use ibex_vm::InterruptHandle;
use std::collections::{HashMap, VecDeque};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

pub const MAX_TURN_FUEL_CEILING: u64 = 500_000_000;
pub const MAX_TURN_TIMEOUT_CEILING_MS: u64 = 300_000;

pub(crate) const MAX_ACTIVE_UPLOADS: usize = 16;
pub(crate) const MAX_AGGREGATE_UPLOAD_BYTES: usize = 64 * 1024 * 1024;
pub(crate) const MAX_PREPARED_TURNS: usize = 64;
pub(crate) const MAX_PLANS: usize = 16;
pub(crate) const MAX_ACTIVE_EXPORTS: usize = 4;
pub(crate) const MAX_EXPORT_BYTES: usize = 128 * 1024 * 1024;
pub(crate) const MAX_ACTIVE_IMPORTS: usize = 4;
pub(crate) const MAX_IMPORT_BYTES: usize = 128 * 1024 * 1024;
const DEFAULT_ARTIFACT_GET_CHUNK_BYTES: usize = 1024 * 1024;
const MAX_ARTIFACT_GET_CHUNK_BYTES: usize = 2 * 1024 * 1024;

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
    /// When `true`, closing stdin or hitting stdout `BrokenPipe` immediately aborts any in-flight
    /// turn so orphaned compute-bound workers exit promptly (`LLP 0017.001 §2.4`).
    pub abort_on_stdin_eof: bool,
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
            abort_on_stdin_eof: false,
        }
    }
}

pub(crate) struct ChunkedArtifactUpload {
    pub(crate) media_type: String,
    pub(crate) label: Option<String>,
    pub(crate) taint_mask: u64,
    pub(crate) guest_readable: bool,
    pub(crate) buf: Vec<u8>,
}

/// Monotonic non-rewinding bidirectional map between wire `artifactId: u64` and live
/// `(OpaqueHandleId, uid)` pairs (`LLP 0017.000 §2.1`). `next_id` NEVER rewinds on `rollback`,
/// `reset`, or `importCheckpoint`, and pinning by immutable record `uid` prevents cross-branch
/// or cross-checkpoint slot aliasing!
pub(crate) struct WireArtifactTable {
    next_id: u64,
    wire_to_handle: HashMap<u64, (OpaqueHandleId, u64)>,
    handle_to_wire: HashMap<(OpaqueHandleId, u64), u64>,
}

impl WireArtifactTable {
    fn new() -> Self {
        Self {
            next_id: 1,
            wire_to_handle: HashMap::new(),
            handle_to_wire: HashMap::new(),
        }
    }

    pub(crate) fn register(&mut self, hid: OpaqueHandleId, uid: u64) -> u64 {
        if let Some(&existing) = self.handle_to_wire.get(&(hid, uid)) {
            return existing;
        }
        let wid = self.next_id;
        self.next_id = self.next_id.saturating_add(1);
        self.wire_to_handle.insert(wid, (hid, uid));
        self.handle_to_wire.insert((hid, uid), wid);
        wid
    }

    pub(crate) fn lookup_live(
        &self,
        wire_id: u64,
        store: &ArtifactStore,
    ) -> Option<(OpaqueHandleId, crate::artifacts::ArtifactHandleRecord)> {
        let &(hid, uid) = self.wire_to_handle.get(&wire_id)?;
        let rec = store.get(hid)?;
        if rec.uid != uid {
            return None;
        }
        Some((hid, rec.clone()))
    }

    /// Clear all active mappings WITHOUT resetting `next_id` so old wire IDs can never alias!
    pub(crate) fn clear_mappings(&mut self) {
        self.wire_to_handle.clear();
        self.handle_to_wire.clear();
    }

    /// Reconcile mappings after `rollback`, `plan`, `commitPlan`, or `importCheckpoint`: retain a
    /// wire ID ONLY when the exact `(OpaqueHandleId, uid)` record is still live in `store`, and
    /// assign fresh monotonic wire IDs to any restored live records not yet mapped!
    pub(crate) fn reconcile_with_store(&mut self, store: &ArtifactStore) {
        let live: Vec<(OpaqueHandleId, u64)> =
            store.iter_live().map(|(hid, rec)| (hid, rec.uid)).collect();
        self.wire_to_handle
            .retain(|_, (hid, uid)| store.get(*hid).is_some_and(|r| r.uid == *uid));
        self.handle_to_wire
            .retain(|(hid, uid), _| store.get(*hid).is_some_and(|r| r.uid == *uid));
        for (hid, uid) in live {
            let _ = self.register(hid, uid);
        }
    }
}

pub(crate) struct WorkerState {
    pub(crate) session: AgentSession,
    pub(crate) checkpoints: HashMap<String, Checkpoint>,
    pub(crate) next_ckpt_id: u64,
    pub(crate) prepared_turns: HashMap<String, PreparedTurn>,
    pub(crate) next_prep_id: u64,
    pub(crate) plans: HashMap<String, PlanHandle>,
    pub(crate) plan_order: VecDeque<String>,
    pub(crate) next_plan_id: u64,
    pub(crate) wire_artifacts: Arc<Mutex<WireArtifactTable>>,
    pub(crate) uploads: HashMap<String, ChunkedArtifactUpload>,
    pub(crate) next_upload_id: u64,
    pub(crate) exports: HashMap<String, Vec<u8>>,
    pub(crate) next_export_id: u64,
    pub(crate) imports: HashMap<String, Vec<u8>>,
    pub(crate) next_import_id: u64,
}

impl WorkerState {
    fn new(session: AgentSession) -> Self {
        Self {
            session,
            checkpoints: HashMap::new(),
            next_ckpt_id: 1,
            prepared_turns: HashMap::new(),
            next_prep_id: 1,
            plans: HashMap::new(),
            plan_order: VecDeque::new(),
            next_plan_id: 1,
            wire_artifacts: Arc::new(Mutex::new(WireArtifactTable::new())),
            uploads: HashMap::new(),
            next_upload_id: 1,
            exports: HashMap::new(),
            next_export_id: 1,
            imports: HashMap::new(),
            next_import_id: 1,
        }
    }

    pub(crate) fn reconcile_wire_artifacts(&self) {
        let store_arc = self.session.artifact_store();
        let store = store_arc.lock().unwrap();
        self.wire_artifacts.lock().unwrap().reconcile_with_store(&store);
    }
}

/// Serve a bounded read-only `artifactGet` request (usable both idle AND mid-turn without touching
/// the paused `Vm`!) (`LLP 0017.000 §2.4`).
pub(crate) fn serve_artifact_get(
    req_id: Option<&str>,
    j: &JsonValue,
    wire_artifacts: &Arc<Mutex<WireArtifactTable>>,
    artifact_store: &Arc<Mutex<ArtifactStore>>,
) -> JsonValue {
    let aid = j.get("artifactId").and_then(JsonValue::as_u64).unwrap_or(0);
    let offset = j.get("offset").and_then(JsonValue::as_u64).unwrap_or(0) as usize;
    let max_bytes = j
        .get("maxBytes")
        .and_then(JsonValue::as_u64)
        .map(|n| n as usize)
        .unwrap_or(DEFAULT_ARTIFACT_GET_CHUNK_BYTES)
        .clamp(1, MAX_ARTIFACT_GET_CHUNK_BYTES);
    let rec = {
        let store = artifact_store.lock().unwrap();
        wire_artifacts
            .lock()
            .unwrap()
            .lookup_live(aid, &store)
            .map(|(_, r)| r)
    };
    let Some(rec) = rec else {
        return make_error_frame(req_id, "unknown_artifact", "unknown or stale artifactId");
    };
    let total = rec.bytes.len();
    let start = offset.min(total);
    let end = start.saturating_add(max_bytes).min(total);
    let eof = end >= total;
    let b64 = base64_encode(&rec.bytes[start..end]);
    let mut fields = vec![
        ("artifactId", JsonValue::Number(aid as f64)),
        ("offset", JsonValue::Number(start as f64)),
        ("byteLength", JsonValue::Number((end - start) as f64)),
        ("totalBytes", JsonValue::Number(total as f64)),
        ("eof", JsonValue::Bool(eof)),
        ("bytesBase64", JsonValue::String(b64)),
        ("sha256", JsonValue::String(rec.internal_sha256)),
        ("mediaType", JsonValue::String(rec.media_type)),
        (
            "taintMaskHex",
            JsonValue::String(format!("0x{:x}", rec.taint_mask)),
        ),
        ("guestReadable", JsonValue::Bool(rec.guest_readable)),
    ];
    if let Some(lbl) = rec.label {
        fields.push(("label", JsonValue::String(lbl)));
    }
    make_ok_frame(req_id, "artifactGetResult", fields)
}

/// Run the full `ibex3-agent` NDJSON v1 stdio event loop.
pub fn run_worker(mut cfg: WorkerConfig) -> Result<(), String> {
    // Stage 1: Single-threaded OS hardening BEFORE spawning ANY threads!
    apply_stage1_single_threaded(cfg.os_sandbox)?;

    // Stage 2: Spawn bounded stdin reader + stdout writer threads (both hit ready barrier!).
    let interrupt = InterruptHandle::new();
    let peer_dead = Arc::new(AtomicBool::new(false));
    let stdin = BoundedStdinReader::spawn(
        cfg.max_frame_bytes,
        interrupt.clone(),
        cfg.abort_on_stdin_eof,
        Arc::clone(&peer_dead),
    )?;
    let stdout = BoundedStdoutWriter::spawn(
        cfg.abort_on_stdin_eof.then(|| interrupt.clone()),
        Arc::clone(&peer_dead),
    )?;

    // Stage 3: Lock down RLIMIT_NOFILE=0 + Linux x86_64/aarch64 seccomp-bpf allowlist!
    let sandbox_level: OsSandboxLevel = apply_stage3_post_threads(cfg.os_sandbox)?;

    let session = AgentSession::new(
        ToolRegistry::new(),
        cfg.sandbox_config.clone(),
        Arc::clone(&cfg.task_budget),
    )
    .map_err(|e| format!("failed to boot initial AgentSession: {e}"))?;
    let mut state = WorkerState::new(session);

    loop {
        if cfg.abort_on_stdin_eof && peer_dead.load(Ordering::SeqCst) {
            break;
        }
        match stdin.recv() {
            InboundFrame::Eof => break,
            InboundFrame::Oversized(n) => {
                stdout.send_control(&make_error_frame(
                    None,
                    "frame_too_large",
                    &format!(
                        "frame ({n} bytes) exceeded maxFrameBytes ({})",
                        cfg.max_frame_bytes
                    ),
                ));
                continue;
            }
            InboundFrame::InvalidJson(e) => {
                stdout.send_control(&make_error_frame(None, "invalid_json", &e));
                continue;
            }
            InboundFrame::Json(j) => {
                if cfg.abort_on_stdin_eof && peer_dead.load(Ordering::SeqCst) {
                    break;
                }
                if dispatch::handle_command(
                    &j,
                    &mut cfg,
                    sandbox_level,
                    &stdin,
                    &stdout,
                    &interrupt,
                    &peer_dead,
                    &mut state,
                ) {
                    break;
                }
            }
        }
    }

    stdout.shutdown();
    stdin.detach();
    Ok(())
}

pub(crate) fn parse_optional_taint_bits(j: &JsonValue) -> Result<u64, String> {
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

pub(crate) fn parse_optional_bool(
    j: &JsonValue,
    key: &str,
    default: bool,
) -> Result<bool, String> {
    match j.get(key) {
        None => Ok(default),
        Some(v) => v
            .as_bool()
            .ok_or_else(|| format!("'{key}' must be a boolean")),
    }
}
