//! Bounded artifact upload and binary `IBXC` v2 checkpoint export/import transfer handlers
//! extracted from `worker/dispatch.rs` (`LLP 0017.000 §2.3–2.4`).

use crate::artifacts::ArtifactHandleRecord;
use crate::json::{JsonValue, base64_decode, base64_encode};
use crate::replay::{parse_hex_u64, sha256_hex};
use crate::sandbox::{ImportBlobAuthority, ImportHostAuthority};
use crate::session::Checkpoint;
use crate::worker::io::BoundedStdoutWriter;
use crate::worker::protocol::{artifact_manifest_to_json, make_error_frame, make_ok_frame};
use crate::worker::{
    ChunkedArtifactUpload, MAX_ACTIVE_EXPORTS, MAX_ACTIVE_IMPORTS, MAX_ACTIVE_UPLOADS,
    MAX_AGGREGATE_UPLOAD_BYTES, MAX_EXPORT_BYTES, MAX_IMPORT_BYTES, WorkerState,
    parse_optional_bool, parse_optional_taint_bits,
};
use std::collections::BTreeMap;
use std::sync::Arc;

const INLINE_CHECKPOINT_THRESHOLD_BYTES: usize = 2 * 1024 * 1024;
const MAX_CHECKPOINT_CHUNK_BYTES: usize = 2 * 1024 * 1024;
const DEFAULT_CHECKPOINT_CHUNK_BYTES: usize = 1024 * 1024;

pub(crate) fn handle_artifact_put(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    let b64 = j.get("bytesBase64").and_then(JsonValue::as_str);
    let text = j.get("text").and_then(JsonValue::as_str);
    let bytes = match (b64, text) {
        (Some(b), _) => match base64_decode(b, 32 * 1024 * 1024) {
            Ok(v) => v,
            Err(e) => {
                stdout.send_control(&make_error_frame(req_id, "invalid_artifact", &e));
                return;
            }
        },
        (None, Some(t)) => t.as_bytes().to_vec(),
        (None, None) => {
            stdout.send_control(&make_error_frame(
                req_id,
                "invalid_request",
                "artifactPut requires 'bytesBase64' or 'text'",
            ));
            return;
        }
    };
    let media_type = j
        .get("mediaType")
        .and_then(JsonValue::as_str)
        .unwrap_or("application/octet-stream");
    let label = j.get("label").and_then(JsonValue::as_str).map(ToOwned::to_owned);
    let taint_mask = match parse_optional_taint_bits(j) {
        Ok(bits) => bits,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "invalid_artifact", &e));
            return;
        }
    };
    let guest_readable = match parse_optional_bool(j, "guestReadable", true) {
        Ok(b) => b,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "invalid_artifact", &e));
            return;
        }
    };
    let rec = ArtifactHandleRecord::new(bytes, media_type, label, taint_mask, guest_readable);
    let rec_uid = rec.uid;
    let sha = rec.internal_sha256.clone();
    let len = rec.bytes.len();
    match state.session.put_artifact(rec) {
        Ok(hid) => {
            let pub_id = state.wire_artifacts.lock().unwrap().register(hid, rec_uid);
            stdout.send_control(&make_ok_frame(
                req_id,
                "artifactPutResult",
                vec![
                    ("artifactId", JsonValue::Number(pub_id as f64)),
                    ("byteLength", JsonValue::Number(len as f64)),
                    ("sha256", JsonValue::String(sha)),
                ],
            ));
        }
        Err(e) => stdout.send_control(&make_error_frame(
            req_id,
            "artifact_error",
            &e.to_string(),
        )),
    }
}

pub(crate) fn handle_artifact_put_begin(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    if state.uploads.len() >= MAX_ACTIVE_UPLOADS {
        stdout.send_control(&make_error_frame(
            req_id,
            "upload_limit",
            "maximum concurrent chunked artifact uploads reached",
        ));
        return;
    }
    let taint_mask = match parse_optional_taint_bits(j) {
        Ok(bits) => bits,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "invalid_artifact", &e));
            return;
        }
    };
    let guest_readable = match parse_optional_bool(j, "guestReadable", true) {
        Ok(b) => b,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "invalid_artifact", &e));
            return;
        }
    };
    let uid = format!("up-{}", state.next_upload_id);
    state.next_upload_id += 1;
    state.uploads.insert(
        uid.clone(),
        ChunkedArtifactUpload {
            media_type: j
                .get("mediaType")
                .and_then(JsonValue::as_str)
                .unwrap_or("application/octet-stream")
                .to_owned(),
            label: j.get("label").and_then(JsonValue::as_str).map(ToOwned::to_owned),
            taint_mask,
            guest_readable,
            buf: Vec::new(),
        },
    );
    stdout.send_control(&make_ok_frame(
        req_id,
        "artifactPutBeginResult",
        vec![("uploadId", JsonValue::String(uid))],
    ));
}

pub(crate) fn handle_artifact_put_chunk(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    let uid = j.get("uploadId").and_then(JsonValue::as_str).unwrap_or("");
    let b64 = j.get("bytesBase64").and_then(JsonValue::as_str).unwrap_or("");
    let agg_bytes: usize = state.uploads.values().map(|u| u.buf.len()).sum();
    let Some(up) = state.uploads.get_mut(uid) else {
        stdout.send_control(&make_error_frame(req_id, "unknown_upload", "unknown uploadId"));
        return;
    };
    match base64_decode(b64, 16 * 1024 * 1024) {
        Ok(chunk) => {
            if up.buf.len().saturating_add(chunk.len()) > 64 * 1024 * 1024
                || agg_bytes.saturating_add(chunk.len()) > MAX_AGGREGATE_UPLOAD_BYTES
            {
                state.uploads.remove(uid);
                stdout.send_control(&make_error_frame(
                    req_id,
                    "artifact_too_large",
                    "chunked artifact exceeds 64 MiB limit",
                ));
                return;
            }
            up.buf.extend_from_slice(&chunk);
            stdout.send_control(&make_ok_frame(
                req_id,
                "artifactPutChunkResult",
                vec![("receivedBytes", JsonValue::Number(up.buf.len() as f64))],
            ));
        }
        Err(e) => stdout.send_control(&make_error_frame(req_id, "invalid_chunk", &e)),
    }
}

pub(crate) fn handle_artifact_put_finish(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    let uid = j.get("uploadId").and_then(JsonValue::as_str).unwrap_or("");
    let Some(up) = state.uploads.remove(uid) else {
        stdout.send_control(&make_error_frame(req_id, "unknown_upload", "unknown uploadId"));
        return;
    };
    let rec = ArtifactHandleRecord::new(
        up.buf,
        up.media_type,
        up.label,
        up.taint_mask,
        up.guest_readable,
    );
    let rec_uid = rec.uid;
    let sha = rec.internal_sha256.clone();
    let len = rec.bytes.len();
    match state.session.put_artifact(rec) {
        Ok(hid) => {
            let pub_id = state.wire_artifacts.lock().unwrap().register(hid, rec_uid);
            stdout.send_control(&make_ok_frame(
                req_id,
                "artifactPutFinishResult",
                vec![
                    ("artifactId", JsonValue::Number(pub_id as f64)),
                    ("byteLength", JsonValue::Number(len as f64)),
                    ("sha256", JsonValue::String(sha)),
                ],
            ));
        }
        Err(e) => stdout.send_control(&make_error_frame(
            req_id,
            "artifact_error",
            &e.to_string(),
        )),
    }
}

pub(crate) fn handle_export_checkpoint(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    let cid = j.get("checkpointId").and_then(JsonValue::as_str).unwrap_or("");
    let Some(ckpt) = state.checkpoints.get(cid).cloned() else {
        stdout.send_control(&make_error_frame(
            req_id,
            "unknown_checkpoint",
            &format!("unknown checkpointId '{cid}'"),
        ));
        return;
    };
    let bytes = match ckpt.to_ibs0_bytes() {
        Ok(b) => b,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "export_error", &e.to_string()));
            return;
        }
    };
    let total_bytes = bytes.len();
    let sha = sha256_hex(&bytes);
    let manifest_entries: Vec<_> = {
        let store_arc = state.session.artifact_store();
        let store = store_arc.lock().unwrap();
        let mut wa = state.wire_artifacts.lock().unwrap();
        ckpt.artifact_manifest()
            .into_iter()
            .map(|e| {
                let wire_id = if store.get(e.handle).is_some_and(|r| r.uid == e.uid) {
                    Some(wa.register(e.handle, e.uid))
                } else {
                    None
                };
                (e, wire_id)
            })
            .collect()
    };
    let manifest = artifact_manifest_to_json(&manifest_entries);
    let mut fields = vec![
        ("totalBytes", JsonValue::Number(total_bytes as f64)),
        ("sha256", JsonValue::String(sha)),
        (
            "taintMaskHex",
            JsonValue::String(format!("0x{:x}", ckpt.taint_mask())),
        ),
        ("turnEpoch", JsonValue::Number(ckpt.turn_epoch() as f64)),
        (
            "baseStateDigest",
            JsonValue::String(ckpt.base_state_digest().to_owned()),
        ),
        ("artifactManifest", manifest),
    ];
    if total_bytes <= INLINE_CHECKPOINT_THRESHOLD_BYTES {
        fields.push(("bytesBase64", JsonValue::String(base64_encode(&bytes))));
        stdout.send_control(&make_ok_frame(req_id, "exportCheckpointResult", fields));
        return;
    }
    let agg_bytes: usize = state.exports.values().map(Vec::len).sum();
    if state.exports.len() >= MAX_ACTIVE_EXPORTS
        || agg_bytes.saturating_add(total_bytes) > MAX_EXPORT_BYTES
    {
        stdout.send_control(&make_error_frame(
            req_id,
            "export_limit",
            "checkpoint export buffer capacity exceeded; drain pending exports first",
        ));
        return;
    }
    let eid = format!("exp-{}", state.next_export_id);
    state.next_export_id += 1;
    state.exports.insert(eid.clone(), bytes);
    fields.push(("exportId", JsonValue::String(eid)));
    stdout.send_control(&make_ok_frame(req_id, "exportCheckpointResult", fields));
}

pub(crate) fn handle_export_checkpoint_chunk(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    let eid = j.get("exportId").and_then(JsonValue::as_str).unwrap_or("");
    let offset = j.get("offset").and_then(JsonValue::as_u64).unwrap_or(0) as usize;
    let max_bytes = j
        .get("maxBytes")
        .and_then(JsonValue::as_u64)
        .map(|n| n as usize)
        .unwrap_or(DEFAULT_CHECKPOINT_CHUNK_BYTES)
        .clamp(1, MAX_CHECKPOINT_CHUNK_BYTES);
    let Some(buf) = state.exports.get(eid) else {
        stdout.send_control(&make_error_frame(req_id, "unknown_export", "unknown exportId"));
        return;
    };
    let total = buf.len();
    let start = offset.min(total);
    let end = start.saturating_add(max_bytes).min(total);
    let eof = end >= total;
    let b64 = base64_encode(&buf[start..end]);
    let byte_len = end - start;
    if eof {
        state.exports.remove(eid);
    }
    stdout.send_control(&make_ok_frame(
        req_id,
        "exportCheckpointChunkResult",
        vec![
            ("exportId", JsonValue::String(eid.to_owned())),
            ("offset", JsonValue::Number(start as f64)),
            ("byteLength", JsonValue::Number(byte_len as f64)),
            ("totalBytes", JsonValue::Number(total as f64)),
            ("eof", JsonValue::Bool(eof)),
            ("bytesBase64", JsonValue::String(b64)),
        ],
    ));
}

pub(crate) fn handle_import_checkpoint_begin(
    req_id: Option<&str>,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    if state.imports.len() >= MAX_ACTIVE_IMPORTS {
        stdout.send_control(&make_error_frame(
            req_id,
            "import_limit",
            "maximum concurrent checkpoint imports reached",
        ));
        return;
    }
    let iid = format!("imp-{}", state.next_import_id);
    state.next_import_id += 1;
    state.imports.insert(iid.clone(), Vec::new());
    stdout.send_control(&make_ok_frame(
        req_id,
        "importCheckpointBeginResult",
        vec![("importId", JsonValue::String(iid))],
    ));
}

pub(crate) fn handle_import_checkpoint_chunk(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    let iid = j.get("importId").and_then(JsonValue::as_str).unwrap_or("");
    let b64 = j.get("bytesBase64").and_then(JsonValue::as_str).unwrap_or("");
    let agg_bytes: usize = state.imports.values().map(Vec::len).sum();
    let Some(buf) = state.imports.get_mut(iid) else {
        stdout.send_control(&make_error_frame(req_id, "unknown_import", "unknown importId"));
        return;
    };
    match base64_decode(b64, 16 * 1024 * 1024) {
        Ok(chunk) => {
            if buf.len().saturating_add(chunk.len()) > MAX_IMPORT_BYTES
                || agg_bytes.saturating_add(chunk.len()) > MAX_IMPORT_BYTES
            {
                state.imports.remove(iid);
                stdout.send_control(&make_error_frame(
                    req_id,
                    "import_too_large",
                    "checkpoint import exceeds 128 MiB limit",
                ));
                return;
            }
            buf.extend_from_slice(&chunk);
            stdout.send_control(&make_ok_frame(
                req_id,
                "importCheckpointChunkResult",
                vec![("receivedBytes", JsonValue::Number(buf.len() as f64))],
            ));
        }
        Err(e) => stdout.send_control(&make_error_frame(req_id, "invalid_chunk", &e)),
    }
}

pub(crate) fn handle_import_checkpoint_single(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    let Some(b64) = j
        .get("envelopeBase64")
        .or_else(|| j.get("bytesBase64"))
        .and_then(JsonValue::as_str)
    else {
        stdout.send_control(&make_error_frame(
            req_id,
            "invalid_request",
            "importCheckpoint requires 'envelopeBase64'",
        ));
        return;
    };
    let bytes = match base64_decode(b64, INLINE_CHECKPOINT_THRESHOLD_BYTES + 1024) {
        Ok(b) => b,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "invalid_checkpoint", &e));
            return;
        }
    };
    finalize_checkpoint_import(req_id, "importCheckpointResult", &bytes, j, stdout, state);
}

pub(crate) fn handle_import_checkpoint_finish(
    req_id: Option<&str>,
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    let iid = j.get("importId").and_then(JsonValue::as_str).unwrap_or("");
    let Some(bytes) = state.imports.remove(iid) else {
        stdout.send_control(&make_error_frame(req_id, "unknown_import", "unknown importId"));
        return;
    };
    finalize_checkpoint_import(
        req_id,
        "importCheckpointFinishResult",
        &bytes,
        j,
        stdout,
        state,
    );
}

fn finalize_checkpoint_import(
    req_id: Option<&str>,
    result_type: &str,
    envelope_bytes: &[u8],
    j: &JsonValue,
    stdout: &BoundedStdoutWriter,
    state: &mut WorkerState,
) {
    if state.checkpoints.len() >= state.session.config().max_checkpoints {
        stdout.send_control(&make_error_frame(
            req_id,
            "checkpoint_limit",
            "maximum retained checkpoints reached; call dropCheckpoint first",
        ));
        return;
    }

    // Parse explicit host-authorized `artifactBindings` ONLY (zero ambient `sha256` lookup!).
    let mut blobs: BTreeMap<String, ImportBlobAuthority> = BTreeMap::new();
    if let Some(arr) = j.get("artifactBindings").and_then(JsonValue::as_array) {
        let store_arc = state.session.artifact_store();
        let store_guard = store_arc.lock().unwrap();
        let wa_guard = state.wire_artifacts.lock().unwrap();
        for (idx, item) in arr.iter().enumerate() {
            if let Some(aid) = item.get("artifactId").and_then(JsonValue::as_u64) {
                let Some((_, rec)) = wa_guard.lookup_live(aid, &store_guard) else {
                    stdout.send_control(&make_error_frame(
                        req_id,
                        "unknown_artifact",
                        &format!("artifactBindings[{idx}]: unknown or stale artifactId {aid}"),
                    ));
                    return;
                };
                let extra_taint = match parse_optional_hex_field(item, "minTaintMaskHex") {
                    Ok(v) => v,
                    Err(e) => {
                        stdout.send_control(&make_error_frame(req_id, "invalid_request", &e));
                        return;
                    }
                };
                let min_taint = extra_taint | rec.taint_mask;
                let opt_read = match parse_optional_bool(item, "allowGuestRead", true) {
                    Ok(b) => b,
                    Err(e) => {
                        stdout.send_control(&make_error_frame(req_id, "invalid_request", &e));
                        return;
                    }
                };
                let allow_read = opt_read && rec.guest_readable;
                merge_blob_authority(
                    &mut blobs,
                    rec.internal_sha256.clone(),
                    Arc::clone(&rec.bytes),
                    min_taint,
                    allow_read,
                );
            } else if let Some(b64) = item.get("bytesBase64").and_then(JsonValue::as_str) {
                let raw = match base64_decode(b64, 32 * 1024 * 1024) {
                    Ok(v) => v,
                    Err(e) => {
                        stdout.send_control(&make_error_frame(req_id, "invalid_artifact", &e));
                        return;
                    }
                };
                let sha = sha256_hex(&raw);
                if let Some(expected) = item.get("sha256").and_then(JsonValue::as_str)
                    && expected.to_ascii_lowercase() != sha
                {
                    stdout.send_control(&make_error_frame(
                        req_id,
                        "invalid_artifact",
                        &format!("artifactBindings[{idx}]: sha256 mismatch"),
                    ));
                    return;
                }
                let min_taint = match parse_optional_hex_field(item, "minTaintMaskHex") {
                    Ok(v) => v,
                    Err(e) => {
                        stdout.send_control(&make_error_frame(req_id, "invalid_request", &e));
                        return;
                    }
                };
                // Fail closed by default (`false`) on raw inline bindings unless explicitly allowed!
                let allow_read = match parse_optional_bool(item, "allowGuestRead", false) {
                    Ok(b) => b,
                    Err(e) => {
                        stdout.send_control(&make_error_frame(req_id, "invalid_request", &e));
                        return;
                    }
                };
                merge_blob_authority(
                    &mut blobs,
                    sha,
                    Arc::from(raw.into_boxed_slice()),
                    min_taint,
                    allow_read,
                );
            } else {
                stdout.send_control(&make_error_frame(
                    req_id,
                    "invalid_request",
                    &format!("artifactBindings[{idx}] must provide 'artifactId' or 'bytesBase64'"),
                ));
                return;
            }
        }
    }

    let min_taint_mask = match parse_optional_hex_field(j, "minTaintMaskHex") {
        Ok(v) => v,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "invalid_request", &e));
            return;
        }
    };
    let min_turn_epoch = match j.get("minTurnEpoch") {
        None => 0,
        Some(v) => match v.as_u64() {
            Some(n) => n,
            None => {
                stdout.send_control(&make_error_frame(
                    req_id,
                    "invalid_request",
                    "'minTurnEpoch' must be an unsigned integer",
                ));
                return;
            }
        },
    };
    let activate = match parse_optional_bool(j, "activate", false) {
        Ok(b) => b,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "invalid_request", &e));
            return;
        }
    };

    let ckpt = match Checkpoint::from_ibs0_bytes_with_blobs(
        envelope_bytes,
        state.session.registry(),
        state.session.config(),
        &blobs,
        ImportHostAuthority {
            min_taint_mask,
            min_turn_epoch,
        },
    ) {
        Ok(c) => c,
        Err(e) => {
            stdout.send_control(&make_error_frame(req_id, "import_failed", &e.to_string()));
            return;
        }
    };

    if activate {
        if let Err(e) = state.session.adopt_checkpoint(&ckpt) {
            stdout.send_control(&make_error_frame(
                req_id,
                "import_activate_failed",
                &e.to_string(),
            ));
            return;
        }
        state.reconcile_wire_artifacts();
    }

    let cid = format!("ckpt-{}", state.next_ckpt_id);
    state.next_ckpt_id += 1;
    let te = if activate {
        state.session.turn_epoch()
    } else {
        ckpt.turn_epoch()
    };
    let bsd = if activate {
        state.session.compute_base_state_digest()
    } else {
        ckpt.base_state_digest().to_owned()
    };
    let taint_hex = format!(
        "0x{:x}",
        if activate {
            state.session.taint_mask()
        } else {
            ckpt.taint_mask()
        }
    );
    state.checkpoints.insert(cid.clone(), ckpt);
    stdout.send_control(&make_ok_frame(
        req_id,
        result_type,
        vec![
            ("checkpointId", JsonValue::String(cid)),
            ("activated", JsonValue::Bool(activate)),
            ("turnEpoch", JsonValue::Number(te as f64)),
            ("baseStateDigest", JsonValue::String(bsd)),
            ("taintMaskHex", JsonValue::String(taint_hex)),
        ],
    ));
}

fn parse_optional_hex_field(j: &JsonValue, key: &str) -> Result<u64, String> {
    match j.get(key) {
        None => Ok(0),
        Some(v) => {
            let s = v
                .as_str()
                .ok_or_else(|| format!("'{key}' must be a hex string"))?;
            parse_hex_u64(s)
        }
    }
}

fn merge_blob_authority(
    blobs: &mut BTreeMap<String, ImportBlobAuthority>,
    sha256: String,
    bytes: Arc<[u8]>,
    min_taint_mask: u64,
    allow_guest_read: bool,
) {
    blobs
        .entry(sha256)
        .and_modify(|existing| {
            // Strictly monotonic merge: duplicate bindings can NEVER weaken taint or read restriction!
            existing.min_taint_mask |= min_taint_mask;
            existing.allow_guest_read &= allow_guest_read;
        })
        .or_insert(ImportBlobAuthority {
            bytes,
            min_taint_mask,
            allow_guest_read,
        });
}
