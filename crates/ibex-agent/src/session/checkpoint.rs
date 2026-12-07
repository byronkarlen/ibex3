//! Fast `Arc<RealmTemplate>` [`Checkpoint`], binary `IBXC` v2 durable envelope with exact
//! `HandleTable` topology & per-blob host authority, atomic cross-session-safe `rollback()`,
//! `reset()`, and single-`Vm` `fork()` (`LLP 0016.000 §2.5`, `LLP 0017.000 §2.2`).
//!
//! @ref LLP 0017.000#22-exact-topology-handletable-snapshotrestore-binary-ibxc-v2-envelope--per-blob-host-authority-ibex-seam-sessioncheckpointrs — binary IBXC v2 envelope, exact HandleTable topology, host authority & atomic cross-session rollback

use super::*;
use crate::artifacts::ARTIFACT_HANDLE_TAG;
use crate::sandbox::{ImportBlobAuthority, ImportHostAuthority};
use ibex_seam::handle::{HandleSlotSnapshot, HandleTableSnapshot};

pub const IBXC_ENVELOPE_MAGIC: &[u8; 4] = b"IBXC";
pub const IBXC_ENVELOPE_VERSION: u32 = 2;
const MAX_IBXC_META_BYTES: usize = 4 * 1024 * 1024;
const MAX_IBXC_RAW_IBS0_BYTES: usize = 128 * 1024 * 1024;
/// Maximum safe integer representable losslessly in JSON numbers (`2^52`) to prevent
/// `turn_epoch` saturation (`u64::MAX`) or JSON f64 precision loss on checkpoint import.
const MAX_SAFE_TURN_EPOCH: u64 = 1u64 << 52;

/// Metadata summary for one live artifact handle required to rehydrate an `IBXC` v2 checkpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointArtifactManifestEntry {
    pub handle: OpaqueHandleId,
    pub uid: u64,
    pub sha256: String,
    pub byte_length: usize,
    pub media_type: String,
    pub label: Option<String>,
    pub taint_mask: u64,
    pub guest_readable: bool,
}

/// Fast in-memory checkpoint backed by an immutable `Arc<RealmTemplate>` (~33 µs zero-`mmap`
/// rollback, single-`Vm` fork), plus explicit binary `IBXC` v2 `to_ibs0_bytes()` /
/// `from_ibs0_bytes_with_blobs()` for trusted durable storage (`LLP 0016.000`, `LLP 0017.000`).
#[derive(Clone)]
pub struct Checkpoint {
    pub(crate) template: Arc<RealmTemplate>,
    pub(crate) max_heap_bytes: usize,
    pub(crate) web_core: WebCoreProfile,
    pub(crate) tool_slots: Vec<(String, CapSlot)>,
    pub(crate) artifact_slots: Vec<(String, CapSlot)>,
    pub(crate) workspace: AgentWorkspace,
    pub(crate) artifact_store: ArtifactStore,
    pub(crate) session_binding_names: BTreeSet<String>,
    pub(crate) live_preludes: Vec<LivePreludeModuleMeta>,
    pub(crate) global_env_names: Arc<BTreeSet<String>>,
    pub(crate) taint_mask: u64,
    pub(crate) turn_epoch: u64,
    pub(crate) driver_now_ms: i64,
    pub(crate) driver_initial_ms: i64,
    pub(crate) driver_next_timer_id: u32,
    pub(crate) rng_state: u64,
    pub(crate) base_state_digest: String,
    pub(crate) base_state_chain: String,
    pub(crate) is_stateful: bool,
    pub(crate) imported: bool,
}

impl Checkpoint {
    /// Approximate heap bytes captured inside the underlying `RealmTemplate`.
    pub fn template_min_heap_bytes(&self) -> usize {
        self.template.min_heap_bytes()
    }

    pub fn taint_mask(&self) -> u64 {
        self.taint_mask
    }

    pub fn turn_epoch(&self) -> u64 {
        self.turn_epoch
    }

    pub fn base_state_digest(&self) -> &str {
        &self.base_state_digest
    }

    pub fn session_binding_names(&self) -> &BTreeSet<String> {
        &self.session_binding_names
    }

    /// Return the manifest of live artifact handles referenced by this checkpoint (no raw bytes).
    pub fn artifact_manifest(&self) -> Vec<CheckpointArtifactManifestEntry> {
        self.artifact_store
            .iter_live()
            .map(|(handle, rec)| CheckpointArtifactManifestEntry {
                handle,
                uid: rec.uid,
                sha256: rec.internal_sha256.clone(),
                byte_length: rec.bytes.len(),
                media_type: rec.media_type.clone(),
                label: rec.label.clone(),
                taint_mask: rec.taint_mask,
                guest_readable: rec.guest_readable,
            })
            .collect()
    }

    /// Serialize this checkpoint to a binary `IBXC` v2 durable envelope:
    /// `[4B b"IBXC" | 4B u32 LE version=2 | 4B u32 LE meta_len | meta_json_utf8 | raw_ibs0_bytes]`.
    ///
    /// Eliminates the 4 MiB JSON parser cap and base64 bloat, and persists exact `HandleTable`
    /// slot topology (both live metadata AND vacant-slot generation fences) with ZERO raw artifact
    /// bytes embedded.
    pub fn to_ibs0_bytes(&self) -> Result<Vec<u8>, AgentError> {
        let mut dummy_bindings = Vec::with_capacity(self.tool_slots.len() + self.artifact_slots.len());
        for (_, slot) in self.tool_slots.iter().chain(self.artifact_slots.iter()) {
            dummy_bindings.push((
                *slot,
                Box::new(|_vm: &mut Vm, _slot: CapSlot, _args: &[Value]| Ok(Value::UNDEFINED))
                    as ibex_vm::CapCallback,
            ));
        }
        let cfg = VmConfig {
            max_heap_bytes: self.max_heap_bytes,
            external_natives: agent_external_natives(&self.web_core),
            ..VmConfig::default()
        };
        let (mut vm, _) = Vm::from_template_with_caps(&self.template, cfg, dummy_bindings)?;
        let prelude_slots: Vec<CapSlot> = self
            .tool_slots
            .iter()
            .chain(self.artifact_slots.iter())
            .map(|(_, s)| *s)
            .collect();
        let ibs0 = save_snapshot_with_prelude_caps(&mut vm, &prelude_slots)
            .map_err(|e| AgentError::Snapshot(format!("IBS0 save failed: {e}")))?;

        let art_snap = self.artifact_store.snapshot_topology();
        let art_slots_json: Vec<JsonValue> = art_snap
            .entries
            .into_iter()
            .map(|entry| {
                let mut obj = BTreeMap::new();
                obj.insert("slot".into(), JsonValue::Number(entry.slot_idx as f64));
                obj.insert("gen".into(), JsonValue::Number(entry.generation as f64));
                obj.insert("tag".into(), JsonValue::Number(entry.tag as f64));
                obj.insert(
                    "epoch".into(),
                    JsonValue::Number(entry.partition_epoch as f64),
                );
                if let Some(rec) = entry.value {
                    obj.insert("live".into(), JsonValue::Bool(true));
                    obj.insert("sha256".into(), JsonValue::String(rec.internal_sha256));
                    obj.insert("byteLength".into(), JsonValue::Number(rec.bytes.len() as f64));
                    obj.insert("mediaType".into(), JsonValue::String(rec.media_type));
                    if let Some(lbl) = rec.label {
                        obj.insert("label".into(), JsonValue::String(lbl));
                    }
                    obj.insert(
                        "taintMaskHex".into(),
                        JsonValue::String(format!("0x{:x}", rec.taint_mask)),
                    );
                    obj.insert("guestReadable".into(), JsonValue::Bool(rec.guest_readable));
                } else {
                    obj.insert("live".into(), JsonValue::Bool(false));
                }
                JsonValue::Object(obj)
            })
            .collect();

        let mut env = BTreeMap::new();
        env.insert(
            "envelopeVersion".into(),
            JsonValue::Number(IBXC_ENVELOPE_VERSION as f64),
        );
        env.insert("abiTag".into(), JsonValue::String(AGENT_COMPILER_ABI_TAG.into()));
        env.insert("maxHeapBytes".into(), JsonValue::Number(self.max_heap_bytes as f64));
        env.insert(
            "webCore".into(),
            JsonValue::String(self.web_core.fingerprint()),
        );
        env.insert(
            "taintMaskHex".into(),
            JsonValue::String(format!("0x{:x}", self.taint_mask)),
        );
        env.insert("turnEpoch".into(), JsonValue::Number(self.turn_epoch as f64));
        env.insert(
            "driverNowMs".into(),
            JsonValue::Number(self.driver_now_ms as f64),
        );
        env.insert(
            "driverInitialMs".into(),
            JsonValue::Number(self.driver_initial_ms as f64),
        );
        env.insert(
            "driverNextTimerId".into(),
            JsonValue::Number(self.driver_next_timer_id as f64),
        );
        env.insert(
            "rngStateHex".into(),
            JsonValue::String(format!("{:016x}", self.rng_state)),
        );
        env.insert("isStateful".into(), JsonValue::Bool(self.is_stateful));
        env.insert(
            "baseStateDigest".into(),
            JsonValue::String(self.base_state_digest.clone()),
        );
        env.insert(
            "baseStateChain".into(),
            JsonValue::String(self.base_state_chain.clone()),
        );
        env.insert(
            "bindingNames".into(),
            JsonValue::Array(
                self.session_binding_names
                    .iter()
                    .cloned()
                    .map(JsonValue::String)
                    .collect(),
            ),
        );
        env.insert(
            "toolSlots".into(),
            JsonValue::Array(
                self.tool_slots
                    .iter()
                    .map(|(n, s)| {
                        JsonValue::object([
                            ("name", JsonValue::String(n.clone())),
                            ("index", JsonValue::Number(s.slot as f64)),
                            ("gen", JsonValue::Number(s.generation as f64)),
                        ])
                    })
                    .collect(),
            ),
        );
        env.insert(
            "artifactSlots".into(),
            JsonValue::Array(
                self.artifact_slots
                    .iter()
                    .map(|(n, s)| {
                        JsonValue::object([
                            ("name", JsonValue::String(n.clone())),
                            ("index", JsonValue::Number(s.slot as f64)),
                            ("gen", JsonValue::Number(s.generation as f64)),
                        ])
                    })
                    .collect(),
            ),
        );
        env.insert(
            "artifactPartitionEpoch".into(),
            JsonValue::Number(art_snap.partition_epoch as f64),
        );
        env.insert("artifactSlotsState".into(), JsonValue::Array(art_slots_json));
        if let Some(ref fl) = art_snap.free_list {
            env.insert(
                "artifactFreeList".into(),
                JsonValue::Array(fl.iter().map(|&idx| JsonValue::Number(idx as f64)).collect()),
            );
        }
        let ws_map: BTreeMap<String, JsonValue> = self
            .workspace
            .to_source_map()
            .into_iter()
            .map(|(k, v)| (k, JsonValue::String(v)))
            .collect();
        env.insert("workspace".into(), JsonValue::Object(ws_map));

        let meta_bytes = JsonValue::Object(env).to_json_string().into_bytes();
        if meta_bytes.len() > MAX_IBXC_META_BYTES {
            return Err(AgentError::Snapshot(format!(
                "checkpoint metadata ({} bytes) exceeds limit ({MAX_IBXC_META_BYTES})",
                meta_bytes.len()
            )));
        }
        let mut framed = Vec::with_capacity(12 + meta_bytes.len() + ibs0.len());
        framed.extend_from_slice(IBXC_ENVELOPE_MAGIC);
        framed.extend_from_slice(&IBXC_ENVELOPE_VERSION.to_le_bytes());
        framed.extend_from_slice(&(meta_bytes.len() as u32).to_le_bytes());
        framed.extend_from_slice(&meta_bytes);
        framed.extend_from_slice(&ibs0);
        Ok(framed)
    }

    /// Restore a binary `IBXC` v2 envelope with no external artifact blobs (fails closed if the
    /// checkpoint contains any live `ArtifactRef` handles).
    pub fn from_ibs0_bytes(
        bytes: &[u8],
        registry: &ToolRegistry,
        config: &AgentSandboxConfig,
    ) -> Result<Self, AgentError> {
        Self::from_ibs0_bytes_with_blobs(
            bytes,
            registry,
            config,
            &BTreeMap::new(),
            ImportHostAuthority::default(),
        )
    }

    /// Restore a binary `IBXC` v2 durable envelope with explicit host-authorized artifact blobs
    /// (`blobs` keyed by lowercase hex `sha256`) and session-level authority floors (`host_floor`).
    ///
    /// Host authority dominates envelope claims:
    /// - `taint_mask = env_taint | blob.min_taint_mask`
    /// - `guest_readable = env_readable && blob.allow_guest_read`
    /// - `session_taint = env_session_taint | host_floor.min_taint_mask`
    /// - `turn_epoch = env_turn_epoch.max(host_floor.min_turn_epoch)`
    pub fn from_ibs0_bytes_with_blobs(
        bytes: &[u8],
        registry: &ToolRegistry,
        config: &AgentSandboxConfig,
        blobs: &BTreeMap<String, ImportBlobAuthority>,
        host_floor: ImportHostAuthority,
    ) -> Result<Self, AgentError> {
        if bytes.len() < 12 || &bytes[0..4] != IBXC_ENVELOPE_MAGIC {
            return Err(AgentError::Snapshot(
                "invalid checkpoint envelope: expected binary IBXC v2 magic header".into(),
            ));
        }
        let ver = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
        if ver != IBXC_ENVELOPE_VERSION {
            return Err(AgentError::Snapshot(format!(
                "unsupported checkpoint envelope version {ver} (expected {IBXC_ENVELOPE_VERSION})"
            )));
        }
        let meta_len = u32::from_le_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize;
        if meta_len == 0 || meta_len > MAX_IBXC_META_BYTES {
            return Err(AgentError::Snapshot(format!(
                "invalid checkpoint metadata length {meta_len}"
            )));
        }
        let ibs0_offset = 12usize
            .checked_add(meta_len)
            .ok_or_else(|| AgentError::Snapshot("checkpoint header overflow".into()))?;
        if ibs0_offset >= bytes.len() {
            return Err(AgentError::Snapshot(
                "truncated checkpoint envelope (missing raw IBS0 payload)".into(),
            ));
        }
        let meta_str = std::str::from_utf8(&bytes[12..ibs0_offset])
            .map_err(|_| AgentError::Snapshot("checkpoint metadata is not valid UTF-8".into()))?;
        let ibs0 = &bytes[ibs0_offset..];
        if ibs0.len() > MAX_IBXC_RAW_IBS0_BYTES {
            return Err(AgentError::Snapshot(format!(
                "checkpoint IBS0 payload ({} bytes) exceeds limit ({MAX_IBXC_RAW_IBS0_BYTES})",
                ibs0.len()
            )));
        }
        let j = JsonValue::parse_with_max_bytes(meta_str, MAX_IBXC_META_BYTES)
            .map_err(AgentError::Snapshot)?;

        let abi = j
            .get("abiTag")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| AgentError::Snapshot("checkpoint missing mandatory abiTag".into()))?;
        if abi != AGENT_COMPILER_ABI_TAG {
            return Err(AgentError::Snapshot(format!(
                "checkpoint abiTag mismatch: '{abi}' (expected '{AGENT_COMPILER_ABI_TAG}')"
            )));
        }
        let wc = j
            .get("webCore")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| AgentError::Snapshot("checkpoint missing mandatory webCore".into()))?;
        if wc != config.web_core.fingerprint() {
            return Err(AgentError::Snapshot(format!(
                "checkpoint webCore profile mismatch: '{wc}' (expected '{}')",
                config.web_core.fingerprint()
            )));
        }
        let max_heap_bytes = j
            .get("maxHeapBytes")
            .and_then(JsonValue::as_u64)
            .unwrap_or(config.max_heap_bytes as u64) as usize;
        if max_heap_bytes == 0 || max_heap_bytes > config.max_heap_bytes {
            return Err(AgentError::Snapshot(format!(
                "checkpoint maxHeapBytes ({max_heap_bytes}) exceeds configured limit ({})",
                config.max_heap_bytes
            )));
        }
        let parse_slots = |key: &str, max_count: usize| -> Result<Vec<(String, CapSlot)>, AgentError> {
            let arr = j
                .get(key)
                .and_then(JsonValue::as_array)
                .ok_or_else(|| AgentError::Snapshot(format!("missing {key}")))?;
            if arr.len() > max_count {
                return Err(AgentError::Snapshot(format!(
                    "{key} exceeds maximum slot count ({} > {max_count})",
                    arr.len()
                )));
            }
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                let name = item
                    .get("name")
                    .and_then(JsonValue::as_str)
                    .ok_or_else(|| AgentError::Snapshot("slot missing name".into()))?
                    .to_owned();
                let index_u64 = item
                    .get("index")
                    .and_then(JsonValue::as_u64)
                    .ok_or_else(|| AgentError::Snapshot("slot missing index".into()))?;
                let index = u32::try_from(index_u64).map_err(|_| {
                    AgentError::Snapshot(format!("slot index {index_u64} out of u32 range"))
                })?;
                let gen_u64 = item
                    .get("gen")
                    .and_then(JsonValue::as_u64)
                    .ok_or_else(|| AgentError::Snapshot("slot missing gen".into()))?;
                let generation = u32::try_from(gen_u64).map_err(|_| {
                    AgentError::Snapshot(format!("slot gen {gen_u64} out of u32 range"))
                })?;
                if generation == 0 {
                    return Err(AgentError::Snapshot("slot gen must be non-zero".into()));
                }
                out.push((
                    name,
                    CapSlot {
                        slot: index,
                        generation,
                    },
                ));
            }
            Ok(out)
        };
        let tool_slots = parse_slots("toolSlots", 4096)?;
        let artifact_slots = parse_slots("artifactSlots", crate::artifacts::ARTIFACT_CAP_NAMES.len())?;
        let mut seen_art_names = std::collections::HashSet::with_capacity(artifact_slots.len());
        for (name, _) in &artifact_slots {
            if !crate::artifacts::ARTIFACT_CAP_NAMES.contains(&name.as_str()) {
                return Err(AgentError::Snapshot(format!(
                    "unknown artifact cap slot name '{name}'"
                )));
            }
            if !seen_art_names.insert(name.as_str()) {
                return Err(AgentError::Snapshot(format!(
                    "duplicate artifact cap slot name '{name}'"
                )));
            }
        }
        let mut seen_slot_indices =
            std::collections::HashSet::with_capacity(tool_slots.len() + artifact_slots.len());
        for (_, slot) in tool_slots.iter().chain(artifact_slots.iter()) {
            if !seen_slot_indices.insert(slot.slot) {
                return Err(AgentError::Snapshot(format!(
                    "duplicate capability slot index {} across toolSlots/artifactSlots",
                    slot.slot
                )));
            }
        }

        // Reconstruct exact HandleTable topology (preserving BOTH live handles AND vacant-slot
        // generation fences) and apply host-dominant per-blob authority (`LLP 0017.000 §2.2`).
        let art_epoch_raw_u64 = j
            .get("artifactPartitionEpoch")
            .and_then(JsonValue::as_u64)
            .ok_or_else(|| {
                AgentError::Snapshot("checkpoint missing artifactPartitionEpoch".into())
            })?;
        let art_epoch_raw = u32::try_from(art_epoch_raw_u64).map_err(|_| {
            AgentError::Snapshot("checkpoint artifactPartitionEpoch out of u32 range".into())
        })?;
        if art_epoch_raw == 0 {
            return Err(AgentError::Snapshot(
                "checkpoint artifactPartitionEpoch must be >= 1".into(),
            ));
        }
        let art_slots_arr = j
            .get("artifactSlotsState")
            .and_then(JsonValue::as_array)
            .ok_or_else(|| AgentError::Snapshot("missing artifactSlotsState".into()))?;
        let default_store = ArtifactStore::default();
        let mut snap_entries: Vec<HandleSlotSnapshot<ArtifactHandleRecord>> =
            Vec::with_capacity(art_slots_arr.len());
        let mut live_count = 0usize;
        let mut live_total_bytes = 0usize;
        let mut verified_shas: HashSet<String> = HashSet::new();
        for item in art_slots_arr {
            let slot_idx_u64 = item
                .get("slot")
                .and_then(JsonValue::as_u64)
                .ok_or_else(|| AgentError::Snapshot("artifact slot missing slot".into()))?;
            let slot_idx = u32::try_from(slot_idx_u64)
                .map_err(|_| AgentError::Snapshot("artifact slot index out of u32 range".into()))?;
            let gen_u64 = item
                .get("gen")
                .and_then(JsonValue::as_u64)
                .ok_or_else(|| AgentError::Snapshot("artifact slot missing gen".into()))?;
            let generation = u32::try_from(gen_u64)
                .map_err(|_| AgentError::Snapshot("artifact slot gen out of u32 range".into()))?;
            let tag_u64 = item
                .get("tag")
                .and_then(JsonValue::as_u64)
                .unwrap_or(ARTIFACT_HANDLE_TAG as u64);
            let tag = u16::try_from(tag_u64)
                .map_err(|_| AgentError::Snapshot("artifact slot tag out of u16 range".into()))?;
            let ep_u64 = item
                .get("epoch")
                .and_then(JsonValue::as_u64)
                .unwrap_or(art_epoch_raw as u64);
            let partition_epoch = u32::try_from(ep_u64)
                .map_err(|_| AgentError::Snapshot("artifact slot epoch out of u32 range".into()))?;
            let is_live = item
                .get("live")
                .and_then(JsonValue::as_bool)
                .unwrap_or(false);
            let value = if is_live {
                if tag != ARTIFACT_HANDLE_TAG {
                    return Err(AgentError::Snapshot(format!(
                        "live artifact slot {slot_idx} has invalid tag {tag} (expected {ARTIFACT_HANDLE_TAG})"
                    )));
                }
                live_count += 1;
                if live_count > default_store.max_artifacts {
                    return Err(AgentError::Snapshot(format!(
                        "checkpoint live artifact count ({live_count}) exceeds max_artifacts ({})",
                        default_store.max_artifacts
                    )));
                }
                let sha256 = item
                    .get("sha256")
                    .and_then(JsonValue::as_str)
                    .ok_or_else(|| AgentError::Snapshot("live artifact slot missing sha256".into()))?
                    .to_ascii_lowercase();
                let expected_len = item
                    .get("byteLength")
                    .and_then(JsonValue::as_u64)
                    .ok_or_else(|| {
                        AgentError::Snapshot("live artifact slot missing byteLength".into())
                    })? as usize;
                let media_type = item
                    .get("mediaType")
                    .and_then(JsonValue::as_str)
                    .unwrap_or("application/octet-stream")
                    .to_owned();
                let label = item
                    .get("label")
                    .and_then(JsonValue::as_str)
                    .map(ToOwned::to_owned);
                let env_taint = crate::replay::parse_hex_u64(
                    item.get("taintMaskHex")
                        .and_then(JsonValue::as_str)
                        .unwrap_or("0x0"),
                )
                .map_err(AgentError::Snapshot)?;
                let env_readable = item
                    .get("guestReadable")
                    .and_then(JsonValue::as_bool)
                    .unwrap_or(false);
                let auth = blobs.get(&sha256).ok_or_else(|| {
                    AgentError::Snapshot(format!(
                        "missing host-authorized artifact blob for checkpoint handle (sha256={sha256})"
                    ))
                })?;
                if auth.bytes.len() != expected_len {
                    return Err(AgentError::Snapshot(format!(
                        "artifact blob byteLength mismatch for sha256={sha256}: expected {expected_len}, got {}",
                        auth.bytes.len()
                    )));
                }
                live_total_bytes = live_total_bytes.saturating_add(auth.bytes.len());
                if live_total_bytes > default_store.max_total_bytes {
                    return Err(AgentError::Snapshot(format!(
                        "checkpoint aggregate artifact bytes ({live_total_bytes}) exceeds max_total_bytes ({})",
                        default_store.max_total_bytes
                    )));
                }
                // Verify each distinct authorized blob's SHA-256 at most once!
                if !verified_shas.contains(&sha256) {
                    let actual_sha = sha256_hex(&auth.bytes);
                    if actual_sha != sha256 {
                        return Err(AgentError::Snapshot(format!(
                            "artifact blob sha256 mismatch: expected {sha256}, computed {actual_sha}"
                        )));
                    }
                    verified_shas.insert(sha256.clone());
                }
                // Host authority dominates envelope claims!
                let final_taint = env_taint | auth.min_taint_mask;
                let final_readable = env_readable && auth.allow_guest_read;
                let mut rec = ArtifactHandleRecord::new(
                    Arc::clone(&auth.bytes),
                    media_type,
                    label,
                    final_taint,
                    final_readable,
                );
                rec.internal_sha256 = sha256;
                Some(rec)
            } else {
                None
            };
            snap_entries.push(HandleSlotSnapshot {
                slot_idx,
                generation,
                tag,
                partition_epoch,
                value,
            });
        }

        let free_list = if let Some(fl_arr) = j.get("artifactFreeList") {
            let arr = fl_arr
                .as_array()
                .ok_or_else(|| AgentError::Snapshot("artifactFreeList must be an array".into()))?;
            let mut fl = Vec::with_capacity(arr.len());
            for item in arr {
                let raw = item
                    .as_u64()
                    .ok_or_else(|| AgentError::Snapshot("artifactFreeList entry must be u32".into()))?;
                let idx = u32::try_from(raw)
                    .map_err(|_| AgentError::Snapshot("artifactFreeList entry out of u32 range".into()))?;
                fl.push(idx);
            }
            Some(fl)
        } else {
            None
        };

        // If zero live AND zero vacant entries existed, advance partition_epoch so no stale
        // persisted handle from epoch 1 can ever alias future uploads!
        let restored_epoch = if live_count == 0 && snap_entries.is_empty() {
            art_epoch_raw.saturating_add(1).max(2)
        } else {
            art_epoch_raw.max(1)
        };
        let artifact_store = ArtifactStore::from_snapshot_topology(
            HandleTableSnapshot {
                partition_epoch: restored_epoch,
                entries: snap_entries,
                free_list,
            },
            default_store.max_artifacts,
            default_store.max_total_bytes,
            default_store.max_read_bytes,
            default_store.max_scan_bytes,
        )
        .map_err(AgentError::Snapshot)?;

        let mut workspace = AgentWorkspace::default();
        if let Some(ws) = j.get("workspace").and_then(JsonValue::as_object) {
            for (k, v) in ws {
                if let Some(src) = v.as_str() {
                    workspace.put_module(k, src).map_err(AgentError::Snapshot)?;
                }
            }
        }
        let mut session_binding_names = BTreeSet::new();
        if let Some(arr) = j.get("bindingNames").and_then(JsonValue::as_array) {
            for v in arr {
                if let Some(name) = v.as_str() {
                    session_binding_names.insert(name.to_owned());
                }
            }
        }
        let env_taint = crate::replay::parse_hex_u64(
            j.get("taintMaskHex")
                .and_then(JsonValue::as_str)
                .unwrap_or("0x0"),
        )
        .map_err(AgentError::Snapshot)?;
        let taint_mask = env_taint | host_floor.min_taint_mask;
        let env_turn_epoch = j.get("turnEpoch").and_then(JsonValue::as_u64).unwrap_or(0);
        if env_turn_epoch > MAX_SAFE_TURN_EPOCH || host_floor.min_turn_epoch > MAX_SAFE_TURN_EPOCH {
            return Err(AgentError::Snapshot(format!(
                "checkpoint turnEpoch exceeds safe bound ({MAX_SAFE_TURN_EPOCH})"
            )));
        }
        let turn_epoch = env_turn_epoch.max(host_floor.min_turn_epoch);
        let rng_state = j
            .get("rngStateHex")
            .and_then(JsonValue::as_str)
            .and_then(|h| u64::from_str_radix(h, 16).ok())
            .unwrap_or(config.seed);

        let dummy_state = Arc::new(Mutex::new(ToolRuntimeState::new(Arc::new(
            TaskBudget::default(),
        ))));
        let mut dummy_bindings = registry
            .rebind_callbacks(&tool_slots, Arc::clone(&dummy_state))
            .map_err(AgentError::Snapshot)?;
        for (_, slot) in &artifact_slots {
            dummy_bindings.push((
                *slot,
                Box::new(|_vm: &mut Vm, _slot: CapSlot, _args: &[Value]| Ok(Value::UNDEFINED)),
            ));
        }

        let cfg = VmConfig {
            max_heap_bytes,
            hardened_va_cage: config.hardened_va_cage,
            external_natives: agent_external_natives(&config.web_core),
            ..VmConfig::default()
        };
        let mut vm = restore_snapshot_with_caps(ibs0, cfg, dummy_bindings)
            .map_err(|e| AgentError::Snapshot(format!("IBS0 restore failed: {e}")))?;
        // Verify authentic artifact brand sentinel NOW before accepting the imported envelope!
        let _ = recover_artifact_brand(&mut vm).map_err(AgentError::Snapshot)?;
        let all_slots: Vec<CapSlot> = tool_slots
            .iter()
            .chain(artifact_slots.iter())
            .map(|(_, s)| *s)
            .collect();
        let template = Arc::new(
            vm.capture_realm_template_with_prelude_caps(Value::UNDEFINED, &all_slots)
                .map_err(|e| AgentError::Snapshot(format!("template capture after restore: {e}")))?,
        );
        let live_preludes = introspect_live_preludes(&vm);
        let global_env_names = Arc::new(enumerate_global_chain(&vm));
        Ok(Self {
            template,
            max_heap_bytes,
            web_core: config.web_core.clone(),
            tool_slots,
            artifact_slots,
            workspace,
            artifact_store,
            session_binding_names,
            live_preludes,
            global_env_names,
            taint_mask,
            turn_epoch,
            driver_now_ms: j
                .get("driverNowMs")
                .and_then(JsonValue::as_i64)
                .unwrap_or(config.initial_now_ms),
            driver_initial_ms: j
                .get("driverInitialMs")
                .and_then(JsonValue::as_i64)
                .unwrap_or(config.initial_now_ms),
            driver_next_timer_id: j
                .get("driverNextTimerId")
                .and_then(JsonValue::as_u64)
                .unwrap_or(1) as u32,
            rng_state,
            base_state_digest: j
                .get("baseStateDigest")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .to_owned(),
            base_state_chain: j
                .get("baseStateChain")
                .and_then(JsonValue::as_str)
                .unwrap_or("genesis")
                .to_owned(),
            is_stateful: j
                .get("isStateful")
                .and_then(JsonValue::as_bool)
                .unwrap_or(true),
            imported: true,
        })
    }
}

impl AgentSession {
    /// Reset a stateless session's VM back to its clean base `RealmTemplate` (~33 µs, zero `mmap`).
    pub(crate) fn reset_stateless_for_fresh_turn(&mut self) -> Result<(), AgentError> {
        let tool_slots = self.base_tool_slots.clone();
        let art_slots = self.base_artifact_slots.clone();
        let tmpl = Arc::clone(&self.base_template);
        let brand = self.restore_vm_from_template(&tmpl, &tool_slots, &art_slots, true)?;
        self.tool_slots = tool_slots;
        self.artifact_slots = art_slots;
        self.adopted_checkpoint = false;
        self.base_state_chain = "genesis".to_owned();
        self.driver.clear_timers(&mut self.vm);
        self.driver
            .restore_state(self.config.initial_now_ms, self.config.initial_now_ms, 1);
        let seed = if self.config.seed == 0 {
            DEFAULT_SEED_NONZERO
        } else {
            self.config.seed
        };
        self.rng_state.store(seed, Ordering::Relaxed);
        self.session_binding_names.clear();
        self.artifact_store.lock().unwrap().clear();
        self.artifact_brand = brand;
        self.live_preludes = introspect_live_preludes(&self.vm);
        self.global_env_names = Arc::new(enumerate_global_chain(&self.vm));
        {
            let mut st = self.tool_state.lock().unwrap();
            st.artifact_brand = Some(brand);
            st.taint_mask = 0;
            st.clear_slab_cache();
            // Reset per-turn TaskBudget so isolated `AgentSandbox::eval` turns never leak quota.
            st.task_budget = Arc::new(TaskBudget::default());
        }
        Ok(())
    }

    /// Reset this session back to its clean initial boot state (preserving monotonic `TaskBudget`
    /// and monotonic `run_generation`/`turn_epoch`, clearing session bindings, artifacts, and heap state).
    pub fn reset(&mut self) -> Result<(), AgentError> {
        let tool_slots = self.base_tool_slots.clone();
        let art_slots = self.base_artifact_slots.clone();
        let tmpl = Arc::clone(&self.base_template);
        let brand = self.restore_vm_from_template(&tmpl, &tool_slots, &art_slots, true)?;
        self.tool_slots = tool_slots;
        self.artifact_slots = art_slots;
        self.adopted_checkpoint = false;
        self.base_state_chain = "genesis".to_owned();
        self.driver.clear_timers(&mut self.vm);
        self.driver
            .restore_state(self.config.initial_now_ms, self.config.initial_now_ms, 1);
        let seed = if self.config.seed == 0 {
            DEFAULT_SEED_NONZERO
        } else {
            self.config.seed
        };
        self.rng_state.store(seed, Ordering::Relaxed);
        self.session_binding_names.clear();
        self.artifact_store.lock().unwrap().clear();
        self.artifact_brand = brand;
        self.live_preludes = introspect_live_preludes(&self.vm);
        self.global_env_names = Arc::new(enumerate_global_chain(&self.vm));
        {
            let mut st = self.tool_state.lock().unwrap();
            st.artifact_brand = Some(brand);
            st.run_generation = st.run_generation.saturating_add(1);
            st.turn_epoch = st.turn_epoch.saturating_add(1);
            st.clear_slab_cache();
        }
        Ok(())
    }

    /// Fast worker-reuse reset for an independent `AgentPool` speculative branch (sets exact
    /// branch checkpoint taint/budget/identity rather than latching prior unrelated branch taint!).
    pub(crate) fn rebind_for_pool_branch(
        &mut self,
        ckpt: &Checkpoint,
        session_id: String,
        fuel_budget: u64,
        task_budget: Arc<TaskBudget>,
    ) -> Result<(), AgentError> {
        let brand = self.restore_vm_from_template(
            &ckpt.template,
            &ckpt.tool_slots,
            &ckpt.artifact_slots,
            !ckpt.imported,
        )?;
        self.tool_slots = ckpt.tool_slots.clone();
        self.artifact_slots = ckpt.artifact_slots.clone();
        self.artifact_brand = brand;
        self.driver.clear_timers(&mut self.vm);
        self.driver.restore_state(
            ckpt.driver_now_ms,
            ckpt.driver_initial_ms,
            ckpt.driver_next_timer_id,
        );
        self.rng_state.store(ckpt.rng_state.max(1), Ordering::Relaxed);
        self.workspace = ckpt.workspace.clone();
        *self.artifact_store.lock().unwrap() = ckpt.artifact_store.clone();
        self.session_binding_names = ckpt.session_binding_names.clone();
        self.base_state_chain = ckpt.base_state_chain.clone();
        self.config.session_id = session_id.clone();
        self.config.fuel_budget = fuel_budget;
        // @ref LLP 0007.013#22-zero-re-introspection-agentsessionrollback-cratesibex-agentsrcsessioncheckpointrs — reuse cached prelude & global-env snapshots
        self.live_preludes = ckpt.live_preludes.clone();
        self.global_env_names = Arc::clone(&ckpt.global_env_names);
        {
            let mut st = self.tool_state.lock().unwrap();
            st.artifact_brand = Some(brand);
            st.session_id = session_id;
            st.task_budget = task_budget;
            st.taint_mask = ckpt.taint_mask;
            st.run_generation = st.run_generation.saturating_add(1);
            st.turn_epoch = st.turn_epoch.max(ckpt.turn_epoch).saturating_add(1);
            st.clear_slab_cache();
        }
        Ok(())
    }

    /// Atomically restore `self.vm` from `tmpl` using `tool_slots` and `artifact_slots`
    /// (binding strictly to the checkpoint's own slots — NEVER `self.tool_slots`!).
    ///
    /// If restoration fails (e.g., missing tool in registry or corrupt template), `self` is NOT
    /// mutated on cross-session restores (`LLP 0017.000 §2.2`).
    fn restore_vm_from_template(
        &mut self,
        tmpl: &Arc<RealmTemplate>,
        tool_slots: &[(String, CapSlot)],
        artifact_slots: &[(String, CapSlot)],
        allow_inplace: bool,
    ) -> Result<OpaqueHandleBrand, AgentError> {
        let bindings = self.build_cap_bindings_for(tool_slots, artifact_slots)?;
        let same_slot_layout =
            self.tool_slots == tool_slots && self.artifact_slots == artifact_slots;
        let can_reuse_inplace = allow_inplace && same_slot_layout && !self.vm.heap.is_corrupt();
        if can_reuse_inplace && self.vm.reset_from_template_with_caps(tmpl, bindings).is_ok() {
            return recover_artifact_brand(&mut self.vm).map_err(AgentError::Snapshot);
        }
        // Build a fresh VM shell first so any failure leaves `self.vm` completely untouched!
        let fresh_bindings = self.build_cap_bindings_for(tool_slots, artifact_slots)?;
        let cfg = VmConfig {
            max_heap_bytes: self.config.max_heap_bytes,
            hardened_va_cage: self.config.hardened_va_cage,
            fuel_budget: u64::MAX,
            host_env: build_host_env(
                &self.driver,
                &self.config,
                Arc::clone(&self.rng_state),
                None,
                None,
                self.custom_rng.clone(),
            ),
            external_natives: agent_external_natives(&self.config.web_core),
            ..VmConfig::default()
        };
        let (mut fresh_vm, _) = Vm::from_template_with_caps(tmpl, cfg, fresh_bindings)?;
        let brand = recover_artifact_brand(&mut fresh_vm).map_err(AgentError::Snapshot)?;
        self.vm = fresh_vm;
        Ok(brand)
    }

    fn build_cap_bindings_for(
        &self,
        tool_slots: &[(String, CapSlot)],
        artifact_slots: &[(String, CapSlot)],
    ) -> Result<Vec<(CapSlot, ibex_vm::CapCallback)>, AgentError> {
        let mut bindings = self
            .registry
            .rebind_callbacks(tool_slots, Arc::clone(&self.tool_state))
            .map_err(AgentError::Snapshot)?;
        bindings.extend(rebind_artifact_callbacks(
            artifact_slots,
            self.artifact_brand,
            Arc::clone(&self.artifact_store),
            Arc::clone(&self.tool_state),
        ));
        Ok(bindings)
    }

    /// Capture a fast quiescent `Arc<RealmTemplate>` [`Checkpoint`] (~100 µs on boot heaps).
    pub fn checkpoint(&mut self) -> Result<Checkpoint, AgentError> {
        if self.vm.heap.is_corrupt() {
            return Err(AgentError::NotQuiescent("VM heap is corrupt".into()));
        }
        if !self.vm.roots.microtasks.is_empty() {
            return Err(AgentError::NotQuiescent(
                "VM has pending microtasks; drain or finish turn before checkpoint".into(),
            ));
        }
        if self.driver.has_pending_timers() {
            return Err(AgentError::NotQuiescent(
                "TurnDriver has active timers; clear or complete timers before checkpoint".into(),
            ));
        }
        if !self.vm.abort_hooks.is_empty() {
            return Err(AgentError::NotQuiescent(
                "VM has active abort hooks / open native resources (e.g. unclosed CompressionStream)"
                    .into(),
            ));
        }
        if !self.tool_state.lock().unwrap().queued_async_calls.is_empty() {
            return Err(AgentError::NotQuiescent(
                "session has pending async tool calls".into(),
            ));
        }

        let all_slots: Vec<CapSlot> = self
            .tool_slots
            .iter()
            .chain(self.artifact_slots.iter())
            .map(|(_, s)| *s)
            .collect();
        let template = Arc::new(
            self.vm
                .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &all_slots)
                .map_err(|e| AgentError::Snapshot(format!("checkpoint capture failed: {e}")))?,
        );
        let (now_ms, initial_ms, next_tid) = self.driver.state_snapshot();
        let (taint, turn_epoch) = {
            let st = self.tool_state.lock().unwrap();
            (st.taint_mask, st.turn_epoch)
        };
        let arts = self.artifact_store.lock().unwrap().clone();
        Ok(Checkpoint {
            template,
            max_heap_bytes: self.config.max_heap_bytes,
            web_core: self.config.web_core.clone(),
            tool_slots: self.tool_slots.clone(),
            artifact_slots: self.artifact_slots.clone(),
            workspace: self.workspace.clone(),
            artifact_store: arts,
            session_binding_names: self.session_binding_names.clone(),
            live_preludes: self.live_preludes.clone(),
            global_env_names: Arc::clone(&self.global_env_names),
            taint_mask: taint,
            turn_epoch,
            driver_now_ms: now_ms,
            driver_initial_ms: initial_ms,
            driver_next_timer_id: next_tid,
            rng_state: self.rng_state.load(Ordering::Relaxed),
            base_state_digest: self.compute_base_state_digest(),
            base_state_chain: self.base_state_chain.clone(),
            is_stateful: self.stateful_session,
            imported: false,
        })
    }

    /// Transactionally roll back heap & workspace to `ckpt` (~33 µs zero-`mmap` within the same
    /// session; atomic cross-session-safe `CapSlot` rebinding across workers!), strictly
    /// preserving monotonic lineage safety: `taint_mask` is OR-ed (never lowered!), `turn_epoch`
    /// and `run_generation` advance monotonically, and `TaskBudget` is never refunded!
    pub fn rollback(&mut self, ckpt: &Checkpoint) -> Result<(), AgentError> {
        let is_cross_session =
            self.tool_slots != ckpt.tool_slots || self.artifact_slots != ckpt.artifact_slots;
        // 1. Validate & restore VM FIRST before mutating any session metadata!
        //    Never mutate `self.vm` in-place when restoring an imported checkpoint so any
        //    validation failure leaves the live session completely untouched.
        let brand = self.restore_vm_from_template(
            &ckpt.template,
            &ckpt.tool_slots,
            &ckpt.artifact_slots,
            !ckpt.imported,
        )?;
        // 2. Atomically swap session state once VM restore + brand recovery succeeded!
        self.tool_slots = ckpt.tool_slots.clone();
        self.artifact_slots = ckpt.artifact_slots.clone();
        self.artifact_brand = brand;
        if ckpt.imported || is_cross_session {
            self.adopted_checkpoint = true;
        }
        self.driver.clear_timers(&mut self.vm);
        self.driver.restore_state(
            ckpt.driver_now_ms,
            ckpt.driver_initial_ms,
            ckpt.driver_next_timer_id,
        );
        self.rng_state.store(ckpt.rng_state.max(1), Ordering::Relaxed);
        self.workspace = ckpt.workspace.clone();
        *self.artifact_store.lock().unwrap() = ckpt.artifact_store.clone();
        self.session_binding_names = ckpt.session_binding_names.clone();
        self.base_state_chain = ckpt.base_state_chain.clone();
        // @ref LLP 0007.013#22-zero-re-introspection-agentsessionrollback-cratesibex-agentsrcsessioncheckpointrs — reuse cached prelude & global-env snapshots
        self.live_preludes = ckpt.live_preludes.clone();
        self.global_env_names = Arc::clone(&ckpt.global_env_names);
        {
            let mut st = self.tool_state.lock().unwrap();
            st.artifact_brand = Some(brand);
            // Monotonic high-water taint & epochs (never launder taint or reuse idempotency keys!).
            st.taint_mask |= ckpt.taint_mask;
            st.run_generation = st.run_generation.saturating_add(1);
            st.turn_epoch = st.turn_epoch.max(ckpt.turn_epoch).saturating_add(1);
            if ckpt.imported || is_cross_session {
                self.fork_counter = self.fork_counter.saturating_add(1);
                st.branch_id = format!("import-{}", self.fork_counter);
            }
            st.clear_slab_cache();
        }
        Ok(())
    }

    /// Adopt a winning branch [`Checkpoint`] (e.g., from `fork_batch` or `importCheckpoint`)
    /// into this session.
    pub fn adopt_checkpoint(&mut self, ckpt: &Checkpoint) -> Result<(), AgentError> {
        self.rollback(ckpt)
    }

    /// Single-`Vm` fork deriving a distinct `session_id` and per-branch RNG seed so forked
    /// branches never collide on idempotency keys or `randomUUID()` (`LLP 0016.000 §2.5`).
    pub fn fork(&mut self) -> Result<Self, AgentError> {
        let mut ckpt = self.checkpoint()?;
        self.fork_counter = self.fork_counter.saturating_add(1);
        let idx = self.fork_counter;
        let mut child_cfg = self.config.clone();
        child_cfg.session_id = format!("{}#fork-{idx}", self.config.session_id);
        let derived_seed = derive_branch_seed(ckpt.rng_state, &child_cfg.session_id, idx);
        child_cfg.seed = derived_seed;
        ckpt.rng_state = derived_seed;
        let budget = self.task_budget();
        let child = Self::from_checkpoint_inner(
            &ckpt,
            self.registry.clone(),
            child_cfg,
            budget,
            Some(Arc::clone(&self.cache)),
        )?;
        child.tool_state.lock().unwrap().branch_id = format!("fork-{idx}");
        Ok(child)
    }
}
