//! Opaque host-owned artifacts (`ArtifactRef`) built directly on `ibex-seam::handle`,
//! taint-on-read semantics, no-digest-oracle `meta`, bounded streaming reads (`slice`/`text`/`lines`/`grep`),
//! explicit-flow [`RedactionPolicy`], and the `vm.web_slot(3)` host container holding the private
//! session scope and unforgeable brand sentinel (`LLP 0016.000` & `LLP 0016.004`).
//!
//! @ref LLP 0016.004#21-unforgeable-artifactref--brand-sentinel-recovery-cratesibex-seamsrchandlers-cratesibex-agentsrcartifactsrs — ArtifactStore & brand sentinel
//! @ref LLP 0016.004#22-explicit-flow-taint-aware-output-redaction-policy-cratesibex-agentsrcartifactsrs-srcsessionrs — RedactionPolicy

use crate::artifact_json::{
    JsonOutlineOptions, JsonScanError, JsonSelectOptions, json_outline_bytes, json_select_bytes,
};
use crate::json::{JsonValue, js_to_json, json_to_js};
use crate::replay::sha256_hex;
use crate::tools::ToolRuntimeState;
use crate::web_core::alloc_null_proto_object;
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, TypedArrayCell};
use ibex_seam::direct::set_plain_prop;
use ibex_seam::handle::{
    HandleTable, HandleTableSnapshot, OpaqueHandleBrand, OpaqueHandleId, mint_opaque_handle_js,
    read_opaque_handle_js,
};
use ibex_value::Value;
use ibex_vm::object::{freeze_intrinsic, get_prop_by_atom};
use ibex_vm::string::heap_string_to_rust;
use ibex_vm::typed_array::{
    alloc_array_buffer_from_box, alloc_typed_array_view, is_typed_array_detached,
};
use ibex_vm::inspect_hooks::ResolvedFrame;
use ibex_vm::{CapCallback, CapSlot, ThrownReport, Vm, VmError};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

static NEXT_ARTIFACT_RECORD_UID: AtomicU64 = AtomicU64::new(1);

fn next_artifact_record_uid() -> u64 {
    NEXT_ARTIFACT_RECORD_UID.fetch_add(1, Ordering::Relaxed)
}

/// Free `vm.web_slots` index reserved for `ibex-agent`'s internal realm container
/// (`ibex-web-core` uses slots `0..=2`; slot `3` is GC-traced, `RealmTemplate`-relocated,
/// `IBS0` v10 persisted, and unreachable from guest JS).
pub const AGENT_REALM_SLOT: usize = 3;

/// Handle tag identifying [`ArtifactHandleRecord`] entries in [`HandleTable`].
pub const ARTIFACT_HANDLE_TAG: u16 = 0xA7F1;

pub const DEFAULT_MAX_ARTIFACTS: usize = 256;
pub const DEFAULT_MAX_TOTAL_ARTIFACT_BYTES: usize = 64 * 1024 * 1024;
pub const DEFAULT_MAX_ARTIFACT_READ_BYTES: usize = 256 * 1024;
pub const DEFAULT_MAX_ARTIFACT_SCAN_BYTES: usize = 2 * 1024 * 1024;

const SCOPE_KEY: &str = "scope";
const BRAND_SENTINEL_KEY: &str = "brand_sentinel";

/// Per-handle artifact record separating per-handle security policy (`taint_mask`,
/// `guest_readable`) from immutable shared bytes (`Arc<[u8]>`).
#[derive(Clone, Debug)]
pub struct ArtifactHandleRecord {
    /// Immutable process-unique record identity (preserved across in-memory checkpoint `Clone`,
    /// freshly allocated on every `new()` and `IBXC` import) so `WireArtifactTable` can never
    /// alias two distinct artifacts that happen to share an `(id, gen, epoch)` slot!
    pub uid: u64,
    pub bytes: Arc<[u8]>,
    /// Host-only SHA-256 content digest (NEVER disclosed to guest JS when `taint_mask != 0`
    /// or `!guest_readable`, preventing low-entropy secret brute-force oracles).
    pub internal_sha256: String,
    pub media_type: String,
    pub label: Option<String>,
    /// Per-handle taint mask — latched onto the session ONLY when guest JS reads bytes
    /// (`slice`/`text`/`lines`/`grep`) or when an allowed sink tool returns derived output.
    pub taint_mask: u64,
    /// When `false` (sealed reference), guest JS may inspect safe metadata and forward the
    /// handle to allowed tools, but byte reads throw unforgeable `FLAG_CAP_DENIED`.
    pub guest_readable: bool,
}

impl ArtifactHandleRecord {
    pub fn new(
        bytes: impl Into<Arc<[u8]>>,
        media_type: impl Into<String>,
        label: Option<String>,
        taint_mask: u64,
        guest_readable: bool,
    ) -> Self {
        let bytes: Arc<[u8]> = bytes.into();
        let internal_sha256 = sha256_hex(&bytes);
        Self {
            uid: next_artifact_record_uid(),
            bytes,
            internal_sha256,
            media_type: media_type.into(),
            label,
            taint_mask,
            guest_readable,
        }
    }
}

/// Host-owned bounded artifact store backed by `ibex_seam::handle::HandleTable`.
#[derive(Clone)]
pub struct ArtifactStore {
    table: HandleTable<ArtifactHandleRecord>,
    total_bytes: usize,
    pub max_artifacts: usize,
    pub max_total_bytes: usize,
    pub max_read_bytes: usize,
    pub max_scan_bytes: usize,
}

impl Default for ArtifactStore {
    fn default() -> Self {
        Self::new(
            DEFAULT_MAX_ARTIFACTS,
            DEFAULT_MAX_TOTAL_ARTIFACT_BYTES,
            DEFAULT_MAX_ARTIFACT_READ_BYTES,
            DEFAULT_MAX_ARTIFACT_SCAN_BYTES,
        )
    }
}

impl ArtifactStore {
    pub fn new(
        max_artifacts: usize,
        max_total_bytes: usize,
        max_read_bytes: usize,
        max_scan_bytes: usize,
    ) -> Self {
        Self {
            table: HandleTable::new(1),
            total_bytes: 0,
            max_artifacts: max_artifacts.max(1),
            max_total_bytes: max_total_bytes.max(1024),
            max_read_bytes: max_read_bytes.max(1024),
            max_scan_bytes: max_scan_bytes.max(4096),
        }
    }

    pub fn live_count(&self) -> usize {
        self.table.live_count()
    }

    pub fn total_bytes(&self) -> usize {
        self.total_bytes
    }

    pub fn check_can_put(&self, byte_len: usize) -> Result<(), String> {
        if self.table.live_count() >= self.max_artifacts {
            return Err(format!(
                "artifact handle limit exceeded (max {})",
                self.max_artifacts
            ));
        }
        let next_bytes = self.total_bytes.saturating_add(byte_len);
        if next_bytes > self.max_total_bytes {
            return Err(format!(
                "artifact store byte limit exceeded ({next_bytes} > {} bytes)",
                self.max_total_bytes
            ));
        }
        Ok(())
    }

    pub fn put(&mut self, record: ArtifactHandleRecord) -> Result<OpaqueHandleId, String> {
        self.check_can_put(record.bytes.len())?;
        self.total_bytes = self.total_bytes.saturating_add(record.bytes.len());
        Ok(self.table.insert(ARTIFACT_HANDLE_TAG, record))
    }

    pub fn get_mut(&mut self, id: OpaqueHandleId) -> Option<&mut ArtifactHandleRecord> {
        self.table.get_mut(id, Some(ARTIFACT_HANDLE_TAG)).ok()
    }

    pub fn find_by_sha256(&self, sha256: &str) -> Option<&ArtifactHandleRecord> {
        self.table
            .iter_live(Some(ARTIFACT_HANDLE_TAG))
            .find(|(_, rec)| rec.internal_sha256 == sha256)
            .map(|(_, rec)| rec)
    }

    pub fn clear(&mut self) {
        let _ = self.bump_partition_epoch();
    }

    pub fn get(&self, id: OpaqueHandleId) -> Option<&ArtifactHandleRecord> {
        self.table.get(id, Some(ARTIFACT_HANDLE_TAG)).ok()
    }

    pub fn close(&mut self, id: OpaqueHandleId) -> Option<ArtifactHandleRecord> {
        let removed = self.table.close(id, Some(ARTIFACT_HANDLE_TAG)).ok()?;
        self.total_bytes = self.total_bytes.saturating_sub(removed.bytes.len());
        Some(removed)
    }

    pub fn bump_partition_epoch(&mut self) -> u32 {
        self.total_bytes = 0;
        self.table.bump_partition_epoch()
    }

    /// Iterate all live `(OpaqueHandleId, &ArtifactHandleRecord)` pairs in slot order.
    pub fn iter_live(&self) -> impl Iterator<Item = (OpaqueHandleId, &ArtifactHandleRecord)> {
        self.table.iter_live(Some(ARTIFACT_HANDLE_TAG))
    }

    /// Snapshot the exact `HandleTable` slot topology (live entries + vacant-slot generation
    /// fences + `partition_epoch` + `free_list`) for checkpoint serialization (`LLP 0017.000 §2.2`).
    ///
    /// @ref LLP 0017.000#22-exact-topology-handletable-snapshotrestore-binary-ibxc-v2-envelope--per-blob-host-authority-ibex-seam-sessioncheckpointrs — ArtifactStore topology snapshot
    pub fn snapshot_topology(&self) -> HandleTableSnapshot<ArtifactHandleRecord> {
        self.table.snapshot()
    }

    /// Restore an [`ArtifactStore`] from a verified [`HandleTableSnapshot`], enforcing limits.
    pub fn from_snapshot_topology(
        snap: HandleTableSnapshot<ArtifactHandleRecord>,
        max_artifacts: usize,
        max_total_bytes: usize,
        max_read_bytes: usize,
        max_scan_bytes: usize,
    ) -> Result<Self, String> {
        let table = HandleTable::from_snapshot(snap)?;
        let live_count = table.live_count();
        if live_count > max_artifacts {
            return Err(format!(
                "restored artifact handle count ({live_count}) exceeds max_artifacts ({max_artifacts})"
            ));
        }
        let mut total_bytes = 0usize;
        for (_, rec) in table.iter_live(Some(ARTIFACT_HANDLE_TAG)) {
            total_bytes = total_bytes.saturating_add(rec.bytes.len());
        }
        if total_bytes > max_total_bytes {
            return Err(format!(
                "restored artifact store bytes ({total_bytes}) exceeds max_total_bytes ({max_total_bytes})"
            ));
        }
        Ok(Self {
            table,
            total_bytes,
            max_artifacts: max_artifacts.max(1),
            max_total_bytes: max_total_bytes.max(1024),
            max_read_bytes: max_read_bytes.max(1024),
            max_scan_bytes: max_scan_bytes.max(4096),
        })
    }
}

/// Explicit-flow output redaction policy blocking direct leakage of tainted strings across
/// public logs, errors, results, traces, and audit exports (`LLP 0016.004 §2.2`).
///
/// Hard confidentiality boundary remains `ToolMeta::forbids_taint` on sinks and reading secrets
/// inside disposable `fork()` branches; this policy provides immediate explicit-flow hygiene.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RedactionPolicy {
    pub secret_taint_mask: u64,
    pub redact_logs: bool,
    pub redact_errors: bool,
    pub redact_result: bool,
    pub redact_trace: bool,
    pub redact_replay_export: bool,
    pub placeholder: String,
}

impl Default for RedactionPolicy {
    fn default() -> Self {
        Self {
            secret_taint_mask: 0,
            redact_logs: false,
            redact_errors: false,
            redact_result: false,
            redact_trace: false,
            redact_replay_export: false,
            placeholder: "[REDACTED: tainted]".to_owned(),
        }
    }
}

impl RedactionPolicy {
    pub fn strict_for_mask(secret_taint_mask: u64) -> Self {
        Self {
            secret_taint_mask,
            redact_logs: true,
            redact_errors: true,
            redact_result: true,
            redact_trace: true,
            redact_replay_export: true,
            placeholder: "[REDACTED: tainted]".to_owned(),
        }
    }

    #[inline]
    pub fn is_tainted(&self, taint_mask: u64) -> bool {
        self.secret_taint_mask != 0 && (taint_mask & self.secret_taint_mask) != 0
    }

    pub fn redact_log_if_needed(&self, taint_mask: u64, msg: String) -> String {
        if self.redact_logs && self.is_tainted(taint_mask) {
            self.placeholder.clone()
        } else {
            msg
        }
    }

    pub fn redact_thrown_report(&self, taint_mask: u64, report: &mut ThrownReport) {
        if !(self.redact_errors && self.is_tainted(taint_mask)) {
            return;
        }
        // Only preserve intrinsic standard JS error names (never guest-mutated `e.name = secret`!).
        let safe_name = match report.name.as_deref() {
            Some(
                n @ ("Error"
                | "TypeError"
                | "RangeError"
                | "ReferenceError"
                | "SyntaxError"
                | "URIError"
                | "EvalError"
                | "AggregateError"
                | "DOMException"),
            ) => n.to_owned(),
            _ => "Error".to_owned(),
        };
        report.name = Some(safe_name.clone());
        report.message = Some(self.placeholder.clone());
        report.summary = format!("{safe_name}: {}", self.placeholder);
        report.guest_stack = None;
        report.code = None;
        if !report.cap_denied_branded {
            report.cap_reason = None;
            report.cap_name = None;
        }
        for f in &mut report.vm_frames {
            redact_frame(f, &self.placeholder);
        }
    }

    pub fn redact_frames(&self, taint_mask: u64, frames: &mut [ResolvedFrame]) {
        if !(self.redact_errors && self.is_tainted(taint_mask)) {
            return;
        }
        for f in frames {
            redact_frame(f, &self.placeholder);
        }
    }
}

fn redact_frame(f: &mut ResolvedFrame, _placeholder: &str) {
    // Guest code can synthesize dynamic function names (`({[secret]: () => ...})[secret]`),
    // so scrub `fn_name` while retaining source file and line/col coordinates.
    if !f.fn_name.is_empty() && f.fn_name != "<module>" && f.fn_name != "<anonymous>" {
        f.fn_name = "<redacted>".to_owned();
    }
}

/// Initialize the private host container in `vm.web_slot(AGENT_REALM_SLOT)` holding the
/// null-prototype `__ibex$scope` object and the frozen unforgeable [`OpaqueHandleBrand`] sentinel.
pub fn init_agent_realm_slot(vm: &mut Vm) -> Result<OpaqueHandleBrand, VmError> {
    let brand = OpaqueHandleBrand::register_in_vm(vm);
    let container = alloc_null_proto_object(vm)?;
    let r_cont = vm.push_root(container);
    let scope_obj = match alloc_null_proto_object(vm) {
        Ok(s) => s,
        Err(e) => {
            vm.pop_roots(r_cont);
            return Err(e);
        }
    };
    let r_scope = vm.push_root(scope_obj);
    let sentinel = match mint_opaque_handle_js(
        vm,
        brand,
        OpaqueHandleId {
            id: 0,
            generation: 1,
            tag: ARTIFACT_HANDLE_TAG,
            account_partition_epoch: 0,
        },
    ) {
        Ok(s) => s,
        Err(_) => {
            vm.pop_roots(r_cont);
            return Err(VmError::OutOfMemory);
        }
    };
    // Root `sentinel` BEFORE the first `set_plain_prop`, and reload `live_cont` + `live_sentinel`
    // between allocations so minor/major GC can never leave a stale pointer!
    let r_sentinel = vm.push_root(sentinel);
    let live_cont = vm.root_at(r_cont);
    let live_scope = vm.root_at(r_scope);
    if set_plain_prop(vm, live_cont, SCOPE_KEY, live_scope).is_err() {
        vm.pop_roots(r_cont);
        return Err(VmError::OutOfMemory);
    }
    let live_cont = vm.root_at(r_cont);
    let live_sentinel = vm.root_at(r_sentinel);
    if set_plain_prop(vm, live_cont, BRAND_SENTINEL_KEY, live_sentinel).is_err() {
        vm.pop_roots(r_cont);
        return Err(VmError::OutOfMemory);
    }
    let live_cont = vm.root_at(r_cont);
    vm.set_web_slot(AGENT_REALM_SLOT, live_cont);
    vm.pop_roots(r_cont);
    Ok(brand)
}

/// Read the private null-prototype `__ibex$scope` object from `vm.web_slot(AGENT_REALM_SLOT)`.
pub fn get_session_scope_object(vm: &mut Vm) -> Option<Value> {
    let cont = vm.web_slot(AGENT_REALM_SLOT);
    if !cont.is_object() {
        return None;
    }
    let atom = vm.try_intern_atom(SCOPE_KEY).ok()?;
    let val = get_prop_by_atom(vm, cont, atom);
    val.is_object().then_some(val)
}

/// Recover the authentic [`OpaqueHandleBrand`] from the host-rooted sentinel in
/// `vm.web_slot(AGENT_REALM_SLOT)` after `RealmTemplate` or `IBS0` restore.
pub fn recover_artifact_brand(vm: &mut Vm) -> Result<OpaqueHandleBrand, String> {
    let cont = vm.web_slot(AGENT_REALM_SLOT);
    if !cont.is_object() {
        return Err("missing agent realm slot container".into());
    }
    let atom = vm
        .try_intern_atom(BRAND_SENTINEL_KEY)
        .map_err(|_| "out of memory interning brand sentinel key".to_owned())?;
    let sentinel = get_prop_by_atom(vm, cont, atom);
    OpaqueHandleBrand::recover_from_sentinel(vm, sentinel)
        .map_err(|e| format!("failed to recover authentic artifact brand sentinel: {e}"))
}

/// Mint an unforgeable JS `ArtifactRef` handle for `id` using the realm's recovered brand.
pub fn mint_artifact_ref_js(
    vm: &mut Vm,
    brand: OpaqueHandleBrand,
    id: OpaqueHandleId,
) -> Result<Value, VmError> {
    mint_opaque_handle_js(vm, brand, id).map_err(|_| VmError::OutOfMemory)
}

/// Reserved internal cap names for `globalThis.artifacts.*` prelude slots.
pub const ARTIFACT_CAP_NAMES: &[&str] = &[
    "__artifacts_isArtifact",
    "__artifacts_meta",
    "__artifacts_slice",
    "__artifacts_text",
    "__artifacts_lines",
    "__artifacts_grep",
    "__artifacts_jsonOutline",
    "__artifacts_jsonSelect",
    "__artifacts_fromBytes",
    "__artifacts_fromText",
];

/// Install frozen `globalThis.artifacts` namespace backed by rebindable prelude `CapSlot`s.
pub fn install_artifacts_namespace(
    vm: &mut Vm,
    brand: OpaqueHandleBrand,
    store: Arc<Mutex<ArtifactStore>>,
    tool_state: Arc<Mutex<ToolRuntimeState>>,
) -> Result<Vec<(String, CapSlot)>, VmError> {
    let ns_obj = alloc_null_proto_object(vm)?;
    let r_ns = vm.push_root(ns_obj);
    let methods: &[(&str, &str)] = &[
        ("isArtifact", "__artifacts_isArtifact"),
        ("meta", "__artifacts_meta"),
        ("slice", "__artifacts_slice"),
        ("text", "__artifacts_text"),
        ("lines", "__artifacts_lines"),
        ("grep", "__artifacts_grep"),
        ("jsonOutline", "__artifacts_jsonOutline"),
        ("jsonSelect", "__artifacts_jsonSelect"),
        ("fromBytes", "__artifacts_fromBytes"),
        ("fromText", "__artifacts_fromText"),
    ];
    let mut slots = Vec::with_capacity(methods.len());
    for &(prop_name, cap_name) in methods {
        let cb = make_artifact_callback(
            cap_name,
            brand,
            Arc::clone(&store),
            Arc::clone(&tool_state),
        );
        let (fn_val, slot) = match vm.mint_rebindable_cap(cap_name, cb) {
            Ok(pair) => pair,
            Err(e) => {
                vm.pop_roots(r_ns);
                return Err(e);
            }
        };
        let live_ns = vm.root_at(r_ns);
        if set_plain_prop(vm, live_ns, prop_name, fn_val).is_err() {
            vm.pop_roots(r_ns);
            return Err(VmError::OutOfMemory);
        }
        slots.push((cap_name.to_owned(), slot));
    }
    let live_ns = vm.root_at(r_ns);
    if let Some(ptr) = live_ns.as_ptr() {
        freeze_intrinsic(vm, ptr);
    }
    let live_ns = vm.root_at(r_ns);
    let res = vm.set_global("artifacts", live_ns);
    vm.pop_roots(r_ns);
    res?;
    Ok(slots)
}

/// Build fresh `(CapSlot, CapCallback)` bindings for `globalThis.artifacts.*` on template/snapshot restore.
pub fn rebind_artifact_callbacks(
    slots: &[(String, CapSlot)],
    brand: OpaqueHandleBrand,
    store: Arc<Mutex<ArtifactStore>>,
    tool_state: Arc<Mutex<ToolRuntimeState>>,
) -> Vec<(CapSlot, CapCallback)> {
    slots
        .iter()
        .map(|(name, slot)| {
            (
                *slot,
                make_artifact_callback(name, brand, Arc::clone(&store), Arc::clone(&tool_state)),
            )
        })
        .collect()
}

fn make_artifact_callback(
    cap_name: &str,
    brand: OpaqueHandleBrand,
    store: Arc<Mutex<ArtifactStore>>,
    tool_state: Arc<Mutex<ToolRuntimeState>>,
) -> CapCallback {
    let op = cap_name.to_owned();
    Box::new(move |vm: &mut Vm, _slot: CapSlot, args: &[Value]| {
        let brand = tool_state.lock().unwrap().artifact_brand.unwrap_or(brand);
        let arg = |i: usize| args.get(i).copied().unwrap_or(Value::UNDEFINED);
        match op.as_str() {
            "__artifacts_isArtifact" => {
                let ok = read_opaque_handle_js(vm, brand, arg(0), Some(ARTIFACT_HANDLE_TAG))
                    .ok()
                    .is_some_and(|id| store.lock().unwrap().get(id).is_some());
                Ok(Value::from_bool(ok))
            }
            "__artifacts_meta" => {
                let id = extract_handle(vm, brand, arg(0))?;
                let rec = {
                    let st = store.lock().unwrap();
                    st.get(id).cloned()
                }
                .ok_or_else(|| vm.make_type_error("artifacts.meta: stale or closed ArtifactRef"))?;
                // No digest oracle: omit sha256 on ANY tainted or sealed handle, and omit
                // byteLength on sealed handles (`!guest_readable`)!
                let mut map = BTreeMap::new();
                map.insert("id".to_owned(), JsonValue::Number(id.id as f64));
                map.insert("mediaType".to_owned(), JsonValue::String(rec.media_type));
                if let Some(lbl) = rec.label {
                    map.insert("label".to_owned(), JsonValue::String(lbl));
                }
                map.insert("readable".to_owned(), JsonValue::Bool(rec.guest_readable));
                map.insert("tainted".to_owned(), JsonValue::Bool(rec.taint_mask != 0));
                if rec.guest_readable {
                    map.insert("byteLength".to_owned(), JsonValue::Number(rec.bytes.len() as f64));
                    if rec.taint_mask == 0 {
                        map.insert("sha256".to_owned(), JsonValue::String(rec.internal_sha256));
                    }
                }
                json_to_js(vm, &JsonValue::Object(map)).map_err(|e| vm.make_type_error(&e))
            }
            "__artifacts_slice" => {
                let id = extract_handle(vm, brand, arg(0))?;
                let (rec, max_read) = fetch_readable_and_latch(vm, &store, &tool_state, id, "slice")?;
                let total = rec.bytes.len();
                let start = arg(1).as_f64().map(|n| n.max(0.0) as usize).unwrap_or(0).min(total);
                let end = arg(2)
                    .as_f64()
                    .map(|n| n.max(0.0) as usize)
                    .unwrap_or(total)
                    .min(total);
                let end = end.max(start).min(start.saturating_add(max_read));
                let slice = &rec.bytes[start..end];
                if vm.charge_runtime_fuel((slice.len() / 64).max(1) as u64).is_err() {
                    return Err(Value::UNDEFINED);
                }
                alloc_u8_array_from_slice(vm, slice)
            }
            "__artifacts_text" => {
                let id = extract_handle(vm, brand, arg(0))?;
                let (rec, max_read) = fetch_readable_and_latch(vm, &store, &tool_state, id, "text")?;
                let total = rec.bytes.len();
                let start = arg(1).as_f64().map(|n| n.max(0.0) as usize).unwrap_or(0).min(total);
                let end = arg(2)
                    .as_f64()
                    .map(|n| n.max(0.0) as usize)
                    .unwrap_or(total)
                    .min(total);
                let end = end.max(start).min(start.saturating_add(max_read));
                let slice = &rec.bytes[start..end];
                if vm.charge_runtime_fuel((slice.len() / 64).max(1) as u64).is_err() {
                    return Err(Value::UNDEFINED);
                }
                let text = String::from_utf8_lossy(slice);
                let ptr = vm
                    .alloc_str(&text)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                Ok(Value::from_string(ptr))
            }
            "__artifacts_lines" => {
                let id = extract_handle(vm, brand, arg(0))?;
                let (rec, max_read, max_scan) =
                    fetch_readable_with_scan_and_latch(vm, &store, &tool_state, id, "lines")?;
                let start_line = arg(1).as_f64().map(|n| n.max(0.0) as usize).unwrap_or(0);
                let max_lines = arg(2).as_f64().map(|n| n.max(1.0) as usize).unwrap_or(100).min(4096);
                let bytes = &rec.bytes;
                let mut cur_line = 0usize;
                let mut pos = 0usize;
                let mut scanned = 0usize;
                let mut returned_bytes = 0usize;
                let mut out_lines: Vec<JsonValue> = Vec::new();
                let mut truncated = false;
                while pos < bytes.len() {
                    let rem_scan = max_scan.saturating_sub(scanned);
                    if rem_scan == 0 {
                        truncated = true;
                        break;
                    }
                    let window_len = (bytes.len() - pos).min(rem_scan);
                    let window = &bytes[pos..pos + window_len];
                    let nl = window.iter().position(|&b| b == b'\n');
                    let (line_end, step) = match nl {
                        Some(off) => (pos + off, off + 1),
                        None if pos + window_len < bytes.len() => {
                            // Line exceeds remaining scan budget: stop strictly at budget!
                            scanned = max_scan;
                            if vm.charge_runtime_fuel((window_len / 64).max(1) as u64).is_err() {
                                return Err(Value::UNDEFINED);
                            }
                            truncated = true;
                            break;
                        }
                        None => (bytes.len(), window_len),
                    };
                    if vm.charge_runtime_fuel((step / 64).max(1) as u64).is_err() {
                        return Err(Value::UNDEFINED);
                    }
                    scanned = scanned.saturating_add(step);
                    if cur_line >= start_line {
                        let raw_line = &bytes[pos..line_end];
                        let trimmed = raw_line.strip_suffix(b"\r").unwrap_or(raw_line);
                        if returned_bytes.saturating_add(trimmed.len()) > max_read {
                            truncated = true;
                            break;
                        }
                        returned_bytes += trimmed.len();
                        out_lines.push(JsonValue::String(
                            String::from_utf8_lossy(trimmed).into_owned(),
                        ));
                        if out_lines.len() >= max_lines {
                            if line_end < bytes.len() {
                                truncated = true;
                            }
                            break;
                        }
                    }
                    cur_line += 1;
                    pos = line_end + usize::from(nl.is_some());
                }
                let res = JsonValue::object([
                    ("lines", JsonValue::Array(out_lines)),
                    ("truncated", JsonValue::Bool(truncated)),
                    ("scannedBytes", JsonValue::Number(scanned as f64)),
                ]);
                json_to_js(vm, &res).map_err(|e| vm.make_type_error(&e))
            }
            "__artifacts_grep" => {
                let id = extract_handle(vm, brand, arg(0))?;
                let needle_val = arg(1);
                if !needle_val.is_string() {
                    return Err(vm.make_type_error("artifacts.grep: needle must be a string"));
                }
                let needle =
                    unsafe { heap_string_to_rust(&vm.heap, needle_val.as_ptr().unwrap()) };
                if needle.is_empty() {
                    return Err(vm.make_type_error("artifacts.grep: needle must be non-empty"));
                }
                let max_matches = arg(2)
                    .as_f64()
                    .map(|n| n.max(1.0) as usize)
                    .unwrap_or(50)
                    .min(1024);
                let ignore_case = arg(3).as_bool().unwrap_or(false);
                let (rec, max_read, max_scan) =
                    fetch_readable_with_scan_and_latch(vm, &store, &tool_state, id, "grep")?;
                let bytes = &rec.bytes;
                let needle_cmp = if ignore_case {
                    needle.to_ascii_lowercase()
                } else {
                    needle
                };
                let mut pos = 0usize;
                let mut line_no = 1usize;
                let mut scanned = 0usize;
                let mut returned_bytes = 0usize;
                let mut matches: Vec<JsonValue> = Vec::new();
                let mut truncated = false;
                while pos < bytes.len() {
                    let rem_scan = max_scan.saturating_sub(scanned);
                    if rem_scan == 0 {
                        truncated = true;
                        break;
                    }
                    let window_len = (bytes.len() - pos).min(rem_scan);
                    let window = &bytes[pos..pos + window_len];
                    let nl = window.iter().position(|&b| b == b'\n');
                    let (line_end, step) = match nl {
                        Some(off) => (pos + off, off + 1),
                        None if pos + window_len < bytes.len() => {
                            scanned = max_scan;
                            if vm.charge_runtime_fuel((window_len / 64).max(1) as u64).is_err() {
                                return Err(Value::UNDEFINED);
                            }
                            truncated = true;
                            break;
                        }
                        None => (bytes.len(), window_len),
                    };
                    if vm.charge_runtime_fuel((step / 64).max(1) as u64).is_err() {
                        return Err(Value::UNDEFINED);
                    }
                    scanned = scanned.saturating_add(step);
                    let raw_line = &bytes[pos..line_end];
                    let trimmed = raw_line.strip_suffix(b"\r").unwrap_or(raw_line);
                    let text = String::from_utf8_lossy(trimmed);
                    let hit = if ignore_case {
                        text.to_ascii_lowercase().contains(&needle_cmp)
                    } else {
                        text.contains(&needle_cmp)
                    };
                    if hit {
                        let snippet = if text.len() > 512 {
                            let mut cut = 512;
                            while cut > 0 && !text.is_char_boundary(cut) {
                                cut -= 1;
                            }
                            format!("{}...", &text[..cut])
                        } else {
                            text.into_owned()
                        };
                        if returned_bytes.saturating_add(snippet.len()) > max_read {
                            truncated = true;
                            break;
                        }
                        returned_bytes += snippet.len();
                        matches.push(JsonValue::object([
                            ("line", JsonValue::Number(line_no as f64)),
                            ("text", JsonValue::String(snippet)),
                        ]));
                        if matches.len() >= max_matches {
                            if line_end < bytes.len() {
                                truncated = true;
                            }
                            break;
                        }
                    }
                    line_no += 1;
                    pos = line_end + usize::from(nl.is_some());
                }
                let res = JsonValue::object([
                    ("matches", JsonValue::Array(matches)),
                    ("truncated", JsonValue::Bool(truncated)),
                    ("scannedBytes", JsonValue::Number(scanned as f64)),
                ]);
                json_to_js(vm, &res).map_err(|e| vm.make_type_error(&e))
            }
            "__artifacts_jsonOutline" => {
                let id = extract_handle(vm, brand, arg(0))?;
                let (rec, _max_read, max_scan) = fetch_readable_with_scan_and_latch(
                    vm,
                    &store,
                    &tool_state,
                    id,
                    "jsonOutline",
                )?;
                let mut opts = JsonOutlineOptions::default();
                if max_scan < DEFAULT_MAX_ARTIFACT_SCAN_BYTES {
                    opts.max_scan_bytes = opts.max_scan_bytes.min(max_scan);
                }
                let opts_val = arg(1);
                if !opts_val.is_undefined() && !opts_val.is_null() {
                    let j = js_to_json(vm, opts_val)
                        .map_err(|e| vm.make_type_error(&format!("artifacts.jsonOutline opts: {e}")))?;
                    if let Some(d) = j.get("maxDepth").and_then(JsonValue::as_u64) {
                        opts.max_depth = d as usize;
                    }
                    if let Some(k) = j.get("maxKeys").and_then(JsonValue::as_u64) {
                        opts.max_keys = k as usize;
                    }
                    if let Some(c) = j.get("maxSampleChars").and_then(JsonValue::as_u64) {
                        opts.max_sample_chars = c as usize;
                    }
                }
                let outline = json_outline_bytes(&rec.bytes, &opts, |delta| {
                    vm.charge_runtime_fuel((delta / 64).max(1) as u64)
                        .map_err(|_| JsonScanError::OutOfFuel)
                })
                .map_err(|e| map_json_scan_err(vm, "jsonOutline", e))?;
                json_to_js(vm, &outline).map_err(|e| vm.make_type_error(&e))
            }
            "__artifacts_jsonSelect" => {
                let id = extract_handle(vm, brand, arg(0))?;
                let ptr_val = arg(1);
                let pointer = if ptr_val.is_undefined() || ptr_val.is_null() {
                    String::new()
                } else if ptr_val.is_string() {
                    unsafe { heap_string_to_rust(&vm.heap, ptr_val.as_ptr().unwrap()) }
                } else {
                    return Err(vm.make_type_error(
                        "artifacts.jsonSelect: pointer must be a string (RFC 6901)",
                    ));
                };
                let (rec, max_read, max_scan) = fetch_readable_with_scan_and_latch(
                    vm,
                    &store,
                    &tool_state,
                    id,
                    "jsonSelect",
                )?;
                let mut opts = JsonSelectOptions {
                    max_bytes: JsonSelectOptions::default().max_bytes.min(max_read),
                    ..JsonSelectOptions::default()
                };
                if max_scan < DEFAULT_MAX_ARTIFACT_SCAN_BYTES {
                    opts.max_scan_bytes = opts.max_scan_bytes.min(max_scan);
                }
                let opts_val = arg(2);
                if !opts_val.is_undefined() && !opts_val.is_null() {
                    let j = js_to_json(vm, opts_val)
                        .map_err(|e| vm.make_type_error(&format!("artifacts.jsonSelect opts: {e}")))?;
                    if let Some(o) = j.get("offset").and_then(JsonValue::as_u64) {
                        opts.offset = o as usize;
                    }
                    if let Some(l) = j.get("limit").and_then(JsonValue::as_u64) {
                        opts.limit = l as usize;
                    }
                    if let Some(mb) = j.get("maxBytes").and_then(JsonValue::as_u64) {
                        opts.max_bytes = (mb as usize).min(max_read);
                    }
                    if let Some(arr) = j.get("fields").and_then(JsonValue::as_array) {
                        let fields: Vec<String> = arr
                            .iter()
                            .filter_map(JsonValue::as_str)
                            .take(64)
                            .map(ToOwned::to_owned)
                            .collect();
                        opts.fields = Some(fields);
                    }
                }
                let res = json_select_bytes(&rec.bytes, &pointer, &opts, |delta| {
                    vm.charge_runtime_fuel((delta / 64).max(1) as u64)
                        .map_err(|_| JsonScanError::OutOfFuel)
                })
                .map_err(|e| map_json_scan_err(vm, "jsonSelect", e))?;
                json_to_js(vm, &res).map_err(|e| vm.make_type_error(&e))
            }
            "__artifacts_fromBytes" => {
                let byte_len = inspect_guest_bytes_len(vm, arg(0))?;
                store
                    .lock()
                    .unwrap()
                    .check_can_put(byte_len)
                    .map_err(|e| vm.make_range_error(&e))?;
                let media_type = read_opt_bounded_meta_string(
                    vm,
                    arg(1),
                    128,
                    "mediaType",
                )?
                .unwrap_or_else(|| "application/octet-stream".to_owned());
                let label = read_opt_bounded_meta_string(vm, arg(2), 256, "label")?;
                if vm.charge_runtime_fuel((byte_len / 32).max(1) as u64).is_err() {
                    return Err(Value::UNDEFINED);
                }
                let bytes = read_guest_bytes(vm, arg(0))?;
                let session_taint = tool_state.lock().unwrap().taint_mask;
                let rec = ArtifactHandleRecord::new(bytes, media_type, label, session_taint, true);
                let id = store
                    .lock()
                    .unwrap()
                    .put(rec)
                    .map_err(|e| vm.make_range_error(&e))?;
                match mint_opaque_handle_js(vm, brand, id) {
                    Ok(v) => Ok(v),
                    Err(_) => {
                        let _ = store.lock().unwrap().close(id);
                        Err(vm.make_range_error("Out of memory"))
                    }
                }
            }
            "__artifacts_fromText" => {
                let s_val = arg(0);
                if !s_val.is_string() {
                    return Err(vm.make_type_error("artifacts.fromText: expected string"));
                }
                let s = unsafe { heap_string_to_rust(&vm.heap, s_val.as_ptr().unwrap()) };
                let byte_len = s.len();
                store
                    .lock()
                    .unwrap()
                    .check_can_put(byte_len)
                    .map_err(|e| vm.make_range_error(&e))?;
                let media_type = read_opt_bounded_meta_string(
                    vm,
                    arg(1),
                    128,
                    "mediaType",
                )?
                .unwrap_or_else(|| "text/plain".to_owned());
                let label = read_opt_bounded_meta_string(vm, arg(2), 256, "label")?;
                if vm.charge_runtime_fuel((byte_len / 32).max(1) as u64).is_err() {
                    return Err(Value::UNDEFINED);
                }
                let session_taint = tool_state.lock().unwrap().taint_mask;
                let rec = ArtifactHandleRecord::new(
                    s.into_bytes(),
                    media_type,
                    label,
                    session_taint,
                    true,
                );
                let id = store
                    .lock()
                    .unwrap()
                    .put(rec)
                    .map_err(|e| vm.make_range_error(&e))?;
                match mint_opaque_handle_js(vm, brand, id) {
                    Ok(v) => Ok(v),
                    Err(_) => {
                        let _ = store.lock().unwrap().close(id);
                        Err(vm.make_range_error("Out of memory"))
                    }
                }
            }
            _ => Ok(Value::UNDEFINED),
        }
    })
}

fn extract_handle(vm: &mut Vm, brand: OpaqueHandleBrand, val: Value) -> Result<OpaqueHandleId, Value> {
    read_opaque_handle_js(vm, brand, val, Some(ARTIFACT_HANDLE_TAG))
        .map_err(|_| vm.make_type_error("expected an authentic ArtifactRef handle"))
}

fn fetch_readable_and_latch(
    vm: &mut Vm,
    store: &Arc<Mutex<ArtifactStore>>,
    tool_state: &Arc<Mutex<ToolRuntimeState>>,
    id: OpaqueHandleId,
    method: &str,
) -> Result<(ArtifactHandleRecord, usize), Value> {
    let (rec, max_read) = {
        let st = store.lock().unwrap();
        let rec = st
            .get(id)
            .cloned()
            .ok_or_else(|| vm.make_type_error(&format!("artifacts.{method}: stale ArtifactRef")))?;
        (rec, st.max_read_bytes)
    };
    if !rec.guest_readable {
        return Err(vm.make_cap_denied_error(
            "artifact_sealed",
            &format!("artifacts.{method}"),
            "cannot read bytes of a sealed (non-guest-readable) ArtifactRef",
        ));
    }
    if rec.taint_mask != 0 {
        tool_state.lock().unwrap().taint_mask |= rec.taint_mask;
    }
    Ok((rec, max_read))
}

fn fetch_readable_with_scan_and_latch(
    vm: &mut Vm,
    store: &Arc<Mutex<ArtifactStore>>,
    tool_state: &Arc<Mutex<ToolRuntimeState>>,
    id: OpaqueHandleId,
    method: &str,
) -> Result<(ArtifactHandleRecord, usize, usize), Value> {
    let (rec, max_read, max_scan) = {
        let st = store.lock().unwrap();
        let rec = st
            .get(id)
            .cloned()
            .ok_or_else(|| vm.make_type_error(&format!("artifacts.{method}: stale ArtifactRef")))?;
        (rec, st.max_read_bytes, st.max_scan_bytes)
    };
    if !rec.guest_readable {
        return Err(vm.make_cap_denied_error(
            "artifact_sealed",
            &format!("artifacts.{method}"),
            "cannot read bytes of a sealed (non-guest-readable) ArtifactRef",
        ));
    }
    if rec.taint_mask != 0 {
        tool_state.lock().unwrap().taint_mask |= rec.taint_mask;
    }
    Ok((rec, max_read, max_scan))
}

fn alloc_u8_array_from_slice(vm: &mut Vm, bytes: &[u8]) -> Result<Value, Value> {
    let len = bytes.len();
    let ab = alloc_array_buffer_from_box(vm, bytes.to_vec().into_boxed_slice())
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let r_ab = vm.push_root(Value::from_object(ab));
    let ab_live = vm.root_at(r_ab).as_ptr().unwrap();
    let ta = alloc_typed_array_view(vm, ibex_heap::TypedArrayKind::Uint8, ab_live, 0, len);
    vm.pop_roots(r_ab);
    match ta {
        Ok(ptr) => Ok(Value::from_object(ptr)),
        Err(_) => Err(vm.make_range_error("Out of memory")),
    }
}

fn inspect_guest_bytes_len(vm: &mut Vm, val: Value) -> Result<usize, Value> {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err(vm.make_type_error("artifacts.fromBytes: expected Uint8Array or ArrayBuffer"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return Err(vm.make_type_error("artifacts.fromBytes: detached TypedArray"));
            }
            Ok(ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta))
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                return Err(vm.make_type_error("artifacts.fromBytes: detached ArrayBuffer"));
            }
            Ok(ab.header.extra as usize)
        }
        _ => Err(vm.make_type_error("artifacts.fromBytes: expected Uint8Array or ArrayBuffer")),
    }
}

fn read_guest_bytes(vm: &mut Vm, val: Value) -> Result<Vec<u8>, Value> {
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return Err(vm.make_type_error("artifacts.fromBytes: expected Uint8Array or ArrayBuffer"));
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::TypedArray) => {
            let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
            if is_typed_array_detached(vm, ta) {
                return Err(vm.make_type_error("artifacts.fromBytes: detached TypedArray"));
            }
            let len = ibex_vm::typed_array::typed_array_effective_byte_len(vm, ta);
            if len == 0 {
                return Ok(Vec::new());
            }
            let out = unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(
                        ta.ept_handle,
                        ibex_heap::EPT_KIND_BUFFER,
                        ta.byte_offset as usize,
                        len,
                    )
                    .map(|s| s.to_vec())
            };
            out.ok_or_else(|| vm.make_type_error("artifacts.fromBytes: detached TypedArray"))
        }
        Some(CellKind::ArrayBuffer) => {
            let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
            if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                return Err(vm.make_type_error("artifacts.fromBytes: detached ArrayBuffer"));
            }
            let len = ab.header.extra as usize;
            if len == 0 {
                return Ok(Vec::new());
            }
            let out = unsafe {
                vm.heap
                    .ept
                    .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, len)
                    .map(|s| s.to_vec())
            };
            out.ok_or_else(|| vm.make_type_error("artifacts.fromBytes: detached ArrayBuffer"))
        }
        _ => Err(vm.make_type_error("artifacts.fromBytes: expected Uint8Array or ArrayBuffer")),
    }
}

fn read_opt_bounded_meta_string(
    vm: &mut Vm,
    val: Value,
    max_len: usize,
    field: &str,
) -> Result<Option<String>, Value> {
    if val.is_undefined() || val.is_null() {
        return Ok(None);
    }
    if !val.is_string() {
        return Err(vm.make_type_error(&format!("artifacts: {field} must be a string")));
    }
    let s = unsafe { heap_string_to_rust(&vm.heap, val.as_ptr().unwrap()) };
    if s.len() > max_len {
        return Err(vm.make_range_error(&format!(
            "artifacts: {field} exceeds maximum length ({max_len} bytes)"
        )));
    }
    if s.chars().any(|c| c.is_control()) {
        return Err(vm.make_type_error(&format!(
            "artifacts: {field} must not contain control characters"
        )));
    }
    Ok(Some(s))
}

fn map_json_scan_err(vm: &mut Vm, method: &str, err: JsonScanError) -> Value {
    match err {
        JsonScanError::OutOfFuel => Value::UNDEFINED,
        JsonScanError::InvalidJson(m) => {
            vm.make_type_error(&format!("artifacts.{method}: invalid JSON ({m})"))
        }
        JsonScanError::InvalidPointer(m) => {
            vm.make_type_error(&format!("artifacts.{method}: {m}"))
        }
        JsonScanError::NotFound(m) => vm.make_range_error(&format!("artifacts.{method}: {m}")),
        JsonScanError::TooLarge(m) => vm.make_range_error(&format!("artifacts.{method}: {m}")),
    }
}

/// Static ambient TypeScript declarations for `globalThis.artifacts`.
pub const ARTIFACTS_DTS_FRAGMENT: &str = r#"// Opaque Host Artifacts (installed)
declare interface ArtifactRef { readonly __brand: unique symbol; }
declare const artifacts: {
  isArtifact(val: unknown): val is ArtifactRef;
  meta(ref: ArtifactRef): { id: number; mediaType: string; label?: string; readable: boolean; tainted: boolean; byteLength?: number; sha256?: string };
  slice(ref: ArtifactRef, start?: number, end?: number): Uint8Array;
  text(ref: ArtifactRef, start?: number, end?: number): string;
  lines(ref: ArtifactRef, startLine?: number, maxLines?: number): { lines: string[]; truncated: boolean; scannedBytes: number };
  grep(ref: ArtifactRef, needle: string, maxMatches?: number, ignoreCase?: boolean): { matches: Array<{ line: number; text: string }>; truncated: boolean; scannedBytes: number };
  jsonOutline(ref: ArtifactRef, opts?: { maxDepth?: number; maxKeys?: number; maxSampleChars?: number }): Record<string, unknown>;
  jsonSelect(ref: ArtifactRef, pointer: string, opts?: { offset?: number; limit?: number; fields?: string[]; maxBytes?: number }): { value: unknown; totalLength?: number; truncated: boolean; scannedBytes: number };
  fromBytes(bytes: Uint8Array | ArrayBuffer, mediaType?: string, label?: string): ArtifactRef;
  fromText(text: string, mediaType?: string, label?: string): ArtifactRef;
};
"#;
