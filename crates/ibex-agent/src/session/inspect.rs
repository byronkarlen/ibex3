//! Live-realm global/prototype-chain enumeration, inert hidden-class TypeScript type printing,
//! live prelude inspection, `bindings()`, `emit_dts*()`, and 0-fuel `check()` extracted from
//! `session/mod.rs` (`LLP 0017.002`, `LLP 0017.003`).
//!
//! @ref LLP 0017.002#21-live-realm-anchored-unbound-value-identifier-check-preflight-sessioninspectrs — live globalThis + prototype chain enumerator
//! @ref LLP 0017.002#24-inert-hidden-class-dts-confidentiality-safe-observed-resultshape--safe-resultschema-gate — inert purely-structural TS type printer

use super::*;
use crate::artifacts::ARTIFACT_HANDLE_TAG;
use crate::json::is_simple_ts_key;
use crate::web_core::emit_preludes_dts;
use ibex_vm::array::{array_get, array_len};

/// Walk `globalThis` and its entire prototype chain (`Object.prototype`, etc.) inertly,
/// collecting ALL own string property keys (both enumerable and non-enumerable, excluding
/// internal hidden atoms). Used to anchor `E_UNBOUND_IDENT` with zero drift (`LLP 0017.002 §2.1`).
pub fn enumerate_global_chain(vm: &Vm) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut cur = vm.roots.intrinsics.global_obj;
    let mut seen: HashSet<u32> = HashSet::new();
    let mut hops = 0usize;
    while !cur.is_null() && hops < 64 && seen.insert(cur.raw()) {
        hops += 1;
        let hdr = unsafe { *(vm.heap.ptr_to_raw(cur) as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Object) {
            break;
        }
        let sh = hdr.extra;
        for (atom, _desc) in vm.shapes.own_keys_in_order(sh) {
            if (atom as usize) >= vm.roots.atoms.cells.len() {
                continue;
            }
            if vm.roots.atoms.is_hidden_atom(atom) {
                continue;
            }
            let s = vm.roots.atoms.get_str(atom);
            if !s.is_empty() && !s.starts_with("__ibex$") {
                names.insert(s.to_owned());
            }
        }
        cur = unsafe { (*(vm.heap.ptr_to_raw(cur) as *const ObjectCell)).proto };
    }
    names
}

/// Purely structural, inert TypeScript type printer for a live JS [`Value`] (`LLP 0017.002 §2.4`).
///
/// Hard guarantees:
/// - NEVER emits raw scalar values (strings, numbers, booleans) — safe from data leakage.
/// - NEVER invokes getters, Proxies, `toJSON`, or allocates on the VM heap.
/// - Capped at 12 own enumerable data properties per object, depth `<= 2`, and O(1) element-0
///   sampling for arrays.
pub fn infer_ts_type_of_js(
    vm: &Vm,
    val: Value,
    brand: Option<OpaqueHandleBrand>,
    depth: usize,
) -> String {
    let mut seen = HashSet::new();
    infer_ts_type_of_js_inner(vm, val, brand, depth, &mut seen)
}

fn infer_ts_type_of_js_inner(
    vm: &Vm,
    val: Value,
    brand: Option<OpaqueHandleBrand>,
    depth: usize,
    seen: &mut HashSet<u32>,
) -> String {
    if val.is_undefined() {
        return "undefined".to_owned();
    }
    if val.is_null() {
        return "null".to_owned();
    }
    if val.as_bool().is_some() {
        return "boolean".to_owned();
    }
    if val.as_f64().is_some() {
        return "number".to_owned();
    }
    if val.is_string() {
        return "string".to_owned();
    }
    let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
        return "unknown".to_owned();
    };
    if let Some(b) = brand
        && read_opaque_handle_js(vm, b, val, Some(ARTIFACT_HANDLE_TAG)).is_ok()
    {
        return "ArtifactRef".to_owned();
    }
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    match hdr.kind() {
        Some(CellKind::BigInt) => "bigint".to_owned(),
        Some(CellKind::TypedArray) => "Uint8Array".to_owned(),
        Some(CellKind::ArrayBuffer) => "ArrayBuffer".to_owned(),
        Some(CellKind::Closure | CellKind::NativeFn) => "(...args: unknown[]) => unknown".to_owned(),
        Some(CellKind::Promise) => "Promise<unknown>".to_owned(),
        Some(CellKind::RegExp) => "RegExp".to_owned(),
        Some(CellKind::Map) => "Map<unknown, unknown>".to_owned(),
        Some(CellKind::Set) => "Set<unknown>".to_owned(),
        Some(CellKind::Array) => {
            let len = array_len(vm, ptr);
            if len == 0 {
                return "unknown[]".to_owned();
            }
            if depth >= 2 || !seen.insert(ptr.raw()) {
                return format!("unknown[] /* len={len} */");
            }
            let first = array_get(vm, ptr, 0);
            let elem_ty = infer_ts_type_of_js_inner(vm, first, brand, depth + 1, seen);
            seen.remove(&ptr.raw());
            format!("Array<{elem_ty}> /* len={len} */")
        }
        Some(CellKind::Object) => {
            if depth >= 2 || !seen.insert(ptr.raw()) {
                return "Record<string, unknown>".to_owned();
            }
            let sh = hdr.extra;
            let keys = vm.shapes.own_keys_in_order(sh);
            let mut parts: Vec<String> = Vec::new();
            let mut has_more = false;
            let mut total_enum = 0usize;
            for (atom, desc) in keys {
                if (desc.attrs & PROP_ENUMERABLE) == 0 || (desc.attrs & PROP_ACCESSOR) != 0 {
                    continue;
                }
                if (atom as usize) >= vm.roots.atoms.cells.len()
                    || vm.roots.atoms.is_hidden_atom(atom)
                {
                    continue;
                }
                total_enum += 1;
                if parts.len() >= 12 {
                    has_more = true;
                    break;
                }
                let raw_key = vm.roots.atoms.get_str(atom);
                let key = truncate_ts_key(raw_key, 64);
                let prop_val = read_own_slot(vm, ptr, desc.slot);
                let prop_ty = infer_ts_type_of_js_inner(vm, prop_val, brand, depth + 1, seen);
                if is_simple_ts_key(key) {
                    parts.push(format!("{key}: {prop_ty}"));
                } else {
                    let mut q = String::new();
                    crate::json::write_json_str(&mut q, key);
                    parts.push(format!("{q}: {prop_ty}"));
                }
            }
            seen.remove(&ptr.raw());
            if total_enum == 0 {
                "{}".to_owned()
            } else {
                if has_more {
                    parts.push("/* +more */".to_owned());
                }
                format!("{{ {} }}", parts.join("; "))
            }
        }
        _ => "unknown".to_owned(),
    }
}

impl AgentSession {
    /// Emit complete ambient TypeScript declarations for tools, enabled Web Core profiles,
    /// `globalThis.artifacts`, live AOT preludes (`declare namespace prelude { ... }`),
    /// persisted session bindings (`declare const/let ...`), and workspace module signatures.
    pub fn emit_dts(&self) -> String {
        let mut s = self.registry.emit_dts(&self.vm);
        self.append_ambient_dts(&mut s);
        s
    }

    pub fn emit_dts_filtered(
        &self,
        prefix: Option<&str>,
        max_bytes: Option<usize>,
        compact: bool,
        visible_filter: Option<&BTreeSet<String>>,
    ) -> String {
        let mut s =
            self.registry
                .emit_dts_filtered(&self.vm, prefix, max_bytes, compact, visible_filter);
        if prefix.is_none() && visible_filter.is_none() && !compact {
            self.append_ambient_dts_bounded(&mut s, max_bytes);
        }
        s
    }

    fn append_ambient_dts(&self, s: &mut String) {
        self.append_ambient_dts_bounded(s, None);
    }

    fn append_ambient_dts_bounded(&self, s: &mut String, max_bytes: Option<usize>) {
        // Append only complete ambient sections so `max_bytes` NEVER cuts mid-namespace!
        let sections = [
            web_core_dts_fragment(&self.config.web_core),
            ARTIFACTS_DTS_FRAGMENT.to_owned(),
            emit_preludes_dts(&self.live_preludes, &self.config.prelude_ibcs),
            self.emit_session_bindings_dts(),
            self.workspace.emit_export_summaries(4096),
        ];
        for sec in sections {
            if sec.is_empty() {
                continue;
            }
            if let Some(cap) = max_bytes
                && s.len().saturating_add(sec.len()).saturating_add(1) > cap
            {
                continue;
            }
            s.push('\n');
            s.push_str(&sec);
        }
    }

    fn emit_session_bindings_dts(&self) -> String {
        if !self.stateful_session || self.vm.heap.is_corrupt() {
            return String::new();
        }
        let summaries = self.bindings_inert();
        if summaries.is_empty() {
            return String::new();
        }
        let mut out = String::from("// Persisted session bindings\n");
        for b in summaries {
            let kw = if b.is_const { "const" } else { "let" };
            out.push_str(&format!("declare {kw} {}: {};\n", b.name, b.inferred_ts_type));
        }
        out
    }

    pub fn environment_card(&self) -> String {
        let allowed = self.tool_state.lock().unwrap().allowed_tools.clone();
        let metas = self.registry.metas();
        let ws_paths = self.workspace.paths();
        build_environment_card(
            self.config.is_typescript,
            self.stateful_session,
            &self.config.web_core,
            self.config.max_heap_bytes,
            self.config.fuel_budget,
            &metas,
            allowed.as_ref(),
            &ws_paths,
            !self.live_preludes.is_empty() || !self.config.prelude_ibcs.is_empty(),
        )
    }

    /// Inert inspection of all persisted session bindings in `__ibex$scope` (`LLP 0016.000 §2.3`,
    /// `LLP 0017.002 §2.4`). Never runs getters, Proxies, or `toJSON`.
    pub fn bindings(&mut self) -> Vec<SessionBindingSummary> {
        self.bindings_inert()
    }

    /// Read-only inert inspection of `__ibex$scope` (does not require `&mut self`).
    pub fn bindings_inert(&self) -> Vec<SessionBindingSummary> {
        if self.vm.heap.is_corrupt() {
            return Vec::new();
        }
        let Some(scope_ptr) = find_session_scope_ptr_readonly(&self.vm) else {
            return Vec::new();
        };
        let taint_mask = self.taint_mask();
        let redact_shapes = taint_mask != 0
            && ((self.config.redaction.is_tainted(taint_mask)
                && self.config.redaction.redact_result)
                || !self.config.record_tainted_outputs);
        let sh = unsafe { (*(self.vm.heap.ptr_to_raw(scope_ptr) as *const ObjectCell)).header.extra };
        let mut out = Vec::new();
        for (atom, desc) in self.vm.shapes.own_keys_in_order(sh) {
            if (desc.attrs & PROP_ENUMERABLE) == 0 || (desc.attrs & PROP_ACCESSOR) != 0 {
                continue;
            }
            if (atom as usize) >= self.vm.roots.atoms.cells.len()
                || self.vm.roots.atoms.is_hidden_atom(atom)
            {
                continue;
            }
            let name = self.vm.roots.atoms.get_str(atom).to_owned();
            let cell_val = read_own_slot(&self.vm, scope_ptr, desc.slot);
            let (inner_val, is_const) = extract_scope_cell_inert(&self.vm, cell_val);
            let (summary, inferred_ts_type) = if redact_shapes {
                (
                    self.config.redaction.placeholder.clone(),
                    "unknown /* redacted */".to_owned(),
                )
            } else {
                (
                    summarize_value_shape(&self.vm, inner_val, 256),
                    infer_ts_type_of_js(&self.vm, inner_val, Some(self.artifact_brand), 0),
                )
            };
            out.push(SessionBindingSummary {
                name,
                is_const,
                summary,
                inferred_ts_type,
            });
        }
        out.sort_by(|a, b| a.name.cmp(&b.name));
        out
    }

    /// Zero-fuel static check (`compile + manifest + pre-flight + declaredBindings`) without
    /// mutating the VM, session bindings, or `prepared_turns` (`LLP 0017.002 §2.3`).
    pub fn check(&mut self, source: &str, filename: &str) -> crate::sandbox::CheckReport {
        // Only refresh dynamic globalThis names when untainted (or error redaction is disabled),
        // preventing tainted runtime global property keys from surfacing in spelling suggestions!
        let taint = self.taint_mask();
        let redact_tainted =
            self.config.redaction.redact_errors && self.config.redaction.is_tainted(taint);
        if !self.config.freeze_global_this && !redact_tainted {
            self.global_env_names = Arc::new(enumerate_global_chain(&self.vm));
        }
        match self.compile_or_cached(source, filename) {
            Ok(compiled) => crate::sandbox::CheckReport {
                ok: true,
                manifest: Some(compiled.manifest),
                preflight_diagnostics: compiled.preflight_diagnostics,
                compile_diagnostics: Vec::new(),
                declared_bindings: compiled.declared_bindings,
                error: None,
            },
            Err(err) => {
                let msg = err.to_string();
                let preflight_diagnostics = extract_preflight_from_compile_diags(&err.diagnostics);
                crate::sandbox::CheckReport {
                    ok: false,
                    manifest: None,
                    preflight_diagnostics,
                    compile_diagnostics: err.diagnostics,
                    declared_bindings: Vec::new(),
                    error: Some(msg),
                }
            }
        }
    }

    /// Live Tier 1 prelude export metadata introspected from `globalThis.prelude`.
    pub fn live_preludes(&self) -> &[crate::web_core::LivePreludeModuleMeta] {
        &self.live_preludes
    }
}

fn truncate_ts_key(s: &str, max_bytes: usize) -> &str {
    if s.len() <= max_bytes {
        return s;
    }
    let mut cut = max_bytes;
    while cut > 0 && !s.is_char_boundary(cut) {
        cut -= 1;
    }
    &s[..cut]
}

fn find_session_scope_ptr_readonly(vm: &Vm) -> Option<ibex_value::HeapPtr32> {
    let cont = vm.web_slot(crate::artifacts::AGENT_REALM_SLOT);
    let cont_ptr = cont.as_ptr().filter(|_| cont.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(cont_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return None;
    }
    for (atom, desc) in vm.shapes.own_keys_in_order(hdr.extra) {
        if (desc.attrs & PROP_ACCESSOR) != 0 {
            continue;
        }
        if (atom as usize) < vm.roots.atoms.cells.len()
            && !vm.roots.atoms.is_hidden_atom(atom)
            && vm.roots.atoms.get_str(atom) == "scope"
        {
            let v = read_own_slot(vm, cont_ptr, desc.slot);
            return v.as_ptr().filter(|_| v.is_object());
        }
    }
    None
}
