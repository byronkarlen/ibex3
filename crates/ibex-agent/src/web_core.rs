//! Opt-in `ibex-web-core` bootstrap, AOT pre-warmed prelude freezing, entropy isolation,
//! and static feature-gated ambient `.d.ts` fragments (`LLP 0016.001`).
//!
//! @ref LLP 0016.001#22-unified-opt-in-web-core-bootstrap--entropy-isolation-cratesibex-agentcargotoml-srcweb_corers — WebCoreProfile & unified realm bootstrap
//! @ref LLP 0016.001#23-aot-pre-warmed-prelude-modules-prelude_ibcs — AOT prelude transitive deep-freeze

use crate::driver::TurnDriver;
use crate::replay::sha256_hex;
use ibex_compile::{extract_module_dts, parse_dts_ibc_sha256_header};
use ibex_heap::{CellHeader, CellKind, ClosureCell, ObjectCell};
use ibex_seam::direct::{new_plain_object, set_plain_prop};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::object::{freeze_intrinsic, read_own_slot};
use ibex_vm::shape::PROP_ACCESSOR;
use ibex_vm::{ExternalNativeFn, Vm, VmError};
use std::collections::{BTreeMap, HashSet};

const BOOT_PRELUDE_FUEL_BUDGET: u64 = 5_000_000;

/// Opt-in Web Core surface enabled on an [`crate::AgentSandbox`] or [`crate::AgentSession`].
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct WebCoreProfile {
    /// WHATWG Tier 1: `URL`, `URLSearchParams`, `TextEncoder`, `TextDecoder`, `atob`, `btoa`,
    /// `DOMException`, `Event`, `EventTarget`, `AbortController`, `AbortSignal` (+ `AbortSignal.timeout`).
    pub tier1: bool,
    /// W3C Web Crypto (`crypto.getRandomValues`, `crypto.randomUUID`, `crypto.subtle`).
    /// Requires Cargo feature `subtle-crypto`.
    pub subtle_crypto: bool,
    /// WHATWG Compression Streams (`CompressionStream`, `DecompressionStream`) plus its
    /// Web Fetch data/streams prerequisite (`Blob`, `File`, `Headers`, `FormData`,
    /// `ReadableStream`, `WritableStream`, `TransformStream`, `Request`, `Response` — never `fetch`).
    /// Requires Cargo feature `compression`.
    pub compression: bool,
    /// By default (`false`), `crypto.getRandomValues` / `randomUUID` use OS cryptographic entropy
    /// isolated from deterministic `Math.random`. Set `true` ONLY for deterministic replay or
    /// reproducible test harnesses where seeded crypto output is explicitly desired.
    pub deterministic_crypto_rng: bool,
}

impl WebCoreProfile {
    pub fn any_enabled(&self) -> bool {
        self.tier1 || self.subtle_crypto || self.compression
    }

    /// Canonical fingerprint string folded into `CompileCache`, `Checkpoint`, and `ReplayBundle`.
    /// Stable API-surface fingerprint included in `CompileCacheKey` and replay `base_state_digest`.
    /// Intentionally excludes `deterministic_crypto_rng` because RNG source does not alter the
    /// installed JS API surface or bytecode, and offline replay feeds recorded RNG draws.
    pub fn fingerprint(&self) -> String {
        format!(
            "t1={},sc={},cmp={}",
            self.tier1 as u8, self.subtle_crypto as u8, self.compression as u8
        )
    }

    /// Human-readable enabled profile labels for `describe` and environment cards.
    pub fn labels(&self) -> Vec<String> {
        let mut out = Vec::new();
        if self.any_enabled() {
            out.push("web-core:tier1".to_owned());
        }
        if self.subtle_crypto {
            out.push("web-core:subtle-crypto".to_owned());
        }
        if self.compression {
            out.push("web-core:compression".to_owned());
            out.push("web-core:streams-data".to_owned());
        }
        out
    }

    /// Verify every requested feature was compiled into this binary.
    pub fn validate_features(&self) -> Result<(), String> {
        if self.tier1 && !cfg!(feature = "web-core") {
            return Err(
                "WebCoreProfile::tier1 requested, but ibex-agent was built without feature 'web-core'"
                    .into(),
            );
        }
        if self.subtle_crypto && !cfg!(feature = "subtle-crypto") {
            return Err(
                "WebCoreProfile::subtle_crypto requested, but ibex-agent was built without feature 'subtle-crypto'"
                    .into(),
            );
        }
        if self.compression && !cfg!(feature = "compression") {
            return Err(
                "WebCoreProfile::compression requested, but ibex-agent was built without feature 'compression'"
                    .into(),
            );
        }
        Ok(())
    }
}

/// Precompiled AOT `.ibc` helper module loaded once before `RealmTemplate` capture and
/// transitively deep-frozen onto `globalThis.prelude.<name>`.
///
/// Optionally carries a verified companion TypeScript `.d.ts` declaration sidecar (`LLP 0017.003 §2.2`).
///
/// @ref LLP 0017.003#22-two-tier-self-describing-preludemodule-web_corers-sessioninspectrs-binibex3-agentrs — two-tier self-describing PreludeModule
#[derive(Clone, Debug)]
pub struct PreludeModule {
    pub name: String,
    pub ibc_bytes: Vec<u8>,
    pub dts: Option<String>,
}

impl PreludeModule {
    pub fn new(name: impl Into<String>, ibc_bytes: Vec<u8>) -> Self {
        Self {
            name: name.into(),
            ibc_bytes,
            dts: None,
        }
    }

    pub fn with_dts(
        name: impl Into<String>,
        ibc_bytes: Vec<u8>,
        dts: impl Into<String>,
    ) -> Self {
        Self {
            name: name.into(),
            ibc_bytes,
            dts: Some(dts.into()),
        }
    }

    pub fn digest(&self) -> String {
        let ibc_hash = sha256_hex(&self.ibc_bytes);
        if let Some(ref dts) = self.dts {
            let combined = format!("{ibc_hash}:dts:{}", sha256_hex(dts.as_bytes()));
            sha256_hex(combined.as_bytes())
        } else {
            ibc_hash
        }
    }
}

/// Tier 1 inert runtime export metadata introspected directly from live `globalThis.prelude.<name>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreludeExportMeta {
    pub name: String,
    pub is_function: bool,
    pub arity: Option<u32>,
}

/// Live prelude module summary introspected inertly from `globalThis.prelude` on `new`,
/// `from_checkpoint`, and `rollback`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LivePreludeModuleMeta {
    pub name: String,
    pub exports: Vec<PreludeExportMeta>,
}

/// Single shared `VmConfig::external_natives` table for EVERY VM boot, template restore,
/// `IBS0` restore, `AgentPool` worker, and `ibex3-agent` session.
pub fn agent_external_natives(profile: &WebCoreProfile) -> Vec<(&'static str, ExternalNativeFn)> {
    let mut out: Vec<(&'static str, ExternalNativeFn)> = Vec::new();
    let (timer_name, timer_fn) = TurnDriver::external_native_entry();
    out.push((timer_name, timer_fn));
    #[cfg(feature = "web-core")]
    if profile.any_enabled() {
        out.extend(ibex_web_core::snapshot_natives());
    }
    #[cfg(not(feature = "web-core"))]
    let _ = profile;
    out
}

/// Install the requested [`WebCoreProfile`] onto `vm`. Must run BEFORE lockdown and template capture.
pub fn install_web_core(vm: &mut Vm, profile: &WebCoreProfile) -> Result<(), String> {
    profile.validate_features()?;
    if !profile.any_enabled() {
        return Ok(());
    }
    #[cfg(feature = "web-core")]
    {
        ibex_web_core::install(vm)
            .map_err(|e| format!("failed to install ibex-web-core tier1: {e}"))?;
        #[cfg(feature = "subtle-crypto")]
        if profile.subtle_crypto {
            ibex_web_core::install_subtle_crypto(vm)
                .map_err(|e| format!("failed to install ibex-web-core subtle-crypto: {e}"))?;
        }
        #[cfg(feature = "compression")]
        if profile.compression {
            ibex_web_core::install_compression(vm)
                .map_err(|e| format!("failed to install ibex-web-core compression: {e}"))?;
        }
    }
    #[cfg(not(feature = "web-core"))]
    let _ = vm;
    Ok(())
}

/// Apply full realm lockdown honoring both `profile` (`lockdown_web_core_with_options`) and
/// `freeze_global_this`.
pub fn lockdown_agent_realm(vm: &mut Vm, profile: &WebCoreProfile, freeze_global_this: bool) {
    #[cfg(feature = "web-core")]
    if profile.any_enabled() {
        ibex_web_core::lockdown_web_core_with_options(vm, freeze_global_this);
        return;
    }
    #[cfg(not(feature = "web-core"))]
    let _ = profile;
    vm.lockdown_intrinsics_with_options(freeze_global_this);
}

const RESERVED_PRELUDE_NAMES: &[&str] = &[
    "__proto__",
    "constructor",
    "prototype",
    "then",
    "toJSON",
    "valueOf",
    "toString",
    "tools",
    "artifacts",
    "prelude",
    "globalThis",
];

fn validate_prelude_name(name: &str) -> Result<(), String> {
    if name.is_empty() || name.starts_with('$') || name.starts_with("__ibex$") {
        return Err(format!("invalid prelude name '{name}'"));
    }
    if RESERVED_PRELUDE_NAMES.contains(&name) {
        return Err(format!("reserved prelude name '{name}'"));
    }
    let mut chars = name.chars();
    let first_ok = chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_');
    if !first_ok || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err(format!("invalid prelude identifier '{name}'"));
    }
    Ok(())
}

/// Execute precompiled AOT [`PreludeModule`]s under a bounded boot fuel budget, copy each
/// module's exports into a null-prototype object, transitively deep-freeze all reachable values,
/// and publish under frozen `globalThis.prelude`.
pub fn install_aot_preludes(vm: &mut Vm, preludes: &[PreludeModule]) -> Result<(), String> {
    if preludes.is_empty() {
        return Ok(());
    }
    let mut seen = HashSet::with_capacity(preludes.len());
    for p in preludes {
        validate_prelude_name(&p.name)?;
        if !seen.insert(p.name.as_str()) {
            return Err(format!("duplicate prelude module '{}'", p.name));
        }
    }

    let prev_fuel = vm.fuel_remaining();
    let prelude_root = alloc_null_proto_object(vm).map_err(|e| format!("prelude alloc: {e}"))?;
    let r_root = vm.push_root(prelude_root);

    for p in preludes {
        // Strict sidecar `.d.ts` pre-check (SHA-256 header binding + valid TS syntax) BEFORE execution.
        let expected_value_exports: Option<Vec<String>> = if let Some(ref dts_src) = p.dts {
            let parsed_sha = parse_dts_ibc_sha256_header(dts_src).map_err(|e| {
                vm.pop_roots(r_root);
                vm.set_fuel_budget(prev_fuel);
                format!("prelude '{}' .d.ts header error: {e}", p.name)
            })?;
            if let Some(bound_sha) = parsed_sha {
                let actual_sha = sha256_hex(&p.ibc_bytes);
                if bound_sha != actual_sha {
                    vm.pop_roots(r_root);
                    vm.set_fuel_budget(prev_fuel);
                    return Err(format!(
                        "prelude '{}' .d.ts drift: header ibex3-ibc-sha256 ({bound_sha}) does not match .ibc sha256 ({actual_sha})",
                        p.name
                    ));
                }
            }
            let parsed_dts = extract_module_dts(dts_src, &format!("{}.d.ts", p.name), None)
                .map_err(|e| {
                    vm.pop_roots(r_root);
                    vm.set_fuel_budget(prev_fuel);
                    format!("prelude '{}' .d.ts parse error: {e}", p.name)
                })?;
            Some(parsed_dts.value_export_names)
        } else {
            None
        };

        vm.set_fuel_budget(BOOT_PRELUDE_FUEL_BUDGET);
        let ns_val = vm.run_module(p.ibc_bytes.clone()).map_err(|e| {
            vm.pop_roots(r_root);
            vm.set_fuel_budget(prev_fuel);
            format!("prelude '{}' execution failed: {e}", p.name)
        })?;
        // Root `ns_val` IMMEDIATELY before `drain_microtasks()` so minor GC cannot relocate it!
        let r_ns = vm.push_root(ns_val);
        if !vm.roots.microtasks.is_empty() {
            vm.drain_microtasks().map_err(|e| {
                vm.pop_roots(r_root);
                vm.set_fuel_budget(prev_fuel);
                format!("prelude '{}' microtasks failed: {e}", p.name)
            })?;
        }
        if !vm.roots.microtasks.is_empty() || !vm.abort_hooks.is_empty() {
            vm.pop_roots(r_root);
            vm.set_fuel_budget(prev_fuel);
            return Err(format!(
                "prelude '{}' left non-quiescent microtasks or open native resources",
                p.name
            ));
        }

        // Copy own enumerable exports off the module namespace into a null-prototype object
        // (never calling Object.freeze directly on an ESM module namespace!) and deep-freeze.
        let live_ns = vm.root_at(r_ns);
        let frozen_mod = copy_exports_to_null_proto(vm, live_ns).map_err(|e| {
            vm.pop_roots(r_root);
            vm.set_fuel_budget(prev_fuel);
            format!("prelude '{}' export freeze failed: {e}", p.name)
        })?;
        vm.pop_roots(r_ns);
        let r_mod = vm.push_root(frozen_mod);
        deep_freeze_value(vm, frozen_mod);

        // Verify every value export declared in the `.d.ts` sidecar actually exists on the live
        // frozen module object (catches stale/renamed sidecars even without SHA-256 headers!).
        if let Some(ref declared) = expected_value_exports {
            let live_mod = vm.root_at(r_mod);
            let actual: HashSet<String> = introspect_prelude_module_exports(vm, live_mod)
                .into_iter()
                .map(|e| e.name)
                .collect();
            for sym in declared {
                if !actual.contains(sym) {
                    vm.pop_roots(r_root);
                    vm.set_fuel_budget(prev_fuel);
                    return Err(format!(
                        "prelude '{}' .d.ts drift: declared value export '{}' not found on live prelude.{}",
                        p.name, sym, p.name
                    ));
                }
            }
        }

        let live_root = vm.root_at(r_root);
        let live_mod = vm.root_at(r_mod);
        if set_plain_prop(vm, live_root, &p.name, live_mod).is_err() {
            vm.pop_roots(r_root);
            vm.set_fuel_budget(prev_fuel);
            return Err("out of memory publishing prelude".into());
        }
        vm.pop_roots(r_mod);
    }

    let live_root = vm.root_at(r_root);
    if let Some(ptr) = live_root.as_ptr() {
        freeze_intrinsic(vm, ptr);
    }
    let live_root = vm.root_at(r_root);
    let set_res = vm.set_global("prelude", live_root);
    vm.pop_roots(r_root);
    vm.set_fuel_budget(prev_fuel);
    set_res.map_err(|e| format!("failed to install globalThis.prelude: {e}"))
}

/// Allocate an ordinary empty `ObjectCell` with `null` prototype.
pub fn alloc_null_proto_object(vm: &mut Vm) -> Result<Value, VmError> {
    let obj = new_plain_object(vm, 0).map_err(|_| VmError::OutOfMemory)?;
    if let Some(ptr) = obj.as_ptr() {
        unsafe {
            let cell = vm.heap.ptr_to_raw(ptr) as *mut ObjectCell;
            (*cell).proto = HeapPtr32::NULL;
        }
    }
    Ok(obj)
}

fn copy_exports_to_null_proto(vm: &mut Vm, ns_val: Value) -> Result<Value, VmError> {
    // Root `ns_val` BEFORE `alloc_null_proto_object(vm)` so GC cannot relocate `ns_val`!
    let r_ns = vm.push_root(ns_val);
    let dst = match alloc_null_proto_object(vm) {
        Ok(d) => d,
        Err(e) => {
            vm.pop_roots(r_ns);
            return Err(e);
        }
    };
    let r_dst = vm.push_root(dst);
    let live_ns_initial = vm.root_at(r_ns);
    if let Some(ns_ptr) = live_ns_initial.as_ptr().filter(|_| live_ns_initial.is_object()) {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ns_ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object) {
            let shape_id = hdr.extra;
            let keys: Vec<(u32, String)> = vm
                .shapes
                .own_keys_in_order(shape_id)
                .into_iter()
                .filter_map(|(atom, _)| {
                    if (atom as usize) < vm.roots.atoms.cells.len() {
                        let s = vm.roots.atoms.get_str(atom).to_owned();
                        if !s.starts_with("__") {
                            return Some((atom, s));
                        }
                    }
                    None
                })
                .collect();
            for (atom, key_name) in keys {
                let live_ns = vm.root_at(r_ns);
                let val = ibex_vm::object::get_prop_by_atom(vm, live_ns, atom);
                let live_dst = vm.root_at(r_dst);
                if set_plain_prop(vm, live_dst, &key_name, val).is_err() {
                    vm.pop_roots(r_ns);
                    return Err(VmError::OutOfMemory);
                }
            }
        }
    }
    let out = vm.root_at(r_dst);
    vm.pop_roots(r_ns);
    Ok(out)
}

/// Transitive deep-freeze walker for prelude exports (freezing nested objects, functions, and
/// their `.prototype` objects up to a safe cycle-guarded traversal bound).
fn deep_freeze_value(vm: &mut Vm, root: Value) {
    let mut visited: HashSet<u32> = HashSet::new();
    let mut stack: Vec<Value> = vec![root];
    let mut steps = 0usize;
    while let Some(v) = stack.pop() {
        if steps >= 4096 {
            break;
        }
        let Some(ptr) = v.as_ptr().filter(|_| v.is_object()) else {
            continue;
        };
        if ptr.is_null() || !visited.insert(ptr.raw()) {
            continue;
        }
        steps += 1;
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Object) => {
                let shape_id = hdr.extra;
                let prop_vals: Vec<Value> = vm
                    .shapes
                    .own_keys_in_order(shape_id)
                    .into_iter()
                    .filter_map(|(atom, desc)| {
                        if (desc.attrs & ibex_vm::shape::PROP_ACCESSOR) != 0 {
                            None
                        } else {
                            Some(ibex_vm::object::get_prop_by_atom(vm, v, atom))
                        }
                    })
                    .collect();
                freeze_intrinsic(vm, ptr);
                stack.extend(prop_vals);
            }
            Some(CellKind::Array) => {
                let len = ibex_vm::object::array_len(vm, ptr) as usize;
                for i in 0..len.min(1024) {
                    let elem = ibex_vm::object::array_get(vm, ptr, i);
                    if elem.is_object() {
                        stack.push(elem);
                    }
                }
                freeze_intrinsic(vm, ptr);
            }
            Some(CellKind::Closure | CellKind::NativeFn) => {
                let proto_val = ibex_vm::object::get_prop_by_atom(vm, v, vm.wk.prototype);
                if proto_val.is_object() {
                    stack.push(proto_val);
                }
                freeze_intrinsic(vm, ptr);
            }
            _ => {}
        }
    }
}

/// Inertly inspect live `globalThis.prelude` on `vm` (zero JS execution, never invokes getters).
/// Refreshed on `AgentSession::new`, `from_checkpoint`, and `rollback` (`LLP 0017.003 §2.2`).
pub fn introspect_live_preludes(vm: &Vm) -> Vec<LivePreludeModuleMeta> {
    let g_ptr = vm.roots.intrinsics.global_obj;
    if g_ptr.is_null() {
        return Vec::new();
    }
    let g_sh = unsafe { (*(vm.heap.ptr_to_raw(g_ptr) as *const ObjectCell)).header.extra };
    let mut prelude_val = None;
    for (atom, desc) in vm.shapes.own_keys_in_order(g_sh) {
        if (desc.attrs & PROP_ACCESSOR) != 0 {
            continue;
        }
        if (atom as usize) < vm.roots.atoms.cells.len()
            && !vm.roots.atoms.is_hidden_atom(atom)
            && vm.roots.atoms.get_str(atom) == "prelude"
        {
            prelude_val = Some(read_own_slot(vm, g_ptr, desc.slot));
            break;
        }
    }
    let Some(p_val) = prelude_val else {
        return Vec::new();
    };
    let Some(p_ptr) = p_val.as_ptr().filter(|_| p_val.is_object()) else {
        return Vec::new();
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(p_ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return Vec::new();
    }
    let mut modules = Vec::new();
    for (atom, desc) in vm.shapes.own_keys_in_order(hdr.extra) {
        if (desc.attrs & PROP_ACCESSOR) != 0 {
            continue;
        }
        if (atom as usize) >= vm.roots.atoms.cells.len() || vm.roots.atoms.is_hidden_atom(atom) {
            continue;
        }
        let mod_name = vm.roots.atoms.get_str(atom).to_owned();
        let mod_val = read_own_slot(vm, p_ptr, desc.slot);
        let exports = introspect_prelude_module_exports(vm, mod_val);
        modules.push(LivePreludeModuleMeta {
            name: mod_name,
            exports,
        });
    }
    modules
}

fn introspect_prelude_module_exports(vm: &Vm, mod_val: Value) -> Vec<PreludeExportMeta> {
    let Some(ptr) = mod_val.as_ptr().filter(|_| mod_val.is_object()) else {
        return Vec::new();
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (atom, desc) in vm.shapes.own_keys_in_order(hdr.extra) {
        if (desc.attrs & PROP_ACCESSOR) != 0 {
            continue;
        }
        if (atom as usize) >= vm.roots.atoms.cells.len() || vm.roots.atoms.is_hidden_atom(atom) {
            continue;
        }
        let name = vm.roots.atoms.get_str(atom).to_owned();
        let val = read_own_slot(vm, ptr, desc.slot);
        let (is_function, arity) = match val.as_ptr().filter(|_| val.is_object()) {
            Some(vptr) => {
                let vhdr = unsafe { *(vm.heap.ptr_to_raw(vptr) as *const CellHeader) };
                match vhdr.kind() {
                    Some(CellKind::Closure) => {
                        let c = unsafe { &*(vm.heap.ptr_to_raw(vptr) as *const ClosureCell) };
                        let arity = vm
                            .modules
                            .get(c.module_id as usize)
                            .and_then(|m| m.func_metas.get(c.header.extra as usize))
                            .map(|f| f.num_params as u32);
                        (true, arity)
                    }
                    Some(CellKind::NativeFn) => (true, None),
                    _ => (false, None),
                }
            }
            None => (false, None),
        };
        out.push(PreludeExportMeta {
            name,
            is_function,
            arity,
        });
    }
    out
}

/// Emit syntactically valid TypeScript `declare namespace prelude { namespace <name> { ... } }`
/// combining verified Tier 2 `.d.ts` sidecars with live Tier 1 runtime exports (`LLP 0017.003 §2.2`).
pub fn emit_preludes_dts(live: &[LivePreludeModuleMeta], configs: &[PreludeModule]) -> String {
    if live.is_empty() {
        return String::new();
    }
    let sidecars: BTreeMap<&str, &str> = configs
        .iter()
        .filter_map(|p| p.dts.as_deref().map(|d| (p.name.as_str(), d)))
        .collect();
    let mut out = String::from("// AOT Preludes (installed on globalThis.prelude)\ndeclare namespace prelude {\n");
    for m in live {
        out.push_str(&format!("  namespace {} {{\n", m.name));
        if let Some(dts) = sidecars.get(m.name.as_str()) {
            let mut described: HashSet<String> = HashSet::new();
            if let Ok(parsed) = extract_module_dts(dts, &format!("{}.d.ts", m.name), None) {
                for v in parsed.value_export_names {
                    described.insert(v);
                }
            }
            for line in dts.lines() {
                let trimmed = line.trim();
                if trimmed.is_empty()
                    || trimmed.starts_with("// ibex3-ibc-sha256:")
                    || trimmed.starts_with("import ")
                    || trimmed.starts_with("declare global")
                    || trimmed.starts_with("export default ")
                {
                    continue;
                }
                // Strip nested `declare ` keywords inside ambient `declare namespace`!
                let cleaned = trimmed
                    .strip_prefix("export declare ")
                    .map(|r| format!("export {r}"))
                    .or_else(|| trimmed.strip_prefix("declare ").map(str::to_owned))
                    .unwrap_or_else(|| line.to_owned());
                out.push_str("    ");
                out.push_str(&cleaned);
                out.push('\n');
            }
            // Emit fallback declarations for any live runtime export missing from the sidecar!
            for exp in &m.exports {
                if described.contains(&exp.name) || !is_valid_ts_namespace_member(&exp.name) {
                    continue;
                }
                if exp.is_function {
                    out.push_str(&format!(
                        "    export function {}(...args: unknown[]): unknown;\n",
                        exp.name
                    ));
                } else {
                    out.push_str(&format!("    export const {}: unknown;\n", exp.name));
                }
            }
        } else {
            for exp in &m.exports {
                if !is_valid_ts_namespace_member(&exp.name) {
                    continue;
                }
                if exp.is_function {
                    out.push_str(&format!(
                        "    export function {}(...args: unknown[]): unknown;\n",
                        exp.name
                    ));
                } else {
                    out.push_str(&format!("    export const {}: unknown;\n", exp.name));
                }
            }
        }
        out.push_str("  }\n");
    }
    out.push_str("}\n");
    out
}

fn is_valid_ts_namespace_member(name: &str) -> bool {
    if name.is_empty() || name == "default" {
        return false;
    }
    let mut chars = name.chars();
    let first_ok = chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$');
    first_ok && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '$')
}

/// Static AOT-authored TypeScript ambient declarations concatenated strictly for enabled profiles.
pub fn web_core_dts_fragment(profile: &WebCoreProfile) -> String {
    if !profile.any_enabled() {
        return String::new();
    }
    let mut out = String::new();
    out.push_str(WEB_CORE_TIER1_DTS);
    if profile.subtle_crypto {
        out.push_str(WEB_CORE_CRYPTO_DTS);
    }
    if profile.compression {
        out.push_str(WEB_CORE_COMPRESSION_DTS);
    }
    out
}

const WEB_CORE_TIER1_DTS: &str = r#"// Web Core Tier 1 (installed; note: globalThis.fetch is NOT installed)
declare class URL {
  constructor(url: string, base?: string | URL);
  href: string; origin: string; protocol: string; username: string; password: string;
  host: string; hostname: string; port: string; pathname: string; search: string; hash: string;
  readonly searchParams: URLSearchParams;
  toString(): string; toJSON(): string;
}
declare class URLSearchParams {
  constructor(init?: string | string[][] | Record<string, string> | URLSearchParams);
  append(name: string, value: string): void; delete(name: string): void;
  get(name: string): string | null; getAll(name: string): string[]; has(name: string): boolean;
  set(name: string, value: string): void; sort(): void; toString(): string;
  entries(): IterableIterator<[string, string]>; keys(): IterableIterator<string>; values(): IterableIterator<string>;
}
declare class TextEncoder { readonly encoding: string; encode(input?: string): Uint8Array; }
declare class TextDecoder {
  constructor(label?: string, options?: { fatal?: boolean; ignoreBOM?: boolean });
  readonly encoding: string; decode(input?: ArrayBufferView | ArrayBuffer): string;
}
declare function atob(data: string): string;
declare function btoa(data: string): string;
declare class DOMException extends Error { constructor(message?: string, name?: string); readonly code: number; }
declare class Event { constructor(type: string, init?: { bubbles?: boolean; cancelable?: boolean }); readonly type: string; }
declare class EventTarget {
  addEventListener(type: string, cb: (ev: Event) => void): void;
  removeEventListener(type: string, cb: (ev: Event) => void): void;
  dispatchEvent(ev: Event): boolean;
}
declare class AbortSignal extends EventTarget {
  readonly aborted: boolean; readonly reason: unknown;
  throwIfAborted(): void;
  static abort(reason?: unknown): AbortSignal;
  static timeout(ms: number): AbortSignal;
  static any(signals: AbortSignal[]): AbortSignal;
}
declare class AbortController { readonly signal: AbortSignal; abort(reason?: unknown): void; }
"#;

const WEB_CORE_CRYPTO_DTS: &str = r#"// Web Crypto (installed)
declare const crypto: {
  getRandomValues<T extends ArrayBufferView>(array: T): T;
  randomUUID(): string;
  readonly subtle: {
    digest(algorithm: string | { name: string }, data: BufferSource): Promise<ArrayBuffer>;
    importKey(format: string, keyData: unknown, algorithm: unknown, extractable: boolean, usages: string[]): Promise<unknown>;
    exportKey(format: string, key: unknown): Promise<ArrayBuffer | Record<string, unknown>>;
    generateKey(algorithm: unknown, extractable: boolean, usages: string[]): Promise<unknown>;
    sign(algorithm: unknown, key: unknown, data: BufferSource): Promise<ArrayBuffer>;
    verify(algorithm: unknown, key: unknown, signature: BufferSource, data: BufferSource): Promise<boolean>;
    encrypt(algorithm: unknown, key: unknown, data: BufferSource): Promise<ArrayBuffer>;
    decrypt(algorithm: unknown, key: unknown, data: BufferSource): Promise<ArrayBuffer>;
    deriveBits(algorithm: unknown, baseKey: unknown, length: number): Promise<ArrayBuffer>;
    deriveKey(algorithm: unknown, baseKey: unknown, derivedKeyType: unknown, extractable: boolean, usages: string[]): Promise<unknown>;
  };
};
"#;

const WEB_CORE_COMPRESSION_DTS: &str = r#"// Compression Streams & Web Fetch Data/Streams (installed; globalThis.fetch is NOT installed)
declare class Blob { constructor(parts?: unknown[], opts?: { type?: string }); readonly size: number; readonly type: string; text(): Promise<string>; arrayBuffer(): Promise<ArrayBuffer>; bytes(): Promise<Uint8Array>; }
declare class File extends Blob { constructor(parts: unknown[], name: string, opts?: { type?: string; lastModified?: number }); readonly name: string; readonly lastModified: number; }
declare class Headers { constructor(init?: unknown); get(name: string): string | null; set(name: string, value: string): void; has(name: string): boolean; delete(name: string): void; }
declare class FormData { append(name: string, value: string | Blob): void; get(name: string): string | File | null; has(name: string): boolean; }
declare class ReadableStream<R = unknown> { getReader(): { read(): Promise<{ done: boolean; value?: R }> }; pipeThrough<T>(t: { readable: ReadableStream<T>; writable: WritableStream<R> }): ReadableStream<T>; }
declare class WritableStream<W = unknown> { getWriter(): { write(chunk: W): Promise<void>; close(): Promise<void>; abort(reason?: unknown): Promise<void> }; }
declare class TransformStream<I = unknown, O = unknown> { readonly readable: ReadableStream<O>; readonly writable: WritableStream<I>; }
declare class CompressionStream extends TransformStream<BufferSource, Uint8Array> { constructor(format: "gzip" | "deflate" | "deflate-raw"); }
declare class DecompressionStream extends TransformStream<BufferSource, Uint8Array> { constructor(format: "gzip" | "deflate" | "deflate-raw"); }
"#;
