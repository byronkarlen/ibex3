//! Compile-time capability manifest collection, package import-edge policy (`PackagePolicy`),
//! per-package `exact:*` virtual capability module lowering, and `inject_globals` mapping.
//!
//! @ref LLP 0006.004#6-ota-safe-only-pay-for-what-you-use-versioned-native-profiles--ibc-requires — static .ibc requires & capability manifest
//! @ref LLP 0006.005#2-compile-time-lexical-capability-binding--package-import-policy — per-package lexical capability binding & import-edge policy

use std::collections::{HashMap, HashSet};

use ibex_bc::{
    CapManifest, FuncBuild, ModuleBuilder, Opcode, PROFILE_CRYPTO, PROFILE_FETCH, PROFILE_FS,
    PROFILE_INTL, PROFILE_WEB_CORE, PROFILE_WS,
};

use crate::{
    CompileError, Result, class::BUILTIN_HOST_CAP_RESOLVE, debug_info::LineIndex, ir::Ir,
    package_policy_core::{
        check_capability_decision, check_import_edge_decision,
        check_relative_confinement_decision, is_relative_specifier_bytes,
    },
    pool::Pools,
};

/// Build-time package-to-package import-edge and capability grant policy (`LLP 0006.005`).
#[derive(Clone, Debug, Default)]
pub struct PackagePolicy {
    /// Map of `importer_package_id -> allowed target package_ids`.
    /// Same-package imports (`importer == target`) are always permitted.
    pub allowed_imports: HashMap<String, HashSet<String>>,
    /// Map of `package_id -> allowed virtual capability specifiers` (e.g. `"exact:http"`).
    pub allowed_capabilities: HashMap<String, HashSet<String>>,
    /// When true, any cross-package import not explicitly listed in `allowed_imports` fails closed.
    pub default_deny_imports: bool,
    /// When true, any package not listed in `allowed_capabilities` has `{}` capabilities.
    pub default_deny_capabilities: bool,
    /// When true, freeze CJS `module.exports` and `module` upon module initialization so
    /// cross-package CJS importers cannot mutate shared exports as a covert channel or tamper sink.
    pub freeze_cjs_exports: bool,
}

/// Return `true` when `specifier` is a relative filesystem/module path (`./`, `../`, `.`, `..`).
///
/// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — relative-path package confinement
#[inline]
pub fn is_relative_specifier(specifier: &str) -> bool {
    is_relative_specifier_bytes(specifier.as_bytes())
}

impl PackagePolicy {
    /// Fail-closed multi-package OCap policy: denies undeclared cross-package imports, denies
    /// undeclared capabilities, and freezes CJS `module.exports` after module initialization.
    pub fn strict() -> Self {
        Self {
            allowed_imports: HashMap::new(),
            allowed_capabilities: HashMap::new(),
            default_deny_imports: true,
            default_deny_capabilities: true,
            freeze_cjs_exports: true,
        }
    }

    pub fn allow_import(
        &mut self,
        importer_pkg: impl Into<String>,
        target_pkg: impl Into<String>,
    ) -> &mut Self {
        self.allowed_imports
            .entry(importer_pkg.into())
            .or_default()
            .insert(target_pkg.into());
        self
    }

    pub fn allow_capability(
        &mut self,
        package_id: impl Into<String>,
        cap_spec: impl Into<String>,
    ) -> &mut Self {
        self.allowed_capabilities
            .entry(package_id.into())
            .or_default()
            .insert(cap_spec.into());
        self
    }

    /// Fail closed when a relative import (`./`, `../`, `.`, `..`) escapes `importer_pkg` into a
    /// different `target_pkg`, even if cross-package bare imports between them are permitted.
    ///
    /// @ref LLP 0006.005#2-compile-time-lexical-capability-binding--package-import-policy — package root path confinement
    /// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — relative-path package confinement
    pub fn check_relative_confinement(
        &self,
        importer_pkg: &str,
        target_pkg: &str,
        raw_specifier: &str,
        file: &str,
        line: u32,
        col: u32,
    ) -> Result<()> {
        if !check_relative_confinement_decision(
            importer_pkg == target_pkg,
            raw_specifier.as_bytes(),
        ) {
            return Err(CompileError::new(format!(
                "{file}:{line}:{col}: relative import {raw_specifier:?} escapes package {importer_pkg:?} into package {target_pkg:?}"
            )));
        }
        Ok(())
    }

    /// Check whether `importer_pkg` is permitted to import a module belonging to `target_pkg`.
    pub fn check_import_edge(
        &self,
        importer_pkg: &str,
        target_pkg: &str,
        file: &str,
        line: u32,
        col: u32,
    ) -> Result<()> {
        let same_package = importer_pkg == target_pkg;
        let allowed = self.allowed_imports.get(importer_pkg);
        let has_entry = allowed.is_some();
        let target_allowed = allowed.is_some_and(|s| s.contains(target_pkg));
        if check_import_edge_decision(
            same_package,
            has_entry,
            target_allowed,
            self.default_deny_imports,
        ) {
            return Ok(());
        }
        if has_entry {
            Err(CompileError::new(format!(
                "{file}:{line}:{col}: package {importer_pkg:?} is not allowed to import package {target_pkg:?}"
            )))
        } else {
            Err(CompileError::new(format!(
                "{file}:{line}:{col}: package {importer_pkg:?} has no declared import permission for package {target_pkg:?}"
            )))
        }
    }

    /// Check whether `package_id` is permitted to import virtual capability `cap_spec`.
    pub fn check_capability(
        &self,
        package_id: &str,
        cap_spec: &str,
        file: &str,
        line: u32,
        col: u32,
    ) -> Result<()> {
        let allowed = self.allowed_capabilities.get(package_id);
        let has_entry = allowed.is_some();
        let cap_allowed = allowed.is_some_and(|s| s.contains(cap_spec));
        if check_capability_decision(has_entry, cap_allowed, self.default_deny_capabilities) {
            return Ok(());
        }
        if has_entry {
            Err(CompileError::new(format!(
                "{file}:{line}:{col}: package {package_id:?} is not allowed to use capability {cap_spec:?}"
            )))
        } else {
            Err(CompileError::new(format!(
                "{file}:{line}:{col}: package {package_id:?} has no capability grant for {cap_spec:?}"
            )))
        }
    }
}

/// Map a virtual capability specifier (e.g. `"exact:http"`, `"exact:ws"`) to its required `.ibc`
/// VM/WebCore profile bit. Exact3-specific host services (`exact:sqlite`, `exact:kv`,
/// `exact:secret`, `exact:env`, `exact:mod/<name>`) intentionally return `0` and are verified via
/// `CapManifest` + Exact3's `CapabilityResolver`.
///
/// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — exact:ws profile bit without Exact3 service coupling
pub fn profile_bit_for_cap(cap_spec: &str) -> u32 {
    match cap_spec {
        "exact:http" | "exact:fetch" => PROFILE_FETCH,
        "exact:ws" | "exact:websocket" => PROFILE_WS,
        "exact:fs" => PROFILE_FS,
        "exact:crypto" => PROFILE_CRYPTO,
        "exact:intl" => PROFILE_INTL,
        "exact:web-core" => PROFILE_WEB_CORE,
        _ => 0,
    }
}

/// Map a per-package `inject_globals` entry (e.g. `"fetch"`, `"WebSocket"`) to `(cap_spec, export_prop)`.
pub fn map_injected_global(name: &str) -> (String, String) {
    match name {
        "fetch" => ("exact:http".to_string(), "fetch".to_string()),
        "Headers" | "Request" | "Response" => ("exact:http".to_string(), name.to_string()),
        "WebSocket" => ("exact:ws".to_string(), "WebSocket".to_string()),
        "crypto" => ("exact:crypto".to_string(), "crypto".to_string()),
        "fs" => ("exact:fs".to_string(), "fs".to_string()),
        other => (format!("exact:{other}"), other.to_string()),
    }
}

/// Build the compact module-init function for a per-package virtual capability module
/// `(package_id, cap_spec)`:
///   `mods_arr[mod_id] = CallBuiltin(HostCapResolve=405, package_id, cap_spec)`
pub(crate) fn build_virtual_cap_init(
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    mod_id: usize,
    package_id: &str,
    cap_spec: &str,
) -> Result<FuncBuild> {
    let mut ir = Ir::default();
    let mods_arr = 0u8;
    let base = 1u8;
    let pkg_reg = base;
    let cap_reg = base + 1;
    let res_reg = base + 2;
    let idx_reg = base + 3;

    let [pa, pb, pc, pd] = module.intern_string(package_id).to_le_bytes();
    ir.emit(Opcode::LoadStr, &[pkg_reg, pa, pb, pc, pd]);
    let [ca, cb, cc, cd] = module.intern_string(cap_spec).to_le_bytes();
    ir.emit(Opcode::LoadStr, &[cap_reg, ca, cb, cc, cd]);

    let [blo, bhi] = BUILTIN_HOST_CAP_RESOLVE.to_le_bytes();
    ir.emit(Opcode::CallBuiltin, &[res_reg, blo, bhi, pkg_reg, 2]);

    if mod_id == 0 {
        ir.emit(Opcode::LoadZero, &[idx_reg]);
    } else if mod_id <= i8::MAX as usize {
        ir.emit(Opcode::LoadI8, &[idx_reg, mod_id as u8]);
    } else {
        let cid = pools.constant(module, mod_id as f64)?;
        let [lo, hi] = cid.to_le_bytes();
        ir.emit(Opcode::LoadConstF64, &[idx_reg, lo, hi]);
    }
    ir.emit(Opcode::PutByVal, &[mods_arr, idx_reg, res_reg]);
    ir.emit(Opcode::RetUndef, &[]);

    let num_params = 1u16;
    let mut max_regs = (idx_reg as u16) + 1;
    let empty = LineIndex::new("");
    let (code, handlers, _) = ir.finish(num_params, num_params, &mut max_regs, &empty)?;
    Ok(FuncBuild {
        name_str: module.intern_string(&format!("<cap:{package_id}:{cap_spec}>")),
        num_regs: max_regs.max(1),
        num_params,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers,
    })
}

/// Helper to build a [`CapManifest`] from required profile bits and collected `(pkg, cap)` entries.
pub(crate) fn assemble_manifest(
    extra_profiles: u32,
    caps: &[(String, String)],
) -> CapManifest {
    let mut manifest = CapManifest {
        required_profiles: extra_profiles,
        capabilities: Vec::new(),
    };
    for (pkg, cap) in caps {
        manifest.require_profile(profile_bit_for_cap(cap));
        manifest.add_capability(pkg.clone(), cap.clone());
    }
    manifest
}
