//! Ibex TS (`*.ibx.ts`) — sound, statically verified AOT kernel subset of TypeScript.
//!
//! Compiles one `.ibx.ts` source via a pure-Rust Oxc checker + `TypedIR` to:
//!   - Native C11 / machine code (`emit_c` / `compile_c_to_binary`) with zero GC runtime,
//!   - Plain browser JavaScript (`emit_js`) with zero Wasm and zero runtime library,
//!   - `.ibc` bytecode (`compile_to_ibc` = `emit_js -> ibex_compile`) for iOS OTA and `ibex-vm`.
//!
//! @ref LLP 0017#summary — Ibex TS compiler architecture

pub mod certify;
mod certify_alias;
mod certify_scan;
pub mod check;
mod check_call;
mod check_expr;
mod check_refine;
mod check_spec;
mod check_stmt;
mod check_v02;
pub mod diag;
pub mod emit_bundle;
pub mod emit_c;
mod emit_c_contracts;
mod emit_c_expr;
pub mod emit_c_rt;
pub mod emit_js;
mod emit_js_rt;
pub mod emit_kt;
mod emit_kt_pod;
pub mod emit_rs;
mod emit_rs_types;
pub mod emit_seam;
pub mod emit_swift;
pub mod falsify;
pub mod ir;
pub mod module_link;
mod monomorph;
pub mod prelude_js;
pub mod repair_packet;
pub mod self_audit;
pub mod spec_guard;
pub mod trap;
pub mod types;
pub mod verify_dbm;
pub mod verify_farkas;
mod verify_ranged;
pub mod verify_summary;
pub mod verify_t1;
pub mod verify_t15;
mod verify_t1_eval;
mod verify_t1_loops;

pub use certify::{CertReport, FnCertEntry, LoopCertEntry, certify_module};
pub use check::check_source;
pub use diag::{
    Diagnostic, Severity, TextEdit, apply_diagnostic_fixes, format_diagnostics_human,
    format_diagnostics_json,
};
pub use emit_bundle::{
    BundleManifest, compile_c_to_static_lib, emit_bundle, emit_bundle_with_package,
};
pub use emit_c::{CEmitOptions, emit_c};
pub use emit_c_rt::{compile_c_to_binary, emit_h, emit_h_named};
pub use emit_js::{JsEmitOptions, emit_js};
pub use emit_kt::{emit_jni_c, emit_kt, emit_proguard};
pub use emit_rs::{emit_dts, emit_rs, module_content_hash, module_content_hash_v2};
pub use emit_seam::{SeamEmitOptions, emit_seam_js, emit_seam_js_with_meta, emit_seam_rs, emit_seam_rs_with_opts};
pub use emit_swift::{emit_modulemap, emit_swift};
pub use falsify::{FalsifyFinding, FalsifyOptions, FalsifyReport, FindingKind, falsify_module};
pub use repair_packet::{
    LineFacts, PatchAnchor, RepairClass, RepairPacket, RepairPatch, format_facts_at_line,
    format_repair_packets_json,
};
pub use self_audit::{SelfAuditOptions, SelfAuditReport, SelfAuditViolation, self_audit_module};
pub use spec_guard::{
    DegenerateWarning, FnTheoremSurface, LockCheckReport, LockViolation, ModuleTheoremLock,
    MutantSurvivor, PerturbationSurvivor, SpecStrengthReport, analyze_spec_strength,
    check_theorem_lock,
};
pub use ir::{ContractMode, Module};
pub use module_link::{LinkedSource, link_module_path};
pub use trap::{
    IBX_EMITTER_VERSION, IBX_SEAM_ABI_VERSION, IbxTrapCode, check_embeddable_module,
    is_valid_leaf_stem, module_all_exports_bounded_t0, sanitize_c_stem, sha256_bytes, sha256_hex,
    to_pascal_case,
};
pub use prelude_js::IBEX_TS_PRELUDE_JS;
pub use types::IBEX_TS_PRELUDE_DTS;
pub use verify_farkas::{FarkasCert, LinIneq, verify_farkas_cert};
pub use verify_t1::{LoopWitness, ObligationRecord, ObligationStatus, VerifyT1Summary};
pub use verify_t15::{FloatInterval, Tnum};

/// Result of checking and certifying an `.ibx.ts` module.
#[derive(Debug)]
pub struct CheckedModule {
    pub module: Module,
    pub report: CertReport,
    pub source: String,
}

/// Link relative `.ibx.ts` imports starting at `entry_path`, then check and certify as one unit.
pub fn check_and_certify_path(
    entry_path: &std::path::Path,
    strict_certify: bool,
) -> Result<CheckedModule, Vec<Diagnostic>> {
    let linked = link_module_path(entry_path)?;
    match check_and_certify(&linked.entry_name, &linked.combined, strict_certify) {
        Ok(cm) => Ok(cm),
        Err(mut diags) => {
            linked.remap_diagnostics(&mut diags);
            Err(diags)
        }
    }
}

/// Parse, soundly type-check, and run codegen-enforced efficiency certification in one pass.
/// Even when type errors are present, runs structural certification on the partial `TypedIR`
/// so porting workflows receive both `IBX1xxx` and `IBX2xxx` diagnostics in a single run.
pub fn check_and_certify(
    filename: &str,
    src: &str,
    strict_certify: bool,
) -> Result<CheckedModule, Vec<Diagnostic>> {
    let (maybe_module, mut type_diags) = check::check_source_with_partial(filename, src);
    let Some(mut module) = maybe_module else {
        return Err(type_diags);
    };
    let report = certify_module(&mut module, src, strict_certify);
    if !type_diags.is_empty() {
        type_diags.extend(report.diagnostics);
        return Err(type_diags);
    }
    if !report.certified_ok {
        return Err(report.diagnostics);
    }
    Ok(CheckedModule {
        module,
        report,
        source: src.to_owned(),
    })
}

/// Compile a checked `.ibx.ts` module to `.ibc` bytecode via `--target js -> ibex-compile`,
/// guaranteeing bit-identical semantics between plain JS and `.ibc` by construction (LLP 0017).
pub fn compile_to_ibc(
    module: &Module,
    emit_runner: bool,
) -> Result<Vec<u8>, String> {
    let js = emit_js(
        module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner,
            ..Default::default()
        },
    );
    let opts = ibex_compile::CompileOptions {
        is_typescript: false,
        filename: format!("{}.js", module.filename),
        ..Default::default()
    };
    ibex_compile::compile_source(&js, &opts).map_err(|e| e.to_string())
}

/// Ambient `ibex-ts.d.ts` prelude for IDE navigation.
pub fn ibex_ts_prelude() -> &'static str {
    IBEX_TS_PRELUDE_DTS
}

#[cfg(test)]
mod fuzz_diff;
#[cfg(test)]
mod seam_bridge_test;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod v02_tests;
#[cfg(test)]
mod v03_mobile_tests;
#[cfg(test)]
mod v051_tests;
#[cfg(test)]
mod v05_verify_tests;
#[cfg(test)]
mod v06_v07_tests;
#[cfg(test)]
mod v09_tests;
