//! Ibex TS (`*.ibx.ts`) — sound, statically verified AOT kernel subset of TypeScript.
//!
//! Compiles one `.ibx.ts` source via a pure-Rust Oxc checker + `TypedIR` to:
//!   - Native C11 / machine code (`emit_c` / `compile_c_to_binary`) with zero GC runtime,
//!   - Plain browser JavaScript (`emit_js`) with zero Wasm and zero runtime library,
//!   - `.ibc` bytecode (`compile_to_ibc` = `emit_js -> ibex_compile`) for iOS OTA and `ibex-vm`.
//!
//! @ref LLP 0020#summary — Ibex TS compiler architecture

pub mod certify;
mod certify_alias;
mod certify_diag;
mod certify_diag_sites;
mod certify_effects;
mod certify_out;
mod certify_scan;
pub mod check;
mod check_arena;
mod check_assign;
mod check_call;
mod check_const;
mod check_expr;
mod check_fixed;
mod check_gen_sm;
mod check_gen_sm_frame;
mod check_gen_sm_lower;
mod check_i64;
mod check_member;
mod check_refine;
mod check_simd;
mod check_spec;
mod check_stmt;
mod check_stmt_for;
mod check_struct_view;
mod check_types;
mod check_v010;
mod check_v011;
mod check_v011_gen;
mod check_v014_fmt;
mod check_v014_match;
mod check_v02;
mod check_view_bundle;
mod comptime_eval;
mod comptime_interp;
pub mod dead_prune;
pub mod diag;
pub mod emit_bundle;
pub mod emit_c;
mod emit_c_contracts;
mod emit_c_export;
mod emit_c_expr;
mod emit_c_f64;
mod emit_c_u128;
mod emit_c_header;
mod emit_c_old;
mod emit_c_ops;
mod emit_c_parse_f64;
mod emit_c_sha256;
mod emit_c_simd;
pub mod emit_c_rt;
mod emit_gen_sm;
pub mod emit_js;
mod emit_js_export;
mod emit_js_i64;
mod emit_js_stmt;
mod emit_js_rt;
mod emit_js_table;
pub mod emit_kt;
mod emit_kt_pod;
pub mod emit_rs;
mod emit_rs_types;
pub mod emit_seam;
mod emit_seam_v3;
pub mod emit_swift;
mod emit_view_bundle;
pub mod emit_wasm;
pub mod emit_wasm_js;
pub mod emit_worklet;
pub mod falsify;
pub mod guide;
pub mod ir;
pub mod module_link;
mod module_scope;
mod monomorph;
pub mod prelude_js;
mod repair_cti;
pub mod repair_packet;
pub mod self_audit;
pub mod spec_guard;
mod spec_guard_mut;
mod stack_promote;
mod std_embed;
pub mod trap;
pub mod types;
pub mod verify_dbm;
pub mod verify_farkas;
mod verify_farkas_buf;
mod verify_forall;
mod verify_ranged;
pub mod verify_summary;
pub mod verify_t1;
mod verify_t1_expr;
pub mod verify_t15;
mod verify_t1_cond;
mod verify_t1_eval;
mod verify_t1_loops;
mod verify_t1_vars;
mod verify_trap;
mod verify_v010;

pub use certify::{CertReport, FnCertEntry, LoopCertEntry, certify_module};
pub use check::check_source;
pub use diag::{
    Diagnostic, Severity, TextEdit, apply_diagnostic_fixes, format_diagnostics_human,
    format_diagnostics_json,
};
pub use emit_bundle::{
    BundleManifest, LeafPackEntry, LeafPackManifest, bundle_output_paths, compile_c_to_object,
    compile_c_to_static_lib, emit_bundle, emit_bundle_with_package, emit_leaf_pack,
};
pub use emit_c::{CEmitOptions, emit_c};
pub use emit_c_rt::{compile_c_module_to_binary, compile_c_to_binary, emit_h, emit_h_named};
pub use emit_js::{JsEmitOptions, emit_js};
pub use emit_kt::{emit_jni_c, emit_kt, emit_proguard};
pub use emit_rs::{emit_dts, emit_rs, module_content_hash, module_content_hash_v2};
pub use emit_seam::{SeamEmitOptions, emit_seam_js, emit_seam_js_with_meta, emit_seam_rs, emit_seam_rs_with_opts};
pub use emit_swift::{emit_modulemap, emit_swift};
pub use emit_wasm::{
    WasmBuildOutput, WasmEmitOptions, WasmToolchain, WasmTranscendentals, compile_wasm_module,
    emit_wasm_c, prepare_wasm_module, scan_wasm_transcendentals,
};
pub use emit_wasm_js::{emit_wasm_dts, emit_wasm_mjs};
pub use emit_worklet::emit_audio_worklet_js;
pub use falsify::{FalsifyFinding, FalsifyOptions, FalsifyReport, FindingKind, falsify_module};
pub use guide::{StdExportItem, StdModuleCatalog, format_ibex_guide, std_catalog};
pub use repair_packet::{
    LineFacts, PatchAnchor, RepairClass, RepairPacket, RepairPatch, format_facts_at_file_line,
    format_facts_at_file_line_json, format_facts_at_line, format_repair_packets_json,
};
pub use self_audit::{SelfAuditOptions, SelfAuditReport, SelfAuditViolation, self_audit_module};
pub use spec_guard::{
    DegenerateWarning, FnTheoremSurface, LockCheckReport, LockViolation, ModuleTheoremLock,
    MutantSurvivor, PerturbationSurvivor, SpecStrengthReport, analyze_spec_strength,
    check_theorem_lock,
};
pub use ir::{ContractMode, Module};
pub use module_link::{LinkedSource, link_module_path, link_module_path_with_entry_src};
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
    check_and_certify_path_with_report(entry_path, strict_certify).map_err(|(diags, _)| diags)
}

/// Link, check, and certify `entry_path`, preserving the remapped `CertReport` (including
/// `repair_packets` and `line_facts` with file-accurate `insertAt` byte spans) even on hard
/// certification failure (`LLP 0020.007 §4.1`).
pub fn check_and_certify_path_with_report(
    entry_path: &std::path::Path,
    strict_certify: bool,
) -> Result<CheckedModule, (Vec<Diagnostic>, Option<Box<CertReport>>)> {
    check_and_certify_path_with_entry_src(entry_path, None, strict_certify)
}

/// Same as [`check_and_certify_path_with_report`], optionally overriding the entry file's source
/// in memory so `--fix-dry-run` works cleanly on multi-file imports without modifying disk.
pub fn check_and_certify_path_with_entry_src(
    entry_path: &std::path::Path,
    entry_override: Option<&str>,
    strict_certify: bool,
) -> Result<CheckedModule, (Vec<Diagnostic>, Option<Box<CertReport>>)> {
    let linked = link_module_path_with_entry_src(entry_path, entry_override).map_err(|d| (d, None))?;
    check_and_certify_linked_with_report(&linked, strict_certify)
}

/// Check and certify a [`LinkedSource`] produced by [`link_module_path`], remapping diagnostics,
/// spans, and `CertReport` entries back to original module files.
pub fn check_and_certify_linked(
    linked: &LinkedSource,
    strict_certify: bool,
) -> Result<CheckedModule, Vec<Diagnostic>> {
    check_and_certify_linked_with_report(linked, strict_certify).map_err(|(diags, _)| diags)
}

/// Same as [`check_and_certify_linked`], preserving the remapped `CertReport` on failure.
pub fn check_and_certify_linked_with_report(
    linked: &LinkedSource,
    strict_certify: bool,
) -> Result<CheckedModule, (Vec<Diagnostic>, Option<Box<CertReport>>)> {
    match check_and_certify_with_report_inner(
        &linked.entry_name,
        &linked.combined,
        strict_certify,
        true,
    ) {
        Ok(mut cm) => {
            linked.remap_module(&mut cm.module);
            linked.remap_report(&mut cm.report);
            Ok(cm)
        }
        Err((mut diags, mut maybe_report)) => {
            linked.remap_diagnostics(&mut diags);
            if let Some(ref mut rep) = maybe_report {
                linked.remap_report(rep);
            }
            Err((diags, maybe_report))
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
    check_and_certify_with_report(filename, src, strict_certify).map_err(|(diags, _)| diags)
}

/// Same as [`check_and_certify`], but returns `Option<CertReport>` alongside `Vec<Diagnostic>`
/// on failure so `--explain` and `--facts-at` work on hard certification and `Ranged` errors.
/// Suppresses `repair_packets` whenever type errors occurred so ill-typed partial IR cannot propose
/// malformed patches (`LLP 0020.007 §4.1`).
pub fn check_and_certify_with_report(
    filename: &str,
    src: &str,
    strict_certify: bool,
) -> Result<CheckedModule, (Vec<Diagnostic>, Option<Box<CertReport>>)> {
    check_and_certify_with_report_inner(filename, src, strict_certify, false)
}

fn check_and_certify_with_report_inner(
    filename: &str,
    src: &str,
    strict_certify: bool,
    allow_mangled_imports: bool,
) -> Result<CheckedModule, (Vec<Diagnostic>, Option<Box<CertReport>>)> {
    let (maybe_module, mut type_diags) =
        check::check_source_with_partial(filename, src, allow_mangled_imports);
    let Some(mut module) = maybe_module else {
        return Err((type_diags, None));
    };
    if type_diags.is_empty() {
        dead_prune::prune_dead_items(&mut module, dead_prune::PruneRoots::EntryAll);
    }
    let mut report = certify_module(&mut module, src, strict_certify);
    if !type_diags.is_empty() {
        type_diags.extend(report.diagnostics.clone());
        report.repair_packets.clear();
        return Err((type_diags, Some(Box::new(report))));
    }
    if !report.certified_ok {
        let diags = report.diagnostics.clone();
        return Err((diags, Some(Box::new(report))));
    }
    Ok(CheckedModule {
        module,
        report,
        source: src.to_owned(),
    })
}

/// Compile a checked `.ibx.ts` module to `.ibc` bytecode via `--target js -> ibex-compile`,
/// guaranteeing bit-identical semantics between plain JS and `.ibc` by construction (LLP 0020).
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
#[cfg(test)]
mod v010_tests;
#[cfg(test)]
mod v0101_tests;
#[cfg(test)]
mod v0105_tests;
#[cfg(test)]
mod v0107_tests;
#[cfg(test)]
mod v0108_tests;
#[cfg(test)]
mod v01010_tests;
#[cfg(test)]
mod v011_tests;
#[cfg(test)]
mod v012_i64_tests;
#[cfg(test)]
mod v012_fixed_tests;
#[cfg(test)]
mod v012_forall_tests;
#[cfg(test)]
mod v012_parse_f64_tests;
#[cfg(test)]
mod v012_simd_tests;
#[cfg(test)]
mod v012_link_tests;
#[cfg(test)]
mod v012_wasm_tests;
#[cfg(test)]
mod v012_std_tests;
#[cfg(test)]
mod v013_profiles_tests;
#[cfg(test)]
mod v013_struct_view_tests;
#[cfg(test)]
mod pass12_tests;
#[cfg(test)]
mod v014_tests;
#[cfg(test)]
mod v015_tests;
#[cfg(test)]
mod v016_tests;
#[cfg(test)]
mod v017_tests;
#[cfg(test)]
mod v018_redteam_tests;
#[cfg(test)]
mod agent_dx_tests;
#[cfg(test)]
mod v019_track1_tests;
