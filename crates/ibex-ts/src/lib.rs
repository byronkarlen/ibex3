//! Ibex TS (`*.ibx.ts`) — sound, statically verified AOT kernel subset of TypeScript.
//!
//! Compiles one `.ibx.ts` source via a pure-Rust Oxc checker + `TypedIR` to:
//!   - Native C11 / machine code (`emit_c` / `compile_c_to_binary`) with zero GC runtime,
//!   - Plain browser JavaScript (`emit_js`) with zero Wasm and zero runtime library,
//!   - `.ibc` bytecode (`compile_to_ibc` = `emit_js -> ibex_compile`) for iOS OTA and `ibex-vm`.
//!
//! @ref LLP 0017#summary — Ibex TS compiler architecture

pub mod certify;
mod certify_scan;
pub mod check;
mod check_call;
mod check_expr;
mod check_stmt;
pub mod diag;
pub mod emit_c;
pub mod emit_c_rt;
pub mod emit_js;
pub mod ir;
pub mod types;

pub use certify::{CertReport, FnCertEntry, LoopCertEntry, certify_module};
pub use check::check_source;
pub use diag::{Diagnostic, Severity, format_diagnostics_human, format_diagnostics_json};
pub use emit_c::{CEmitOptions, emit_c};
pub use emit_c_rt::{compile_c_to_binary, emit_h};
pub use emit_js::{JsEmitOptions, emit_js};
pub use ir::Module;
pub use types::IBEX_TS_PRELUDE_DTS;

/// Result of checking and certifying an `.ibx.ts` module.
#[derive(Debug)]
pub struct CheckedModule {
    pub module: Module,
    pub report: CertReport,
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
    Ok(CheckedModule { module, report })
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
