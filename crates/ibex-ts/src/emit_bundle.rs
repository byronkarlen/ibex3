//! Cross-platform production bundle emitter (`--bundle <dir>`): compiles one `.ibx.ts` entry into
//! a complete self-contained native + mobile (Swift 6 + Kotlin/JNI) + web + `ibex-vm` package:
//!   - `include/<stem>/<stem>.h` + `include/<stem>/module.modulemap` (self-contained flat C11 header)
//!   - `<stem>.c` + `lib<stem>.a` (strict ISO C11 `-std=c11 -pedantic-errors -O3 -ffp-contract=off`)
//!   - `<stem>.rs` (safe `no_std`-compatible non-aborting Rust FFI wrapper)
//!   - `<stem>_seam.rs` (`ibex-vm` + `ibex-seam` non-aborting native leaf bridge)
//!   - `<stem>.swift` (Swift 6 `nonisolated` zero-copy wrapper with typed `throws(TrapError)`)
//!   - `<stem>_jni.c` + `<stem>.kt` + `<stem>.proguard-rules.pro` (hardened Kotlin/Android/JVM JNI)
//!   - `<stem>.mjs` + `<stem>.seam.mjs` + `<stem>.d.ts` + `<stem>.ibc` + `<stem>.cert.json`
//!
//! @ref LLP 0020.003#3-multi-module-hygiene--deterministic-identifiers — multi-platform bundle layout

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::CheckedModule;
use crate::diag::{format_diagnostics_human, push_json_str};
use crate::emit_c::{CEmitOptions, emit_c};
use crate::emit_c_rt::emit_h_named;
use crate::emit_js::{JsEmitOptions, emit_js};
use crate::emit_kt::{emit_jni_c, emit_kt, emit_proguard};
use crate::emit_rs::{emit_dts, emit_rs, module_content_hash_v2};
use crate::emit_seam::{SeamEmitOptions, emit_seam_js_with_meta, emit_seam_rs_with_opts};
use crate::emit_swift::{emit_modulemap, emit_swift};
use crate::trap::{
    IBX_EMITTER_VERSION, IBX_SEAM_ABI_VERSION, check_embeddable_module,
    module_all_exports_bounded_t0, sanitize_c_stem, sha256_hex,
};

/// Paths written by [`emit_bundle`].
#[derive(Clone, Debug)]
pub struct BundleManifest {
    pub stem: String,
    pub symbol_prefix: String,
    pub jvm_package: String,
    pub content_hash: u64,
    pub include_dir: PathBuf,
    pub c_path: PathBuf,
    pub h_path: PathBuf,
    pub modulemap_path: PathBuf,
    pub static_lib_path: PathBuf,
    pub rs_path: PathBuf,
    pub seam_rs_path: PathBuf,
    pub swift_path: PathBuf,
    pub jni_c_path: PathBuf,
    pub kt_path: PathBuf,
    pub proguard_path: PathBuf,
    pub mjs_path: PathBuf,
    pub seam_mjs_path: PathBuf,
    pub dts_path: PathBuf,
    pub ibc_path: PathBuf,
    pub cert_json_path: PathBuf,
}

/// Compile emitted strict ISO C11 source into an object file (`.o`) via
/// `clang -std=c11 -pedantic-errors -Wall -Wextra -Werror -c`.
pub fn compile_c_to_object(
    c_source: &str,
    out_obj: &Path,
    opts: &CEmitOptions,
) -> Result<(), String> {
    let mut cmd = Command::new("clang");
    cmd.arg("-std=c11")
        .arg("-pedantic-errors")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wno-pass-failed")
        .arg(if opts.fast_build { "-O1" } else { "-O3" })
        .arg("-ffp-contract=off")
        .arg("-fno-fast-math")
        .arg("-fPIC")
        .arg("-c")
        .arg("-x")
        .arg("c")
        .arg("-")
        .arg("-o")
        .arg(out_obj)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if !opts.fast_build && !opts.ubsan {
        cmd.arg("-DNDEBUG");
    }
    if opts.ubsan {
        cmd.arg("-fsanitize=undefined,address")
            .arg("-fno-sanitize-recover=all")
            .arg("-g");
    }
    let mut child = cmd
        .spawn()
        .map_err(|e| format!("failed to invoke clang -c: {e}"))?;
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(c_source.as_bytes())
            .map_err(|e| format!("failed to pipe C source to clang: {e}"))?;
    }
    let out = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting for clang -c: {e}"))?;
    if !out.status.success() {
        let _ = std::fs::remove_file(out_obj);
        return Err(format!(
            "clang -c failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    Ok(())
}

/// Compile emitted strict ISO C11 source into a static library (`lib<stem>.a`) via
/// `clang -std=c11 -pedantic-errors -Wall -Wextra -Werror -c` + `ar rcs`.
pub fn compile_c_to_static_lib(
    c_source: &str,
    out_archive: &Path,
    opts: &CEmitOptions,
) -> Result<(), String> {
    let obj_path = out_archive.with_extension("o");
    compile_c_to_object(c_source, &obj_path, opts)?;

    let _ = std::fs::remove_file(out_archive);
    let ar = Command::new("ar")
        .arg("rcs")
        .arg(out_archive)
        .arg(&obj_path)
        .output()
        .map_err(|e| format!("failed to invoke ar rcs: {e}"))?;
    let _ = std::fs::remove_file(&obj_path);
    if !ar.status.success() {
        return Err(format!(
            "ar rcs failed:\n{}",
            String::from_utf8_lossy(&ar.stderr)
        ));
    }
    Ok(())
}

/// Exact list of output file paths that [`emit_bundle_with_package`] writes into `out_dir`.
pub fn bundle_output_paths(out_dir: &Path, stem: &str) -> Vec<PathBuf> {
    let clean = sanitize_c_stem(stem);
    let include_dir = out_dir.join("include").join(&clean);
    vec![
        out_dir.join(format!("{clean}.c")),
        include_dir.join(format!("{clean}.h")),
        include_dir.join("module.modulemap"),
        out_dir.join(format!("lib{clean}.a")),
        out_dir.join(format!("{clean}.rs")),
        out_dir.join(format!("{clean}_seam.rs")),
        out_dir.join(format!("{clean}.swift")),
        out_dir.join(format!("{clean}_jni.c")),
        out_dir.join(format!("{clean}.kt")),
        out_dir.join(format!("{clean}.proguard-rules.pro")),
        out_dir.join(format!("{clean}.mjs")),
        out_dir.join(format!("{clean}.seam.mjs")),
        out_dir.join(format!("{clean}.d.ts")),
        out_dir.join(format!("{clean}.ibc")),
        out_dir.join(format!("{clean}.cert.json")),
    ]
}

/// Emit the complete multi-platform bundle for `checked` into `out_dir` with default JVM package `ibx.<stem>`.
pub fn emit_bundle(
    checked: &CheckedModule,
    stem: &str,
    out_dir: &Path,
    opts: &CEmitOptions,
) -> Result<BundleManifest, String> {
    let clean = sanitize_c_stem(stem);
    let pkg = format!("ibx.{clean}");
    emit_bundle_with_package(checked, &clean, &pkg, out_dir, opts)
}

/// Emit the complete multi-platform bundle for `checked` with an explicit `jvm_package`.
pub fn emit_bundle_with_package(
    checked: &CheckedModule,
    stem: &str,
    jvm_package: &str,
    out_dir: &Path,
    opts: &CEmitOptions,
) -> Result<BundleManifest, String> {
    emit_bundle_inner(checked, stem, jvm_package, out_dir, opts, None)
}

fn emit_bundle_inner(
    checked: &CheckedModule,
    stem: &str,
    jvm_package: &str,
    out_dir: &Path,
    opts: &CEmitOptions,
    seam_link_lib_override: Option<&str>,
) -> Result<BundleManifest, String> {
    check_embeddable_module(&checked.module, &checked.report)?;

    let clean = sanitize_c_stem(stem);
    let prefix = if opts.symbol_prefix.is_empty() {
        format!("{clean}_")
    } else {
        opts.symbol_prefix.clone()
    };

    let include_dir = out_dir.join("include").join(&clean);
    std::fs::create_dir_all(&include_dir)
        .map_err(|e| format!("failed to create include dir {}: {e}", include_dir.display()))?;

    let lib_opts = CEmitOptions {
        emit_main: false,
        symbol_prefix: prefix.clone(),
        ..opts.clone()
    };
    let source_sha256 = sha256_hex(checked.source.as_bytes());
    let content_hash =
        module_content_hash_v2(&checked.module, &clean, &prefix, checked.source.as_bytes());
    let is_t0 = module_all_exports_bounded_t0(&checked.module, &checked.report);

    let c_src = emit_c(&checked.module, &lib_opts);
    let h_src = emit_h_named(&checked.module, &clean, &prefix);
    let modulemap_src = emit_modulemap(&clean);
    let rs_src = emit_rs(&checked.module, &prefix, Some(&clean));
    let seam_link = seam_link_lib_override.unwrap_or(&clean);
    let seam_rs_src = emit_seam_rs_with_opts(
        &checked.module,
        &SeamEmitOptions {
            stem: &clean,
            prefix: &prefix,
            link_lib: Some(seam_link),
            source_sha256: &source_sha256,
            content_hash,
            is_t0,
        },
    );
    let swift_src = emit_swift(&checked.module, &clean, &prefix);
    let jni_c_src = emit_jni_c(&checked.module, &clean, &prefix, jvm_package);
    let kt_src = emit_kt(&checked.module, &clean, jvm_package);
    let proguard_src = emit_proguard(&clean, jvm_package);
    let mjs_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: true,
            emit_runner: false,
            contracts: opts.contracts,
            force_checked_bounds: false,
        },
    );
    let seam_mjs_src = emit_seam_js_with_meta(&checked.module, &clean, content_hash, true);
    let dts_src = emit_dts(&checked.module);
    let ibc_bytes = crate::compile_to_ibc(&checked.module, false)?;

    let c_path = out_dir.join(format!("{clean}.c"));
    let h_path = include_dir.join(format!("{clean}.h"));
    let modulemap_path = include_dir.join("module.modulemap");
    let static_lib_path = out_dir.join(format!("lib{clean}.a"));
    let rs_path = out_dir.join(format!("{clean}.rs"));
    let seam_rs_path = out_dir.join(format!("{clean}_seam.rs"));
    let swift_path = out_dir.join(format!("{clean}.swift"));
    let jni_c_path = out_dir.join(format!("{clean}_jni.c"));
    let kt_path = out_dir.join(format!("{clean}.kt"));
    let proguard_path = out_dir.join(format!("{clean}.proguard-rules.pro"));
    let mjs_path = out_dir.join(format!("{clean}.mjs"));
    let seam_mjs_path = out_dir.join(format!("{clean}.seam.mjs"));
    let dts_path = out_dir.join(format!("{clean}.d.ts"));
    let ibc_path = out_dir.join(format!("{clean}.ibc"));
    let cert_json_path = out_dir.join(format!("{clean}.cert.json"));

    std::fs::write(&c_path, &c_src).map_err(|e| e.to_string())?;
    std::fs::write(&h_path, &h_src).map_err(|e| e.to_string())?;
    std::fs::write(&modulemap_path, &modulemap_src).map_err(|e| e.to_string())?;
    compile_c_to_static_lib(&c_src, &static_lib_path, &lib_opts)?;
    std::fs::write(&rs_path, &rs_src).map_err(|e| e.to_string())?;
    std::fs::write(&seam_rs_path, &seam_rs_src).map_err(|e| e.to_string())?;
    std::fs::write(&swift_path, &swift_src).map_err(|e| e.to_string())?;
    std::fs::write(&jni_c_path, &jni_c_src).map_err(|e| e.to_string())?;
    std::fs::write(&kt_path, &kt_src).map_err(|e| e.to_string())?;
    std::fs::write(&proguard_path, &proguard_src).map_err(|e| e.to_string())?;
    std::fs::write(&mjs_path, &mjs_src).map_err(|e| e.to_string())?;
    std::fs::write(&seam_mjs_path, &seam_mjs_src).map_err(|e| e.to_string())?;
    std::fs::write(&dts_path, &dts_src).map_err(|e| e.to_string())?;
    std::fs::write(&ibc_path, &ibc_bytes).map_err(|e| e.to_string())?;

    let mut clean_report = checked.report.clone();
    clean_report.filename = clean_report
        .filename
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or(&clean)
        .to_owned();
    let tier_str = if is_t0 { "T0" } else { "T1" };
    let c_sha256 = sha256_hex(c_src.as_bytes());
    let h_sha256 = sha256_hex(h_src.as_bytes());
    let seam_rs_sha256 = sha256_hex(seam_rs_src.as_bytes());
    let seam_mjs_sha256 = sha256_hex(seam_mjs_src.as_bytes());
    let mjs_sha256 = sha256_hex(mjs_src.as_bytes());
    let dts_sha256 = sha256_hex(dts_src.as_bytes());
    let export_count = checked.module.functions.iter().filter(|f| f.exported).count();
    let proved_obs = checked
        .report
        .obligations
        .iter()
        .filter(|o| o.status == crate::ObligationStatus::Proved)
        .count();
    let residual_obs = checked
        .report
        .obligations
        .iter()
        .filter(|o| o.status == crate::ObligationStatus::Residual)
        .count();
    let cert_json = format!(
        "{{\n  \"cert_version\": 2,\n  \"stem\": \"{clean}\",\n  \"symbol_prefix\": \"{prefix}\",\n  \"jvm_package\": \"{jvm_package}\",\n  \"emitter_version\": \"{IBX_EMITTER_VERSION}\",\n  \"abi_version\": 2,\n  \"seam_abi_version\": {IBX_SEAM_ABI_VERSION},\n  \"tier\": \"{tier_str}\",\n  \"content_hash\": \"0x{content_hash:016x}\",\n  \"content_hash_hex\": \"{content_hash:016x}\",\n  \"source_sha256\": \"{source_sha256}\",\n  \"artifacts_sha256\": {{\n    \"{clean}.c\": \"{c_sha256}\",\n    \"{clean}.h\": \"{h_sha256}\",\n    \"{clean}_seam.rs\": \"{seam_rs_sha256}\",\n    \"{clean}.seam.mjs\": \"{seam_mjs_sha256}\",\n    \"{clean}.mjs\": \"{mjs_sha256}\",\n    \"{clean}.d.ts\": \"{dts_sha256}\"\n  }},\n  \"tcb_ledger\": {{\n    \"emitter_profile\": \"c11-strict-ffp-contract-off\",\n    \"trusted_boundary_count\": {export_count},\n    \"fuel_callback_scope\": \"host-budget-refill-non-reentrant\",\n    \"proved_obligations\": {proved_obs},\n    \"residual_obligations\": {residual_obs},\n    \"vacuity_checked\": {},\n    \"assumptions\": [\n      \"little-endian IEEE-754 double/float host (_Static_assert checked)\",\n      \"caller-supplied flat buffer lengths <= INT32_MAX (ibx_check_buf enforced)\",\n      \"Clang compiled with -std=c11 -ffp-contract=off -fno-fast-math\",\n      \"Z3 QF_BV proof formal/z3/ibex_ts_arith.smt2 for two's-complement helpers\",\n      \"Lean 4 zero-sorry soundness proofs formal/IbexFormal/IbexTsSoundness.lean and FarkasChecker.lean\"\n    ]\n  }},\n  \"report\": {}\n}}\n",
        checked.report.vacuity_checked,
        clean_report.format_json()
    );
    std::fs::write(&cert_json_path, cert_json).map_err(|e| e.to_string())?;

    Ok(BundleManifest {
        stem: clean,
        symbol_prefix: prefix,
        jvm_package: jvm_package.to_owned(),
        content_hash,
        include_dir,
        c_path,
        h_path,
        modulemap_path,
        static_lib_path,
        rs_path,
        seam_rs_path,
        swift_path,
        jni_c_path,
        kt_path,
        proguard_path,
        mjs_path,
        seam_mjs_path,
        dts_path,
        ibc_path,
        cert_json_path,
    })
}

/// One compiled leaf entry in a multi-module [`LeafPackManifest`].
#[derive(Clone, Debug)]
pub struct LeafPackEntry {
    pub stem: String,
    pub source_path: PathBuf,
    pub content_hash: u64,
    pub is_t0: bool,
    pub exports: Vec<String>,
    pub manifest: BundleManifest,
}

/// Aggregated multi-module SEAM ABI v3 leaf pack emitted by [`emit_leaf_pack`].
///
/// Gives Rust / Exact3 hosts a single static archive (`libibx_leaves.a`), a single Rust module
/// (`leaves_seam.rs`) exposing `install_all_leaves(&mut vm)` + `all_external_natives()` for IBS0
/// snapshot restore, a TypeScript barrel (`index.d.ts`), and `leaves.manifest.json`.
#[derive(Clone, Debug)]
pub struct LeafPackManifest {
    pub out_dir: PathBuf,
    pub combined_static_lib: PathBuf,
    pub leaves_seam_rs: PathBuf,
    pub index_dts: PathBuf,
    pub manifest_json: PathBuf,
    pub entries: Vec<LeafPackEntry>,
}

fn collect_ibx_inputs(inputs: &[&Path], out: &mut Vec<PathBuf>) -> Result<(), String> {
    for &p in inputs {
        if p.is_dir() {
            let mut dir_entries = Vec::new();
            let rd = std::fs::read_dir(p)
                .map_err(|e| format!("failed to read directory {}: {e}", p.display()))?;
            for ent in rd.flatten() {
                dir_entries.push(ent.path());
            }
            dir_entries.sort();
            for ep in dir_entries {
                if ep.is_dir() {
                    collect_ibx_inputs(&[ep.as_path()], out)?;
                } else if ep
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|s| s.ends_with(".ibx.ts"))
                {
                    out.push(ep);
                }
            }
        } else {
            out.push(p.to_path_buf());
        }
    }
    Ok(())
}

/// Compile multiple `.ibx.ts` files (or directories of `*.ibx.ts` files) into a unified SEAM ABI v3
/// host leaf pack (`libibx_leaves.a` + `leaves_seam.rs` + `index.d.ts` + `leaves.manifest.json`).
pub fn emit_leaf_pack(
    inputs: &[&Path],
    out_dir: &Path,
    opts: &CEmitOptions,
    strict: bool,
) -> Result<LeafPackManifest, String> {
    let mut files = Vec::new();
    collect_ibx_inputs(inputs, &mut files)?;
    files.sort();
    files.dedup();
    if files.is_empty() {
        return Err("no `.ibx.ts` input files found for `--emit-leaves`".to_owned());
    }
    std::fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create leaf pack dir {}: {e}", out_dir.display()))?;

    let mut seen_stems: BTreeSet<String> = BTreeSet::new();
    let mut entries: Vec<LeafPackEntry> = Vec::with_capacity(files.len());
    let mut obj_paths: Vec<PathBuf> = Vec::with_capacity(files.len());

    for file in &files {
        let raw_stem = file
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("module")
            .trim_end_matches(".ibx.ts")
            .trim_end_matches(".ts");
        let stem = sanitize_c_stem(raw_stem);
        if !seen_stems.insert(stem.clone()) {
            return Err(format!(
                "duplicate sanitized leaf stem `{stem}` (from `{}`); rename one `.ibx.ts` file",
                file.display()
            ));
        }

        let checked = crate::check_and_certify_path(file, strict).map_err(|diags| {
            format!(
                "certification failed for {}:\n{}",
                file.display(),
                format_diagnostics_human(&diags)
            )
        })?;
        let mod_opts = CEmitOptions {
            emit_main: false,
            symbol_prefix: format!("{stem}_"),
            ..opts.clone()
        };
        let manifest = emit_bundle_inner(
            &checked,
            &stem,
            &format!("ibx.{stem}"),
            out_dir,
            &mod_opts,
            Some("ibx_leaves"),
        )?;
        let is_t0 = module_all_exports_bounded_t0(&checked.module, &checked.report);

        // Compile `<stem>.c` -> `<stem>.o` for the combined archive.
        let c_src = std::fs::read_to_string(&manifest.c_path).map_err(|e| e.to_string())?;
        let obj_path = out_dir.join(format!("{stem}.pack.o"));
        compile_c_to_object(&c_src, &obj_path, &mod_opts)?;
        obj_paths.push(obj_path);

        let exports = checked
            .module
            .functions
            .iter()
            .filter(|f| f.exported)
            .map(|f| f.name.clone())
            .collect();
        entries.push(LeafPackEntry {
            stem,
            source_path: file.clone(),
            content_hash: manifest.content_hash,
            is_t0,
            exports,
            manifest,
        });
    }

    // Build unified `libibx_leaves.a` from all leaf objects and remove temporary `.pack.o` files.
    let combined_static_lib = out_dir.join("libibx_leaves.a");
    let _ = std::fs::remove_file(&combined_static_lib);
    let mut ar_cmd = Command::new("ar");
    ar_cmd.arg("rcs").arg(&combined_static_lib);
    for obj in &obj_paths {
        ar_cmd.arg(obj);
    }
    let ar_out = ar_cmd
        .output()
        .map_err(|e| format!("failed to invoke ar rcs for libibx_leaves.a: {e}"))?;
    for obj in &obj_paths {
        let _ = std::fs::remove_file(obj);
    }
    if !ar_out.status.success() {
        return Err(format!(
            "ar rcs libibx_leaves.a failed:\n{}",
            String::from_utf8_lossy(&ar_out.stderr)
        ));
    }

    // Emit unified `leaves_seam.rs` (`install_all_leaves` + `all_external_natives`).
    let mut rs = String::with_capacity(2048);
    let _ = writeln!(
        rs,
        "// Generated by {IBX_EMITTER_VERSION} (SEAM ABI v{IBX_SEAM_ABI_VERSION}) — unified multi-leaf host pack."
    );
    for ent in &entries {
        let _ = writeln!(
            rs,
            "#[allow(dead_code, unused_imports, unused_variables, non_snake_case, non_camel_case_types, clippy::all)]\npub mod {}_seam {{\n    include!(\"{}_seam.rs\");\n}}",
            ent.stem, ent.stem
        );
    }
    rs.push_str("\n#[allow(dead_code)]\npub const LEAF_STEMS: &[&str] = &[");
    for (idx, ent) in entries.iter().enumerate() {
        if idx > 0 {
            rs.push_str(", ");
        }
        let _ = write!(rs, "\"{}\"", ent.stem);
    }
    rs.push_str("];\n\n");
    rs.push_str(
        "/// Install every compiled `.ibx.ts` SEAM ABI v3 leaf onto `vm` in deterministic order.\n\
         #[allow(dead_code)]\n\
         pub fn install_all_leaves(vm: &mut ibex_vm::Vm) -> Result<(), ibex_value::Value> {\n",
    );
    for ent in &entries {
        let _ = writeln!(rs, "    {}_seam::install_leaf(vm)?;", ent.stem);
    }
    rs.push_str("    Ok(())\n}\n\n");
    rs.push_str(
        "/// Named external native dispatchers for `Vm::from_snapshot_with_config_and_natives` (IBS0).\n\
         #[allow(dead_code)]\n\
         pub fn all_external_natives() -> Vec<(&'static str, ibex_vm::ExternalNativeFn)> {\n\
             vec![\n",
    );
    for ent in &entries {
        let _ = writeln!(
            rs,
            "        ({}_seam::LEAF_DISPATCH_NAME, {}_seam::dispatch),",
            ent.stem, ent.stem
        );
    }
    rs.push_str("    ]\n}\n");
    let leaves_seam_rs = out_dir.join("leaves_seam.rs");
    std::fs::write(&leaves_seam_rs, &rs).map_err(|e| e.to_string())?;

    // Emit TypeScript barrel `index.d.ts`.
    let mut dts = String::from("// Generated by ibex-ts — multi-leaf TypeScript barrel declarations.\n");
    for ent in &entries {
        let _ = writeln!(dts, "export * as {} from \"./{}\";", ent.stem, ent.stem);
    }
    let index_dts = out_dir.join("index.d.ts");
    std::fs::write(&index_dts, &dts).map_err(|e| e.to_string())?;

    // Emit machine-readable `leaves.manifest.json`.
    let mut json = format!(
        "{{\n  \"schema_version\": 1,\n  \"emitter_version\": \"{IBX_EMITTER_VERSION}\",\n  \"seam_abi_version\": {IBX_SEAM_ABI_VERSION},\n  \"combined_static_lib\": \"libibx_leaves.a\",\n  \"leaves_seam_rs\": \"leaves_seam.rs\",\n  \"index_dts\": \"index.d.ts\",\n  \"leaves\": [\n"
    );
    for (idx, ent) in entries.iter().enumerate() {
        if idx > 0 {
            json.push_str(",\n");
        }
        json.push_str("    {\n      \"stem\": ");
        push_json_str(&mut json, &ent.stem);
        json.push_str(",\n      \"source\": ");
        push_json_str(&mut json, &ent.source_path.display().to_string());
        let _ = write!(
            json,
            ",\n      \"content_hash\": \"0x{:016x}\",\n      \"tier\": \"{}\",\n      \"exports\": [",
            ent.content_hash,
            if ent.is_t0 { "T0" } else { "T1" }
        );
        for (ei, ex) in ent.exports.iter().enumerate() {
            if ei > 0 {
                json.push_str(", ");
            }
            push_json_str(&mut json, ex);
        }
        json.push_str("]\n    }");
    }
    json.push_str("\n  ]\n}\n");
    let manifest_json = out_dir.join("leaves.manifest.json");
    std::fs::write(&manifest_json, &json).map_err(|e| e.to_string())?;

    Ok(LeafPackManifest {
        out_dir: out_dir.to_path_buf(),
        combined_static_lib,
        leaves_seam_rs,
        index_dts,
        manifest_json,
        entries,
    })
}
