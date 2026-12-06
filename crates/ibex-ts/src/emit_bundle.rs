//! Dual-target production bundle emitter (`--bundle <dir>`): compiles one `.ibx.ts` entry into
//! a complete self-contained native + web + `ibex-vm` artifact directory:
//!   - `<stem>.c` + `<stem>.h` + `lib<stem>.a` (static archive via `clang -c` + `ar rcs`)
//!   - `<stem>.rs` (safe standalone Rust FFI wrapper)
//!   - `<stem>_seam.rs` (`ibex-vm` + `ibex-seam` native leaf registration bridge)
//!   - `<stem>.mjs` (zero-Wasm plain browser ES module)
//!   - `<stem>.seam.mjs` (universal native-leaf / web / OTA-fallback ES module)
//!   - `<stem>.d.ts` (strict TypeScript caller declarations)
//!   - `<stem>.ibc` (precompiled `ibex3` bytecode fallback)
//!   - `<stem>.cert.json` (certification + content-hash manifest)
//!
//! @ref LLP 0017.001#21-strictly-scalar--flat-buffer-view-exports-pure-2a-decoupled-from-optimization-tier — dual-target bundle emission

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use crate::CheckedModule;
use crate::emit_c::{CEmitOptions, emit_c};
use crate::emit_c_rt::emit_h;
use crate::emit_js::{JsEmitOptions, emit_js};
use crate::emit_rs::{emit_dts, emit_rs, module_content_hash};
use crate::emit_seam::{emit_seam_js, emit_seam_rs};

/// Paths written by [`emit_bundle`].
#[derive(Clone, Debug)]
pub struct BundleManifest {
    pub stem: String,
    pub content_hash: u64,
    pub c_path: PathBuf,
    pub h_path: PathBuf,
    pub static_lib_path: PathBuf,
    pub rs_path: PathBuf,
    pub seam_rs_path: PathBuf,
    pub mjs_path: PathBuf,
    pub seam_mjs_path: PathBuf,
    pub dts_path: PathBuf,
    pub ibc_path: PathBuf,
    pub cert_json_path: PathBuf,
}

/// Compile emitted C11 source into a static library (`lib<stem>.a`) via `clang -c` + `ar rcs`.
pub fn compile_c_to_static_lib(
    c_source: &str,
    out_archive: &Path,
    opts: &CEmitOptions,
) -> Result<(), String> {
    let obj_path = out_archive.with_extension("o");
    let mut cmd = Command::new("clang");
    cmd.arg("-std=gnu11")
        .arg(if opts.fast_build { "-O1" } else { "-O3" })
        .arg("-ffp-contract=off")
        .arg("-fno-fast-math")
        .arg("-fPIC")
        .arg("-c")
        .arg("-x")
        .arg("c")
        .arg("-")
        .arg("-o")
        .arg(&obj_path)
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
        let _ = std::fs::remove_file(&obj_path);
        return Err(format!(
            "clang -c failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }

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

/// Emit the complete dual-target bundle for `checked` into `out_dir`.
pub fn emit_bundle(
    checked: &CheckedModule,
    stem: &str,
    out_dir: &Path,
    opts: &CEmitOptions,
) -> Result<BundleManifest, String> {
    std::fs::create_dir_all(out_dir)
        .map_err(|e| format!("failed to create bundle dir {}: {e}", out_dir.display()))?;

    let lib_opts = CEmitOptions {
        emit_main: false,
        ..opts.clone()
    };
    let c_src = emit_c(&checked.module, &lib_opts);
    let h_src = emit_h(&checked.module, &lib_opts.symbol_prefix);
    let rs_src = emit_rs(&checked.module, &lib_opts.symbol_prefix, Some(stem));
    let seam_rs_src = emit_seam_rs(&checked.module, &lib_opts.symbol_prefix, Some(stem));
    let mjs_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: true,
            emit_runner: false,
        },
    );
    let seam_mjs_src = emit_seam_js(&checked.module, true);
    let dts_src = emit_dts(&checked.module);
    let ibc_bytes = crate::compile_to_ibc(&checked.module, false)?;
    let content_hash = module_content_hash(&checked.module);

    let c_path = out_dir.join(format!("{stem}.c"));
    let h_path = out_dir.join(format!("{stem}.h"));
    let static_lib_path = out_dir.join(format!("lib{stem}.a"));
    let rs_path = out_dir.join(format!("{stem}.rs"));
    let seam_rs_path = out_dir.join(format!("{stem}_seam.rs"));
    let mjs_path = out_dir.join(format!("{stem}.mjs"));
    let seam_mjs_path = out_dir.join(format!("{stem}.seam.mjs"));
    let dts_path = out_dir.join(format!("{stem}.d.ts"));
    let ibc_path = out_dir.join(format!("{stem}.ibc"));
    let cert_json_path = out_dir.join(format!("{stem}.cert.json"));

    std::fs::write(&c_path, &c_src).map_err(|e| e.to_string())?;
    std::fs::write(&h_path, &h_src).map_err(|e| e.to_string())?;
    compile_c_to_static_lib(&c_src, &static_lib_path, &lib_opts)?;
    std::fs::write(&rs_path, &rs_src).map_err(|e| e.to_string())?;
    std::fs::write(&seam_rs_path, &seam_rs_src).map_err(|e| e.to_string())?;
    std::fs::write(&mjs_path, &mjs_src).map_err(|e| e.to_string())?;
    std::fs::write(&seam_mjs_path, &seam_mjs_src).map_err(|e| e.to_string())?;
    std::fs::write(&dts_path, &dts_src).map_err(|e| e.to_string())?;
    std::fs::write(&ibc_path, &ibc_bytes).map_err(|e| e.to_string())?;

    let cert_json = format!(
        "{{\n  \"stem\": \"{stem}\",\n  \"content_hash\": \"0x{content_hash:016x}\",\n  \"report\": {}\n}}\n",
        checked.report.format_json()
    );
    std::fs::write(&cert_json_path, cert_json).map_err(|e| e.to_string())?;

    Ok(BundleManifest {
        stem: stem.to_owned(),
        content_hash,
        c_path,
        h_path,
        static_lib_path,
        rs_path,
        seam_rs_path,
        mjs_path,
        seam_mjs_path,
        dts_path,
        ibc_path,
        cert_json_path,
    })
}
