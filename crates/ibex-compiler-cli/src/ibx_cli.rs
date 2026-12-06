//! `ibex3c --ibx` sub-driver for Ibex TS (`*.ibx.ts`) certification, native C11, plain JS, and `.ibc`.
//!
//! @ref LLP 0017#4-architecture--implementation-plan-cratesibex-ts — ibex3c --ibx CLI

use std::ffi::OsString;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ibex_ts::{
    CEmitOptions, JsEmitOptions, apply_diagnostic_fixes, check_and_certify,
    check_and_certify_path, compile_c_to_binary, compile_to_ibc, emit_bundle, emit_c, emit_dts,
    emit_h, emit_js, emit_rs, emit_seam_rs, format_diagnostics_human, format_diagnostics_json,
    ibex_ts_prelude,
};

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum Target {
    Native,
    Js,
    Ibc,
}

/// Detect whether `args` invokes Ibex TS mode (`--ibx`, `--ibx-prelude`, or an `*.ibx.ts` input).
pub fn is_ibx_invocation(args: &[OsString]) -> bool {
    args.iter().any(|a| {
        let s = a.to_string_lossy();
        s == "--ibx" || s == "--ibx-prelude" || s.ends_with(".ibx.ts")
    })
}

pub fn run_ibx_cli(args: &[OsString]) -> ExitCode {
    let mut input: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut emit_c_path: Option<PathBuf> = None;
    let mut emit_h_path: Option<PathBuf> = None;
    let mut emit_rs_path: Option<PathBuf> = None;
    let mut emit_seam_rs_path: Option<PathBuf> = None;
    let mut emit_dts_path: Option<PathBuf> = None;
    let mut bundle_dir: Option<PathBuf> = None;
    let mut filename: Option<String> = None;
    let mut target: Option<Target> = None;
    let mut certify = false;
    let mut certify_json = false;
    let mut certify_strict = false;
    let mut diagnostics_json = false;
    let mut fast_build = false;
    let mut ubsan = false;
    let mut no_main = false;
    let mut runner = false;
    let mut show_prelude = false;
    let mut auto_fix = false;
    let mut fix_dry_run = false;

    let mut i = 0;
    while i < args.len() {
        let s = args[i].to_string_lossy();
        match s.as_ref() {
            "--ibx" => {}
            "--ibx-prelude" => show_prelude = true,
            "--certify" => certify = true,
            "--certify-json" => {
                certify = true;
                certify_json = true;
            }
            "--certify-strict" => {
                certify = true;
                certify_strict = true;
            }
            "--diagnostics-json" => diagnostics_json = true,
            "--fast" => fast_build = true,
            "--ubsan" => ubsan = true,
            "--no-main" => no_main = true,
            "--runner" => runner = true,
            "--fix" => auto_fix = true,
            "--fix-dry-run" => {
                auto_fix = true;
                fix_dry_run = true;
            }
            "--target" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    eprintln!("ibex3c --ibx: --target requires native|js|ibc");
                    return ExitCode::from(2);
                };
                target = match v {
                    "native" | "c" => Some(Target::Native),
                    "js" | "mjs" => Some(Target::Js),
                    "ibc" => Some(Target::Ibc),
                    other => {
                        eprintln!("ibex3c --ibx: unknown target `{other}` (expected native|js|ibc)");
                        return ExitCode::from(2);
                    }
                };
            }
            "-o" | "--output" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: -o requires a path");
                    return ExitCode::from(2);
                };
                output = Some(PathBuf::from(v));
            }
            "--emit-c" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-c requires a path");
                    return ExitCode::from(2);
                };
                emit_c_path = Some(PathBuf::from(v));
            }
            "--emit-h" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-h requires a path");
                    return ExitCode::from(2);
                };
                emit_h_path = Some(PathBuf::from(v));
            }
            "--emit-rs" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-rs requires a path");
                    return ExitCode::from(2);
                };
                emit_rs_path = Some(PathBuf::from(v));
            }
            "--emit-seam-rs" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-seam-rs requires a path");
                    return ExitCode::from(2);
                };
                emit_seam_rs_path = Some(PathBuf::from(v));
            }
            "--emit-dts" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-dts requires a path");
                    return ExitCode::from(2);
                };
                emit_dts_path = Some(PathBuf::from(v));
            }
            "--bundle" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --bundle requires an output directory");
                    return ExitCode::from(2);
                };
                bundle_dir = Some(PathBuf::from(v));
            }
            "--filename" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    eprintln!("ibex3c --ibx: --filename requires UTF-8 path");
                    return ExitCode::from(2);
                };
                filename = Some(v.to_owned());
            }
            "-h" | "--help" => {
                println!(
                    "Usage: ibex3c --ibx <input.ibx.ts|-> [--target native|js|ibc] [-o <out>] [--emit-c <out.c>] [--emit-h <out.h>] [--emit-rs <out.rs>] [--emit-seam-rs <out_seam.rs>] [--emit-dts <out.d.ts>] [--bundle <dir>] [--fix] [--fix-dry-run] [--certify] [--certify-json] [--certify-strict] [--diagnostics-json] [--fast] [--ubsan] [--no-main] [--runner] [--ibx-prelude]"
                );
                return ExitCode::SUCCESS;
            }
            "-" => input = Some(PathBuf::from("-")),
            other if other.starts_with('-') => {
                eprintln!("ibex3c --ibx: unknown option `{other}`");
                return ExitCode::from(2);
            }
            _ => input = Some(PathBuf::from(&args[i])),
        }
        i += 1;
    }

    if show_prelude {
        print!("{}", ibex_ts_prelude());
        return ExitCode::SUCCESS;
    }

    let Some(input_path) = input else {
        eprintln!("ibex3c --ibx: missing input file");
        return ExitCode::from(2);
    };

    if auto_fix && input_path != Path::new("-") {
        let Ok(mut src) = std::fs::read_to_string(&input_path) else {
            eprintln!("ibex3c --ibx: failed to read {}", input_path.display());
            return ExitCode::from(2);
        };
        let vname = filename
            .clone()
            .unwrap_or_else(|| input_path.to_string_lossy().into_owned());
        let mut total_edits = 0usize;
        for _ in 0..4 {
            match check_and_certify(&vname, &src, certify_strict) {
                Ok(_) => break,
                Err(diags) => {
                    let (next, applied) = apply_diagnostic_fixes(&src, &diags);
                    if applied == 0 {
                        break;
                    }
                    src = next;
                    total_edits += applied;
                }
            }
        }
        if fix_dry_run {
            print!("{src}");
            return ExitCode::SUCCESS;
        }
        if total_edits > 0
            && let Err(e) = std::fs::write(&input_path, &src)
        {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", input_path.display());
            return ExitCode::from(2);
        }
        eprintln!(
            "ibex3c --ibx --fix: applied {total_edits} edit(s) to {}",
            input_path.display()
        );
    }

    let checked = if input_path == Path::new("-") {
        let mut buf = String::new();
        if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
            eprintln!("ibex3c --ibx: failed to read stdin: {e}");
            return ExitCode::from(2);
        }
        let vname = filename.unwrap_or_else(|| "<stdin>.ibx.ts".into());
        check_and_certify(&vname, &buf, certify_strict)
    } else {
        check_and_certify_path(&input_path, certify_strict)
    };
    let checked = match checked {
        Ok(c) => c,
        Err(diags) => {
            if diagnostics_json || certify_json {
                println!("{}", format_diagnostics_json(&diags));
            } else {
                eprintln!("{}", format_diagnostics_human(&diags));
            }
            return ExitCode::from(1);
        }
    };

    if certify {
        if certify_json || diagnostics_json {
            println!("{}", checked.report.format_json());
        } else {
            print!("{}", checked.report.format_human());
        }
    }

    let c_opts = CEmitOptions {
        emit_main: !no_main,
        symbol_prefix: String::new(),
        fast_build,
        ubsan,
    };

    if let Some(ref h_path) = emit_h_path {
        let h_src = emit_h(&checked.module, "");
        if let Err(e) = std::fs::write(h_path, h_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", h_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref c_path) = emit_c_path {
        let c_src = emit_c(&checked.module, &c_opts);
        if let Err(e) = std::fs::write(c_path, c_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", c_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref rs_path) = emit_rs_path {
        let rs_src = emit_rs(&checked.module, "", None);
        if let Err(e) = std::fs::write(rs_path, rs_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", rs_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref seam_path) = emit_seam_rs_path {
        let seam_src = emit_seam_rs(&checked.module, "", None);
        if let Err(e) = std::fs::write(seam_path, seam_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", seam_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref dts_path) = emit_dts_path {
        let dts_src = emit_dts(&checked.module);
        if let Err(e) = std::fs::write(dts_path, dts_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", dts_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref dir) = bundle_dir {
        let raw_stem = input_path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("kernel");
        let stem = raw_stem
            .strip_suffix(".ibx.ts")
            .or_else(|| raw_stem.strip_suffix(".ts"))
            .unwrap_or(raw_stem)
            .replace('-', "_");
        if let Err(e) = emit_bundle(&checked, &stem, dir, &c_opts) {
            eprintln!("ibex3c --ibx: bundle failed: {e}");
            return ExitCode::from(1);
        }
    }

    let Some(out_path) = output else {
        return ExitCode::SUCCESS;
    };

    let eff_target = target.unwrap_or_else(|| {
        match out_path.extension().and_then(|e| e.to_str()) {
            Some("js" | "mjs") => Target::Js,
            Some("ibc") => Target::Ibc,
            _ => Target::Native,
        }
    });

    match eff_target {
        Target::Native => {
            let c_src = emit_c(&checked.module, &c_opts);
            if let Err(e) = compile_c_to_binary(&c_src, &out_path, &c_opts) {
                eprintln!("ibex3c --ibx: {e}");
                return ExitCode::from(1);
            }
        }
        Target::Js => {
            let js = emit_js(
                &checked.module,
                &JsEmitOptions {
                    esm_exports: !runner,
                    emit_runner: runner,
                },
            );
            if out_path == Path::new("-") {
                print!("{js}");
            } else if let Err(e) = std::fs::write(&out_path, js) {
                eprintln!("ibex3c --ibx: failed to write {}: {e}", out_path.display());
                return ExitCode::from(2);
            }
        }
        Target::Ibc => {
            match compile_to_ibc(&checked.module, runner) {
                Ok(ibc) => {
                    if let Err(e) = std::fs::write(&out_path, ibc) {
                        eprintln!("ibex3c --ibx: failed to write {}: {e}", out_path.display());
                        return ExitCode::from(2);
                    }
                }
                Err(e) => {
                    eprintln!("ibex3c --ibx: .ibc compile failed: {e}");
                    return ExitCode::from(1);
                }
            }
        }
    }
    ExitCode::SUCCESS
}
