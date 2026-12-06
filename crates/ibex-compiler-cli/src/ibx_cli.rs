//! `ibex3c --ibx` sub-driver for Ibex TS (`*.ibx.ts`) certification, native C11, plain JS, and `.ibc`.
//!
//! @ref LLP 0017#4-architecture--implementation-plan-cratesibex-ts — ibex3c --ibx CLI

use std::ffi::OsString;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ibex_ts::{
    CEmitOptions, JsEmitOptions, check_and_certify, compile_c_to_binary, compile_to_ibc, emit_c,
    emit_h, emit_js, format_diagnostics_human, format_diagnostics_json, ibex_ts_prelude,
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
                    "Usage: ibex3c --ibx <input.ibx.ts|-> [--target native|js|ibc] [-o <out>] [--emit-c <out.c>] [--emit-h <out.h>] [--certify] [--certify-json] [--certify-strict] [--diagnostics-json] [--fast] [--ubsan] [--no-main] [--runner] [--ibx-prelude]"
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

    let (vname, src) = if input_path == Path::new("-") {
        let mut buf = String::new();
        if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
            eprintln!("ibex3c --ibx: failed to read stdin: {e}");
            return ExitCode::from(2);
        }
        (filename.unwrap_or_else(|| "<stdin>.ibx.ts".into()), buf)
    } else {
        match std::fs::read_to_string(&input_path) {
            Ok(s) => (
                filename.unwrap_or_else(|| input_path.to_string_lossy().into_owned()),
                s,
            ),
            Err(e) => {
                eprintln!("ibex3c --ibx: failed to read {}: {e}", input_path.display());
                return ExitCode::from(2);
            }
        }
    };

    let checked = match check_and_certify(&vname, &src, certify_strict) {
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
