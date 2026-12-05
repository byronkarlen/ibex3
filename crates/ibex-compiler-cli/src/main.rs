//! `ibex3c` AOT JS/TS -> `.ibc` compiler and disassembler CLI.

use std::{ffi::OsString, path::PathBuf, process::ExitCode};

use ibex_compile::{CompileOptions, compile_file};

const USAGE: &str = "Usage: ibex3c <input.js|mjs|jsx|ts|tsx> -o <output.ibc|bin> [--aot] [--aot-select auto|<manifest.json>|<file.cpuprofile>] [--aot-text-budget-kb <N>] [--aot-text-report] [--emit-c <out.c>] [--ubsan] [--disasm] [--typescript]";

#[derive(Debug, Eq, PartialEq)]
struct Arguments {
    input: PathBuf,
    output: Option<PathBuf>,
    emit_c: Option<PathBuf>,
    aot: bool,
    aot_select: Option<PathBuf>,
    aot_text_budget_kb: Option<u64>,
    aot_text_report: bool,
    ubsan: bool,
    disasm: bool,
    typescript: bool,
    script: bool,
}

fn arguments(args: impl IntoIterator<Item = OsString>) -> Result<Option<Arguments>, String> {
    let mut args = args.into_iter();
    let mut input = None;
    let mut output = None;
    let mut emit_c = None;
    let mut aot = false;
    let mut aot_select = None;
    let mut aot_text_budget_kb = None;
    let mut aot_text_report = false;
    let mut ubsan = false;
    let mut disasm = false;
    let mut typescript = false;
    let mut script = false;
    while let Some(argument) = args.next() {
        match argument.to_str() {
            Some("-h" | "--help") => return Ok(None),
            Some("-o" | "--output") => {
                if output.is_some() {
                    return Err("output specified twice".into());
                }
                output = Some(PathBuf::from(
                    args.next().ok_or("-o requires an output path")?,
                ));
            }
            Some("--emit-c") => {
                if emit_c.is_some() {
                    return Err("--emit-c specified twice".into());
                }
                emit_c = Some(PathBuf::from(
                    args.next().ok_or("--emit-c requires an output path")?,
                ));
            }
            Some("--aot") => aot = true,
            Some("--aot-select") => {
                if aot_select.is_some() {
                    return Err("--aot-select specified twice".into());
                }
                aot_select = Some(PathBuf::from(
                    args.next().ok_or("--aot-select requires a manifest path")?,
                ));
            }
            Some("--aot-text-budget-kb") => {
                if aot_text_budget_kb.is_some() {
                    return Err("--aot-text-budget-kb specified twice".into());
                }
                let raw = args
                    .next()
                    .ok_or("--aot-text-budget-kb requires a non-negative integer KiB budget")?;
                let raw_str = raw
                    .to_str()
                    .ok_or("--aot-text-budget-kb value must be valid UTF-8")?;
                let kb = raw_str
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --aot-text-budget-kb value '{raw_str}'"))?;
                aot_text_budget_kb = Some(kb);
            }
            Some("--aot-text-report") => aot_text_report = true,
            Some("--ubsan") => ubsan = true,
            Some("--disasm") => disasm = true,
            Some("--typescript") => typescript = true,
            Some("--script") => script = true,
            Some(flag) if flag.starts_with('-') => return Err(format!("unknown option {flag}")),
            _ => {
                if input.is_some() {
                    return Err("expected one input file".into());
                }
                input = Some(PathBuf::from(argument));
            }
        }
    }
    let input = input.ok_or("missing input file")?;
    if aot && output.is_none() {
        return Err("--aot requires -o <output_bin>".into());
    }
    if (aot_select.is_some() || aot_text_budget_kb.is_some())
        && !aot
        && emit_c.is_none()
        && !aot_text_report
    {
        return Err(
            "--aot-select and --aot-text-budget-kb require --aot, --emit-c, or --aot-text-report"
                .into(),
        );
    }
    if output.is_none() && emit_c.is_none() && !aot_text_report {
        return Err("missing -o <output.ibc>".into());
    }
    Ok(Some(Arguments {
        input,
        output,
        emit_c,
        aot,
        aot_select,
        aot_text_budget_kb,
        aot_text_report,
        ubsan,
        disasm,
        typescript,
        script,
    }))
}

fn run(args: Arguments) -> Result<(), String> {
    let options = CompileOptions {
        is_typescript: args.typescript,
        is_script: args.script,
        filename: args.input.to_string_lossy().into_owned(),
        ..Default::default()
    };
    let bytes = compile_file(&args.input, &options).map_err(|e| e.to_string())?;
    let module = ibex_bc::verify_module_header(&bytes).map_err(|e| e.to_string())?;
    let ubsan = args.ubsan || std::env::var("IBEX3_AOT_UBSAN").as_deref() == Ok("1");
    let is_auto_select = args.aot_select.as_deref() == Some(std::path::Path::new("auto"));
    let manifest = match args.aot_select {
        Some(_) if is_auto_select => Some(ibex_aot::auto_select_manifest(&bytes)?),
        Some(ref path) => Some(ibex_aot::load_selection_manifest(path)?),
        None => None,
    };
    let effective_budget_kb = if is_auto_select {
        args.aot_text_budget_kb.or(Some(128))
    } else {
        args.aot_text_budget_kb
    };

    if args.aot {
        let out_bin = args.output.as_ref().ok_or("--aot requires -o <output_bin>")?;
        let aot_opts = ibex_aot::CompileAotOptions {
            emit_c_path: args.emit_c.clone(),
            ubsan,
            ..ibex_aot::CompileAotOptions::default()
        };
        if manifest.is_some() || effective_budget_kb.is_some() || args.aot_text_report {
            // @ref LLP 0005.006#1-selective-aot-cli-per-function-text-report--absolute-__text-cap — selective AOT CLI
            let report = ibex_aot::compile_selective_aot_binary(
                &bytes,
                out_bin,
                &aot_opts,
                manifest.as_ref(),
                effective_budget_kb,
            )?;
            for sel in &report.unmatched_selectors {
                eprintln!("ibex3c: warning: AOT selector \"{sel}\" matched no function in module");
            }
            if args.aot_text_report {
                print!("{}", report.format_report());
            }
        } else {
            ibex_aot::compile_aot_binary(&bytes, out_bin, &aot_opts)?;
        }
    } else {
        if let Some(ref out_ibc) = args.output {
            std::fs::write(out_ibc, &bytes).map_err(|e| format!("{}: {e}", out_ibc.display()))?;
        }
        let selective_report =
            if manifest.is_some() || effective_budget_kb.is_some() || args.aot_text_report {
                let aot_opts = ibex_aot::CompileAotOptions {
                    ubsan,
                    ..ibex_aot::CompileAotOptions::default()
                };
                Some(ibex_aot::plan_selective_aot(
                    &bytes,
                    manifest.as_ref(),
                    effective_budget_kb,
                    &aot_opts,
                    &ibex_aot::EmitOptions::default(),
                )?)
            } else {
                None
            };
        if let Some(ref c_path) = args.emit_c {
            let emit_opts = ibex_aot::EmitOptions {
                compile_mask: selective_report.as_ref().map(|r| r.compile_mask.clone()),
                ..ibex_aot::EmitOptions::default()
            };
            let c_src = ibex_aot::emit_c_module_with_options(&bytes, &emit_opts)?;
            std::fs::write(c_path, c_src).map_err(|e| format!("{}: {e}", c_path.display()))?;
        }
        if let Some(ref report) = selective_report {
            for sel in &report.unmatched_selectors {
                eprintln!("ibex3c: warning: AOT selector \"{sel}\" matched no function in module");
            }
        }
        if args.aot_text_report
            && let Some(report) = selective_report
        {
            print!("{}", report.format_report());
        }
    }
    if args.disasm {
        print!("{}", ibex_bc::disassemble_module(&module));
    }
    Ok(())
}

fn main() -> ExitCode {
    match arguments(std::env::args_os().skip(1)) {
        Ok(Some(args)) => match run(args) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("ibex3c: {error}");
                ExitCode::FAILURE
            }
        },
        Ok(None) => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("ibex3c: {error}\n{USAGE}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Result<Option<Arguments>, String> {
        arguments(args.iter().map(OsString::from))
    }

    #[test]
    fn parses_paths_and_options() {
        assert_eq!(
            parse(&["file name.ts", "--disasm", "-o", "file.ibc"]).unwrap(),
            Some(Arguments {
                input: "file name.ts".into(),
                output: Some("file.ibc".into()),
                emit_c: None,
                aot: false,
                aot_select: None,
                aot_text_budget_kb: None,
                aot_text_report: false,
                ubsan: false,
                disasm: true,
                typescript: false,
                script: false,
            })
        );
        assert_eq!(
            parse(&[
                "--aot",
                "app.js",
                "-o",
                "app",
                "--emit-c",
                "app.c",
                "--aot-select",
                "hot.json",
                "--aot-text-budget-kb",
                "32",
                "--aot-text-report",
            ])
            .unwrap(),
            Some(Arguments {
                input: "app.js".into(),
                output: Some("app".into()),
                emit_c: Some("app.c".into()),
                aot: true,
                aot_select: Some("hot.json".into()),
                aot_text_budget_kb: Some(32),
                aot_text_report: true,
                ubsan: false,
                disasm: false,
                typescript: false,
                script: false,
            })
        );
        assert_eq!(parse(&["--help"]).unwrap(), None);
    }

    #[test]
    fn rejects_missing_or_ambiguous_arguments() {
        for args in [
            &[][..],
            &["file.js"][..],
            &["file.js", "-o"][..],
            &["a.js", "b.js", "-o", "out.ibc"][..],
            &["a.js", "--unknown"][..],
            &["a.js", "-o", "a.ibc", "-o", "b.ibc"][..],
            &["a.js", "--aot-select"][..],
            &["a.js", "--aot-text-budget-kb", "nope"][..],
            &["a.js", "-o", "a.ibc", "--aot-select", "hot.json"][..],
            &["a.js", "-o", "a.ibc", "--aot-text-budget-kb", "16"][..],
        ] {
            assert!(parse(args).is_err(), "{args:?}");
        }
    }

    #[test]
    fn compiles_typescript_and_preserves_output_on_failure() {
        let directory = std::env::temp_dir().join(format!("ibex3c-test-{}-io", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(directory.clone());
        let input = directory.join("input.ts");
        let output = directory.join("output.ibc");
        std::fs::write(
            &input,
            "function add(a:number,b:number):number{return a+b;} add(1,2);",
        )
        .unwrap();
        let config = || Arguments {
            input: input.clone(),
            output: Some(output.clone()),
            emit_c: None,
            aot: false,
            aot_select: None,
            aot_text_budget_kb: None,
            aot_text_report: false,
            ubsan: false,
            disasm: false,
            typescript: false,
            script: false,
        };
        run(config()).unwrap();
        let bytes = std::fs::read(&output).unwrap();
        let module = ibex_bc::verify_module_header(&bytes).unwrap();
        for id in 0..module.header.num_functions {
            ibex_bc::verify_function(&module, id).unwrap();
        }
        std::fs::write(&input, "function (").unwrap();
        let error = run(config()).unwrap_err();
        assert!(error.contains("input.ts"));
        assert_eq!(std::fs::read(&output).unwrap(), bytes);
    }

    #[test]
    fn links_relative_imports_and_preserves_artifact_on_dependency_error() {
        let directory =
            std::env::temp_dir().join(format!("ibex3c-test-{}-imports", std::process::id()));
        std::fs::create_dir(&directory).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(directory.clone());
        let dependency = directory.join("dependency.ts");
        let input = directory.join("input.mjs");
        let output = directory.join("output.ibc");
        std::fs::write(&dependency, "export const value:number=3;").unwrap();
        std::fs::write(
            &input,
            "import {value} from './dependency.ts';globalThis.answer=value;",
        )
        .unwrap();
        let config = || Arguments {
            input: input.clone(),
            output: Some(output.clone()),
            emit_c: None,
            aot: false,
            aot_select: None,
            aot_text_budget_kb: None,
            aot_text_report: false,
            ubsan: false,
            disasm: false,
            typescript: false,
            script: false,
        };
        run(config()).unwrap();
        let bytes = std::fs::read(&output).unwrap();
        let module = ibex_bc::verify_module_header(&bytes).unwrap();
        for id in 0..module.header.num_functions {
            ibex_bc::verify_function(&module, id).unwrap();
        }
        std::fs::write(&dependency, "function (").unwrap();
        assert!(run(config()).unwrap_err().contains("dependency.ts"));
        assert_eq!(std::fs::read(&output).unwrap(), bytes);
    }
}
