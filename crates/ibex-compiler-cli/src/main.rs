//! `ibex3c` AOT JS/TS -> `.ibc` compiler and disassembler CLI.

use std::{ffi::OsString, path::PathBuf, process::ExitCode};

use ibex_compile::{CompileOptions, compile_file};

const USAGE: &str = "Usage: ibex3c <input.js|mjs|ts|tsx> -o <output.ibc> [--disasm] [--typescript]";

#[derive(Debug, Eq, PartialEq)]
struct Arguments {
    input: PathBuf,
    output: PathBuf,
    disasm: bool,
    typescript: bool,
}

fn arguments(args: impl IntoIterator<Item = OsString>) -> Result<Option<Arguments>, String> {
    let mut args = args.into_iter();
    let mut input = None;
    let mut output = None;
    let mut disasm = false;
    let mut typescript = false;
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
            Some("--disasm") => disasm = true,
            Some("--typescript") => typescript = true,
            Some(flag) if flag.starts_with('-') => return Err(format!("unknown option {flag}")),
            _ => {
                if input.is_some() {
                    return Err("expected one input file".into());
                }
                input = Some(PathBuf::from(argument));
            }
        }
    }
    Ok(Some(Arguments {
        input: input.ok_or("missing input file")?,
        output: output.ok_or("missing -o <output.ibc>")?,
        disasm,
        typescript,
    }))
}

fn run(args: Arguments) -> Result<(), String> {
    let options = CompileOptions {
        is_typescript: args.typescript,
        filename: args.input.to_string_lossy().into_owned(),
    };
    let bytes = compile_file(&args.input, &options).map_err(|e| e.to_string())?;
    let module = ibex_bc::verify_module_header(&bytes).map_err(|e| e.to_string())?;
    std::fs::write(&args.output, &bytes).map_err(|e| format!("{}: {e}", args.output.display()))?;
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
                output: "file.ibc".into(),
                disasm: true,
                typescript: false,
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
            output: output.clone(),
            disasm: false,
            typescript: false,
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
            output: output.clone(),
            disasm: false,
            typescript: false,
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
