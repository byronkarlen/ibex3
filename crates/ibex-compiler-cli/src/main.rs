//! `ibex3c` AOT JS/TS -> `.ibc` compiler and disassembler CLI.
//!
//! @ref LLP 0014.001#24-hardened-ibex3--ibex3c-clis — stdin/stdout piping, --diagnostics-json, --admit, limits

mod ibx_cli;

use std::{
    ffi::OsString,
    fmt::Write as _,
    io::{Read, Write},
    path::PathBuf,
    process::ExitCode,
};

use ibex_compile::{
    AdmitPolicy, BoundaryCastScope, BoundaryReport, CompileDiagnostic, CompileError, CompileLimits,
    CompileOptions, compile_file, compile_file_with_boundary_report, compile_source,
    compile_source_with_boundary_report, extract_module_dts_with_ts,
};

const USAGE: &str = "Usage:
  ibex3c <input.js|mjs|jsx|ts|tsx|-> [-o <output.ibc|bin|->] [--filename <name>] [--return-exports] [--emit-dts <out.d.ts>] [--admit] [--check-boundaries] [--check-all-casts] [--boundary-report-json] [--json|--diagnostics-json] [--max-source-mb <N>] [--max-ast-depth <N>] [--aot|--aot-size|--aot=size|--aot=speed] [--target-cpu <cpu>] [--aot-select auto|<manifest.json>|<file.cpuprofile>] [--aot-feedback <file.pgo>] [--aot-text-budget-kb <N>] [--aot-text-report] [--aot-report] [--aot-report-json] [--emit-c <out.c>] [--ubsan] [--disasm] [--typescript] [--script] [-V|--version]
  ibex3c <input.ibx.ts|-> [--ibx] [--certify] [--certify-json] [--certify-strict] [--diagnostics-json] [--target native|js|ibc] [-o <out>] [--emit-c <out.c>] [--emit-h <out.h>] [--fast] [--ubsan] [--no-main] [--runner] [--ibx-prelude]";

#[derive(Debug, Eq, PartialEq)]
struct Arguments {
    input: PathBuf,
    output: Option<PathBuf>,
    emit_c: Option<PathBuf>,
    emit_dts: Option<PathBuf>,
    filename: Option<String>,
    return_exports: bool,
    admit: bool,
    check_boundaries: bool,
    check_all_casts: bool,
    boundary_report_json: bool,
    diagnostics_json: bool,
    max_source_mb: Option<usize>,
    max_ast_depth: Option<usize>,
    aot: bool,
    aot_size: bool,
    target_cpu: Option<String>,
    aot_select: Option<PathBuf>,
    aot_feedback: Option<PathBuf>,
    aot_text_budget_kb: Option<u64>,
    aot_text_report: bool,
    aot_report: bool,
    aot_report_json: bool,
    ubsan: bool,
    disasm: bool,
    typescript: bool,
    script: bool,
    show_version: bool,
}

fn arguments(args: impl IntoIterator<Item = OsString>) -> Result<Option<Arguments>, String> {
    let mut args = args.into_iter();
    let mut input = None;
    let mut output = None;
    let mut emit_c = None;
    let mut emit_dts = None;
    let mut filename = None;
    let mut return_exports = false;
    let mut admit = false;
    let mut check_boundaries = false;
    let mut check_all_casts = false;
    let mut boundary_report_json = false;
    let mut diagnostics_json = false;
    let mut max_source_mb = None;
    let mut max_ast_depth = None;
    let mut aot = false;
    let mut aot_size = false;
    let mut target_cpu = None;
    let mut aot_select = None;
    let mut aot_feedback = None;
    let mut aot_text_budget_kb = None;
    let mut aot_text_report = false;
    let mut aot_report = false;
    let mut aot_report_json = false;
    let mut ubsan = false;
    let mut disasm = false;
    let mut typescript = false;
    let mut script = false;
    while let Some(argument) = args.next() {
        match argument.to_str() {
            Some("-h" | "--help") => return Ok(None),
            Some("-V" | "--version") => {
                return Ok(Some(Arguments {
                    input: PathBuf::new(),
                    output: None,
                    emit_c: None,
                    emit_dts: None,
                    filename: None,
                    return_exports: false,
                    admit: false,
                    check_boundaries: false,
                    check_all_casts: false,
                    boundary_report_json: false,
                    diagnostics_json: false,
                    max_source_mb: None,
                    max_ast_depth: None,
                    aot: false,
                    aot_size: false,
                    target_cpu: None,
                    aot_select: None,
                    aot_feedback: None,
                    aot_text_budget_kb: None,
                    aot_text_report: false,
                    aot_report: false,
                    aot_report_json: false,
                    ubsan: false,
                    disasm: false,
                    typescript: false,
                    script: false,
                    show_version: true,
                }));
            }
            Some("-o" | "--output") => {
                if output.is_some() {
                    return Err("output specified twice".into());
                }
                output = Some(PathBuf::from(
                    args.next().ok_or("-o requires an output path")?,
                ));
            }
            Some("--filename") => {
                let raw = args
                    .next()
                    .ok_or("--filename requires a virtual source path")?;
                filename = Some(
                    raw.to_str()
                        .ok_or("--filename must be valid UTF-8")?
                        .to_owned(),
                );
            }
            Some("--return-exports") => return_exports = true,
            Some("--emit-dts") => {
                if emit_dts.is_some() {
                    return Err("--emit-dts specified twice".into());
                }
                emit_dts = Some(PathBuf::from(
                    args.next().ok_or("--emit-dts requires an output .d.ts path")?,
                ));
            }
            Some("--admit") => admit = true,
            Some("--check-boundaries") => check_boundaries = true,
            Some("--check-all-casts") => {
                check_boundaries = true;
                check_all_casts = true;
            }
            Some("--boundary-report-json") => {
                check_boundaries = true;
                boundary_report_json = true;
            }
            Some("--diagnostics-json" | "--json") => diagnostics_json = true,
            Some("--max-source-mb") => {
                let raw = args
                    .next()
                    .ok_or("--max-source-mb requires an integer megabyte limit")?;
                let s = raw
                    .to_str()
                    .ok_or("--max-source-mb value must be valid UTF-8")?;
                let mb = s
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --max-source-mb value '{s}'"))?;
                max_source_mb = Some(mb);
            }
            Some("--max-ast-depth") => {
                let raw = args
                    .next()
                    .ok_or("--max-ast-depth requires an integer depth limit")?;
                let s = raw
                    .to_str()
                    .ok_or("--max-ast-depth value must be valid UTF-8")?;
                let d = s
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --max-ast-depth value '{s}'"))?;
                max_ast_depth = Some(d);
            }
            Some("--emit-c") => {
                if emit_c.is_some() {
                    return Err("--emit-c specified twice".into());
                }
                emit_c = Some(PathBuf::from(
                    args.next().ok_or("--emit-c requires an output path")?,
                ));
            }
            Some("--aot" | "--aot=speed") => aot = true,
            Some("--aot-size" | "--aot=size") => {
                aot = true;
                aot_size = true;
            }
            Some("--target-cpu") => {
                let raw = args
                    .next()
                    .ok_or("--target-cpu requires a CPU name (e.g. native, apple-m1, x86-64-v3)")?;
                target_cpu = Some(
                    raw.to_str()
                        .ok_or("--target-cpu must be valid UTF-8")?
                        .to_owned(),
                );
            }
            Some("--aot-select") => {
                if aot_select.is_some() {
                    return Err("--aot-select specified twice".into());
                }
                aot_select = Some(PathBuf::from(
                    args.next().ok_or("--aot-select requires a manifest path")?,
                ));
            }
            Some("--aot-feedback") => {
                if aot_feedback.is_some() {
                    return Err("--aot-feedback specified twice".into());
                }
                aot_feedback = Some(PathBuf::from(
                    args.next()
                        .ok_or("--aot-feedback requires a .pgo feedback file path")?,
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
            Some("--aot-report") => aot_report = true,
            Some("--aot-report-json") => aot_report_json = true,
            Some("--ubsan") => ubsan = true,
            Some("--disasm") => disasm = true,
            Some("--typescript") => typescript = true,
            Some("--script") => script = true,
            Some("-") => {
                if input.is_some() {
                    return Err("expected one input file".into());
                }
                input = Some(PathBuf::from("-"));
            }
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
    if aot && output.as_deref() == Some(std::path::Path::new("-")) {
        return Err("--aot cannot write native binary to stdout (-o -)".into());
    }
    if (aot_select.is_some() || aot_feedback.is_some() || aot_text_budget_kb.is_some())
        && !aot
        && emit_c.is_none()
        && !aot_text_report
    {
        return Err(
            "--aot-select, --aot-feedback, and --aot-text-budget-kb require --aot, --emit-c, or --aot-text-report"
                .into(),
        );
    }
    if output.is_none()
        && emit_c.is_none()
        && emit_dts.is_none()
        && !aot_text_report
        && !aot_report
        && !aot_report_json
        && !disasm
        && !boundary_report_json
    {
        return Err("missing -o <output.ibc>".into());
    }
    // `--emit-dts` on a module implies `--return-exports` so compiled prelude `.ibc` files
    // directly expose their module namespace for `ibex3-agent --prelude-ibc` (`LLP 0017.003 §2.1`).
    if emit_dts.is_some() && !script {
        return_exports = true;
    }
    Ok(Some(Arguments {
        input,
        output,
        emit_c,
        emit_dts,
        filename,
        return_exports,
        admit,
        check_boundaries,
        check_all_casts,
        boundary_report_json,
        diagnostics_json,
        max_source_mb,
        max_ast_depth,
        aot,
        aot_size,
        target_cpu,
        aot_select,
        aot_feedback,
        aot_text_budget_kb,
        aot_text_report,
        aot_report,
        aot_report_json,
        ubsan,
        disasm,
        typescript,
        script,
        show_version: false,
    }))
}

#[derive(Debug)]
struct RunFailure {
    message: String,
    diagnostics: Vec<CompileDiagnostic>,
}

impl From<String> for RunFailure {
    fn from(message: String) -> Self {
        Self {
            message,
            diagnostics: Vec::new(),
        }
    }
}

impl From<CompileError> for RunFailure {
    fn from(e: CompileError) -> Self {
        Self {
            message: e.message,
            diagnostics: e.diagnostics,
        }
    }
}

fn json_escape(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

fn format_diagnostics_json(err: &RunFailure) -> String {
    let mut out = String::from("{\"ok\":false,\"message\":");
    json_escape(&mut out, &err.message);
    out.push_str(",\"diagnostics\":[");
    for (i, d) in err.diagnostics.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"file\":");
        json_escape(&mut out, &d.file);
        let _ = write!(out, ",\"line\":{},\"col\":{}", d.line, d.col);
        if let Some(el) = d.end_line {
            let _ = write!(out, ",\"endLine\":{el}");
        }
        if let Some(ec) = d.end_col {
            let _ = write!(out, ",\"endCol\":{ec}");
        }
        out.push_str(",\"code\":");
        json_escape(&mut out, &d.code);
        out.push_str(",\"message\":");
        json_escape(&mut out, &d.message);
        if let Some(ref sl) = d.source_line {
            out.push_str(",\"sourceLine\":");
            json_escape(&mut out, sl);
        }
        out.push('}');
    }
    out.push_str("]}");
    out
}

fn format_boundary_report_json(rep: &BoundaryReport) -> String {
    let mut out = String::new();
    let _ = write!(
        out,
        "{{\"instrumentedNonNull\":{},\"instrumentedCasts\":{},\"instrumentedParams\":{},\"instrumentedReturns\":{},\"unchecked\":[",
        rep.instrumented_non_null,
        rep.instrumented_casts,
        rep.instrumented_params,
        rep.instrumented_returns
    );
    for (i, u) in rep.unchecked.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str("{\"file\":");
        json_escape(&mut out, &u.file);
        let _ = write!(out, ",\"line\":{},\"col\":{},\"kind\":", u.line, u.col);
        json_escape(&mut out, &u.kind);
        out.push_str(",\"typeName\":");
        json_escape(&mut out, &u.type_name);
        out.push_str(",\"reason\":");
        json_escape(&mut out, &u.reason);
        out.push('}');
    }
    out.push_str("]}");
    out
}

fn run(args: Arguments) -> Result<(), RunFailure> {
    let mut limits = CompileLimits::default();
    if let Some(mb) = args.max_source_mb {
        limits.max_source_bytes = mb.saturating_mul(1024 * 1024);
    }
    if let Some(depth) = args.max_ast_depth {
        limits.max_ast_depth = depth;
    }
    let virtual_name = args.filename.clone().unwrap_or_else(|| {
        if args.input == std::path::Path::new("-") {
            if args.typescript {
                "<stdin>.ts".to_owned()
            } else {
                "<stdin>.js".to_owned()
            }
        } else {
            args.input.to_string_lossy().into_owned()
        }
    });
    let options = CompileOptions {
        is_typescript: args.typescript,
        is_script: args.script,
        filename: virtual_name.clone(),
        return_module_namespace: args.return_exports,
        admit_policy: args.admit.then(AdmitPolicy::strict_app),
        limits,
        check_boundaries: args.check_boundaries,
        boundary_cast_scope: if args.check_all_casts {
            BoundaryCastScope::AllConcrete
        } else {
            BoundaryCastScope::TrustBoundaries
        },
        ..Default::default()
    };
    let (source_for_dts, bytes, boundary_report) = if args.input == std::path::Path::new("-") {
        let mut src = String::new();
        let cap = if options.limits.max_source_bytes > 0 {
            options.limits.max_source_bytes.saturating_add(1) as u64
        } else {
            64 * 1024 * 1024
        };
        std::io::stdin()
            .lock()
            .take(cap)
            .read_to_string(&mut src)
            .map_err(|e| format!("failed to read stdin: {e}"))?;
        if args.boundary_report_json {
            let (b, rep) = compile_source_with_boundary_report(&src, &options)?;
            (Some(src), b, Some(rep))
        } else {
            let compiled = compile_source(&src, &options)?;
            (Some(src), compiled, None)
        }
    } else {
        let (compiled, rep) = if args.boundary_report_json {
            let (b, r) = compile_file_with_boundary_report(&args.input, &options)?;
            (b, Some(r))
        } else {
            (compile_file(&args.input, &options)?, None)
        };
        let src = if args.emit_dts.is_some() {
            Some(
                std::fs::read_to_string(&args.input)
                    .map_err(|e| format!("{}: {e}", args.input.display()))?,
            )
        } else {
            None
        };
        (src, compiled, rep)
    };
    if let Some(ref dts_path) = args.emit_dts {
        let src = source_for_dts.as_deref().unwrap_or("");
        let ibc_sha = sha256_hex_bytes(&bytes);
        let extracted =
            extract_module_dts_with_ts(src, &virtual_name, Some(args.typescript), Some(&ibc_sha))?;
        for w in &extracted.warnings {
            eprintln!("ibex3c: warning: {w}");
        }
        std::fs::write(dts_path, &extracted.dts)
            .map_err(|e| format!("{}: {e}", dts_path.display()))?;
    }
    if let Some(ref rep) = boundary_report {
        println!("{}", format_boundary_report_json(rep));
        if args.output.is_none()
            && args.emit_c.is_none()
            && !args.aot_text_report
            && !args.disasm
        {
            return Ok(());
        }
    }
    let module = ibex_bc::verify_module_header(&bytes).map_err(|e| e.to_string())?;
    let ubsan = args.ubsan || std::env::var("IBEX3_AOT_UBSAN").as_deref() == Ok("1");
    let is_auto_select = args.aot_select.as_deref() == Some(std::path::Path::new("auto"));
    let manifest = match args.aot_select {
        Some(_) if is_auto_select => Some(ibex_aot::auto_select_manifest(&bytes)?),
        Some(ref path) => Some(ibex_aot::load_selection_manifest(path)?),
        None => None,
    };
    let effective_budget_kb = if is_auto_select {
        args.aot_text_budget_kb.or(Some(512))
    } else {
        args.aot_text_budget_kb
    };

    let stdout_is_ibc =
        !args.aot && args.output.as_deref() == Some(std::path::Path::new("-"));
    if args.aot_report || args.aot_report_json {
        if stdout_is_ibc {
            return Err(
                "--aot-report/--aot-report-json cannot be combined with `-o -` (stdout carries binary .ibc)"
                    .to_owned()
                    .into(),
            );
        }
        let rep = ibex_aot::analyze_module_report(&bytes)?;
        if args.aot_report_json {
            println!("{}", rep.to_json());
        } else {
            print!("{}", rep.format_text());
        }
    }

    let pgo_feedback = match args.aot_feedback {
        Some(ref path) => {
            let fb = ibex_aot::load_pgo_feedback(path)?;
            let mod_hash = ibex_aot::fnv1a64(&bytes);
            if !fb.matches_hash(mod_hash) {
                eprintln!(
                    "ibex3c: warning: PGO feedback {} hash ({:016x}) does not match module ({:016x}); ignoring feedback",
                    path.display(),
                    fb.module_hash,
                    mod_hash
                );
                None
            } else {
                Some(std::sync::Arc::new(fb))
            }
        }
        None => None,
    };
    let base_emit = ibex_aot::EmitOptions {
        trim_subsystems: args.aot_size,
        pgo_feedback,
        ..ibex_aot::EmitOptions::default()
    };

    if args.aot {
        let out_bin = args
            .output
            .as_ref()
            .ok_or_else(|| "--aot requires -o <output_bin>".to_owned())?;
        let aot_opts = ibex_aot::CompileAotOptions {
            emit_c_path: args.emit_c.clone(),
            ubsan,
            target_cpu: args.target_cpu.clone(),
            optimize_size: args.aot_size,
            ..ibex_aot::CompileAotOptions::default()
        };
        if manifest.is_some() || effective_budget_kb.is_some() || args.aot_text_report {
            // @ref LLP 0005.006#1-selective-aot-cli-per-function-text-report--absolute-__text-cap — selective AOT CLI
            let report = ibex_aot::compile_selective_aot_binary_with_emit(
                &bytes,
                out_bin,
                &aot_opts,
                &base_emit,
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
            ibex_aot::compile_aot_binary_with_emit(&bytes, out_bin, &aot_opts, &base_emit)?;
        }
    } else {
        if let Some(ref out_ibc) = args.output {
            if out_ibc == std::path::Path::new("-") {
                std::io::stdout()
                    .lock()
                    .write_all(&bytes)
                    .map_err(|e| format!("stdout: {e}"))?;
            } else {
                std::fs::write(out_ibc, &bytes)
                    .map_err(|e| format!("{}: {e}", out_ibc.display()))?;
            }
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
                    &base_emit,
                )?)
            } else {
                None
            };
        if let Some(ref c_path) = args.emit_c {
            let emit_opts = ibex_aot::EmitOptions {
                compile_mask: selective_report.as_ref().map(|r| r.compile_mask.clone()),
                ..base_emit.clone()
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
            && !stdout_is_ibc
            && let Some(report) = selective_report
        {
            print!("{}", report.format_report());
        }
    }
    if args.disasm && args.output.as_deref() != Some(std::path::Path::new("-")) {
        print!("{}", ibex_bc::disassemble_module(&module));
    }
    Ok(())
}

fn sha256_hex_bytes(bytes: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let digest = Sha256::digest(bytes);
    let mut out = String::with_capacity(64);
    for b in digest {
        let _ = write!(out, "{b:02x}");
    }
    out
}

fn main() -> ExitCode {
    let raw_args: Vec<OsString> = std::env::args_os().skip(1).collect();
    if ibx_cli::is_ibx_invocation(&raw_args) {
        return ibx_cli::run_ibx_cli(&raw_args);
    }
    let wants_json = raw_args
        .iter()
        .any(|a| a == "--diagnostics-json" || a == "--json");
    match arguments(raw_args) {
        Ok(Some(args)) => {
            if args.show_version {
                println!(
                    "ibex3c {} (ibc v{})",
                    env!("CARGO_PKG_VERSION"),
                    ibex_bc::format::IBC_VERSION
                );
                return ExitCode::SUCCESS;
            }
            let diag_json = args.diagnostics_json;
            match run(args) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    if diag_json {
                        eprintln!("{}", format_diagnostics_json(&error));
                    } else {
                        eprintln!("ibex3c: {}", error.message);
                    }
                    ExitCode::FAILURE
                }
            }
        }
        Ok(None) => {
            println!("{USAGE}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            if wants_json {
                let rf = RunFailure::from(error);
                eprintln!("{}", format_diagnostics_json(&rf));
            } else {
                eprintln!("ibex3c: {error}\n{USAGE}");
            }
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(args: &[&str]) -> Result<Option<Arguments>, String> {
        arguments(args.iter().map(OsString::from))
    }

    fn base_args(input: PathBuf, output: Option<PathBuf>) -> Arguments {
        Arguments {
            input,
            output,
            emit_c: None,
            emit_dts: None,
            filename: None,
            return_exports: false,
            admit: false,
            check_boundaries: false,
            check_all_casts: false,
            boundary_report_json: false,
            diagnostics_json: false,
            max_source_mb: None,
            max_ast_depth: None,
            aot: false,
            aot_size: false,
            target_cpu: None,
            aot_select: None,
            aot_feedback: None,
            aot_text_budget_kb: None,
            aot_text_report: false,
            aot_report: false,
            aot_report_json: false,
            ubsan: false,
            disasm: false,
            typescript: false,
            script: false,
            show_version: false,
        }
    }

    #[test]
    fn parses_paths_and_options() {
        let mut expected = base_args("file name.ts".into(), Some("file.ibc".into()));
        expected.disasm = true;
        assert_eq!(
            parse(&["file name.ts", "--disasm", "-o", "file.ibc"]).unwrap(),
            Some(expected)
        );
        let mut expected_aot = base_args("app.js".into(), Some("app".into()));
        expected_aot.emit_c = Some("app.c".into());
        expected_aot.aot = true;
        expected_aot.aot_select = Some("hot.json".into());
        expected_aot.aot_feedback = Some("train.pgo".into());
        expected_aot.aot_text_budget_kb = Some(32);
        expected_aot.aot_text_report = true;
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
                "--aot-feedback",
                "train.pgo",
                "--aot-text-budget-kb",
                "32",
                "--aot-text-report",
            ])
            .unwrap(),
            Some(expected_aot)
        );
        assert_eq!(parse(&["--help"]).unwrap(), None);
    }

    #[test]
    fn parses_stdin_stdout_and_agent_flags() {
        let parsed = parse(&[
            "-",
            "-o",
            "-",
            "--filename",
            "agent.ts",
            "--typescript",
            "--return-exports",
            "--admit",
            "--diagnostics-json",
            "--max-source-mb",
            "2",
            "--max-ast-depth",
            "128",
        ])
        .unwrap()
        .unwrap();
        assert_eq!(parsed.input, PathBuf::from("-"));
        assert_eq!(parsed.output, Some(PathBuf::from("-")));
        assert_eq!(parsed.filename.as_deref(), Some("agent.ts"));
        assert!(parsed.typescript);
        assert!(parsed.return_exports);
        assert!(parsed.admit);
        assert!(parsed.diagnostics_json);
        assert_eq!(parsed.max_source_mb, Some(2));
        assert_eq!(parsed.max_ast_depth, Some(128));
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
            &["--aot", "a.js", "-o", "-"][..],
        ] {
            assert!(parse(args).is_err(), "{args:?}");
        }
    }

    #[test]
    fn compiles_typescript_and_preserves_output_on_failure() {
        let directory =
            std::env::temp_dir().join(format!("ibex3c-test-{}-io", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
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
        let config = || base_args(input.clone(), Some(output.clone()));
        run(config()).unwrap();
        let bytes = std::fs::read(&output).unwrap();
        let module = ibex_bc::verify_module_header(&bytes).unwrap();
        for id in 0..module.header.num_functions {
            ibex_bc::verify_function(&module, id).unwrap();
        }
        std::fs::write(&input, "function (").unwrap();
        let error = run(config()).unwrap_err();
        assert!(error.message.contains("input.ts"));
        assert!(!error.diagnostics.is_empty());
        let json = format_diagnostics_json(&error);
        assert!(json.contains("\"code\":\"E_SYNTAX\""));
        assert_eq!(std::fs::read(&output).unwrap(), bytes);
    }

    #[test]
    fn links_relative_imports_and_preserves_artifact_on_dependency_error() {
        let directory =
            std::env::temp_dir().join(format!("ibex3c-test-{}-imports", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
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
        let config = || base_args(input.clone(), Some(output.clone()));
        run(config()).unwrap();
        let bytes = std::fs::read(&output).unwrap();
        let module = ibex_bc::verify_module_header(&bytes).unwrap();
        for id in 0..module.header.num_functions {
            ibex_bc::verify_function(&module, id).unwrap();
        }
        std::fs::write(&dependency, "function (").unwrap();
        assert!(run(config()).unwrap_err().message.contains("dependency.ts"));
        assert_eq!(std::fs::read(&output).unwrap(), bytes);
    }

    #[test]
    fn emit_dts_implies_return_exports_and_binds_ibc_sha256() {
        let directory =
            std::env::temp_dir().join(format!("ibex3c-test-{}-dts", std::process::id()));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir(&directory).unwrap();
        let input = directory.join("prelude.ts");
        let output = directory.join("prelude.ibc");
        let dts_out = directory.join("prelude.d.ts");
        std::fs::write(
            &input,
            "interface Vec2 { x: number; y: number; }\nexport function dot(a: Vec2, b: Vec2): number { return a.x * b.x + a.y * b.y; }\n",
        )
        .unwrap();
        let parsed = parse(&[
            input.to_str().unwrap(),
            "-o",
            output.to_str().unwrap(),
            "--emit-dts",
            dts_out.to_str().unwrap(),
        ])
        .unwrap()
        .unwrap();
        assert!(parsed.return_exports, "--emit-dts must imply --return-exports");
        run(parsed).unwrap();
        let ibc = std::fs::read(&output).unwrap();
        let dts = std::fs::read_to_string(&dts_out).unwrap();
        assert_eq!(
            ibex_compile::parse_dts_ibc_sha256_header(&dts).unwrap().as_deref(),
            Some(sha256_hex_bytes(&ibc).as_str())
        );
        assert!(dts.contains("interface Vec2"));
        assert!(dts.contains("export function dot(a: Vec2, b: Vec2): number;"));
        let _ = std::fs::remove_dir_all(&directory);
    }

    #[test]
    fn boundary_report_json_and_check_boundaries_support_multi_file_static_imports() {
        let directory = std::env::temp_dir().join(format!(
            "ibex3c-test-{}-boundary-imports",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&directory);
        std::fs::create_dir(&directory).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(directory.clone());
        let dep = directory.join("helper.ts");
        let entry = directory.join("app.mts");
        let output = directory.join("app.ibc");
        std::fs::write(
            &dep,
            "export function inc(x: number): number { return x + 1; }\n",
        )
        .unwrap();
        std::fs::write(
            &entry,
            "import { inc } from './helper.ts';\nconst v: number | null = 1;\nexport default inc(v!);\n",
        )
        .unwrap();

        let mut cfg = base_args(entry.clone(), Some(output.clone()));
        cfg.return_exports = true;
        cfg.check_boundaries = true;
        cfg.boundary_report_json = true;
        run(cfg).unwrap();

        let bytes = std::fs::read(&output).unwrap();
        let module = ibex_bc::verify_module_header(&bytes).unwrap();
        for id in 0..module.header.num_functions {
            ibex_bc::verify_function(&module, id).unwrap();
        }
    }

    #[test]
    fn ibx_cli_compiles_native_js_ibc_and_header() {
        let dir = std::env::temp_dir().join(format!("ibex3c-test-{}-ibx", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir).unwrap();
        struct Cleanup(PathBuf);
        impl Drop for Cleanup {
            fn drop(&mut self) {
                let _ = std::fs::remove_dir_all(&self.0);
            }
        }
        let _cleanup = Cleanup(dir.clone());

        let src_path = dir.join("dot.ibx.ts");
        std::fs::write(
            &src_path,
            r#"
// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function dot(a: Float64Array, b: Float64Array): f64 {
    let s: f64 = 0.0;
    for (let i = 0; i < a.length; i++) {
        s += a[i] * b[i];
    }
    return s;
}
function main(): f64 {
    const a = new Float64Array(4);
    const b = new Float64Array(4);
    for (let i = 0; i < 4; i++) {
        a[i] = f64(i + 1);
        b[i] = f64(10);
    }
    return dot(a, b);
}
"#,
        )
        .unwrap();

        let js_out = dir.join("dot.mjs");
        let ibc_out = dir.join("dot.ibc");
        let bin_out = dir.join("dot_bin");
        let hdr_out = dir.join("dot.h");

        assert!(ibx_cli::is_ibx_invocation(&[OsString::from(&src_path)]));
        assert_eq!(
            ibx_cli::run_ibx_cli(&[
                OsString::from(&src_path),
                OsString::from("--certify-json"),
                OsString::from("--target"),
                OsString::from("js"),
                OsString::from("--emit-h"),
                OsString::from(&hdr_out),
                OsString::from("-o"),
                OsString::from(&js_out),
            ]),
            ExitCode::SUCCESS
        );
        assert!(std::fs::read_to_string(&js_out).unwrap().contains("export function dot"));
        assert!(std::fs::read_to_string(&hdr_out).unwrap().contains("ibx_dot"));

        assert_eq!(
            ibx_cli::run_ibx_cli(&[
                OsString::from(&src_path),
                OsString::from("--target"),
                OsString::from("ibc"),
                OsString::from("--runner"),
                OsString::from("-o"),
                OsString::from(&ibc_out),
            ]),
            ExitCode::SUCCESS
        );
        let ibc_bytes = std::fs::read(&ibc_out).unwrap();
        ibex_bc::verify_module_header(&ibc_bytes).unwrap();

        assert_eq!(
            ibx_cli::run_ibx_cli(&[
                OsString::from(&src_path),
                OsString::from("--target"),
                OsString::from("native"),
                OsString::from("--fast"),
                OsString::from("-o"),
                OsString::from(&bin_out),
            ]),
            ExitCode::SUCCESS
        );
        let out = std::process::Command::new(&bin_out).output().unwrap();
        assert!(out.status.success());
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "OK 100");
    }
}
