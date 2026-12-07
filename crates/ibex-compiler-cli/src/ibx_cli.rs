//! `ibex3c --ibx` sub-driver for Ibex TS (`*.ibx.ts`) certification, native C11, plain JS, and `.ibc`.
//!
//! @ref LLP 0017#4-architecture--implementation-plan-cratesibex-ts — ibex3c --ibx CLI

use std::ffi::OsString;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ibex_ts::{
    CEmitOptions, ContractMode, FalsifyOptions, JsEmitOptions, ModuleTheoremLock, SelfAuditOptions,
    analyze_spec_strength, apply_diagnostic_fixes, check_and_certify_path,
    check_and_certify_path_with_entry_src, check_and_certify_path_with_report,
    check_and_certify_with_report, check_embeddable_module, check_theorem_lock,
    compile_c_to_binary, compile_to_ibc, emit_bundle_with_package, emit_c, emit_dts, emit_h_named,
    emit_jni_c, emit_js, emit_kt, emit_modulemap, emit_proguard, emit_rs, emit_seam_rs, emit_swift,
    falsify_module, format_diagnostics_human, format_diagnostics_json, format_facts_at_file_line,
    format_facts_at_file_line_json, format_repair_packets_json, ibex_ts_prelude, sanitize_c_stem,
    self_audit_module,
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
    let mut emit_swift_path: Option<PathBuf> = None;
    let mut emit_modulemap_path: Option<PathBuf> = None;
    let mut emit_kt_path: Option<PathBuf> = None;
    let mut emit_jni_c_path: Option<PathBuf> = None;
    let mut emit_proguard_path: Option<PathBuf> = None;
    let mut emit_dts_path: Option<PathBuf> = None;
    let mut bundle_dir: Option<PathBuf> = None;
    let mut module_name: Option<String> = None;
    let mut symbol_prefix: Option<String> = None;
    let mut jvm_package: Option<String> = None;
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
    let mut contracts_mode = ContractMode::Erase;
    let mut run_verify = false;
    let mut run_falsify = false;
    let mut run_explain = false;
    let mut run_self_audit = false;
    let mut run_spec_strength = false;
    let mut spec_lock_baseline: Option<PathBuf> = None;
    let mut facts_at_spec: Option<(Option<String>, u32)> = None;

    let mut i = 0;
    while i < args.len() {
        let s = args[i].to_string_lossy();
        match s.as_ref() {
            "--ibx" => {}
            "--ibx-prelude" => show_prelude = true,
            "--certify" => certify = true,
            "--verify" => {
                certify = true;
                run_verify = true;
            }
            "--falsify" => run_falsify = true,
            "--explain" => run_explain = true,
            "--self-audit" | "--probe-unreachable" => run_self_audit = true,
            "--spec-strength" => run_spec_strength = true,
            "--spec-lock" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --spec-lock requires a baseline .ibx.ts path");
                    return ExitCode::from(2);
                };
                if v.to_string_lossy().starts_with('-') {
                    eprintln!(
                        "ibex3c --ibx: --spec-lock requires a baseline .ibx.ts path (got flag `{}`)",
                        v.to_string_lossy()
                    );
                    return ExitCode::from(2);
                }
                spec_lock_baseline = Some(PathBuf::from(v));
            }
            "--facts-at" => {
                i += 1;
                let Some(raw) = args.get(i).and_then(|x| x.to_str()) else {
                    eprintln!("ibex3c --ibx: --facts-at requires `<line>` or `<file>:<line>`");
                    return ExitCode::from(2);
                };
                if let Ok(line) = raw.parse::<u32>() {
                    facts_at_spec = Some((None, line));
                } else if let Some((file_part, line_part)) = raw.rsplit_once(':')
                    && !file_part.is_empty()
                    && let Ok(line) = line_part.parse::<u32>()
                {
                    facts_at_spec = Some((Some(file_part.to_owned()), line));
                } else {
                    eprintln!("ibex3c --ibx: --facts-at requires `<line>` or `<file>:<line>`");
                    return ExitCode::from(2);
                }
            }
            "--contracts" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    eprintln!("ibex3c --ibx: --contracts requires erase|boundary|check");
                    return ExitCode::from(2);
                };
                contracts_mode = match v {
                    "erase" => ContractMode::Erase,
                    "boundary" => ContractMode::Boundary,
                    "check" => ContractMode::Check,
                    other => {
                        eprintln!("ibex3c --ibx: unknown --contracts mode `{other}` (expected erase|boundary|check)");
                        return ExitCode::from(2);
                    }
                };
            }
            "--contracts=erase" => contracts_mode = ContractMode::Erase,
            "--contracts=boundary" => contracts_mode = ContractMode::Boundary,
            "--contracts=check" => contracts_mode = ContractMode::Check,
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
            "--emit-swift" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-swift requires a path");
                    return ExitCode::from(2);
                };
                emit_swift_path = Some(PathBuf::from(v));
            }
            "--emit-modulemap" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-modulemap requires a path");
                    return ExitCode::from(2);
                };
                emit_modulemap_path = Some(PathBuf::from(v));
            }
            "--emit-kt" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-kt requires a path");
                    return ExitCode::from(2);
                };
                emit_kt_path = Some(PathBuf::from(v));
            }
            "--emit-jni-c" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-jni-c requires a path");
                    return ExitCode::from(2);
                };
                emit_jni_c_path = Some(PathBuf::from(v));
            }
            "--emit-proguard" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("ibex3c --ibx: --emit-proguard requires a path");
                    return ExitCode::from(2);
                };
                emit_proguard_path = Some(PathBuf::from(v));
            }
            "--module-name" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    eprintln!("ibex3c --ibx: --module-name requires UTF-8 identifier");
                    return ExitCode::from(2);
                };
                module_name = Some(v.to_owned());
            }
            "--symbol-prefix" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    eprintln!("ibex3c --ibx: --symbol-prefix requires UTF-8 string");
                    return ExitCode::from(2);
                };
                symbol_prefix = Some(v.to_owned());
            }
            "--jvm-package" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    eprintln!("ibex3c --ibx: --jvm-package requires UTF-8 package name");
                    return ExitCode::from(2);
                };
                jvm_package = Some(v.to_owned());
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
                    "Usage: ibex3c --ibx <input.ibx.ts|-> [--target native|js|ibc] [-o <out>] [--emit-c <out.c>] [--emit-h <out.h>] [--emit-rs <out.rs>] [--emit-seam-rs <out_seam.rs>] [--emit-dts <out.d.ts>] [--emit-swift <out.swift>] [--emit-modulemap <out.modulemap>] [--emit-kt <out.kt>] [--emit-jni-c <out_jni.c>] [--emit-proguard <out.pro>] [--bundle <dir>] [--module-name <name>] [--symbol-prefix <pfx>] [--jvm-package <pkg>] [--filename <virtual.ibx.ts>] [--contracts=erase|boundary|check] [--verify] [--falsify] [--self-audit] [--spec-lock <file>] [--spec-strength] [--explain] [--facts-at [file:]<line>] [--fix] [--fix-dry-run] [--certify] [--certify-json] [--certify-strict] [--diagnostics-json] [--fast] [--ubsan] [--no-main] [--runner] [--ibx-prelude]"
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
        let Ok(orig_src) = std::fs::read_to_string(&input_path) else {
            eprintln!("ibex3c --ibx: failed to read {}", input_path.display());
            return ExitCode::from(2);
        };
        let mut src = orig_src.clone();
        let canon_in = std::fs::canonicalize(&input_path).unwrap_or_else(|_| input_path.clone());
        let canon_str = canon_in.to_string_lossy().into_owned();
        let raw_str = input_path.to_string_lossy().into_owned();
        let mut total_edits = 0usize;
        for _ in 0..4 {
            let res = if fix_dry_run {
                check_and_certify_path_with_entry_src(&input_path, Some(&src), certify_strict)
                    .map_err(|(d, _)| d)
            } else {
                check_and_certify_path(&input_path, certify_strict)
            };
            match res {
                Ok(_) => break,
                Err(diags) => {
                    let entry_diags: Vec<_> = diags
                        .into_iter()
                        .filter(|d| d.file == canon_str || d.file == raw_str)
                        .collect();
                    let (next, applied) = apply_diagnostic_fixes(&src, &entry_diags);
                    if applied == 0 {
                        break;
                    }
                    src = next;
                    total_edits += applied;
                    if !fix_dry_run
                        && let Err(e) = std::fs::write(&input_path, &src)
                    {
                        eprintln!("ibex3c --ibx: failed to write {}: {e}", input_path.display());
                        return ExitCode::from(2);
                    }
                }
            }
        }
        if fix_dry_run {
            print!("{src}");
            return ExitCode::SUCCESS;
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
        check_and_certify_with_report(&vname, &buf, certify_strict)
    } else {
        check_and_certify_path_with_report(&input_path, certify_strict)
    };
    let json_stdout_active = certify_json || diagnostics_json || run_explain;
    let checked = match checked {
        Ok(c) => c,
        Err((diags, maybe_report)) => {
            if json_stdout_active {
                let mut parts: Vec<String> = Vec::new();
                if diagnostics_json || certify_json {
                    let dj = format_diagnostics_json(&diags);
                    if let Some(inner) = strip_json_braces_and_ok(&dj) {
                        parts.push(inner.to_owned());
                    }
                } else {
                    eprintln!("{}", format_diagnostics_human(&diags));
                }
                if run_explain {
                    let pj = match &maybe_report {
                        Some(rep) => format_repair_packets_json(&rep.repair_packets),
                        None => "{\"repairPackets\":[]}".to_owned(),
                    };
                    if let Some(inner) = strip_json_braces_and_ok(&pj) {
                        parts.push(inner.to_owned());
                    }
                }
                if let Some((ref ff, line)) = facts_at_spec {
                    let fj = match &maybe_report {
                        Some(rep) => format_facts_at_file_line_json(&rep.line_facts, ff.as_deref(), line),
                        None => format!("{{\"requestedLine\":{line},\"found\":false,\"facts\":[]}}"),
                    };
                    parts.push(format!("\"factsAt\":{fj}"));
                }
                println!("{{\"ok\":false,{}}}", parts.join(","));
            } else {
                eprintln!("{}", format_diagnostics_human(&diags));
                if let Some((ref ff, line)) = facts_at_spec
                    && let Some(ref rep) = maybe_report
                {
                    print!("{}", format_facts_at_file_line(&rep.line_facts, ff.as_deref(), line));
                }
            }
            return ExitCode::from(1);
        }
    };

    let mut json_parts: Vec<String> = Vec::new();
    let mut overall_ok = true;
    let mut has_diagnostics_field = false;

    if certify {
        if json_stdout_active && (certify_json || diagnostics_json) {
            let cj = checked.report.format_json();
            if let Some(inner) = strip_json_braces_and_ok(&cj)
                && !inner.is_empty()
            {
                json_parts.push(inner.to_owned());
            }
        } else if !json_stdout_active {
            print!("{}", checked.report.format_human());
        } else {
            eprint!("{}", checked.report.format_human());
        }
    }
    if diagnostics_json {
        json_parts.push("\"diagnostics\":[]".to_owned());
        has_diagnostics_field = true;
    }
    if run_explain {
        let pj = format_repair_packets_json(&checked.report.repair_packets);
        if let Some(inner) = strip_json_braces_and_ok(&pj)
            && !inner.is_empty()
        {
            json_parts.push(inner.to_owned());
        }
    }

    if let Some((ref ff, line)) = facts_at_spec {
        if json_stdout_active {
            let fj = format_facts_at_file_line_json(&checked.report.line_facts, ff.as_deref(), line);
            json_parts.push(format!("\"factsAt\":{fj}"));
        } else {
            print!("{}", format_facts_at_file_line(&checked.report.line_facts, ff.as_deref(), line));
        }
    }

    if run_self_audit {
        match self_audit_module(&checked, &SelfAuditOptions::default()) {
            Ok(ar) => {
                if !ar.ok {
                    overall_ok = false;
                }
                if json_stdout_active {
                    json_parts.push(format!("\"selfAudit\":{}", ar.format_json()));
                } else {
                    print!("{}", ar.format_human());
                }
            }
            Err(e) => {
                eprintln!("ibex3c --ibx --self-audit: {e}");
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, has_diagnostics_field, &e);
                }
                return ExitCode::from(2);
            }
        }
    }

    if let Some(ref base_path) = spec_lock_baseline {
        match check_and_certify_path(base_path, certify_strict) {
            Ok(base_checked) => {
                let base_lock = ModuleTheoremLock::from_checked(&base_checked);
                let cur_lock = ModuleTheoremLock::from_checked(&checked);
                let lrep = check_theorem_lock(&base_lock, &cur_lock);
                if !lrep.ok {
                    overall_ok = false;
                }
                if json_stdout_active {
                    if lrep.ok {
                        json_parts.push("\"specLock\":{\"ok\":true,\"diagnostics\":[]}".to_owned());
                    } else {
                        json_parts.push(format!(
                            "\"specLock\":{}",
                            format_diagnostics_json(&lrep.diagnostics)
                        ));
                    }
                } else if !lrep.ok {
                    eprintln!("{}", format_diagnostics_human(&lrep.diagnostics));
                }
            }
            Err(diags) => {
                let msg = format!(
                    "ibex3c --ibx --spec-lock baseline failed:\n{}",
                    format_diagnostics_human(&diags)
                );
                eprintln!("{msg}");
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, has_diagnostics_field, &msg);
                }
                return ExitCode::from(2);
            }
        }
    }

    if run_spec_strength {
        match analyze_spec_strength(&checked) {
            Ok(srep) => {
                if json_stdout_active {
                    json_parts.push(format!("\"specStrength\":{}", srep.format_json()));
                } else {
                    print!("{}", srep.format_human());
                }
            }
            Err(e) => {
                eprintln!("ibex3c --ibx --spec-strength: {e}");
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, has_diagnostics_field, &e);
                }
                return ExitCode::from(2);
            }
        }
    }

    if run_falsify || run_verify {
        match falsify_module(&checked, &FalsifyOptions::default()) {
            Ok(frep) => {
                if !frep.ok {
                    overall_ok = false;
                }
                if json_stdout_active {
                    json_parts.push(format!("\"falsify\":{}", frep.format_json().trim()));
                } else if run_falsify || !frep.findings.is_empty() {
                    print!("{}", frep.format_human());
                }
            }
            Err(e) => {
                eprintln!("ibex3c --ibx --falsify: {e}");
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, has_diagnostics_field, &e);
                }
                return ExitCode::from(1);
            }
        }
    }

    if !overall_ok {
        if json_stdout_active {
            emit_cli_json(false, &json_parts);
        }
        return ExitCode::from(1);
    }

    let raw_stem = module_name.clone().unwrap_or_else(|| {
        let base = input_path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("kernel");
        base.strip_suffix(".ibx.ts")
            .or_else(|| base.strip_suffix(".ts"))
            .unwrap_or(base)
            .to_owned()
    });
    let stem = sanitize_c_stem(&raw_stem);
    let eff_prefix = symbol_prefix.clone().unwrap_or_default();
    let eff_pkg = jvm_package.unwrap_or_else(|| format!("ibx.{stem}"));

    let c_opts = CEmitOptions {
        emit_main: !no_main,
        symbol_prefix: eff_prefix.clone(),
        fast_build,
        ubsan,
        contracts: contracts_mode,
    };

    let wants_embed = emit_swift_path.is_some()
        || emit_kt_path.is_some()
        || emit_jni_c_path.is_some()
        || emit_rs_path.is_some()
        || emit_seam_rs_path.is_some();
    if wants_embed && let Err(e) = check_embeddable_module(&checked.module, &checked.report) {
        eprintln!("ibex3c --ibx: {e}");
        if json_stdout_active {
            emit_cli_json_error(&mut json_parts, has_diagnostics_field, &e);
        }
        return ExitCode::from(1);
    }

    if let Some(ref h_path) = emit_h_path {
        let h_src = emit_h_named(&checked.module, &stem, &eff_prefix);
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
        let rs_src = emit_rs(&checked.module, &eff_prefix, None);
        if let Err(e) = std::fs::write(rs_path, rs_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", rs_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref seam_path) = emit_seam_rs_path {
        let seam_src = emit_seam_rs(&checked.module, &eff_prefix, None);
        if let Err(e) = std::fs::write(seam_path, seam_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", seam_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref swift_path) = emit_swift_path {
        let swift_src = emit_swift(&checked.module, &stem, &eff_prefix);
        if let Err(e) = std::fs::write(swift_path, swift_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", swift_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref mm_path) = emit_modulemap_path {
        let mm_src = emit_modulemap(&stem);
        if let Err(e) = std::fs::write(mm_path, mm_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", mm_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref kt_path) = emit_kt_path {
        let kt_src = emit_kt(&checked.module, &stem, &eff_pkg);
        if let Err(e) = std::fs::write(kt_path, kt_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", kt_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref jni_path) = emit_jni_c_path {
        let jni_src = emit_jni_c(&checked.module, &stem, &eff_prefix, &eff_pkg);
        if let Err(e) = std::fs::write(jni_path, jni_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", jni_path.display());
            return ExitCode::from(2);
        }
    }

    if let Some(ref pg_path) = emit_proguard_path {
        let pg_src = emit_proguard(&stem, &eff_pkg);
        if let Err(e) = std::fs::write(pg_path, pg_src) {
            eprintln!("ibex3c --ibx: failed to write {}: {e}", pg_path.display());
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

    if let Some(ref dir) = bundle_dir
        && let Err(e) = emit_bundle_with_package(&checked, &stem, &eff_pkg, dir, &c_opts)
    {
        eprintln!("ibex3c --ibx: bundle failed: {e}");
        if json_stdout_active {
            emit_cli_json_error(&mut json_parts, has_diagnostics_field, &format!("bundle failed: {e}"));
        }
        return ExitCode::from(1);
    }

    let Some(out_path) = output else {
        if json_stdout_active {
            emit_cli_json(true, &json_parts);
        }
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
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, has_diagnostics_field, &e);
                }
                return ExitCode::from(1);
            }
        }
        Target::Js => {
            let js = emit_js(
                &checked.module,
                &JsEmitOptions {
                    esm_exports: !runner,
                    emit_runner: runner,
                    contracts: contracts_mode,
                    force_checked_bounds: false,
                },
            );
            if out_path == Path::new("-") {
                print!("{js}");
                return ExitCode::SUCCESS;
            } else if let Err(e) = std::fs::write(&out_path, js) {
                let msg = format!("failed to write {}: {e}", out_path.display());
                eprintln!("ibex3c --ibx: {msg}");
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, has_diagnostics_field, &msg);
                }
                return ExitCode::from(2);
            }
        }
        Target::Ibc => {
            match compile_to_ibc(&checked.module, runner) {
                Ok(ibc) => {
                    if let Err(e) = std::fs::write(&out_path, ibc) {
                        let msg = format!("failed to write {}: {e}", out_path.display());
                        eprintln!("ibex3c --ibx: {msg}");
                        if json_stdout_active {
                            emit_cli_json_error(&mut json_parts, has_diagnostics_field, &msg);
                        }
                        return ExitCode::from(2);
                    }
                }
                Err(e) => {
                    let msg = format!(".ibc compile failed: {e}");
                    eprintln!("ibex3c --ibx: {msg}");
                    if json_stdout_active {
                        emit_cli_json_error(&mut json_parts, has_diagnostics_field, &msg);
                    }
                    return ExitCode::from(1);
                }
            }
        }
    }
    if json_stdout_active {
        emit_cli_json(true, &json_parts);
    }
    ExitCode::SUCCESS
}

fn strip_json_braces_and_ok(s: &str) -> Option<&str> {
    let inner = s.trim().strip_prefix('{')?.strip_suffix('}')?.trim();
    if let Some(rest) = inner.strip_prefix("\"ok\":true,") {
        Some(rest)
    } else if let Some(rest) = inner.strip_prefix("\"ok\":false,") {
        Some(rest)
    } else if inner == "\"ok\":true" || inner == "\"ok\":false" {
        Some("")
    } else {
        Some(inner)
    }
}

fn emit_cli_json(ok: bool, parts: &[String]) {
    if parts.is_empty() {
        println!("{{\"ok\":{ok}}}");
    } else {
        println!("{{\"ok\":{ok},{}}}", parts.join(","));
    }
}

fn emit_cli_json_error(parts: &mut Vec<String>, has_diagnostics_field: bool, err: &str) {
    if !has_diagnostics_field {
        parts.push("\"diagnostics\":[]".to_owned());
    }
    parts.push(format!("\"error\":{}", json_quote(err)));
    emit_cli_json(false, parts);
}

fn json_quote(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write as _;
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}
