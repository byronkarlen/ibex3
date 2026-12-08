//! `ibex3c --ibx` sub-driver for Ibex TS (`*.ibx.ts`) certification, native C11, plain JS, and `.ibc`.
//!
//! @ref LLP 0020#4-architecture--implementation-plan-cratesibex-ts — ibex3c --ibx CLI

use std::ffi::OsString;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use ibex_ts::{
    CEmitOptions, ContractMode, Diagnostic, FalsifyOptions, JsEmitOptions, ModuleTheoremLock,
    SelfAuditOptions, Severity, WasmEmitOptions, analyze_spec_strength, apply_diagnostic_fixes,
    bundle_output_paths, check_and_certify_path, check_and_certify_path_with_entry_src,
    check_and_certify_path_with_report, check_and_certify_with_report, check_embeddable_module,
    check_theorem_lock, compile_c_module_to_binary, compile_to_ibc, compile_wasm_module,
    emit_bundle_with_package, emit_c, emit_dts, emit_h_named, emit_jni_c, emit_js, emit_kt,
    emit_leaf_pack, emit_modulemap, emit_proguard, emit_rs, emit_seam_rs, emit_swift,
    emit_audio_worklet_js,
    falsify_module, format_diagnostics_human, format_diagnostics_json, format_facts_at_file_line,
    format_facts_at_file_line_json, format_ibex_guide, format_repair_packets_json, ibex_ts_prelude,
    sanitize_c_stem, self_audit_module,
};

#[derive(Clone, Debug)]
struct PathKey {
    norm: PathBuf,
    fold: String,
    #[cfg(unix)]
    dev_ino: Option<(u64, u64)>,
}

impl PathKey {
    fn of(p: &Path) -> Self {
        let mut cur = p.to_path_buf();
        let norm = 'resolve: {
            for _ in 0..16 {
                if let Ok(c) = std::fs::canonicalize(&cur) {
                    break 'resolve c;
                }
                if let Ok(target) = std::fs::read_link(&cur) {
                    let parent = cur
                        .parent()
                        .filter(|par| !par.as_os_str().is_empty())
                        .unwrap_or(Path::new("."));
                    cur = if target.is_absolute() {
                        target
                    } else {
                        parent.join(target)
                    };
                    continue;
                }
                break;
            }
            let parent = cur
                .parent()
                .filter(|par| !par.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            let base = std::fs::canonicalize(parent).unwrap_or_else(|_| parent.to_path_buf());
            match cur.file_name() {
                Some(name) => base.join(name),
                None => base,
            }
        };
        let s = norm.to_string_lossy().into_owned();
        let fold = if cfg!(any(target_os = "macos", windows)) {
            s.to_lowercase()
        } else {
            s
        };
        #[cfg(unix)]
        let dev_ino = {
            use std::os::unix::fs::MetadataExt as _;
            std::fs::metadata(&cur).ok().map(|m| (m.dev(), m.ino()))
        };
        Self {
            norm,
            fold,
            #[cfg(unix)]
            dev_ino,
        }
    }

    fn same_as(&self, other: &Self) -> bool {
        if self.norm == other.norm || self.fold == other.fold {
            return true;
        }
        #[cfg(unix)]
        if let (Some(a), Some(b)) = (self.dev_ino, other.dev_ino)
            && a == b
        {
            return true;
        }
        false
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
enum Target {
    Native,
    Js,
    Ibc,
    Wasm,
}

/// Detect whether `args` invokes Ibex TS mode (`--ibx`, `--ibx-prelude`, or an `*.ibx.ts` input).
pub fn is_ibx_invocation(args: &[OsString]) -> bool {
    args.iter().any(|a| {
        let s = a.to_string_lossy();
        s == "--ibx"
            || s == "--ibx-prelude"
            || s == "--emit-leaves"
            || s == "--guide"
            || s.starts_with("--guide=")
            || s.ends_with(".ibx.ts")
    })
}

pub fn run_ibx_cli(args: &[OsString]) -> ExitCode {
    let early_json = args.iter().any(|a| {
        matches!(
            a.to_string_lossy().as_ref(),
            "--certify-json" | "--diagnostics-json" | "--explain"
        )
    });
    let fail_early = |code: u8, msg: String| -> ExitCode {
        if early_json {
            println!(
                "{{\"ok\":false,\"diagnostics\":[],\"error\":{}}}",
                json_quote(&msg)
            );
        } else {
            eprintln!("ibex3c --ibx: {msg}");
        }
        ExitCode::from(code)
    };
    let mut input: Option<PathBuf> = None;
    let mut extra_inputs: Vec<PathBuf> = Vec::new();
    let mut emit_leaves_dir: Option<PathBuf> = None;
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
    let mut emit_worklet_path: Option<PathBuf> = None;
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
    let mut wasm_simd = false;
    let mut no_main = false;
    let mut runner = false;
    let mut show_prelude = false;
    let mut show_guide = false;
    let mut guide_topic: Option<String> = None;
    let mut guide_json = false;
    let mut auto_fix = false;
    let mut explicit_fix = false;
    let mut fix_dry_run = false;
    let mut contracts_mode = ContractMode::Boundary;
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
            "--guide" => {
                show_guide = true;
                if let Some(next) = args.get(i + 1).and_then(|x| x.to_str())
                    && !next.starts_with('-')
                    && !next.ends_with(".ibx.ts")
                {
                    guide_topic = Some(next.to_owned());
                    i += 1;
                }
            }
            other if other.starts_with("--guide=") => {
                show_guide = true;
                guide_topic = Some(other.trim_start_matches("--guide=").to_owned());
            }
            "--json" => guide_json = true,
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
                if spec_lock_baseline.is_some() {
                    return fail_early(2, "duplicate --spec-lock option; pass one baseline path".into());
                }
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--spec-lock requires a baseline .ibx.ts path".into());
                };
                if v.to_string_lossy().starts_with('-') {
                    return fail_early(
                        2,
                        format!(
                            "--spec-lock requires a baseline .ibx.ts path (got flag `{}`)",
                            v.to_string_lossy()
                        ),
                    );
                }
                spec_lock_baseline = Some(PathBuf::from(v));
            }
            "--facts-at" => {
                i += 1;
                let Some(raw) = args.get(i).and_then(|x| x.to_str()) else {
                    return fail_early(2, "--facts-at requires `<line>` or `<file>:<line>`".into());
                };
                if let Ok(line) = raw.parse::<u32>() {
                    facts_at_spec = Some((None, line));
                } else if let Some((file_part, line_part)) = raw.rsplit_once(':')
                    && !file_part.is_empty()
                    && let Ok(line) = line_part.parse::<u32>()
                {
                    facts_at_spec = Some((Some(file_part.to_owned()), line));
                } else {
                    return fail_early(2, "--facts-at requires `<line>` or `<file>:<line>`".into());
                }
            }
            "--contracts" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    return fail_early(2, "--contracts requires erase|boundary|check".into());
                };
                contracts_mode = match v {
                    "erase" => ContractMode::Erase,
                    "boundary" => ContractMode::Boundary,
                    "check" => ContractMode::Check,
                    other => {
                        return fail_early(
                            2,
                            format!("unknown --contracts mode `{other}` (expected erase|boundary|check)"),
                        );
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
            "--simd" => wasm_simd = true,
            "--no-main" => no_main = true,
            "--runner" => runner = true,
            "--fix" => {
                auto_fix = true;
                explicit_fix = true;
            }
            "--fix-dry-run" => {
                auto_fix = true;
                fix_dry_run = true;
            }
            "--target" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    return fail_early(2, "--target requires native|js|ibc|wasm".into());
                };
                target = match v {
                    "native" | "c" => Some(Target::Native),
                    "js" | "mjs" => Some(Target::Js),
                    "ibc" => Some(Target::Ibc),
                    "wasm" => Some(Target::Wasm),
                    other => {
                        return fail_early(
                            2,
                            format!("unknown target `{other}` (expected native|js|ibc|wasm)"),
                        );
                    }
                };
            }
            "-o" | "--output" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "-o requires a path".into());
                };
                output = Some(PathBuf::from(v));
            }
            "--emit-c" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-c requires a path".into());
                };
                emit_c_path = Some(PathBuf::from(v));
            }
            "--emit-h" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-h requires a path".into());
                };
                emit_h_path = Some(PathBuf::from(v));
            }
            "--emit-rs" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-rs requires a path".into());
                };
                emit_rs_path = Some(PathBuf::from(v));
            }
            "--emit-seam-rs" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-seam-rs requires a path".into());
                };
                emit_seam_rs_path = Some(PathBuf::from(v));
            }
            "--emit-dts" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-dts requires a path".into());
                };
                emit_dts_path = Some(PathBuf::from(v));
            }
            "--emit-swift" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-swift requires a path".into());
                };
                emit_swift_path = Some(PathBuf::from(v));
            }
            "--emit-modulemap" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-modulemap requires a path".into());
                };
                emit_modulemap_path = Some(PathBuf::from(v));
            }
            "--emit-kt" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-kt requires a path".into());
                };
                emit_kt_path = Some(PathBuf::from(v));
            }
            "--emit-jni-c" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-jni-c requires a path".into());
                };
                emit_jni_c_path = Some(PathBuf::from(v));
            }
            "--emit-proguard" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-proguard requires a path".into());
                };
                emit_proguard_path = Some(PathBuf::from(v));
            }
            "--emit-worklet" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-worklet requires a path".into());
                };
                emit_worklet_path = Some(PathBuf::from(v));
            }
            "--module-name" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    return fail_early(2, "--module-name requires UTF-8 identifier".into());
                };
                module_name = Some(v.to_owned());
            }
            "--symbol-prefix" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    return fail_early(2, "--symbol-prefix requires UTF-8 string".into());
                };
                symbol_prefix = Some(v.to_owned());
            }
            "--jvm-package" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    return fail_early(2, "--jvm-package requires UTF-8 package name".into());
                };
                jvm_package = Some(v.to_owned());
            }
            "--bundle" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--bundle requires an output directory".into());
                };
                bundle_dir = Some(PathBuf::from(v));
            }
            "--emit-leaves" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    return fail_early(2, "--emit-leaves requires an output directory".into());
                };
                emit_leaves_dir = Some(PathBuf::from(v));
            }
            "--filename" => {
                i += 1;
                let Some(v) = args.get(i).and_then(|x| x.to_str()) else {
                    return fail_early(2, "--filename requires UTF-8 path".into());
                };
                filename = Some(v.to_owned());
            }
            "-h" | "--help" => {
                println!(
                    "Usage: ibex3c --ibx <input.ibx.ts|-> [--target native|js|ibc|wasm] [--simd] [-o <out>] [--emit-c <out.c>] [--emit-h <out.h>] [--emit-rs <out.rs>] [--emit-seam-rs <out_seam.rs>] [--emit-dts <out.d.ts>] [--emit-swift <out.swift>] [--emit-modulemap <out.modulemap>] [--emit-kt <out.kt>] [--emit-jni-c <out_jni.c>] [--emit-proguard <out.pro>] [--bundle <dir>] [--emit-leaves <dir> <files|dirs...>] [--module-name <name>] [--symbol-prefix <pfx>] [--jvm-package <pkg>] [--filename <virtual.ibx.ts>] [--contracts=erase|boundary|check] [--verify] [--falsify] [--self-audit] [--spec-lock <file>] [--spec-strength] [--explain] [--facts-at [file:]<line>] [--fix] [--fix-dry-run] [--certify] [--certify-json] [--certify-strict] [--diagnostics-json] [--fast] [--ubsan] [--no-main] [--runner] [--ibx-prelude] [--guide [overview|prelude|idioms|errors|std|std/<mod>|all] [--json]]\nTip: Run `ibex3c --ibx --guide` (or `--guide prelude`, `--guide idioms`, `--guide std/<mod>`) for a compact authoring & stdlib reference (prefer over the 425-line `--ibx-prelude`)."
                );
                return ExitCode::SUCCESS;
            }
            "-" => {
                if let Some(prev) = &input {
                    return fail_early(
                        2,
                        format!("multiple input files specified (`{}` and `-`); pass one entry file", prev.display()),
                    );
                }
                input = Some(PathBuf::from("-"));
            }
            other if other.starts_with('-') => {
                return fail_early(2, format!("unknown option `{other}`"));
            }
            _ => {
                if input.is_none() {
                    input = Some(PathBuf::from(&args[i]));
                } else {
                    extra_inputs.push(PathBuf::from(&args[i]));
                }
            }
        }
        i += 1;
    }

    if let Some(leaves_dir) = &emit_leaves_dir {
        let mut all_inputs: Vec<PathBuf> = Vec::new();
        if let Some(first) = &input {
            all_inputs.push(first.clone());
        }
        all_inputs.extend(extra_inputs.iter().cloned());
        if all_inputs.is_empty() {
            return fail_early(2, "`--emit-leaves <dir>` requires at least one `.ibx.ts` file or directory".into());
        }
        let refs: Vec<&Path> = all_inputs.iter().map(PathBuf::as_path).collect();
        let pack_opts = CEmitOptions {
            fast_build,
            ubsan,
            emit_main: false,
            contracts: contracts_mode,
            symbol_prefix: String::new(),
        };
        let leaves_json = guide_json || certify_json || diagnostics_json;
        return match emit_leaf_pack(&refs, leaves_dir, &pack_opts, certify_strict) {
            Ok(pack) => {
                if leaves_json {
                    println!(
                        "{{\"ok\":true,\"leaves\":{},\"manifest\":{}}}",
                        pack.entries.len(),
                        json_quote(&pack.manifest_json.display().to_string())
                    );
                } else {
                    println!(
                        "ibex-ts leaf pack: {} module(s) -> {} (libibx_leaves.a + leaves_seam.rs + index.d.ts)",
                        pack.entries.len(),
                        pack.out_dir.display()
                    );
                }
                ExitCode::SUCCESS
            }
            Err(msg) => {
                if leaves_json {
                    println!("{{\"ok\":false,\"error\":{}}}", json_quote(&msg));
                    ExitCode::from(1)
                } else {
                    fail_early(1, msg)
                }
            }
        };
    }
    if let Some(second) = extra_inputs.first() {
        let prev = input.as_ref().unwrap();
        return fail_early(
            2,
            format!(
                "multiple input files specified (`{}` and `{}`); pass one entry file (or use `--emit-leaves <dir>` for multi-module packs)",
                prev.display(),
                second.display()
            ),
        );
    }

    if show_guide {
        if input.is_some() {
            return fail_early(2, "`--guide` cannot be combined with an input file".into());
        }
        match format_ibex_guide(guide_topic.as_deref(), guide_json || early_json) {
            Ok(txt) => {
                print!("{txt}");
                if !txt.ends_with('\n') {
                    println!();
                }
                return ExitCode::SUCCESS;
            }
            Err(msg) => return fail_early(2, msg),
        }
    }
    if guide_json {
        return fail_early(2, "`--json` is only valid with `--guide` (use `--diagnostics-json` / `--certify-json` / `--explain` for compilation)".into());
    }
    if show_prelude {
        if early_json {
            return fail_early(2, "cannot combine `--ibx-prelude` with JSON output flags".into());
        }
        print!("{}", ibex_ts_prelude());
        return ExitCode::SUCCESS;
    }
    if explicit_fix && fix_dry_run {
        return fail_early(2, "cannot combine `--fix` with `--fix-dry-run`".into());
    }

    let Some(input_path) = input else {
        return fail_early(2, "missing input file".into());
    };
    let eff_target_opt = output.as_deref().map(|out_path| {
        target.unwrap_or_else(|| match out_path.extension().and_then(|e| e.to_str()) {
            Some("js" | "mjs") => Target::Js,
            Some("ibc") => Target::Ibc,
            Some("wasm") => Target::Wasm,
            _ => Target::Native,
        })
    });
    if output.as_deref() == Some(Path::new("-")) {
        if early_json {
            return fail_early(2, "cannot combine `-o -` (stdout) with JSON output flags".into());
        }
        if eff_target_opt != Some(Target::Js) {
            return fail_early(2, "`-o -` (stdout) is only supported with `--target js`".into());
        }
        if certify || facts_at_spec.is_some() || run_self_audit || run_spec_strength || run_falsify || run_verify {
            return fail_early(
                2,
                "cannot combine `-o -` (stdout) with stdout report flags (`--certify`/`--verify`/`--falsify`/`--facts-at`/`--self-audit`/`--spec-strength`)".into(),
            );
        }
    }
    if no_main && eff_target_opt == Some(Target::Native) {
        return fail_early(
            2,
            "cannot combine `--no-main` with native binary output (`-o`); use `--emit-c <path>` for library C11".into(),
        );
    }
    let emit_paths: [(&str, &Option<PathBuf>); 12] = [
        ("--emit-c", &emit_c_path),
        ("--emit-h", &emit_h_path),
        ("--emit-rs", &emit_rs_path),
        ("--emit-seam-rs", &emit_seam_rs_path),
        ("--emit-dts", &emit_dts_path),
        ("--emit-swift", &emit_swift_path),
        ("--emit-modulemap", &emit_modulemap_path),
        ("--emit-kt", &emit_kt_path),
        ("--emit-jni-c", &emit_jni_c_path),
        ("--emit-proguard", &emit_proguard_path),
        ("--bundle", &bundle_dir),
        ("-o", &None),
    ];
    for (flag, opt_p) in emit_paths {
        if opt_p.as_deref() == Some(Path::new("-")) {
            return fail_early(
                2,
                format!("`{flag}` cannot write to `-` (stdout); pass an explicit file path"),
            );
        }
    }
    let any_emit_path = output.is_some() || emit_paths.iter().any(|(_, p)| p.is_some());
    if fix_dry_run && any_emit_path {
        return fail_early(
            2,
            "cannot combine `--fix-dry-run` with `-o`, `--emit-*`, or `--bundle`".into(),
        );
    }
    if fix_dry_run
        && (certify
            || run_verify
            || run_explain
            || run_falsify
            || run_self_audit
            || run_spec_strength
            || spec_lock_baseline.is_some()
            || facts_at_spec.is_some())
    {
        return fail_early(
            2,
            "cannot combine `--fix-dry-run` with `--certify`/`--verify`/`--explain`/`--falsify`/`--self-audit`/`--spec-strength`/`--spec-lock`/`--facts-at`".into(),
        );
    }
    let input_key = if input_path != Path::new("-") {
        Some(PathKey::of(&input_path))
    } else {
        None
    };
    let spec_lock_key = spec_lock_baseline.as_deref().map(PathKey::of);
    let mut seen_outputs: Vec<(&str, PathBuf, PathKey)> = Vec::new();
    let all_file_outputs: [(&str, Option<&Path>); 12] = [
        ("-o", output.as_deref().filter(|p| *p != Path::new("-"))),
        ("--emit-c", emit_c_path.as_deref()),
        ("--emit-h", emit_h_path.as_deref()),
        ("--emit-rs", emit_rs_path.as_deref()),
        ("--emit-seam-rs", emit_seam_rs_path.as_deref()),
        ("--emit-dts", emit_dts_path.as_deref()),
        ("--emit-swift", emit_swift_path.as_deref()),
        ("--emit-modulemap", emit_modulemap_path.as_deref()),
        ("--emit-kt", emit_kt_path.as_deref()),
        ("--emit-jni-c", emit_jni_c_path.as_deref()),
        ("--emit-proguard", emit_proguard_path.as_deref()),
        ("--bundle", bundle_dir.as_deref()),
    ];
    for (flag, opt_p) in all_file_outputs {
        let Some(p) = opt_p else { continue };
        let pk = PathKey::of(p);
        if input_key.as_ref().is_some_and(|ik| ik.same_as(&pk)) {
            return fail_early(
                2,
                format!("`{flag}` output `{}` would overwrite the input file", p.display()),
            );
        }
        if spec_lock_key.as_ref().is_some_and(|sk| sk.same_as(&pk)) {
            return fail_early(
                2,
                format!(
                    "`{flag}` output `{}` would overwrite the `--spec-lock` baseline file",
                    p.display()
                ),
            );
        }
        if let Some((prev_flag, _, _)) = seen_outputs.iter().find(|(_, _, prev)| prev.same_as(&pk)) {
            return fail_early(
                2,
                format!(
                    "`{flag}` and `{prev_flag}` resolve to the same output path `{}`",
                    p.display()
                ),
            );
        }
        seen_outputs.push((flag, p.to_path_buf(), pk));
    }

    if auto_fix {
        if input_path == Path::new("-") {
            return fail_early(2, "--fix / --fix-dry-run cannot be used with stdin (`-`)".into());
        }
        let Ok(orig_src) = std::fs::read_to_string(&input_path) else {
            return fail_early(2, format!("failed to read {}", input_path.display()));
        };
        let mut src = orig_src.clone();
        let canon_in = std::fs::canonicalize(&input_path).unwrap_or_else(|_| input_path.clone());
        let canon_str = canon_in.to_string_lossy().into_owned();
        let raw_str = input_path.to_string_lossy().into_owned();
        let mut total_edits = 0usize;
        let mut final_diags: Vec<Diagnostic> = Vec::new();
        for _ in 0..4 {
            let res = if fix_dry_run {
                check_and_certify_path_with_entry_src(&input_path, Some(&src), certify_strict)
                    .map_err(|(d, _)| d)
            } else {
                check_and_certify_path(&input_path, certify_strict)
            };
            match res {
                Ok(_) => {
                    final_diags.clear();
                    break;
                }
                Err(diags) => {
                    let entry_diags: Vec<_> = diags
                        .iter()
                        .filter(|d| d.file == canon_str || d.file == raw_str)
                        .cloned()
                        .collect();
                    let (next, applied) = apply_diagnostic_fixes(&src, &entry_diags);
                    if applied == 0 {
                        final_diags = diags;
                        break;
                    }
                    src = next;
                    total_edits += applied;
                    if !fix_dry_run
                        && let Err(e) = std::fs::write(&input_path, &src)
                    {
                        return fail_early(2, format!("failed to write {}: {e}", input_path.display()));
                    }
                    final_diags = diags;
                }
            }
        }
        if fix_dry_run {
            let dry_res = check_and_certify_path_with_entry_src(&input_path, Some(&src), certify_strict);
            let rem_diags = match dry_res {
                Ok(_) => Vec::new(),
                Err((d, _)) => d,
            };
            let _ = final_diags;
            let dry_ok = rem_diags.is_empty();
            if early_json {
                let dj = format_diagnostics_json(&rem_diags);
                let d_inner = strip_json_braces_and_ok(&dj).unwrap_or("\"diagnostics\":[]");
                println!(
                    "{{\"ok\":{dry_ok},{d_inner},\"editsApplied\":{total_edits},\"fixedSource\":{}}}",
                    json_quote(&src)
                );
            } else {
                print!("{src}");
                if !dry_ok {
                    eprintln!("{}", format_diagnostics_human(&rem_diags));
                }
            }
            return if dry_ok { ExitCode::SUCCESS } else { ExitCode::from(1) };
        }
        if !early_json {
            eprintln!(
                "ibex3c --ibx --fix: applied {total_edits} edit(s) to {}",
                input_path.display()
            );
        }
    }

    let checked = if input_path == Path::new("-") {
        let mut buf = String::new();
        if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
            return fail_early(2, format!("failed to read stdin: {e}"));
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
                if diagnostics_json || certify_json || certify {
                    let dj = format_diagnostics_json(&diags);
                    if let Some(inner) = strip_json_braces_and_ok(&dj) {
                        parts.push(inner.to_owned());
                    }
                } else {
                    eprintln!("{}", format_diagnostics_human(&diags));
                }
                if certify && let Some(ref rep) = maybe_report {
                    parts.push(rep.format_json_obligations());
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
    let mut top_diags: Vec<Diagnostic> = Vec::new();
    let want_diagnostics_field = diagnostics_json || (certify && certify_json);

    if certify {
        if json_stdout_active {
            // Emit certification fields WITHOUT nested `"ok"` or `"diagnostics"` so the unified
            // envelope has exactly one honest top-level `"ok"` and at most one `"diagnostics"`.
            json_parts.push(checked.report.format_json_fields(false, false));
        } else {
            print!("{}", checked.report.format_human());
        }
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
                    for v in &ar.violations {
                        let (fn_file, line, col) = checked
                            .report
                            .functions
                            .iter()
                            .find(|f| f.name == v.fn_name)
                            .map_or((checked.module.filename.clone(), 1, 1), |f| {
                                (f.file.clone(), f.line, f.col)
                            });
                        top_diags.push(Diagnostic {
                            code: "IBX4002",
                            severity: Severity::Error,
                            file: fn_file,
                            line,
                            col,
                            message: format!("[SELF_AUDIT] `{}` ({}): {}", v.fn_name, v.kind, v.message),
                            why: "Differential audit between checked and optimized lowerings detected a soundness or parity mismatch.".to_owned(),
                            fix_hint: "Report this compiler soundness violation with the minimal reproducer.".to_owned(),
                            edits: Vec::new(),
                            origin: None,
                        });
                    }
                }
                if json_stdout_active {
                    json_parts.push(format!("\"selfAudit\":{}", ar.format_json()));
                } else {
                    print!("{}", ar.format_human());
                }
            }
            Err(e) => {
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &e);
                } else {
                    eprintln!("ibex3c --ibx --self-audit: {e}");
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
                    top_diags.extend(lrep.diagnostics.iter().cloned());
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
                if json_stdout_active {
                    top_diags.extend(diags);
                    emit_cli_json_error(&mut json_parts, &top_diags, &msg);
                } else {
                    eprintln!("{msg}");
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
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &e);
                } else {
                    eprintln!("ibex3c --ibx --spec-strength: {e}");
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
                if !frep.diagnostics.is_empty() {
                    top_diags.extend(frep.diagnostics.iter().cloned());
                }
                if json_stdout_active {
                    json_parts.push(format!("\"falsify\":{}", frep.format_json().trim()));
                } else if run_falsify || !frep.findings.is_empty() {
                    print!("{}", frep.format_human());
                }
            }
            Err(e) => {
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &e);
                } else {
                    eprintln!("ibex3c --ibx --falsify: {e}");
                }
                return ExitCode::from(1);
            }
        }
    }

    if !overall_ok {
        if json_stdout_active {
            emit_cli_json_with_diags(false, &json_parts, want_diagnostics_field || !top_diags.is_empty(), &top_diags);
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
        if json_stdout_active {
            emit_cli_json_error(&mut json_parts, &top_diags, &e);
        } else {
            eprintln!("ibex3c --ibx: {e}");
        }
        return ExitCode::from(1);
    }

    // Expand `--bundle` child output paths and prevent ANY output (including bundle children)
    // from colliding with another output, the input file, `--spec-lock` baseline, or ANY linked
    // `.ibx.ts` source file (including constant-only modules with zero functions).
    let mut expanded_outputs: Vec<(&str, PathBuf, PathKey)> = seen_outputs.clone();
    if let Some(ref bdir) = bundle_dir {
        for child in bundle_output_paths(bdir, &stem) {
            let ck = PathKey::of(&child);
            let err_msg = if input_key.as_ref().is_some_and(|ik| ik.same_as(&ck)) {
                Some(format!(
                    "`--bundle` output `{}` would overwrite the input file",
                    child.display()
                ))
            } else if spec_lock_key.as_ref().is_some_and(|sk| sk.same_as(&ck)) {
                Some(format!(
                    "`--bundle` output `{}` would overwrite the `--spec-lock` baseline file",
                    child.display()
                ))
            } else if let Some((prev_flag, _, _)) =
                expanded_outputs.iter().find(|(fl, _, prev)| *fl != "--bundle" && prev.same_as(&ck))
            {
                Some(format!(
                    "`--bundle` output `{}` collides with `{prev_flag}` output path",
                    child.display()
                ))
            } else {
                None
            };
            if let Some(msg) = err_msg {
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &msg);
                } else {
                    eprintln!("ibex3c --ibx: {msg}");
                }
                return ExitCode::from(2);
            }
            expanded_outputs.push(("--bundle", child, ck));
        }
    }
    if !expanded_outputs.is_empty() {
        let mut linked_keys: Vec<(String, PathKey)> = Vec::new();
        for sf in checked
            .report
            .source_files
            .iter()
            .chain(checked.report.functions.iter().map(|f| &f.file))
        {
            if !sf.is_empty() && !sf.starts_with('<') {
                let p = Path::new(sf);
                if p.exists() && !linked_keys.iter().any(|(prev, _)| prev == sf) {
                    linked_keys.push((sf.clone(), PathKey::of(p)));
                }
            }
        }
        for (flag, out_p, out_k) in &expanded_outputs {
            if let Some((src_f, _)) = linked_keys.iter().find(|(_, ik)| ik.same_as(out_k)) {
                let msg = format!(
                    "`{flag}` output `{}` would overwrite imported source file `{src_f}`",
                    out_p.display()
                );
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &msg);
                } else {
                    eprintln!("ibex3c --ibx: {msg}");
                }
                return ExitCode::from(2);
            }
        }
    }

    let mut write_emit = |path: &Path, content: String| -> Result<(), ExitCode> {
        if let Err(e) = std::fs::write(path, content) {
            let msg = format!("failed to write {}: {e}", path.display());
            if json_stdout_active {
                emit_cli_json_error(&mut json_parts, &top_diags, &msg);
            } else {
                eprintln!("ibex3c --ibx: {msg}");
            }
            return Err(ExitCode::from(2));
        }
        Ok(())
    };

    if let Some(ref h_path) = emit_h_path
        && let Err(code) = write_emit(h_path, emit_h_named(&checked.module, &stem, &eff_prefix))
    {
        return code;
    }
    if let Some(ref c_path) = emit_c_path
        && let Err(code) = write_emit(c_path, emit_c(&checked.module, &c_opts))
    {
        return code;
    }
    if let Some(ref rs_path) = emit_rs_path
        && let Err(code) = write_emit(rs_path, emit_rs(&checked.module, &eff_prefix, None))
    {
        return code;
    }
    if let Some(ref seam_path) = emit_seam_rs_path
        && let Err(code) = write_emit(seam_path, emit_seam_rs(&checked.module, &eff_prefix, None))
    {
        return code;
    }
    if let Some(ref swift_path) = emit_swift_path
        && let Err(code) = write_emit(swift_path, emit_swift(&checked.module, &stem, &eff_prefix))
    {
        return code;
    }
    if let Some(ref mm_path) = emit_modulemap_path
        && let Err(code) = write_emit(mm_path, emit_modulemap(&stem))
    {
        return code;
    }
    if let Some(ref kt_path) = emit_kt_path
        && let Err(code) = write_emit(kt_path, emit_kt(&checked.module, &stem, &eff_pkg))
    {
        return code;
    }
    if let Some(ref jni_path) = emit_jni_c_path
        && let Err(code) = write_emit(jni_path, emit_jni_c(&checked.module, &stem, &eff_prefix, &eff_pkg))
    {
        return code;
    }
    if let Some(ref pg_path) = emit_proguard_path
        && let Err(code) = write_emit(pg_path, emit_proguard(&stem, &eff_pkg))
    {
        return code;
    }
    if let Some(ref dts_path) = emit_dts_path
        && let Err(code) = write_emit(dts_path, emit_dts(&checked.module))
    {
        return code;
    }
    if let Some(ref wl_path) = emit_worklet_path {
        let glue_spec = output
            .as_deref()
            .and_then(|p| p.file_name())
            .map(|f| format!("./{}.mjs", f.to_string_lossy()))
            .unwrap_or_else(|| format!("./{stem}.wasm.mjs"));
        match emit_audio_worklet_js(&checked.module, &glue_spec, &stem, None, &eff_prefix) {
            Ok(src) => {
                if let Err(code) = write_emit(wl_path, src) {
                    return code;
                }
            }
            Err(e) => {
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &e);
                } else {
                    eprintln!("ibex3c --ibx: {e}");
                }
                return ExitCode::from(1);
            }
        }
    }

    if let Some(ref dir) = bundle_dir
        && let Err(e) = emit_bundle_with_package(&checked, &stem, &eff_pkg, dir, &c_opts)
    {
        if json_stdout_active {
            emit_cli_json_error(&mut json_parts, &top_diags, &format!("bundle failed: {e}"));
        } else {
            eprintln!("ibex3c --ibx: bundle failed: {e}");
        }
        return ExitCode::from(1);
    }

    let Some(out_path) = output else {
        if json_stdout_active {
            emit_cli_json_with_diags(true, &json_parts, want_diagnostics_field || !top_diags.is_empty(), &top_diags);
        }
        return ExitCode::SUCCESS;
    };

    let eff_target = eff_target_opt.unwrap_or(Target::Native);

    match eff_target {
        Target::Native => {
            let c_src = emit_c(&checked.module, &c_opts);
            if let Err(e) = compile_c_module_to_binary(&checked.module, &c_src, &out_path, &c_opts) {
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &e);
                } else {
                    eprintln!("ibex3c --ibx: {e}");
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
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &msg);
                } else {
                    eprintln!("ibex3c --ibx: {msg}");
                }
                return ExitCode::from(2);
            }
        }
        Target::Ibc => {
            match compile_to_ibc(&checked.module, runner) {
                Ok(ibc) => {
                    if let Err(e) = std::fs::write(&out_path, ibc) {
                        let msg = format!("failed to write {}: {e}", out_path.display());
                        if json_stdout_active {
                            emit_cli_json_error(&mut json_parts, &top_diags, &msg);
                        } else {
                            eprintln!("ibex3c --ibx: {msg}");
                        }
                        return ExitCode::from(2);
                    }
                }
                Err(e) => {
                    let msg = format!(".ibc compile failed: {e}");
                    if json_stdout_active {
                        emit_cli_json_error(&mut json_parts, &top_diags, &msg);
                    } else {
                        eprintln!("ibex3c --ibx: {msg}");
                    }
                    return ExitCode::from(1);
                }
            }
        }
        Target::Wasm => {
            let wasm_opts = WasmEmitOptions {
                contracts: contracts_mode,
                enable_simd: if wasm_simd { Some(true) } else { None },
                symbol_prefix: eff_prefix.clone(),
            };
            if let Err(e) = compile_wasm_module(&checked.module, &out_path, &wasm_opts) {
                if json_stdout_active {
                    emit_cli_json_error(&mut json_parts, &top_diags, &e);
                } else {
                    eprintln!("ibex3c --ibx: {e}");
                }
                return ExitCode::from(1);
            }
        }
    }
    if json_stdout_active {
        emit_cli_json_with_diags(true, &json_parts, want_diagnostics_field || !top_diags.is_empty(), &top_diags);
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

fn emit_cli_json_with_diags(ok: bool, parts: &[String], include_diags: bool, diags: &[Diagnostic]) {
    let mut all = parts.to_vec();
    if include_diags {
        let dj = format_diagnostics_json(diags);
        let d_inner = strip_json_braces_and_ok(&dj).unwrap_or("\"diagnostics\":[]");
        all.push(d_inner.to_owned());
    }
    if all.is_empty() {
        println!("{{\"ok\":{ok}}}");
    } else {
        println!("{{\"ok\":{ok},{}}}", all.join(","));
    }
}

fn emit_cli_json_error(parts: &mut Vec<String>, diags: &[Diagnostic], err: &str) {
    let dj = format_diagnostics_json(diags);
    let d_inner = strip_json_braces_and_ok(&dj).unwrap_or("\"diagnostics\":[]");
    parts.push(d_inner.to_owned());
    parts.push(format!("\"error\":{}", json_quote(err)));
    println!("{{\"ok\":false,{}}}", parts.join(","));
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
