//! `ibex` — unified TypeScript/JS developer CLI (run, build, stubs) (`LLP 0019`, `LLP 0022`).
//!
//! Three verbs plus bare-file shorthand (for `#!/usr/bin/env ibex`):
//! - `ibex <file.ts|js|tsx|ibc> [args...]` (shorthand for `ibex run`)
//! - `ibex run [flags] <file|- | -e <code> | -p <expr>> [args...]` — in-process execution (zero stubs)
//! - `ibex build [flags] <entry> [-o <out>]` — single-file binary packaging, `--aot`, or `--no-emit`
//! - `ibex stubs <pull <target|host> | list>` — prebuilt cross-target stub management
//!
//! @ref LLP 0019#31-build--packaging-pipeline — single-file CLI packager
//! @ref LLP 0022#21-binary-topology--3-verb-grammar-ibex-ibex3-ibex3c — unified 3-verb CLI grammar
//! @ref LLP 0022#22-in-process-ibex-run-fixed-stub-lookup-and-shared-aot-linker — in-process run & shared AOT linker

use ibex_aot::{CompileAotOptions, EmitOptions, emit_c_module_with_options, fnv1a64};
use ibex_compile::CompileDiagnostic;
use ibex_standalone::bundler::{
    BundlerMode, CompiledEntry, StubProfile, compile_entry_detailed, detect_stub_format,
};
use ibex_standalone::cli_host::{
    CliHostHandle, install_cli_host_with_profile, proc_ops::restore_tty_on_exit, set_embedded_vfs,
};
use ibex_standalone::native_resolver::compile_inline_source;
use ibex_standalone::stubs_fetch::{host_target_name, run_stubs_command};
use ibex_standalone::trailer::{
    FLAG_CRYPTO, FLAG_NET, FLAG_NO_LOCKDOWN, FLAG_SNAPSHOT, FLAG_SQLITE, FLAG_WEB_FETCH,
    append_payload_with_vfs,
};
use ibex_standalone::vfs::EmbeddedVfs;
use ibex_vm::object::{get_prop_by_atom, get_prop_result, put_own_prop_unchecked};
use ibex_vm::{InspectFormatOptions, Vm, VmConfig, VmError, format_inspect, save_snapshot};
use std::env;
use std::fmt::Write as _;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process;
use std::time::Instant;

const MAX_STDIN_SOURCE_BYTES: u64 = 64 * 1024 * 1024;

// Unified semantic exit codes (LLP 0022 §2.2)
const EXIT_OK: i32 = 0;
const EXIT_RUNTIME_ERROR: i32 = 1;
const EXIT_USAGE_OR_IO: i32 = 2;
const EXIT_COMPILE_ERROR: i32 = 7;
const EXIT_TOOLCHAIN_ERROR: i32 = 8;

const MAIN_USAGE: &str = "ibex — unified TypeScript & JavaScript CLI

Usage:
  ibex <file.ts|js|tsx|ibc> [args...]        Run a file directly (shorthand for `ibex run`)
  ibex run   [options] <file|-> [args...]    Compile and run in-process (zero stubs required)
  ibex build [options] <entry> [-o <out>]    Package a standalone single-file executable
  ibex stubs <pull <target|host> | list>     Manage prebuilt cross-target runtime stubs

Run Options:
  -e, --eval <code>          Evaluate TypeScript/JS code directly
  -p, --print <expr>         Evaluate expression and print formatted result
  --profile <p>              auto | cli | crypto | net | sqlite (default: auto)
  --bundler <mode>           auto | native | bun (default: auto)
  --embed <src>[=<mount>]    Mount local file/dir into virtual FS (/$ibex/<mount>)
  --no-lockdown              Disable CapSec intrinsic lockdown
  --no-web                   Disable Web Fetch globals

Build Options:
  -o, --outfile <path>       Output binary path (default: ./<stem>)
  --no-emit                  Validate, resolve, and compile without packaging or writing output
  --json                     Emit structured JSON build/check report to stdout
  --aot[=speed|size]         Compile via GNU C11 AOT (`--aot=size` / `--aot-size` optimizes size)
  --aot-size                 Implies --aot with -Os and strip
  --target-cpu <cpu>         Target CPU for --aot (e.g. native, apple-m1, x86-64-v3)
  --aot-rt <lib.a>           Explicit path to libibex_standalone_aot_rt.a
  --aot-cc <cc>              C compiler binary for --aot (default: clang)
  --emit-c <out.c>           Write generated C11 source (implies --aot)
  --profile <p>              auto | cli | crypto | net | sqlite (default: auto)
  --target <target>          Cross-compile stub target (e.g. linux-x64, macos-arm64)
  --stub <path>              Explicit prebuilt ibex-stub path
  --bundler <mode>           auto | native | bun (default: auto)
  --embed <src>[=<mount>]    Embed asset file/dir into binary VFS
  --snapshot                 Pre-evaluate module and package VM snapshot
  --entry <exportName>       Snapshot entry export name (default: main or default)
  --no-gzip                  Store bytecode uncompressed in standalone trailer
  --no-minify                Skip minification when bundling with Bun
  --no-lockdown              Disable CapSec intrinsic lockdown in built binary
  --no-web                   Disable Web Fetch globals in built binary

General:
  -h, --help                 Show this help
  -V, --version              Show version

Note: For sandboxed untrusted execution (--fuel, --max-heap-mb, --timeout-ms, --seed),
      compile with `ibex3c` and execute under `ibex3`.";

#[derive(Debug, Eq, PartialEq)]
enum RunSource {
    File(PathBuf),
    Stdin,
    Eval { code: String, print_result: bool },
}

#[derive(Debug, Eq, PartialEq)]
struct RunOpts {
    source: RunSource,
    run_args: Vec<String>,
    profile: StubProfile,
    bundler: BundlerMode,
    embeds: Vec<(PathBuf, Option<String>)>,
    no_lockdown: bool,
    web_fetch: bool,
}

#[derive(Debug, Eq, PartialEq)]
struct BuildOpts {
    entry: PathBuf,
    output: Option<PathBuf>,
    no_emit: bool,
    json: bool,
    stub: Option<PathBuf>,
    profile: StubProfile,
    target: Option<String>,
    bundler: BundlerMode,
    embeds: Vec<(PathBuf, Option<String>)>,
    gzip: bool,
    minify: bool,
    no_lockdown: bool,
    web_fetch: bool,
    snapshot: bool,
    snapshot_entry: Option<String>,
    aot: bool,
    aot_size: bool,
    target_cpu: Option<String>,
    aot_rt: Option<PathBuf>,
    aot_cc: Option<String>,
    emit_c: Option<PathBuf>,
}

#[derive(Debug, Eq, PartialEq)]
enum CliCommand {
    Help,
    Version,
    Run(Box<RunOpts>),
    Build(Box<BuildOpts>),
    Stubs(Vec<String>),
}

fn parse_embed_spec(raw: &str) -> (PathBuf, Option<String>) {
    if let Some((src, mount)) = raw.split_once('=') {
        (PathBuf::from(src), Some(mount.to_string()))
    } else {
        (PathBuf::from(raw), None)
    }
}

fn derive_default_build_output(entry: &Path) -> Result<PathBuf, String> {
    let raw_stem = entry
        .file_stem()
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .ok_or_else(|| format!("cannot derive output name from {}", entry.display()))?;
    let name = if matches!(raw_stem, "index" | "main") {
        entry
            .parent()
            .and_then(|p| p.file_name())
            .and_then(|s| s.to_str())
            .filter(|s| !s.is_empty() && *s != "." && *s != "..")
            .unwrap_or(raw_stem)
    } else {
        raw_stem
    };
    let derived = PathBuf::from(name);
    if derived == entry {
        return Err(format!(
            "refusing to overwrite input file {}; specify -o <out-bin>",
            entry.display()
        ));
    }
    if let (Ok(e_canon), Ok(d_canon)) = (fs::canonicalize(entry), fs::canonicalize(&derived))
        && e_canon == d_canon
    {
        return Err(format!(
            "refusing to overwrite input file {}; specify -o <out-bin>",
            entry.display()
        ));
    }
    if derived.is_dir() {
        return Err(format!(
            "default output path {} is an existing directory; specify -o <out-bin>",
            derived.display()
        ));
    }
    Ok(derived)
}

fn parse_run_args(args: &[String]) -> Result<CliCommand, String> {
    let mut source: Option<RunSource> = None;
    let mut run_args = Vec::new();
    let mut profile = StubProfile::Auto;
    let mut bundler = BundlerMode::Auto;
    let mut embeds = Vec::new();
    let mut no_lockdown = false;
    let mut web_fetch = true;

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        // Strict positional boundary: everything after the script/source goes verbatim to guest argv.
        if source.is_some() {
            if arg == "--" {
                run_args.extend(args[i + 1..].iter().cloned());
            } else {
                run_args.extend(args[i..].iter().cloned());
            }
            break;
        }
        match arg {
            "-h" | "--help" => return Ok(CliCommand::Help),
            "-V" | "--version" => return Ok(CliCommand::Version),
            "-e" | "--eval" => {
                i += 1;
                let code = args
                    .get(i)
                    .ok_or_else(|| "-e/--eval requires a code string".to_string())?;
                source = Some(RunSource::Eval {
                    code: code.clone(),
                    print_result: false,
                });
            }
            "-p" | "--print" => {
                i += 1;
                let code = args
                    .get(i)
                    .ok_or_else(|| "-p/--print requires an expression string".to_string())?;
                source = Some(RunSource::Eval {
                    code: code.clone(),
                    print_result: true,
                });
            }
            "--profile" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--profile requires auto|cli|crypto|net|sqlite".to_string())?;
                profile = StubProfile::parse(v)?;
            }
            "--bundler" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--bundler requires auto|native|bun".to_string())?;
                bundler = BundlerMode::parse(v)?;
            }
            "--embed" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--embed requires <path>[=<mount>]".to_string())?;
                embeds.push(parse_embed_spec(v));
            }
            "--no-lockdown" => no_lockdown = true,
            "--no-web" => web_fetch = false,
            "--" => {
                i += 1;
                let file = args
                    .get(i)
                    .ok_or_else(|| "missing file path after `--`".to_string())?;
                source = Some(if file == "-" {
                    RunSource::Stdin
                } else {
                    RunSource::File(PathBuf::from(file))
                });
            }
            "-" => source = Some(RunSource::Stdin),
            flag if flag.starts_with('-') => {
                if flag == "--sandbox" {
                    return Err(
                        "`ibex run` does not support `--sandbox`; for sandboxed execution compile with `ibex3c` and run under `ibex3` (LLP 0022)"
                            .to_string(),
                    );
                }
                return Err(format!("unknown flag {flag:?} for `ibex run`"));
            }
            pos => source = Some(RunSource::File(PathBuf::from(pos))),
        }
        i += 1;
    }

    let source = source.ok_or_else(|| "missing script file, `-`, `-e <code>`, or `-p <expr>`".to_string())?;
    Ok(CliCommand::Run(Box::new(RunOpts {
        source,
        run_args,
        profile,
        bundler,
        embeds,
        no_lockdown,
        web_fetch,
    })))
}

fn parse_build_args(args: &[String]) -> Result<CliCommand, String> {
    let mut entry: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut no_emit = false;
    let mut json = false;
    let mut stub: Option<PathBuf> = None;
    let mut profile = StubProfile::Auto;
    let mut target: Option<String> = None;
    let mut bundler = BundlerMode::Auto;
    let mut embeds = Vec::new();
    let mut gzip = true;
    let mut minify = true;
    let mut no_lockdown = false;
    let mut web_fetch = true;
    let mut snapshot = false;
    let mut snapshot_entry: Option<String> = None;
    let mut aot = false;
    let mut aot_size = false;
    let mut target_cpu: Option<String> = None;
    let mut aot_rt: Option<PathBuf> = None;
    let mut aot_cc: Option<String> = None;
    let mut emit_c: Option<PathBuf> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(CliCommand::Help),
            "-V" | "--version" => return Ok(CliCommand::Version),
            "-o" | "--outfile" | "--output" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "-o requires an output path".to_string())?;
                output = Some(PathBuf::from(v));
            }
            "--no-emit" => no_emit = true,
            "--json" => json = true,
            "--stub" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| "--stub requires a path".to_string())?;
                stub = Some(PathBuf::from(v));
            }
            "--profile" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--profile requires auto|cli|crypto|net|sqlite".to_string())?;
                profile = StubProfile::parse(v)?;
            }
            "--target" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| {
                    "--target requires a target name (e.g. linux-x64, macos-arm64)".to_string()
                })?;
                if v.is_empty()
                    || v.starts_with('-')
                    || v.starts_with('.')
                    || v.contains("..")
                    || !v
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
                {
                    return Err(format!("invalid --target {v:?}"));
                }
                target = Some(v.clone());
            }
            "--bundler" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--bundler requires auto|native|bun".to_string())?;
                bundler = BundlerMode::parse(v)?;
            }
            "--embed" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--embed requires <path>[=<mount>]".to_string())?;
                embeds.push(parse_embed_spec(v));
            }
            "--snapshot" => snapshot = true,
            "--aot" | "--aot=speed" => aot = true,
            "--aot=size" | "--aot-size" => {
                aot = true;
                aot_size = true;
            }
            "--target-cpu" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| {
                    "--target-cpu requires a CPU name (e.g. native, apple-m1, x86-64-v3)"
                        .to_string()
                })?;
                target_cpu = Some(v.clone());
                aot = true;
            }
            "--aot-rt" => {
                i += 1;
                let v = args.get(i).ok_or_else(|| {
                    "--aot-rt requires a path to libibex_standalone_aot_rt.a".to_string()
                })?;
                aot_rt = Some(PathBuf::from(v));
                aot = true;
            }
            "--aot-cc" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--aot-cc requires a C compiler binary".to_string())?;
                aot_cc = Some(v.clone());
                aot = true;
            }
            "--emit-c" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--emit-c requires an output .c path".to_string())?;
                emit_c = Some(PathBuf::from(v));
                aot = true;
            }
            "--entry" => {
                i += 1;
                let v = args
                    .get(i)
                    .ok_or_else(|| "--entry requires an export name".to_string())?;
                snapshot_entry = Some(v.clone());
                snapshot = true;
            }
            "--no-gzip" => gzip = false,
            "--no-minify" => minify = false,
            "--no-lockdown" => no_lockdown = true,
            "--no-web" => web_fetch = false,
            flag if flag.starts_with('-') => {
                return Err(format!("unknown flag {flag:?} for `ibex build`"));
            }
            pos => {
                if entry.is_some() {
                    return Err(format!("unexpected extra positional argument {pos:?}"));
                }
                entry = Some(PathBuf::from(pos));
            }
        }
        i += 1;
    }

    let entry = entry.ok_or_else(|| "missing entry file for `ibex build`".to_string())?;
    let output = if no_emit {
        None
    } else {
        match output {
            Some(p) => Some(p),
            None => Some(derive_default_build_output(&entry)?),
        }
    };
    Ok(CliCommand::Build(Box::new(BuildOpts {
        entry,
        output,
        no_emit,
        json,
        stub,
        profile,
        target,
        bundler,
        embeds,
        gzip,
        minify,
        no_lockdown,
        web_fetch,
        snapshot,
        snapshot_entry,
        aot,
        aot_size,
        target_cpu,
        aot_rt,
        aot_cc,
        emit_c,
    })))
}

fn parse_cli(args: &[String]) -> Result<CliCommand, String> {
    match args.first().map(String::as_str) {
        None | Some("-h" | "--help") => Ok(CliCommand::Help),
        Some("-V" | "--version") => Ok(CliCommand::Version),
        Some("run") => parse_run_args(&args[1..]),
        Some("build") => parse_build_args(&args[1..]),
        Some("stubs") => Ok(CliCommand::Stubs(args[1..].to_vec())),
        // Bare-file / `-e` / `-p` / `-` shorthand routes directly to `ibex run`
        // (enables `#!/usr/bin/env ibex` shebangs and `ibex app.ts --flag`).
        Some(_) => parse_run_args(args),
    }
}

fn validate_profile(explicit: StubProfile, required: StubProfile) -> Result<StubProfile, String> {
    match explicit {
        StubProfile::Auto => Ok(required),
        chosen => {
            let incompatible = matches!(
                (chosen, required),
                (
                    StubProfile::Cli,
                    StubProfile::Crypto | StubProfile::Net | StubProfile::Sqlite
                ) | (StubProfile::Crypto, StubProfile::Net | StubProfile::Sqlite)
                    | (StubProfile::Net, StubProfile::Sqlite)
            );
            if incompatible {
                return Err(format!(
                    "app requires profile `{}` but `--profile {}` was specified (fail-closed per LLP 0019)",
                    required.as_str(),
                    chosen.as_str()
                ));
            }
            Ok(chosen)
        }
    }
}

fn check_in_process_features(profile: StubProfile) -> Result<(), String> {
    const REBUILD_HINT: &str = "cargo build --release -p ibex-standalone --bin ibex --features builder,web-fetch,zlib,crypto,net,sqlite";
    match profile {
        StubProfile::Sqlite if !cfg!(feature = "sqlite") => Err(format!(
            "script requires `node:sqlite`, but this `ibex` binary was built without the `sqlite` feature; rebuild with:\n  {REBUILD_HINT}"
        )),
        StubProfile::Net if !cfg!(feature = "net") => Err(format!(
            "script requires `net` (`fetch`/`WebSocket`), but this `ibex` binary was built without the `net` feature; rebuild with:\n  {REBUILD_HINT}"
        )),
        StubProfile::Crypto if !cfg!(feature = "crypto") => Err(format!(
            "script requires `crypto`, but this `ibex` binary was built without the `crypto` feature; rebuild with:\n  {REBUILD_HINT}"
        )),
        _ => Ok(()),
    }
}

fn build_vfs(embeds: &[(PathBuf, Option<String>)]) -> Result<EmbeddedVfs, String> {
    let mut vfs = EmbeddedVfs::new();
    for (src_path, mount_opt) in embeds {
        let mount = match mount_opt {
            Some(m) if m.starts_with('/') => m.clone(),
            Some(m) => format!("/$ibex/{m}"),
            None => {
                let base = src_path
                    .file_name()
                    .map(|s| s.to_string_lossy().into_owned())
                    .unwrap_or_else(|| "assets".to_string());
                format!("/$ibex/{base}")
            }
        };
        vfs.add_host_path(src_path, &mount)?;
    }
    Ok(vfs)
}

fn report_vm_error(vm: &Vm, err: &VmError) {
    match err {
        VmError::Thrown(_) => {
            let report = vm.inspect_pending_exception();
            eprintln!("{}", report.format_with_stack());
        }
        other => eprintln!("ibex: {other}"),
    }
}

fn execute_run(opts: RunOpts) -> i32 {
    let mut print_result = false;
    let (ibc_bytes, required_profile, script_label) = match opts.source {
        RunSource::File(ref path) => {
            let meta = match fs::metadata(path) {
                Ok(m) => m,
                Err(e) => {
                    eprintln!("ibex: {}: {e}", path.display());
                    return EXIT_USAGE_OR_IO;
                }
            };
            if meta.is_dir() {
                eprintln!("ibex: {}: is a directory", path.display());
                return EXIT_USAGE_OR_IO;
            }
            let label = path.to_string_lossy().into_owned();
            if !meta.is_file() {
                // Non-regular input (FIFO / process substitution): read once bounded.
                let mut raw = Vec::new();
                if let Err(e) = fs::File::open(path)
                    .and_then(|f| f.take(MAX_STDIN_SOURCE_BYTES + 1).read_to_end(&mut raw))
                {
                    eprintln!("ibex: {}: {e}", path.display());
                    return EXIT_USAGE_OR_IO;
                }
                if raw.len() as u64 > MAX_STDIN_SOURCE_BYTES {
                    eprintln!("ibex: {}: exceeds max source size", path.display());
                    return EXIT_USAGE_OR_IO;
                }
                if raw.starts_with(&ibex_bc::format::IBC_MAGIC) {
                    (raw, StubProfile::Cli, label)
                } else {
                    let Ok(src) = String::from_utf8(raw) else {
                        eprintln!("ibex: {}: source is not valid UTF-8", path.display());
                        return EXIT_USAGE_OR_IO;
                    };
                    match compile_inline_source(&src, &label, false) {
                        Ok(out) => (out.ibc_bytes, out.required_profile, label),
                        Err(e) => {
                            eprintln!("{}", e.message);
                            return EXIT_COMPILE_ERROR;
                        }
                    }
                }
            } else {
                // Sniff only the first 4 bytes to detect `.ibc` without double-reading large sources.
                let mut magic = [0u8; 4];
                let is_ibc = fs::File::open(path)
                    .and_then(|mut f| f.read_exact(&mut magic))
                    .is_ok()
                    && magic == ibex_bc::format::IBC_MAGIC;
                if is_ibc {
                    match fs::read(path) {
                        Ok(raw) => (raw, StubProfile::Cli, label),
                        Err(e) => {
                            eprintln!("ibex: {}: {e}", path.display());
                            return EXIT_USAGE_OR_IO;
                        }
                    }
                } else {
                    match compile_entry_detailed(path, false, opts.bundler, false) {
                        Ok(c) => (c.ibc_bytes, c.required_profile, label),
                        Err(e) => {
                            eprintln!("{}", e.message);
                            return EXIT_COMPILE_ERROR;
                        }
                    }
                }
            }
        }
        RunSource::Stdin => {
            let mut src = String::new();
            if let Err(e) = std::io::stdin()
                .lock()
                .take(MAX_STDIN_SOURCE_BYTES + 1)
                .read_to_string(&mut src)
            {
                eprintln!("ibex: failed to read stdin: {e}");
                return EXIT_USAGE_OR_IO;
            }
            if src.len() as u64 > MAX_STDIN_SOURCE_BYTES {
                eprintln!("ibex: stdin exceeds max source size");
                return EXIT_USAGE_OR_IO;
            }
            match compile_inline_source(&src, "<stdin>.ts", false) {
                Ok(out) => (out.ibc_bytes, out.required_profile, "<stdin>".to_owned()),
                Err(e) => {
                    eprintln!("{}", e.message);
                    return EXIT_COMPILE_ERROR;
                }
            }
        }
        RunSource::Eval {
            ref code,
            print_result: pr,
        } => {
            print_result = pr;
            let compile_res = if pr {
                let wrapped = format!("globalThis.__ibex_print_result = (\n{code}\n);");
                compile_inline_source(&wrapped, "<eval>.ts", false)
                    .or_else(|_| compile_inline_source(code, "<eval>.ts", false))
            } else {
                compile_inline_source(code, "<eval>.ts", false)
            };
            match compile_res {
                Ok(out) => (out.ibc_bytes, out.required_profile, "<eval>".to_owned()),
                Err(e) => {
                    eprintln!("{}", e.message);
                    return EXIT_COMPILE_ERROR;
                }
            }
        }
    };

    let chosen_profile = match validate_profile(opts.profile, required_profile) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("ibex: {e}");
            return EXIT_COMPILE_ERROR;
        }
    };
    if let Err(e) = check_in_process_features(chosen_profile) {
        eprintln!("ibex: {e}");
        return EXIT_COMPILE_ERROR;
    }

    if !opts.embeds.is_empty() {
        match build_vfs(&opts.embeds) {
            Ok(vfs) => set_embedded_vfs(vfs),
            Err(e) => {
                eprintln!("ibex: {e}");
                return EXIT_USAGE_OR_IO;
            }
        }
    }

    let exe_argv0 = env::current_exe()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|_| "ibex".to_owned());
    let mut argv = Vec::with_capacity(opts.run_args.len() + 2);
    argv.push(exe_argv0);
    argv.push(script_label);
    argv.extend(opts.run_args);

    let cfg = VmConfig {
        lockdown: false,
        ..VmConfig::default()
    };
    let mut vm = match Vm::new(cfg) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ibex: failed to initialize VM: {e}");
            return EXIT_RUNTIME_ERROR;
        }
    };
    let use_crypto = cfg!(feature = "crypto")
        || matches!(
            chosen_profile,
            StubProfile::Crypto | StubProfile::Net | StubProfile::Sqlite
        );
    let handle = match install_cli_host_with_profile(
        &mut vm,
        argv,
        opts.web_fetch,
        use_crypto,
        !opts.no_lockdown,
    ) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("ibex: failed to initialize CLI host: {e}");
            return EXIT_RUNTIME_ERROR;
        }
    };

    match vm.run_module(ibc_bytes) {
        Ok(v) => {
            if let Some(reason) = vm.promise_rejection(v) {
                let rep = vm.inspect_thrown(reason);
                eprintln!("Uncaught (in promise): {}", rep.format_with_stack());
                restore_tty_on_exit();
                return EXIT_RUNTIME_ERROR;
            }
            if print_result {
                let r_v = vm.push_root(v);
                let a_pr = vm.roots.atoms.intern("__ibex_print_result");
                let g = vm.roots.intrinsics.global_obj;
                let pv = get_prop_result(&mut vm, ibex_value::Value::from_object(g), a_pr, None)
                    .unwrap_or(ibex_value::Value::UNDEFINED);
                let v_live = vm.root_at(r_v);
                let out_v = if pv.is_undefined() && !v_live.is_undefined() {
                    v_live
                } else {
                    pv
                };
                println!(
                    "{}",
                    format_inspect(&vm, out_v, &InspectFormatOptions::console())
                );
                vm.pop_roots(r_v);
            }
        }
        Err(e) => {
            if let Some(code) = CliHostHandle::explicit_exit_code() {
                restore_tty_on_exit();
                return code;
            }
            let exit_code = if matches!(e, VmError::Verify(_)) {
                EXIT_USAGE_OR_IO
            } else {
                EXIT_RUNTIME_ERROR
            };
            report_vm_error(&vm, &e);
            restore_tty_on_exit();
            return exit_code;
        }
    }

    if let Err(e) = handle.run_until_idle(&mut vm) {
        if let Some(code) = CliHostHandle::explicit_exit_code() {
            restore_tty_on_exit();
            return code;
        }
        report_vm_error(&vm, &e);
        restore_tty_on_exit();
        return EXIT_RUNTIME_ERROR;
    }

    let (unhandled, _) = vm.take_unhandled_rejections();
    if !unhandled.is_empty() {
        for rej in unhandled {
            let rep = vm.inspect_thrown(rej);
            eprintln!("UnhandledPromiseRejection: {}", rep.format_with_stack());
        }
        restore_tty_on_exit();
        return EXIT_RUNTIME_ERROR;
    }

    let code = handle.exit_code(&mut vm);
    restore_tty_on_exit();
    code
}

fn execute_build(opts: BuildOpts) -> i32 {
    let t_total = Instant::now();
    let json = opts.json;

    // 1. Bundle + compile to .ibc
    let compiled = match compile_entry_detailed(&opts.entry, opts.minify, opts.bundler, opts.snapshot) {
        Ok(v) => v,
        Err(e) => {
            return emit_build_error(json, EXIT_COMPILE_ERROR, &e.message, &e.diagnostics);
        }
    };

    // 2. Auto-select smallest matching profile (or validate explicit profile fail-closed)
    let chosen_profile = match validate_profile(opts.profile, compiled.required_profile) {
        Ok(p) => p,
        Err(e) => {
            return emit_build_error(json, EXIT_COMPILE_ERROR, &format!("ibex: {e}"), &[]);
        }
    };

    // 3. `--no-emit`: stop cleanly after validation & bytecode compilation (no stubs, no snapshot exec, no output)
    if opts.no_emit {
        let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
        if json {
            println!(
                "{}",
                format_build_ok_json(
                    "no-emit",
                    None,
                    compiled.ibc_bytes.len() as u64,
                    chosen_profile,
                    &compiled,
                    total_ms,
                )
            );
        } else {
            println!(
                "Checked {} ({:.1} KiB bytecode, profile={}, bundler={}) in {:.0} ms",
                opts.entry.display(),
                compiled.ibc_bytes.len() as f64 / 1024.0,
                chosen_profile.as_str(),
                compiled.bundler_used,
                total_ms
            );
        }
        return EXIT_OK;
    }

    let output_path = opts.output.clone().unwrap();

    // 4. Native C11 AOT path (`ibex build --aot`)
    if opts.aot {
        if let Some(ref t) = opts.target
            && t != host_target_name()
        {
            return emit_build_error(
                json,
                EXIT_USAGE_OR_IO,
                &format!(
                    "ibex: `--aot` does not support cross-target `--target {t}` (host is `{}`)",
                    host_target_name()
                ),
                &[],
            );
        }
        if opts.snapshot {
            return emit_build_error(
                json,
                EXIT_USAGE_OR_IO,
                "ibex: `--aot` cannot be combined with `--snapshot`",
                &[],
            );
        }
        if !opts.embeds.is_empty() {
            return emit_build_error(
                json,
                EXIT_USAGE_OR_IO,
                "ibex: `--aot` does not yet support `--embed` VFS assets",
                &[],
            );
        }
        let rt_lib = match locate_aot_rt_lib(opts.aot_rt, opts.aot_size) {
            Ok(p) => p,
            Err(e) => {
                return emit_build_error(json, EXIT_TOOLCHAIN_ERROR, &format!("ibex: {e}"), &[]);
            }
        };
        let mut flags = 0u32;
        if opts.no_lockdown {
            flags |= FLAG_NO_LOCKDOWN;
        }
        if opts.web_fetch {
            flags |= FLAG_WEB_FETCH;
        }
        let aot_opts = CompileAotOptions {
            rt_lib_path: Some(rt_lib.clone()),
            emit_c_path: opts.emit_c.clone(),
            ubsan: false,
            cc: opts.aot_cc.clone(),
            target_cpu: opts.target_cpu.clone(),
            optimize_size: opts.aot_size,
        };
        let t_aot = Instant::now();
        let final_bytes = match build_aot_cli_binary(
            &compiled.ibc_bytes,
            &output_path,
            &rt_lib,
            &aot_opts,
            flags,
        ) {
            Ok(sz) => sz,
            Err(e) => {
                return emit_build_error(json, EXIT_TOOLCHAIN_ERROR, &format!("ibex: {e}"), &[]);
            }
        };
        let aot_ms = t_aot.elapsed().as_secs_f64() * 1000.0;
        let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;
        if json {
            println!(
                "{}",
                format_build_ok_json(
                    "aot",
                    Some(&output_path),
                    final_bytes,
                    chosen_profile,
                    &compiled,
                    total_ms,
                )
            );
        } else {
            println!(
                "Built {} ({:.2} MiB, AOT C11{}, profile={}, bundler={}) in {:.0} ms [bundle {:.0} ms, compile {:.0} ms, aot-c11 {:.0} ms]",
                output_path.display(),
                final_bytes as f64 / (1024.0 * 1024.0),
                if opts.aot_size { " -Os" } else { "" },
                chosen_profile.as_str(),
                compiled.bundler_used,
                total_ms,
                compiled.bundle_ms,
                compiled.compile_ms,
                aot_ms
            );
            if !compiled.used_node.is_empty() {
                println!("  node:* imports: {}", compiled.used_node.join(", "));
            }
        }
        return EXIT_OK;
    }

    // 5. Standalone prebuilt-stub packaging path
    let stub_path = match locate_stub(opts.stub.clone(), chosen_profile, opts.target.as_deref()) {
        Ok(p) => p,
        Err(e) => {
            return emit_build_error(json, EXIT_TOOLCHAIN_ERROR, &format!("ibex: {e}"), &[]);
        }
    };
    let stub_fmt = detect_stub_format(&stub_path);

    let vfs = match build_vfs(&opts.embeds) {
        Ok(v) => v,
        Err(e) => {
            return emit_build_error(json, EXIT_USAGE_OR_IO, &format!("ibex: {e}"), &[]);
        }
    };

    let t_snap = Instant::now();
    let mut compile_ms = compiled.compile_ms;
    let payload_bytes = if opts.snapshot {
        match capture_snapshot_payload(&compiled.ibc_bytes, &vfs, chosen_profile, &opts) {
            Ok(bytes) => {
                compile_ms += t_snap.elapsed().as_secs_f64() * 1000.0;
                bytes
            }
            Err(e) => {
                return emit_build_error(json, EXIT_TOOLCHAIN_ERROR, &format!("ibex: {e}"), &[]);
            }
        }
    } else {
        compiled.ibc_bytes.clone()
    };

    let t_pkg = Instant::now();
    let mut flags = 0u32;
    if opts.no_lockdown {
        flags |= FLAG_NO_LOCKDOWN;
    }
    if opts.web_fetch {
        flags |= FLAG_WEB_FETCH;
    }
    if opts.snapshot {
        flags |= FLAG_SNAPSHOT;
    }
    if matches!(
        chosen_profile,
        StubProfile::Crypto | StubProfile::Net | StubProfile::Sqlite
    ) {
        flags |= FLAG_CRYPTO;
    }
    if matches!(chosen_profile, StubProfile::Net | StubProfile::Sqlite) {
        flags |= FLAG_NET;
    }
    if chosen_profile == StubProfile::Sqlite {
        flags |= FLAG_SQLITE;
    }
    let stats = match append_payload_with_vfs(
        &stub_path,
        &output_path,
        &payload_bytes,
        if vfs.is_empty() { None } else { Some(&vfs) },
        opts.gzip,
        flags,
    ) {
        Ok(s) => s,
        Err(e) => {
            return emit_build_error(json, EXIT_TOOLCHAIN_ERROR, &format!("ibex: {e}"), &[]);
        }
    };
    let pkg_ms = t_pkg.elapsed().as_secs_f64() * 1000.0;
    let total_ms = t_total.elapsed().as_secs_f64() * 1000.0;

    if json {
        println!(
            "{}",
            format_build_ok_json(
                "stub",
                Some(&output_path),
                stats.final_binary_bytes as u64,
                chosen_profile,
                &compiled,
                total_ms,
            )
        );
    } else {
        println!(
            "Built {} ({:.2} MiB, {}, profile={}, bundler={}) in {:.0} ms [bundle {:.0} ms, compile {:.0} ms, package {:.0} ms]",
            output_path.display(),
            stats.final_binary_bytes as f64 / (1024.0 * 1024.0),
            stub_fmt,
            chosen_profile.as_str(),
            compiled.bundler_used,
            total_ms,
            compiled.bundle_ms,
            compile_ms,
            pkg_ms
        );
        println!(
            "  stub: {} ({:.2} MiB) | bundle: {:.1} KiB | payload: {:.1} KiB -> stored: {:.1} KiB ({}){}",
            stub_path.file_name().unwrap_or_default().to_string_lossy(),
            stats.stub_bytes as f64 / (1024.0 * 1024.0),
            compiled.total_source_bytes as f64 / 1024.0,
            stats.raw_ibc_bytes as f64 / 1024.0,
            stats.stored_payload_bytes as f64 / 1024.0,
            if stats.gzip { "gzip" } else { "raw" },
            if vfs.is_empty() {
                String::new()
            } else {
                format!(" | vfs: {} file(s)", vfs.len())
            }
        );
        if !compiled.used_node.is_empty() {
            println!("  node:* imports: {}", compiled.used_node.join(", "));
        }
    }
    EXIT_OK
}

fn main() {
    let raw_cli: Vec<String> = env::args().skip(1).collect();
    let wants_json = raw_cli.first().map(String::as_str) == Some("build")
        && raw_cli.iter().any(|a| a == "--json");
    match parse_cli(&raw_cli) {
        Ok(CliCommand::Help) => {
            println!("{MAIN_USAGE}");
            process::exit(EXIT_OK);
        }
        Ok(CliCommand::Version) => {
            println!(
                "ibex {} (ibc v{})",
                env!("CARGO_PKG_VERSION"),
                ibex_bc::format::IBC_VERSION
            );
            process::exit(EXIT_OK);
        }
        Ok(CliCommand::Stubs(sub_args)) => {
            if let Err(e) = run_stubs_command(&sub_args) {
                eprintln!("ibex stubs: {e}");
                process::exit(EXIT_TOOLCHAIN_ERROR);
            }
        }
        Ok(CliCommand::Run(opts)) => process::exit(execute_run(*opts)),
        Ok(CliCommand::Build(opts)) => process::exit(execute_build(*opts)),
        Err(e) => {
            if wants_json {
                let code = emit_build_error(true, EXIT_USAGE_OR_IO, &format!("ibex: {e}"), &[]);
                process::exit(code);
            }
            eprintln!("ibex: {e}\n\nRun `ibex --help` for usage.");
            process::exit(EXIT_USAGE_OR_IO);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(items: &[&str]) -> Vec<String> {
        items.iter().map(|x| (*x).to_string()).collect()
    }

    #[test]
    fn parses_bare_file_shorthand_and_positional_boundary() {
        let cmd = parse_cli(&s(&["app.ts", "--sandbox", "--flag", "val"])).unwrap();
        match cmd {
            CliCommand::Run(opts) => {
                assert_eq!(opts.source, RunSource::File(PathBuf::from("app.ts")));
                assert_eq!(opts.run_args, s(&["--sandbox", "--flag", "val"]));
            }
            other => panic!("expected Run, got {other:?}"),
        }
    }

    #[test]
    fn rejects_sandbox_flag_before_entry() {
        let err = parse_cli(&s(&["run", "--sandbox", "app.ts"])).unwrap_err();
        assert!(err.contains("ibex3"));
    }

    #[test]
    fn parses_eval_print_and_stdin_run_modes() {
        match parse_cli(&s(&["-e", "console.log(1)", "arg1"])).unwrap() {
            CliCommand::Run(opts) => {
                assert_eq!(
                    opts.source,
                    RunSource::Eval {
                        code: "console.log(1)".into(),
                        print_result: false,
                    }
                );
                assert_eq!(opts.run_args, s(&["arg1"]));
            }
            other => panic!("expected Run, got {other:?}"),
        }
        match parse_cli(&s(&["run", "-p", "1 + 2"])).unwrap() {
            CliCommand::Run(opts) => {
                assert_eq!(
                    opts.source,
                    RunSource::Eval {
                        code: "1 + 2".into(),
                        print_result: true,
                    }
                );
            }
            other => panic!("expected Run, got {other:?}"),
        }
        match parse_cli(&s(&["run", "-", "--", "x"])).unwrap() {
            CliCommand::Run(opts) => {
                assert_eq!(opts.source, RunSource::Stdin);
                assert_eq!(opts.run_args, s(&["x"]));
            }
            other => panic!("expected Run, got {other:?}"),
        }
    }

    #[test]
    fn derives_default_build_outputs_and_parses_build_flags() {
        assert_eq!(
            derive_default_build_output(Path::new("src/mytool.ts")).unwrap(),
            PathBuf::from("mytool")
        );
        assert_eq!(
            derive_default_build_output(Path::new("packages/demo/index.ts")).unwrap(),
            PathBuf::from("demo")
        );
        assert!(derive_default_build_output(Path::new("app")).is_err());

        match parse_cli(&s(&["build", "--aot=size", "--json", "src/app.ts"])).unwrap() {
            CliCommand::Build(opts) => {
                assert!(opts.aot);
                assert!(opts.aot_size);
                assert!(opts.json);
                assert!(!opts.no_emit);
                assert_eq!(opts.output, Some(PathBuf::from("app")));
            }
            other => panic!("expected Build, got {other:?}"),
        }

        match parse_cli(&s(&["build", "--no-emit", "--json", "src/app.ts"])).unwrap() {
            CliCommand::Build(opts) => {
                assert!(opts.no_emit);
                assert!(opts.json);
                assert_eq!(opts.output, None);
            }
            other => panic!("expected Build, got {other:?}"),
        }
    }

    #[test]
    fn parses_help_version_and_stubs() {
        assert_eq!(parse_cli(&s(&[])).unwrap(), CliCommand::Help);
        assert_eq!(parse_cli(&s(&["--help"])).unwrap(), CliCommand::Help);
        assert_eq!(parse_cli(&s(&["-V"])).unwrap(), CliCommand::Version);
        assert_eq!(
            parse_cli(&s(&["stubs", "list"])).unwrap(),
            CliCommand::Stubs(s(&["list"]))
        );
    }
}

#[path = "ibex_support/helpers.rs"]
mod ibex_support;
use ibex_support::*;
