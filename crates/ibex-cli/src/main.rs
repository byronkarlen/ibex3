//! `ibex3` — minimal, high-speed AOT bytecode runtime binary (zero parser/compiler linked).
//!
//! @ref LLP 0001#3-core-vm-architecture — minimal runtime binary
//! @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — CLI snapshot save/restore
//! @ref LLP 0014.001#24-hardened-ibex3--ibex3c-clis — strict flags, semantic exit codes, --json, --describe

mod json_out;

use ibex_vm::{
    HostClock, HostConsole, HostRng, InspectFormatOptions, StopReason, Vm, VmConfig, VmError,
    format_inspect, restore_snapshot, save_snapshot,
};
use json_out::{
    BoundedLogBuffer, CliErrorPayload, JsonReport, render_json_report, render_realm_human,
};
use std::env;
use std::fs;
use std::io::Read;
use std::process;
use std::sync::{
    Arc, Mutex,
    atomic::{AtomicU64, Ordering},
};
use std::time::{Duration, Instant};

const MAX_STDIN_IBC_BYTES: usize = 64 * 1024 * 1024;

// Semantic exit codes (LLP 0014.001 §2.4)
const EXIT_OK: i32 = 0;
const EXIT_THROWN: i32 = 1;
const EXIT_USAGE_OR_IO: i32 = 2;
const EXIT_FUEL: i32 = 3;
const EXIT_TIMEOUT_OR_INTERRUPT: i32 = 4;
const EXIT_OOM: i32 = 5;
const EXIT_CAP_DENIED: i32 = 6;

fn usage() -> &'static str {
    "ibex3 — minimal zero-parser .ibc bytecode runtime\n\n\
Usage:\n\
  ibex3 [options] <file.ibc | ->\n\n\
Options:\n\
  --fuel <n>             Deterministic fuel budget (exit 3 on exhaustion)\n\
  --timeout-ms <ms>      Wall-clock deadline in milliseconds (exit 4)\n\
  --max-heap-mb <n>      Hard heap cap in MiB, 1..=2047 (exit 5)\n\
  --now-ms <i64>         Deterministic clock timestamp\n\
  --seed <u64>           Deterministic PRNG seed\n\
  --tz <minutes>         Deterministic timezone offset in minutes\n\
  --no-lockdown          Disable default CapSec intrinsic lockdown\n\
  --allow-eval           Enable runtime eval (requires eval feature)\n\
  --web-core / --web     Install Web Core / Web Fetch globals\n\
  --call <globalFn>      Invoke global function after module init / snapshot restore\n\
  --load-snapshot <ibs>  Restore realm snapshot (.ibs)\n\
  --save-snapshot <ibs>  Save realm snapshot (.ibs)\n\
  --json                 Emit structured JSON execution report to stdout\n\
  --print-result         Print module/call return value\n\
  --print-boot-ms        Print VM boot latency to stderr\n\
  --print-fuel           Print fuel_spent to stderr\n\
  --stats[--detail]      Print GC and slow-path statistics\n\
  --describe             Describe realm capabilities\n\
  --cpu-profile <file>   Write V8 .cpuprofile (inspect feature)\n\
  --fuel-profile <file>  Write folded fuel flamegraph (inspect feature)\n\
  --heap-snapshot <file> Write heap snapshot (inspect feature)\n\
  --pgo-feedback <file>  Write offline AOT PGO IC/callee feedback (inspect feature)\n\
  -h, --help             Show this help\n\
  -V, --version          Show version\n\n\
Note: ibex3 executes precompiled .ibc bytecode only.\n\
      To run TypeScript/JavaScript source directly, use `ibex <file.ts>` or `ibex3c <file.ts>`."
}

fn is_source_file_extension(path: &str) -> bool {
    let lower = path.to_ascii_lowercase();
    [".ts", ".tsx", ".mts", ".cts", ".js", ".jsx", ".mjs", ".cjs"]
        .iter()
        .any(|ext| lower.ends_with(ext))
}

#[derive(Debug, Default, PartialEq, Eq)]
struct CliOptions {
    path: Option<String>,
    load_snap: Option<String>,
    save_snap: Option<String>,
    call_entry: Option<String>,
    print_result: bool,
    print_boot_ms: bool,
    print_fuel: bool,
    json_output: bool,
    describe: bool,
    fuel_budget: Option<u64>,
    timeout_ms: Option<u64>,
    max_heap_mb: Option<usize>,
    now_ms: Option<i64>,
    seed: Option<u64>,
    tz_minutes: Option<i32>,
    no_lockdown: bool,
    allow_eval: bool,
    allow_unhandled_rejections: bool,
    web_core: bool,
    print_stats: bool,
    stats_detail: bool,
    #[cfg(feature = "web")]
    web: bool,
    #[cfg(feature = "shared-memory")]
    enable_shared_memory: bool,
    #[cfg(feature = "shared-memory")]
    allow_shared_blocking: bool,
    #[cfg(feature = "inspect")]
    cpu_profile: Option<String>,
    #[cfg(feature = "inspect")]
    fuel_profile: Option<String>,
    #[cfg(feature = "inspect")]
    heap_snapshot: Option<String>,
    #[cfg(feature = "inspect")]
    pgo_feedback: Option<String>,
}

#[derive(Debug, PartialEq, Eq)]
#[allow(clippy::large_enum_variant)]
enum CliAction {
    Help,
    Version,
    Run(CliOptions),
}

fn parse_u64_flag(flag: &str, raw: &str) -> Result<u64, String> {
    raw.parse::<u64>()
        .map_err(|e| format!("invalid {flag} value {raw:?}: {e}"))
}

fn parse_i64_flag(flag: &str, raw: &str) -> Result<i64, String> {
    raw.parse::<i64>()
        .map_err(|e| format!("invalid {flag} value {raw:?}: {e}"))
}

fn parse_tz_minutes(raw: &str) -> Result<i32, String> {
    let mins = raw
        .parse::<i32>()
        .map_err(|e| format!("invalid --tz value {raw:?}: {e}"))?;
    if !(-840..=840).contains(&mins) {
        return Err(format!(
            "invalid --tz value {mins}: must be in -840..=840 minutes"
        ));
    }
    Ok(mins)
}

fn parse_max_heap_mb(raw: &str) -> Result<usize, String> {
    let mb = raw
        .parse::<usize>()
        .map_err(|e| format!("invalid --max-heap-mb value {raw:?}: {e}"))?;
    if !(1..=2047).contains(&mb) {
        return Err(format!(
            "invalid --max-heap-mb value {mb}: must be in 1..=2047 (32-bit cage limit)"
        ));
    }
    Ok(mb)
}

fn take_flag_value<'a>(flag: &str, args: &'a [String], i: &mut usize) -> Result<&'a str, String> {
    if *i + 1 >= args.len() {
        return Err(format!("{flag} requires a value"));
    }
    *i += 1;
    Ok(args[*i].as_str())
}

fn parse_cli_args(args: &[String]) -> Result<CliAction, String> {
    let mut opts = CliOptions::default();
    let mut i = 0;
    let mut end_of_flags = false;
    while i < args.len() {
        let arg = args[i].as_str();
        if end_of_flags {
            if opts.path.is_some() {
                return Err(format!("unexpected extra positional argument {arg:?}"));
            }
            opts.path = Some(arg.to_string());
            i += 1;
            continue;
        }
        match arg {
            "--" => end_of_flags = true,
            "-h" | "--help" => return Ok(CliAction::Help),
            "-V" | "--version" => return Ok(CliAction::Version),
            "--print-result" => opts.print_result = true,
            "--print-boot-ms" => opts.print_boot_ms = true,
            "--print-fuel" => opts.print_fuel = true,
            "--json" => opts.json_output = true,
            "--describe" => opts.describe = true,
            "--no-lockdown" => opts.no_lockdown = true,
            "--allow-eval" => opts.allow_eval = true,
            "--allow-unhandled-rejections" => opts.allow_unhandled_rejections = true,
            #[cfg(feature = "shared-memory")]
            "--enable-shared-memory" => opts.enable_shared_memory = true,
            #[cfg(feature = "shared-memory")]
            "--allow-shared-blocking" => {
                opts.enable_shared_memory = true;
                opts.allow_shared_blocking = true;
            }
            "--stats" => opts.print_stats = true,
            "--stats-detail" => {
                opts.print_stats = true;
                opts.stats_detail = true;
            }
            "--web-core" => {
                #[cfg(feature = "web-core")]
                {
                    opts.web_core = true;
                }
                #[cfg(not(feature = "web-core"))]
                {
                    return Err(
                        "--web-core requires building ibex3 with `--features web-core`".to_string(),
                    );
                }
            }
            #[cfg(feature = "web")]
            "--web" => opts.web = true,
            #[cfg(not(feature = "web"))]
            "--web" => {
                return Err("--web requires building ibex3 with `--features web`".to_string());
            }
            "--fuel" => {
                let raw = take_flag_value("--fuel", args, &mut i)?;
                opts.fuel_budget = Some(parse_u64_flag("--fuel", raw)?);
            }
            a if a.starts_with("--fuel=") => {
                opts.fuel_budget = Some(parse_u64_flag("--fuel", &a["--fuel=".len()..])?);
            }
            "--timeout-ms" => {
                let raw = take_flag_value("--timeout-ms", args, &mut i)?;
                opts.timeout_ms = Some(parse_u64_flag("--timeout-ms", raw)?);
            }
            a if a.starts_with("--timeout-ms=") => {
                opts.timeout_ms =
                    Some(parse_u64_flag("--timeout-ms", &a["--timeout-ms=".len()..])?);
            }
            "--max-heap-mb" => {
                let raw = take_flag_value("--max-heap-mb", args, &mut i)?;
                opts.max_heap_mb = Some(parse_max_heap_mb(raw)?);
            }
            a if a.starts_with("--max-heap-mb=") => {
                opts.max_heap_mb = Some(parse_max_heap_mb(&a["--max-heap-mb=".len()..])?);
            }
            "--now-ms" => {
                let raw = take_flag_value("--now-ms", args, &mut i)?;
                opts.now_ms = Some(parse_i64_flag("--now-ms", raw)?);
            }
            a if a.starts_with("--now-ms=") => {
                opts.now_ms = Some(parse_i64_flag("--now-ms", &a["--now-ms=".len()..])?);
            }
            "--seed" => {
                let raw = take_flag_value("--seed", args, &mut i)?;
                opts.seed = Some(parse_u64_flag("--seed", raw)?);
            }
            a if a.starts_with("--seed=") => {
                opts.seed = Some(parse_u64_flag("--seed", &a["--seed=".len()..])?);
            }
            "--tz" => {
                let raw = take_flag_value("--tz", args, &mut i)?;
                opts.tz_minutes = Some(parse_tz_minutes(raw)?);
            }
            a if a.starts_with("--tz=") => {
                opts.tz_minutes = Some(parse_tz_minutes(&a["--tz=".len()..])?);
            }
            "--load-snapshot" | "--snapshot" => {
                let raw = take_flag_value(arg, args, &mut i)?;
                opts.load_snap = Some(raw.to_string());
            }
            "--save-snapshot" => {
                let raw = take_flag_value("--save-snapshot", args, &mut i)?;
                opts.save_snap = Some(raw.to_string());
            }
            "--call" => {
                let raw = take_flag_value("--call", args, &mut i)?;
                opts.call_entry = Some(raw.to_string());
            }
            #[cfg(feature = "inspect")]
            "--cpu-profile" => {
                opts.cpu_profile =
                    Some(take_flag_value("--cpu-profile", args, &mut i)?.to_string());
            }
            #[cfg(feature = "inspect")]
            a if a.starts_with("--cpu-profile=") => {
                let raw = &a["--cpu-profile=".len()..];
                if raw.is_empty() {
                    return Err("--cpu-profile requires an output file path".to_string());
                }
                opts.cpu_profile = Some(raw.to_string());
            }
            #[cfg(feature = "inspect")]
            "--fuel-profile" => {
                opts.fuel_profile =
                    Some(take_flag_value("--fuel-profile", args, &mut i)?.to_string());
            }
            #[cfg(feature = "inspect")]
            a if a.starts_with("--fuel-profile=") => {
                let raw = &a["--fuel-profile=".len()..];
                if raw.is_empty() {
                    return Err("--fuel-profile requires an output file path".to_string());
                }
                opts.fuel_profile = Some(raw.to_string());
            }
            #[cfg(feature = "inspect")]
            "--heap-snapshot" => {
                opts.heap_snapshot =
                    Some(take_flag_value("--heap-snapshot", args, &mut i)?.to_string());
            }
            #[cfg(feature = "inspect")]
            a if a.starts_with("--heap-snapshot=") => {
                let raw = &a["--heap-snapshot=".len()..];
                if raw.is_empty() {
                    return Err("--heap-snapshot requires an output file path".to_string());
                }
                opts.heap_snapshot = Some(raw.to_string());
            }
            #[cfg(feature = "inspect")]
            "--pgo-feedback" => {
                opts.pgo_feedback =
                    Some(take_flag_value("--pgo-feedback", args, &mut i)?.to_string());
            }
            #[cfg(feature = "inspect")]
            a if a.starts_with("--pgo-feedback=") => {
                let raw = &a["--pgo-feedback=".len()..];
                if raw.is_empty() {
                    return Err("--pgo-feedback requires an output file path".to_string());
                }
                opts.pgo_feedback = Some(raw.to_string());
            }
            #[cfg(not(feature = "inspect"))]
            flag @ ("--cpu-profile" | "--fuel-profile" | "--heap-snapshot" | "--pgo-feedback") => {
                return Err(format!(
                    "{flag} requires building ibex3 with `--features inspect`"
                ));
            }
            #[cfg(not(feature = "inspect"))]
            a if a.starts_with("--cpu-profile=")
                || a.starts_with("--fuel-profile=")
                || a.starts_with("--heap-snapshot=")
                || a.starts_with("--pgo-feedback=") =>
            {
                let flag = a.split('=').next().unwrap_or(a);
                return Err(format!(
                    "{flag} requires building ibex3 with `--features inspect`"
                ));
            }
            "-" => {
                if opts.path.is_some() {
                    return Err("unexpected extra positional argument \"-\"".to_string());
                }
                opts.path = Some("-".to_string());
            }
            unknown if unknown.starts_with('-') => {
                return Err(format!("unknown option {unknown:?}"));
            }
            positional => {
                if opts.path.is_some() {
                    return Err(format!(
                        "unexpected extra positional argument {positional:?}"
                    ));
                }
                opts.path = Some(positional.to_string());
            }
        }
        i += 1;
    }

    if opts.path.is_none() && opts.load_snap.is_none() && !opts.describe {
        return Err(usage().to_string());
    }
    Ok(CliAction::Run(opts))
}

fn make_seeded_rng(seed: u64) -> HostRng {
    let init = if seed == 0 {
        0x9e37_79b9_7f4a_7c15
    } else {
        seed
    };
    let state = Arc::new(AtomicU64::new(init));
    HostRng::from_next_u64(move || {
        let mut x = state.load(Ordering::Relaxed);
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        state.store(x, Ordering::Relaxed);
        x
    })
}

fn read_input_bytes(path: &str) -> Result<Vec<u8>, String> {
    if path == "-" {
        let mut buf = Vec::new();
        let stdin = std::io::stdin();
        let mut handle = stdin.lock().take((MAX_STDIN_IBC_BYTES + 1) as u64);
        handle
            .read_to_end(&mut buf)
            .map_err(|e| format!("failed to read stdin: {e}"))?;
        if buf.len() > MAX_STDIN_IBC_BYTES {
            return Err(format!(
                "stdin bytecode exceeds {MAX_STDIN_IBC_BYTES} byte limit"
            ));
        }
        Ok(buf)
    } else {
        fs::read(path).map_err(|e| format!("failed to read {path}: {e}"))
    }
}

fn classify_vm_error(vm: &Vm, err: &VmError) -> (i32, CliErrorPayload, String) {
    match err {
        VmError::Thrown(_) => {
            let report = vm.inspect_pending_exception();
            let code = if report.is_cap_denied() {
                EXIT_CAP_DENIED
            } else {
                EXIT_THROWN
            };
            let human = report.format_with_stack();
            (code, CliErrorPayload::Thrown(report), human)
        }
        VmError::BudgetExceeded => {
            if let Some(ctx) = vm.last_stop_context() {
                let code = match ctx.reason {
                    StopReason::DeadlineExceeded | StopReason::Interrupted => {
                        EXIT_TIMEOUT_OR_INTERRUPT
                    }
                    _ => EXIT_FUEL,
                };
                let human = ctx.format_summary();
                (code, CliErrorPayload::Stop(ctx.clone()), human)
            } else {
                let code = if vm.timed_out() || vm.interrupted_abort() {
                    EXIT_TIMEOUT_OR_INTERRUPT
                } else {
                    EXIT_FUEL
                };
                let reason = if vm.timed_out() {
                    "deadline_exceeded"
                } else if vm.interrupted_abort() {
                    "interrupted"
                } else {
                    "out_of_fuel"
                };
                let msg = err.to_string();
                (
                    code,
                    CliErrorPayload::Simple {
                        kind: "stop",
                        reason,
                        message: msg.clone(),
                    },
                    msg,
                )
            }
        }
        VmError::OutOfMemory => {
            if let Some(ctx) = vm.last_stop_context() {
                let human = ctx.format_summary();
                (EXIT_OOM, CliErrorPayload::Stop(ctx.clone()), human)
            } else {
                let msg = err.to_string();
                (
                    EXIT_OOM,
                    CliErrorPayload::Simple {
                        kind: "stop",
                        reason: "out_of_memory",
                        message: msg.clone(),
                    },
                    msg,
                )
            }
        }
        VmError::Verify(msg) => (
            EXIT_USAGE_OR_IO,
            CliErrorPayload::Simple {
                kind: "verify",
                reason: "verify_error",
                message: msg.clone(),
            },
            format!("bytecode verification failed: {msg}"),
        ),
        VmError::Internal(msg) => (
            EXIT_THROWN,
            CliErrorPayload::Simple {
                kind: "internal",
                reason: "internal_error",
                message: msg.clone(),
            },
            format!("internal error: {msg}"),
        ),
    }
}

fn emit_simple_failure(
    json_output: bool,
    exit_code: i32,
    kind: &'static str,
    message: String,
) -> ! {
    if json_output {
        let rep = JsonReport {
            ok: false,
            exit_code,
            result: None,
            error: Some(CliErrorPayload::Simple {
                kind,
                reason: kind,
                message,
            }),
            unhandled_rejections: Vec::new(),
            unhandled_rejections_overflow: 0,
            logs: Vec::new(),
            logs_truncated: false,
            fuel_spent: 0,
            boot_ms: 0.0,
            heap_charged_bytes: 0,
            max_heap_bytes: 0,
            heap_stats: None,
            realm: None,
        };
        println!("{}", render_json_report(&rep));
    } else if message == usage() {
        eprintln!("{message}");
    } else {
        eprintln!("ibex3: {message}");
        if kind == "cli" {
            eprintln!("{}", usage());
        }
    }
    process::exit(exit_code);
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let wants_json = args.iter().any(|a| a == "--json");
    let opts = match parse_cli_args(&args) {
        Ok(CliAction::Help) => {
            println!("{}", usage());
            process::exit(EXIT_OK);
        }
        Ok(CliAction::Version) => {
            println!(
                "ibex3 {} (ibc v{})",
                env!("CARGO_PKG_VERSION"),
                ibex_bc::format::IBC_VERSION
            );
            process::exit(EXIT_OK);
        }
        Ok(CliAction::Run(opts)) => opts,
        Err(msg) => emit_simple_failure(wants_json, EXIT_USAGE_OR_IO, "cli", msg),
    };

    // @ref LLP 0022#21-binary-topology--3-verb-grammar-ibex-ibex3-ibex3c — zero-parser source guardrail
    if let Some(ref file_path) = opts.path
        && file_path != "-"
        && is_source_file_extension(file_path)
    {
        emit_simple_failure(
            opts.json_output,
            EXIT_USAGE_OR_IO,
            "cli",
            format!(
                "{file_path} is JS/TS source; ibex3 runs .ibc bytecode only — run `ibex {file_path}` or compile with `ibex3c {file_path}`"
            ),
        );
    }

    let CliOptions {
        path,
        load_snap,
        save_snap,
        call_entry,
        print_result,
        print_boot_ms,
        print_fuel,
        json_output,
        describe,
        fuel_budget,
        timeout_ms,
        max_heap_mb,
        now_ms,
        seed,
        tz_minutes,
        no_lockdown,
        allow_eval,
        allow_unhandled_rejections,
        web_core,
        print_stats,
        stats_detail,
        #[cfg(feature = "web")]
        web,
        #[cfg(feature = "shared-memory")]
        enable_shared_memory,
        #[cfg(feature = "shared-memory")]
        allow_shared_blocking,
        #[cfg(feature = "inspect")]
        cpu_profile,
        #[cfg(feature = "inspect")]
        fuel_profile,
        #[cfg(feature = "inspect")]
        heap_snapshot,
        #[cfg(feature = "inspect")]
        pgo_feedback,
    } = opts;

    let log_buf = Arc::new(Mutex::new(BoundedLogBuffer::default()));
    let mut cfg = VmConfig::default();
    if no_lockdown {
        cfg.lockdown = false;
    }
    if allow_eval {
        cfg.allow_eval = true;
    }
    if let Some(f) = fuel_budget {
        cfg.fuel_budget = f;
    }
    if let Some(mb) = max_heap_mb {
        cfg.max_heap_bytes = mb.saturating_mul(1024 * 1024);
    }
    if let Some(ms) = now_ms {
        cfg.host_env.clock = HostClock::Fixed(ms);
        cfg.host_env.time_origin_ms = Some(ms as f64);
    }
    if let Some(tz) = tz_minutes {
        cfg.host_env.tz_offset_minutes = tz;
    }
    if let Some(s) = seed {
        cfg.host_env.rng = Some(make_seeded_rng(s));
    }
    if json_output {
        let buf_clone = log_buf.clone();
        cfg.host_env.console = Some(HostConsole::new(move |level, msg| {
            buf_clone.lock().unwrap().push(level, msg);
        }));
    }

    let boot_t0 = Instant::now();
    let mut vm = if let Some(ref snap_path) = load_snap {
        let snap_bytes = match fs::read(snap_path) {
            Ok(b) => b,
            Err(e) => emit_simple_failure(
                json_output,
                EXIT_USAGE_OR_IO,
                "io",
                format!("failed to read snapshot {snap_path}: {e}"),
            ),
        };
        #[cfg(feature = "web-core")]
        let restored = {
            #[cfg(feature = "web")]
            let needs_web_natives = web || web_core;
            #[cfg(not(feature = "web"))]
            let needs_web_natives = web_core;
            if needs_web_natives {
                Vm::from_snapshot_with_config_and_natives(
                    &snap_bytes,
                    cfg,
                    ibex_web_core::snapshot_natives(),
                )
            } else {
                restore_snapshot(&snap_bytes, cfg)
            }
        };
        #[cfg(not(feature = "web-core"))]
        let restored = restore_snapshot(&snap_bytes, cfg);
        match restored {
            Ok(v) => v,
            Err(e) => emit_simple_failure(
                json_output,
                EXIT_USAGE_OR_IO,
                "verify",
                format!("failed to restore snapshot: {e}"),
            ),
        }
    } else {
        match Vm::new(cfg) {
            Ok(v) => v,
            Err(e) => emit_simple_failure(
                json_output,
                EXIT_OOM,
                "init",
                format!("failed to initialize VM: {e}"),
            ),
        }
    };
    if stats_detail {
        vm.slow_stats.detail = true;
    }
    if let Some(s) = seed {
        vm.rng_state = if s == 0 { 0x9e37_79b9_7f4a_7c15 } else { s };
    }
    #[cfg(feature = "shared-memory")]
    if enable_shared_memory {
        let policy = ibex_shared_mem::SharedMemPolicy {
            can_block: allow_shared_blocking,
            ..Default::default()
        };
        if let Err(e) = ibex_shared_mem::install(&mut vm, policy) {
            emit_simple_failure(
                json_output,
                EXIT_THROWN,
                "init",
                format!("failed to install shared memory globals: {e}"),
            );
        }
    }
    #[cfg(feature = "web")]
    if web && load_snap.is_none() {
        if let Err(e) =
            ibex_web_core::install(&mut vm).and_then(|()| ibex_web_core::install_web_fetch(&mut vm))
        {
            emit_simple_failure(
                json_output,
                EXIT_THROWN,
                "init",
                format!("failed to install web globals: {e}"),
            );
        }
        if !no_lockdown {
            ibex_web_core::lockdown_web_core(&mut vm);
        }
    }
    #[cfg(feature = "web-core")]
    if web_core
        && load_snap.is_none()
        && {
            #[cfg(feature = "web")]
            {
                !web
            }
            #[cfg(not(feature = "web"))]
            {
                true
            }
        }
        && let Err(e) = ibex_web_core::install(&mut vm)
    {
        emit_simple_failure(
            json_output,
            EXIT_THROWN,
            "init",
            format!("failed to install web-core: {e}"),
        );
    }
    #[cfg(not(feature = "web-core"))]
    let _ = web_core;
    #[cfg(feature = "eval")]
    {
        vm.eval_compiler = Some(Box::new(|vm, src| {
            let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default())
                .map_err(|e| vm.make_syntax_error(&e.to_string()))?;
            vm.run_module(ibc).map_err(|e| match e {
                ibex_vm::VmError::Thrown(_) => vm.roots.pending_exception,
                ibex_vm::VmError::BudgetExceeded => {
                    vm.state.status = ibex_vm::abi::DISPATCH_BUDGET;
                    ibex_value::Value::UNDEFINED
                }
                ibex_vm::VmError::OutOfMemory => {
                    vm.state.status = ibex_vm::abi::DISPATCH_OOM;
                    ibex_value::Value::UNDEFINED
                }
                other => vm.make_type_error(&other.to_string()),
            })
        }));
    }

    #[cfg(feature = "inspect")]
    {
        if cpu_profile.is_some() || fuel_profile.is_some() || pgo_feedback.is_some() {
            ibex_inspect::Profiler::attach(
                &mut vm,
                ibex_inspect::ProfilerConfig {
                    record_cpu: cpu_profile.is_some(),
                    record_fuel: fuel_profile.is_some(),
                    record_calls: pgo_feedback.is_some(),
                    ..ibex_inspect::ProfilerConfig::default()
                },
            );
        }
    }

    if let Some(ms) = timeout_ms {
        vm.set_deadline(Some(Instant::now() + Duration::from_millis(ms)));
    }

    let mut last_val = ibex_value::Value::UNDEFINED;
    let mut exit_code = EXIT_OK;
    let mut error_payload: Option<CliErrorPayload> = None;

    if let Some(ref file_path) = path {
        let bytes = match read_input_bytes(file_path) {
            Ok(b) => b,
            Err(e) => emit_simple_failure(json_output, EXIT_USAGE_OR_IO, "io", e),
        };
        match vm.run_module(bytes) {
            Ok(v) => {
                if let Some(reason) = vm.promise_rejection(v) {
                    let rep = vm.inspect_thrown(reason);
                    if !json_output {
                        eprintln!("ibex3: uncaught rejection: {}", rep.format_with_stack());
                    }
                    exit_code = if rep.is_cap_denied() {
                        EXIT_CAP_DENIED
                    } else {
                        EXIT_THROWN
                    };
                    error_payload = Some(CliErrorPayload::Thrown(rep));
                } else {
                    last_val = v;
                }
            }
            Err(e) => {
                let (code, payload, human) = classify_vm_error(&vm, &e);
                if !json_output {
                    eprintln!("ibex3: {human}");
                }
                exit_code = code;
                error_payload = Some(payload);
            }
        }
    }
    let boot_ms = boot_t0.elapsed().as_secs_f64() * 1000.0;

    if exit_code == EXIT_OK
        && let Some(ref fn_name) = call_entry
    {
        match vm.call_global(fn_name, &[]) {
            Ok(v) => last_val = v,
            Err(e) => {
                let (code, payload, human) = classify_vm_error(&vm, &e);
                if !json_output {
                    eprintln!("ibex3: {human}");
                }
                exit_code = code;
                error_payload = Some(payload);
            }
        }
    }

    // Drain any unhandled Promise rejections recorded during the turn.
    let (raw_unhandled, unhandled_overflow) = vm.take_unhandled_rejections();
    let unhandled_reports: Vec<ibex_vm::ThrownReport> = raw_unhandled
        .into_iter()
        .map(|v| vm.inspect_thrown(v))
        .collect();
    if !allow_unhandled_rejections
        && exit_code == EXIT_OK
        && (!unhandled_reports.is_empty() || unhandled_overflow > 0)
    {
        if !json_output {
            for rep in &unhandled_reports {
                eprintln!(
                    "ibex3: unhandled promise rejection: {}",
                    rep.format_with_stack()
                );
            }
            if unhandled_overflow > 0 {
                eprintln!("ibex3: ... and {unhandled_overflow} more unhandled promise rejections");
            }
        }
        exit_code = if unhandled_reports.iter().any(|r| r.is_cap_denied()) {
            EXIT_CAP_DENIED
        } else {
            EXIT_THROWN
        };
    }

    // Format result string BEFORE any major-GC snapshot export so `last_val` is never read stale!
    let preformatted_result = if exit_code == EXIT_OK && (path.is_some() || call_entry.is_some()) {
        Some(format_inspect(
            &vm,
            last_val,
            &InspectFormatOptions::console(),
        ))
    } else {
        None
    };

    #[cfg(feature = "inspect")]
    {
        let mut record_inspect_io_error = |reason: &'static str, msg: String| {
            if !json_output {
                eprintln!("ibex3: {msg}");
            }
            if exit_code == EXIT_OK {
                exit_code = EXIT_USAGE_OR_IO;
            }
            match &mut error_payload {
                None => {
                    error_payload = Some(CliErrorPayload::Simple {
                        kind: "io",
                        reason,
                        message: msg,
                    });
                }
                Some(CliErrorPayload::Simple { message, .. }) => {
                    message.push_str("; ");
                    message.push_str(&msg);
                }
                Some(_) => {}
            }
        };
        if let Some(mut prof) = ibex_inspect::Profiler::detach(&mut vm) {
            if let Some(ref cpu_path) = cpu_profile
                && let Err(e) =
                    fs::File::create(cpu_path).and_then(|mut f| prof.write_cpuprofile(&mut f))
            {
                record_inspect_io_error(
                    "cpu_profile_write_failed",
                    format!("failed to write CPU profile {cpu_path}: {e}"),
                );
            }
            if let Some(ref fuel_path) = fuel_profile
                && let Err(e) =
                    fs::File::create(fuel_path).and_then(|mut f| prof.write_folded_fuel(&mut f))
            {
                record_inspect_io_error(
                    "fuel_profile_write_failed",
                    format!("failed to write fuel profile {fuel_path}: {e}"),
                );
            }
            if let Some(ref pgo_path) = pgo_feedback
                && let Err(e) = fs::File::create(pgo_path).and_then(|mut f| {
                    vm.write_pgo_ic_feedback(&mut f)?;
                    prof.write_pgo_call_feedback(&mut f)
                })
            {
                record_inspect_io_error(
                    "pgo_feedback_write_failed",
                    format!("failed to write PGO feedback {pgo_path}: {e}"),
                );
            }
        }
        if let Some(ref snap_path) = heap_snapshot {
            match fs::File::create(snap_path) {
                Ok(mut f) => {
                    if let Err(e) = ibex_inspect::write_heap_snapshot(&mut vm, &mut f) {
                        record_inspect_io_error(
                            "heap_snapshot_write_failed",
                            format!("failed to write heap snapshot {snap_path}: {e}"),
                        );
                    }
                }
                Err(e) => {
                    record_inspect_io_error(
                        "heap_snapshot_write_failed",
                        format!("failed to create heap snapshot {snap_path}: {e}"),
                    );
                }
            }
        }
    }

    if exit_code == EXIT_OK
        && let Some(ref out_snap) = save_snap
    {
        match save_snapshot(&mut vm).and_then(|b| {
            fs::write(out_snap, b).map_err(|e| ibex_vm::VmError::Internal(e.to_string()))
        }) {
            Ok(()) => {}
            Err(e) => {
                if !json_output {
                    eprintln!("ibex3: failed to save snapshot {out_snap}: {e}");
                }
                exit_code = EXIT_USAGE_OR_IO;
                error_payload = Some(CliErrorPayload::Simple {
                    kind: "io",
                    reason: "snapshot_save_failed",
                    message: e.to_string(),
                });
            }
        }
    }

    let realm_desc = describe.then(|| vm.describe_realm());
    if json_output {
        let result_str = if exit_code == EXIT_OK {
            preformatted_result
        } else {
            None
        };
        let captured = log_buf.lock().unwrap();
        let rep = JsonReport {
            ok: exit_code == EXIT_OK,
            exit_code,
            result: result_str,
            error: error_payload,
            unhandled_rejections: unhandled_reports,
            unhandled_rejections_overflow: unhandled_overflow,
            logs: captured.entries.clone(),
            logs_truncated: captured.truncated,
            fuel_spent: vm.fuel_spent(),
            boot_ms,
            heap_charged_bytes: vm.heap.charged_bytes(),
            max_heap_bytes: vm.heap.max_heap_bytes,
            heap_stats: Some(vm.heap_stats()),
            realm: realm_desc,
        };
        println!("{}", render_json_report(&rep));
    } else {
        if let Some(ref desc) = realm_desc {
            println!("{}", render_realm_human(desc));
        }
        if exit_code == EXIT_OK && print_result {
            println!("{}", preformatted_result.as_deref().unwrap_or("undefined"));
        }
        if print_boot_ms {
            eprintln!("boot_ms={boot_ms:.3}");
        }
        if print_fuel {
            eprintln!("fuel_spent={}", vm.fuel_spent());
        }
        if print_stats {
            let gs = vm.heap_stats();
            let fmt_buckets = |b: &[u64]| -> String {
                b.iter().map(u64::to_string).collect::<Vec<_>>().join(",")
            };
            eprintln!(
                "stats: minor_gcs={} minor_gc_total_us={} minor_gc_max_us={} minor_gc_buckets={} major_gcs={} major_gc_total_us={} major_gc_max_us={} major_gc_buckets={} slow_get={} slow_put={} slow_new_obj={} slow_call={} slow_budget={} slow_get_val={} slow_put_val={} slow_construct={} slow_builtin={} slow_add={}",
                gs.minor_gc_count,
                gs.minor_gc_total_us,
                gs.minor_gc_max_us,
                fmt_buckets(&gs.minor_gc_buckets),
                gs.major_gc_count,
                gs.major_gc_total_us,
                gs.major_gc_max_us,
                fmt_buckets(&gs.major_gc_buckets),
                vm.slow_get_by_id_cnt,
                vm.slow_put_by_id_cnt,
                vm.slow_new_obj_cnt,
                vm.slow_call_cnt,
                vm.slow_budget_cnt,
                vm.slow_stats.get_by_val,
                vm.slow_stats.put_by_val,
                vm.slow_stats.construct,
                vm.slow_stats.call_builtin,
                vm.slow_stats.add
            );
            let detail = vm.format_slow_stats_detail();
            if !detail.is_empty() {
                eprint!("{detail}");
            }
        }
    }

    if exit_code != EXIT_OK {
        process::exit(exit_code);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(items: &[&str]) -> Vec<String> {
        items.iter().map(|x| (*x).to_string()).collect()
    }

    #[test]
    fn cli_fuel_omitted_keeps_default_none() {
        let action = parse_cli_args(&s(&["mod.ibc"])).unwrap();
        match action {
            CliAction::Run(opts) => {
                assert_eq!(opts.path.as_deref(), Some("mod.ibc"));
                assert_eq!(opts.fuel_budget, None);
            }
            CliAction::Help | CliAction::Version => panic!("expected Run"),
        }
    }

    #[test]
    fn cli_rejects_unknown_flags_and_extra_positionals() {
        for bad in [
            s(&["--bogus", "mod.ibc"]),
            s(&["-z", "mod.ibc"]),
            s(&["a.ibc", "b.ibc"]),
            s(&["--timeout-ms", "nope", "mod.ibc"]),
            s(&["--tz", "9999", "mod.ibc"]),
        ] {
            assert!(parse_cli_args(&bad).is_err(), "expected error for {bad:?}");
        }
    }

    #[test]
    fn cli_accepts_agent_flags_describe_and_stdin_dash() {
        let action = parse_cli_args(&s(&[
            "--json",
            "--describe",
            "--timeout-ms",
            "500",
            "--now-ms=1700000000000",
            "--seed",
            "42",
            "--tz=-480",
            "-",
        ]))
        .unwrap();
        match action {
            CliAction::Run(opts) => {
                assert!(opts.json_output);
                assert!(opts.describe);
                assert_eq!(opts.timeout_ms, Some(500));
                assert_eq!(opts.now_ms, Some(1_700_000_000_000));
                assert_eq!(opts.seed, Some(42));
                assert_eq!(opts.tz_minutes, Some(-480));
                assert_eq!(opts.path.as_deref(), Some("-"));
            }
            CliAction::Help | CliAction::Version => panic!("expected Run"),
        }
        // --describe alone (without a file) is valid!
        assert!(parse_cli_args(&s(&["--describe", "--json"])).is_ok());
    }

    #[test]
    fn cli_fuel_accepts_zero_and_valid_u64() {
        for (argv, expected) in [
            (s(&["--fuel", "0", "mod.ibc"]), 0u64),
            (s(&["--fuel", "42", "mod.ibc"]), 42u64),
            (s(&["--fuel=0", "mod.ibc"]), 0u64),
            (s(&["--fuel=18446744073709551615", "mod.ibc"]), u64::MAX),
        ] {
            let action = parse_cli_args(&argv).unwrap();
            match action {
                CliAction::Run(opts) => assert_eq!(opts.fuel_budget, Some(expected)),
                CliAction::Help | CliAction::Version => panic!("expected Run"),
            }
        }
    }

    #[test]
    fn cli_fuel_rejects_invalid_or_missing_values() {
        let bad_cases = [
            s(&["--fuel", "not-a-number", "mod.ibc"]),
            s(&["--fuel", "-1", "mod.ibc"]),
            s(&["--fuel", "99999999999999999999999999", "mod.ibc"]),
            s(&["--fuel", "", "mod.ibc"]),
            s(&["--fuel=abc", "mod.ibc"]),
            s(&["--fuel=", "mod.ibc"]),
            s(&["mod.ibc", "--fuel"]),
        ];
        for argv in bad_cases {
            let err = parse_cli_args(&argv).expect_err(&format!("expected error for {argv:?}"));
            assert!(
                err.contains("--fuel"),
                "error should mention --fuel, got: {err}"
            );
        }
    }

    #[cfg(feature = "inspect")]
    #[test]
    fn cli_inspect_flags_parse_correctly() {
        let action = parse_cli_args(&s(&[
            "--cpu-profile",
            "out.cpuprofile",
            "--fuel-profile=out.folded",
            "--heap-snapshot",
            "out.heapsnapshot",
            "--pgo-feedback=out.pgo",
            "mod.ibc",
        ]))
        .unwrap();
        match action {
            CliAction::Run(opts) => {
                assert_eq!(opts.cpu_profile.as_deref(), Some("out.cpuprofile"));
                assert_eq!(opts.fuel_profile.as_deref(), Some("out.folded"));
                assert_eq!(opts.heap_snapshot.as_deref(), Some("out.heapsnapshot"));
                assert_eq!(opts.pgo_feedback.as_deref(), Some("out.pgo"));
                assert_eq!(opts.path.as_deref(), Some("mod.ibc"));
            }
            CliAction::Help | CliAction::Version => panic!("expected Run"),
        }
        assert!(parse_cli_args(&s(&["mod.ibc", "--cpu-profile"])).is_err());
        assert!(parse_cli_args(&s(&["mod.ibc", "--fuel-profile"])).is_err());
        assert!(parse_cli_args(&s(&["mod.ibc", "--heap-snapshot"])).is_err());
        assert!(parse_cli_args(&s(&["mod.ibc", "--pgo-feedback"])).is_err());
        assert!(parse_cli_args(&s(&["--pgo-feedback=", "mod.ibc"])).is_err());
    }

    #[cfg(not(feature = "inspect"))]
    #[test]
    fn cli_non_inspect_build_rejects_inspect_flags() {
        for argv in [
            s(&["--cpu-profile", "a.cpuprofile", "mod.ibc"]),
            s(&["--fuel-profile=a.folded", "mod.ibc"]),
            s(&["--heap-snapshot", "a.heapsnapshot", "mod.ibc"]),
            s(&["--pgo-feedback", "a.pgo", "mod.ibc"]),
            s(&["--pgo-feedback=a.pgo", "mod.ibc"]),
        ] {
            let err = parse_cli_args(&argv).expect_err("expected error without inspect feature");
            assert!(
                err.contains("--features inspect"),
                "error should guide rebuilding with --features inspect, got: {err}"
            );
        }
    }

    #[cfg(feature = "web")]
    #[test]
    fn cli_web_flag_parses_correctly() {
        match parse_cli_args(&s(&["--web", "mod.ibc"])).unwrap() {
            CliAction::Run(opts) => {
                assert!(opts.web);
                assert_eq!(opts.path.as_deref(), Some("mod.ibc"));
            }
            CliAction::Help | CliAction::Version => panic!("expected Run"),
        }
    }

    #[cfg(not(feature = "web"))]
    #[test]
    fn cli_non_web_build_rejects_web_flag() {
        let err = parse_cli_args(&s(&["--web", "mod.ibc"])).expect_err("expected error");
        assert!(err.contains("--features web"), "got: {err}");
    }

    #[test]
    fn cli_max_heap_mb_validates_range() {
        for (argv, expected) in [
            (s(&["--max-heap-mb", "1", "mod.ibc"]), 1usize),
            (s(&["--max-heap-mb=2047", "mod.ibc"]), 2047usize),
        ] {
            match parse_cli_args(&argv).unwrap() {
                CliAction::Run(opts) => assert_eq!(opts.max_heap_mb, Some(expected)),
                CliAction::Help | CliAction::Version => panic!("expected Run"),
            }
        }
        for bad in [
            s(&["--max-heap-mb", "0", "mod.ibc"]),
            s(&["--max-heap-mb=0", "mod.ibc"]),
            s(&["--max-heap-mb=2048", "mod.ibc"]),
            s(&["--max-heap-mb", "999999", "mod.ibc"]),
            s(&["--max-heap-mb", "abc", "mod.ibc"]),
            s(&["mod.ibc", "--max-heap-mb"]),
        ] {
            let err = parse_cli_args(&bad).expect_err(&format!("expected error for {bad:?}"));
            assert!(err.contains("--max-heap-mb"), "got: {err}");
        }
    }
}
