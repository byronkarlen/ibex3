//! `ibex3-agent` — hardened, modular NDJSON v1 stdio worker over [`ibex_agent::AgentSession`]
//! with optional `--web-core`, AOT `--prelude-ibc`, shared `TaskBudget`, and Linux `x86_64`
//! allowlist `--sandbox-os` (`LLP 0016.005`).

use ibex_agent::os_sandbox::{OsSandboxMode, run_sandbox_selftest};
use ibex_agent::tools::TaskBudget;
use ibex_agent::web_core::{PreludeModule, WebCoreProfile};
use ibex_agent::worker::{WorkerConfig, io::DEFAULT_MAX_FRAME_BYTES, run_worker};
use std::sync::Arc;
use std::time::Duration;

fn main() {
    if let Err(e) = real_main() {
        eprintln!("ibex3-agent error: {e}");
        std::process::exit(1);
    }
}

fn real_main() -> Result<(), String> {
    let mut cfg = WorkerConfig::default();
    let mut max_total_fuel: u64 = u64::MAX;
    let mut max_total_tool_calls: u32 = u32::MAX;
    let mut selftest = false;
    let mut explicit_prelude_dts: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();

    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0usize;
    while i < args.len() {
        let a = args[i].as_str();
        match a {
            "--help" | "-h" => {
                print_help();
                return Ok(());
            }
            "--js" => {
                cfg.sandbox_config.is_typescript = false;
            }
            "--no-freeze-global" => {
                cfg.sandbox_config.freeze_global_this = false;
            }
            "--hardened-va-cage" => {
                cfg.sandbox_config.hardened_va_cage = true;
            }
            "--no-hardened-va-cage" => {
                cfg.sandbox_config.hardened_va_cage = false;
            }
            "--selftest" => {
                selftest = true;
            }
            "--abort-on-stdin-eof" => {
                cfg.abort_on_stdin_eof = true;
            }
            "--sandbox-os" => {
                cfg.os_sandbox = OsSandboxMode::Auto;
            }
            "--sandbox-os=auto" => {
                cfg.os_sandbox = OsSandboxMode::Auto;
            }
            "--sandbox-os=strict" => {
                cfg.os_sandbox = OsSandboxMode::Strict;
            }
            "--web-core" | "--web-core=tier1" => {
                cfg.sandbox_config.web_core.tier1 = true;
            }
            "--web-core=crypto" => {
                cfg.sandbox_config.web_core.tier1 = true;
                cfg.sandbox_config.web_core.subtle_crypto = true;
            }
            "--web-core=compression" => {
                cfg.sandbox_config.web_core.tier1 = true;
                cfg.sandbox_config.web_core.compression = true;
            }
            "--web-core=all" => {
                cfg.sandbox_config.web_core = WebCoreProfile {
                    tier1: true,
                    subtle_crypto: cfg!(feature = "subtle-crypto"),
                    compression: cfg!(feature = "compression"),
                    deterministic_crypto_rng: cfg.sandbox_config.web_core.deterministic_crypto_rng,
                };
            }
            "--deterministic-crypto-rng" => {
                cfg.sandbox_config.web_core.deterministic_crypto_rng = true;
            }
            "--max-heap-mb" => {
                i += 1;
                let mb: usize = next_arg(&args, i, "--max-heap-mb")?
                    .parse()
                    .map_err(|_| "invalid --max-heap-mb")?;
                cfg.sandbox_config.max_heap_bytes = mb.max(4) * 1024 * 1024;
            }
            "--fuel-budget" | "--fuel" => {
                i += 1;
                let f = next_arg(&args, i, "--fuel-budget")?
                    .parse()
                    .map_err(|_| "invalid --fuel-budget")?;
                cfg.sandbox_config.fuel_budget = f;
                cfg.fuel_ceiling = f;
            }
            "--timeout-ms" => {
                i += 1;
                let ms: u64 = next_arg(&args, i, "--timeout-ms")?
                    .parse()
                    .map_err(|_| "invalid --timeout-ms")?;
                cfg.sandbox_config.timeout = if ms == 0 {
                    None
                } else {
                    cfg.timeout_ceiling = Duration::from_millis(ms);
                    Some(Duration::from_millis(ms))
                };
            }
            "--max-total-fuel" => {
                i += 1;
                max_total_fuel = next_arg(&args, i, "--max-total-fuel")?
                    .parse()
                    .map_err(|_| "invalid --max-total-fuel")?;
            }
            "--max-total-tool-calls" => {
                i += 1;
                max_total_tool_calls = next_arg(&args, i, "--max-total-tool-calls")?
                    .parse()
                    .map_err(|_| "invalid --max-total-tool-calls")?;
            }
            "--max-in-flight" => {
                i += 1;
                cfg.sandbox_config.max_in_flight = next_arg(&args, i, "--max-in-flight")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --max-in-flight")?
                    .max(1);
            }
            "--max-frame-bytes" => {
                i += 1;
                cfg.max_frame_bytes = next_arg(&args, i, "--max-frame-bytes")?
                    .parse::<usize>()
                    .map_err(|_| "invalid --max-frame-bytes")?
                    .clamp(1024, 32 * 1024 * 1024);
            }
            "--session-id" => {
                i += 1;
                cfg.sandbox_config.session_id = next_arg(&args, i, "--session-id")?.to_owned();
            }
            "--prelude-ibc" => {
                // Loaded BEFORE Stage 1 FD close / Stage 3 RLIMIT_NOFILE=0!
                i += 1;
                let spec = next_arg(&args, i, "--prelude-ibc")?;
                let (name, path) = spec
                    .split_once('=')
                    .ok_or("--prelude-ibc expects <name>=<path.ibc>")?;
                let bytes = std::fs::read(path)
                    .map_err(|e| format!("failed to read prelude '{path}': {e}"))?;
                // Auto-discover sibling `<stem>.d.ts` before Stage 1 FD close (`LLP 0017.003 §2.2`).
                let sibling_dts = std::path::Path::new(path).with_extension("d.ts");
                let mut pm = PreludeModule::new(name, bytes);
                if sibling_dts.exists() {
                    let dts_text = std::fs::read_to_string(&sibling_dts).map_err(|e| {
                        format!(
                            "failed to read sibling prelude .d.ts '{}': {e}",
                            sibling_dts.display()
                        )
                    })?;
                    pm.dts = Some(dts_text);
                }
                cfg.sandbox_config.prelude_ibcs.push(pm);
            }
            "--prelude-dts" => {
                // Loaded BEFORE Stage 1 FD close / Stage 3 RLIMIT_NOFILE=0!
                i += 1;
                let spec = next_arg(&args, i, "--prelude-dts")?;
                let (name, path) = spec
                    .split_once('=')
                    .ok_or("--prelude-dts expects <name>=<path.d.ts>")?;
                let dts_text = std::fs::read_to_string(path)
                    .map_err(|e| format!("failed to read prelude .d.ts '{path}': {e}"))?;
                explicit_prelude_dts.insert(name.to_owned(), dts_text);
            }
            other => {
                return Err(format!("unknown argument '{other}' (try --help)"));
            }
        }
        i += 1;
    }

    for (name, dts_text) in explicit_prelude_dts {
        let Some(pm) = cfg
            .sandbox_config
            .prelude_ibcs
            .iter_mut()
            .find(|p| p.name == name)
        else {
            return Err(format!(
                "--prelude-dts '{name}=...' specified without matching --prelude-ibc '{name}=...'"
            ));
        };
        pm.dts = Some(dts_text);
    }

    if selftest {
        let mode = if cfg.os_sandbox == OsSandboxMode::Off {
            OsSandboxMode::Auto
        } else {
            cfg.os_sandbox
        };
        let level = run_sandbox_selftest(mode)?;
        println!(
            "{{\"ok\":true,\"selftest\":true,\"sandboxOsLevel\":\"{}\"}}",
            level.as_str()
        );
        return Ok(());
    }

    cfg.task_budget = Arc::new(TaskBudget::new(max_total_fuel, max_total_tool_calls));
    if cfg.max_frame_bytes == 0 {
        cfg.max_frame_bytes = DEFAULT_MAX_FRAME_BYTES;
    }
    run_worker(cfg)
}

fn next_arg<'a>(args: &'a [String], idx: usize, flag: &str) -> Result<&'a str, String> {
    args.get(idx)
        .map(String::as_str)
        .ok_or_else(|| format!("missing value for {flag}"))
}

fn print_help() {
    println!(
        "ibex3-agent — NDJSON v1 stdio JS/TS agent sandbox worker\n\
         Flags:\n\
           --max-heap-mb <N>             Per-session VM heap ceiling in MiB (default 32)\n\
           --fuel-budget <N>             Per-turn fuel budget (default 2000000)\n\
           --timeout-ms <N>              Per-turn wall-clock timeout in ms (0 = none)\n\
           --max-total-fuel <N>          Task-wide monotonic fuel budget\n\
           --max-total-tool-calls <N>    Task-wide monotonic tool-call cap\n\
           --max-in-flight <N>           Max concurrent async tool calls (default 32)\n\
           --max-frame-bytes <N>         Max inbound NDJSON frame size (default 8388608)\n\
           --web-core[=tier1|crypto|compression|all]\n\
           --deterministic-crypto-rng    Seed Web Crypto from session RNG (test/replay only)\n\
           --prelude-ibc <name=path>     Preload AOT .ibc prelude onto globalThis.prelude.<name>\n\
           --prelude-dts <name=path>     Attach verified .d.ts declarations for AOT prelude <name>\n\
           --sandbox-os[=auto|strict]    Enable layered Linux x86_64/aarch64 seccomp-bpf allowlist\n\
           --hardened-va-cage            Force 44 GiB PROT_NONE guard VA cage (default on 64-bit Unix)\n\
           --no-hardened-va-cage         Disable 44 GiB PROT_NONE guard VA cage\n\
           --abort-on-stdin-eof          Abort active JS turn immediately on stdin EOF / broken pipe\n\
           --selftest                    Verify OS sandbox enforcement and exit\n\
           --session-id <id>             Host-supplied globally unique session ID\n\
           --js                          Disable TypeScript type stripping"
    );
}
