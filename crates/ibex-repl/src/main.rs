//! `ibex3-repl` — optional interactive JS/TS REPL for testing and debugging `ibex3`.

use std::env;
use std::path::{Path, PathBuf};
use std::process;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::OnceLock;

use ibex_repl::complete::complete;
use ibex_repl::line_editor::{LineEditor, ReadLineResult, stdin_is_tty};
use ibex_repl::runtime::{EvalOutcome, Repl, ReplConfig};
use ibex_repl::transform::SyntaxMode;

static CTRL_C_FLAG: OnceLock<std::sync::Arc<AtomicBool>> = OnceLock::new();
static CTRL_C_INTERRUPT: OnceLock<ibex_vm::InterruptHandle> = OnceLock::new();

#[cfg(unix)]
extern "C" fn handle_sigint(_sig: libc::c_int) {
    if let Some(flag) = CTRL_C_FLAG.get() {
        flag.store(true, Ordering::SeqCst);
    }
    if let Some(handle) = CTRL_C_INTERRUPT.get() {
        handle.request_abort();
    }
}

#[cfg(unix)]
fn install_sigint_handler(flag: std::sync::Arc<AtomicBool>, handle: ibex_vm::InterruptHandle) {
    let _ = CTRL_C_FLAG.set(flag);
    let _ = CTRL_C_INTERRUPT.set(handle);
    unsafe {
        libc::signal(libc::SIGINT, handle_sigint as *const () as libc::sighandler_t);
    }
}

fn usage() -> &'static str {
    "Usage: ibex3-repl [options] [<file.ts|file.js>]\n\
     \n\
     Options:\n\
       --ts                     Start in TypeScript mode (default)\n\
       --js                     Start in JavaScript mode\n\
       --tsx                    Start in TSX mode\n\
       -e, --eval <code>        Evaluate code and print result (then exit unless -i)\n\
       -i, --interactive        Stay in interactive REPL after -e or <file>\n\
       --load-snapshot <file>   Boot REPL on top of a saved .ibs heap snapshot\n\
       --fuel <n>               Per-evaluation deterministic fuel budget (0 = unlimited)\n\
       --max-heap-mb <n>        Heap cap in MiB (1..=2047)\n\
       --no-lockdown            Disable intrinsic lockdown\n\
       --history <file>         Custom history file path (default: ~/.ibex3_history)\n\
       --no-history             Disable persistent history file\n\
       --no-color               Disable ANSI colors\n\
       -h, --help               Show this help"
}

fn repl_help() -> &'static str {
    "REPL commands:\n\
       .help                    Show this help message\n\
       .mode [ts|js|tsx]        Show or switch syntax mode (default: ts)\n\
       .load <file>             Evaluate a .ts/.js file into the current session\n\
       .save <file>             Save session inputs to a file\n\
       .imports                 List cached imported modules\n\
       .reload [specifier]      Invalidate cached module(s) so next import reloads from disk\n\
       .bytecode <expr>         Compile snippet and print .ibc bytecode summary\n\
       .fuel [n|off]            Show fuel spent or set per-evaluation fuel budget\n\
       .stats                   Show heap & GC statistics\n\
       .heap                    Show detailed heap memory & GC pause breakdown\n\
       .profile <expr>          Evaluate expression and report wall time, fuel, and GC delta\n\
       .snapshot <out.ibs>      Save live REPL heap to a relocatable .ibs snapshot\n\
       .clear / .reset          Reset VM, bindings, and module cache\n\
       .exit / .quit            Exit the REPL (or press Ctrl-D)\n\
     \n\
     Shortcuts & features:\n\
       Tab                      Autocomplete globals, properties (obj.prop), paths, and .commands\n\
       Up / Down, Ctrl-R        Browse & reverse-search persistent line history\n\
       Alt-Enter                Insert a newline without submitting\n\
       Ctrl-C                   Cancel current line / interrupt pending await\n\
       _ / _error               Last evaluated value / last thrown error\n\
       Top-level await & ESM    `await expr`, `import { x } from \"./mod.ts\"`, `await import(...)`"
}

struct CliArgs {
    mode: SyntaxMode,
    eval_code: Option<String>,
    preload_file: Option<PathBuf>,
    force_interactive: bool,
    load_snapshot: Option<PathBuf>,
    fuel_budget: u64,
    max_heap_mb: Option<usize>,
    no_lockdown: bool,
    history_path: Option<PathBuf>,
    no_history: bool,
    no_color: bool,
    show_help: bool,
}

impl Default for CliArgs {
    fn default() -> Self {
        Self {
            mode: SyntaxMode::TypeScript,
            eval_code: None,
            preload_file: None,
            force_interactive: false,
            load_snapshot: None,
            fuel_budget: 0,
            max_heap_mb: None,
            no_lockdown: false,
            history_path: None,
            no_history: false,
            no_color: false,
            show_help: false,
        }
    }
}

fn parse_args(args: &[String]) -> Result<CliArgs, String> {
    let mut out = CliArgs::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => {
                out.show_help = true;
                return Ok(out);
            }
            "--ts" => out.mode = SyntaxMode::TypeScript,
            "--js" => out.mode = SyntaxMode::JavaScript,
            "--tsx" => out.mode = SyntaxMode::Tsx,
            "-i" | "--interactive" => out.force_interactive = true,
            "--no-lockdown" => out.no_lockdown = true,
            "--no-history" => out.no_history = true,
            "--no-color" => out.no_color = true,
            "-e" | "--eval" => {
                i += 1;
                let code = args
                    .get(i)
                    .ok_or_else(|| "--eval requires a code string".to_string())?;
                out.eval_code = Some(code.clone());
            }
            "--load-snapshot" | "--snapshot" => {
                i += 1;
                let p = args
                    .get(i)
                    .ok_or_else(|| "--load-snapshot requires a file path".to_string())?;
                out.load_snapshot = Some(PathBuf::from(p));
            }
            "--fuel" => {
                i += 1;
                let raw = args
                    .get(i)
                    .ok_or_else(|| "--fuel requires an integer".to_string())?;
                out.fuel_budget = raw
                    .parse::<u64>()
                    .map_err(|e| format!("invalid --fuel {raw:?}: {e}"))?;
            }
            "--max-heap-mb" => {
                i += 1;
                let raw = args
                    .get(i)
                    .ok_or_else(|| "--max-heap-mb requires an integer".to_string())?;
                let mb = raw
                    .parse::<usize>()
                    .map_err(|e| format!("invalid --max-heap-mb {raw:?}: {e}"))?;
                if !(1..=2047).contains(&mb) {
                    return Err("--max-heap-mb must be in 1..=2047".to_string());
                }
                out.max_heap_mb = Some(mb);
            }
            "--history" => {
                i += 1;
                let p = args
                    .get(i)
                    .ok_or_else(|| "--history requires a file path".to_string())?;
                out.history_path = Some(PathBuf::from(p));
            }
            other if other.starts_with('-') => {
                return Err(format!("unknown option: {other}"));
            }
            other => {
                if out.preload_file.is_none() {
                    out.preload_file = Some(PathBuf::from(other));
                } else {
                    return Err(format!("unexpected extra argument: {other}"));
                }
            }
        }
        i += 1;
    }
    Ok(out)
}

fn default_history_path() -> Option<PathBuf> {
    env::var_os("HOME").map(|h| PathBuf::from(h).join(".ibex3_history"))
}

fn print_eval_outcome(outcome: EvalOutcome, always_print_undef: bool) -> bool {
    match outcome {
        EvalOutcome::Empty => true,
        EvalOutcome::Value {
            formatted,
            is_undefined,
        } => {
            if always_print_undef || !is_undefined {
                println!("{formatted}");
            }
            true
        }
        EvalOutcome::PendingPromise => {
            println!("Promise {{ <pending> }}");
            true
        }
        EvalOutcome::Error(msg) => {
            eprintln!("{msg}");
            false
        }
    }
}

fn compute_continuation_indent(buf: &str) -> String {
    let last_line = buf.rsplit('\n').next().unwrap_or("");
    let base_spaces = last_line.bytes().take_while(|&b| b == b' ').count();
    let trimmed = last_line.trim_end();
    let extra = if trimmed.ends_with('{') || trimmed.ends_with('(') || trimmed.ends_with('[') {
        2
    } else {
        0
    };
    " ".repeat((base_spaces + extra).min(32))
}

fn handle_dot_command(
    line: &str,
    repl: &mut Repl,
    editor: &mut LineEditor,
    session_inputs: &[String],
) -> Option<bool> {
    let trimmed = line.trim();
    if !trimmed.starts_with('.') {
        return None;
    }
    let mut parts = trimmed.splitn(2, char::is_whitespace);
    let cmd = parts.next().unwrap_or("");
    let arg = parts.next().map(str::trim).unwrap_or("");

    match cmd {
        ".exit" | ".quit" => return Some(false),
        ".help" => println!("{}", repl_help()),
        ".clear" | ".reset" => match repl.reset() {
            Ok(()) => println!("Session reset."),
            Err(e) => eprintln!("reset failed: {e}"),
        },
        ".mode" => {
            if arg.is_empty() {
                println!("Current mode: {}", repl.config.mode.as_str());
            } else {
                match arg {
                    "ts" | "typescript" => {
                        repl.config.mode = SyntaxMode::TypeScript;
                        println!("Switched to TypeScript mode.");
                    }
                    "js" | "javascript" => {
                        repl.config.mode = SyntaxMode::JavaScript;
                        println!("Switched to JavaScript mode.");
                    }
                    "tsx" => {
                        repl.config.mode = SyntaxMode::Tsx;
                        println!("Switched to TSX mode.");
                    }
                    other => eprintln!("unknown mode '{other}' (expected ts, js, or tsx)"),
                }
            }
        }
        ".load" => {
            if arg.is_empty() {
                eprintln!("Usage: .load <file>");
            } else {
                let outcome = repl.load_file(Path::new(arg));
                print_eval_outcome(outcome, false);
            }
        }
        ".save" => {
            if arg.is_empty() {
                eprintln!("Usage: .save <file>");
            } else {
                match editor.save_session(Path::new(arg), session_inputs) {
                    Ok(()) => println!("Saved {} entries to {arg}", session_inputs.len()),
                    Err(e) => eprintln!("failed to save '{arg}': {e}"),
                }
            }
        }
        ".imports" => {
            let mods = repl.cached_modules();
            if mods.is_empty() {
                println!("(no cached modules)");
            } else {
                for m in mods {
                    println!("  {}", m.display());
                }
            }
        }
        ".reload" => {
            let target = if arg.is_empty() { None } else { Some(arg) };
            match repl.clear_module_cache(target) {
                Ok(n) => println!("Invalidated {n} cached module(s)."),
                Err(e) => eprintln!("reload failed: {e}"),
            }
        }
        ".fuel" => {
            if arg.is_empty() {
                println!(
                    "fuel_spent={} budget={}",
                    repl.vm.fuel_spent(),
                    if repl.config.fuel_budget == 0 {
                        "unlimited".to_string()
                    } else {
                        repl.config.fuel_budget.to_string()
                    }
                );
            } else if arg == "off" || arg == "0" {
                repl.set_fuel_budget(0);
                println!("Fuel budget disabled (unlimited).");
            } else if let Ok(n) = arg.parse::<u64>() {
                repl.set_fuel_budget(n);
                println!("Per-evaluation fuel budget set to {n}.");
            } else {
                eprintln!("Usage: .fuel [number|off]");
            }
        }
        ".stats" => {
            let gs = repl.vm.heap_stats();
            println!(
                "minor_gcs={} minor_gc_total_us={} major_gcs={} major_gc_total_us={} fuel_spent={}",
                gs.minor_gc_count,
                gs.minor_gc_total_us,
                gs.major_gc_count,
                gs.major_gc_total_us,
                repl.vm.fuel_spent(),
            );
        }
        ".heap" => {
            let gs = repl.vm.heap_stats();
            println!(
                "heap: charged={} / {} bytes ({:.1}%), minor_gcs={} (max={}us, total={}us), major_gcs={} (max={}us, total={}us)",
                repl.vm.heap.charged_bytes(),
                repl.vm.heap.max_heap_bytes,
                (repl.vm.heap.charged_bytes() as f64 / repl.vm.heap.max_heap_bytes.max(1) as f64)
                    * 100.0,
                gs.minor_gc_count,
                gs.minor_gc_max_us,
                gs.minor_gc_total_us,
                gs.major_gc_count,
                gs.major_gc_max_us,
                gs.major_gc_total_us,
            );
        }
        ".profile" => {
            if arg.is_empty() {
                eprintln!("Usage: .profile <expression>");
            } else {
                let fuel0 = repl.vm.fuel_spent();
                let gs0 = repl.vm.heap_stats();
                let mem0 = repl.vm.heap.charged_bytes();
                let t0 = std::time::Instant::now();
                let outcome = repl.eval(arg);
                let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
                let fuel_delta = repl.vm.fuel_spent().saturating_sub(fuel0);
                let gs1 = repl.vm.heap_stats();
                let mem1 = repl.vm.heap.charged_bytes();
                print_eval_outcome(outcome, true);
                println!(
                    "profile: elapsed={elapsed_ms:.3}ms fuel={fuel_delta} heap_delta={:+}B minor_gcs={} major_gcs={}",
                    mem1 as isize - mem0 as isize,
                    gs1.minor_gc_count.saturating_sub(gs0.minor_gc_count),
                    gs1.major_gc_count.saturating_sub(gs0.major_gc_count),
                );
            }
        }
        ".snapshot" => {
            if arg.is_empty() {
                eprintln!("Usage: .snapshot <out.ibs>");
            } else {
                match repl.save_snapshot_to(Path::new(arg)) {
                    Ok(n) => println!("Saved snapshot ({n} bytes) to {arg}"),
                    Err(e) => eprintln!("{e}"),
                }
            }
        }
        ".bytecode" => {
            if arg.is_empty() {
                eprintln!("Usage: .bytecode <expression>");
            } else {
                match repl.inspect_bytecode(arg) {
                    Ok(summary) => print!("{summary}"),
                    Err(e) => eprintln!("{e}"),
                }
            }
        }
        other => {
            eprintln!("Unknown command '{other}'. Type .help for available commands.");
        }
    }
    Some(true)
}

fn main() {
    let raw_args: Vec<String> = env::args().skip(1).collect();
    let cli = match parse_args(&raw_args) {
        Ok(c) => c,
        Err(msg) => {
            eprintln!("ibex3-repl: {msg}");
            eprintln!("{}", usage());
            process::exit(2);
        }
    };
    if cli.show_help {
        println!("{}", usage());
        return;
    }

    let is_tty = stdin_is_tty();
    let color = !cli.no_color && is_tty && env::var_os("NO_COLOR").is_none();

    let mut cfg = ReplConfig {
        mode: cli.mode,
        lockdown: !cli.no_lockdown,
        fuel_budget: cli.fuel_budget,
        load_snapshot: cli.load_snapshot,
        color,
        ..ReplConfig::default()
    };
    if let Some(mb) = cli.max_heap_mb {
        cfg.max_heap_bytes = mb.saturating_mul(1024 * 1024);
    }

    let mut repl = match Repl::new(cfg) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("ibex3-repl: {e}");
            process::exit(1);
        }
    };

    #[cfg(unix)]
    install_sigint_handler(repl.interrupt_flag(), repl.interrupt_handle());

    // Non-interactive `-e` or `<file>` execution (unless `-i` is also given).
    let mut ran_oneshot = false;
    if let Some(ref file) = cli.preload_file {
        ran_oneshot = true;
        let ok = print_eval_outcome(repl.load_file(file), false);
        if !ok && !cli.force_interactive {
            process::exit(1);
        }
    }
    if let Some(ref code) = cli.eval_code {
        ran_oneshot = true;
        let ok = print_eval_outcome(repl.eval(code), true);
        if !ok && !cli.force_interactive {
            process::exit(1);
        }
    }
    if ran_oneshot && !cli.force_interactive {
        return;
    }

    let history_path = if cli.no_history {
        None
    } else {
        cli.history_path.or_else(default_history_path)
    };
    let mut editor = LineEditor::new(history_path, color);

    if editor.is_tty() {
        let mode_str = repl.config.mode.as_str().to_uppercase();
        if color {
            println!(
                "\x1b[1mibex3 REPL\x1b[0m \x1b[90m(v{} · {} · top-level await & ESM imports)\x1b[0m",
                env!("CARGO_PKG_VERSION"),
                mode_str
            );
            println!("\x1b[90mType .help for commands, Ctrl-D or .exit to quit.\x1b[0m");
        } else {
            println!(
                "ibex3 REPL (v{} - {} - top-level await & ESM imports)",
                env!("CARGO_PKG_VERSION"),
                mode_str
            );
            println!("Type .help for commands, Ctrl-D or .exit to quit.");
        }
    }

    let mut buffer = String::new();
    let mut session_inputs: Vec<String> = Vec::new();

    loop {
        let prompt = if buffer.is_empty() {
            if color {
                format!("\x1b[32mibex3[{}]\x1b[0m> ", repl.config.mode.as_str())
            } else {
                format!("ibex3[{}]> ", repl.config.mode.as_str())
            }
        } else if color {
            "\x1b[90m... \x1b[0m".to_string()
        } else {
            "... ".to_string()
        };

        let indent = if buffer.is_empty() || !editor.is_tty() {
            String::new()
        } else {
            compute_continuation_indent(&buffer)
        };

        let read_res = match editor.read_line(&prompt, &indent, |line, cursor| {
            complete(&repl, line, cursor)
        }) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("ibex3-repl: input error: {e}");
                break;
            }
        };

        match read_res {
            ReadLineResult::Eof => {
                if !buffer.is_empty() {
                    let pending = std::mem::take(&mut buffer);
                    print_eval_outcome(repl.eval(&pending), true);
                }
                break;
            }
            ReadLineResult::Interrupted => {
                if !buffer.is_empty() {
                    buffer.clear();
                }
                continue;
            }
            ReadLineResult::ContinueLine(line) => {
                if !buffer.is_empty() {
                    buffer.push('\n');
                }
                buffer.push_str(&line);
                continue;
            }
            ReadLineResult::Line(line) => {
                if buffer.is_empty() {
                    if let Some(keep_running) =
                        handle_dot_command(&line, &mut repl, &mut editor, &session_inputs)
                    {
                        if !keep_running {
                            break;
                        }
                        continue;
                    }
                    if line.trim().is_empty() {
                        continue;
                    }
                    buffer.push_str(&line);
                } else {
                    buffer.push('\n');
                    buffer.push_str(&line);
                }

                if repl.is_incomplete(&buffer) {
                    continue;
                }

                let input = std::mem::take(&mut buffer);
                editor.history.push(&input);
                session_inputs.push(input.clone());
                let outcome = repl.eval(&input);
                print_eval_outcome(outcome, true);
            }
        }
    }
}
