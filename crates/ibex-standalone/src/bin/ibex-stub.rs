//! `ibex-stub` — tiny prebuilt standalone CLI runtime stub (`LLP 0019`).
//!
//! Zero parser or compiler linked (`0 bytes` of Oxc / `ibex-compile`).
//! Driven by the unified single-threaded `EventLoop` (real timers, live streaming `stdin`,
//! real async `child_process.spawn`, and optional `+net` `fetch()`).

use ibex_standalone::cli_host::{
    CliHostHandle, attach_restored_cli_host, install_cli_host, proc_ops::restore_tty_on_exit,
    set_embedded_vfs, snapshot_natives,
};
use ibex_standalone::trailer::{
    FLAG_NO_LOCKDOWN, FLAG_SNAPSHOT, FLAG_SQLITE, FLAG_WEB_FETCH, read_embedded_payload,
};
use ibex_vm::{Vm, VmConfig, VmError};
use std::env;
use std::fs;
use std::process;

struct TtyRestoreGuard;

impl Drop for TtyRestoreGuard {
    fn drop(&mut self) {
        restore_tty_on_exit();
    }
}

fn exit_with_restore(code: i32) -> ! {
    restore_tty_on_exit();
    process::exit(code);
}

fn finish_cli_turn(vm: &mut Vm, handle: &CliHostHandle) -> i32 {
    if let Err(e) = handle.run_until_idle(vm) {
        if let Some(code) = CliHostHandle::explicit_exit_code() {
            return code;
        }
        report_error(vm, &e);
        return 1;
    }

    let (unhandled, _) = vm.take_unhandled_rejections();
    if !unhandled.is_empty() {
        for rej in unhandled {
            let rep = vm.inspect_thrown(rej);
            eprintln!("UnhandledPromiseRejection: {}", rep.format_with_stack());
        }
        return 1;
    }

    handle.exit_code(vm)
}

fn run_ibc(ibc_bytes: Vec<u8>, argv: Vec<String>, no_lockdown: bool, web_fetch: bool) -> i32 {
    let _tty_guard = TtyRestoreGuard;
    let cfg = VmConfig {
        lockdown: false,
        ..VmConfig::default()
    };

    let mut vm = match Vm::new(cfg) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ibex-stub: failed to initialize VM: {e}");
            return 1;
        }
    };

    let handle = match install_cli_host(&mut vm, argv, web_fetch, !no_lockdown) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("ibex-stub: failed to initialize CLI host: {e}");
            return 1;
        }
    };

    match vm.run_module(ibc_bytes) {
        Ok(v) => {
            if let Some(reason) = vm.promise_rejection(v) {
                let rep = vm.inspect_thrown(reason);
                eprintln!("Uncaught (in promise): {}", rep.format_with_stack());
                return 1;
            }
        }
        Err(e) => {
            if let Some(code) = CliHostHandle::explicit_exit_code() {
                return code;
            }
            report_error(&vm, &e);
            return 1;
        }
    }

    finish_cli_turn(&mut vm, &handle)
}

fn run_snapshot(snap_bytes: &[u8], argv: Vec<String>) -> i32 {
    let _tty_guard = TtyRestoreGuard;
    let mut vm = match Vm::from_snapshot_with_natives(
        snap_bytes,
        VmConfig::default().max_heap_bytes,
        snapshot_natives(),
    ) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ibex-stub: failed to restore snapshot: {e}");
            return 1;
        }
    };

    let handle = match attach_restored_cli_host(&mut vm, argv) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("ibex-stub: failed to re-attach CLI host: {e}");
            return 1;
        }
    };

    match vm.call_global("__ibex_entry", &[]) {
        Ok(v) => {
            if let Some(reason) = vm.promise_rejection(v) {
                let rep = vm.inspect_thrown(reason);
                eprintln!("Uncaught (in promise): {}", rep.format_with_stack());
                return 1;
            }
        }
        Err(e) => {
            if let Some(code) = CliHostHandle::explicit_exit_code() {
                return code;
            }
            report_error(&vm, &e);
            return 1;
        }
    }

    finish_cli_turn(&mut vm, &handle)
}

fn report_error(vm: &Vm, err: &VmError) {
    match err {
        VmError::Thrown(_) => {
            let report = vm.inspect_pending_exception();
            eprintln!("{}", report.format_with_stack());
        }
        other => eprintln!("ibex-stub: {other}"),
    }
}

fn main() {
    let exe_path = match env::current_exe() {
        Ok(p) => p,
        Err(e) => {
            eprintln!("ibex-stub: cannot resolve current_exe: {e}");
            process::exit(2);
        }
    };

    let raw_args: Vec<String> = env::args().collect();

    match read_embedded_payload(&exe_path) {
        Ok(Some(embedded)) => {
            set_embedded_vfs(embedded.vfs);
            let exe_abs = exe_path.to_string_lossy().into_owned();
            let exe_argv0 = raw_args.first().cloned().unwrap_or_else(|| exe_abs.clone());
            let mut argv = Vec::with_capacity(raw_args.len() + 1);
            argv.push(exe_argv0);
            argv.push(exe_abs);
            argv.extend(raw_args.into_iter().skip(1));

            if (embedded.flags & FLAG_SQLITE) != 0 && !cfg!(feature = "sqlite") {
                eprintln!(
                    "ibex-stub: binary requires `node:sqlite` (`FLAG_SQLITE`) but this stub was built without `--features sqlite`; rebuild with `--profile sqlite`"
                );
                process::exit(3);
            }
            if (embedded.flags & FLAG_SNAPSHOT) != 0 {
                exit_with_restore(run_snapshot(&embedded.ibc_bytes, argv));
            }
            let no_lockdown = (embedded.flags & FLAG_NO_LOCKDOWN) != 0;
            let web_fetch = (embedded.flags & FLAG_WEB_FETCH) != 0;
            exit_with_restore(run_ibc(embedded.ibc_bytes, argv, no_lockdown, web_fetch));
        }
        Ok(None) => {}
        Err(e) => {
            eprintln!("ibex-stub: {e}");
            process::exit(2);
        }
    }

    let mut no_lockdown = false;
    let mut idx = 1;
    while idx < raw_args.len() {
        match raw_args[idx].as_str() {
            "--no-lockdown" => {
                no_lockdown = true;
                idx += 1;
            }
            "-h" | "--help" => {
                eprintln!("Usage: ibex-stub [--no-lockdown] <app.ibc> [app-args...]");
                process::exit(0);
            }
            _ => break,
        }
    }

    if idx >= raw_args.len() {
        eprintln!("Usage: ibex-stub [--no-lockdown] <app.ibc> [app-args...]");
        process::exit(2);
    }

    let ibc_path = &raw_args[idx];
    let ibc_bytes = match fs::read(ibc_path) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("ibex-stub: failed to read {ibc_path}: {e}");
            process::exit(2);
        }
    };

    let mut argv = Vec::new();
    argv.push(raw_args[0].clone());
    argv.push(ibc_path.clone());
    argv.extend(raw_args.into_iter().skip(idx + 1));

    exit_with_restore(run_ibc(ibc_bytes, argv, no_lockdown, true));
}
