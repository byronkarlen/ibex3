//! Static library runtime (`libibex_standalone_aot_rt.a`) linked into standalone native C11 AOT
//! CLI binaries produced by `ibex-build --aot` (`LLP 0019` Phase 2).
//!
//! Anchors `ibex_standalone_aot_main` and all `ibex_slow_*` / `ibex_aot_dispatch_interpreted`
//! symbols so LTO preserves every C-ABI entry point required by generated AOT C11 modules.

use ibex_standalone::cli_host::{
    CliHostHandle, install_cli_host, proc_ops::restore_tty_on_exit,
};
use ibex_standalone::trailer::{FLAG_NO_LOCKDOWN, FLAG_WEB_FETCH};
use ibex_vm::abi::IbexAotFn;
use ibex_vm::{Vm, VmConfig, VmError, slow};
use std::env;

unsafe extern "C" {
    fn ibex_rt_instanceof_fast();
}

#[repr(transparent)]
struct Anchor(*const ());
unsafe impl Sync for Anchor {}

#[used]
#[allow(dead_code)]
static STANDALONE_AOT_EXPORT_ANCHORS: &[Anchor] = &[
    Anchor(ibex_standalone_aot_main as *const ()),
    Anchor(slow::ibex_slow_write_barrier as *const ()),
    Anchor(slow::ibex_slow_budget as *const ()),
    Anchor(slow::ibex_slow_load_str as *const ()),
    Anchor(slow::ibex_slow_add as *const ()),
    Anchor(slow::ibex_slow_num_binop as *const ()),
    Anchor(slow::ibex_slow_num_unop as *const ()),
    Anchor(slow::ibex_slow_to_number as *const ()),
    Anchor(slow::ibex_slow_to_bool as *const ()),
    Anchor(slow::ibex_slow_strict_eq as *const ()),
    Anchor(slow::ibex_slow_abstract_eq as *const ()),
    Anchor(slow::ibex_slow_lt as *const ()),
    Anchor(slow::ibex_slow_le as *const ()),
    Anchor(slow::ibex_slow_typeof as *const ()),
    Anchor(slow::ibex_slow_instanceof as *const ()),
    Anchor(slow::ibex_slow_in as *const ()),
    Anchor(slow::ibex_slow_new_object as *const ()),
    Anchor(slow::ibex_slow_new_object_proto as *const ()),
    Anchor(slow::ibex_slow_new_object_buf as *const ()),
    Anchor(slow::ibex_slow_new_array as *const ()),
    Anchor(slow::ibex_slow_new_array_buf as *const ()),
    Anchor(slow::ibex_slow_array_push as *const ()),
    Anchor(slow::ibex_slow_get_length as *const ()),
    Anchor(slow::ibex_slow_get_by_id as *const ()),
    Anchor(slow::ibex_slow_put_by_id as *const ()),
    Anchor(slow::ibex_slow_put_own_slot as *const ()),
    Anchor(slow::ibex_slow_get_by_val as *const ()),
    Anchor(slow::ibex_slow_put_by_val as *const ()),
    Anchor(slow::ibex_slow_delete_by_id as *const ()),
    Anchor(slow::ibex_slow_delete_by_val as *const ()),
    Anchor(slow::ibex_slow_new_closure as *const ()),
    Anchor(slow::ibex_slow_new_closure1 as *const ()),
    Anchor(slow::ibex_slow_get_prop_for_call as *const ()),
    Anchor(slow::ibex_slow_new_cell as *const ()),
    Anchor(slow::ibex_slow_store_cell as *const ()),
    Anchor(slow::ibex_slow_box_double as *const ()),
    Anchor(slow::ibex_slow_verify_fn as *const ()),
    Anchor(slow::ibex_slow_call_native as *const ()),
    Anchor(slow::ibex_slow_construct as *const ()),
    Anchor(slow::ibex_slow_call_builtin as *const ()),
    Anchor(slow::ibex_slow_throw as *const ()),
    Anchor(slow::ibex_slow_find_handler_in_frame as *const ()),
    Anchor(slow::ibex_slow_stack_overflow as *const ()),
    Anchor(slow::ibex_aot_dispatch_interpreted as *const ()),
    Anchor(ibex_rt_instanceof_fast as *const ()),
];

fn report_error(vm: &Vm, err: &VmError) {
    match err {
        VmError::Thrown(_) => {
            let report = vm.inspect_pending_exception();
            eprintln!("{}", report.format_with_stack());
        }
        other => eprintln!("ibex-aot-cli: {other}"),
    }
}

/// Standalone CLI C-ABI entry point invoked by `ibex-build --aot` generated `main()`.
#[unsafe(no_mangle)]
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_standalone_aot_main(
    ibc_ptr: *const u8,
    ibc_len: usize,
    expected_hash: u64,
    abi_version: u32,
    fns_ptr: *const Option<IbexAotFn>,
    num_fns: usize,
    flags: u32,
) -> i32 {
    if ibc_ptr.is_null() || ibc_len == 0 {
        eprintln!("ibex-aot-cli: empty embedded .ibc module");
        return 1;
    }
    let ibc_bytes = unsafe { core::slice::from_raw_parts(ibc_ptr, ibc_len) }.to_vec();
    let fns: &[Option<IbexAotFn>] = if fns_ptr.is_null() || num_fns == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(fns_ptr, num_fns) }
    };

    let raw_args: Vec<String> = env::args().collect();
    let exe_abs = env::current_exe()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|_| raw_args.first().cloned().unwrap_or_default());
    let exe_argv0 = raw_args.first().cloned().unwrap_or_else(|| exe_abs.clone());
    let mut argv = Vec::with_capacity(raw_args.len() + 1);
    argv.push(exe_argv0);
    argv.push(exe_abs);
    argv.extend(raw_args.into_iter().skip(1));

    let no_lockdown = (flags & FLAG_NO_LOCKDOWN) != 0;
    let web_fetch = (flags & FLAG_WEB_FETCH) != 0;

    let cfg = VmConfig {
        lockdown: false,
        ..VmConfig::default()
    };
    let mut vm = match Vm::new(cfg) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ibex-aot-cli: failed to initialize VM: {e}");
            return 1;
        }
    };

    let handle = match install_cli_host(&mut vm, argv, web_fetch, !no_lockdown) {
        Ok(h) => h,
        Err(e) => {
            eprintln!("ibex-aot-cli: failed to initialize CLI host: {e}");
            return 1;
        }
    };

    match vm.run_aot_module(ibc_bytes, expected_hash, abi_version, fns) {
        Ok(v) => {
            if let Some(reason) = vm.promise_rejection(v) {
                let rep = vm.inspect_thrown(reason);
                eprintln!("Uncaught (in promise): {}", rep.format_with_stack());
                restore_tty_on_exit();
                return 1;
            }
        }
        Err(e) => {
            if let Some(code) = CliHostHandle::explicit_exit_code() {
                restore_tty_on_exit();
                return code;
            }
            report_error(&vm, &e);
            restore_tty_on_exit();
            return 1;
        }
    }

    if let Err(e) = handle.run_until_idle(&mut vm) {
        if let Some(code) = CliHostHandle::explicit_exit_code() {
            restore_tty_on_exit();
            return code;
        }
        report_error(&vm, &e);
        restore_tty_on_exit();
        return 1;
    }

    let (unhandled, _) = vm.take_unhandled_rejections();
    if !unhandled.is_empty() {
        for rej in unhandled {
            let rep = vm.inspect_thrown(rej);
            eprintln!("UnhandledPromiseRejection: {}", rep.format_with_stack());
        }
        restore_tty_on_exit();
        return 1;
    }

    let code = handle.exit_code(&mut vm);
    restore_tty_on_exit();
    code
}
