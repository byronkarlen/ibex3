#![no_main]

use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

use ibex_bc::{verify_function, verify_module_header};
use ibex_value::Value;
use ibex_vm::{
    Vm, VmConfig,
    modules_rt::{FnCapabilityResolver, RuntimeProfile},
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 256 * 1024 {
        return;
    }

    // 1. Header + per-function bytecode verification must never panic or trigger UB.
    if let Ok(view) = verify_module_header(data) {
        for fid in 0..view.header.num_functions {
            let _ = verify_function(&view, fid);
        }
    }

    // 2. Full VM load + execution under deny-all CapResolver and tight fuel/heap caps.
    let denied_invocations = Arc::new(AtomicUsize::new(0));
    let dc = Arc::clone(&denied_invocations);
    let Ok(mut vm) = Vm::new(VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        fuel_budget: 25_000,
        lockdown: true,
        ..VmConfig::default()
    }) else {
        return;
    };
    vm.set_runtime_profile(RuntimeProfile::CORE);
    vm.set_cap_resolver(Box::new(FnCapabilityResolver::new(
        |_pkg, _cap| false,
        move |_vm, _pkg, _cap| {
            dc.fetch_add(1, Ordering::SeqCst);
            Ok(Value::UNDEFINED)
        },
    )));

    let _ = vm.run_module(data.to_vec());
    assert_eq!(
        denied_invocations.load(Ordering::SeqCst),
        0,
        "fuzz .ibc bypassed deny-all capability policy!"
    );
});
