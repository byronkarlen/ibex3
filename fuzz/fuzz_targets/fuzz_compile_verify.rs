#![no_main]

use ibex_bc::{verify_function, verify_module_header};
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() < 2 || data.len() > 16 * 1024 {
        return;
    }
    let flags = data[0];
    let Ok(src) = std::str::from_utf8(&data[1..]) else {
        return;
    };

    let opts = CompileOptions {
        is_typescript: (flags & 1) != 0,
        ..CompileOptions::default()
    };

    // Compiler must never panic on arbitrary UTF-8 JS/TS input.
    let Ok(ibc) = compile_source(src, &opts) else {
        return;
    };

    // Invariant: EVERY .ibc emitted by ibex-compile MUST pass the bytecode verifier!
    let view = verify_module_header(&ibc).expect("compiler emitted invalid IBC header");
    for fid in 0..view.header.num_functions {
        verify_function(&view, fid).expect("compiler emitted unverified function bytecode");
    }

    // Execute emitted bytecode under tight fuel/heap limits (and optional GC stress).
    if let Ok(mut vm) = Vm::new(VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        fuel_budget: 20_000,
        ..VmConfig::default()
    }) {
        if (flags & 2) != 0 {
            vm.heap.gc_stress = true;
            vm.state.gc_stress = 1;
        }
        let _ = vm.run_module(ibc);
    }
});
