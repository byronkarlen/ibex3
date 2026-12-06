#![no_main]

use ibex_vm::{
    Vm, VmConfig,
    json::json_parse_bytes,
    json_stringify::json_stringify,
};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() < 2 || data.len() > 64 * 1024 {
        return;
    }
    let flags = data[0];
    let payload = &data[1..];

    let Ok(mut vm) = Vm::new(VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        fuel_budget: 50_000,
        ..VmConfig::default()
    }) else {
        return;
    };
    if (flags & 1) != 0 {
        vm.heap.gc_stress = true;
        vm.state.gc_stress = 1;
    }

    if let Ok(val) = json_parse_bytes(&mut vm, payload) {
        let saved = vm.push_root(val);
        let v = vm.root_at(saved);
        let _ = json_stringify(&mut vm, v);
        vm.pop_roots(saved);
    }
});
