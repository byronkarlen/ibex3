#![no_main]

use ibex_vm::{VmConfig, restore_snapshot, save_snapshot};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 2 * 1024 * 1024 {
        return;
    }
    let cfg = VmConfig {
        max_heap_bytes: 8 * 1024 * 1024,
        fuel_budget: 25_000,
        ..VmConfig::default()
    };
    if let Ok(mut vm) = restore_snapshot(data, cfg) {
        let _ = save_snapshot(&mut vm);
    }
});
