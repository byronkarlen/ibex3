#![no_main]

use ibex_aot::{EmitOptions, emit_c_module_with_options};
use ibex_bc::{verify_function, verify_module_header};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.is_empty() || data.len() > 256 * 1024 {
        return;
    }

    // Any `.ibc` accepted by the header + per-function verifier must never panic in AOT C emission.
    let Ok(view) = verify_module_header(data) else {
        return;
    };
    for fid in 0..view.header.num_functions {
        if verify_function(&view, fid).is_err() {
            return;
        }
    }

    let opts = EmitOptions {
        emit_main: false,
        embed_abi_header: false,
        symbol_prefix: "ibex_fuzz_aot".to_owned(),
        compile_mask: None,
        ..Default::default()
    };
    let _ = emit_c_module_with_options(data, &opts);
});
