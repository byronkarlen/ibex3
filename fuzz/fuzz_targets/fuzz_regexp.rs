#![no_main]

use ibex_vm::regexp::{FLAG_G, RegExpInput, compile_regexp};
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if data.len() < 3 || data.len() > 4096 {
        return;
    }
    let flags = (data[0] & 0x7f) as u32;
    let split = (data[1] as usize) % (data.len() - 2);
    let body = &data[2..];
    let (pat_bytes, inp_bytes) = body.split_at(split);
    let Ok(pattern) = std::str::from_utf8(pat_bytes) else {
        return;
    };
    let Ok(input) = std::str::from_utf8(inp_bytes) else {
        return;
    };

    let Ok(re) = compile_regexp(pattern, flags) else {
        return;
    };

    let global = (flags & FLAG_G) != 0;
    let step_budget = 25_000usize;
    if input.is_ascii() {
        let inp = RegExpInput::Latin1(input.as_bytes());
        let _ = re.exec_at_budgeted(inp, 0, step_budget);
        let _ = re.exec_all_flat_budgeted(inp, global, step_budget);
    }
    let mut u16_bytes = Vec::with_capacity(input.len() * 2);
    for cu in input.encode_utf16() {
        u16_bytes.extend_from_slice(&cu.to_le_bytes());
    }
    let inp16 = RegExpInput::Utf16(&u16_bytes);
    let _ = re.exec_at_budgeted(inp16, 0, step_budget);
    let _ = re.exec_all_flat_budgeted(inp16, global, step_budget);
});
