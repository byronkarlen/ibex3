//! Differential verification test: compares `ibex-vm` (`dispatch.c` computed-goto C
//! interpreter + `ibex-bc` Rust verifier) directly against the compiled Lean 4
//! formally proved oracle (`formal/.lake/build/bin/ibex-isa-oracle`, LLP 0002 Target 6).
//!
//! @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 6 differential oracle

use ibex_bc::{Emitter, FuncBuild, ModuleBuilder, Opcode};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn oracle_path() -> PathBuf {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    manifest_dir
        .join("../../formal/.lake/build/bin/ibex-isa-oracle")
        .canonicalize()
        .unwrap_or_else(|_| manifest_dir.join("../../formal/.lake/build/bin/ibex-isa-oracle"))
}

fn format_vm_val(v: Value) -> String {
    if v.is_undefined() {
        "OK undef".to_string()
    } else if v.is_null() {
        "OK null".to_string()
    } else if let Some(b) = v.as_bool() {
        format!("OK bool {b}")
    } else if let Some(n) = v.as_f64() {
        if n.is_nan() {
            "OK nan".to_string()
        } else {
            format!("OK num {}", n as i64)
        }
    } else {
        "OTHER".to_string()
    }
}

fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use core::fmt::Write;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn run_in_vm(num_regs: u16, code: Vec<u8>) -> Result<String, String> {
    let mut mb = ModuleBuilder::new();
    let name = mb.intern_string("main");
    let fid = mb.add_function(FuncBuild {
        name_str: name,
        num_regs,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers: vec![],
    });
    mb.set_entry(fid as u32);
    let bytes = mb.finish();
    let mut vm = Vm::new(VmConfig::default()).map_err(|e| e.to_string())?;
    let v = vm.run_module(bytes).map_err(|e| e.to_string())?;
    Ok(format_vm_val(v))
}

#[test]
fn differential_ibex_vm_matches_lean4_verified_oracle() {
    let oracle = oracle_path();
    assert!(
        oracle.exists(),
        "Lean 4 oracle binary missing at {} (run `cd formal && lake build`)",
        oracle.display()
    );

    let mut cases: Vec<(&str, u16, Vec<u8>, bool)> = Vec::new();

    // Case 1: Arithmetic identity ((10 + 32) * 3 - 6) = 120
    {
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 10);
        e.emit_u8_i8(Opcode::LoadI8, 1, 32);
        e.emit_u8_u8_u8(Opcode::AddN, 0, 0, 1);
        e.emit_u8_i8(Opcode::LoadI8, 2, 3);
        e.emit_u8_u8_u8(Opcode::MulN, 0, 0, 2);
        e.emit_u8_i8(Opcode::LoadI8, 3, 6);
        e.emit_u8_u8_u8(Opcode::SubN, 0, 0, 3);
        e.emit_u8(Opcode::Ret, 0);
        cases.push(("arith_120", 4, e.finish(), true));
    }

    // Case 2: Tight loop sum_{i=0}^{99} i = 4950 using IncAndJLessN
    {
        let mut e = Emitter::new();
        e.emit_u8(Opcode::LoadZero, 0);
        e.emit_u8(Opcode::LoadZero, 1);
        e.emit_u8_i32(Opcode::LoadI32, 2, 100);
        let top = e.pos();
        e.emit_u8_u8_u8(Opcode::AddN, 0, 0, 1);
        let (js, jp) = e.emit_jcond2(Opcode::IncAndJLessN, 1, 2);
        e.patch_i16(js, jp, top);
        e.emit_u8(Opcode::Ret, 0);
        cases.push(("sum_0_to_99", 4, e.finish(), true));
    }

    // Case 3: Fibonacci(20) = 6765
    {
        let mut e = Emitter::new();
        e.emit_u8(Opcode::LoadZero, 0); // a = 0
        e.emit_u8_i8(Opcode::LoadI8, 1, 1); // b = 1
        e.emit_u8(Opcode::LoadZero, 2); // i = 0
        e.emit_u8_i8(Opcode::LoadI8, 3, 20); // n = 20
        let top = e.pos();
        e.emit_u8_u8_u8(Opcode::AddN, 4, 0, 1); // t = a + b
        e.emit_u8_u8(Opcode::Mov, 0, 1); // a = b
        e.emit_u8_u8(Opcode::Mov, 1, 4); // b = t
        let (js, jp) = e.emit_jcond2(Opcode::IncAndJLessN, 2, 3);
        e.patch_i16(js, jp, top);
        e.emit_u8(Opcode::Ret, 0);
        cases.push(("fib_20", 6, e.finish(), true));
    }

    // Case 4: Bitwise ops & BitAndI8N
    {
        let mut e = Emitter::new();
        e.emit_u8_i32(Opcode::LoadI32, 0, 0x1234);
        e.emit_u8_i32(Opcode::LoadI32, 1, 0x0FF0);
        e.emit_u8_u8_u8(Opcode::BitAnd, 2, 0, 1); // 0x0230 = 560
        e.emit_u8_u8_u8(Opcode::BitXor, 2, 2, 0); // 0x1004 = 4100
        e.emit_u8_u8_i8(Opcode::BitAndI8N, 3, 2, 0x7F); // 4
        e.emit_u8_u8_u8(Opcode::AddN, 2, 2, 3); // 4104
        e.emit_u8(Opcode::Ret, 2);
        cases.push(("bitwise_mix", 5, e.finish(), true));
    }

    // Case 5: StrictEq + JFalse branch + booleans
    {
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 7);
        e.emit_u8_i8(Opcode::LoadI8, 1, 7);
        e.emit_u8_u8_u8(Opcode::StrictEq, 2, 0, 1);
        let (js, jp) = e.emit_jcond1(Opcode::JFalse, 2);
        e.emit_u8(Opcode::LoadTrue, 3);
        e.emit_u8(Opcode::Ret, 3);
        let else_pc = e.pos();
        e.patch_i16(js, jp, else_pc);
        e.emit_u8(Opcode::LoadFalse, 3);
        e.emit_u8(Opcode::Ret, 3);
        cases.push(("strict_eq_true", 4, e.finish(), true));
    }

    // Case 6: Factorial(10) = 3628800
    {
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 1); // acc = 1
        e.emit_u8_i8(Opcode::LoadI8, 1, 1); // i = 1
        e.emit_u8_i8(Opcode::LoadI8, 2, 11); // limit = 11
        let top = e.pos();
        e.emit_u8_u8_u8(Opcode::MulN, 0, 0, 1);
        let (js, jp) = e.emit_jcond2(Opcode::IncAndJLessN, 1, 2);
        e.patch_i16(js, jp, top);
        e.emit_u8(Opcode::Ret, 0);
        cases.push(("fact_10", 4, e.finish(), true));
    }

    // Case 7: Negative verifier test — out-of-bounds register MUST be rejected by BOTH!
    {
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 9, 42); // r9 >= num_regs(4)!
        e.emit_u8(Opcode::Ret, 0);
        cases.push(("invalid_oob_reg", 4, e.finish(), false));
    }

    // Case 8: Negative verifier test — fallthrough without Ret MUST be rejected by BOTH!
    {
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 42);
        cases.push(("invalid_fallthrough", 4, e.finish(), false));
    }

    // Batch all cases through the compiled Lean 4 oracle in a single subprocess call!
    let mut stdin_payload = String::new();
    for (_, num_regs, code, _) in &cases {
        stdin_payload.push_str(&format!("--verify {} {}\n", num_regs, hex_encode(code)));
    }
    let mut child = Command::new(&oracle)
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn Lean 4 ibex-isa-oracle");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(stdin_payload.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "Lean 4 oracle exited with {:?}: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let lean_lines: Vec<String> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|s| s.trim().to_string())
        .collect();
    assert_eq!(lean_lines.len(), cases.len());

    for ((name, num_regs, code, expect_valid), lean_out) in cases.into_iter().zip(lean_lines) {
        let vm_res = run_in_vm(num_regs, code);
        if expect_valid {
            let vm_out = vm_res.unwrap_or_else(|e| panic!("VM failed on valid case {name}: {e}"));
            assert_eq!(
                vm_out, lean_out,
                "DIVERGENCE on {name}: ibex-vm=`{vm_out}` vs Lean 4 oracle=`{lean_out}`"
            );
        } else {
            assert!(
                vm_res.is_err(),
                "ibex-vm accepted invalid bytecode on {name}!"
            );
            assert_eq!(
                lean_out, "ERR verify_failed",
                "Lean 4 oracle should reject invalid case {name}, got `{lean_out}`"
            );
        }
    }
}

#[test]
fn lean_and_rust_verifiers_agree_on_entire_production_opcode_inventory() {
    let oracle = oracle_path();
    assert!(
        oracle.exists(),
        "Lean 4 oracle binary missing at {} (run `cd formal && lake build`)",
        oracle.display()
    );

    // Build a single module containing one well-typed minimal function per production opcode
    // (including NewClosure1, Call0..Call3, CallProp0) plus invalid-register variants.
    // Compact call0 exact repro from issue 20261202-verifier-opcode-model-drift:
    // `function call(f) { return f(); }` -> `Call0 r1, r0; Ret r1`
    // Plus compact call1..call3, callProp0, newClosure1.
    let cases: Vec<(&'static str, u16, Vec<u8>, bool)> = vec![
        ("call0_valid", 2, vec![Opcode::Call0 as u8, 1, 0, Opcode::Ret as u8, 1], true),
        ("call0_oob", 1, vec![Opcode::Call0 as u8, 1, 0, Opcode::Ret as u8, 0], false),
        ("call1_valid", 3, vec![Opcode::Call1 as u8, 1, 0, 2, Opcode::Ret as u8, 1], true),
        ("call1_oob", 2, vec![Opcode::Call1 as u8, 1, 0, 2, Opcode::Ret as u8, 1], false),
        ("call2_valid", 4, vec![Opcode::Call2 as u8, 1, 0, 2, 3, Opcode::Ret as u8, 1], true),
        ("call2_oob", 3, vec![Opcode::Call2 as u8, 1, 0, 2, 3, Opcode::Ret as u8, 1], false),
        ("call3_valid", 5, vec![Opcode::Call3 as u8, 1, 0, 2, 3, 4, Opcode::Ret as u8, 1], true),
        ("call3_oob", 4, vec![Opcode::Call3 as u8, 1, 0, 2, 3, 4, Opcode::Ret as u8, 1], false),
        ("callprop0_valid", 2, vec![Opcode::CallProp0 as u8, 1, 0, 0, 0, 0, Opcode::Ret as u8, 1], true),
        ("callprop0_oob", 1, vec![Opcode::CallProp0 as u8, 1, 0, 0, 0, 0, Opcode::Ret as u8, 0], false),
        ("newclosure1_valid", 2, vec![Opcode::NewClosure1 as u8, 1, 0, 0, 0, Opcode::Ret as u8, 1], true),
        ("newclosure1_oob", 1, vec![Opcode::NewClosure1 as u8, 0, 0, 0, 1, Opcode::Ret as u8, 0], false),
    ];

    // Cover every single valid opcode byte in 0x00..=0xFF!
    let mut all_valid_op_cases: Vec<(u8, u16, Vec<u8>, bool)> = Vec::new();
    for b in 0u8..=255u8 {
        match Opcode::from_u8(b) {
            Some(op) => {
                let mut code = Vec::new();
                // Pre-populate typed operands for typed-heap opcodes so Rust verifier accepts too.
                match op {
                    Opcode::LoadCell => {
                        code.extend_from_slice(&[Opcode::NewCell as u8, 1, 0]);
                        code.extend_from_slice(&[b, 2, 1]);
                        code.extend_from_slice(&[Opcode::Ret as u8, 2]);
                    }
                    Opcode::StoreCell => {
                        code.extend_from_slice(&[Opcode::NewCell as u8, 1, 0]);
                        code.extend_from_slice(&[b, 1, 0]);
                        code.extend_from_slice(&[Opcode::RetUndef as u8]);
                    }
                    Opcode::PutOwnBySlot => {
                        code.extend_from_slice(&[Opcode::NewObject as u8, 1, 2]);
                        code.extend_from_slice(&[b, 1, 0, 0]);
                        code.extend_from_slice(&[Opcode::Ret as u8, 1]);
                    }
                    Opcode::SetClosureUpval => {
                        code.extend_from_slice(&[Opcode::NewClosure as u8, 1, 0, 0, 1]);
                        code.extend_from_slice(&[b, 1, 0, 0]);
                        code.extend_from_slice(&[Opcode::Ret as u8, 1]);
                    }
                    Opcode::Jmp => {
                        code.extend_from_slice(&[b, 3, 0, Opcode::RetUndef as u8]);
                    }
                    Opcode::Jmp32 => {
                        code.extend_from_slice(&[b, 5, 0, 0, 0, Opcode::RetUndef as u8]);
                    }
                    Opcode::JTrue | Opcode::JFalse => {
                        code.extend_from_slice(&[b, 0, 4, 0, Opcode::RetUndef as u8]);
                    }
                    Opcode::JLess
                    | Opcode::JLessN
                    | Opcode::JLeN
                    | Opcode::JStrictEq
                    | Opcode::JStrictNeq
                    | Opcode::IncAndJLessN => {
                        code.extend_from_slice(&[b, 0, 1, 5, 0, Opcode::RetUndef as u8]);
                    }
                    Opcode::Ret | Opcode::RetUndef | Opcode::Throw => {
                        let mut ins = vec![0u8; op.byte_len()];
                        ins[0] = b;
                        code.extend_from_slice(&ins);
                    }
                    _ => {
                        let mut ins = vec![0u8; op.byte_len()];
                        ins[0] = b;
                        // Keep all operands valid (0) and terminate with RetUndef.
                        code.extend_from_slice(&ins);
                        code.push(Opcode::RetUndef as u8);
                    }
                }
                all_valid_op_cases.push((b, 6, code, true));
            }
            None => {
                // Invalid opcode byte MUST be rejected by BOTH verifiers!
                all_valid_op_cases.push((b, 4, vec![b, Opcode::RetUndef as u8], false));
            }
        }
    }

    // Batch all `--verify-only` queries through Lean 4 oracle.
    let mut stdin_payload = String::new();
    for (_, nr, code, _) in &cases {
        stdin_payload.push_str(&format!("--verify-only {} {}\n", nr, hex_encode(code)));
    }
    for (_, nr, code, _) in &all_valid_op_cases {
        stdin_payload.push_str(&format!("--verify-only {} {}\n", nr, hex_encode(code)));
    }
    let mut child = Command::new(&oracle)
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("spawn Lean 4 ibex-isa-oracle");
    child
        .stdin
        .take()
        .unwrap()
        .write_all(stdin_payload.as_bytes())
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.status.success());
    let lean_lines: Vec<String> = String::from_utf8_lossy(&out.stdout)
        .lines()
        .map(|s| s.trim().to_string())
        .collect();
    assert_eq!(lean_lines.len(), cases.len() + all_valid_op_cases.len());

    let rust_verify = |num_regs: u16, code: Vec<u8>, num_upvalues: u16| -> bool {
        let mut mb = ModuleBuilder::new();
        let s0 = mb.intern_string("k");
        let _ = mb.add_const_f64(1.0);
        let _ = mb.add_obj_template(vec![]);
        let _ = mb.add_arr_template(vec![]);
        // fn#0: helper target with 0 upvalues (so NewClosure(..., 0, 0/1) & NewClosure1(..., 0, ...) succeed)
        let f0 = mb.add_function(FuncBuild {
            name_str: s0,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: vec![Opcode::RetUndef as u8],
            handlers: vec![],
        });
        let f1 = mb.add_function(FuncBuild {
            name_str: s0,
            num_regs,
            num_params: 0,
            num_ics: 1,
            num_upvalues,
            flags: 0,
            code,
            handlers: vec![],
        });
        mb.set_entry(f0 as u32);
        let bytes = mb.finish();
        let view = ibex_bc::verify_module_header(&bytes).unwrap();
        ibex_bc::verify_function(&view, f1 as u32).is_ok()
    };

    let num_cases = cases.len();
    for ((name, nr, code, expect), lean_out) in cases.into_iter().zip(&lean_lines[..num_cases]) {
        let rust_ok = rust_verify(nr, code, 0);
        let lean_ok = lean_out == "OK verified";
        assert_eq!(rust_ok, expect, "Rust verifier mismatch on {name}");
        assert_eq!(lean_ok, expect, "Lean verifier mismatch on {name} (got `{lean_out}`)");
    }
    for ((b, nr, code, expect), lean_out) in all_valid_op_cases
        .into_iter()
        .zip(&lean_lines[num_cases..])
    {
        let num_uv = if b == Opcode::GetUpval as u8 { 1 } else { 0 };
        let rust_ok = rust_verify(nr, code, num_uv);
        let lean_ok = lean_out == "OK verified";
        assert_eq!(
            rust_ok, expect,
            "Rust verifier mismatch on opcode byte 0x{b:02x}"
        );
        assert_eq!(
            lean_ok, expect,
            "Lean verifier mismatch on opcode byte 0x{b:02x} (got `{lean_out}`)"
        );
    }
}
