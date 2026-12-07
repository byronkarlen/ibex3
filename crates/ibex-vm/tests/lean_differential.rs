//! Differential verification test: compares `ibex-vm` (`dispatch.c` computed-goto C
//! interpreter + `ibex-bc` Rust verifier) directly against the compiled Lean 4
//! formally proved oracle (`formal/.lake/build/bin/ibex-isa-oracle`, LLP 0002 Target 6).
//!
//! @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — Target 6 differential oracle

use ibex_bc::spec::{OPCODE_SPECS, OpcodeSpec, OperandKind};
use ibex_bc::{Emitter, FuncBuild, ModuleBuilder, Opcode};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use std::collections::{HashMap, HashSet};
use std::fs;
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

    // Case 6b: Compact IBC v2 narrow & fused opcodes (LoadOne, LoadI16, JNullish8, JNotNullish8, JTypeOf8, IncAndJLessN8, Jmp8)
    {
        let mut c = Vec::new();
        c.extend_from_slice(&[Opcode::LoadOne as u8, 0]); // 0..2: r0 = 1
        c.extend_from_slice(&[Opcode::LoadI16 as u8, 1, 10, 0]); // 2..6: r1 = 10
        c.extend_from_slice(&[Opcode::LoadNull as u8, 2]); // 6..8: r2 = null
        c.extend_from_slice(&[Opcode::JNullish8 as u8, 2, 5]); // 8..11 -> 13
        c.extend_from_slice(&[Opcode::LoadZero as u8, 0]); // 11..13 (skipped)
        c.extend_from_slice(&[Opcode::JTypeOf8 as u8, 0, ibex_bc::spec::TYPEOF_TAG_NUMBER, 6]); // 13..17 -> 19
        c.extend_from_slice(&[Opcode::LoadZero as u8, 0]); // 17..19 (skipped)
        c.extend_from_slice(&[Opcode::JNotNullish8 as u8, 1, 5]); // 19..22 -> 24
        c.extend_from_slice(&[Opcode::LoadZero as u8, 0]); // 22..24 (skipped)
        c.extend_from_slice(&[Opcode::IncAndJLessN8 as u8, 0, 1, 0]); // 24..28: loop until r0 == 10
        c.extend_from_slice(&[Opcode::Jmp8 as u8, 4]); // 28..30 -> 32
        c.extend_from_slice(&[Opcode::LoadZero as u8, 0]); // 30..32 (skipped)
        c.extend_from_slice(&[Opcode::Ret as u8, 0]); // 32..34 -> returns 10
        cases.push(("compact_ibc_v2_ops", 4, c, true));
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
        (
            "call0_valid",
            2,
            vec![Opcode::Call0 as u8, 1, 0, Opcode::Ret as u8, 1],
            true,
        ),
        (
            "call0_oob",
            1,
            vec![Opcode::Call0 as u8, 1, 0, Opcode::Ret as u8, 0],
            false,
        ),
        (
            "call1_valid",
            3,
            vec![Opcode::Call1 as u8, 1, 0, 2, Opcode::Ret as u8, 1],
            true,
        ),
        (
            "call1_oob",
            2,
            vec![Opcode::Call1 as u8, 1, 0, 2, Opcode::Ret as u8, 1],
            false,
        ),
        (
            "call2_valid",
            4,
            vec![Opcode::Call2 as u8, 1, 0, 2, 3, Opcode::Ret as u8, 1],
            true,
        ),
        (
            "call2_oob",
            3,
            vec![Opcode::Call2 as u8, 1, 0, 2, 3, Opcode::Ret as u8, 1],
            false,
        ),
        (
            "call3_valid",
            5,
            vec![Opcode::Call3 as u8, 1, 0, 2, 3, 4, Opcode::Ret as u8, 1],
            true,
        ),
        (
            "call3_oob",
            4,
            vec![Opcode::Call3 as u8, 1, 0, 2, 3, 4, Opcode::Ret as u8, 1],
            false,
        ),
        (
            "callprop0_valid",
            2,
            vec![Opcode::CallProp0 as u8, 1, 0, 0, 0, 0, Opcode::Ret as u8, 1],
            true,
        ),
        (
            "callprop0_oob",
            1,
            vec![Opcode::CallProp0 as u8, 1, 0, 0, 0, 0, Opcode::Ret as u8, 0],
            false,
        ),
        (
            "newclosure1_valid",
            2,
            vec![Opcode::NewClosure1 as u8, 1, 0, 0, 0, Opcode::Ret as u8, 1],
            true,
        ),
        (
            "newclosure1_oob",
            1,
            vec![Opcode::NewClosure1 as u8, 0, 0, 0, 1, Opcode::Ret as u8, 0],
            false,
        ),
        ("jtypeof_isobj_neg", 1, vec![Opcode::JTypeOf as u8, 0, 0x88, 5, 0, Opcode::RetUndef as u8], true),
        ("jtypeof_bad_tag", 1, vec![Opcode::JTypeOf as u8, 0, 9, 5, 0, Opcode::RetUndef as u8], false),
        ("jtypeof8_valid", 1, vec![Opcode::JTypeOf8 as u8, 0, 0x88, 4, Opcode::RetUndef as u8], true),
        ("jtypeof8_bad_tag", 1, vec![Opcode::JTypeOf8 as u8, 0, 9, 4, Opcode::RetUndef as u8], false),
        ("throwerror_syntax", 1, vec![Opcode::ThrowError as u8, 4, 0, 0], true),
        ("throwerror_bad_kind", 1, vec![Opcode::ThrowError as u8, 5, 0, 0], false),
        ("throwerror8_valid", 1, vec![Opcode::ThrowError8 as u8, 1, 0], true),
        ("throwerror8_bad_kind", 1, vec![Opcode::ThrowError8 as u8, 5, 0], false),
        ("iterclose_valid_0", 1, vec![Opcode::IterClose as u8, 0, 0, Opcode::RetUndef as u8], true),
        ("iterclose_valid_1", 1, vec![Opcode::IterClose as u8, 0, 1, Opcode::RetUndef as u8], true),
        ("iterclose_bad_flags", 1, vec![Opcode::IterClose as u8, 0, 2, Opcode::RetUndef as u8], false),
        ("defineown_accessor", 3, vec![Opcode::DefineOwn as u8, 0, 1, 2, 0x05, Opcode::RetUndef as u8], true),
        ("defineown_nonconfig", 3, vec![Opcode::DefineOwn as u8, 0, 1, 2, 0x20, Opcode::RetUndef as u8], true),
        ("defineown_bad_kind", 3, vec![Opcode::DefineOwn as u8, 0, 1, 2, 0x03, Opcode::RetUndef as u8], false),
        ("defineown_bad_flags", 3, vec![Opcode::DefineOwn as u8, 0, 1, 2, 0x40, Opcode::RetUndef as u8], false),
        ("iternext_valid", 3, vec![Opcode::IterNext as u8, 0, 1, 2, 6, 0, Opcode::RetUndef as u8], true),
        ("iternext_oob", 2, vec![Opcode::IterNext as u8, 0, 1, 2, 6, 0, Opcode::RetUndef as u8], false),
        ("iternext8_mid_jump", 3, vec![Opcode::IterNext8 as u8, 0, 1, 2, 4, Opcode::RetUndef as u8], false),
        ("getupvals_valid", 4, vec![Opcode::GetUpvals as u8, 1, 0, 3, Opcode::RetUndef as u8], true),
        ("getupvals_zero_count", 4, vec![Opcode::GetUpvals as u8, 1, 0, 0, Opcode::RetUndef as u8], false),
        ("getupvals_reg_overflow", 3, vec![Opcode::GetUpvals as u8, 1, 0, 3, Opcode::RetUndef as u8], false),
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
                    Opcode::Jmp8 => {
                        code.extend_from_slice(&[b, 2, Opcode::RetUndef as u8]);
                    }
                    Opcode::Jmp32 => {
                        code.extend_from_slice(&[b, 5, 0, 0, 0, Opcode::RetUndef as u8]);
                    }
                    Opcode::JTrue | Opcode::JFalse | Opcode::JNullish | Opcode::JNotNullish => {
                        code.extend_from_slice(&[b, 0, 4, 0, Opcode::RetUndef as u8]);
                    }
                    Opcode::JTrue8 | Opcode::JFalse8 | Opcode::JNullish8 | Opcode::JNotNullish8 => {
                        code.extend_from_slice(&[b, 0, 3, Opcode::RetUndef as u8]);
                    }
                    Opcode::JLess
                    | Opcode::JLessN
                    | Opcode::JLeN
                    | Opcode::JStrictEq
                    | Opcode::JStrictNeq
                    | Opcode::JStrictEqI8
                    | Opcode::JStrictNeqI8
                    | Opcode::JTypeOf
                    | Opcode::IncAndJLessN => {
                        code.extend_from_slice(&[b, 0, 1, 5, 0, Opcode::RetUndef as u8]);
                    }
                    Opcode::JLess8
                    | Opcode::JLessN8
                    | Opcode::JLeN8
                    | Opcode::JStrictEq8
                    | Opcode::JStrictNeq8
                    | Opcode::JStrictEqI8_8
                    | Opcode::JStrictNeqI8_8
                    | Opcode::JTypeOf8
                    | Opcode::IncAndJLessN8 => {
                        code.extend_from_slice(&[b, 0, 1, 4, Opcode::RetUndef as u8]);
                    }
                    Opcode::IterNext => {
                        code.extend_from_slice(&[b, 0, 0, 0, 6, 0, Opcode::RetUndef as u8]);
                    }
                    Opcode::IterNext8 => {
                        code.extend_from_slice(&[b, 0, 0, 0, 5, Opcode::RetUndef as u8]);
                    }
                    Opcode::GetUpvals => {
                        code.extend_from_slice(&[b, 0, 0, 1, Opcode::RetUndef as u8]);
                    }
                    Opcode::Ret
                    | Opcode::RetUndef
                    | Opcode::Throw
                    | Opcode::ThrowError
                    | Opcode::ThrowError8 => {
                        let mut ins = vec![0u8; op.byte_len()];
                        ins[0] = b;
                        code.extend_from_slice(&ins);
                    }
                    Opcode::CallBuiltin => {
                        // Use allowlisted non-privileged BuiltinId 400 (PrivateBrandNew, argc=0).
                        let mut ins = vec![0u8; op.byte_len()];
                        ins[0] = b;
                        let [b0, b1] = 400u16.to_le_bytes();
                        ins[2] = b0;
                        ins[3] = b1;
                        code.extend_from_slice(&ins);
                        code.push(Opcode::RetUndef as u8);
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
        let num_uv = if name.starts_with("getupvals") { 4 } else { 0 };
        let rust_ok = rust_verify(nr, code, num_uv);
        let lean_ok = lean_out == "OK verified";
        assert_eq!(rust_ok, expect, "Rust verifier mismatch on {name}");
        assert_eq!(
            lean_ok, expect,
            "Lean verifier mismatch on {name} (got `{lean_out}`)"
        );
    }
    for ((b, nr, code, expect), lean_out) in
        all_valid_op_cases.into_iter().zip(&lean_lines[num_cases..])
    {
        let num_uv = if b == Opcode::GetUpval as u8 || b == Opcode::GetUpvals as u8 {
            1
        } else {
            0
        };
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

/// Static lockstep check: verifies that every `OP_LABEL(...)`, aliased `case OP_...:`
/// in portable-switch mode, and every `NEXT_AT(ip + ...)` / `NUM_BINOP` / `NUM_UNOP` /
/// `TRY_CALL_CLOSURE` instruction-length advance in `dispatch.c` and `dispatch_*.inc.c`
/// matches `ibex_bc::spec::OPCODE_SPECS`.
///
/// @ref LLP 0005.002#step-2--build-time-c-header-generation-cratesibex-vmbuildrs---out_diribex_isa_genh — dispatch length check
#[test]
fn dispatch_c_handlers_match_opcode_specs_lengths_and_labels() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let dispatch_c = fs::read_to_string(manifest_dir.join("src/dispatch.c")).unwrap();
    assert!(
        dispatch_c.contains("#include \"ibex_isa_gen.h\""),
        "dispatch.c must include generated ibex_isa_gen.h"
    );
    assert!(
        dispatch_c.contains("IBEX_DISPATCH_TABLE_INIT"),
        "dispatch.c must use generated IBEX_DISPATCH_TABLE_INIT"
    );
    // Verify macro helper lengths in dispatch.c.
    assert!(
        dispatch_c.contains("#define NUM_BINOP(") && dispatch_c.contains("NEXT_AT(ip + 4);"),
        "NUM_BINOP must advance by 4 bytes"
    );
    assert!(
        dispatch_c.contains("#define NUM_UNOP(") && dispatch_c.contains("NEXT_AT(ip + 3);"),
        "NUM_UNOP must advance by 3 bytes"
    );

    let mut combined = String::new();
    for slice in [
        "src/dispatch_arith.inc.c",
        "src/dispatch_obj.inc.c",
        "src/dispatch_call.inc.c",
    ] {
        let src = fs::read_to_string(manifest_dir.join(slice)).unwrap();
        combined.push_str(&src);
        combined.push('\n');
    }

    let by_const: HashMap<&str, &OpcodeSpec> =
        OPCODE_SPECS.iter().map(|s| (s.c_const, s)).collect();
    let mut len_by_macro: HashMap<String, u8> = HashMap::new();
    for spec in OPCODE_SPECS {
        len_by_macro.insert(format!("OP_LEN_{}", spec.c_const), spec.byte_len);
    }

    // Parse all `OP_LABEL(OP_<CONST>, <suffix>)` handlers and slice their bodies.
    let mut handler_starts: Vec<(usize, String, String)> = Vec::new();
    let mut search_from = 0;
    while let Some(pos) = combined[search_from..].find("OP_LABEL(") {
        let abs = search_from + pos;
        let rest = &combined[abs + "OP_LABEL(".len()..];
        let close = rest.find(')').expect("closing paren on OP_LABEL");
        let args: Vec<&str> = rest[..close].split(',').map(|s| s.trim()).collect();
        assert_eq!(args.len(), 2, "OP_LABEL expects 2 args, got {:?}", args);
        handler_starts.push((abs, args[0].to_string(), args[1].to_string()));
        search_from = abs + "OP_LABEL(".len() + close + 1;
    }

    let mut seen_labels: HashSet<String> = HashSet::new();
    for i in 0..handler_starts.len() {
        let (start, op_macro, label_suffix) = &handler_starts[i];
        let end = handler_starts
            .get(i + 1)
            .map(|(p, _, _)| *p)
            .unwrap_or(combined.len());
        let body = &combined[*start..end];

        let op_const = op_macro
            .strip_prefix("OP_")
            .unwrap_or_else(|| panic!("OP_LABEL first arg must start with OP_, got {op_macro}"));
        let spec = by_const
            .get(op_const)
            .unwrap_or_else(|| panic!("unknown OP_{op_const} in OP_LABEL"));
        let full_label = format!("L_{label_suffix}");
        assert_eq!(
            full_label, spec.c_label,
            "OP_LABEL label mismatch for {}",
            spec.name
        );
        seen_labels.insert(full_label);

        // Verify every `NEXT_AT(ip + ...)` in this handler matches `spec.byte_len`.
        let mut cursor = 0;
        while let Some(p) = body[cursor..].find("NEXT_AT(") {
            let arg_start = cursor + p + "NEXT_AT(".len();
            let arg_end = body[arg_start..].find(')').unwrap() + arg_start;
            let expr = body[arg_start..arg_end].trim();
            if let Some(rhs) = expr.strip_prefix("ip +") {
                let rhs = rhs.trim();
                if rhs != "rel" {
                    let actual_len = if let Some(&l) = len_by_macro.get(rhs) {
                        assert_eq!(
                            rhs,
                            format!("OP_LEN_{}", spec.c_const),
                            "handler {} used wrong length macro {rhs}",
                            spec.name
                        );
                        l
                    } else {
                        rhs.trim_end_matches('u').parse::<u8>().unwrap_or_else(|_| {
                            panic!("unparseable NEXT_AT(ip + {rhs}) in {}", spec.name)
                        })
                    };
                    assert_eq!(
                        actual_len, spec.byte_len,
                        "NEXT_AT length mismatch in handler {}: got {actual_len}, expected {}",
                        spec.name, spec.byte_len
                    );
                }
            }
            cursor = arg_end + 1;
        }

        if body.contains("NUM_BINOP(") {
            assert_eq!(
                spec.byte_len, 4,
                "NUM_BINOP handler {} must have byte_len == 4",
                spec.name
            );
        }
        if body.contains("NUM_UNOP(") {
            assert_eq!(
                spec.byte_len, 3,
                "NUM_UNOP handler {} must have byte_len == 3",
                spec.name
            );
        }
        let expected_len_macro = format!("OP_LEN_{}", spec.c_const);
        // Verify every `OP_LEN_*` identifier token in this handler body matches this opcode's macro
        // (covers `NEXT_AT(ip + OP_LEN_*)`, `TRY_CALL_CLOSURE(...)`, and `slow_ret_ip = ip + OP_LEN_*`).
        let mut tok_pos = 0usize;
        while let Some(rel) = body[tok_pos..].find("OP_LEN_") {
            let start = tok_pos + rel;
            let end = body[start..]
                .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
                .map_or(body.len(), |off| start + off);
            let token = &body[start..end];
            assert_eq!(
                token, expected_len_macro,
                "handler {} referenced mismatched length macro `{token}` (expected `{expected_len_macro}`)",
                spec.name
            );
            tok_pos = end;
        }
        if body.contains("TRY_CALL_CLOSURE(") {
            assert!(
                body.contains(&format!("ip + {expected_len_macro},"))
                    || body.contains(&format!("ip + {expected_len_macro})")),
                "TRY_CALL_CLOSURE in {} must pass exact `ip + {expected_len_macro}`",
                spec.name
            );
        }
    }

    // Verify every spec's c_label exists, and aliased opcodes have portable-switch `case OP_<NAME>:`.
    let mut primary_for_label: HashMap<&str, &OpcodeSpec> = HashMap::new();
    for spec in OPCODE_SPECS {
        assert!(
            seen_labels.contains(spec.c_label),
            "c_label `{}` for {} missing from dispatch*.inc.c",
            spec.c_label,
            spec.name
        );
        if let Some(primary) = primary_for_label.get(spec.c_label) {
            assert_eq!(
                spec.byte_len, primary.byte_len,
                "aliased opcode {} must match byte_len of {}",
                spec.name, primary.name
            );
            let switch_case = format!("case OP_{}:", spec.c_const);
            assert!(
                combined.contains(&switch_case),
                "aliased opcode {} sharing {} must have `{switch_case}` for portable switch",
                spec.name,
                spec.c_label
            );
        } else {
            primary_for_label.insert(spec.c_label, spec);
        }
    }
}

/// Generated boundary-vector differential test against the independently handwritten
/// Lean 4 verifier (`formal/IbexFormal/Verifier.lean`), closing the all-zero blind spot.
///
/// For EVERY opcode in `OPCODE_SPECS` and EVERY operand slot (register, call/builtin window,
/// jump target, const/string/atom/template/func/IC/upvalue index), tests both maximum-valid
/// and out-of-bounds (`+1`) boundary values plus instruction truncation.
///
/// @ref LLP 0005.002#step-3--generated-boundary-vectors-against-the-independent-lean-4-oracle — boundary differential vectors
#[test]
fn lean_and_rust_verifiers_agree_on_generated_boundary_vectors() {
    let oracle = oracle_path();
    assert!(
        oracle.exists(),
        "Lean 4 oracle binary missing at {} (run `cd formal && lake build`)",
        oracle.display()
    );

    const NUM_REGS: u16 = 10;
    const NUM_CONSTS: u16 = 5;
    const NUM_STRINGS: u16 = 7;
    const NUM_OBJ_TMPLS: u16 = 4;
    const NUM_ARR_TMPLS: u16 = 3;
    const NUM_HELPER_FUNCS: u16 = 5; // fn#0..fn#4 (0 upvals); fn#5 is test target (total 6 funcs)
    const NUM_ICS: u16 = 9;
    const NUM_UPVALS: u16 = 4;

    // Build a valid instruction sequence for `spec`, applying `(byte_offset, bytes)` overrides
    // to the target instruction and emitting any required typed-heap preamble when operands
    // are in bounds for `NUM_REGS`.
    let build_stream = |spec: &OpcodeSpec, overrides: &[(usize, Vec<u8>)]| -> Vec<u8> {
        let len = spec.byte_len as usize;
        let mut ins = vec![0u8; len];
        ins[0] = spec.byte;

        // Baseline valid values for non-zero requirements:
        // - NewClosure allocates 1 upval slot so SetClosureUpval/valid targets work
        // - Typed-heap source operands default to r1 (populated by preamble below)
        // - Rel16 / Rel32 default to jumping cleanly to trailing RetUndef (`rel = len`)
        if spec.op == Opcode::NewClosure {
            ins[4] = 1;
        }
        if spec.op == Opcode::GetUpvals {
            ins[3] = 1;
        }
        if spec.op == Opcode::CallBuiltin {
            let bid = 170u16.to_le_bytes();
            ins[2] = bid[0];
            ins[3] = bid[1];
        }
        for opnd in spec.operands {
            let off = opnd.byte_offset as usize;
            match opnd.kind {
                OperandKind::RegCell | OperandKind::RegClosure => {
                    ins[off] = 1;
                }
                OperandKind::Rel8 => {
                    ins[off] = (len as i8) as u8;
                }
                OperandKind::Rel16 => {
                    let rel = (len as i16).to_le_bytes();
                    ins[off] = rel[0];
                    ins[off + 1] = rel[1];
                }
                OperandKind::Rel32 => {
                    let rel = (len as i32).to_le_bytes();
                    ins[off..off + 4].copy_from_slice(&rel);
                }
                _ => {}
            }
        }
        if spec.op == Opcode::PutOwnBySlot {
            ins[1] = 1;
        }
        if spec.op == Opcode::CallBuiltin {
            // Default to allowlisted non-privileged BuiltinId 400 (PrivateBrandNew, argc=0).
            let [b0, b1] = 400u16.to_le_bytes();
            ins[2] = b0;
            ins[3] = b1;
        }
        for (off, bytes) in overrides {
            ins[*off..*off + bytes.len()].copy_from_slice(bytes);
        }

        let mut code = Vec::new();
        // Pre-populate statically typed heap registers when the target register is in-bounds
        // so Rust's Pass-4 type analysis accepts valid boundary vectors.
        match spec.op {
            Opcode::LoadCell => {
                let cell_r = ins[2];
                if (cell_r as u16) < NUM_REGS {
                    code.extend_from_slice(&[Opcode::NewCell as u8, cell_r, 0]);
                }
            }
            Opcode::StoreCell => {
                let cell_r = ins[1];
                if (cell_r as u16) < NUM_REGS {
                    let val_src = if ins[2] == cell_r { 0 } else { ins[2] };
                    let init_r = if (val_src as u16) < NUM_REGS && val_src != cell_r {
                        val_src
                    } else {
                        0
                    };
                    code.extend_from_slice(&[Opcode::NewCell as u8, cell_r, init_r]);
                }
            }
            Opcode::PutOwnBySlot => {
                let obj_r = ins[1];
                if (obj_r as u16) < NUM_REGS {
                    code.extend_from_slice(&[Opcode::NewObject as u8, obj_r, 2]);
                }
            }
            Opcode::SetClosureUpval => {
                let cl_r = ins[1];
                if (cl_r as u16) < NUM_REGS {
                    code.extend_from_slice(&[Opcode::NewClosure as u8, cl_r, 0, 0, 1]);
                }
            }
            _ => {}
        }
        code.extend_from_slice(&ins);
        if !spec.flags.terminator || matches!(spec.op, Opcode::Jmp | Opcode::Jmp8 | Opcode::Jmp32) {
            code.push(Opcode::RetUndef as u8);
        }
        code
    };

    // Rust verifier harness with distinct non-trivial table sizes.
    let rust_verify = |code: Vec<u8>| -> Result<(), String> {
        let mut mb = ModuleBuilder::new();
        let mut s_ids = Vec::new();
        for i in 0..NUM_STRINGS {
            s_ids.push(mb.intern_string(&format!("s{i}")));
        }
        for i in 0..NUM_CONSTS {
            let _ = mb.add_const_f64(i as f64 + 0.5);
        }
        for i in 0..NUM_OBJ_TMPLS {
            let _ = mb.add_obj_template(vec![(s_ids[0], ibex_bc::LiteralConst::F64(i as f64))]);
        }
        for i in 0..NUM_ARR_TMPLS {
            let _ = mb.add_arr_template(vec![ibex_bc::LiteralConst::F64(i as f64)]);
        }
        for i in 0..NUM_HELPER_FUNCS {
            let _ = mb.add_function(FuncBuild {
                name_str: s_ids[(i as usize) % s_ids.len()],
                num_regs: 1,
                num_params: 0,
                num_ics: 0,
                num_upvalues: 0,
                flags: 0,
                code: vec![Opcode::RetUndef as u8],
                handlers: vec![],
            });
        }
        let target_fn = mb.add_function(FuncBuild {
            name_str: s_ids[0],
            num_regs: NUM_REGS,
            num_params: 0,
            num_ics: NUM_ICS,
            num_upvalues: NUM_UPVALS,
            flags: 0,
            code,
            handlers: vec![],
        });
        mb.set_entry(0);
        let bytes = mb.finish();
        let view = ibex_bc::verify_module_header(&bytes).unwrap();
        ibex_bc::verify_function(&view, target_fn as u32).map_err(|e| e.kind.to_string())
    };

    struct LeanCase {
        desc: String,
        code: Vec<u8>,
        expect_rust_ok: bool,
        expect_lean_ok: bool,
        expect_rust_err_kind: Option<&'static str>,
    }

    let mut cases: Vec<LeanCase> = Vec::new();

    for spec in OPCODE_SPECS {
        let max_reg = (NUM_REGS - 1) as u8;
        let oob_reg = NUM_REGS as u8;

        for opnd in spec.operands {
            let off = opnd.byte_offset as usize;
            match opnd.kind {
                OperandKind::RegDst
                | OperandKind::RegSrc
                | OperandKind::RegInOut
                | OperandKind::RegCell
                | OperandKind::RegClosure => {
                    // For StoreCell(cell, val): ensure val != cell when testing cell=max_reg or val=max_reg
                    // (val cannot be a Cell, and cell must be a Cell!).
                    let mut max_overrides = vec![(off, vec![max_reg])];
                    if spec.op == Opcode::StoreCell && off == 2 {
                        // cell defaults to r1, val = max_reg (r9) -> distinct, valid!
                    } else if spec.op == Opcode::LoadCell && off == 1 {
                        // dst = r9, cell = r1 -> valid!
                    } else if spec.op == Opcode::PutOwnBySlot && off == 3 {
                        // obj = r1, val = r9 -> valid!
                    } else if spec.op == Opcode::SetClosureUpval && off == 3 {
                        // cl = r1, val = r9 -> valid!
                    }
                    // For NewClosure1(dst, fn_id, uv) or StoreCell(cell, val), no collision occurs because default other regs are 0/1 != 9.
                    cases.push(LeanCase {
                        desc: format!("{}.{}_reg_max", spec.name, opnd.name),
                        code: build_stream(spec, &max_overrides),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    max_overrides[0].1 = vec![oob_reg];
                    cases.push(LeanCase {
                        desc: format!("{}.{}_reg_oob", spec.name, opnd.name),
                        code: build_stream(spec, &max_overrides),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.reg"),
                    });
                }
                OperandKind::CallBase => {
                    // Window: base + 2 + argc <= NUM_REGS (10)
                    cases.push(LeanCase {
                        desc: format!("{}.window_argc0_max", spec.name),
                        code: build_stream(spec, &[(off, vec![(NUM_REGS - 2) as u8, 0])]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.window_argc0_oob", spec.name),
                        code: build_stream(spec, &[(off, vec![(NUM_REGS - 1) as u8, 0])]),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.call_window"),
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.window_argc3_max", spec.name),
                        code: build_stream(spec, &[(off, vec![(NUM_REGS - 5) as u8, 3])]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.window_argc3_oob", spec.name),
                        code: build_stream(spec, &[(off, vec![(NUM_REGS - 5) as u8, 4])]),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.call_window"),
                    });
                }
                OperandKind::BuiltinBase => {
                    // Window: base + argc <= NUM_REGS (10).
                    // Use `170` (RegExpCtor, argc <= 2) for argc=0 and `412` (CallSuper, argc >= 2)
                    // for argc=3/4 so allowlist arity matches the window test.
                    let bid_argc0 = 170u16.to_le_bytes().to_vec();
                    let bid_argc3 = 412u16.to_le_bytes().to_vec();
                    cases.push(LeanCase {
                        desc: format!("{}.window_argc0_max", spec.name),
                        code: build_stream(
                            spec,
                            &[(2, bid_argc0.clone()), (off, vec![NUM_REGS as u8, 0])],
                        ),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.window_argc0_oob", spec.name),
                        code: build_stream(
                            spec,
                            &[(2, bid_argc0), (off, vec![(NUM_REGS + 1) as u8, 0])],
                        ),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.builtin_window"),
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.window_argc3_max", spec.name),
                        code: build_stream(
                            spec,
                            &[(2, bid_argc3.clone()), (off, vec![(NUM_REGS - 3) as u8, 3])],
                        ),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.window_argc3_oob", spec.name),
                        code: build_stream(
                            spec,
                            &[(2, bid_argc3), (off, vec![(NUM_REGS - 3) as u8, 4])],
                        ),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.builtin_window"),
                    });
                    // Explicit CallBuiltin allowlist & arity differential checks (Rust <-> Lean 4):
                    for (label, bid, argc, expect_ok) in [
                        ("allow_14_argc2", 14u16, 2u8, true),
                        ("allow_550_argc2", 550u16, 2u8, true),
                        ("allow_570_argc1", 570u16, 1u8, true),
                        ("allow_571_argc3", 571u16, 3u8, true),
                        ("allow_572_argc2", 572u16, 2u8, true),
                        ("allow_572_argc3", 572u16, 3u8, true),
                        ("allow_574_argc2", 574u16, 2u8, true),
                        ("allow_575_argc2", 575u16, 2u8, true),
                        ("forbid_0_argc0", 0u16, 0u8, false),
                        ("forbid_host_cap_7", 7u16, 0u8, false),
                        ("forbid_eval_333", 333u16, 1u8, false),
                        ("forbid_fn_ctor_340", 340u16, 1u8, false),
                        ("forbid_iter_next_409", 409u16, 1u8, false),
                        ("forbid_unknown_999", 999u16, 0u8, false),
                        ("bad_arity_170_argc3", 170u16, 3u8, false),
                        ("bad_arity_405_argc1", 405u16, 1u8, false),
                        ("bad_arity_412_argc1", 412u16, 1u8, false),
                        ("bad_arity_570_argc0", 570u16, 0u8, false),
                        ("bad_arity_571_argc2", 571u16, 2u8, false),
                        ("bad_arity_572_argc1", 572u16, 1u8, false),
                        ("bad_arity_572_argc4", 572u16, 4u8, false),
                        ("forbid_573_argc1", 573u16, 1u8, false),
                        ("bad_arity_574_argc1", 574u16, 1u8, false),
                        ("bad_arity_574_argc3", 574u16, 3u8, false),
                        ("bad_arity_575_argc1", 575u16, 1u8, false),
                    ] {
                        cases.push(LeanCase {
                            desc: format!("{}.{label}", spec.name),
                            code: build_stream(
                                spec,
                                &[(2, bid.to_le_bytes().to_vec()), (off, vec![0, argc])],
                            ),
                            expect_rust_ok: expect_ok,
                            expect_lean_ok: expect_ok,
                            expect_rust_err_kind: if expect_ok {
                                None
                            } else {
                                Some("inst.forbidden_builtin")
                            },
                        });
                    }
                }
                OperandKind::Rel8 => {
                    let len = spec.byte_len as i8;
                    for (tag, val, ok, err) in [
                        ("rel8_valid", len, true, None),
                        ("rel8_mid_inst", 1i8, false, Some("inst.jump_target")),
                        ("rel8_past_end", len + 1, false, Some("inst.jump_target")),
                        ("rel8_negative", -1i8, false, Some("inst.jump_target")),
                    ] {
                        cases.push(LeanCase {
                            desc: format!("{}.{tag}", spec.name),
                            code: build_stream(spec, &[(off, vec![val as u8])]),
                            expect_rust_ok: ok,
                            expect_lean_ok: ok,
                            expect_rust_err_kind: err,
                        });
                    }
                }
                OperandKind::Rel16 => {
                    let len = spec.byte_len as i16;
                    cases.push(LeanCase {
                        desc: format!("{}.rel16_valid", spec.name),
                        code: build_stream(spec, &[(off, len.to_le_bytes().to_vec())]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.rel16_mid_inst", spec.name),
                        code: build_stream(spec, &[(off, 1i16.to_le_bytes().to_vec())]),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.jump_target"),
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.rel16_past_end", spec.name),
                        code: build_stream(spec, &[(off, (len + 1).to_le_bytes().to_vec())]),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.jump_target"),
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.rel16_negative", spec.name),
                        code: build_stream(spec, &[(off, (-1i16).to_le_bytes().to_vec())]),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.jump_target"),
                    });
                }
                OperandKind::Rel32 => {
                    let len = spec.byte_len as i32;
                    cases.push(LeanCase {
                        desc: format!("{}.rel32_valid", spec.name),
                        code: build_stream(spec, &[(off, len.to_le_bytes().to_vec())]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.rel32_mid_inst", spec.name),
                        code: build_stream(spec, &[(off, 1i32.to_le_bytes().to_vec())]),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.jump_target"),
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.rel32_past_end", spec.name),
                        code: build_stream(spec, &[(off, (len + 1).to_le_bytes().to_vec())]),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.jump_target"),
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.rel32_negative", spec.name),
                        code: build_stream(spec, &[(off, (-1i32).to_le_bytes().to_vec())]),
                        expect_rust_ok: false,
                        expect_lean_ok: false,
                        expect_rust_err_kind: Some("inst.jump_target"),
                    });
                }
                OperandKind::ConstU16 => {
                    cases.push(LeanCase {
                        desc: format!("{}.const_max", spec.name),
                        code: build_stream(spec, &[(off, (NUM_CONSTS - 1).to_le_bytes().to_vec())]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.const_oob", spec.name),
                        code: build_stream(spec, &[(off, NUM_CONSTS.to_le_bytes().to_vec())]),
                        expect_rust_ok: false,
                        expect_lean_ok: true, // Lean verifyStream checks stream/regs/jumps only
                        expect_rust_err_kind: Some("inst.const"),
                    });
                }
                OperandKind::StrU8 | OperandKind::StrU16 | OperandKind::StrU32 => {
                    let enc = |v: u32| match opnd.kind {
                        OperandKind::StrU8 => vec![v as u8],
                        OperandKind::StrU16 => (v as u16).to_le_bytes().to_vec(),
                        _ => v.to_le_bytes().to_vec(),
                    };
                    cases.push(LeanCase {
                        desc: format!("{}.str_max", spec.name),
                        code: build_stream(spec, &[(off, enc((NUM_STRINGS - 1) as u32))]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.str_oob", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_STRINGS as u32))]),
                        expect_rust_ok: false,
                        expect_lean_ok: true,
                        expect_rust_err_kind: Some("inst.str"),
                    });
                    if opnd.kind == OperandKind::StrU32 {
                        cases.push(LeanCase {
                            desc: format!("{}.str_high_u32_oob", spec.name),
                            code: build_stream(spec, &[(off, 0x0001_0000u32.to_le_bytes().to_vec())]),
                            expect_rust_ok: false,
                            expect_lean_ok: true,
                            expect_rust_err_kind: Some("inst.str"),
                        });
                    }
                }
                OperandKind::AtomU8 | OperandKind::AtomU16 => {
                    let enc = |v: u16| if opnd.kind == OperandKind::AtomU8 { vec![v as u8] } else { v.to_le_bytes().to_vec() };
                    cases.push(LeanCase {
                        desc: format!("{}.atom_max", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_STRINGS - 1))]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.atom_oob", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_STRINGS))]),
                        expect_rust_ok: false,
                        expect_lean_ok: true,
                        expect_rust_err_kind: Some("inst.atom"),
                    });
                }
                OperandKind::ObjTmplU8 | OperandKind::ObjTmplU16 => {
                    let enc = |v: u16| if opnd.kind == OperandKind::ObjTmplU8 { vec![v as u8] } else { v.to_le_bytes().to_vec() };
                    cases.push(LeanCase {
                        desc: format!("{}.obj_tmpl_max", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_OBJ_TMPLS - 1))]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.obj_tmpl_oob", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_OBJ_TMPLS))]),
                        expect_rust_ok: false,
                        expect_lean_ok: true,
                        expect_rust_err_kind: Some("inst.obj_tmpl"),
                    });
                }
                OperandKind::ArrTmplU8 | OperandKind::ArrTmplU16 => {
                    let enc = |v: u16| if opnd.kind == OperandKind::ArrTmplU8 { vec![v as u8] } else { v.to_le_bytes().to_vec() };
                    cases.push(LeanCase {
                        desc: format!("{}.arr_tmpl_max", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_ARR_TMPLS - 1))]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.arr_tmpl_oob", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_ARR_TMPLS))]),
                        expect_rust_ok: false,
                        expect_lean_ok: true,
                        expect_rust_err_kind: Some("inst.arr_tmpl"),
                    });
                }
                OperandKind::FuncU8 | OperandKind::FuncU16 => {
                    let enc = |v: u16| if opnd.kind == OperandKind::FuncU8 { vec![v as u8] } else { v.to_le_bytes().to_vec() };
                    cases.push(LeanCase {
                        desc: format!("{}.fn_max_helper", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_HELPER_FUNCS - 1))]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.fn_oob", spec.name),
                        code: build_stream(spec, &[(off, enc(NUM_HELPER_FUNCS + 1))]),
                        expect_rust_ok: false,
                        expect_lean_ok: true,
                        expect_rust_err_kind: Some("inst.fn"),
                    });
                }
                OperandKind::IcU8 => {
                    cases.push(LeanCase {
                        desc: format!("{}.ic_max", spec.name),
                        code: build_stream(spec, &[(off, vec![(NUM_ICS - 1) as u8])]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.ic_oob", spec.name),
                        code: build_stream(spec, &[(off, vec![NUM_ICS as u8])]),
                        expect_rust_ok: false,
                        expect_lean_ok: true,
                        expect_rust_err_kind: Some("inst.ic"),
                    });
                }
                OperandKind::UpvalU8 => {
                    cases.push(LeanCase {
                        desc: format!("{}.upval_max", spec.name),
                        code: build_stream(spec, &[(off, vec![(NUM_UPVALS - 1) as u8])]),
                        expect_rust_ok: true,
                        expect_lean_ok: true,
                        expect_rust_err_kind: None,
                    });
                    cases.push(LeanCase {
                        desc: format!("{}.upval_oob", spec.name),
                        code: build_stream(spec, &[(off, vec![NUM_UPVALS as u8])]),
                        expect_rust_ok: false,
                        expect_lean_ok: true,
                        expect_rust_err_kind: Some("inst.upval"),
                    });
                }
                OperandKind::U16 => {
                    if spec.op == Opcode::CallBuiltin {
                        for &(bid, argc, allow, label) in &[
                            (0u16, 0u8, false, "noop_forbidden"),
                            (1u16, 1u8, false, "print_forbidden"),
                            (7u16, 0u8, false, "invoke_host_cap_forbidden"),
                            (14u16, 0u8, false, "object_assign_arity0_forbidden"),
                            (14u16, 1u8, true, "object_assign_allowed"),
                            (160u16, 0u8, false, "bound_callback_forbidden"),
                            (333u16, 1u8, false, "eval_forbidden"),
                            (400u16, 0u8, true, "private_brand_new_allowed"),
                            (400u16, 1u8, false, "private_brand_new_arity1_forbidden"),
                            (459u16, 0u8, false, "invoke_external_native_forbidden"),
                            (566u16, 0u8, false, "web_api_forbidden"),
                            (568u16, 1u8, true, "for_in_keys_allowed"),
                            (570u16, 1u8, true, "harden_export_graph_allowed"),
                            (571u16, 3u8, true, "create_data_property_allowed"),
                            (572u16, 2u8, true, "await_promise_then_argc2_allowed"),
                            (572u16, 3u8, true, "await_promise_then_argc3_allowed"),
                            (573u16, 1u8, false, "async_from_sync_fulfill_forbidden"),
                            (574u16, 2u8, true, "copy_data_properties_argc2_allowed"),
                            (574u16, 1u8, false, "copy_data_properties_argc1_forbidden"),
                            (575u16, 2u8, true, "iter_rest_argc2_allowed"),
                            (575u16, 1u8, false, "iter_rest_argc1_forbidden"),
                        ] {
                            cases.push(LeanCase {
                                desc: format!("{}.{}", spec.name, label),
                                code: build_stream(
                                    spec,
                                    &[(off, bid.to_le_bytes().to_vec()), (5, vec![argc])],
                                ),
                                expect_rust_ok: allow,
                                expect_lean_ok: allow,
                                expect_rust_err_kind: if allow {
                                    None
                                } else {
                                    Some("inst.forbidden_builtin")
                                },
                            });
                        }
                    }
                }
                OperandKind::U8 | OperandKind::I8 | OperandKind::I16 | OperandKind::I32 => {}
            }
        }

        // Truncated instruction check for every multi-byte opcode!
        if spec.byte_len > 1 {
            let mut trunc = vec![0u8; spec.byte_len as usize - 1];
            trunc[0] = spec.byte;
            cases.push(LeanCase {
                desc: format!("{}.truncated", spec.name),
                code: trunc,
                expect_rust_ok: false,
                expect_lean_ok: false,
                expect_rust_err_kind: Some("inst.truncated"),
            });
        }
    }

    assert!(
        cases.len() > 400,
        "expected comprehensive boundary vector suite (>400 vectors), got {}",
        cases.len()
    );

    // Batch every boundary vector through the independent Lean 4 oracle in one invocation!
    let mut stdin_payload = String::new();
    for c in &cases {
        stdin_payload.push_str(&format!(
            "--verify-only {} {}\n",
            NUM_REGS,
            hex_encode(&c.code)
        ));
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
    assert_eq!(lean_lines.len(), cases.len());

    for (c, lean_out) in cases.into_iter().zip(lean_lines) {
        let rust_res = rust_verify(c.code);
        let lean_ok = lean_out == "OK verified";
        assert_eq!(
            rust_res.is_ok(),
            c.expect_rust_ok,
            "Rust verifier boundary mismatch on {}: got {:?}",
            c.desc,
            rust_res
        );
        if let Some(expected_kind) = c.expect_rust_err_kind {
            assert_eq!(
                rust_res.as_ref().err().map(String::as_str),
                Some(expected_kind),
                "Rust verifier error kind mismatch on {}",
                c.desc
            );
        }
        assert_eq!(
            lean_ok, c.expect_lean_ok,
            "Lean 4 verifier boundary mismatch on {} (got `{lean_out}`)",
            c.desc
        );
    }
}
