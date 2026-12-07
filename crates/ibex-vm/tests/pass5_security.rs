//! Pass 5 security regression tests covering:
//! 1. `reset_from_template_with_caps` syncing `VmState.cap_fast_entries` after Vec reallocation
//! 2. `with_fast_host_ctx` raw-pointer trampoline safety (zero Box noalias UB) & revocation
//! 3. `FastMatcher` & `try_fast_single_atom` deterministic RegExp fuel enforcement
//! 4. `string_ops.rs` self-concatenation & slice tail-append (`s + s`, `s + s.slice(...)`)
//! 5. `ForInKeys` with `Object.setPrototypeOf(Object.prototype, null)` (`lockdown: false`)
//! 6. Resizable `ArrayBuffer` + `DataView.prototype.byteLength` + `SharedBytes` (`EPT_KIND_BUFFER_RO`)
//! 7. `RegExp` `/g` & `/y` `lastIndex` preservation across fast-table paths

use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig, VmError};

fn compile(src: &str) -> Vec<u8> {
    compile_source(src, &CompileOptions::default()).expect("compile failed")
}

#[test]
fn reset_from_template_with_caps_syncs_cap_fast_entries_across_realloc() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let mut slots = Vec::new();
    for i in 0..10u32 {
        let name = format!("__fast_{i}");
        let (val, slot) = vm
            .mint_fast_host_cap_f64_1(&name, |x| x + 1.0)
            .expect("mint fast cap");
        vm.set_global(&name, val).unwrap();
        slots.push((name, slot));
    }
    let prelude_slots: Vec<_> = slots.iter().map(|(_, s)| *s).collect();
    let tmpl = vm
        .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &prelude_slots)
        .expect("capture template");

    let ibc = compile(
        r#"
        let sum = 0;
        for (let i = 0; i < 100; i++) {
            sum += globalThis.__fast_0(i) + globalThis.__fast_9(i);
        }
        globalThis.__fast_sum = sum;
        "#,
    );
    vm.run_module(ibc.clone()).unwrap();
    assert_eq!(vm.get_global("__fast_sum").as_f64(), Some(10100.0));

    // Mint additional caps before reset to force `cap_fast_entries` Vec growth / reallocation.
    for i in 10..32u32 {
        let _ = vm
            .mint_fast_host_cap_f64_1(&format!("__extra_{i}"), |x| x * 2.0)
            .unwrap();
    }

    let bindings: Vec<_> = prelude_slots
        .iter()
        .map(|&slot| {
            let cb: ibex_vm::CapCallback = Box::new(|_vm, _slot, args| {
                let x = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
                Ok(Value::from_f64(x + 2.0))
            });
            (slot, cb)
        })
        .collect();
    vm.reset_from_template_with_caps(&tmpl, bindings)
        .expect("reset_from_template_with_caps");

    vm.run_module(ibc).unwrap();
    // After rebind, fallback returns x + 2.0 (fast entries cleared & synced on reset).
    assert_eq!(vm.get_global("__fast_sum").as_f64(), Some(10300.0));
}

#[test]
fn with_fast_host_ctx_stateful_caps_and_post_scope_revocation() {
    #[derive(Default)]
    struct Acc {
        calls: u64,
        total: f64,
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibc_call = compile(
        r#"
        let out = 0;
        for (let i = 0; i < 20; i++) {
            out += globalThis.__add1(i);
            out += globalThis.__add2(i, 1);
            out += globalThis.__add3(i, 1, 2);
            out += globalThis.__add4(i, 1, 2, 3);
        }
        // Trigger slow coercion fallback path (string arg) too.
        out += globalThis.__add1("5");
        globalThis.__saved = globalThis.__add1;
        globalThis.__res = out;
        "#,
    );

    let mut acc = Acc::default();
    vm.with_fast_host_ctx(
        &mut acc,
        |b| {
            b.bind_global_f64_1("__add1", |s, a| {
                s.calls += 1;
                s.total += a;
                a
            })?;
            b.bind_global_f64_2("__add2", |s, a, b| {
                s.calls += 1;
                s.total += a + b;
                a + b
            })?;
            b.bind_global_f64_3("__add3", |s, a, b, c| {
                s.calls += 1;
                s.total += a + b + c;
                a + b + c
            })?;
            b.bind_global_f64_4("__add4", |s, a, b, c, d| {
                s.calls += 1;
                s.total += a + b + c + d;
                a + b + c + d
            })?;
            Ok(())
        },
        |vm| vm.run_module(ibc_call),
    )
    .expect("with_fast_host_ctx")
    .expect("run_module");

    assert_eq!(acc.calls, 81);
    assert_eq!(vm.get_global("__res").as_f64(), Some(acc.total));

    // Saved closure MUST be revoked immediately once `with_fast_host_ctx` returns!
    let post_ibc = compile(
        r#"
        let err = "NO_ERR";
        try { globalThis.__saved(1); } catch (e) { err = String(e.message || e); }
        globalThis.__post_err = err;
        "#,
    );
    vm.run_module(post_ibc).unwrap();
    let post_val = vm.get_global("__post_err");
    let msg = vm.format_value(post_val);
    assert!(
        msg.contains("revoked"),
        "expected revoked capability error, got: {msg}"
    );
}

#[test]
fn regexp_fast_matcher_and_single_atom_enforce_fuel_budget() {
    // 1. FastMatcher long literal scan on repeated prefix must exhaust small fuel budget.
    let mut vm = Vm::new(VmConfig {
        fuel_budget: 50_000,
        ..VmConfig::default()
    })
    .unwrap();
    let ibc_lit = compile(
        r#"
        const s = "a".repeat(200000);
        const re = /aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab/;
        for (let i = 0; i < 200; i++) {
            re.test(s);
        }
        "#,
    );
    let err = vm.run_module(ibc_lit).unwrap_err();
    assert!(
        matches!(err, VmError::BudgetExceeded),
        "FastMatcher must exhaust fuel budget, got: {err:?}"
    );

    // 2. Single-atom fast scan (/\d/) on long non-matching string must also exhaust small fuel budget.
    let mut vm2 = Vm::new(VmConfig {
        fuel_budget: 20_000,
        ..VmConfig::default()
    })
    .unwrap();
    let ibc_atom = compile(
        r#"
        const s = "x".repeat(200000);
        const re = /\d/;
        for (let i = 0; i < 200; i++) {
            re.test(s);
        }
        "#,
    );
    let err2 = vm2.run_module(ibc_atom).unwrap_err();
    assert!(
        matches!(err2, VmError::BudgetExceeded),
        "single-atom RegExp fast path must exhaust fuel budget, got: {err2:?}"
    );
}

#[test]
fn string_tail_append_self_concat_and_slice_integrity() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibc = compile(
        r#"
        // Latin-1 self-concat + self-slice tail-append
        let s = "0123456789abcdef";
        for (let i = 0; i < 12; i++) {
            s = s + s;
        }
        const beforeLen = s.length;
        s = s + s.slice(0, 128);
        const okLatin1 = beforeLen === 65536
            && s.length === 65664
            && s.slice(65536, 65552) === "0123456789abcdef"
            && s.slice(65648, 65664) === "0123456789abcdef";

        // UTF-16 self-concat + self-slice tail-append
        let u = "\u03b1\u03b2\u03b3\u03b4";
        for (let i = 0; i < 11; i++) {
            u = u + u;
        }
        u = u + u.slice(0, 32);
        const okUtf16 = u.length === 8224
            && u.slice(8192, 8196) === "\u03b1\u03b2\u03b3\u03b4";

        globalThis.__str_ok = okLatin1 && okUtf16;
        "#,
    );
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("__str_ok"), Value::TRUE);
}

#[test]
fn for_in_keys_respects_null_object_prototype_without_lockdown() {
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..VmConfig::default()
    })
    .unwrap();
    let ibc = compile(
        r#"
        Object.setPrototypeOf(Object.prototype, null);
        const obj = { a: 1, b: 2, c: 3 };
        const keys = [];
        for (const k in obj) {
            keys.push(k);
        }
        globalThis.__for_in_ok = keys.join(",") === "a,b,c";
        "#,
    );
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("__for_in_ok"), Value::TRUE);
}

#[test]
fn dataview_resizable_buffer_byte_length_and_regexp_global_last_index() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibc = compile(
        r#"
        const rab = new ArrayBuffer(16, { maxByteLength: 64 });
        const dvAuto = new DataView(rab);
        let lens = [];
        for (let i = 0; i < 6; i++) {
            lens.push(dvAuto.byteLength);
        }
        rab.resize(32);
        const afterGrow = dvAuto.byteLength;
        rab.resize(8);
        const afterShrink = dvAuto.byteLength;

        const reG = /ab/g;
        const hits = [];
        let m;
        while ((m = reG.exec("ab_ab_ab")) !== null) {
            hits.push(m.index);
        }
        const reY = /ab/y;
        reY.lastIndex = 3;
        const yHit = reY.exec("xx_ab");

        globalThis.__dv_re_ok =
            lens.every(x => x === 16) &&
            afterGrow === 32 &&
            afterShrink === 8 &&
            hits.join(",") === "0,3,6" &&
            yHit !== null && yHit.index === 3 && reY.lastIndex === 5;
        "#,
    );
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("__dv_re_ok"), Value::TRUE);
}

#[test]
fn object_literal_uses_create_data_property_and_respects_integrity() {
    for lockdown in [false, true] {
        let mut vm = Vm::new(VmConfig {
            lockdown,
            ..VmConfig::default()
        })
        .unwrap();
        let ibc = compile(
            r#"
            const s = new String("abc");
            const derived = { __proto__: s, length: 300 };
            const setterProto = { set x(_) { throw new Error("setter should not run"); } };
            const noSetter = { __proto__: setterProto, x: 42 };
            const computedProto = { ["__proto__"]: 7 };
            const __proto__ = 9;
            const shorthandProto = { __proto__ };
            const redefined = { get a() { return 1; }, a: 2 };
            async function makeAsync() {
                return { __proto__: await Promise.resolve(s), length: 99, ["__proto__"]: 11 };
            }
            let asyncRes = null;
            makeAsync().then(v => { asyncRes = v; });

            globalThis.__cdp_ok =
                derived.length === 300 &&
                Object.getOwnPropertyDescriptor(derived, "length").writable === true &&
                noSetter.x === 42 &&
                Object.hasOwn(computedProto, "__proto__") && computedProto["__proto__"] === 7 &&
                Object.hasOwn(shorthandProto, "__proto__") && shorthandProto["__proto__"] === 9 &&
                redefined.a === 2 &&
                Object.getOwnPropertyDescriptor(redefined, "a").value === 2;
            globalThis.__check_async = () =>
                asyncRes !== null &&
                asyncRes.length === 99 &&
                Object.hasOwn(asyncRes, "__proto__") &&
                asyncRes["__proto__"] === 11;
            "#,
        );
        vm.run_module(ibc).unwrap();
        vm.drain_microtasks().unwrap();
        assert_eq!(
            vm.get_global("__cdp_ok"),
            Value::TRUE,
            "lockdown={lockdown}"
        );
        let check = vm.get_global("__check_async");
        assert_eq!(
            vm.call_value(check, Value::UNDEFINED, &[]).unwrap(),
            Value::TRUE,
            "async resumable object literal lockdown={lockdown}"
        );
    }

    // Crafted bytecode calling Builtin 571 on a frozen / immutable object must fail with TypeError.
    let mut mb = ibex_bc::ModuleBuilder::new();
    let name = mb.intern_string("main");
    let s_obj = mb.intern_string("Object");
    let s_proto = mb.intern_string("prototype");
    let s_bad = mb.intern_string("polluted");
    let mut code = Vec::new();
    // GetGlobalById r0, atom=s_obj, ic=0
    code.extend_from_slice(&[
        ibex_bc::Opcode::GetGlobalById as u8,
        0,
        s_obj as u8,
        (s_obj >> 8) as u8,
        0,
    ]);
    // GetById r1, r0, atom=s_proto, ic=1
    code.extend_from_slice(&[
        ibex_bc::Opcode::GetById as u8,
        1,
        0,
        s_proto as u8,
        (s_proto >> 8) as u8,
        1,
    ]);
    // LoadStr r2, sid=s_bad (u32)
    code.push(ibex_bc::Opcode::LoadStr as u8);
    code.push(2);
    code.extend_from_slice(&s_bad.to_le_bytes());
    // LoadI8 r3, 1
    code.extend_from_slice(&[ibex_bc::Opcode::LoadI8 as u8, 3, 1]);
    // CallBuiltin r4, bid=571, base=1, argc=3
    code.extend_from_slice(&[
        ibex_bc::Opcode::CallBuiltin as u8,
        4,
        571u16 as u8,
        (571u16 >> 8) as u8,
        1,
        3,
    ]);
    // Ret r4
    code.extend_from_slice(&[ibex_bc::Opcode::Ret as u8, 4]);
    let fn_id = mb.add_function(ibex_bc::FuncBuild {
        name_str: name,
        num_regs: 8,
        num_params: 0,
        num_ics: 2,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers: vec![],
    });
    mb.set_entry(fn_id as u32);
    let ibc = mb.finish();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let err = vm.run_module(ibc).unwrap_err();
    assert!(
        format!("{err:?}").contains("TypeError") || format!("{err:?}").contains("Exception"),
        "expected TypeError mutating frozen Object.prototype via builtin 571, got {err:?}"
    );
    assert!(
        vm.run_module(compile("globalThis.__polluted = ('polluted' in ({}));"))
            .is_ok()
            && vm.get_global("__polluted") == Value::FALSE
    );

    // Crafted bytecode calling Builtin 574 (CopyDataProperties) on frozen Object.prototype must fail with TypeError.
    let mut mb2 = ibex_bc::ModuleBuilder::new();
    let name2 = mb2.intern_string("main");
    let s_obj2 = mb2.intern_string("Object");
    let s_proto2 = mb2.intern_string("prototype");
    let s_bad2 = mb2.intern_string("polluted2");
    let mut code2 = Vec::new();
    code2.extend_from_slice(&[
        ibex_bc::Opcode::GetGlobalById as u8,
        0,
        s_obj2 as u8,
        (s_obj2 >> 8) as u8,
        0,
    ]);
    code2.extend_from_slice(&[
        ibex_bc::Opcode::GetById as u8,
        1,
        0,
        s_proto2 as u8,
        (s_proto2 >> 8) as u8,
        1,
    ]);
    code2.extend_from_slice(&[ibex_bc::Opcode::NewObject as u8, 2, 1]);
    code2.extend_from_slice(&[ibex_bc::Opcode::LoadI8 as u8, 3, 1]);
    code2.extend_from_slice(&[
        ibex_bc::Opcode::PutById as u8,
        2,
        3,
        s_bad2 as u8,
        (s_bad2 >> 8) as u8,
        2,
    ]);
    code2.extend_from_slice(&[
        ibex_bc::Opcode::CallBuiltin as u8,
        4,
        574u16 as u8,
        (574u16 >> 8) as u8,
        1,
        2,
    ]);
    code2.extend_from_slice(&[ibex_bc::Opcode::Ret as u8, 4]);
    let fn_id2 = mb2.add_function(ibex_bc::FuncBuild {
        name_str: name2,
        num_regs: 8,
        num_params: 0,
        num_ics: 3,
        num_upvalues: 0,
        flags: 0,
        code: code2,
        handlers: vec![],
    });
    mb2.set_entry(fn_id2 as u32);
    let ibc2 = mb2.finish();
    let mut vm2 = Vm::new(VmConfig::default()).unwrap();
    let err2 = vm2.run_module(ibc2).unwrap_err();
    assert!(
        format!("{err2:?}").contains("TypeError") || format!("{err2:?}").contains("Exception"),
        "expected TypeError mutating frozen Object.prototype via builtin 574, got {err2:?}"
    );
    assert!(
        vm2.run_module(compile("globalThis.__polluted2 = ('polluted2' in ({}));"))
            .is_ok()
            && vm2.get_global("__polluted2") == Value::FALSE
    );
}
