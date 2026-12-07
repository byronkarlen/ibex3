//! LLP 0015 Phase 0 security hardening, CallBuiltin allowlist, C-side bounds, and containment tests.
//!
//! @ref LLP 0015#6-phased-execution-plan — Phase 0 live security escape closures and containment

use ibex_bc::{FuncBuild, ModuleBuilder, Opcode, verify_function, verify_module_header};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig, VmError};
use std::sync::{Arc, Mutex};

#[test]
fn llp0015_call_builtin_rejects_privileged_targets_at_verify_and_runtime() {
    let privileged_bids: &[(u16, &str)] = &[
        (0, "Noop"),
        (1, "Print"),
        (2, "NowMs"),
        (7, "InvokeHostCap"),
        (160, "BoundCallback"),
        (333, "Eval"),
        (459, "InvokeExternalNative"),
        (555, "PromiseCapExecutor"),
        (566, "WebApi"),
        (65535, "OutOfRange"),
    ];

    let cap_invoked = Arc::new(Mutex::new(0usize));
    let cap_invoked_clone = cap_invoked.clone();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let (_cap_fn, _cap_slot) = vm
        .mint_host_cap(
            "secretCap",
            Box::new(move |_vm, _slot, _args| {
                *cap_invoked_clone.lock().unwrap() += 1;
                Ok(Value::from_f64(42.0))
            }),
        )
        .unwrap();

    for &(bid, name) in privileged_bids {
        for argc in 0u8..=4 {
            assert!(
                !ibex_bc::is_allowed_call_builtin(bid, argc),
                "{name} ({bid}, argc={argc}) MUST NOT be in CallBuiltin allowlist"
            );
        }

        let mut mb = ModuleBuilder::new();
        let [b0, b1] = bid.to_le_bytes();
        let code = vec![
            Opcode::CallBuiltin as u8,
            0,
            b0,
            b1,
            0,
            0,
            Opcode::Ret as u8,
            0,
        ];
        let fn_name = mb.intern_string("crafted");
        let entry = mb.add_function(FuncBuild {
            name_str: fn_name,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code,
            handlers: Vec::new(),
        });
        mb.set_entry(entry as u32);
        let bytes = mb.finish();

        // 1. Static verification MUST fail closed with inst.forbidden_builtin.
        let view = verify_module_header(&bytes).unwrap();
        let verr = verify_function(&view, 0).expect_err(&format!(
            "crafted CallBuiltin({name}={bid}) MUST fail verify_function"
        ));
        assert_eq!(verr.kind, "inst.forbidden_builtin");

        // 2. Running module MUST fail closed and never invoke HostCap(0).
        let rerr = vm.run_module(bytes).expect_err(&format!(
            "crafted CallBuiltin({name}={bid}) MUST fail run_module"
        ));
        assert!(
            matches!(rerr, VmError::Verify(_)),
            "expected VmError::Verify for CallBuiltin({name}={bid}), got {rerr:?}"
        );
    }

    assert_eq!(
        *cap_invoked.lock().unwrap(),
        0,
        "HostCap MUST NOT be invoked by crafted CallBuiltin"
    );
}

#[test]
fn llp0015_put_own_by_slot_rejects_non_object_and_frozen_object() {
    // Crafted .ibc passing a frozen global / object to PutOwnBySlot MUST fail cleanly via slow path
    // rather than mutating the frozen cell or reading out-of-bounds on non-object values.
    let mut mb = ModuleBuilder::new();
    let code = vec![
        Opcode::LoadGlobal as u8,
        0,
        Opcode::PutOwnBySlot as u8,
        0,
        0,
        0,
        Opcode::RetUndef as u8,
    ];
    let fn_name = mb.intern_string("put_slot_frozen");
    let entry = mb.add_function(FuncBuild {
        name_str: fn_name,
        num_regs: 2,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers: Vec::new(),
    });
    mb.set_entry(entry as u32);
    let bytes = mb.finish();

    // Pass-4 verifier already rejects LoadGlobal as PutOwnBySlot target (RegType::Any != Object).
    let view = verify_module_header(&bytes).unwrap();
    assert!(verify_function(&view, 0).is_err());

    // Crafted .ibc creating a fresh object, freezing it with allowlisted CallBuiltin(ObjectFreeze = 16),
    // and then attempting PutOwnBySlot MUST fail closed (TypeError) without mutating slot 0!
    {
        let mut mb2 = ModuleBuilder::new();
        let fn_name = mb2.intern_string("frozen_put_own_probe");
        let a_str = mb2.intern_string("a");
        let mut e = ibex_bc::Emitter::new();
        e.emit_u8_u8(Opcode::NewObject, 0, 2);
        e.emit_u8_i8(Opcode::LoadI8, 1, 1);
        e.emit_u8_u8_u16_u8(Opcode::PutById, 0, 1, a_str as u16, 0);
        // CallBuiltin dst=r2, bid=16 (ObjectFreeze), base=r0, argc=1
        e.emit_u8_u16_u8_u8(Opcode::CallBuiltin, 2, 16, 0, 1);
        e.emit_u8_i8(Opcode::LoadI8, 1, 99);
        // PutOwnBySlot r0, slot=0, val=r1 -> MUST throw TypeError and leave r0.a === 1!
        e.emit_u8_u8_u8(Opcode::PutOwnBySlot, 0, 0, 1);
        e.emit_u8_u8_u16_u8(Opcode::GetById, 3, 0, a_str as u16, 1);
        e.emit_u8(Opcode::Ret, 3);
        let entry = mb2.add_function(FuncBuild {
            name_str: fn_name,
            num_regs: 4,
            num_params: 0,
            num_ics: 2,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: Vec::new(),
        });
        mb2.set_entry(entry as u32);
        let bytes = mb2.finish();
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let res = vm.run_module(bytes);
        assert!(
            res.is_err(),
            "crafted PutOwnBySlot on frozen ObjectCell MUST throw TypeError, got {res:?}"
        );
    }

    // Valid PutOwnBySlot on a fresh object followed by Object.freeze and write attempt in JS:
    let src = r#"
        globalThis.__ok = (() => {
            "use strict";
            const o = { a: 1, b: 2 };
            Object.freeze(o);
            let threw = false;
            try { o.a = 99; } catch (e) { threw = e instanceof TypeError; }
            return threw && o.a === 1 && o.b === 2;
        })();
    "#;
    let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default()).unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("__ok"), Value::TRUE);

    // Also test direct frozen global write (OP_PUT_GLOBAL_BY_ID PIC path) fails closed:
    let src_g = r#"
        globalThis.__ok_g = (() => {
            "use strict";
            let ok = false;
            try { Object = 123; } catch (e) { ok = e instanceof TypeError; }
            return ok && typeof Object === "function";
        })();
    "#;
    let ibc_g =
        ibex_compile::compile_source(src_g, &ibex_compile::CompileOptions::default()).unwrap();
    vm.run_module(ibc_g).unwrap();
    assert_eq!(vm.get_global("__ok_g"), Value::TRUE);
}

#[test]
fn llp0015_hardened_va_cage_reserves_44gib_and_runs_workloads() {
    let cfg = VmConfig {
        hardened_va_cage: true,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    assert!(vm.heap.is_hardened_va_cage());
    assert_eq!(
        vm.heap.reserved_va_len(),
        ibex_heap::HARDENED_VA_RESERVATION_BYTES
    );

    let src = r#"
        globalThis.bigStr = "A".repeat(24000) + "Z";
        const ta = new Uint8Array(64);
        for (let i = 0; i < ta.length; i++) ta[i] = (i * 3) & 0xff;
        const sub = ta.subarray(8, 24);
        sub.copyWithin(0, 4, 12);
        globalThis.f64 = new Float64Array(8);
        globalThis.f64[3] = 3.25;
        globalThis.bi = (1n << 140n) + 7n;
        globalThis.__hardened_ok =
            globalThis.bigStr.length === 24001 &&
            globalThis.bigStr.endsWith("AZ") &&
            sub[0] === ((12 * 3) & 0xff) &&
            globalThis.f64[3] === 3.25 &&
            (globalThis.bi & 0xffn) === 7n;
    "#;
    let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("__hardened_ok"), Value::TRUE);

    // Trigger major GC and verify EPT handles remain valid after evacuation.
    vm.sync_heap_from_state();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();
    let src2 = r#"
        globalThis.__after_gc = (bigStr.length === 24001 && f64[3] === 3.25 && (bi & 0xffn) === 7n);
    "#;
    let ibc2 =
        ibex_compile::compile_source(src2, &ibex_compile::CompileOptions::default()).unwrap();
    vm.run_module(ibc2).unwrap();
    assert_eq!(vm.get_global("__after_gc"), Value::TRUE);
}

#[test]
fn llp0015_ept_contains_in_cage_attacker_corruption_across_kinds_and_bounds() {
    use ibex_heap::{ArrayBufferCell, BigIntCell, StringExternalCell, TypedArrayCell};

    let cfg = VmConfig {
        hardened_va_cage: true,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    let src = r#"
        globalThis.extStr = "x".repeat(20000);
        globalThis.extTa = new Uint8Array(32);
        for (let i = 0; i < 32; i++) globalThis.extTa[i] = i + 1;
        globalThis.extBi = 1n << 160n;
        globalThis.extFn = function() { return 7; };
    "#;
    let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();

    let str_ptr = vm.get_global("extStr").as_ptr().unwrap();
    let ta_ptr = vm.get_global("extTa").as_ptr().unwrap();
    let bi_ptr = vm.get_global("extBi").as_ptr().unwrap();

    let (orig_str_h, orig_ta_h, orig_bi_h) = unsafe {
        let sc = &*(vm.heap.ptr_to_raw(str_ptr) as *const StringExternalCell);
        let tc = &*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell);
        let bc = &*(vm.heap.ptr_to_raw(bi_ptr) as *const BigIntCell);
        assert_ne!(sc.ept_handle, 0);
        assert_ne!(tc.ept_handle, 0);
        assert_ne!(bc.ept_handle, 0);
        (sc.ept_handle, tc.ept_handle, bc.ept_handle)
    };

    // 1. Cross-kind EPT handle confusion (T1b attacker swaps handles between cell kinds):
    //    EPT tags MUST reject every mismatched kind cleanly without touching backing memory.
    let bad_handles = [
        0u32,
        orig_str_h,
        orig_bi_h,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_ffff,
    ];
    for &bh in &bad_handles {
        unsafe {
            let tc = vm.heap.ptr_to_raw(ta_ptr) as *mut TypedArrayCell;
            (*tc).ept_handle = bh;
        }
        assert!(
            ibex_vm::typed_array::typed_array_get_f64(&vm, ta_ptr, 0).is_nan(),
            "forged/cross-kind EPT handle {bh:#x} MUST NOT read TypedArray"
        );
        // Exercise C dispatch fast path OP_GET_BY_VAL / OP_PUT_BY_VAL on corrupted TypedArrayCell:
        let probe = ibex_compile::compile_source(
            "globalThis.__ta_probe = (extTa[0] === undefined); extTa[0] = 99;",
            &ibex_compile::CompileOptions::default(),
        )
        .unwrap();
        vm.run_module(probe).unwrap();
        assert_eq!(vm.get_global("__ta_probe"), Value::TRUE);
    }

    // 2. Restore handle and forge huge in-cage byte_offset / byte_len / header.extra:
    unsafe {
        let tc = vm.heap.ptr_to_raw(ta_ptr) as *mut TypedArrayCell;
        (*tc).ept_handle = orig_ta_h;
        (*tc).byte_offset = 0xffff_ff00;
        (*tc).byte_len = 0xffff_ff00;
        (*tc).header.extra = 0x1000_0000;
    }
    assert!(ibex_vm::typed_array::typed_array_get_f64(&vm, ta_ptr, 0).is_nan());
    let probe_oob = ibex_compile::compile_source(
        "globalThis.__ta_oob = (extTa[0] === undefined && extTa[100000] === undefined);",
        &ibex_compile::CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(probe_oob).unwrap();
    assert_eq!(vm.get_global("__ta_oob"), Value::TRUE);

    // 3. Forge cross-kind handle, huge byte_len, AND huge header.extra (slen) on StringExternalCell
    //    and drive EVERY C string fast path (P0-1 regression test, ASan-safe):
    unsafe {
        let sc = vm.heap.ptr_to_raw(str_ptr) as *mut StringExternalCell;
        (*sc).ept_handle = orig_ta_h; // BUFFER handle in STRING cell -> MUST reject!
        let s = ibex_vm::string::heap_string_to_rust(&vm.heap, str_ptr);
        assert!(
            s.is_empty(),
            "BUFFER EPT handle in StringExternalCell MUST resolve empty"
        );

        (*sc).ept_handle = orig_str_h;
        (*sc).byte_len = 0xffff_fff0; // exceeds kernel EPT byte_len -> MUST reject!
        let s2 = ibex_vm::string::heap_string_to_rust(&vm.heap, str_ptr);
        assert!(
            s2.is_empty(),
            "oversized cage byte_len MUST be rejected by EPT"
        );

        // Leave byte_len VALID (20000), corrupt ONLY header.extra (UTF-16 length) past host allocation!
        (*sc).byte_len = 20000;
        (*sc).header.extra = 0x0010_0000;
    }
    let c_str_probes = ibex_compile::compile_source(
        r#"
            const m = new Map();
            m.set(extStr, 42);
            const st = new Set();
            st.add(extStr);
            globalThis.__c_str_ok =
                Number.isNaN(extStr.charCodeAt(50000)) &&
                extStr.charAt(50000) === "" &&
                extStr.substring(20000, 20050) === "" &&
                extStr.slice(20000, 20050) === "" &&
                extStr.toLowerCase().charCodeAt(0) === 120 &&
                extStr.toUpperCase().length === 20000 &&
                extStr.startsWith("xxxx") === true &&
                extStr.includes("zzz") === false &&
                extStr.indexOf("zzz") === -1 &&
                (extStr + "!").length === 20001 &&
                (extStr + "\u0100").length === 20001 &&
                extStr[50000] === undefined &&
                m.get(extStr) === 42 &&
                st.has(extStr) === true;
        "#,
        &ibex_compile::CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(c_str_probes).unwrap();
    assert_eq!(vm.get_global("__c_str_ok"), Value::TRUE);

    // 3b. Verify borrowed arena EPT entries are invalidated immediately on minor GC (P1-3)
    //     and recycled GC EPT slots reject stale-generation handles (P2-1):
    {
        let host_slice = b"borrowed_seam_payload_for_gc_invalidation";
        let bh = unsafe { vm.heap.register_borrowed_arena_string(host_slice) };
        vm.sync_state_from_heap();
        assert!(
            vm.heap
                .ept
                .resolve(bh, ibex_heap::EPT_KIND_STRING)
                .is_some()
        );
        vm.sync_heap_from_state();
        vm.heap.collect_minor(&mut vm.roots).unwrap();
        vm.sync_state_from_heap();
        assert!(
            vm.heap
                .ept
                .resolve(bh, ibex_heap::EPT_KIND_STRING)
                .is_none(),
            "borrowed arena EPT handle MUST be invalidated after minor GC"
        );

        let (ext_id, h_gen1) = vm
            .alloc_external_gc(
                vec![0x11u8; 32].into_boxed_slice(),
                ibex_heap::EPT_KIND_BUFFER,
            )
            .unwrap();
        assert!(
            vm.heap
                .ept
                .resolve(h_gen1, ibex_heap::EPT_KIND_BUFFER)
                .is_some()
        );
        vm.heap.release_external(ext_id);
        let (ext_id2, h_gen2) = vm
            .alloc_external_gc(
                vec![0x22u8; 32].into_boxed_slice(),
                ibex_heap::EPT_KIND_BUFFER,
            )
            .unwrap();
        assert_eq!(ext_id, ext_id2, "freelist should recycle slot");
        assert_ne!(
            h_gen1, h_gen2,
            "recycled slot MUST receive a distinct generation tag"
        );
        assert!(
            vm.heap
                .ept
                .resolve(h_gen1, ibex_heap::EPT_KIND_BUFFER)
                .is_none(),
            "stale generation handle MUST NOT resolve recycled EPT slot"
        );
        assert!(
            vm.heap
                .ept
                .resolve(h_gen2, ibex_heap::EPT_KIND_BUFFER)
                .is_some()
        );
        vm.heap.release_external(ext_id2);
    }

    // 4. Forge cross-kind handle on BigIntCell and verify read_bigint fails closed to 0:
    let bi_ptr = vm.get_global("extBi").as_ptr().unwrap();
    unsafe {
        let bc = vm.heap.ptr_to_raw(bi_ptr) as *mut BigIntCell;
        (*bc).ept_handle = orig_str_h; // STRING handle in BIGINT cell -> MUST reject!
    }
    let bi_val = ibex_vm::bigint::read_bigint(&vm, bi_ptr);
    assert!(bi_val.limbs.is_empty());

    // 5. Verify ArrayBufferCell & TypedArrayCell contain NO raw pointers (handle-only layout check):
    assert_eq!(core::mem::size_of::<ArrayBufferCell>(), 32);
    assert_eq!(core::mem::size_of::<TypedArrayCell>(), 40);
    assert_eq!(core::mem::size_of::<StringExternalCell>(), 32);
    assert_eq!(core::mem::size_of::<BigIntCell>(), 24);

    // 6. Forge out-of-range ClosureCell fn_id and verify C dispatch fails cleanly without OOB vm->funcs read:
    let fn_ptr = vm.get_global("extFn").as_ptr().unwrap();
    unsafe {
        let hdr = vm.heap.ptr_to_raw(fn_ptr) as *mut ibex_heap::CellHeader;
        (*hdr).extra = 0x7fff_0000;
    }
    let call_forged =
        ibex_compile::compile_source("extFn();", &ibex_compile::CompileOptions::default()).unwrap();
    let err = vm.run_module(call_forged);
    assert!(
        err.is_err(),
        "forged out-of-range ClosureCell fn_id MUST fail closed instead of OOB reading vm->funcs"
    );
}

#[test]
fn llp0015_t2_kernel_vector_accounting_bounds_microtasks_and_regexp_cache() {
    // 1. Unbounded queueMicrotask growth MUST hit T2 Heap::charge_aux OOM cleanly under a 4 MiB cap.
    let cfg = VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    let src_mt = r#"
        const noop = () => {};
        for (let i = 0; i < 300000; i++) {
            queueMicrotask(noop);
        }
    "#;
    let ibc_mt =
        ibex_compile::compile_source(src_mt, &ibex_compile::CompileOptions::default()).unwrap();
    let res_mt = vm.run_module(ibc_mt);
    assert!(
        res_mt.is_err() || vm.heap.is_poisoned(),
        "300k microtasks under 4 MiB cap MUST fail closed via T2 kernel vector accounting"
    );

    // 2. Unbounded unique RegExp compilation MUST hit T2 Heap::charge_aux OOM cleanly under a 4 MiB cap.
    let cfg2 = VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        ..VmConfig::default()
    };
    let mut vm2 = Vm::new(cfg2).unwrap();
    let src_re = r#"
        let hits = 0;
        for (let i = 0; i < 10000; i++) {
            const r = new RegExp("prefix_" + i + "_[a-z0-9]{1,8}_" + "x".repeat(64));
            if (r.test("prefix_0_a_")) hits++;
        }
    "#;
    let ibc_re =
        ibex_compile::compile_source(src_re, &ibex_compile::CompileOptions::default()).unwrap();
    let res_re = vm2.run_module(ibc_re);
    assert!(
        res_re.is_err() || vm2.heap.is_poisoned(),
        "10k unique RegExps under 4 MiB cap MUST fail closed via T2 RegExpCache accounting"
    );
}

#[test]
fn llp0015_exhaustive_reset_and_locked_down_console_hygiene() {
    let mut vm = Vm::new(VmConfig {
        lockdown: true,
        host_env: ibex_vm::HostEnv::sandboxed(1_700_000_000_000),
        ..VmConfig::default()
    })
    .unwrap();
    let tmpl = vm.capture_realm_template().unwrap();

    // Turn 1: run regex + trigger slow-path counters + call console.log with no sink (silent under lockdown).
    let ibc = ibex_compile::compile_source(
        r#"
            const m = /(foo)(bar)/.exec("foobar");
            console.log("should-be-silent-under-lockdown", m[1]);
            globalThis.__turn1 = m[2];
        "#,
        &ibex_compile::CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    assert!(vm.get_global("__turn1").is_string());
    vm.slow_get_by_id_cnt = 42;
    vm.slow_put_by_id_cnt = 17;

    // Reset from template MUST clear telemetry counters, regex scratch, and transient globals.
    vm.reset_from_template(&tmpl).unwrap();
    assert_eq!(vm.slow_get_by_id_cnt, 0);
    assert_eq!(vm.slow_put_by_id_cnt, 0);
    assert_eq!(vm.slow_new_obj_cnt, 0);
    assert_eq!(vm.slow_call_cnt, 0);
    assert_eq!(vm.slow_budget_cnt, 0);
    assert!(vm.get_global("__turn1").is_undefined());

    // Installing an explicit HostConsole routes console.log even under lockdown.
    let captured = Arc::new(Mutex::new(Vec::<String>::new()));
    let cap_c = captured.clone();
    vm.host_env.console = Some(ibex_vm::HostConsole::new(move |_lvl, msg| {
        cap_c.lock().unwrap().push(msg.to_owned());
    }));
    let ibc2 = ibex_compile::compile_source(
        r#"console.log("routed-via-host-console");"#,
        &ibex_compile::CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc2).unwrap();
    assert_eq!(
        captured.lock().unwrap().as_slice(),
        &["routed-via-host-console"]
    );
}

#[test]
fn llp0015_verus_and_lean_proof_lockstep_parity() {
    // 1. Exact ibex-value constants verified in formal/verus/value_proofs.rs + formal/z3/ieee754_value.smt2.
    assert_eq!(ibex_value::CANONICAL_NAN_BITS, 0x7ff8_0000_0000_0000);
    assert_eq!(ibex_value::FIRST_TAG_BITS, 0xfff9_0000_0000_0000);
    assert_eq!(ibex_value::ETAG_HOST_CAP, 0xfffb_8000_0000_0000);
    assert_eq!(ibex_value::PTAG_OBJECT, 0xfffe_0000_0000_0000);
    assert_eq!(ibex_value::SMI_MIN, -268_435_456);
    assert_eq!(ibex_value::SMI_MAX, 268_435_455);
    assert_eq!(ibex_value::MAX_SMALL_ID, 268_435_455);
    assert!(ibex_value::SmallValue::try_from_f64_smi(-0.0).is_none());
    assert!(ibex_value::SmallValue::try_from_f64_smi(0.0).is_some());

    // 2. Exact ibex-heap EPT constants verified in formal/verus/ept_proofs.rs.
    assert_eq!(ibex_heap::EPT_KIND_EMPTY, 0);
    assert_eq!(ibex_heap::EPT_KIND_STRING, 1);
    assert_eq!(ibex_heap::EPT_KIND_BUFFER, 2);
    assert_eq!(ibex_heap::EPT_KIND_BIGINT, 3);
    assert_eq!(ibex_heap::EPT_ARENA_BIT, 0x8000_0000);

    // 3. Exhaustive 65,536 × 256 (bid, argc) parity check of CallBuiltin allowlist against Verus + Lean spec.
    let mut allowed_ids = 0usize;
    for bid in 0..=u16::MAX {
        let mut any_argc = false;
        for argc in 0..=u8::MAX {
            let verus_spec = match bid {
                14 => argc >= 1,
                16 => argc == 1,
                98 => argc == 2,
                170 => argc <= 2,
                180 => argc == 1,
                256 => argc == 1,
                261 => argc == 2,
                262 => argc == 3,
                400 => argc == 0,
                401..=403 => argc == 2,
                404 => argc == 1,
                405 => argc == 2,
                406 => argc == 1,
                407 => argc >= 1,
                408 => argc == 1 || argc == 2,
                410 => argc == 3,
                411 => argc == 2,
                412 => argc >= 2,
                413 => argc == 3,
                414 => argc == 0,
                415 => argc == 2,
                462 => argc == 0,
                502 | 503 | 549 => argc == 1,
                550 => argc == 2,
                563 => argc == 3,
                565 => argc == 1 || argc == 2,
                568 => argc == 1,
                570 => argc == 1,
                571 => argc == 3,
                572 => argc == 2 || argc == 3,
                574 | 575 => argc == 2,
                _ => false,
            };
            assert_eq!(
                ibex_bc::is_allowed_call_builtin(bid, argc),
                verus_spec,
                "CallBuiltin allowlist drift on bid={bid} argc={argc}"
            );
            any_argc |= verus_spec;
        }
        if any_argc {
            allowed_ids += 1;
        }
    }
    assert_eq!(allowed_ids, 36);

    // 4. CapTableCore pure state machine parity (matches formal/verus/cap_table_proofs.rs).
    let mut core = ibex_vm::cap_table_core::CapTableCore::new();
    core.set_max_caps(2);
    let (h1, t1, new1) = core.try_alloc_slot().unwrap();
    let (h2, t2, new2) = core.try_alloc_slot().unwrap();
    assert!(new1 && new2 && t1 >= 1 && t2 >= 1);
    assert!(core.try_alloc_slot().is_none(), "max_caps ceiling enforced");
    assert!(core.revoke(h1));
    assert!(!core.is_valid(h1) && core.is_valid(h2));
    core.begin_gc_mark();
    core.mark_live(h2.slot, t2);
    let swept = core.sweep_unmarked_with(|_| {});
    assert_eq!(swept, 1);
    let (h3, _, new3) = core.try_alloc_slot().unwrap();
    assert!(!new3 && h3.slot == h1.slot && h3.generation > h1.generation);
    assert!(!core.is_valid(h1) && core.is_valid(h3));
    assert_eq!(
        core.authorize_invoke(h3.slot, ibex_vm::CapTable::gen_tag(h3.generation)),
        Some(h3)
    );
    assert_eq!(
        core.authorize_invoke(h3.slot, ibex_vm::CapTable::gen_tag(h1.generation)),
        None
    );
    core.revoke_all();
    assert!(!core.is_valid(h2) && !core.is_valid(h3));
    assert_eq!(
        core.authorize_invoke(h3.slot, ibex_vm::CapTable::gen_tag(h3.generation)),
        None
    );
    // clear() bumps epoch, invalidates all handles, and advances active slot generations:
    core.clear();
    assert_eq!(core.live_count(), 0);
    // bind_prelude_meta enforces generation 1..=65_535, slot < max_caps, and no duplicate live slot:
    assert!(
        core.bind_prelude_meta(ibex_vm::CapSlot {
            slot: 0,
            generation: 0
        })
        .is_err()
    );
    assert!(
        core.bind_prelude_meta(ibex_vm::CapSlot {
            slot: 0,
            generation: 65_536
        })
        .is_err()
    );
    assert!(
        core.bind_prelude_meta(ibex_vm::CapSlot {
            slot: 2,
            generation: 1
        })
        .is_err()
    );
    let p0 = ibex_vm::CapSlot {
        slot: 0,
        generation: 7,
    };
    assert!(core.bind_prelude_meta(p0).is_ok());
    assert!(core.is_valid(p0));
    assert!(
        core.bind_prelude_meta(p0).is_err(),
        "duplicate live slot must be rejected"
    );
}

#[test]
fn llp0015_m6_local_short_borrow_and_vm_scratch_pilot() {
    // 1. VmScratch charges Heap::charge_aux, rejects OOM, and releases cleanly.
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        ..VmConfig::default()
    })
    .unwrap();
    let before = vm.heap.charged_bytes();
    let mut scratch =
        ibex_vm::root::VmScratch::<u64>::try_with_capacity(&mut vm.heap, 1024).unwrap();
    assert!(vm.heap.charged_bytes() >= before + 1024 * 8);
    for i in 0..1024u64 {
        scratch.try_push(&mut vm.heap, i).unwrap();
    }
    // Attempting a huge scratch allocation exceeding 4 MiB cap MUST fail closed with OutOfMemory.
    assert!(ibex_vm::root::VmScratch::<u64>::try_with_capacity(&mut vm.heap, 2_000_000).is_err());
    scratch.release(&mut vm.heap);
    assert_eq!(vm.heap.charged_bytes(), before);

    // 2. Exercise all 3 piloted modules (Object.fromEntries, JSON.parse reviver, Array.prototype.sort)
    //    including throwing comparator cleanup so VmScratch releases charged_bytes even on throw.
    let src = r#"
        const entries = [];
        for (let i = 0; i < 64; i++) entries.push(["k" + i, i]);
        const obj = Object.fromEntries(entries);
        const parsed = JSON.parse('{"a":1,"b":{"c":2,"d":[3,4]}}', (k, v) =>
            typeof v === "number" ? v * 10 : v
        );
        const arr = [5, 1, 4, 2, 3];
        arr.sort((a, b) => a - b);
        let sortThrew = false;
        try {
            [3, 2, 1].sort(() => { throw new Error("boom"); });
        } catch (e) {
            sortThrew = e.message === "boom";
        }
        globalThis.__m6_ok =
            obj.k63 === 63 &&
            parsed.a === 10 &&
            parsed.b.c === 20 &&
            parsed.b.d[1] === 40 &&
            arr.join(",") === "1,2,3,4,5" &&
            sortThrew;
    "#;
    let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("__m6_ok"), Value::TRUE);
}

#[test]
fn llp0015_t2_aux_accounting_is_o1_on_bind_heavy_workloads() {
    // Regression for P1-2: holding thousands of bound functions MUST NOT make subsequent allocations quadratic.
    assert_eq!(ibex_heap::EPT_INDEX_MASK, 0x007f_ffff);
    assert_eq!(ibex_heap::EPT_GEN_SHIFT, 23);
    assert_eq!(ibex_heap::EPT_GEN_MASK, 0xff);
    assert_eq!(ibex_heap::EPT_FLAG_BORROWED, 1 << 8);

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let t0 = std::time::Instant::now();
    let src = r#"
        function f(a, b, c) { return a + b + c; }
        const fns = [];
        for (let i = 0; i < 4000; i++) fns.push(f.bind(null, i, 1));
        let sum = 0;
        for (let i = 0; i < 4000; i++) {
            const obj = { x: i };
            sum += obj.x;
        }
        globalThis.__bind_o1_ok = (fns.length === 4000 && fns[10](2) === 13 && sum === 7998000);
    "#;
    let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let elapsed_ms = t0.elapsed().as_millis();
    assert_eq!(vm.get_global("__bind_o1_ok"), Value::TRUE);
    if !vm.heap.gc_stress {
        assert!(
            elapsed_ms < 2000,
            "bind-heavy allocation workload should stay O(1) per alloc (took {elapsed_ms}ms)"
        );
    }
}

#[test]
fn llp0015_m6_rootscope_expansion_no_leaks_on_throw() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let baseline_handles = vm.roots.handles.len();
    let src = r#"
        let caught = 0;

        // 1. JSON.stringify fast path on throwing Proxy (array + object traps).
        const arrProxy = new Proxy([1, 2], {
            get(t, k) {
                if (k === "1") throw new Error("proxy-arr-get");
                return t[k];
            }
        });
        try { JSON.stringify(arrProxy); } catch (e) { if (e.message === "proxy-arr-get") caught++; }

        const objProxy = new Proxy({ a: 1, b: 2 }, {
            get(t, k) {
                if (k === "b") throw new Error("proxy-obj-get");
                return t[k];
            }
        });
        try { JSON.stringify(objProxy); } catch (e) { if (e.message === "proxy-obj-get") caught++; }

        // 2. JSON.stringify general path (indent + replacer allowlist + replacer fn) on throwing traps.
        try { JSON.stringify(arrProxy, null, 2); } catch (e) { if (e.message === "proxy-arr-get") caught++; }
        try { JSON.stringify(objProxy, ["a", "b"], "  "); } catch (e) { if (e.message === "proxy-obj-get") caught++; }
        try {
            JSON.stringify({ x: 1, y: 2 }, (k, v) => {
                if (k === "y") throw new Error("replacer-boom");
                return v;
            }, 2);
        } catch (e) { if (e.message === "replacer-boom") caught++; }

        // 3. Proxy ownKeys error paths (duplicate, non-string, non-extensible extra).
        const dupP = new Proxy({}, { ownKeys() { return ["a", "a"]; } });
        try { Reflect.ownKeys(dupP); } catch (e) { if (e instanceof TypeError) caught++; }

        const badP = new Proxy({}, { ownKeys() { return [123]; } });
        try { Reflect.ownKeys(badP); } catch (e) { if (e instanceof TypeError) caught++; }

        const sealed = Object.preventExtensions({ a: 1 });
        const extraP = new Proxy(sealed, { ownKeys() { return ["a", "b"]; } });
        try { Reflect.ownKeys(extraP); } catch (e) { if (e instanceof TypeError) caught++; }

        // 4. DataView ctor / get / set throwing during offset/value coercion.
        const ab = new ArrayBuffer(16);
        const dv = new DataView(ab);
        const badOff = { valueOf() { throw new Error("dv-off"); } };
        try { new DataView(ab, badOff); } catch (e) { if (e.message === "dv-off") caught++; }
        try { dv.getInt32(badOff, true); } catch (e) { if (e.message === "dv-off") caught++; }
        try { dv.setInt32(0, badOff, true); } catch (e) { if (e.message === "dv-off") caught++; }

        // Happy paths across all three migrated modules.
        const rev = Proxy.revocable({ k: 42 }, {});
        const okRev = rev.proxy.k === 42;
        rev.revoke();
        dv.setInt32(4, 0x12345678, true);
        const okDv = dv.getInt32(4, true) === 0x12345678;
        const okJson = JSON.stringify({ a: 1, b: [2, 3] }, ["a", "b"], 2).includes('"a": 1');

        globalThis.__m6_exp_ok = (caught === 11 && okRev && okDv && okJson);
    "#;
    let ibc = ibex_compile::compile_source(src, &ibex_compile::CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    assert_eq!(vm.get_global("__m6_exp_ok"), Value::TRUE);
    assert_eq!(
        vm.roots.handles.len(),
        baseline_handles,
        "root handle stack must not leak after throwing Proxy / JSON.stringify / DataView traps"
    );
}
