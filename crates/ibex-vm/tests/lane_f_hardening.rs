//! Regression tests for Lane F VM & runtime hardening:
//! - Issue 2: Native callback GC reclamation & snapshot consistency
//! - Issue 3: Exact compact call-site exception unwinding boundaries (3/4/5/6-byte calls)
//! - Issue 4: Multi-module closure identity across sequential loads and snapshots

use ibex_bc::{Emitter, ExceptionHandler, FuncBuild, ModuleBuilder, Opcode};
use ibex_heap::{DEFAULT_MAX_HEAP_BYTES, ElementsKind};
use ibex_value::Value;
use ibex_vm::vm::IterKind;
use ibex_vm::{Vm, VmConfig, collections, object, save_snapshot};

#[derive(Copy, Clone, Debug)]
enum CallOpKind {
    Call0,     // 3 bytes: op, dst, fn
    Call,      // 4 bytes: op, dst, fn, argc
    Call1,     // 4 bytes: op, dst, fn, a0
    Construct, // 4 bytes: op, dst, fn, argc
    Call2,     // 5 bytes: op, dst, fn, a0, a1
    Call3,     // 6 bytes: op, dst, fn, a0, a1, a2
    CallProp0, // 6 bytes: op, dst, obj, str_id:u16, ic:u8
}

/// Helper to emit raw bytecode for all 7 call forms so exact instruction lengths (3/4/5/6) are asserted.
fn run_unwind_case(kind: CallOpKind, mode: &str) -> Result<Value, String> {
    let mut mb = ModuleBuilder::new();
    let s_thrower = mb.intern_string("thrower");
    let s_main = mb.intern_string("main");
    let s_m = mb.intern_string("m");

    let mut et = Emitter::new();
    et.emit_u8_i8(Opcode::LoadI8, 0, 77);
    et.emit_u8(Opcode::Throw, 0);
    let thrower_id = mb.add_function(FuncBuild {
        name_str: s_thrower,
        num_regs: 2,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: et.finish(),
        handlers: vec![],
    });

    let mut em = Emitter::new();
    em.emit_u8_u16_u8(Opcode::NewClosure, 0, thrower_id, 0);
    em.emit_u8_u8(Opcode::NewObject, 1, 2);
    em.emit_u8_u16_u8_u8(Opcode::PutById, 1, s_m as u16, 0, 0);
    em.emit_u8_i8(Opcode::LoadI8, 2, 1);
    em.emit_u8_i8(Opcode::LoadI8, 3, 2);
    em.emit_u8_i8(Opcode::LoadI8, 4, 3);
    em.emit_u8_u8(Opcode::Mov, 5, 0);
    em.emit_u8_i8(Opcode::LoadI8, 6, 10);

    let mut code = em.finish();
    let call_pc = code.len() as u32;
    let expected_len: u32 = match kind {
        CallOpKind::Call0 => {
            code.extend_from_slice(&[Opcode::Call0 as u8, 7, 0]);
            3
        }
        CallOpKind::Call => {
            code.extend_from_slice(&[Opcode::Call as u8, 7, 5, 1]);
            4
        }
        CallOpKind::Call1 => {
            code.extend_from_slice(&[Opcode::Call1 as u8, 7, 0, 2]);
            4
        }
        CallOpKind::Construct => {
            code.extend_from_slice(&[Opcode::Construct as u8, 7, 5, 1]);
            4
        }
        CallOpKind::Call2 => {
            code.extend_from_slice(&[Opcode::Call2 as u8, 7, 0, 2, 3]);
            5
        }
        CallOpKind::Call3 => {
            code.extend_from_slice(&[Opcode::Call3 as u8, 7, 0, 2, 3, 4]);
            6
        }
        CallOpKind::CallProp0 => {
            let sid = (s_m as u16).to_le_bytes();
            code.extend_from_slice(&[Opcode::CallProp0 as u8, 7, 1, sid[0], sid[1], 1]);
            6
        }
    };
    let after_pc = code.len() as u32;
    assert_eq!(after_pc - call_pc, expected_len, "unexpected byte length for {kind:?}");

    // Normal return 0
    code.extend_from_slice(&[Opcode::LoadI8 as u8, 7, 0]);
    code.extend_from_slice(&[Opcode::Ret as u8, 7]);
    let catch_pc = code.len() as u32;
    // Catch handler: return 99
    code.extend_from_slice(&[Opcode::LoadI8 as u8, 7, 99]);
    code.extend_from_slice(&[Opcode::Ret as u8, 7]);
    let end_pc = code.len() as u32;

    let handlers = match mode {
        // Exact [call_pc, after_pc) must catch!
        "exact" => vec![ExceptionHandler {
            try_start: call_pc,
            try_end: after_pc,
            handler_pc: catch_pc,
            exc_reg: 8,
            pad: 0,
        }],
        // Range ending right before call_pc must NOT catch!
        "ends_before" => vec![ExceptionHandler {
            try_start: 0,
            try_end: call_pc,
            handler_pc: catch_pc,
            exc_reg: 8,
            pad: 0,
        }],
        // Range starting right at after_pc must NOT catch!
        "starts_after" => vec![ExceptionHandler {
            try_start: after_pc,
            try_end: end_pc,
            handler_pc: catch_pc,
            exc_reg: 8,
            pad: 0,
        }],
        _ => unreachable!(),
    };

    let main_id = mb.add_function(FuncBuild {
        name_str: s_main,
        num_regs: 10,
        num_params: 0,
        num_ics: 2,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers,
    });
    mb.set_entry(main_id as u32);
    let ibc = mb.finish();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).map_err(|e| format!("{e:?}"))
}

#[test]
fn compact_call_unwinding_exact_boundaries() {
    let kinds = [
        CallOpKind::Call0,
        CallOpKind::Call,
        CallOpKind::Call1,
        CallOpKind::Construct,
        CallOpKind::Call2,
        CallOpKind::Call3,
        CallOpKind::CallProp0,
    ];
    for kind in kinds {
        let caught = run_unwind_case(kind, "exact")
            .unwrap_or_else(|e| panic!("{kind:?} exact range should catch, got err: {e}"));
        assert_eq!(caught.as_f64(), Some(99.0), "{kind:?} exact range did not jump to catch");

        let before = run_unwind_case(kind, "ends_before");
        assert!(
            before.is_err(),
            "{kind:?} range ending at call_pc must NOT catch, got {before:?}"
        );

        let after = run_unwind_case(kind, "starts_after");
        assert!(
            after.is_err(),
            "{kind:?} range starting at after_pc must NOT catch, got {after:?}"
        );
    }
}

#[test]
fn native_callback_gc_reclamation_and_snapshot() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // Allocate 25 discarded iterators and 15 discarded revocable proxies.
    for i in 0..25 {
        let arr = object::alloc_array(&mut vm, 2, ElementsKind::PackedValues).unwrap();
        let r = vm.push_root(Value::from_object(arr));
        object::array_push(&mut vm, arr, Value::from_f64(i as f64)).unwrap();
        let arr_live = vm.root_at(r);
        let _discarded_iter = collections::make_iterator_obj(&mut vm, IterKind::ArrayValues, arr_live).unwrap();
        vm.pop_roots(r);
    }
    for _ in 0..15 {
        let op = vm.roots.intrinsics.object_proto;
        let t = object::alloc_object_with_proto(&mut vm, op, 2).unwrap();
        let rt = vm.push_root(Value::from_object(t));
        let h = object::alloc_object_with_proto(&mut vm, op, 2).unwrap();
        let t_live = vm.root_at(rt);
        let _discarded_rev = collections::builtin_proxy_revocable(&mut vm, &[t_live, Value::from_object(h)]).unwrap();
        vm.pop_roots(rt);
    }

    // Create 1 surviving partially-consumed iterator rooted on globalThis.
    let live_arr = object::alloc_array(&mut vm, 2, ElementsKind::PackedValues).unwrap();
    let r_la = vm.push_root(Value::from_object(live_arr));
    let p1 = vm.root_at(r_la).as_ptr().unwrap();
    object::array_push(&mut vm, p1, Value::from_f64(10.0)).unwrap();
    let p2 = vm.root_at(r_la).as_ptr().unwrap();
    object::array_push(&mut vm, p2, Value::from_f64(20.0)).unwrap();
    let la_live = vm.root_at(r_la);
    let live_iter = collections::make_iterator_obj(&mut vm, IterKind::ArrayValues, la_live).unwrap();
    vm.pop_roots(r_la);
    vm.set_global("liveIter", live_iter).unwrap();

    // Advance liveIter once so index == 1.
    let a_next = vm.roots.atoms.intern("next");
    let next_fn = object::get_prop_by_atom(&mut vm, live_iter, a_next);
    let step1 = vm.call_value(next_fn, live_iter, &[]).unwrap();
    let a_value = vm.roots.atoms.intern("value");
    assert_eq!(object::get_prop_by_atom(&mut vm, step1, a_value).as_f64(), Some(10.0));

    // Create 1 surviving revocable proxy pair rooted on globalThis.
    let op = vm.roots.intrinsics.object_proto;
    let pt = object::alloc_object_with_proto(&mut vm, op, 2).unwrap();
    let rpt = vm.push_root(Value::from_object(pt));
    let ph = object::alloc_object_with_proto(&mut vm, op, 2).unwrap();
    let pt_live = vm.root_at(rpt);
    let live_rev = collections::builtin_proxy_revocable(&mut vm, &[pt_live, Value::from_object(ph)]).unwrap();
    vm.pop_roots(rpt);
    vm.set_global("liveRev", live_rev).unwrap();

    // Before major GC, bound_callbacks holds all 42 entries.
    assert!(
        vm.roots.bound_callbacks.len() >= 42,
        "expected >=42 callbacks before GC, got {}",
        vm.roots.bound_callbacks.len()
    );

    // save_snapshot triggers major GC; discarded callbacks must be reclaimed down to the 2 live ones!
    let snap = save_snapshot(&mut vm).unwrap();
    assert_eq!(
        vm.roots.bound_callbacks.len(),
        2,
        "expected exactly 2 surviving callbacks after major GC, got {}",
        vm.roots.bound_callbacks.len()
    );

    // Restore snapshot in a fresh VM and verify surviving callbacks still work.
    let mut vm2 = Vm::from_snapshot(&snap, DEFAULT_MAX_HEAP_BYTES).unwrap();
    assert_eq!(vm2.roots.bound_callbacks.len(), 2);

    let it2 = vm2.get_global("liveIter");
    let a_next2 = vm2.roots.atoms.intern("next");
    let nf2 = object::get_prop_by_atom(&mut vm2, it2, a_next2);
    let step2 = vm2.call_value(nf2, it2, &[]).unwrap();
    let a_val2 = vm2.roots.atoms.intern("value");
    let a_done2 = vm2.roots.atoms.intern("done");
    assert_eq!(object::get_prop_by_atom(&mut vm2, step2, a_val2).as_f64(), Some(20.0));
    assert_eq!(object::get_prop_by_atom(&mut vm2, step2, a_done2), Value::FALSE);

    let step3 = vm2.call_value(nf2, it2, &[]).unwrap();
    assert_eq!(object::get_prop_by_atom(&mut vm2, step3, a_done2), Value::TRUE);

    // Revoking liveRev must still revoke its proxy.
    let rev2 = vm2.get_global("liveRev");
    let a_revoke = vm2.roots.atoms.intern("revoke");
    let a_proxy = vm2.roots.atoms.intern("proxy");
    let rev_fn = object::get_prop_by_atom(&mut vm2, rev2, a_revoke);
    let px = object::get_prop_by_atom(&mut vm2, rev2, a_proxy);
    vm2.call_value(rev_fn, rev2, &[]).unwrap();
    let a_x = vm2.roots.atoms.intern("x");
    assert!(object::get_prop_result(&mut vm2, px, a_x, None).is_err());
}

fn build_module_defining_global_fn(fn_name: &str, ret_val: i8, helper_ret: i8) -> Vec<u8> {
    let mut mb = ModuleBuilder::new();
    let s_helper = mb.intern_string("helper");
    let s_export = mb.intern_string(fn_name);
    let s_main = mb.intern_string("main");

    // fn 0: helper() -> helper_ret
    let mut eh = Emitter::new();
    eh.emit_u8_i8(Opcode::LoadI8, 0, helper_ret);
    eh.emit_u8(Opcode::Ret, 0);
    let helper_id = mb.add_function(FuncBuild {
        name_str: s_helper,
        num_regs: 2,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: eh.finish(),
        handlers: vec![],
    });

    // fn 1: exported() -> calls own module's helper() + ret_val
    let mut ef = Emitter::new();
    ef.emit_u8_u16_u8(Opcode::NewClosure, 0, helper_id, 0);
    ef.emit_u8_u8(Opcode::Call0, 1, 0);
    ef.emit_u8_i8(Opcode::LoadI8, 2, ret_val);
    ef.emit_u8_u8_u8(Opcode::AddN, 3, 1, 2);
    ef.emit_u8(Opcode::Ret, 3);
    let export_id = mb.add_function(FuncBuild {
        name_str: s_export,
        num_regs: 4,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: ef.finish(),
        handlers: vec![],
    });

    // fn 2: main -> globalThis[fn_name] = exported
    let mut em = Emitter::new();
    em.emit_u8_u16_u8(Opcode::NewClosure, 0, export_id, 0);
    em.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_export as u16, 0);
    em.emit_u8(Opcode::Ret, 0);
    let main_id = mb.add_function(FuncBuild {
        name_str: s_main,
        num_regs: 2,
        num_params: 0,
        num_ics: 1,
        num_upvalues: 0,
        flags: 0,
        code: em.finish(),
        handlers: vec![],
    });
    mb.set_entry(main_id as u32);
    mb.finish()
}

#[test]
fn module_closure_identity_sequential_and_snapshot() {
    let mod_a = build_module_defining_global_fn("a", 1, 10); // a() => 10 + 1 = 11
    let mod_b = build_module_defining_global_fn("b", 2, 20); // b() => 20 + 2 = 22

    // 1. Sequential loads in a single VM
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(mod_a.clone()).unwrap();
    let snap_a = save_snapshot(&mut vm).unwrap();

    vm.run_module(mod_b.clone()).unwrap();
    let fn_a = vm.get_global("a");
    let fn_b = vm.get_global("b");
    assert_eq!(vm.call_value(fn_a, Value::UNDEFINED, &[]).unwrap().as_f64(), Some(11.0));
    assert_eq!(vm.call_value(fn_b, Value::UNDEFINED, &[]).unwrap().as_f64(), Some(22.0));
    // Re-calling a() after b() must still invoke module A's helper (10 + 1 = 11, not 20 + 1 = 21!).
    assert_eq!(vm.call_value(fn_a, Value::UNDEFINED, &[]).unwrap().as_f64(), Some(11.0));

    // 2. Restore snapshot of A, then load B
    let mut vm2 = Vm::from_snapshot(&snap_a, DEFAULT_MAX_HEAP_BYTES).unwrap();
    vm2.run_module(mod_b).unwrap();
    let fn_a2 = vm2.get_global("a");
    let fn_b2 = vm2.get_global("b");
    assert_eq!(vm2.call_value(fn_a2, Value::UNDEFINED, &[]).unwrap().as_f64(), Some(11.0));
    assert_eq!(vm2.call_value(fn_b2, Value::UNDEFINED, &[]).unwrap().as_f64(), Some(22.0));

    // 3. Save multi-module snapshot containing both A and B, restore in a third VM
    let snap_ab = save_snapshot(&mut vm2).unwrap();
    let mut vm3 = Vm::from_snapshot(&snap_ab, DEFAULT_MAX_HEAP_BYTES).unwrap();
    let fn_a3 = vm3.get_global("a");
    let fn_b3 = vm3.get_global("b");
    assert_eq!(vm3.call_value(fn_a3, Value::UNDEFINED, &[]).unwrap().as_f64(), Some(11.0));
    assert_eq!(vm3.call_value(fn_b3, Value::UNDEFINED, &[]).unwrap().as_f64(), Some(22.0));
}
