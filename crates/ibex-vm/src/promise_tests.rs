use super::*;
use crate::vm::VmConfig;
use ibex_bc::{Emitter, FuncBuild, ModuleBuilder, Opcode};

fn promise_state_and_val(vm: &Vm, p: Value) -> (u16, Value) {
    let ptr = p.as_ptr().unwrap();
    let (st, sv) = unsafe {
        let cell = &*(vm.heap.ptr_to_raw(ptr) as *const PromiseCell);
        (cell.header.aux(), cell.result)
    };
    (st, vm.unpack_small_value(sv))
}

#[test]
fn promise_thenable_enqueues_async_and_preserves_one_shot() {
    // Build a module with a thenable `{ then(res, rej) { order = order + "T"; res(3); res(99); rej(88); throw 77; } }`.
    let mut mb = ModuleBuilder::new();
    let s_main = mb.intern_string("main");
    let s_then_name = mb.intern_string("then");
    let s_then = s_then_name as u16;
    let s_order = mb.intern_string("order") as u16;
    let s_out_order = mb.intern_string("outOrder") as u16;
    let s_out_val = mb.intern_string("outVal") as u16;
    let s_t = mb.intern_string("T");
    let s_s = mb.intern_string("S");
    let s_empty = mb.intern_string("");
    let s_promise = mb.intern_string("Promise") as u16;
    let s_resolve = mb.intern_string("resolve") as u16;
    let s_on_ful = mb.intern_string("onFul");

    // fn#0: then(res, rej)
    let mut e_then = Emitter::new();
    e_then.emit_u8_u16_u8(Opcode::GetGlobalById, 2, s_order, 0);
    e_then.emit_u8_u32(Opcode::LoadStr, 3, s_t);
    e_then.emit_u8_u8_u8(Opcode::Add, 2, 2, 3);
    e_then.emit_u8_u16_u8(Opcode::PutGlobalById, 2, s_order, 1);
    e_then.emit_u8_i32(Opcode::LoadI32, 3, 3);
    e_then.emit_u8_u8_u8(Opcode::Call1, 4, 0, 3); // res(3)
    e_then.emit_u8_i32(Opcode::LoadI32, 3, 99);
    e_then.emit_u8_u8_u8(Opcode::Call1, 4, 0, 3); // res(99) — ignored!
    e_then.emit_u8_i32(Opcode::LoadI32, 3, 88);
    e_then.emit_u8_u8_u8(Opcode::Call1, 4, 1, 3); // rej(88) — ignored!
    e_then.emit_u8_i32(Opcode::LoadI32, 3, 77);
    e_then.emit_u8(Opcode::Throw, 3); // throw 77 — ignored because already resolved!
    let f_then = mb.add_function(FuncBuild {
        name_str: s_then_name,
        num_regs: 5,
        num_params: 2,
        num_ics: 2,
        num_upvalues: 0,
        flags: 0,
        code: e_then.finish(),
        handlers: vec![],
    });

    // fn#1: onFul(v) { outOrder = order; outVal = v; }
    let mut e_ful = Emitter::new();
    e_ful.emit_u8_u16_u8(Opcode::GetGlobalById, 1, s_order, 0);
    e_ful.emit_u8_u16_u8(Opcode::PutGlobalById, 1, s_out_order, 1);
    e_ful.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_out_val, 2);
    e_ful.emit_u8(Opcode::LoadUndef, 0);
    e_ful.emit_u8(Opcode::Ret, 0);
    let f_ful = mb.add_function(FuncBuild {
        name_str: s_on_ful,
        num_regs: 2,
        num_params: 1,
        num_ics: 3,
        num_upvalues: 0,
        flags: 0,
        code: e_ful.finish(),
        handlers: vec![],
    });

    // main: order = ""; t = { then: f_then }; Promise.resolve(t).then(f_ful); order += "S";
    let mut em = Emitter::new();
    em.emit_u8_u32(Opcode::LoadStr, 0, s_empty);
    em.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_order, 0);
    em.emit_u8_u8(Opcode::NewObject, 1, 2);
    em.emit_u8_u16_u8(Opcode::NewClosure, 2, f_then, 0);
    em.emit_u8_u8_u16_u8(Opcode::PutById, 1, 2, s_then, 1);
    // r3 = Promise, Call base=4: [r4=Promise.resolve, r5=Promise, r6=t] -> r7
    em.emit_u8_u16_u8(Opcode::GetGlobalById, 5, s_promise, 2);
    em.emit_u8_u8_u16_u8(Opcode::GetById, 4, 5, s_resolve, 3);
    em.emit_u8_u8(Opcode::Mov, 6, 1);
    em.emit_u8_u8_u8(Opcode::Call, 7, 4, 1);
    // Call base=4: [r4=r7.then, r5=r7, r6=f_ful] -> r8
    em.emit_u8_u8(Opcode::Mov, 5, 7);
    em.emit_u8_u8_u16_u8(Opcode::GetById, 4, 5, s_then, 4);
    em.emit_u8_u16_u8(Opcode::NewClosure, 6, f_ful, 0);
    em.emit_u8_u8_u8(Opcode::Call, 8, 4, 1);
    em.emit_u8_u16_u8(Opcode::GetGlobalById, 0, s_order, 5);
    em.emit_u8_u32(Opcode::LoadStr, 2, s_s);
    em.emit_u8_u8_u8(Opcode::Add, 0, 0, 2);
    em.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_order, 6);
    em.emit_u8(Opcode::LoadUndef, 0);
    em.emit_u8(Opcode::Ret, 0);
    let f_main = mb.add_function(FuncBuild {
        name_str: s_main,
        num_regs: 9,
        num_params: 0,
        num_ics: 7,
        num_upvalues: 0,
        flags: 0,
        code: em.finish(),
        handlers: vec![],
    });
    mb.set_entry(f_main as u32);

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(mb.finish()).unwrap();
    let out_order = vm.get_global("outOrder");
    assert_eq!(vm.format_value(out_order), "ST");
    assert_eq!(vm.get_global("outVal").as_f64(), Some(3.0));
}

#[test]
fn promise_executor_throw_consumed_and_respects_prior_resolve() {
    let mut mb = ModuleBuilder::new();
    let s_main = mb.intern_string("main");
    let s_exec1 = mb.intern_string("exec1");
    let s_exec2 = mb.intern_string("exec2");
    let s_cb = mb.intern_string("cb");
    let s_promise = mb.intern_string("Promise") as u16;
    let s_catch = mb.intern_string("catch") as u16;
    let s_then = mb.intern_string("then") as u16;
    let s_wr = mb.intern_string("withResolvers") as u16;
    let s_p = mb.intern_string("promise") as u16;
    let s_res = mb.intern_string("resolve") as u16;
    let s_caught = mb.intern_string("caught") as u16;
    let s_ok = mb.intern_string("ok") as u16;
    let s_err = mb.intern_string("err") as u16;
    let s_r = mb.intern_string("r") as u16;

    // fn#0: () => { throw 9; }
    let mut e0 = Emitter::new();
    e0.emit_u8_i32(Opcode::LoadI32, 0, 9);
    e0.emit_u8(Opcode::Throw, 0);
    let f_throw = mb.add_function(FuncBuild {
        name_str: s_exec1,
        num_regs: 2,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: e0.finish(),
        handlers: vec![],
    });

    // fn#1: (e) => { globalThis.caught = e; }
    let mut e1 = Emitter::new();
    e1.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_caught, 0);
    e1.emit_u8(Opcode::LoadUndef, 0);
    e1.emit_u8(Opcode::Ret, 0);
    let f_catch = mb.add_function(FuncBuild {
        name_str: s_cb,
        num_regs: 2,
        num_params: 1,
        num_ics: 1,
        num_upvalues: 0,
        flags: 0,
        code: e1.finish(),
        handlers: vec![],
    });

    // fn#2: (resolve) => { resolve(r.promise); throw 9; }
    let mut e2 = Emitter::new();
    e2.emit_u8_u16_u8(Opcode::GetGlobalById, 2, s_r, 0);
    e2.emit_u8_u8_u16_u8(Opcode::GetById, 3, 2, s_p, 1);
    e2.emit_u8_u8_u8(Opcode::Call1, 4, 0, 3);
    e2.emit_u8_i32(Opcode::LoadI32, 3, 9);
    e2.emit_u8(Opcode::Throw, 3);
    let f_res_then_throw = mb.add_function(FuncBuild {
        name_str: s_exec2,
        num_regs: 5,
        num_params: 1,
        num_ics: 2,
        num_upvalues: 0,
        flags: 0,
        code: e2.finish(),
        handlers: vec![],
    });

    // fn#3: (v) => { globalThis.ok = v; }
    let mut e3 = Emitter::new();
    e3.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_ok, 0);
    e3.emit_u8(Opcode::LoadUndef, 0);
    e3.emit_u8(Opcode::Ret, 0);
    let f_ok = mb.add_function(FuncBuild {
        name_str: s_cb,
        num_regs: 2,
        num_params: 1,
        num_ics: 1,
        num_upvalues: 0,
        flags: 0,
        code: e3.finish(),
        handlers: vec![],
    });

    // fn#4: (e) => { globalThis.err = e; }
    let mut e4 = Emitter::new();
    e4.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_err, 0);
    e4.emit_u8(Opcode::LoadUndef, 0);
    e4.emit_u8(Opcode::Ret, 0);
    let f_err = mb.add_function(FuncBuild {
        name_str: s_cb,
        num_regs: 2,
        num_params: 1,
        num_ics: 1,
        num_upvalues: 0,
        flags: 0,
        code: e4.finish(),
        handlers: vec![],
    });

    // entry:
    //   new Promise(f_throw).catch(f_catch);
    //   r = Promise.withResolvers();
    //   out = new Promise(f_res_then_throw);
    //   out.then(f_ok, f_err);
    //   r.resolve(7);
    let mut em = Emitter::new();
    em.emit_u8_u16_u8(Opcode::GetGlobalById, 0, s_promise, 0);
    em.emit_u8(Opcode::LoadUndef, 1);
    em.emit_u8_u16_u8(Opcode::NewClosure, 2, f_throw, 0);
    em.emit_u8_u8_u8(Opcode::Construct, 3, 0, 1); // r3 = new Promise(f_throw)
    // r3.catch(f_catch): base=10 [r10=r3.catch, r11=r3, r12=f_catch]
    em.emit_u8_u8_u16_u8(Opcode::GetById, 10, 3, s_catch, 1);
    em.emit_u8_u8(Opcode::Mov, 11, 3);
    em.emit_u8_u16_u8(Opcode::NewClosure, 12, f_catch, 0);
    em.emit_u8_u8_u8(Opcode::Call, 5, 10, 1);

    // r6 = Promise.withResolvers()
    em.emit_u8_u8_u16_u8(Opcode::CallProp0, 6, 0, s_wr, 2);
    em.emit_u8_u16_u8(Opcode::PutGlobalById, 6, s_r, 3);
    em.emit_u8_u16_u8(Opcode::NewClosure, 2, f_res_then_throw, 0);
    em.emit_u8_u8_u8(Opcode::Construct, 7, 0, 1); // r7 = new Promise(f_res_then_throw)
    em.emit_u8_u16_u8(Opcode::NewClosure, 8, f_ok, 0);
    em.emit_u8_u16_u8(Opcode::NewClosure, 9, f_err, 0);
    // r7.then(f_ok, f_err): base=10 [r10=r7.then, r11=r7, r12=f_ok, r13=f_err]
    em.emit_u8_u8_u16_u8(Opcode::GetById, 10, 7, s_then, 4);
    em.emit_u8_u8(Opcode::Mov, 11, 7);
    em.emit_u8_u8(Opcode::Mov, 12, 8);
    em.emit_u8_u8(Opcode::Mov, 13, 9);
    em.emit_u8_u8_u8(Opcode::Call, 14, 10, 2);
    // r.resolve(7): base=10 [r10=r.resolve, r11=r, r12=7]
    em.emit_u8_u8_u16_u8(Opcode::GetById, 10, 6, s_res, 5);
    em.emit_u8_u8(Opcode::Mov, 11, 6);
    em.emit_u8_i32(Opcode::LoadI32, 12, 7);
    em.emit_u8_u8_u8(Opcode::Call, 14, 10, 1);
    em.emit_u8(Opcode::LoadUndef, 0);
    em.emit_u8(Opcode::Ret, 0);
    let f_main = mb.add_function(FuncBuild {
        name_str: s_main,
        num_regs: 16,
        num_params: 0,
        num_ics: 6,
        num_upvalues: 0,
        flags: 0,
        code: em.finish(),
        handlers: vec![],
    });
    mb.set_entry(f_main as u32);

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(mb.finish()).unwrap();
    assert_eq!(vm.get_global("caught").as_f64(), Some(9.0));
    assert_eq!(vm.get_global("ok").as_f64(), Some(7.0));
    assert_eq!(vm.get_global("err"), Value::UNDEFINED);
}

#[test]
fn promise_finally_awaits_and_adopts_cleanup_result() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let make_return_fn = |vm: &mut Vm, ret: Value| -> Value {
        let saved = vm.push_root(ret);
        let thunk = alloc_native_fn(vm, BuiltinId::PromiseFinally as u32, "", 1).unwrap();
        let ret_live = vm.root_at(saved);
        let cb_id = vm.register_bound_callback(BoundCallback::BoundFn {
            target: Value::from_object(thunk),
            this_arg: ret_live,
            preset_args: Vec::new(),
        });
        let f = alloc_native_fn(vm, BuiltinId::BoundCallback as u32, "", cb_id).unwrap();
        vm.pop_roots(saved);
        Value::from_object(f)
    };

    // 1. Fulfilled original + rejected cleanup -> rejects with cleanup error!
    let p_orig = builtin_promise_resolve(&mut vm, &[Value::from_f64(2.0)]).unwrap();
    let r_po = vm.push_root(p_orig);
    let cleanup_err = Value::from_string(vm.alloc_str("cleanup").unwrap());
    let p_clean_rej = builtin_promise_reject(&mut vm, &[cleanup_err]).unwrap();
    let fin_fn = make_return_fn(&mut vm, p_clean_rej);
    let po_v = vm.root_at(r_po);
    let out1 = builtin_promise_finally(&mut vm, po_v, &[fin_fn], 0).unwrap();
    let r_out1 = vm.push_root(out1);
    vm.drain_microtasks().unwrap();
    let (st1, v1) = promise_state_and_val(&vm, vm.root_at(r_out1));
    assert_eq!(st1, PROMISE_REJECTED);
    assert_eq!(vm.format_value(v1), "cleanup");
    vm.pop_roots(r_po);

    // 2. Fulfilled original + pending cleanup -> waits, then preserves original 2.
    let pctor = Value::from_object(vm.roots.intrinsics.promise_ctor);
    let wr_ok = builtin_promise_with_resolvers(&mut vm, pctor).unwrap();
    let r_wr = vm.push_root(wr_ok);
    let a_p = vm.roots.atoms.intern("promise");
    let a_res = vm.roots.atoms.intern("resolve");
    let a_rej = vm.roots.atoms.intern("reject");
    let wr_v = vm.root_at(r_wr);
    let pend_p = get_prop_by_atom(&mut vm, wr_v, a_p);
    let fin_wait = make_return_fn(&mut vm, pend_p);
    let r_fw = vm.push_root(fin_wait);
    let p_val = builtin_promise_resolve(&mut vm, &[Value::from_f64(2.0)]).unwrap();
    let fw_v = vm.root_at(r_fw);
    let out2 = builtin_promise_finally(&mut vm, p_val, &[fw_v], 0).unwrap();
    let r_out2 = vm.push_root(out2);
    vm.drain_microtasks().unwrap();
    assert_eq!(promise_state_and_val(&vm, vm.root_at(r_out2)).0, PROMISE_PENDING);
    let wr_v = vm.root_at(r_wr);
    let res_fn = get_prop_by_atom(&mut vm, wr_v, a_res);
    vm.call_value(res_fn, Value::UNDEFINED, &[Value::from_f64(999.0)])
        .unwrap();
    vm.drain_microtasks().unwrap();
    let (st2, v2) = promise_state_and_val(&vm, vm.root_at(r_out2));
    assert_eq!(st2, PROMISE_FULFILLED);
    assert_eq!(v2.as_f64(), Some(2.0));
    vm.pop_roots(r_wr);

    // 3. Rejected original + pending cleanup resolving -> waits, then rejects with original reason!
    let pctor = Value::from_object(vm.roots.intrinsics.promise_ctor);
    let wr_r1 = builtin_promise_with_resolvers(&mut vm, pctor).unwrap();
    let r_wr1 = vm.push_root(wr_r1);
    let wr1_v = vm.root_at(r_wr1);
    let pend_r1 = get_prop_by_atom(&mut vm, wr1_v, a_p);
    let fin_r1 = make_return_fn(&mut vm, pend_r1);
    let r_fr1 = vm.push_root(fin_r1);
    let orig_err = Value::from_string(vm.alloc_str("orig_err").unwrap());
    let p_rej = builtin_promise_reject(&mut vm, &[orig_err]).unwrap();
    let fr1_v = vm.root_at(r_fr1);
    let out3 = builtin_promise_finally(&mut vm, p_rej, &[fr1_v], 0).unwrap();
    let r_out3 = vm.push_root(out3);
    vm.drain_microtasks().unwrap();
    assert_eq!(promise_state_and_val(&vm, vm.root_at(r_out3)).0, PROMISE_PENDING);
    let wr1_v = vm.root_at(r_wr1);
    let res_r1 = get_prop_by_atom(&mut vm, wr1_v, a_res);
    vm.call_value(res_r1, Value::UNDEFINED, &[Value::from_f64(1.0)]).unwrap();
    vm.drain_microtasks().unwrap();
    let (st3, v3) = promise_state_and_val(&vm, vm.root_at(r_out3));
    assert_eq!(st3, PROMISE_REJECTED);
    assert_eq!(vm.format_value(v3), "orig_err");
    vm.pop_roots(r_wr1);

    // 4. Rejected original + pending cleanup rejecting -> waits, then rejects with cleanup reason!
    let pctor = Value::from_object(vm.roots.intrinsics.promise_ctor);
    let wr_r2 = builtin_promise_with_resolvers(&mut vm, pctor).unwrap();
    let r_wr2 = vm.push_root(wr_r2);
    let wr2_v = vm.root_at(r_wr2);
    let pend_r2 = get_prop_by_atom(&mut vm, wr2_v, a_p);
    let fin_r2 = make_return_fn(&mut vm, pend_r2);
    let r_fr2 = vm.push_root(fin_r2);
    let orig_err2 = Value::from_string(vm.alloc_str("orig_err2").unwrap());
    let p_rej2 = builtin_promise_reject(&mut vm, &[orig_err2]).unwrap();
    let fr2_v = vm.root_at(r_fr2);
    let out4 = builtin_promise_finally(&mut vm, p_rej2, &[fr2_v], 0).unwrap();
    let r_out4 = vm.push_root(out4);
    vm.drain_microtasks().unwrap();
    assert_eq!(promise_state_and_val(&vm, vm.root_at(r_out4)).0, PROMISE_PENDING);
    let clean_err2 = Value::from_string(vm.alloc_str("cleanup_err2").unwrap());
    let wr2_v = vm.root_at(r_wr2);
    let rej_r2 = get_prop_by_atom(&mut vm, wr2_v, a_rej);
    vm.call_value(rej_r2, Value::UNDEFINED, &[clean_err2]).unwrap();
    vm.drain_microtasks().unwrap();
    let (st4, v4) = promise_state_and_val(&vm, vm.root_at(r_out4));
    assert_eq!(st4, PROMISE_REJECTED);
    assert_eq!(vm.format_value(v4), "cleanup_err2");
    vm.pop_roots(r_wr2);
}
