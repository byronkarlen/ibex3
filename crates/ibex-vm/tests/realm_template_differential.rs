use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::object::put_own_prop_unchecked;
use ibex_vm::string::heap_string_to_rust;
use ibex_vm::{CapCallback, CapSlot, Vm, VmConfig, VmError};
use std::cell::RefCell;
use std::rc::Rc;

const PRELUDE_MODULE: &str = r#"
globalThis.__buf = new Uint8Array([10, 20, 30, 40]);
globalThis.__state = { count: 0, log: [] };
globalThis.__boundAdd = (function(base) { return base + this.delta; }).bind({ delta: 5 });

globalThis.__runTurn = function(turnId, shouldThrow) {
    // Mutate external ArrayBuffer backing store (must be cleanly reset on next turn!)
    const beforeSum = __buf[0] + __buf[1] + __buf[2] + __buf[3];
    __buf[0] = (turnId * 7) & 255;
    __buf[3] = 255;

    // Mutate JS global state (must NOT leak to next turn!)
    __state.count += 1;
    __state.log.push("t:" + turnId);

    // Invoke prelude-captured BoundCallback (must survive template reset!)
    const boundRes = __boundAdd(turnId);

    // Invoke static prelude HostCap rebound per turn!
    const hostVal = __hostEmit(turnId, beforeSum);

    if (shouldThrow) {
        throw new RangeError("turn_boom:" + turnId + ":" + hostVal);
    }
    return beforeSum + ":" + __state.count + ":" + __state.log.length + ":" + boundRes + ":" + hostVal;
};
"#;

fn make_emit_callback(log: Rc<RefCell<Vec<(i32, i32)>>>, turn_salt: i32) -> CapCallback {
    Box::new(move |_vm, _slot, args| {
        let a = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as i32;
        let b = args.get(1).and_then(|v| v.as_f64()).unwrap_or(0.0) as i32;
        log.borrow_mut().push((a, b));
        Ok(Value::from_f64((a * 10 + b + turn_salt) as f64))
    })
}

fn value_as_string(vm: &Vm, v: Value) -> String {
    if v.is_string() {
        unsafe { heap_string_to_rust(vm.heap.cage_base(), v.as_ptr().unwrap()) }
    } else {
        format!("{v:?}")
    }
}

fn run_turn_on_vm(vm: &mut Vm, turn_id: i32, should_throw: bool) -> Result<String, String> {
    let f = vm.get_global("__runTurn");
    let args = [Value::from_f64(turn_id as f64), Value::from_bool(should_throw)];
    match vm.call_value(f, Value::UNDEFINED, &args) {
        Ok(v) => Ok(value_as_string(vm, v)),
        Err(exc) => {
            let a_msg = vm.wk.message;
            let mv = ibex_vm::object::get_prop_by_atom(vm, exc, a_msg);
            Err(value_as_string(vm, mv))
        }
    }
}

#[test]
fn realm_template_with_prelude_caps_matches_fresh_vm_across_20_turns() {
    let bc = compile_source(PRELUDE_MODULE, &CompileOptions::default()).expect("compile");

    // 1. Build template VM once with static prelude HostCap + loaded module + mutable Uint8Array + BoundCallback.
    let mut tmpl_vm = Vm::new(VmConfig::default()).expect("tmpl vm");
    let (cap_val, cap_slot) = tmpl_vm.mint_prelude_cap("__hostEmit").expect("mint prelude cap");
    let g = tmpl_vm.roots.intrinsics.global_obj;
    let atom = tmpl_vm.roots.atoms.intern("__hostEmit");
    put_own_prop_unchecked(&mut tmpl_vm, g, atom, cap_val).expect("install prelude cap");
    tmpl_vm.run_module(bc.clone()).expect("init prelude module");

    let tmpl = tmpl_vm
        .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &[cap_slot])
        .expect("capture template with prelude cap");
    assert_eq!(tmpl.prelude_caps(), &[cap_slot]);

    // 2. Pooled VM shell reused across 20 turns (zero mmap per turn) vs fresh VM oracle per turn!
    let mut pooled = Vm::new(VmConfig::default()).expect("pooled vm");
    for turn in 0..20i32 {
        let should_throw = turn % 4 == 3;
        let salt = 100 + turn;

        // Fresh reference VM oracle
        let oracle_log = Rc::new(RefCell::new(Vec::new()));
        let mut fresh = Vm::new(VmConfig::default()).expect("fresh vm");
        let (fcap, _fslot) = fresh
            .mint_host_cap("__hostEmit", make_emit_callback(Rc::clone(&oracle_log), salt))
            .expect("mint oracle cap");
        let fg = fresh.roots.intrinsics.global_obj;
        let fatom = fresh.roots.atoms.intern("__hostEmit");
        put_own_prop_unchecked(&mut fresh, fg, fatom, fcap).expect("install oracle cap");
        fresh.run_module(bc.clone()).expect("run fresh");
        let expected = run_turn_on_vm(&mut fresh, turn, should_throw);

        // Pooled VM reset from RealmTemplate with rebound prelude HostCap
        let pooled_log = Rc::new(RefCell::new(Vec::new()));
        pooled
            .reset_from_template_with_caps(
                &tmpl,
                vec![(cap_slot, make_emit_callback(Rc::clone(&pooled_log), salt))],
            )
            .expect("reset_from_template_with_caps");
        let actual = run_turn_on_vm(&mut pooled, turn, should_throw);

        assert_eq!(actual, expected, "turn {turn} result/exception mismatch");
        assert_eq!(
            *pooled_log.borrow(),
            *oracle_log.borrow(),
            "turn {turn} host-cap side-effect trace mismatch"
        );
    }
}

#[test]
fn realm_template_refuses_init_time_cap_invocation_and_mismatched_rebinds() {
    // 1. Invoking a prelude HostCap during template init (even caught in try/catch!) disqualifies capture.
    let init_calling_cap = compile_source(
        r#"
        try { __preludeCap(); } catch (e) {}
        "#,
        &CompileOptions::default(),
    )
    .expect("compile");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let (cap_val, cap_slot) = vm.mint_prelude_cap("__preludeCap").expect("mint");
    let g = vm.roots.intrinsics.global_obj;
    let a = vm.roots.atoms.intern("__preludeCap");
    put_own_prop_unchecked(&mut vm, g, a, cap_val).expect("install");
    vm.run_module(init_calling_cap).expect("run");
    let err = vm
        .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &[cap_slot])
        .err()
        .expect("must reject capture after init-time cap invocation");
    assert!(
        matches!(err, VmError::Verify(ref m) if m.contains("invoked during initialization")),
        "unexpected error: {err:?}"
    );

    // 2. Valid prelude cap template refuses plain reset_from_template and wrong/missing bindings.
    let mut vm2 = Vm::new(VmConfig::default()).expect("vm2");
    let (c2, slot2) = vm2.mint_prelude_cap("__cap").expect("mint");
    let g2 = vm2.roots.intrinsics.global_obj;
    let a2 = vm2.roots.atoms.intern("__cap");
    put_own_prop_unchecked(&mut vm2, g2, a2, c2).expect("install");
    let tmpl = vm2
        .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &[slot2])
        .expect("capture");

    let mut target = Vm::new(VmConfig::default()).expect("target");
    assert!(target.reset_from_template(&tmpl).is_err());
    assert!(target.reset_from_template_with_caps(&tmpl, vec![]).is_err());
    let wrong_slot = CapSlot {
        slot: slot2.slot + 99,
        generation: 1,
    };
    assert!(
        target
            .reset_from_template_with_caps(
                &tmpl,
                vec![(wrong_slot, Box::new(|_, _, _| Ok(Value::UNDEFINED)))],
            )
            .is_err()
    );
}
