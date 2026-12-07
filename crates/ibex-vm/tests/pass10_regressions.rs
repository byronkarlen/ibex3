//! Pass 10 security, GC, bytecode verifier, C trampoline, compiler, and ES2024 soundness
//! regression tests covering Waves 19–21 (`75f3db2..95a9e60`).

use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::{InterruptHandle, RunOutcome, Vm, VmConfig, VmError};

fn compile_wrapped(src: &str) -> Vec<u8> {
    let wrapped = format!("globalThis.__p10 = (function() {{\n{src}\n}})();");
    compile_source(
        &wrapped,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed")
}

fn run_js_cfg(src: &str, cfg: VmConfig, gc_stress: bool) -> Result<(Vm, Value), VmError> {
    let ibc = compile_wrapped(src);
    let mut vm = Vm::new(cfg).unwrap();
    vm.heap.gc_stress = gc_stress;
    vm.state.gc_stress = gc_stress as u32;
    vm.run_module(ibc)?;
    let _ = vm.drain_microtasks();
    let res = vm.get_global("__p10");
    Ok((vm, res))
}

fn run_js_str(src: &str, gc_stress: bool) -> String {
    let (mut vm, val) = run_js_cfg(
        src,
        VmConfig {
            lockdown: false,
            ..Default::default()
        },
        gc_stress,
    )
    .expect("JS execution failed");
    vm.format_value(val)
}

#[test]
fn pass10_pc0_do_while_closure_loop_verifies_and_runs() {
    let src = r#"
function run() {
  let c = 0;
  function inner() {
    do {
      c = c + 1;
    } while (c < 5);
    return c;
  }
  return inner();
}
return run();
"#;
    assert_eq!(run_js_str(src, false), "5");
    assert_eq!(run_js_str(src, true), "5");
}

#[test]
fn pass10_iterator_next_packed_double_nursery_boundary_no_overflow() {
    let src = r#"
const arr = new Array(2000);
for (let i = 0; i < 2000; i++) arr[i] = i + 0.5;
let sum = 0;
for (let round = 0; round < 25; round++) {
  const it = arr[Symbol.iterator]();
  for (let step = it.next(); !step.done; step = it.next()) {
    sum += step.value;
  }
}
// 25 * (2000 * 1999 / 2 + 2000 * 0.5) = 25 * 2_000_000 = 50_000_000
return sum;
"#;
    let cfg = VmConfig {
        lockdown: false,
        max_heap_bytes: 1024 * 1024,
        ..Default::default()
    };
    let (mut vm, v) = run_js_cfg(src, cfg, false).expect("packed-double iterator failed");
    assert_eq!(vm.format_value(v), "50000000");
}

#[test]
fn pass10_regexp_nursery_match_and_array_join_respect_heap_limit() {
    let src = r#"
const re = /(a)(b)(c)/;
let hits = 0;
for (let i = 0; i < 8000; i++) {
  const m = re.exec("abc");
  if (m && m[0] === "abc" && [i].join(",") === String(i)) hits++;
}
return hits;
"#;
    // Tight heap forces vm.state.nursery_end < vm.heap.nursery_end clamp.
    let cfg = VmConfig {
        lockdown: false,
        max_heap_bytes: 512 * 1024,
        ..Default::default()
    };
    match run_js_cfg(src, cfg, false) {
        Ok((mut vm, v)) => assert_eq!(vm.format_value(v), "8000"),
        Err(VmError::OutOfMemory) => {}
        Err(other) => panic!("unexpected error under tight heap: {other:?}"),
    }
}

#[test]
fn pass10_object_rest_cross_inline_cap_and_boxed_string() {
    let src = r#"
function takeRest(o) {
  const { a, ...r } = o;
  return [a, r.b, r.c, r.d, r.e, r.f].join("|");
}
// Populate rest_cache with inline_cap >= 6 object literal
const lit = { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6 };
const r1 = takeRest(lit);
const r2 = takeRest(lit);

// Same shape_id via transitions starting from `{}` (inline_cap = 4, e & f live in overflow!)
const ov = {};
ov.a = 10; ov.b = 20; ov.c = 30; ov.d = 40; ov.e = 50; ov.f = 60;
const r3 = takeRest(ov);

// Boxed `new String("abc")` virtual own indices must be copied by ObjectRest
function restStr(s) {
  const { 1: skipped, ...r } = s;
  return [skipped, r[0], r[1], r[2], Object.keys(r).join(",")].join("|");
}
const s1 = restStr(new String("abc"));
const s2 = restStr(new String("xyz"));
return [r1, r2, r3, s1, s2].join(" :: ");
"#;
    let expected =
        "1|2|3|4|5|6 :: 1|2|3|4|5|6 :: 10|20|30|40|50|60 :: b|a||c|0,2 :: y|x||z|0,2";
    assert_eq!(run_js_str(src, false), expected);
    assert_eq!(run_js_str(src, true), expected);
}

#[test]
fn pass10_array_sort_comparator_valueof_regexp_and_uncatchable_deadline() {
    // 1. valueOf invoking RegExp.prototype.exec must not overwrite C sort working arrays
    let src_re = r#"
const arr = [];
for (let i = 40; i >= 1; i--) arr.push(i);
const re = /(foo)(bar)/;
arr.sort((a, b) => ({
  valueOf() {
    const m = re.exec("foobar");
    return (m ? (a - b) : 0);
  }
}));
let ok = arr.length === 40;
for (let i = 0; i < 40; i++) if (arr[i] !== i + 1) ok = false;
return ok;
"#;
    assert_eq!(run_js_str(src_re, false), "true");
    assert_eq!(run_js_str(src_re, true), "true");

    // 2. Abort inside comparator `valueOf` and inside Proxy `set` falsy return must NOT be
    //    caught by `try { ... } catch {}`.
    let src_abort = r#"
let caught = false;
try {
  const a = [3, 1, 2];
  a.sort((x, y) => ({
    valueOf() {
      let s = 0;
      for (let i = 0; i < 1e9; i++) s += i;
      return x - y + s;
    }
  }));
} catch (e) {
  caught = true;
}
return caught;
"#;
    let ibc = compile_wrapped(src_abort);
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .unwrap();
    let handle = InterruptHandle::new();
    vm.set_interrupt_handle(Some(handle.clone()));
    let h_bg = handle.clone();
    std::thread::spawn(move || {
        std::thread::sleep(std::time::Duration::from_millis(15));
        h_bg.request_abort();
    });
    let err = vm.run_module(ibc).unwrap_err();
    assert!(
        matches!(err, VmError::BudgetExceeded),
        "expected uncatchable BudgetExceeded stop, got {err:?}"
    );
}

#[test]
fn pass10_stepped_pause_resume_inside_c_trampolines_safe() {
    let src = r#"
const arr = [];
for (let i = 0; i < 64; i++) arr.push(64 - i);

// 1. Nested Array.prototype.map C trampoline
const mapped = arr.map((x) => {
  let s = x;
  for (let k = 0; k < 200; k++) s = (s + k) | 0;
  return s;
});

// 2. Nested Array.prototype.sort C trampoline
const sorted = arr.slice().sort((a, b) => {
  let s = 0;
  for (let k = 0; k < 50; k++) s += k;
  return (a - b) + (s - s);
});

// 3. Nested Proxy [[Set]] C trampoline
const target = { v: 0 };
const px = new Proxy(target, {
  set(t, k, v) {
    let s = v;
    for (let i = 0; i < 200; i++) s += 1;
    t[k] = s;
    return true;
  }
});
// Warm proxy set shape cache once via slow path, then hammer C trampoline
for (let i = 0; i < 20; i++) px.v = i;

return [mapped.length === 64, sorted[0] === 1 && sorted[63] === 64, target.v === 219].join(",");
"#;
    let ibc = compile_wrapped(src);
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .unwrap();
    let handle = InterruptHandle::new();
    vm.set_interrupt_handle(Some(handle.clone()));
    // Request pause right away — must NOT corrupt C trampoline frames; must pause cleanly at
    // top-level and resume to exact result.
    handle.request_pause();
    let mut outcome = vm.run_module_stepped(ibc).expect("initial stepped run failed");
    let mut pauses = 0u32;
    while matches!(outcome, RunOutcome::OutOfFuel) {
        pauses += 1;
        assert!(pauses < 10_000, "too many pauses");
        if pauses < 10 {
            handle.request_pause();
        } else {
            handle.clear();
        }
        outcome = vm.resume_with_fuel(u64::MAX).expect("resume_with_fuel failed");
    }
    assert!(matches!(outcome, RunOutcome::Completed(_)));
    let res = vm.get_global("__p10");
    assert_eq!(vm.format_value(res), "true,true,true");
}

#[test]
fn pass10_realm_template_reset_prunes_nursery_proto_map_set_pics() {
    let prelude = r#"
// Create a prototype shape that already has SHAPE_FLAG_IS_PROTO in the snapshot
const baseProto = { tag: "from_snapshot" };
Object.create(baseProto);
globalThis.probe = function(turn) {
  const m = new Map();
  if (turn === 1) {
    // Nursery object reusing baseProto's IS_PROTO shape (does NOT bump mutation_epoch or proto_epoch!)
    const p = { tag: "nursery_turn1" };
    Object.setPrototypeOf(m, p);
    return m.tag;
  } else {
    // Turn 2: allocate a different object at the same nursery offset, then read via cached IC
    const filler = { a: 1, b: 2, c: 3, d: 4 };
    const p2 = { tag: "nursery_turn2" };
    Object.setPrototypeOf(m, p2);
    return m.tag + "|" + filler.d;
  }
};
"#;
    let ibc = compile_source(
        prelude,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .unwrap();
    let mut base_vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .unwrap();
    base_vm.run_module(ibc).unwrap();
    let tmpl = base_vm.capture_realm_template().expect("capture failed");

    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .unwrap();
    vm.reset_from_template(&tmpl).unwrap();
    let f1 = vm.get_global("probe");
    let r1 = vm.call_value(f1, Value::UNDEFINED, &[Value::from_f64(1.0)]).unwrap();
    assert_eq!(vm.format_value(r1), "nursery_turn1");

    vm.reset_from_template(&tmpl).unwrap();
    let f2 = vm.get_global("probe");
    let r2 = vm.call_value(f2, Value::UNDEFINED, &[Value::from_f64(2.0)]).unwrap();
    assert_eq!(vm.format_value(r2), "nursery_turn2|4");
}

#[test]
fn pass10_map_set_custom_proto_brand_check_no_collision() {
    let src = r#"
class SubMap extends Map {}
const m = new SubMap();
m.set("k", 1);
const s = new Set([1, 2, 3]);
Object.setPrototypeOf(s, SubMap.prototype);

function getSize(x) { return x.size; }
// Warm PIC with SubMap (CELL_MAP + SubMap.prototype)
const a = getSize(m);
const b = getSize(m);
// Calling getSize(s) must NOT hit Map's PIC_COLL_SIZE entry — SubMap.prototype.size is Map's
// size getter, which must throw TypeError on a Set receiver!
let threw = false;
try {
  getSize(s);
} catch (e) {
  threw = e instanceof TypeError;
}
return [a, b, threw].join(",");
"#;
    assert_eq!(run_js_str(src, false), "1,1,true");
    assert_eq!(run_js_str(src, true), "1,1,true");
}

#[test]
fn pass10_proxy_set_fast_enforces_post_trap_es2024_invariants() {
    let src = r#"
// Warm Proxy set handler shape cache
const t0 = { x: 1 };
const handler = {
  set(t, k, v) {
    if (k === "freezeMe") {
      Object.defineProperty(t, k, { value: 999, writable: false, configurable: false });
      return true;
    }
    if (k === "getterOnly") {
      Object.defineProperty(t, k, { get() { return 7; }, configurable: false });
      return true;
    }
    if (k === "freezeAll") {
      t[k] = 111;
      Object.freeze(t);
      return true;
    }
    t[k] = v;
    return true;
  }
};
const p0 = new Proxy(t0, handler);
p0.x = 2; // warms handler shape cache
p0.x = 3; // hits C ibex_try_proxy_set_fast

let e1 = false, e2 = false, e3 = false, okSame = false;
const t1 = {};
const p1 = new Proxy(t1, handler);
try { p1.freezeMe = 123; } catch (e) { e1 = e instanceof TypeError; }

const t2 = {};
const p2 = new Proxy(t2, handler);
try { p2.getterOnly = 123; } catch (e) { e2 = e instanceof TypeError; }

const t3 = {};
const p3 = new Proxy(t3, handler);
try { p3.freezeAll = 222; } catch (e) { e3 = e instanceof TypeError; }

// SameValue write must succeed even after defining non-writable non-configurable prop
const t4 = {};
const p4 = new Proxy(t4, handler);
p4.freezeMe = 999;
okSame = t4.freezeMe === 999;

return [t0.x === 3, e1, e2, e3, okSame].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true,true,true");
    assert_eq!(run_js_str(src, true), "true,true,true,true,true");
}

#[test]
fn pass10_array_hof_inline_mid_loop_mutation_strict_directive_and_ts_enum() {
    let src = r#"
// 1. Mid-loop alias pop / delete on map, filter, forEach, reduce
const a1 = [1, 2, 3];
const b1 = a1;
const m1 = a1.map((x, i) => (i === 0 ? (b1.pop(), x * 10) : x * 10));
const mapPopOk = m1.length === 3 && m1[0] === 10 && m1[1] === 20 && !(2 in m1);

const a2 = [1, 2, 3];
const b2 = a2;
const m2 = a2.map((x, i) => (i === 0 ? (delete b2[1], x * 10) : x * 10));
const mapDelOk = m2.length === 3 && m2[0] === 10 && !(1 in m2) && m2[2] === 30;

const a3 = [1, 2, 3];
const b3 = a3;
const seen = [];
a3.forEach((x, i) => (i === 0 ? (b3.pop(), seen.push(x)) : seen.push(x)));
const feOk = seen.join(",") === "1,2";

const a4 = [1, 2, 3];
const b4 = a4;
const r4 = a4.reduce((acc, x, i) => (i === 0 ? (b4.pop(), acc + x) : acc + x), 0);
const redOk = r4 === 3;

// 2. "use strict" directive inside inline callback in sloppy function must NOT be dropped!
let strictThrew = false;
try {
  [1].map(function(x) {
    "use strict";
    return (undeclared_p10_var = x);
  });
} catch (e) {
  strictThrew = e instanceof ReferenceError;
}

return [mapPopOk, mapDelOk, feOk, redOk, strictThrew].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true,true,true");
    assert_eq!(run_js_str(src, true), "true,true,true,true,true");

    // 3. TypeScript enum member shadowing inside array HOF callback
    let ts_src = r#"
enum E {
  x = 10,
  y = [1, 2, 3].map((x) => x + 1)[0],
}
globalThis.__p10_ts = E.y;
"#;
    let ibc = compile_source(
        ts_src,
        &CompileOptions {
            is_script: true,
            is_typescript: true,
            ..Default::default()
        },
    )
    .expect("TS compile failed");
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .unwrap();
    vm.run_module(ibc).unwrap();
    let v = vm.get_global("__p10_ts");
    assert_eq!(vm.format_value(v), "2");
}

#[test]
fn pass10_is_fast_array_no_spurious_getter_execution_or_caching() {
    let src = r#"
// 1. User getter on Array[Symbol.species] must run on EVERY map() call (never cached away!)
let speciesCalls = 0;
Object.defineProperty(Array, Symbol.species, {
  get() {
    speciesCalls++;
    return Array;
  },
  configurable: true,
});
[1, 2].map((x) => x + 1);
[1, 2].map((x) => x + 1);
const speciesOk = speciesCalls === 2;

// Restore default species
Object.defineProperty(Array, Symbol.species, {
  get() { return this; },
  configurable: true,
});

// 2. Getter on Array.prototype.reduce must NOT fire during unrelated `for..of`!
let reduceGetterFired = false;
const origReduce = Array.prototype.reduce;
Object.defineProperty(Array.prototype, "reduce", {
  get() {
    reduceGetterFired = true;
    return origReduce;
  },
  configurable: true,
});
let s = 0;
for (const v of [10, 20, 30]) s += v;
const forOfOk = s === 60 && !reduceGetterFired;

return [speciesOk, forOfOk].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true");
    assert_eq!(run_js_str(src, true), "true,true");
}

#[test]
fn pass10_charcodeat_extremes_and_array_find_no_spurious_has_trap() {
    let src = r#"
// 1. OP_CALL_PROP1 charCodeAt with out-of-range / NaN / Infinity doubles + indexOf(0) not hijacked
const s = "abc";
const ccOk =
  Number.isNaN(s.charCodeAt(1e30)) &&
  Number.isNaN(s.charCodeAt(-1e30)) &&
  Number.isNaN(s.charCodeAt(Infinity)) &&
  Number.isNaN(s.charCodeAt(-Infinity)) &&
  s.charCodeAt(NaN) === 97 &&
  s.charCodeAt(-0.5) === 97 &&
  s.charCodeAt(0) === 97 &&
  s.charCodeAt(2) === 99 &&
  s.indexOf(0) === -1 &&
  "102".indexOf(0) === 1;

// 2. Array.prototype.find mid-loop mutation with Proxy prototype must NOT trigger `has` trap
let hasCalls = 0;
const proto = new Proxy({}, {
  has(t, k) { hasCalls++; return Reflect.has(t, k); },
  get(t, k, r) { return Reflect.get(t, k, r); },
});
const arr = [1, 2, 3];
const found = arr.find((v, i) => {
  if (i === 0) {
    delete arr[1];
    Object.setPrototypeOf(arr, proto);
  }
  return v === 3;
});
const findOk = found === 3 && hasCalls === 0;

return [ccOk, findOk].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true");
    assert_eq!(run_js_str(src, true), "true,true");
}
