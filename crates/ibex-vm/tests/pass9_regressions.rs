//! Pass 9 security, GC write-barrier, compiler, and ES2024 soundness regression tests
//! covering Waves 16–18 (`7b0068d..ddb5586`).

use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig, VmError};

fn run_js_cfg(src: &str, cfg: VmConfig, gc_stress: bool) -> Result<(Vm, Value), VmError> {
    let wrapped = format!("globalThis.__p9 = (function() {{\n{src}\n}})();");
    let ibc = compile_source(
        &wrapped,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed");
    let mut vm = Vm::new(cfg).unwrap();
    vm.heap.gc_stress = gc_stress;
    vm.state.gc_stress = gc_stress as u32;
    vm.run_module(ibc)?;
    let _ = vm.drain_microtasks();
    let res = vm.get_global("__p9");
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
fn pass9_old_gen_array_append_dense_write_barrier_survives_gc() {
    let src = r#"
function churn() {
  let last = null;
  for (let i = 0; i < 4000; i++) {
    last = { a: i, b: "str_" + i, c: [i, i + 1] };
  }
  return last.a;
}
// Case 1: old-gen empty PackedDouble array transitioned to PackedValues via push.apply / spread
const dst1 = [];
const dst2 = [1.5, 2.5];
const dst3 = [];
churn(); // promote dst1, dst2, dst3 into old-gen (> nursery_end)
Array.prototype.push.apply(dst1, [{ v: "alpha" }, { v: "beta" }]);
Array.prototype.push.apply(dst2, [3.5, 4.5, 5.5, 6.5, 7.5, 8.5, 9.5, 10.5]);
dst3.push(...[{ v: "gamma" }, { v: "delta" }]);
churn(); // minor GC must trace dst1/dst2/dst3 nursery backing stores via remembered set
churn();
return [
  dst1.length === 2 && dst1[0].v === "alpha" && dst1[1].v === "beta",
  dst2.length === 10 && dst2[0] === 1.5 && dst2[9] === 10.5,
  dst3.length === 2 && dst3[0].v === "gamma" && dst3[1].v === "delta",
].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true");
    assert_eq!(run_js_str(src, true), "true,true,true");
}

#[test]
fn pass9_array_includes_vs_foreach_and_substr_tofixed_edge_cases() {
    let src = r#"
const fn = () => {};
const incOk = [].includes(fn) === false
  && [].includes(undefined) === false
  && [fn].includes(fn) === true
  && [].forEach(fn) === undefined
  && [].some(() => true) === false
  && [].every(() => false) === true;

const subOk = "hello".substr(1e30) === ""
  && "hello".substr(0, 1e30) === "hello"
  && "hello".substr(-1e30, 3) === "hel"
  && "hello".substr(1, -1e30) === ""
  && "hello".substr(NaN, 2) === "he";

let toFixedRangeErr = false;
try { (1).toFixed(1e30); } catch (e) { toFixedRangeErr = e instanceof RangeError; }
const tfOk = (999999999999).toFixed(6) === "999999999999.000000"
  && (100000000000.125).toFixed(6) === "100000000000.125000"
  && (1.23).toFixed(-0.5) === "1"
  && (1.234).toFixed(2) === "1.23"
  && toFixedRangeErr;

return [incOk, subOk, tfOk].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true");
}

#[test]
fn pass9_reflect_apply_function_apply_and_arguments_length() {
    let src = r#"
let rNull = false, rUndef = false;
try { Reflect.apply(() => 42, null, null); } catch (e) { rNull = e instanceof TypeError; }
try { Reflect.apply(() => 42, null, undefined); } catch (e) { rUndef = e instanceof TypeError; }
const fnApplyNull = (() => 42).apply(null, null) === 42 && (() => 42).apply(null, undefined) === 42;

// Holey array with custom prototype
const h = [1, , 3];
Object.setPrototypeOf(h, { 1: 99 });
const holeProtoOk = ((x, y, z) => x + y + z).apply(null, h) === 103
  && Reflect.apply((x, y, z) => x + y + z, null, h) === 103;

// Mutated arguments.length
function mutArgs(a, b, c) {
  arguments.length = 1;
  return ((...xs) => xs.length + ":" + xs[0]).apply(null, arguments);
}
function mutArgsReflect(a, b, c) {
  arguments.length = 2;
  return Reflect.apply((...xs) => xs.length + ":" + xs[1], null, arguments);
}
// Warm args_shapes cache first
(function w(a, b, c) { return ((...xs) => xs.length).apply(null, arguments); })(1, 2, 3);
const argsOk = mutArgs(10, 20, 30) === "1:10" && mutArgsReflect(10, 20, 30) === "2:20";

return [rNull && rUndef && fnApplyNull, holeProtoOk, argsOk].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true");
}

#[test]
fn pass9_object_assign_self_isview_dataview_define_property_proto_invalidation() {
    let src = r#"
// 1. Object.assign(o, o) must invoke own getters & throw on non-writable
let getThrew = false;
const og = { get x() { throw new Error("boom"); } };
try { Object.assign(og, og); } catch (e) { getThrew = e.message === "boom"; }
let nwThrew = false;
const onw = Object.defineProperty({}, "x", { value: 1, writable: false, enumerable: true, configurable: true });
try { Object.assign(onw, onw); } catch (e) { nwThrew = e instanceof TypeError; }
const emptySelf = Object.assign({}, {}) !== null;

// 2. ArrayBuffer.isView on DataView with mutated shape and Object.prototype / null proto
const dv1 = new DataView(new ArrayBuffer(8));
dv1.extra = 1;
Object.setPrototypeOf(dv1, Object.prototype);
const dv2 = new DataView(new ArrayBuffer(8));
dv2.extra = 2;
Object.setPrototypeOf(dv2, null);
const isViewOk = ArrayBuffer.isView(dv1) === true && ArrayBuffer.isView(dv2) === true;

// 3. Object.defineProperty on prototype changing value (same attrs) invalidates caches
// Warm RegExp fast path first
let rxWarm = /a/.test("a");
let customExecCalled = 0;
Object.defineProperty(RegExp.prototype, "exec", {
  value() { customExecCalled++; return null; },
});
const rxAfter = /a/.test("a") === false && /a/g.test("a") === false && customExecCalled === 2;

return [getThrew && nwThrew && emptySelf, isViewOk, rxWarm && rxAfter].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true");
}

#[test]
fn pass9_create_data_property_proxy_set_and_byval_bit23() {
    let src = r#"
// 1. CreateDataProperty ({ [k]: v }) must not poison by_val_put past a Proxy prototype
let traps = 0;
const p = new Proxy({}, {
  set(t, k, v) { traps++; t[k] = v; return true; }
});
const k = "propX";
const o1 = { __proto__: p, [k]: 1 };
const o2 = Object.create(p);
o2[k] = 2;
const proxyOk = traps === 1 && o1[k] === 1 && p[k] === 2;

// 2. CreateDataProperty overwrite (bit 23) followed by OP_PUT_BY_VAL
const k2 = "alpha";
const o3 = { [k2]: 1, [k2]: 2 };
o3[k2] = 3;
o3[k2] = 4;
const bit23Ok = o3[k2] === 4;

return [proxyOk, bit23Ok].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true");
}

#[test]
fn pass9_boxed_string_oob_index_does_not_poison_caches() {
    let src = r#"
"use strict";
// 1. Reflect.get / by_val_get poisoning
const s1 = new String("a");
const s2 = new String("ab");
const g1 = Reflect.get(s1, "1", {});
const g2 = Reflect.get(s2, "1", {});
const g3 = s2["1"];
const getOk = g1 === undefined && g2 === "b" && g3 === "b";

// 2. OP_PUT_BY_VAL / by_val_put poisoning
const p1 = new String("a");
const p2 = new String("ab");
p1[1] = "X";
let putThrew = false;
try { p2[1] = "X"; } catch (e) { putThrew = e instanceof TypeError; }
const putOk = p1[1] === "X" && putThrew && p2[1] === "b";

// 3. Object.assign / assign_cache poisoning
const a1 = new String("a");
const a2 = new String("ab");
Object.setPrototypeOf(a1, Object.prototype);
Object.setPrototypeOf(a2, Object.prototype);
Object.assign(a1, { 1: "X" });
let assignThrew = false;
try { Object.assign(a2, { 1: "X" }); } catch (e) { assignThrew = e instanceof TypeError; }
const assignOk = a1[1] === "X" && assignThrew && a2[1] === "b";

// 4. Prototype chain boxed String OOB poisoning
const c1 = Object.create(new String("a"));
const c2 = Object.create(new String("ab"));
function read1(o) { return o[1]; }
const pr1 = read1(c1);
const pr2 = read1(c2);
const protoGetOk = pr1 === undefined && pr2 === "b";

return [getOk, putOk, assignOk, protoGetOk].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true,true");
}

#[test]
fn pass9_frozen_regexp_and_toctou_and_exec_override() {
    let src = r#"
// 1. Frozen global/sticky RegExp must throw TypeError on test/exec/match/replace/search
const reTest = Object.freeze(/a/g);
let t1 = false;
try { reTest.test("a"); } catch (e) { t1 = e instanceof TypeError; }
const li1 = reTest.lastIndex === 0;

const reTestNoMatch = Object.freeze(/z/g);
let t2 = false;
try { reTestNoMatch.test("a"); } catch (e) { t2 = e instanceof TypeError; }

const reExec = Object.freeze(/a/g);
let t3 = false;
try { reExec.exec("a"); } catch (e) { t3 = e instanceof TypeError; }

const reMatch = Object.freeze(/a/g);
let t4 = false;
try { "a".match(reMatch); } catch (e) { t4 = e instanceof TypeError; }

const reMatch0 = Object.freeze(/z/g);
let t4b = false;
try { "a".match(reMatch0); } catch (e) { t4b = e instanceof TypeError; }

const reRep = Object.freeze(/a/g);
let t5 = false;
try { "a".replace(reRep, "b"); } catch (e) { t5 = e instanceof TypeError; }

const reRep0 = Object.freeze(/z/g);
let t5b = false;
try { "a".replace(reRep0, "b"); } catch (e) { t5b = e instanceof TypeError; }

const reSearch = /a/;
reSearch.lastIndex = 5;
Object.freeze(reSearch);
let t6 = false;
try { "a".search(reSearch); } catch (e) { t6 = e instanceof TypeError; }

// 2. ToString(arg) TOCTOU freezing `re` during RegExp.prototype.test
const reToctou = /a/g;
let t7 = false;
try {
  reToctou.test({ toString() { Object.freeze(reToctou); return "a"; } });
} catch (e) {
  t7 = e instanceof TypeError;
}

return [t1 && li1, t2, t3, t4 && t4b, t5 && t5b, t6, t7].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true,true,true,true,true");
}

#[test]
fn pass9_latin1_json_stringify_and_parse() {
    let src = r#"
const eAcute = String.fromCharCode(0xE9);
const fakeUtf8 = String.fromCharCode(0xC3, 0xA9); // two Latin-1 chars, NOT U+00E9!

// Fast JSON.stringify & pretty JSON.stringify
const s1 = JSON.stringify(eAcute);
const s2 = JSON.stringify({ k: fakeUtf8 });
const s3 = JSON.stringify(eAcute, null, 2);
const s4 = JSON.stringify(new String(eAcute), null, 2);
const s5 = JSON.stringify(new String(eAcute));

// JSON.parse inline short, inline >4KB, and round-trip
const p1 = JSON.parse('"' + eAcute + '"');
const p2 = JSON.parse(s2);
const bigPad = " ".repeat(5000);
const p3 = JSON.parse(bigPad + '"' + eAcute + '"');
const p4 = JSON.parse('"' + fakeUtf8 + '"');

return [
  s1 === '"' + eAcute + '"' && s1.length === 3 && s1.charCodeAt(1) === 0xE9,
  s3 === '"' + eAcute + '"' && s4 === '"' + eAcute + '"' && s5 === '"' + eAcute + '"',
  p1 === eAcute && p1.length === 1 && p1.charCodeAt(0) === 0xE9,
  p2.k.length === 2 && p2.k.charCodeAt(0) === 0xC3 && p2.k.charCodeAt(1) === 0xA9,
  p3 === eAcute && p3.charCodeAt(0) === 0xE9,
  p4.length === 2 && p4.charCodeAt(0) === 0xC3 && p4.charCodeAt(1) === 0xA9,
].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true,true,true,true");
}

#[test]
fn pass9_string_last_index_of_respects_fuel_budget() {
    let src = r#"
const hay = "a".repeat(20000);
const needle = "a".repeat(5000) + "b" + "a".repeat(5000);
return hay.lastIndexOf(needle);
"#;
    let res = run_js_cfg(
        src,
        VmConfig {
            lockdown: false,
            fuel_budget: 50_000,
            ..Default::default()
        },
        false,
    );
    assert!(
        res.is_err(),
        "expected fuel exhaustion on quadratic lastIndexOf, got Ok"
    );
}

#[test]
fn pass9_compiler_soundness_fixes() {
    let src = r#"
// 1. inline_stmts redeclared var & stale numeric fact
function dupVar(x) {
  var a = 1;
  var a = x;
  return a;
}
function redeclParam(x) {
  var x;
  return x + 1;
}
const c1 = dupVar("hi") === "hi" && redeclParam(5) === 6;

// 2. property_cse bypasses: parenthesized mutation, destructuring, __defineGetter__
function parenMut() {
  const o = { x: 1 };
  const a = o.x;
  (o).x = 2;
  return a + o.x;
}
function destructMut() {
  const o = { x: 1 };
  const a = o.x;
  ({ y: o.x } = { y: 10 });
  return a + o.x;
}
function protoGetterTamper() {
  const gp = {};
  Object.defineProperty(gp, "z", { get() { return this._v++; } });
  const o = { _v: 1 };
  o.__proto__ = gp;
  return o.z + o.z;
}
const c2 = parenMut() === 3 && destructMut() === 11 && protoGetterTamper() === 3;

// 3. opt::number_locals: captured var, destructured var, BigInt unary/binary, spread arg
function capturedVar() {
  var n = 1;
  const f = () => { n = "str"; };
  f();
  return n + 2;
}
function destructVar(obj) {
  var { x } = obj;
  return x + 1;
}
function bigUnary(b) {
  return (-b) === -5n && (~b) === -6n;
}
function spreadShift(a, b) {
  return typeof a + ":" + typeof b;
}
const c3 = capturedVar() === "str2"
  && destructVar({ x: "a" }) === "a1"
  && bigUnary(5n)
  && spreadShift(...["x", 1]) === "string:number";

// 4. /pat/.test(arg) fast lowering: side-effecting arg & overridden RegExp.prototype.test
let log = "";
const argObj = { toString() { log += "arg"; return "abc"; } };
const tRes = /b/.test(argObj);
const origTest = RegExp.prototype.test;
let testIntercept = 0;
RegExp.prototype.test = function(s) { testIntercept++; return false; };
const overRes = /a/.test("a");
RegExp.prototype.test = origTest;
const c4 = tRes === true && log === "arg" && overRes === false && testIntercept === 1;

return [c1, c2, c3, c4].join(",");
"#;
    assert_eq!(run_js_str(src, false), "true,true,true,true");

    // 5. Invalid RegExp literal in /[/].test(x) must still be an early SyntaxError
    let bad = compile_source(
        "function f(s) { return /[/i.test(s); }",
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    );
    assert!(bad.is_err(), "invalid RegExp literal must fail compilation");
}
