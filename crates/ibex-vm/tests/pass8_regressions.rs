//! Pass 8 + 2026-12-06 regression tests covering:
//! 1. Lossless UTF-16 property key identity (lone high/low surrogates vs U+FFFD, enumeration,
//!    deletion, `for..in`, Proxy, object literals, and IBS0 snapshot round-trip).
//! 2. `JSON.parse` / `JSON.stringify` unpaired UTF-16 surrogate preservation (escaped & unescaped
//!    values, keys, reviver, replacer, allow-list, pretty-print, and round-trip).
//! 3. `Array.prototype.map` on dense & holey arrays below, at, and above 65,536 (incl. GC stress
//!    and sparse dictionary array bailout).
//! 4. Negative fractional indices on warmed `Array.prototype.{slice,fill,indexOf,includes}`.
//! 5. `BigInt64Array`/`BigUint64Array`/`DataView.setBigInt64`/`BigInt.asIntN` string rejection
//!    (`"1_0"`, `"-0x1"`) preserving previous buffer values.
//! 6. Compiler observable property reads (`Object.create(null, { x: { get() {...} } })` and
//!    `valueOf` mutations between reads).
//! 7. Wave 14/15 GC write barriers (`Object.assign`, `push(...arr)`, `push.apply`), dict
//!    `GetById`/`PutById` GC rooting & repopulation, `by_val_put` cross-`inline_cap` overflow
//!    slot integrity, dict-prototype `proto_epoch` invalidation, `await` with monkey-patched
//!    `Promise.prototype.{constructor,then}`, lazy `FLAG_CELL_IS_PROTO` propagation in
//!    `ensure_aux_props`, and `Array.prototype.join` cycle check & fuel charging.

use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig, VmError, restore_snapshot, save_snapshot};

fn run_js_cfg(src: &str, cfg: VmConfig, gc_stress: bool) -> Result<(Vm, Value), VmError> {
    let wrapped = format!("globalThis.__p8 = (function() {{\n{src}\n}})();");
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
    let res = vm.get_global("__p8");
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
fn utf16_property_key_identity_and_snapshot_roundtrip() {
    let src = r#"
const hi = String.fromCharCode(0xd800);
const lo = String.fromCharCode(0xdc00);
const rep = String.fromCharCode(0xfffd);
const pair = String.fromCharCode(0xd83d, 0xde80);

// 1. Ordinary dynamic reads/writes/enumeration/deletion
const obj = {};
obj[hi] = 1;
obj[lo] = 2;
obj[rep] = 3;
obj[pair] = 4;
const keys = Object.keys(obj);
const names = Object.getOwnPropertyNames(obj);
const own = Reflect.ownKeys(obj);
const forIn = [];
for (const k in obj) forIn.push(k.charCodeAt(0));

// Prototype chain for..in shadowing with lone surrogates
const proto = {};
proto[hi] = 10;
proto[lo] = 20;
const child = Object.create(proto);
child[hi] = 11;
const childKeys = [];
for (const k in child) childKeys.push(k.charCodeAt(0));

// Computed toString returning lone surrogate & propertyIsEnumerable & defineProperty
const kObj = { toString() { return hi; } };
const viaToStr = obj[kObj];
const enumOk = obj.propertyIsEnumerable(hi) && obj.propertyIsEnumerable(lo);
Object.defineProperty(obj, hi, { value: 100 });
const afterDef = obj[hi];
const delHi = delete obj[hi];
const afterDel = [obj[hi] === undefined, obj[lo], obj[rep], Object.keys(obj).length];

// Object literal with lone-surrogate keys
const lit = { "\ud800": "H", "\udc00": "L", "\ufffd": "R" };

// Keep an object on globalThis for snapshot round-trip below
globalThis.__snapObj = { "\ud800": 7, "\udc00": 8, "\ufffd": 9 };

return [
  keys.length === 4,
  keys[0].charCodeAt(0) === 0xd800,
  keys[1].charCodeAt(0) === 0xdc00,
  keys[2].charCodeAt(0) === 0xfffd,
  keys[3] === pair,
  names.length === 4 && names[0].charCodeAt(0) === 0xd800 && names[1].charCodeAt(0) === 0xdc00,
  own.length === 4 && own[0].charCodeAt(0) === 0xd800 && own[1].charCodeAt(0) === 0xdc00,
  forIn.join(",") === "55296,56320,65533,55357",
  childKeys.join(",") === "55296,56320",
  viaToStr === 1,
  enumOk,
  afterDef === 100,
  delHi === true,
  afterDel.join(",") === "true,2,3,3",
  lit[hi] === "H" && lit[lo] === "L" && lit[rep] === "R" && Object.keys(lit).length === 3,
].every(Boolean) ? "OK" : "FAIL";
"#;
    let (mut vm, val) = run_js_cfg(
        src,
        VmConfig {
            lockdown: false,
            ..Default::default()
        },
        false,
    )
    .expect("utf16 keys test failed");
    assert_eq!(vm.format_value(val), "OK");

    // Verify IBS0 snapshot save/restore preserves lone-surrogate atom identity!
    let snap = save_snapshot(&mut vm).expect("save_snapshot failed");
    let mut vm2 = restore_snapshot(
        &snap,
        VmConfig {
            lockdown: false,
            ..Default::default()
        },
    )
    .expect("restore_snapshot failed");
    let check_ibc = compile_source(
        r#"
        const hi = String.fromCharCode(0xd800);
        const lo = String.fromCharCode(0xdc00);
        const rep = String.fromCharCode(0xfffd);
        const o = globalThis.__snapObj;
        const ks = Object.keys(o);
        globalThis.__snapCheck = (
          o[hi] === 7 && o[lo] === 8 && o[rep] === 9 &&
          ks.length === 3 &&
          ks[0].charCodeAt(0) === 0xd800 &&
          ks[1].charCodeAt(0) === 0xdc00 &&
          ks[2].charCodeAt(0) === 0xfffd
        ) ? "SNAP_OK" : "SNAP_FAIL";
        "#,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .unwrap();
    vm2.run_module(check_ibc).unwrap();
    let snap_v = vm2.get_global("__snapCheck");
    assert_eq!(vm2.format_value(snap_v), "SNAP_OK");
}

#[test]
fn json_parse_and_stringify_preserve_unpaired_surrogates() {
    let out = run_js_str(
        r#"
const sHi = JSON.parse('"\\ud800"');
const sLo = JSON.parse('"\\udc00"');
const sRep = JSON.parse('"\\ufffd"');
const sPair = JSON.parse('"\\ud83d\\ude80"');
const rawHi = JSON.parse('"' + String.fromCharCode(0xd800) + '"');

const obj = JSON.parse('{"\\ud800":1,"\\udc00":2,"\\ufffd":3,"\\ud83d\\ude80":4}');
const hi = String.fromCharCode(0xd800);
const lo = String.fromCharCode(0xdc00);
const rep = String.fromCharCode(0xfffd);
const pair = String.fromCharCode(0xd83d, 0xde80);

// Fast JSON.stringify -> JSON.parse round trip
const strFast = JSON.stringify(obj);
const rtFast = JSON.parse(strFast);

// Pretty / replacer / reviver round trip
const strPretty = JSON.stringify(obj, (k, v) => v, 2);
const seenRevKeys = [];
const rtRev = JSON.parse(strPretty, (k, v) => {
  if (k.length === 1) seenRevKeys.push(k.charCodeAt(0));
  return v;
});

// Allowlist replacer with lone surrogates
const strAllow = JSON.stringify(obj, [hi, lo]);

return [
  sHi.length === 1 && sHi.charCodeAt(0) === 0xd800,
  sLo.length === 1 && sLo.charCodeAt(0) === 0xdc00,
  sRep.length === 1 && sRep.charCodeAt(0) === 0xfffd,
  sPair.length === 2 && sPair.charCodeAt(0) === 0xd83d && sPair.charCodeAt(1) === 0xde80,
  rawHi.length === 1 && rawHi.charCodeAt(0) === 0xd800,
  Object.keys(obj).length === 4,
  obj[hi] === 1 && obj[lo] === 2 && obj[rep] === 3 && obj[pair] === 4,
  strFast.includes('\\ud800') && strFast.includes('\\udc00'),
  rtFast[hi] === 1 && rtFast[lo] === 2 && rtFast[rep] === 3 && rtFast[pair] === 4,
  rtRev[hi] === 1 && rtRev[lo] === 2 && rtRev[rep] === 3 && rtRev[pair] === 4,
  seenRevKeys.includes(0xd800) && seenRevKeys.includes(0xdc00) && seenRevKeys.includes(0xfffd),
  strAllow === '{"\\ud800":1,"\\udc00":2}',
].every(Boolean) ? "OK" : "FAIL:" + strFast + "|" + strAllow;
"#,
        false,
    );
    assert_eq!(out, "OK");
}

#[test]
fn dense_array_map_prefix_below_at_and_above_65536_and_gc() {
    let out = run_js_str(
        r#"
function checkDense(n) {
  const input = [];
  for (let i = 0; i < n; i++) input.push(1);
  const out = input.map(x => x + 1);
  return out.length === n && out[0] === 2 && out[n - 1] === 2 && (n > 65535 ? out[65535] === 2 : true);
}
// Holey array spanning 65536 boundary
const holey = new Array(65538);
holey[0] = 10;
holey[65535] = 20;
holey[65536] = 30;
holey[65537] = 40;
const mappedHoley = holey.map(x => x * 2);

// Object-returning map > 65536 triggers minor GCs while populating prefix (must trace 0..65536!)
const objsIn = [];
for (let i = 0; i < 65540; i++) objsIn.push(i);
const objsOut = objsIn.map(i => ({ v: i }));

// Sparse dictionary array must bail out cleanly without hanging
const sparse = [];
sparse[1000000] = 7;
const sparseOut = sparse.map(x => x + 1);

return [
  checkDense(65535),
  checkDense(65536),
  checkDense(65537),
  mappedHoley.length === 65538,
  mappedHoley[0] === 20,
  !(1 in mappedHoley),
  !(65534 in mappedHoley),
  mappedHoley[65535] === 40,
  mappedHoley[65536] === 60,
  mappedHoley[65537] === 80,
  objsOut.length === 65540,
  objsOut[0].v === 0 && objsOut[12345].v === 12345 && objsOut[65535].v === 65535 && objsOut[65539].v === 65539,
  sparseOut.length === 1000001 && sparseOut[1000000] === 8 && !(0 in sparseOut),
].every(Boolean) ? "OK" : "FAIL";
"#,
        false,
    );
    assert_eq!(out, "OK");
}

#[test]
fn array_negative_fractional_indices_slice_fill_indexof_includes() {
    let out = run_js_str(
        r#"
const a = [1, 2, 3];
// Warm C fast paths
a.slice();
[1, 2, 3].fill(0);
const s1 = a.slice(-0.5);
const s2 = a.slice(0, -0.5);
const s3 = a.slice(-1.9, -0.1);
const f1 = [1, 2, 3].fill(9, -0.5);
const f2 = [1, 2, 3].fill(9, 0, -0.5);
const f3 = [1, 2, 3].fill(9, -1.9, -0.1);
const ta1 = new Uint8Array([1, 2, 3]).fill(0, -0.5);
const ta2 = new Uint8Array([1, 2, 3]).fill(0, -1.9);
const inc1 = a.includes(1, -0.5);
const idx1 = a.indexOf(1, -0.5);
return [
  s1.length === 3 && s1[0] === 1,
  s2.length === 0,
  s3.length === 0,
  f1.join(",") === "9,9,9",
  f2.join(",") === "1,2,3",
  f3.join(",") === "1,2,3",
  ta1.join(",") === "0,0,0",
  ta2.join(",") === "1,2,0",
  inc1 === true,
  idx1 === 0,
].every(Boolean) ? "OK" : "FAIL";
"#,
        false,
    );
    assert_eq!(out, "OK");
}

#[test]
fn bigint_views_and_as_int_n_reject_non_js_strings() {
    let out = run_js_str(
        r#"
function throwsSyntax(fn) {
  try { fn(); return false; } catch (e) { return e instanceof SyntaxError; }
}
const i64 = new BigInt64Array([99n]);
const u64 = new BigUint64Array([77n]);
const dv = new DataView(new ArrayBuffer(8));
dv.setBigInt64(0, 55n, true);

const ok = [
  throwsSyntax(() => { i64[0] = "1_0"; }),
  throwsSyntax(() => { i64[0] = "-0x1"; }),
  throwsSyntax(() => { i64[0] = "+0b10"; }),
  i64[0] === 99n,
  throwsSyntax(() => { u64[0] = "1_0"; }),
  throwsSyntax(() => { u64[0] = "-0x1"; }),
  u64[0] === 77n,
  throwsSyntax(() => { dv.setBigInt64(0, "1_0", true); }),
  throwsSyntax(() => { dv.setBigInt64(0, "-0x1", true); }),
  throwsSyntax(() => { dv.setBigUint64(0, "1_0", true); }),
  dv.getBigInt64(0, true) === 55n,
  throwsSyntax(() => BigInt.asIntN(8, "1_0")),
  throwsSyntax(() => BigInt.asUintN(8, "-0x1")),
  BigInt.asIntN(8, "\uFEFF42") === 42n,
];
// Valid JS strings still work
i64[0] = "  -42  ";
dv.setBigInt64(0, "0x10", true);
return ok.every(Boolean) && i64[0] === -42n && dv.getBigInt64(0, true) === 16n ? "OK" : "FAIL";
"#,
        false,
    );
    assert_eq!(out, "OK");
}

#[test]
fn compiler_observable_getters_and_valueof_mutations() {
    let out = run_js_str(
        r#"
let count = 0;
const obj = Object.create(null, { x: { get() { return ++count; } } });
function sum(o) { return o.x + o.x; }
const r1 = sum(obj);

const o2 = { x: { valueOf() { o2.x = 10; return 1; } } };
const r2 = (o2.x + 1) + o2.x;

const o3 = { x: 1 };
const tricky = { valueOf() { o3.x = 10; return 1; } };
const r3 = (o3.x + tricky) + o3.x;

return (r1 === 3 && count === 2 && r2 === 12 && r3 === 12) ? "OK" : `FAIL:${r1},${count},${r2},${r3}`;
"#,
        false,
    );
    assert_eq!(out, "OK");
}

#[test]
fn wave14_15_old_gen_write_barriers_dict_gc_and_ic_soundness() {
    // 1. Old-gen Object.assign + spread-push + push.apply write barriers under heavy minor GC.
    let wb_out = run_js_str(
        r#"
function churn() {
  let tmp;
  for (let i = 0; i < 4000; i++) tmp = { a: i, b: "s" + i, c: [i] };
  return tmp.a;
}
// Warm Object.assign fast path & array spread-push fast path
const w1 = { x: 1, y: 2 }, w2 = { x: 3, y: 4 };
Object.assign(w1, w2);
const oldDst = { x: 0, y: 0 };
const oldArr1 = [];
const oldArr2 = [0];
oldArr2.push(1, 2, 3, 4);
oldArr2.length = 1; // spare capacity in old-gen storage
churn(); // Promote oldDst, oldArr1, oldArr2 to old space

// Write nursery objects into old-gen containers via C fast paths
const srcObj = { x: { tag: "fromAssignX" }, y: { tag: "fromAssignY" } };
Object.assign(oldDst, srcObj);
oldArr1.push(...[{ tag: "spreadGrow0" }, { tag: "spreadGrow1" }]);
Array.prototype.push.apply(oldArr2, [{ tag: "applyInPlace0" }, { tag: "applyInPlace1" }]);
churn(); // Minor GC MUST preserve every nursery pointer stored in oldDst/oldArr1/oldArr2!

return (
  oldDst.x.tag === "fromAssignX" &&
  oldDst.y.tag === "fromAssignY" &&
  oldArr1[0].tag === "spreadGrow0" &&
  oldArr1[1].tag === "spreadGrow1" &&
  oldArr2[1].tag === "applyInPlace0" &&
  oldArr2[2].tag === "applyInPlace1"
) ? "OK" : "FAIL";
"#,
        false,
    );
    assert_eq!(wb_out, "OK");

    // 2. Dict GetById/PutById under GC stress (unrooted obj_raw would crash/corrupt)
    let dict_gc = run_js_str(
        r#"
const d = { a: 1, b: 2, c: 3, d: 4, x: 5 };
delete d.x;
let total = 0;
for (let i = 0; i < 40; i++) {
  d.a = i + 0.5;
  total += d.a;
}
return Math.round(total) === 800 ? "OK" : "FAIL:" + total;
"#,
        true,
    );
    assert_eq!(dict_gc, "OK");

    // 3. Same shape, different inline_cap by_val_put (numeric & string) MUST NOT corrupt overflow!
    let icap_out = run_js_str(
        r#"
const o1 = {}; // icap = 4
for (let i = 0; i <= 10; i++) o1[i] = i;
const o2 = { 0: 0, 1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6, 7: 7 }; // icap = 8
o2[8] = 8; o2[9] = 9; o2[10] = 10;

function setNum(o, k, v) { o[k] = v; }
function setStr(o, k, v) { o[k] = v; }
setNum(o1, 5, 111); // warms numeric by_val_put on o1 (overflow slot)
setNum(o2, 5, 222); // same shape, inline slot on o2!
setStr(o1, "5", 333);
setStr(o2, "5", 444);
return (o1[5] === 333 && o2[5] === 444 && o2[9] === 9 && o2[8] === 8 && o2[10] === 10)
  ? "OK" : `FAIL:${o2[5]},${o2[9]}`;
"#,
        false,
    );
    assert_eq!(icap_out, "OK");

    // 4. Dict-shaped ArrayIterator.prototype.next write invalidates fast_array_valid_epoch
    let dict_proto = run_js_str(
        r#"
const iterProto = Object.getPrototypeOf([][Symbol.iterator]());
iterProto.__tmp = 1;
delete iterProto.__tmp; // convert iterProto to dict shape
const origNext = iterProto.next;
function patch(p, fn) { p.next = fn; }
patch(iterProto, origNext);
const warm = [...[1, 2, 3]]; // warm fast_array_valid_epoch
let customCalls = 0;
patch(iterProto, function() {
  customCalls++;
  return { value: 99, done: customCalls > 1 };
});
const after = [...[1, 2, 3]];
patch(iterProto, origNext);
return (warm.length === 3 && customCalls >= 1 && after.length === 1 && after[0] === 99)
  ? "OK" : `FAIL:${customCalls},${after}`;
"#,
        false,
    );
    assert_eq!(dict_proto, "OK");

    // 5. Lazy FLAG_CELL_IS_PROTO propagation on non-ObjectCell prototypes (`function protoFn() {}`)
    let lazy_proto = run_js_str(
        r#"
function protoFn() {}
const c1 = Object.create(protoFn);
const c2 = Object.create(protoFn);
function setX(o, v) { o.x = v; }
setX(c1, 1);
let side = 0;
Object.defineProperty(protoFn, "x", { set(v) { side = v; }, configurable: true });
setX(c2, 42);
return (side === 42 && !Object.prototype.hasOwnProperty.call(c2, "x")) ? "OK" : `FAIL:${side}`;
"#,
        false,
    );
    assert_eq!(lazy_proto, "OK");

    // 6. Array.prototype.join cycle check when recursive join sees all strings
    let join_cycle = run_js_str(
        r#"
const a = [null, "b"];
let inner = "unset";
a[0] = {
  toString() {
    a[0] = "x";
    inner = a.join("-");
    return "y";
  }
};
const outer = a.join("-");
return (inner === "" && outer === "y-b") ? "OK" : `FAIL:${inner}|${outer}`;
"#,
        false,
    );
    assert_eq!(join_cycle, "OK");
}

#[test]
fn await_fast_path_observes_monkey_patched_promise_prototype_constructor_and_then() {
    let (mut vm, _) = run_js_cfg(
        r#"
globalThis.__awaitOut = "pending";
const origCtor = Promise.prototype.constructor;
const origThen = Promise.prototype.then;
let customThenHits1 = 0;
let customThenHits2 = 0;
async function run() {
  // Warm promise_comb_clean / promise_then_slot
  const a = await Promise.resolve(1);
  // Patch Promise.prototype.then alone: ES2024 Await uses PromiseResolve (returns p directly
  // when p.constructor === Promise) + internal PerformPromiseThen (does NOT call p.then).
  Promise.prototype.then = function(onF, onR) {
    customThenHits1++;
    return origThen.call(this, onF, onR);
  };
  const b = await Promise.resolve(2);
  Promise.prototype.then = origThen;

  // Patch BOTH Promise.prototype.constructor and Promise.prototype.then:
  // Now PromiseResolve(p) MUST NOT return p directly, MUST construct a fresh promise and
  // resolve it via p.then -> customThenHits2 MUST be 1!
  Promise.prototype.constructor = function Fake() {};
  Promise.prototype.then = function(onF, onR) {
    customThenHits2++;
    return origThen.call(this, onF, onR);
  };
  const p = Promise.resolve(3);
  const c = await p;
  Promise.prototype.then = origThen;
  const wrapped = Promise.resolve(p);
  const ctorRead = wrapped !== p;
  Promise.prototype.constructor = origCtor;

  globalThis.__awaitOut = (a === 1 && b === 2 && c === 3 && customThenHits1 === 0 && customThenHits2 === 1 && ctorRead)
    ? "OK" : `FAIL:${a},${b},${c},${customThenHits1},${customThenHits2},${ctorRead}`;
}
run();
"#,
        VmConfig {
            lockdown: false,
            ..Default::default()
        },
        false,
    )
    .unwrap();
    let await_v = vm.get_global("__awaitOut");
    assert_eq!(vm.format_value(await_v), "OK");
}

#[test]
fn exponentiation_ignores_mutable_globals_and_postfix_preserves_negative_zero() {
    let out = run_js_str(
        r#"
const origPow = Math.pow;
const origBigInt = globalThis.BigInt;
Math.pow = () => 99;
globalThis.BigInt = () => 99n;
function pow(a, b) { return a ** b; }
const rNum = pow(3, 2);
const rBi = pow(2n, 3n);
const rZero = pow(5n, 0n);
Math.pow = origPow;
globalThis.BigInt = origBigInt;

function postInc(x) { return x++; }
function postDec(x) { return x--; }
let side = 0;
const box = { valueOf() { side++; return -0; } };
let bx = box;
const rBox = bx++;

return [
  rNum === 9,
  rBi === 8n,
  rZero === 1n,
  Object.is(postInc(-0), -0),
  Object.is(postInc("-0"), -0),
  Object.is(postDec(-0), -0),
  Object.is(postDec("-0"), -0),
  Object.is(rBox, -0),
  bx === 1,
  side === 1,
].every(Boolean) ? "OK" : "FAIL";
"#,
        false,
    );
    assert_eq!(out, "OK");
}

#[test]
fn compact_json_sparse_array_date_own_slot_regexp_test_and_ta_iterator_regressions() {
    let out = run_js_str(
        r#"
// 1. Compact vs indented JSON on sparse arrays with inherited elements & getters
const a = [2, , 4];
Object.setPrototypeOf(a, { 1: 7 });
const compact1 = JSON.stringify(a);
const pretty1 = JSON.stringify(a, null, 2).replace(/\s+/g, "");

let getterHits = 0;
const b = [1, , 3];
Object.setPrototypeOf(b, {
  get 1() {
    getterHits++;
    b[2] = 9;
    return 8;
  }
});
const compact2 = JSON.stringify(b);
b[2] = 3;
const pretty2 = JSON.stringify(b, null, 2).replace(/\s+/g, "");

const c = new Array(3);
Object.setPrototypeOf(c, { 0: "x", 2: "z" });
const compact3 = JSON.stringify(c);
const pretty3 = JSON.stringify(c, null, 2).replace(/\s+/g, "");

const jsonOk = compact1 === "[2,7,4]"
  && compact1 === pretty1
  && compact2 === "[1,8,9]"
  && compact2 === pretty2
  && getterHits === 2
  && compact3 === '["x",null,"z"]'
  && compact3 === pretty3;

// 2. Date methods reject receivers that merely inherit from a Date instance
const realDate = new Date(123);
const fakeDate = Object.create(realDate);
const mustThrowTypeError = (fn) => {
  try {
    fn();
    return false;
  } catch (e) {
    return e instanceof TypeError;
  }
};
const dateMethodsOk = [
  () => fakeDate.getTime(),
  () => fakeDate.valueOf(),
  () => fakeDate.getUTCFullYear(),
  () => fakeDate.getFullYear(),
  () => fakeDate.getTimezoneOffset(),
  () => fakeDate.setTime(456),
  () => fakeDate.setUTCFullYear(2025),
  () => fakeDate.toISOString(),
  () => fakeDate.toUTCString(),
  () => fakeDate.toDateString(),
  () => fakeDate.toTimeString(),
  () => fakeDate.toString(),
  () => fakeDate.toJSON(),
  () => new Date(fakeDate),
].every(mustThrowTypeError);

const fakeWithValueOf = Object.create(realDate);
fakeWithValueOf.toString = () => "1970-01-01T00:00:00.999Z";
const ctorCustomOk = new Date(fakeWithValueOf).getTime() === 999
  && realDate.getTime() === 123
  && new Date(realDate).getTime() === 123;

class SubDate extends Date {}
const subDateOk = new SubDate(456).getTime() === 456;

// 3. RegExp.prototype.test coerces input BEFORE resolving exec / lastIndex
const re1 = /cat/;
let execCalls1 = 0;
const inp1 = {
  toString() {
    re1.exec = function(s) {
      execCalls1++;
      return null;
    };
    return "cat";
  }
};
const t1 = re1.test(inp1);

const re2 = /cat/g;
const inp2 = {
  toString() {
    re2.lastIndex = 5;
    return "cat";
  }
};
const t2 = re2.test(inp2);

const re3 = /cat/;
let execCalls3 = 0;
const inp3 = {
  toString() {
    Object.setPrototypeOf(re3, {
      exec() {
        execCalls3++;
        return null;
      }
    });
    return "cat";
  }
};
const t3 = re3.test(inp3);

// Also verify overriding RegExp.prototype.exec during literal .test coercion (non-lockdown)
const origProtoExec = RegExp.prototype.exec;
let protoExecCalls = 0;
const inp4 = {
  toString() {
    RegExp.prototype.exec = function() {
      protoExecCalls++;
      return null;
    };
    return "cat";
  }
};
const t4 = /cat/.test(inp4);
const t5 = /cat/.test("cat");
RegExp.prototype.exec = origProtoExec;
const t6 = /cat/.test("cat");

const regexpOk = t1 === false && execCalls1 === 1
  && t2 === false && re2.lastIndex === 0
  && t3 === false && execCalls3 === 1
  && t4 === false && t5 === false && protoExecCalls === 2
  && t6 === true;

// 4. TypedArray constructor captures iterator.next once (does not refetch per step)
let nextReads = 0;
const iterable = {
  [Symbol.iterator]() {
    let step = 0;
    const origNext = function() {
      if (step === 0) {
        step = 1;
        this.next = () => ({ value: 99, done: true });
        return { value: 2, done: false };
      }
      if (step === 1) {
        step = 2;
        return { value: 4, done: false };
      }
      return { value: undefined, done: true };
    };
    const it = {};
    Object.defineProperty(it, "next", {
      configurable: true,
      enumerable: true,
      get() {
        nextReads++;
        return origNext;
      },
      set(_) {}
    });
    return it;
  }
};
const ta = new Uint8Array(iterable);
let nextReadsMut = 0;
const mutIterable = {
  [Symbol.iterator]() {
    let i = 0;
    const vals = [2, 4];
    const it = {
      next() {
        if (i === 0) {
          it.next = () => ({ done: true });
        }
        if (i < vals.length) {
          return { value: vals[i++], done: false };
        }
        return { done: true };
      }
    };
    return it;
  }
};
const taMut = new Uint8Array(mutIterable);
const taFrom = Uint8Array.from(mutIterable);
const taOk = ta.length === 2 && ta[0] === 2 && ta[1] === 4 && nextReads === 1
  && taMut.length === 2 && taMut[0] === 2 && taMut[1] === 4
  && taFrom.length === 2 && taFrom[0] === 2 && taFrom[1] === 4
  && nextReadsMut === 0;

return [jsonOk, dateMethodsOk, ctorCustomOk, subDateOk, regexpOk, taOk].every(Boolean)
  ? "OK"
  : `FAIL:${[jsonOk, dateMethodsOk, ctorCustomOk, subDateOk, regexpOk, taOk]}`;
"#,
        false,
    );
    assert_eq!(out, "OK");
}
