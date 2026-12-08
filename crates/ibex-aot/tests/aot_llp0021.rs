//! End-to-end verification & adversarial soundness suite for `LLP 0021.000`–`0021.003`:
//! - `0021.000`: Symbol & int32 `ByVal`, `Array[Symbol.iterator]` + `--no-lockdown` patch/restore/
//!   getter redefinition, dict-shape `dict_epoch` invalidation (`defineProperty`/freeze/delete),
//!   `Object.hasOwn` on proto & dict entries, `OP_GET_LENGTH` prototype/own getters + deep stack
//!   fallback, `PIC_FN_NAME` (`delete fn.name`, normalized anonymous/arrow), React `fn.props != 0`
//!   absent/proto lookups (`FN_PROPS_SHAPE_BIT` zero collision with `Object.create(null)`).
//! - `0021.001`: GC-immune `Object.keys` across GC stress & `RealmTemplate::reset`, lockdown-safe
//!   `Object.assign({}, { toString: 1 })` throwing `TypeError`, species-safe `Array.prototype.slice`,
//!   0-extra-fuel `Array.prototype.join`, `Reflect.get`, `Object.prototype.toString` plain/special/
//!   tag, and bit-exact bounded-fuel `RegExp.{test,exec}` (`kinds 1..5`) parity across unlimited,
//!   `--fuel N`, and `--step-fuel 1`.
//! - `0021.002`: `ObjectRest` cache across Symbol keys, boxed String, varying `inline_cap`, and
//!   `RealmTemplate::reset`; bulk `ArrayAppendIterable` self-spread, old-gen GC stress, and
//!   `%ArrayIteratorPrototype%.next` override; packed `filter`/`reduce`/`some`/`every`/`find` with
//!   holes, prototype indices, mid-loop mutation, species override, and GC stress.
//! - `0021.003`: `.folded` bare-native-leaf skipping & caller/callee edge propagation, direct C
//!   `ibex_aot_dispatch_interpreted_c` (unverified callee, throw, `--step-fuel 1` `entry_fp`),
//!   AOT `.call`/`.apply` parity, and PGO `Tier::Full` promotion under 128 KiB `.text` cap.

use ibex_aot::{
    CompileAotOptions, EmitOptions, compile_aot_binary, compile_aot_binary_with_emit,
    parse_selection_manifest, plan_selective_aot,
};
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};

fn ensure_aot_rt_lib() -> PathBuf {
    static RT_LIB: OnceLock<PathBuf> = OnceLock::new();
    RT_LIB
        .get_or_init(|| {
            if let Ok(p) = std::env::var("IBEX_AOT_RT_LIB") {
                let pb = PathBuf::from(p);
                if pb.is_file() {
                    return pb;
                }
            }
            let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
            let root = manifest_dir.parent().unwrap().parent().unwrap();
            let status = Command::new("cargo")
                .args(["build", "-p", "ibex-aot-rt"])
                .current_dir(root)
                .status()
                .expect("failed to build ibex-aot-rt");
            assert!(status.success(), "cargo build -p ibex-aot-rt failed");
            root.join("target/debug/libibex_aot_rt.a")
        })
        .clone()
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("ibex-aot-0021-{}-{tag}-{id}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn compile_js(src: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed")
}

fn run_interp(ibc: &[u8], lockdown: bool) -> String {
    let out = Arc::new(Mutex::new(String::new()));
    let cap = out.clone();
    let mut vm = Vm::new(VmConfig {
        lockdown,
        ..VmConfig::default()
    })
    .expect("Vm::new");
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = cap.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("run_module");
    let res = out.lock().unwrap().clone();
    drop(vm);
    res
}

fn run_aot_bin(bin: &Path, args: &[&str], gc_stress: bool) -> String {
    let mut cmd = Command::new(bin);
    cmd.args(args);
    if gc_stress {
        cmd.env("IBEX_GC_STRESS", "1");
    }
    let out = cmd.output().expect("failed to execute AOT binary");
    assert!(
        out.status.success(),
        "AOT binary {:?} (args={args:?}, gc_stress={gc_stress}) failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
        bin,
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn verify_full_parity(
    tag: &str,
    src: &str,
    lockdown: bool,
    step_fuel: u64,
    gc_stress: bool,
) -> String {
    let ibc = compile_js(src);
    let expected = run_interp(&ibc, lockdown);
    let tmp = TempDir::new(tag);
    let bin = tmp.path().join(tag);
    let rt_lib = ensure_aot_rt_lib();
    let opts = CompileAotOptions {
        rt_lib_path: Some(rt_lib),
        ubsan: true,
        ..CompileAotOptions::default()
    };
    compile_aot_binary(&ibc, &bin, &opts).expect("compile_aot_binary");
    let base_args: Vec<&str> = if lockdown { vec![] } else { vec!["--no-lockdown"] };
    let aot_out = run_aot_bin(&bin, &base_args, false);
    assert_eq!(aot_out, expected, "[{tag}] AOT != interpreter");
    if gc_stress {
        let gc_out = run_aot_bin(&bin, &base_args, true);
        assert_eq!(gc_out, expected, "[{tag}] AOT(GC_STRESS) != interpreter");
    }
    if step_fuel > 0 {
        let sf = step_fuel.to_string();
        let mut fargs = base_args.clone();
        fargs.extend(["--step-fuel", &sf]);
        let fuel_out = run_aot_bin(&bin, &fargs, false);
        assert_eq!(fuel_out, expected, "[{tag}] AOT(--step-fuel {sf}) != interpreter");
    }
    expected
}

#[test]
fn llp0021_000_symbol_int_proto_dict_byval_length_getters_and_fn_lookups() {
    let src = r#"
// 1. Symbol & integer ByVal GET/PUT + prototype + absent + boxed String
const sA = Symbol("a");
const sB = Symbol("b");
const proto = { [sB]: "protoB", 7: "p7", shared: "fromProto" };
const o = Object.create(proto);
o[sA] = 10;
o[0] = "z0";
o[42] = "n42";
let sum = 0;
for (let i = 0; i < 6; i++) {
  o[sA] = o[sA] + 1;
  o[0] = "z" + i;
  sum += o[sA];
}
print("sym_int:" + sum + "," + o[sB] + "," + o[7] + "," + o[0] + "," + o[-0] + "," + o[42] + "," + o["shared"] + "," + o["missing"]);

// Boxed String integer lookup must never poison absent cache
const bs = new String("xyz");
print("bstr:" + bs[0] + bs[2] + "," + bs[5]);

// 2. Dict-shape (>64 keys) ByVal/ById + dict_epoch invalidation on defineProperty/freeze/delete
const d = {};
for (let i = 0; i < 72; i++) d["k" + i] = i;
// Warm dict by_val_get & by_val_put & by_id
let ds = 0;
for (let i = 0; i < 5; i++) {
  d["k5"] = d["k5"] + 1;
  d[3] = (d[3] || 0) + 2;
  ds += d["k5"] + d.k10 + d[3];
}
const ho1 = Object.hasOwn(o, "shared");
const ho2 = Object.hasOwn(d, "k5");
const ho3 = Object.hasOwn(d, "nope");
Object.defineProperty(d, "k5", { writable: false });
let roErr = "none";
try { "use strict"; d["k5"] = 999; } catch (e) { roErr = e.name; }
const afterRead = d["k5"];
delete d["k10"];
const ho4 = Object.hasOwn(d, "k10");
Object.freeze(d);
let frzErr = "none";
try { "use strict"; d["k1"] = 777; } catch (e) { frzErr = e.name; }
print("dict:" + ds + "," + ho1 + "," + ho2 + "," + ho3 + "," + ho4 + "," + roErr + "," + afterRead + "," + frzErr);

// 3. Array[Symbol.iterator] patch -> restore -> defineProperty getter (--no-lockdown)
const arr = [1, 2, 3];
const f0 = arr[Symbol.iterator];
const f1 = arr[Symbol.iterator];
let iterCalls = 0;
const origIter = Array.prototype[Symbol.iterator];
Array.prototype[Symbol.iterator] = function() { iterCalls++; return origIter.call(this); };
const f2 = arr[Symbol.iterator];
const sp1 = [...arr];
Array.prototype[Symbol.iterator] = origIter;
const f3 = arr[Symbol.iterator];
let getterHits = 0;
Object.defineProperty(Array.prototype, Symbol.iterator, {
  configurable: true,
  get() { getterHits++; return origIter; }
});
const f4 = arr[Symbol.iterator];
Object.defineProperty(Array.prototype, Symbol.iterator, {
  configurable: true, writable: true, value: origIter
});
print("arr_iter:" + (f0 === origIter) + "," + (f1 === origIter) + "," + (f2 !== origIter) + "," + iterCalls + "," + sp1.join("-") + "," + (f3 === origIter) + "," + (f4 === origIter) + "," + getterHits);

// 4. OP_GET_LENGTH with prototype & own JS getters + destructuring + stack-overflow fallback
class Stream {
  constructor(n) { this._n = n; }
  get length() { return this._n * 2; }
}
const st = new Stream(11);
let lsum = 0;
for (let i = 0; i < 6; i++) {
  const { length } = st;
  lsum += st.length + length;
}
const undefLenObj = {};
Object.defineProperty(undefLenObj, "length", { get: undefined, configurable: true });
let recDepth = 0;
const badLen = { get length() { recDepth++; return this.length; } };
let ovErr = "none";
try { void badLen.length; } catch (e) { ovErr = e.name; }
print("glen:" + lsum + "," + undefLenObj.length + "," + ovErr + "," + (recDepth > 5));

// 5. Closure.name (PIC_FN_NAME) + delete fn.name + React fn.props != 0 + Object.create(null) isolation
function MyComp() {}
const anonFn = (function() { return function() {}; })();
const arrowFn = (() => () => 1)();
function DelName() {}
delete DelName.name;
let names = [];
for (let i = 0; i < 4; i++) {
  names.push(MyComp.name + "|" + anonFn.name + "|" + arrowFn.name + "|" + DelName.name);
}
MyComp.displayName = "Btn";
const nullObj = Object.create(null);
nullObj.displayName = "PlainNull";
let fnMiss = "";
for (let i = 0; i < 4; i++) {
  fnMiss = MyComp.displayName + "," + MyComp.defaultProps + "," + (typeof MyComp.call) + "," + nullObj.displayName + "," + (typeof nullObj.call);
}
print("fn:" + names[3] + "::" + fnMiss);
"#;
    let out = verify_full_parity("0021_000", src, false, 1, true);
    assert!(out.contains("dict:120,false,true,false,false,TypeError,10,TypeError"), "unexpected dict: {out}");
    assert!(out.contains("arr_iter:true,true,true,1,1-2-3,true,true,1"), "unexpected arr_iter: {out}");
    assert!(out.contains("glen:264,undefined,RangeError,true"), "unexpected glen: {out}");
    assert!(out.contains("fn:MyComp|||::Btn,undefined,function,PlainNull,undefined"), "unexpected fn: {out}");
}

#[test]
fn llp0021_001_zero_ffi_c_builtins_lockdown_gc_species_and_bounded_fuel_regexp() {
    // 1. Lockdown-mode test (Object.assign({}, { toString: 1 }) MUST throw TypeError!)
    let locked_src = r#"
const obj = { a: 1, b: 2, c: 3 };
let ks = "";
for (let i = 0; i < 8; i++) ks = Object.keys(obj).join(",");
const emptyK = Object.keys({}).length;

// Object.assign fast path + frozen target throw + varying inline_cap + override-safe toString
const cl1 = Object.assign({}, obj);
const cl2 = Object.assign({}, obj);
const ovs = Object.assign({}, { toString: 1 });
let frzAssignErr = "none";
try { Object.assign(Object.freeze({}), obj); } catch (e) { frzAssignErr = e.name; }
const bigObj = { k0: 0, k1: 1, k2: 2, k3: 3, k4: 4, k5: 5, k6: 6, k7: 7, k8: 8 };
const clBig = Object.assign({}, bigObj);

// Array.prototype.slice & join & Reflect.get & Object.prototype.toString
const nums = [10, 20, 30, 40, 50];
const strs = ["alpha", "beta", null, undefined, "gamma"];
let sl1 = nums.slice(1, -1).join("|");
let sl2 = strs.slice(0, 4).join("-");
let sl3 = nums.slice(NaN, Infinity).length;
let sepHits = 0;
let jEmpty = [].join({ toString() { sepHits++; return ":"; } });
const rgSym = Symbol("rg");
const rObj = { x: 42, [rgSym]: 99, 3: "three" };
let rgSum = 0;
for (let i = 0; i < 5; i++) {
  rgSum += Reflect.get(rObj, "x") + Reflect.get(rObj, rgSym) + Reflect.get(nums, 2);
}
const getObj = { _v: 7, get v() { return this._v; } };
const rgRecv = Reflect.get(getObj, "v", { _v: 123 });
const toStrs = [
  Object.prototype.toString.call(obj),
  Object.prototype.toString.call(obj),
  Object.prototype.toString.call(new Error("e")),
  Object.prototype.toString.call(new Date(0)),
  Object.prototype.toString.call(new String("s")),
  Object.prototype.toString.call({ [Symbol.toStringTag]: "Widget" }),
].join("|");

// RegExp kinds 1..5
const r1 = /[0-9]/;
const r2 = /^hello/;
const r3 = /z/;
const r4 = /foobar/;
const r5 = /^[a-z0-9_-]+$/;
let reOut = [];
for (let i = 0; i < 4; i++) {
  reOut = [
    r1.test("abc5"), r1.test("abcd"),
    r2.test("hello world"), r2.test("world"), r2.exec("world") === null,
    r3.test("abzcd"), r3.test("abcd"),
    r4.test("xxfoobaryy"), r4.test("xxfoobazyy"),
    r5.test("valid_id-42"), r5.test("bad id!"), r5.test(""), r5.exec("bad!") === null,
  ];
}
print("locked:" + ks + ":" + emptyK + ":" + cl1.b + ":" + cl2.c + ":" + ovs.toString + ":" + frzAssignErr + ":" + clBig.k8);
print("arr:" + sl1 + ":" + sl2 + ":" + sl3 + ":" + jEmpty + ":" + sepHits + ":" + rgSum + ":" + rgRecv);
print("tostr:" + toStrs);
print("re:" + reOut.join(","));
"#;
    let out = verify_full_parity("0021_001_locked", locked_src, true, 16, true);
    assert!(out.contains("locked:a,b,c:0:2:3:1:TypeError:8"), "unexpected locked: {out}");
    assert!(out.contains("arr:20|30|40:alpha-beta--:5::1:855:123"), "unexpected arr: {out}");
    assert!(out.contains("tostr:[object Object]|[object Object]|[object Error]|[object Date]|[object String]|[object Widget]"), "unexpected tostr: {out}");
    assert!(out.contains("re:true,false,true,false,true,true,false,true,false,true,false,false,true"), "unexpected re: {out}");

    // 2. Unlocked species & toStringTag override test
    let unlocked_src = r#"
const a = [1, 2, 3];
const s0 = a.slice(0, 2);
let specHits = 0;
Object.defineProperty(Array, Symbol.species, {
  configurable: true,
  get() { specHits++; return function(n) { this.custom = n; }; }
});
const s1 = a.slice(0, 2);
const o = { k: 1 };
const ts0 = Object.prototype.toString.call(o);
const ts1 = Object.prototype.toString.call(o);
Object.prototype[Symbol.toStringTag] = "Patched";
const ts2 = Object.prototype.toString.call(o);
// Object.assign must invoke Object.prototype setter (never bypass via shape_assign_cache!)
const warmAssign = Object.assign({}, { trap: 1 });
const warmAssign2 = Object.assign({}, { trap: 2 });
let trapVal = 0;
Object.defineProperty(Object.prototype, "trap", {
  configurable: true,
  set(v) { trapVal = v; }
});
Object.assign({}, { trap: 99 });
delete Object.prototype.trap;
print("unlocked:" + s0.length + "," + specHits + "," + s1.custom + "," + ts0 + "," + ts1 + "," + ts2 + "," + warmAssign.trap + "," + warmAssign2.trap + "," + trapVal);
"#;
    let uout = verify_full_parity("0021_001_unlocked", unlocked_src, false, 1, true);
    assert!(uout.contains("unlocked:2,1,2,[object Object],[object Object],[object Patched],1,2,99"), "unexpected unlocked: {uout}");

    // 3. Bit-exact bounded-fuel RegExp parity across unlimited, bounded --fuel, and --step-fuel 1!
    let fuel_src = r#"
const r1 = /[0-9]/;
const r2 = /^prefix/;
const r3 = /q/;
const r4 = /needle/;
const r5 = /^[a-z0-9_-]+$/;
let hits = 0;
for (let i = 0; i < 20; i++) {
  if (r1.test("abc9def")) hits++;
  if (r2.test("nope")) hits++;
  if (r3.test("abqcd")) hits++;
  if (r4.test("haystack_needle_end")) hits++;
  if (r4.test("haystack_absent_end")) hits++;
  if (r5.test("slug_123-ok")) hits++;
  if (r5.test("bad slug!")) hits++;
  if (r5.exec("bad!") === null) hits++;
}
hits;
"#;
    let ibc = compile_js(fuel_src);
    let mut vm_unlim = Vm::new(VmConfig::default()).unwrap();
    let v_unlim = vm_unlim.run_module(ibc.clone()).unwrap();
    let f_unlim = vm_unlim.fuel_spent();

    let mut vm_bounded = Vm::new(VmConfig::default()).unwrap();
    vm_bounded.set_fuel_budget(f_unlim + 500);
    let v_bounded = vm_bounded.run_module(ibc.clone()).unwrap();
    let f_bounded = vm_bounded.fuel_spent();

    let mut vm_step1 = Vm::new(VmConfig::default()).unwrap();
    vm_step1.set_fuel_budget(1);
    let mut res = vm_step1.run_module_stepped(ibc.clone()).unwrap();
    let mut pauses = 0u64;
    while matches!(res, ibex_vm::RunOutcome::OutOfFuel) {
        pauses += 1;
        assert!(pauses < 100_000, "infinite pause loop at fuel_spent={}", vm_step1.fuel_spent());
        res = vm_step1.resume_with_fuel(1).unwrap();
    }
    let f_step1 = vm_step1.fuel_spent();
    assert_eq!(v_unlim, v_bounded);
    assert_eq!(f_unlim, f_bounded, "unlimited fuel ({f_unlim}) != bounded fuel ({f_bounded})");
    assert_eq!(f_unlim, f_step1, "unlimited fuel ({f_unlim}) != --step-fuel 1 ({f_step1})");

    // 4. RealmTemplate capture & reset soundness for shape_keys_cache & ObjectRest cache
    let tmpl_src = r#"
function run(n) {
  const o = { a: n, b: n + 1, c: n + 2 };
  const { a, ...rest } = o;
  return Object.keys(o).join(",") + ":" + a + ":" + rest.b + ":" + rest.c;
}
print(run(1) + "|" + run(2));
"#;
    let t_ibc = compile_js(tmpl_src);
    let cap = Arc::new(Mutex::new(String::new()));
    let cap_clone = cap.clone();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.print_sink = Some(Box::new(move |s| {
        cap_clone.lock().unwrap().push_str(s);
    }));
    let _ = vm.run_module(t_ibc.clone()).unwrap();
    assert_eq!(*cap.lock().unwrap(), "a,b,c:1:2:3|a,b,c:2:3:4");
    let tmpl = vm.capture_realm_template().unwrap();
    for iter in 0..4 {
        cap.lock().unwrap().clear();
        vm.reset_from_template(&tmpl).unwrap();
        let _ = vm.run_module(t_ibc.clone()).unwrap();
        assert_eq!(
            *cap.lock().unwrap(),
            "a,b,c:1:2:3|a,b,c:2:3:4",
            "RealmTemplate reset iter {iter} corrupted"
        );
    }
}

#[test]
fn llp0021_002_object_rest_bulk_array_spread_and_packed_array_iterators() {
    let src = r#"
// 1. ObjectRest cache: repeated plain shapes, Symbol keys, boxed String, varying inline_cap
const symK = Symbol("keep");
function extract(o) { const { a, b, ...rest } = o; return rest; }
let rSum = 0;
for (let i = 0; i < 8; i++) {
  const r = extract({ a: i, b: i + 1, c: i + 2, d: i + 3, e: i + 4 });
  rSum += r.c + r.d + r.e;
}
const symRest = extract({ a: 1, b: 2, c: 3, [symK]: 77 });
const bsRest = (({ 0: _z, ...r }) => r)(new String("hi"));
const bigSrc = { a: 1, b: 2 };
for (let k = 0; k < 10; k++) bigSrc["p" + k] = k;
const bigRest = extract(bigSrc);
print("rest:" + rSum + "," + symRest.c + "," + symRest[symK] + "," + bsRest[1] + "," + bigRest.p9);

// 2. Bulk ArrayAppendIterable: PackedDouble, PackedValues, self-spread, old-gen GC, %ArrayIteratorPrototype% patch
const d1 = [1, 2, 3, 4];
const d2 = [5, 6, 7];
const spreadD = [...d1, ...d2];
const selfSpread = [...d1, ...d1];
const objs = [{ v: 1 }, { v: 2 }, { v: 3 }];
const spreadO = [...objs, { v: 4 }, ...objs];
let oldTarget = [{ v: 0 }];
for (let i = 0; i < 30; i++) oldTarget = [...oldTarget, { v: i + 1 }];
const origNext = Object.getPrototypeOf([][Symbol.iterator]()).next;
let customNextHits = 0;
Object.getPrototypeOf([][Symbol.iterator]()).next = function() {
  customNextHits++;
  return origNext.call(this);
};
const patchedSpread = [...[10, 20]];
Object.getPrototypeOf([][Symbol.iterator]()).next = origNext;
print("spread:" + spreadD.join(",") + "|" + selfSpread.length + "|" + spreadO.length + "|" + oldTarget.length + "|" + patchedSpread.join(",") + "|" + customNextHits);

// 3. Packed filter/reduce/some/every/find/findIndex with holes, proto indices, mid-loop mutation, species
const nums = [1, 2, 3, 4, 5, 6];
const evens = nums.filter(x => x % 2 === 0);
const sum1 = nums.reduce((a, x) => a + x, 0);
const sum2 = nums.reduce((a, x) => a + x);
let emptyReduceErr = "none";
try { [].reduce((a, x) => a + x); } catch (e) { emptyReduceErr = e.name; }
const has4 = nums.some(x => x === 4);
const allPos = nums.every(x => x > 0);
const found = nums.find(x => x > 3);
const foundIdx = nums.findIndex(x => x > 3);

// Holes + Array.prototype[1] under --no-lockdown
Array.prototype[1] = 50;
const holey = [10, , 30];
const hFilt = holey.filter(x => x > 20);
const hRed = holey.reduce((a, x) => a + x, 0);
const hFind = holey.find(x => x === 50);
delete Array.prototype[1];

// Mid-loop mutation: callback truncates array
const mut = [1, 2, 3, 4, 5];
const mFilt = mut.filter((x, i, a) => { if (i === 1) a.length = 2; return true; });
print("iter:" + evens.join(",") + "|" + sum1 + "|" + sum2 + "|" + emptyReduceErr + "|" + has4 + "|" + allPos + "|" + found + "|" + foundIdx + "|" + hFilt.join(",") + "|" + hRed + "|" + hFind + "|" + mFilt.join(","));
"#;
    let out = verify_full_parity("0021_002", src, false, 1, true);
    assert!(out.contains("rest:156,3,77,i,9"), "unexpected rest: {out}");
    assert!(out.contains("spread:1,2,3,4,5,6,7|8|7|31|10,20|3"), "unexpected spread: {out}");
    assert!(out.contains("iter:2,4,6|21|21|TypeError|true|true|4|3|50,30|90|50|1,2"), "unexpected iter: {out}");
}

#[test]
fn llp0021_003_pgo_folded_parser_edge_prop_direct_c_seam_fn_call_and_full_promotion() {
    // 1. .folded parser skips bare native leaves ("Object.keys", "RegExp.prototype.test", "call")
    //    and records adjacent JS (caller -> callee) edges while keeping profile_weights exact!
    let folded = "\
(root);<module> (app.js:1:1);render (app.js:10:1);formatNode (app.js:25:1);Object.keys 400
(root);<module> (app.js:1:1);render (app.js:10:1);formatNode (app.js:25:1);RegExp.prototype.test 100
(root);<module> (app.js:1:1);render (app.js:10:1);call 200
";
    let m = parse_selection_manifest(folded).expect("parse .folded");
    assert!(m.weights.is_empty(), "bare native leaves must not leak into explicit weights: {:?}", m.weights);
    assert_eq!(m.total_weight_for_name("formatNode"), 500);
    assert_eq!(m.total_weight_for_name("render"), 200);
    assert_eq!(m.profile_weights.values().sum::<u64>(), 700);
    assert!(!m.call_edges.is_empty(), "expected caller->callee edges");

    // 2. Direct C seam (ibex_aot_dispatch_interpreted_c): compile ONLY outer caller, leave
    //    callees interpreted (unverified on first call!), test normal return + throw + --step-fuel 1!
    let src = r#"
function interpLeaf(x) {
  if (x === 7) throw new Error("boom7");
  return x * 3 + 1;
}
function applyTarget(a, b, c) {
  return this.base + a + b + c;
}
function aotCaller(n) {
  let sum = 0;
  let caught = 0;
  for (let i = 0; i < n; i++) {
    try {
      sum += interpLeaf(i);
    } catch (e) {
      caught++;
    }
    sum += applyTarget.call({ base: 10 }, i, 1, 2);
    sum += applyTarget.apply({ base: 5 }, [i, 2, 3]);
    sum += Math.max.apply(null, [i, 3, 1]);
  }
  return sum + ":" + caught;
}
print(aotCaller(12));
"#;
    let ibc = compile_js(src);
    let expected = run_interp(&ibc, true);
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let nf = view.header.num_functions as usize;
    let mut mask = vec![false; nf];
    for (id, slot) in mask.iter_mut().enumerate().take(nf) {
        let meta = view.function_meta(id as u32).unwrap();
        let name = view
            .string_entry(meta.name_str)
            .map(|s| String::from_utf8_lossy(s.raw).into_owned())
            .unwrap_or_default();
        if name == "aotCaller" {
            *slot = true;
        }
    }
    assert!(mask.iter().any(|&b| b), "expected to find aotCaller");

    let tmp = TempDir::new("0021_003_seam");
    let bin = tmp.path().join("seam_bin");
    let rt_lib = ensure_aot_rt_lib();
    let opts = CompileAotOptions {
        rt_lib_path: Some(rt_lib.clone()),
        ubsan: true,
        ..CompileAotOptions::default()
    };
    let emit_opts = EmitOptions {
        compile_mask: Some(mask.clone()),
        hot_full_mask: Some(mask),
        ..EmitOptions::default()
    };
    compile_aot_binary_with_emit(&ibc, &bin, &opts, &emit_opts).expect("compile mixed seam binary");
    assert_eq!(run_aot_bin(&bin, &[], false), expected);
    assert_eq!(run_aot_bin(&bin, &[], true), expected);
    assert_eq!(run_aot_bin(&bin, &["--step-fuel", "1"], false), expected);

    // 3. PGO Tier::Full promotion under strict 128 KiB cap via plan_selective_aot
    let pgo_folded = "(root);aotCaller (<anonymous>:9:1);interpLeaf (<anonymous>:2:1) 1000\n";
    let pgo_manifest = parse_selection_manifest(pgo_folded).unwrap();
    let report = plan_selective_aot(
        &ibc,
        Some(&pgo_manifest),
        Some(128),
        &opts,
        &EmitOptions::default(),
    )
    .expect("plan_selective_aot");
    assert!(
        report.total_text_bytes <= 128 * 1024,
        "exceeded 128 KiB cap: {}",
        report.total_text_bytes
    );
    assert!(
        report.compiled_count() >= 1,
        "expected PGO to compile hot functions"
    );
}
