//! Pass 8 AOT + interpreter parity & UBSan regression tests:
//! 1. Warmed `Array.prototype.slice` / `Array.prototype.fill` negative fractional indices (`-0.5`).
//! 2. `by_val_put` cross-`inline_cap` overflow slot integrity (numeric & string keys).
//! 3. `CallSuper(412)` 1-arg `super(x)` (`argc == 3`) clean AOT C codegen without excess initializers.
//! 4. Compiler observable getter (`Object.create(null, { x: { get() {...} } })`) & `valueOf` mutation.
//! 5. Old-gen `Object.assign` & spread-push write barriers under GC in AOT mode.

use ibex_aot::{CompileAotOptions, compile_aot_binary};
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
            let dbg = root.join("target/debug/libibex_aot_rt.a");
            assert!(dbg.is_file(), "missing {}", dbg.display());
            dbg
        })
        .clone()
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let id = SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("ibex-p8-aot-{}-{tag}-{id}", std::process::id()));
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

fn run_interpreted(ibc: &[u8]) -> String {
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..Default::default()
    })
    .unwrap();
    let buf = Arc::new(Mutex::new(String::new()));
    let buf2 = buf.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = buf2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("interpreter run failed");
    buf.lock().unwrap().trim().to_owned()
}

#[test]
fn pass8_aot_ubsan_parity_slice_fill_byval_super_getters_and_wb() {
    let (dir, rt) = (TempDir::new("pass8"), ensure_aot_rt_lib());
    let src = r#"
// 1. Warmed slice / fill negative fractional indices
const a = [1, 2, 3];
a.slice();
[1, 2, 3].fill(0);
const s1 = a.slice(-0.5);
const s2 = a.slice(0, -0.5);
const f1 = [1, 2, 3].fill(9, -0.5);
const f2 = [1, 2, 3].fill(9, 0, -0.5);

// 2. Cross-inline_cap by_val_put (numeric & string)
const o1 = {};
for (let i = 0; i <= 10; i++) o1[i] = i;
const o2 = { 0: 0, 1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 6, 7: 7 };
o2[8] = 8; o2[9] = 9; o2[10] = 10;
function putVal(o, k, v) { o[k] = v; }
putVal(o1, 5, 111);
putVal(o2, 5, 222);
putVal(o1, "5", 333);
putVal(o2, "5", 444);

// 3. CallSuper(412) with 1 arg (`argc == 3`)
class Base {
  constructor(x) { this.x = x * 2; }
}
class Derived extends Base {
  constructor(x) { super(x + 1); this.y = 7; }
}
const d = new Derived(20);

// 4. Observable getter & valueOf
let count = 0;
const gObj = Object.create(null, { x: { get() { return ++count; } } });
function sum(o) { return o.x + o.x; }
const gSum = sum(gObj);
const vo = { x: { valueOf() { vo.x = 10; return 1; } } };
const voSum = (vo.x + 1) + vo.x;

// 5. Old-gen write barriers for Object.assign & spread-push
function churn() {
  let t;
  for (let i = 0; i < 3000; i++) t = { k: i, s: "x" + i };
  return t.k;
}
Object.assign({ a: 1, b: 2 }, { a: 3, b: 4 });
const dst = { a: 0, b: 0 };
const arr = [];
churn();
Object.assign(dst, { a: { v: 101 }, b: { v: 202 } });
arr.push(...[{ v: 303 }, { v: 404 }]);
churn();

// 7. Exponentiation ignores mutable Math.pow/BigInt & postfix ++/-- preserves -0
const origPow = Math.pow;
const origBI = globalThis.BigInt;
Math.pow = () => 99;
globalThis.BigInt = () => 99n;
function sq(x) { return x ** 2; }
function bp(a, b) { return a ** b; }
const powOk = sq(3) === 9 && bp(2n, 3n) === 8n;
Math.pow = origPow;
globalThis.BigInt = origBI;
function postInc(x) { return x++; }
function postDec(x) { return x--; }
const postOk = Object.is(postInc(-0), -0) && Object.is(postInc("-0"), -0)
  && Object.is(postDec(-0), -0) && Object.is(postDec("-0"), -0);

// 8. Disjoint negative i16 vs 65535 by_val keys + frozen by_val_put + cross-icap negative overflow
const negObj = { [-1]: "neg", [65535]: "big" };
function getVal(o, k) { return o[k]; }
const negGetOk = getVal(negObj, -1) === "neg" && getVal(negObj, 65535) === "big"
  && getVal(negObj, -1) === "neg" && getVal(negObj, 65535) === "big";
putVal(negObj, -1, "neg2");
putVal(negObj, 65535, "big2");
putVal(negObj, -1, "neg3");
putVal(negObj, 65535, "big3");
const negPutOk = negObj[-1] === "neg3" && negObj[65535] === "big3";
const frz = Object.freeze({ [-1]: 10, 5: 20 });
const warm = { [-1]: 10, 5: 20 };
putVal(warm, -1, 11);
putVal(warm, 5, 21);
let threw = 0;
try { putVal(frz, -1, 99); } catch (e) { if (e instanceof TypeError) threw++; }
try { putVal(frz, 5, 99); } catch (e) { if (e instanceof TypeError) threw++; }
function strictPut(o, k, v) { "use strict"; o[k] = v; }
try { strictPut(frz, -1, 88); } catch (e) { if (e instanceof TypeError) threw++; }
try { strictPut(frz, 5, 88); } catch (e) { if (e instanceof TypeError) threw++; }
const frzOk = frz[-1] === 10 && frz[5] === 20 && threw === 4;

console.log([
  s1.length === 3 && s2.length === 0,
  f1.join(",") === "9,9,9" && f2.join(",") === "1,2,3",
  o1[5] === 333 && o2[5] === 444 && o2[9] === 9,
  d.x === 42 && d.y === 7,
  gSum === 3 && count === 2 && voSum === 12,
  dst.a.v === 101 && dst.b.v === 202 && arr[0].v === 303 && arr[1].v === 404,
  powOk && postOk,
  negGetOk && negPutOk && frzOk,
].join(","));
"#;
    let ibc = compile_source(
        src,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed");
    let expected = "true,true,true,true,true,true,true,true";
    assert_eq!(run_interpreted(&ibc), expected);

    let bin = dir.path().join("pass8_aot");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("AOT UBSan build failed");

    let out = Command::new(&bin)
        .arg("--no-lockdown")
        .output()
        .expect("failed to run pass8 AOT binary");
    assert!(
        out.status.success(),
        "AOT binary failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
}

#[test]
fn aot_parity_proto_method_spread_setter_and_suspending_tagged_templates() {
    let (dir, rt) = (TempDir::new("issues20261206"), ensure_aot_rt_lib());
    let src = r#"
"use strict";
// 1. Object-literal method named __proto__
const proto = { tag: 1 };
const oMethod = { __proto__() { return 12; } };
const oColon = { __proto__: proto };
const protoOk = Object.hasOwn(oMethod, "__proto__")
  && Object.getPrototypeOf(oMethod) === Object.prototype
  && oMethod.__proto__() === 12
  && !Object.hasOwn(oColon, "__proto__")
  && Object.getPrototypeOf(oColon) === proto;

// 2. Object spread over own setter (ordinary + generator + async)
let setN = 0;
const sp = { set total(v) { setN++; }, ...{ total: 12 } };
const spDesc = Object.getOwnPropertyDescriptor(sp, "total");
const spreadOk = setN === 0 && sp.total === 12 && spDesc.writable === true;

// 3 & 4. Parenthesized tagged template receiver + suspending tagged templates (yield + await)
const recvObj = {
  base: 10,
  tag(s, ...vals) {
    const b = this ? this.base : 0;
    return [this === recvObj, s.join("|"), vals.reduce((a, x) => a + x, b)];
  },
};
const parenOk = recvObj.tag`x`[0]
  && (recvObj.tag)`x`[0]
  && ((recvObj.tag))`x`[0]
  && (recvObj["tag"])`x`[0]
  && (recvObj?.tag)`x`[0]
  && !(0, recvObj.tag)`x`[0];

const add1 = (s, v) => v + 1;
function* genTag() {
  const a = add1`x${yield 1}y`;
  const b = (recvObj.tag)`p${yield 2}q${yield 3}r`;
  const c = { set total(v) { setN++; }, ...(yield 4) };
  const d = { a: yield 5, __proto__() { return 33; } };
  return a === 5
    && b[0] === true && b[1] === "p|q|r" && b[2] === 19
    && c.total === 77 && Object.getOwnPropertyDescriptor(c, "total").writable === true
    && Object.hasOwn(d, "__proto__") && Object.getPrototypeOf(d) === Object.prototype && d.__proto__() === 33;
}
const git = genTag();
git.next();
git.next(4);
git.next(4);
git.next(5);
git.next({ total: 77 });
const genOk = git.next(1).value === true && setN === 0;

(async () => {
  const a1 = add1`x${await 4}y`;
  const a2 = recvObj.tag`a${await 4}b${await 5}c`;
  const a3 = (recvObj.tag)`a${await 2}b${await 3}c`;
  const a4 = (recvObj[await Promise.resolve("tag")])`k${await 6}`;
  const spA = { set total(v) { setN++; }, ...(await Promise.resolve({ total: 99 })) };
  const pmA = { a: await 1, __proto__() { return 44; } };
  const asyncOk = a1 === 5
    && a2[0] === true && a2[1] === "a|b|c" && a2[2] === 19
    && a3[0] === true && a3[2] === 15
    && a4[0] === true && a4[2] === 16
    && setN === 0 && spA.total === 99 && Object.getOwnPropertyDescriptor(spA, "total").writable === true
    && Object.hasOwn(pmA, "__proto__") && Object.getPrototypeOf(pmA) === Object.prototype && pmA.__proto__() === 44;
  console.log([protoOk, spreadOk, parenOk, genOk, asyncOk].join(","));
})();
"#;
    let ibc = compile_source(
        src,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed");
    let expected = "true,true,true,true,true";
    // Interpreter run (drain microtasks after script)
    let interp_out = {
        let mut vm = Vm::new(VmConfig {
            lockdown: false,
            ..Default::default()
        })
        .unwrap();
        let buf = Arc::new(Mutex::new(String::new()));
        let buf2 = buf.clone();
        vm.print_sink = Some(Box::new(move |s| {
            let mut g = buf2.lock().unwrap();
            g.push_str(s);
            g.push('\n');
        }));
        vm.run_module(ibc.clone()).expect("interpreter run failed");
        vm.drain_microtasks().expect("drain_microtasks failed");
        buf.lock().unwrap().trim().to_owned()
    };
    assert_eq!(interp_out, expected);

    let bin = dir.path().join("issues20261206_aot");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("AOT UBSan build failed");

    let out = Command::new(&bin)
        .arg("--no-lockdown")
        .output()
        .expect("failed to run AOT binary");
    assert!(
        out.status.success(),
        "AOT binary failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
}

#[test]
fn aot_parity_json_date_regexp_test_and_typed_array_iterator() {
    let (dir, rt) = (TempDir::new("issues20261206_vm"), ensure_aot_rt_lib());
    let src = r#"
"use strict";
// 1. Compact vs indented JSON sparse array inherited elements
const a = [2, , 4];
Object.setPrototypeOf(a, { 1: 7 });
const jsonOk = JSON.stringify(a) === "[2,7,4]"
  && JSON.stringify(a, null, 2).replace(/\s+/g, "") === "[2,7,4]";

// 2. Date methods reject receiver inheriting from Date + Date ctor does not copy inherited slot
const fakeDate = Object.create(new Date(123));
const throwsTypeError = (fn) => {
  try { fn(); return false; } catch (e) { return e instanceof TypeError; }
};
const dateOk = throwsTypeError(() => fakeDate.getTime())
  && throwsTypeError(() => fakeDate.toISOString())
  && throwsTypeError(() => fakeDate.setTime(456))
  && throwsTypeError(() => new Date(fakeDate))
  && new Date(123).getTime() === 123;

// 3. RegExp.prototype.test resolves exec after input coercion
const re = /cat/;
let execCalls = 0;
const input = {
  toString() {
    re.exec = () => { execCalls++; return null; };
    return "cat";
  }
};
const regexpOk = re.test(input) === false && execCalls === 1;

// 4. TypedArray constructor captures iterator.next once
let nextGets = 0;
const iterable = {
  [Symbol.iterator]() {
    let i = 0;
    const origNext = function() {
      if (i === 0) {
        this.next = () => ({ done: true });
      }
      if (i === 0) { i = 1; return { value: 2, done: false }; }
      if (i === 1) { i = 2; return { value: 4, done: false }; }
      return { done: true };
    };
    const it = {};
    Object.defineProperty(it, "next", {
      configurable: true,
      get() { nextGets++; return origNext; },
      set(_) {}
    });
    return it;
  }
};
const ta = new Uint8Array(iterable);
const taOk = ta.length === 2 && ta[0] === 2 && ta[1] === 4 && nextGets === 1;

console.log([jsonOk, dateOk, regexpOk, taOk].join(","));
"#;
    let ibc = compile_source(
        src,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed");
    let expected = "true,true,true,true";

    let interp_out = {
        let mut vm = Vm::new(VmConfig {
            lockdown: false,
            ..Default::default()
        })
        .unwrap();
        let buf = Arc::new(Mutex::new(String::new()));
        let buf2 = buf.clone();
        vm.print_sink = Some(Box::new(move |s| {
            let mut g = buf2.lock().unwrap();
            g.push_str(s);
            g.push('\n');
        }));
        vm.run_module(ibc.clone()).expect("interpreter run failed");
        buf.lock().unwrap().trim().to_owned()
    };
    assert_eq!(interp_out, expected);

    let bin = dir.path().join("issues20261206_vm_aot");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("AOT UBSan build failed");

    let out = Command::new(&bin)
        .arg("--no-lockdown")
        .output()
        .expect("failed to run AOT binary");
    assert!(
        out.status.success(),
        "AOT binary failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
}
