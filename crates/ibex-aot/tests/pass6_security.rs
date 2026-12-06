//! Pass 6 security regression tests for `ibex-vm` and `ibex-aot` fast paths:
//! 1. `try_put_arr_len` (`PIC_ARRAY_LEN_PUT`) clears truncated `SmallValueArray` slots to
//!    `SV_EMPTY` so re-growing the array after GC never resurrects dangling/stale heap pointers.
//! 2. `ArrayCell` from `Object.keys({})` never dereferences NULL storage or cage offset 0.
//! 3. `ibex_aot_call_leaf_1` inline `Array.prototype.push`, `ibex_try_put_arr_append`,
//!    `ibex_try_put_arr_str_idx`, and AOT `PutByVal` on `HoleyValues` honor prototype setters,
//!    custom prototypes, and `Object.preventExtensions` / `Object.seal`.
//! 4. AOT `GetLength` (both `fast_leaf` and normal `emit.rs`) validates `ArrayBuffer` via EPT.
//! 5. `PIC_ADD_INLINE` honors non-writable prototype properties & frozen prototypes.
//! 6. `PIC_AB_BYTE_LEN` / `PIC_TA_*` / `PIC_COLL_SIZE` honor `FLAG_AB_SHARED` (growable SAB),
//!    `proto_epoch`, and custom/overridden prototypes.
//! 7. `String.prototype.repeat` 32-bit multiply overflow (`8388609 * 512 == 512 mod 2^32`) throws
//!    `RangeError` instead of overflowing the nursery/cage.
//! 8. External `StringExternalCell` & `BigIntCell` allocators root the cell before
//!    `alloc_external_gc` so major GC near `max_heap_bytes` never sweeps live payloads.
//! 9. `Object.{keys,values,entries}` does not leak GC root-stack slots on throwing getters.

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
            std::env::temp_dir().join(format!("ibex-p6-sec-{}-{tag}-{id}", std::process::id()));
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

fn run_interpreted_cfg(ibc: &[u8], cfg: VmConfig) -> (String, usize) {
    let mut vm = Vm::new(cfg).unwrap();
    let buf = Arc::new(Mutex::new(String::new()));
    let buf2 = buf.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = buf2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("interpreter run failed");
    let root_len = vm.roots.handles.len();
    (buf.lock().unwrap().trim().to_owned(), root_len)
}

#[test]
fn pass6_aot_and_interp_security_regressions_ubsan() {
    let (dir, rt) = (TempDir::new("pass6"), ensure_aot_rt_lib());
    let src = r#"
// 1. Shrink PackedValues array via hot `arr.length = 1` (PIC_ARRAY_LEN_PUT), trigger GC,
//    re-grow length and write a later index: truncated slots MUST remain `undefined`.
function shrinkArr(a) {
  a.length = 1;
}
function testShrinkNoResurrect() {
  for (let w = 0; w < 10; w++) {
    const tmp = [{ x: w }, { x: w + 1 }, { x: w + 2 }];
    shrinkArr(tmp);
  }
  const a = [{ tag: "a" }, { tag: "secret" }, { tag: "c" }];
  shrinkArr(a);
  let trash = [];
  for (let i = 0; i < 4000; i++) trash.push({ idx: i, s: "str_" + i });
  a.length = 3;
  a[2] = 99;
  const s1 = a[1];
  return (s1 === undefined) + "|" + (1 in a) + "|" + a[2] + "|" + trash.length;
}

// 2. Empty ArrayCell (`Object.keys({})`) through AOT GetByVal, PutByVal, ArrayPush, fast_leaf
function leafGet(arr, idx) {
  return arr[idx];
}
function testEmptyKeysArray() {
  const empty = Object.keys({});
  empty.length = 4;
  let r0 = leafGet(empty, 0);
  let r1 = empty[1];
  empty[2] = 42;
  const empty2 = Object.keys({});
  empty2.push(77);
  return (r0 === undefined) + "|" + (r1 === undefined) + "|" + empty[2] + "|" + empty2[0] + "|" + empty2.length;
}

// 3. Detached TypedArray GetLength in both fast_leaf and normal AOT emit.rs
function leafTaLen(ta) {
  return ta.length;
}
function testDetachedTaLen() {
  const ab = new ArrayBuffer(16);
  const ta = new Uint8Array(ab);
  const beforeLeaf = leafTaLen(ta);
  const beforeInline = ta.length;
  ab.transfer();
  const afterLeaf = leafTaLen(ta);
  const afterInline = ta.length;
  return beforeLeaf + "|" + beforeInline + "|" + afterLeaf + "|" + afterInline;
}

// 4. Non-extensible / sealed arrays + custom prototype setter on push, append, str-idx, holey PutByVal
function pushOne(arr, v) {
  return arr.push(v);
}
function setIdx(arr, i, v) {
  arr[i] = v;
}
function setStrIdx(arr, k, v) {
  arr[k] = v;
}
function testArrayIntegrityAndCustomProtoSetter() {
  for (let i = 0; i < 8; i++) {
    const t = [1, 2];
    pushOne(t, i);
    setIdx(t, 1, i);
    setIdx(t, t.length, i);
    setStrIdx(t, "1", i);
  }
  const nonExt = Object.preventExtensions([10, 20]);
  let neThrew = 0;
  try { pushOne(nonExt, 30); } catch (e) { neThrew = 1; }
  const sealed = Object.seal([10, 20]);
  let sealThrew = 0;
  try { pushOne(sealed, 30); } catch (e) { sealThrew = 1; }

  let hits = [];
  const customProto = Object.create(Array.prototype);
  Object.defineProperty(customProto, 1, {
    configurable: true,
    set(v) { hits.push("set:" + v); },
    get() { return "proto1"; }
  });
  const holey = [10, , 30];
  Object.setPrototypeOf(holey, customProto);
  setIdx(holey, 1, 55);
  setStrIdx(holey, "1", 66);
  const app = [10];
  Object.setPrototypeOf(app, customProto);
  setIdx(app, 1, 77);
  const pushed = [10];
  Object.setPrototypeOf(pushed, customProto);
  pushOne(pushed, 88);
  return neThrew + "|" + sealThrew + "|" + nonExt.length + "|" + sealed.length + "|" + hits.join(",");
}

// 5. PIC_ADD_INLINE honors non-writable prototype properties & frozen prototypes
function setX(o) {
  "use strict";
  o.x = 2;
}
function testPicAddInlineProtoImmutability() {
  const p1 = {};
  for (let i = 0; i < 6; i++) setX(Object.create(p1));
  Object.defineProperty(p1, "x", { value: 1, writable: false, configurable: true });
  let roThrew = 0;
  try { setX(Object.create(p1)); } catch (e) { roThrew = 1; }

  const p2 = { x: 1 };
  for (let i = 0; i < 6; i++) setX(Object.create(p2));
  Object.freeze(p2);
  let frzThrew = 0;
  try { setX(Object.create(p2)); } catch (e) { frzThrew = 1; }
  return roThrew + "|" + frzThrew;
}

// 6. PIC_AB_BYTE_LEN / PIC_TA_BYTE_LEN / PIC_COLL_SIZE honor custom prototypes
function getByteLen(x) { return x.byteLength; }
function getSize(m) { return m.size; }
function testSynthPicCustomProto() {
  const ab1 = new ArrayBuffer(8);
  const u8a = new Uint8Array(8);
  const m1 = new Map([["a", 1]]);
  for (let i = 0; i < 6; i++) {
    getByteLen(ab1);
    getByteLen(u8a);
    getSize(m1);
  }
  const ab2 = new ArrayBuffer(8);
  Object.setPrototypeOf(ab2, { get byteLength() { return 701; } });
  const u8b = new Uint8Array(8);
  Object.setPrototypeOf(u8b, { get byteLength() { return 702; } });
  const m2 = new Map([["a", 1]]);
  Object.setPrototypeOf(m2, { get size() { return 703; } });
  return getByteLen(ab2) + "|" + getByteLen(u8b) + "|" + getSize(m2);
}

// 7. String.prototype.repeat 32-bit overflow: 8388609 * 512 === 512 (mod 2^32) MUST throw RangeError!
function testRepeatOverflow() {
  const s = "a".repeat(8388609);
  let threw = 0;
  try {
    s.repeat(512);
  } catch (e) {
    threw = (e instanceof RangeError) ? 1 : 2;
  }
  return s.length + "|" + threw;
}

// 8. Object.values throwing getter does not leak GC roots
function testThrowingValuesNoRootLeak() {
  const bad = { get a() { throw new Error("boom"); } };
  let caught = 0;
  for (let i = 0; i < 200; i++) {
    try { Object.values(bad); } catch (e) { caught++; }
  }
  return caught;
}

print(testShrinkNoResurrect());
print(testEmptyKeysArray());
print(testDetachedTaLen());
print(testArrayIntegrityAndCustomProtoSetter());
print(testPicAddInlineProtoImmutability());
print(testSynthPicCustomProto());
print(testRepeatOverflow());
print(testThrowingValuesNoRootLeak());
"#;

    let ibc = compile_source(src, &CompileOptions::default()).expect("compile failed");
    let (interp_out, root_len) = run_interpreted_cfg(&ibc, VmConfig::default());
    assert_eq!(
        interp_out,
        "true|false|99|4000\ntrue|true|42|77|1\n16|16|0|0\n1|1|2|2|set:55,set:66,set:77,set:88\n1|1\n701|702|703\n8388609|1\n200"
    );
    assert!(
        root_len < 64,
        "GC root stack leaked across throwing Object.values calls: len={root_len}"
    );

    let bin = dir.path().join("pass6_aot");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("AOT compile failed");

    for gc_stress in [false, true] {
        let mut cmd = Command::new(&bin);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().expect("AOT run failed");
        assert!(
            out.status.success(),
            "AOT failed (gc_stress={gc_stress}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            interp_out,
            "AOT mismatch (gc_stress={gc_stress})"
        );
    }
}

#[test]
fn pass6_unlocked_proto_overrides_and_external_alloc_gc() {
    let src = r#"
// 1. Redefine Map.prototype.size, ArrayBuffer.prototype.byteLength, Int32Array.prototype.byteLength
function getBL(b) { return b.byteLength; }
function getSz(m) { return m.size; }
function getTaBL(t) { return t.byteLength; }
const ab = new ArrayBuffer(8);
const m = new Map([["k", 1]]);
const u8 = new Uint8Array(8);
const i32 = new Int32Array(4);
for (let i = 0; i < 6; i++) {
  getBL(ab);
  getSz(m);
  getTaBL(u8);
  getTaBL(i32);
}
Object.defineProperty(Map.prototype, "size", { configurable: true, get() { return 901; } });
Object.defineProperty(ArrayBuffer.prototype, "byteLength", { configurable: true, get() { return 902; } });
Object.defineProperty(Int32Array.prototype, "byteLength", { configurable: true, get() { return 903; } });
// Re-warm on Uint8Array AFTER overriding Int32Array.prototype.byteLength:
const u8After = getTaBL(u8);
const i32After = getTaBL(i32);

// 2. Array.prototype[1] setter on append & str-idx
let arrHits = "";
Object.defineProperty(Array.prototype, 1, {
  configurable: true,
  set(v) { arrHits += (arrHits ? "," : "") + v; }
});
const a1 = [10];
a1[1] = 41;
const a2 = [10, , 30];
a2["1"] = 42;
delete Array.prototype[1];

print(getSz(m) + "|" + getBL(ab) + "|" + u8After + "|" + i32After + "|" + arrHits);
"#;
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile failed");
    let cfg = VmConfig {
        lockdown: false,
        ..Default::default()
    };
    let (out, _) = run_interpreted_cfg(&ibc, cfg);
    assert_eq!(out, "901|902|8|903|41,42");

    // 4. External string & BigInt allocation under tight heap pressure / GC stress
    let stress_src = r#"
const chunk = "0123456789abcdef".repeat(1500); // 24,000B > 16 KiB external threshold
let kept = [];
for (let i = 0; i < 20; i++) {
  const s = chunk + String(i);
  if (s.length !== 24000 + String(i).length || s[0] !== "0") throw new Error("corrupt str " + i);
  const b = (1n << 256n) + BigInt(i);
  if (b - (1n << 256n) !== BigInt(i)) throw new Error("corrupt bigint " + i);
  kept.push(s.length + Number(b & 255n));
}
print(kept.length + "|" + kept[19]);
"#;
    let stress_ibc =
        compile_source(stress_src, &CompileOptions::default()).expect("compile stress failed");
    let stress_cfg = VmConfig {
        max_heap_bytes: 2 * 1024 * 1024,
        ..Default::default()
    };
    let mut vm = Vm::new(stress_cfg).unwrap();
    vm.heap.gc_stress = true;
    let buf = Arc::new(Mutex::new(String::new()));
    let buf2 = buf.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = buf2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(stress_ibc).expect("stress run failed");
    assert_eq!(buf.lock().unwrap().trim(), "20|24021");
}
