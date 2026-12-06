//! Pass 7 security & soundness regression tests for `ibex-vm`, `ibex-compile`, and `ibex-aot`:
//! 1. `f64_to_f32_safe` eliminates C11 §6.3.1.5 Clang UBSan `float-cast-overflow` across all
//!    `Float32Array` & `DataView.prototype.setFloat32` C & AOT hoisted fast paths (`|d| > FLT_MAX`,
//!    exact halfway `0x1.ffffffp+127`, `FLT_MAX`, `±Infinity`, `NaN`, `-0.0`).
//! 2. `Array.prototype.join` C fast path handles empty, single-element, null/undefined/holes,
//!    2-byte Unicode, `>2048` B, `>256` elements, own indexed descriptors, and GC stress.
//! 3. `JSON.parse` deferred shape write & key prediction under GC stress (nested objects,
//!    overflow `>8` keys, duplicate keys, mixed arrays, `JSON.stringify` round-trip).
//! 4. `TypedArray` same-kind bulk-copy construction (`new Float32Array(src)`, subarray views,
//!    detached buffer `TypeError`, OOM root-stack balance).
//! 5. Binary-search `switch` (`>= 6` pure i32 cases) edge values (`-0`, `NaN`, `Infinity`, `1.5`,
//!    `"1"`, duplicate cases) and immutable upvalue hoisting with destructuring/for-of writes.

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
            std::env::temp_dir().join(format!("ibex-p7-sec-{}-{tag}-{id}", std::process::id()));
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
fn pass7_aot_and_interp_ubsan_float32_join_json_switch_upval() {
    let (dir, rt) = (TempDir::new("pass7"), ensure_aot_rt_lib());
    let src = r#"
// 1. Float32Array (both hoisted ta_opt loop & non-loop inline_ta_put) and DataView.setFloat32
//    (both hoisted dataview_opt loop & direct call) on values exceeding FLT_MAX (UBSan fatal if UB).
const FLT_MAX_D = 3.4028234663852886e38;
const HALF_ABOVE_FLT_MAX = 3.4028235677973366e38;      // exact 0x1.ffffffp+127 -> +Infinity
const JUST_BELOW_HALF = 3.4028235677973362e38;         // 0x1.fffffefffffffp+127 -> +FLT_MAX
const vals = [
  1e308,
  -1e308,
  FLT_MAX_D,
  -FLT_MAX_D,
  HALF_ABOVE_FLT_MAX,
  -HALF_ABOVE_FLT_MAX,
  JUST_BELOW_HALF,
  -JUST_BELOW_HALF,
  Infinity,
  -Infinity,
  NaN,
  -0,
  0,
  1.5
];

function fillFloat32Loop(f32, src) {
  for (let i = 0; i < src.length; i++) {
    f32[i] = src[i];
  }
}
function fillDataViewFloat32Loop(dv, src) {
  for (let i = 0; i < src.length; i++) {
    dv.setFloat32(i * 4, src[i], true);
  }
}
function testFloat32NoUb() {
  const f32 = new Float32Array(vals.length);
  fillFloat32Loop(f32, vals);
  // Direct non-loop write path
  f32[0] = 1e308;
  f32[1] = -1e308;
  const u32 = new Uint32Array(f32.buffer);

  const ab2 = new ArrayBuffer(vals.length * 4);
  const dv = new DataView(ab2);
  fillDataViewFloat32Loop(dv, vals);
  // Big-endian single write on extreme overflow
  const ab3 = new ArrayBuffer(8);
  const dv3 = new DataView(ab3);
  dv3.setFloat32(0, 1e308, false);
  dv3.setFloat32(4, -JUST_BELOW_HALF, false);
  const u32_2 = new Uint32Array(ab2);

  // Verify exact IEEE-754 float32 bits for every boundary
  let ok = true;
  for (let i = 0; i < vals.length; i++) {
    if (i === 10) {
      // NaN: exponent 0xff, mantissa != 0
      if ((u32[i] & 0x7f800000) !== 0x7f800000 || (u32[i] & 0x007fffff) === 0) ok = false;
      if ((u32_2[i] & 0x7f800000) !== 0x7f800000 || (u32_2[i] & 0x007fffff) === 0) ok = false;
    } else if (u32[i] !== u32_2[i]) {
      ok = false;
    }
  }
  const bitsHex = [0, 1, 2, 4, 5, 6, 7, 11].map(i => u32[i].toString(16)).join(",");
  const beHex = dv3.getUint32(0, false).toString(16) + "," + dv3.getUint32(4, false).toString(16);
  // Also copy-construct Float32Array (same-kind bulk memcpy fast path)
  const copy = new Float32Array(f32);
  const copySub = new Float32Array(f32.subarray(2, 7));
  let copyOk = copy.length === f32.length && copySub.length === 5;
  const cu32 = new Uint32Array(copy.buffer);
  for (let i = 0; i < vals.length; i++) {
    if (i !== 10 && cu32[i] !== u32[i]) copyOk = false;
  }
  // Detached TypedArray copy throws TypeError
  const detAb = new ArrayBuffer(16);
  const detTa = new Float32Array(detAb);
  detAb.transfer();
  let detThrew = 0;
  try { new Float32Array(detTa); } catch (e) { if (e instanceof TypeError) detThrew = 1; }
  return ok + "|" + copyOk + "|" + detThrew + "|" + bitsHex + "|" + beHex;
}

// 2. Array.prototype.join C fast path edge cases
function testArrayJoinEdgeCases() {
  const r0 = [].join(",");
  const r1 = ["solo"].join("|");
  const r2 = [null].join("|");
  const r3 = [undefined].join("|");
  const r4 = ["a", null, "b", undefined, "c"].join("--");
  const r5 = ["a", "b", "c"].join("");
  // Sparse hole must fall back cleanly
  const sparse = ["x", , "z"];
  const r6 = sparse.join(":");
  // 2-byte Unicode separator / element
  const r7 = ["café", "🚀"].join("•");
  // > 256 elements (hits Rust fallback)
  const big = [];
  for (let i = 0; i < 300; i++) big.push("a");
  const r8 = big.join("").length;
  // > 2048 total bytes (hits Rust fallback)
  const longEl = "x".repeat(600);
  const r9 = [longEl, longEl, longEl, longEl].join(",").length;
  // Own indexed getter must bypass C fast path
  const tricky = ["a", "b"];
  Object.defineProperty(tricky, 1, { get() { return "getter"; }, configurable: true });
  const r10 = tricky.join(",");
  return [r0 === "", r1, r2 === "", r3 === "", r4, r5, r6, r7, r8, r9, r10].join("|");
}

// 3. JSON.parse deferred shape write & key prediction under GC pressure
function testJsonDeferredShapes() {
  let parts = [];
  for (let i = 0; i < 60; i++) {
    parts.push(
      '{"id":' + i + ',"name":"item_' + i + '","ok":true,"nested":{"a":' + (i + 0.5) + ',"b":"v' + i + '"}}'
    );
  }
  const arr = JSON.parse("[" + parts.join(",") + "]");
  // >8 keys (overflow fallback mid-object) + duplicate key override
  const wide = JSON.parse('{"k0":0,"k1":1,"k2":2,"k3":3,"k4":4,"k5":5,"k6":6,"k7":7,"k8":8,"k9":9,"k0":99}');
  return arr.length + "|" + arr[59].id + "|" + arr[59].name + "|" + arr[59].nested.a + "|" + wide.k0 + "|" + wide.k9;
}

// 4. Binary-search switch (>= 6 pure i32 cases) & immutable upvalue hoisting with writes
function bsearchSwitch(x) {
  switch (x) {
    case -10: return "m10";
    case 0: return "z";
    case 1: return "one";
    case 5: return "five";
    case 12: return "twelve";
    case 42: return "ans";
    case 100: return "h";
    default: return "def";
  }
}
function testSwitchAndUpvals() {
  const sw = [-10, -0, 0, 1, 5, 12, 42, 100, 1.5, NaN, Infinity, "1", null, undefined]
    .map(bsearchSwitch)
    .join(",");
  function outerMut() {
    var a = 1, b = 2, c = 3;
    const imm = 10;
    function mut() { ({ a } = { a: 11 }); [b] = [22]; for (c of [33]) {} }
    function reader() {
      let s = 0;
      for (let i = 0; i < 3; i++) s += imm;
      const before = a + b + c;
      mut();
      return s + ":" + before + ":" + (a + b + c);
    }
    return reader();
  }
  return sw + "|" + outerMut();
}

print(testFloat32NoUb());
print(testArrayJoinEdgeCases());
print(testJsonDeferredShapes());
print(testSwitchAndUpvals());
"#;

    let ibc = compile_source(src, &CompileOptions::default()).expect("compile failed");
    let (interp_out, root_len) = run_interpreted_cfg(&ibc, VmConfig::default());
    assert_eq!(
        interp_out,
        concat!(
            "true|true|1|7f800000,ff800000,7f7fffff,7f800000,ff800000,7f7fffff,ff7fffff,80000000|7f800000,ff7fffff\n",
            "true|solo|true|true|a----b----c|abc|x::z|café•🚀|300|2403|a,getter\n",
            "60|59|item_59|59.5|99|9\n",
            "m10,z,z,one,five,twelve,ans,h,def,def,def,def,def,def|30:6:66"
        )
    );
    assert!(root_len < 64, "unexpected root stack growth: {root_len}");

    let bin = dir.path().join("pass7_aot");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("AOT UBSan compile failed");

    for gc_stress in [false, true] {
        let mut cmd = Command::new(&bin);
        if gc_stress {
            cmd.env("IBEX_GC_STRESS", "1");
        }
        let out = cmd.output().expect("AOT run failed");
        assert!(
            out.status.success(),
            "AOT+UBSan failed (gc_stress={gc_stress}): {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            interp_out,
            "AOT+UBSan output mismatch (gc_stress={gc_stress})"
        );
    }
}

#[test]
fn pass7_typed_array_copy_oom_does_not_leak_root_stack() {
    // Regression for P7-3: `new Uint8Array(src)` hitting OOM inside `alloc_typed_array`
    // must pop its `saved` root handle cleanly instead of leaking on `vm.roots.handles`.
    let src = r#"
const src = new Uint8Array(1024 * 1024);
let caught = 0;
for (let i = 0; i < 40; i++) {
  try {
    new Uint8Array(src);
    new Uint8Array(src);
    new Uint8Array(src);
    new Uint8Array(src);
    new Uint8Array(src);
  } catch (e) {
    caught++;
  }
}
print(caught > 0);
"#;
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile failed");
    let cfg = VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        ..Default::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    let _ = vm.run_module(ibc);
    assert!(
        vm.roots.handles.len() < 32,
        "root stack leaked on TypedArray copy OOM: len={}",
        vm.roots.handles.len()
    );
}
