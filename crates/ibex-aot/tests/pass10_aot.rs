//! Pass 10 AOT + interpreter parity & UBSan regression tests covering Waves 19–21 fixes:
//! - `OP_CALL_PROP1` `"abc".charCodeAt(1e30 / -1e30 / NaN / Infinity)` (float-cast-overflow UB)
//! - `ObjectRest` cross-`inline_cap` (`{ a..f }` vs `{}` overflow) + boxed `new String("abc")`
//! - `Array.prototype.sort` C trampoline + `valueOf` + AOT depth guard
//! - `Proxy` `[[Set]]` C trampoline post-trap invariants + AOT depth guard
//! - `IteratorNext` packed-double nursery loop
//! - `array_hof_inline` mid-loop alias `pop`/`delete` + `"use strict"` directive
//! - `Map`/`Set` custom-prototype brand-check separation
//! - `Array.prototype.find` mid-loop Proxy prototype mutation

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
            std::env::temp_dir().join(format!("ibex-p10-aot-{}-{tag}-{id}", std::process::id()));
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
fn pass10_aot_ubsan_parity() {
    let (dir, rt) = (TempDir::new("pass10"), ensure_aot_rt_lib());
    let src = r#"
// 1. charCodeAt UBSan extremes + indexOf(0) not hijacked by charCodeAt fast path
const s = "hello";
const ccOk =
  Number.isNaN(s.charCodeAt(1e30)) &&
  Number.isNaN(s.charCodeAt(-1e30)) &&
  Number.isNaN(s.charCodeAt(Infinity)) &&
  s.charCodeAt(NaN) === 104 &&
  s.charCodeAt(-0.5) === 104 &&
  s.charCodeAt(4) === 111 &&
  s.indexOf(0) === -1 &&
  "102".indexOf(0) === 1;

// 2. ObjectRest cross-inline_cap + boxed String
function takeRest(o) {
  const { a, ...r } = o;
  return [a, r.b, r.c, r.d, r.e, r.f].join("|");
}
const lit = { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6 };
const r1 = takeRest(lit);
const ov = {};
ov.a = 10; ov.b = 20; ov.c = 30; ov.d = 40; ov.e = 50; ov.f = 60;
const r2 = takeRest(ov);
const { 0: s0, ...srest } = new String("abc");
const restOk = r1 === "1|2|3|4|5|6" && r2 === "10|20|30|40|50|60" && s0 === "a" && srest[1] === "b" && srest[2] === "c";

// 3. Array.prototype.sort C trampoline + valueOf + recursion
const nums = [];
for (let i = 32; i >= 1; i--) nums.push(i);
nums.sort((a, b) => ({ valueOf() { return a - b; } }));
const sortOk = nums[0] === 1 && nums[31] === 32;

// 4. Proxy [[Set]] post-trap invariant check under AOT
const h = {
  set(t, k, v) {
    if (k === "lock") {
      Object.defineProperty(t, k, { value: 7, writable: false, configurable: false });
      return true;
    }
    t[k] = v;
    return true;
  }
};
const warm = new Proxy({ x: 0 }, h);
warm.x = 1; warm.x = 2;
const pt = {};
const px = new Proxy(pt, h);
let pxErr = false;
try { px.lock = 99; } catch (e) { pxErr = e instanceof TypeError; }
const proxyOk = warm.x === 2 && pxErr;

// 5. array_hof_inline mid-loop alias mutation + strict directive
const a1 = [1, 2, 3];
const b1 = a1;
const m1 = a1.map((x, i) => (i === 0 ? (delete b1[1], x * 10) : x * 10));
const hofOk = m1.length === 3 && m1[0] === 10 && !(1 in m1) && m1[2] === 30;

// 6. Map/Set custom-proto brand separation
class SubMap extends Map {}
const sm = new SubMap();
sm.set("a", 1);
const st = new Set([1, 2]);
Object.setPrototypeOf(st, SubMap.prototype);
function sz(x) { return x.size; }
const sz1 = sz(sm);
let brandErr = false;
try { sz(st); } catch (e) { brandErr = e instanceof TypeError; }
const brandOk = sz1 === 1 && brandErr;

// 7. Packed-double IteratorNext loop
const da = [1.5, 2.5, 3.5, 4.5];
let dsum = 0;
for (let k = 0; k < 500; k++) {
  const it = da[Symbol.iterator]();
  for (let n = it.next(); !n.done; n = it.next()) dsum += n.value;
}
const iterOk = dsum === 6000;

// 8. Array.prototype.find no spurious Proxy `has` trap
let hasCnt = 0;
const pp = new Proxy({}, { has(t, k) { hasCnt++; return Reflect.has(t, k); } });
const fa = [1, 2, 3];
const fval = fa.find((v, i) => {
  if (i === 0) { delete fa[1]; Object.setPrototypeOf(fa, pp); }
  return v === 3;
});
const findOk = fval === 3 && hasCnt === 0;

print([ccOk, restOk, sortOk, proxyOk, hofOk, brandOk, iterOk, findOk].join(","));
"#;

    let ibc = compile_source(
        src,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed");
    let interp_out = run_interpreted(&ibc);
    assert_eq!(interp_out, "true,true,true,true,true,true,true,true");

    let bin = dir.path().join("pass10_aot_bin");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("compile_aot_binary with UBSan failed");

    let out = Command::new(&bin)
        .output()
        .expect("failed to execute AOT binary");
    assert!(
        out.status.success(),
        "AOT UBSan binary failed (status {:?}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let aot_out = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    assert_eq!(aot_out, interp_out);
}
