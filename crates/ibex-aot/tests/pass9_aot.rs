//! Pass 9 AOT + interpreter parity & UBSan regression tests:
//! 1. Parallel sharded AOT (>64 functions) including non-`always_inline` fast-leaf setters
//!    (verifying zero duplicate strong symbol linker errors across shards).
//! 2. UBSan parity for Wave 16–18 C fast paths: `substr(1e30)`, `toFixed(1e30)`,
//!    `Reflect.apply`, holey custom-proto `apply`, mutated `arguments.length`,
//!    `Object.assign(o, o)`, `[].includes(() => {})`, old-gen `push.apply` write barriers,
//!    and Wave 18 opcodes (`ShlI8`, `ShrI8`, `UShrI8`, `BitAndU16N`, `JStrictEqI8`,
//!    `JStrictNeqI8`, `CallProp1`).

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
            std::env::temp_dir().join(format!("ibex-p9-aot-{}-{tag}-{id}", std::process::id()));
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
fn pass9_parallel_sharded_aot_ubsan_parity() {
    let (dir, rt) = (TempDir::new("pass9"), ensure_aot_rt_lib());
    // Emit >70 functions including non-`always_inline` fast-leaf property setters so
    // `compile_aot_sharded` (>64 funcs) exercises cross-shard extern leaf calls + UBSan.
    let mut src = String::from(
        r#"
function setX(o, v) { o.x = v; return o.x; }
function getX(o) { return o.x; }
"#,
    );
    for i in 0..72 {
        src.push_str(&format!(
            "function shardFn{i}(o, n) {{ setX(o, n + {i}); return getX(o); }}\n"
        ));
    }
    src.push_str(
        r#"
// 1. Sharded fast-leaf calls across >64 functions
const box = { x: 0 };
let shardSum = 0;
shardSum += shardFn0(box, 1) + shardFn35(box, 2) + shardFn71(box, 3);

// 2. substr / toFixed UB & precision guards
const subOk = "hello".substr(1e30) === "" && "hello".substr(0, 1e30) === "hello";
let tfErr = false;
try { (1).toFixed(1e30); } catch (e) { tfErr = e instanceof RangeError; }
const tfOk = (999999999999).toFixed(6) === "999999999999.000000" && tfErr;

// 3. Reflect.apply / holey apply / mutated arguments.length
let raErr = false;
try { Reflect.apply(() => 1, null, null); } catch (e) { raErr = e instanceof TypeError; }
const holey = [1, , 3];
Object.setPrototypeOf(holey, { 1: 40 });
const holeyOk = ((a, b, c) => a + b + c).apply(null, holey) === 44;
function mutA(a, b, c) { arguments.length = 1; return ((...xs) => xs.length).apply(null, arguments); }
const argsOk = mutA(1, 2, 3) === 1;

// 4. Object.assign(o, o) & [].includes(fn)
let selfErr = false;
const nw = Object.defineProperty({}, "x", { value: 1, writable: false, enumerable: true, configurable: true });
try { Object.assign(nw, nw); } catch (e) { selfErr = e instanceof TypeError; }
const incOk = [].includes(() => {}) === false;

// 5. Wave 18 opcodes: ShlI8, ShrI8, UShrI8, BitAndU16N, JStrictEqI8, JStrictNeqI8, CallProp1
function w18ops(x, obj) {
  let r = ((x << 3) >> 1) >>> 1;
  r = r & 0x3ff;
  if (r === 12) r += 1;
  if (r !== 99) r += obj.bump(5);
  return r;
}
const w18Ok = w18ops(6, { bump(v) { return v * 2; } }) === 23;

// 6. Old-gen push.apply write barriers under GC
function churn() {
  let t;
  for (let i = 0; i < 3000; i++) t = { k: i, s: "z" + i };
  return t.k;
}
const og1 = [];
const og2 = [1, 2];
churn();
Array.prototype.push.apply(og1, [{ v: "ok" }]);
Array.prototype.push.apply(og2, [3, 4, 5, 6, 7, 8, 9, 10]);
churn();
const wbOk = og1[0].v === "ok" && og2[9] === 10;

console.log([
  shardSum === (1 + 37 + 74),
  subOk && tfOk,
  raErr && holeyOk && argsOk,
  selfErr && incOk,
  w18Ok,
  wbOk,
].join(","));
"#,
    );

    let ibc = compile_source(
        &src,
        &CompileOptions {
            is_script: true,
            ..Default::default()
        },
    )
    .expect("compile_source failed");
    let expected = "true,true,true,true,true,true";
    assert_eq!(run_interpreted(&ibc), expected);

    let bin = dir.path().join("pass9_aot");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("parallel sharded AOT UBSan build failed");

    let out = Command::new(&bin)
        .arg("--no-lockdown")
        .output()
        .expect("failed to run pass9 AOT binary");
    assert!(
        out.status.success(),
        "AOT binary failed: stderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
}
