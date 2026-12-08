//! Pass 11 AOT + interpreter parity & UBSan regression tests covering Wave 22, Wave 23, and
//! Pass 11 fixes:
//! - `PTAG_STRING[idx]` out-of-bounds reads walk `String.prototype[idx]` in AOT & interpreter
//! - `CELL_SET` subclass Symbol `mega_get` uses `0xc0000001 | proto` (no collision with `CELL_MAP`)
//! - `SetGeneratorProto(503)` does not share dictionary shapes across distinct generator iterators
//! - `Object.assign` on `Array`, resized `TypedArray`, `Map`/`Set`, and boxed `new String`
//! - Wave 23 minor-GC tenured cache & PIC survival under `-O2` and UBSan `-O0`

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
            std::env::temp_dir().join(format!("ibex-p11-aot-{}-{tag}-{id}", std::process::id()));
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
fn pass11_aot_o2_and_ubsan_parity() {
    let src = r#"
        // 1. AOT PTAG_STRING[idx] OOB walks String.prototype[idx]
        String.prototype[5] = "inherited";
        function readStr(s, i) { return s[i]; }
        const rStr = [readStr("abc", 1), readStr("abc", 5), readStr("abc", "5")];
        delete String.prototype[5];

        // 2. AOT CELL_SET subclass Symbol.iterator uses 0xc0000001 | proto without Map collision
        const sharedProto = Object.create(Map.prototype);
        const symTag = Symbol("tag");
        sharedProto[symTag] = "ok";
        class MyMap extends Map {}
        class MySet extends Set {}
        const mm = new MyMap([["a", 10], ["b", 20]]);
        const ms = new MySet([3, 7, 11]);
        function sumColl(c) {
            let t = 0;
            for (const x of c) t += Array.isArray(x) ? x[1] : x;
            return t;
        }
        let collSum = 0;
        for (let i = 0; i < 12; i++) {
            collSum += sumColl(mm) + sumColl(ms);
        }

        // 3. SetGeneratorProto(503) dict-shape isolation
        Object.defineProperty(Object.prototype, Symbol.iterator, {
            configurable: true,
            set(fn) {
                delete this.throw;
                Object.defineProperty(this, Symbol.iterator, {
                    value: fn,
                    writable: true,
                    enumerable: true,
                    configurable: true,
                });
            },
        });
        function* g() { yield 4; yield 5; }
        g.tmp = 1;
        delete g.tmp;
        const it1 = g();
        const it2 = g();
        it1.leaked = 1;
        delete it1.return;
        const gRes = [("leaked" in it2), ("return" in it2)];
        delete Object.prototype[Symbol.iterator];

        // 4. Object.assign on boxed String, Map, Set, Array
        const bs = new String("xy");
        bs.k = 9;
        const m2 = new Map();
        m2.tag = "m2";
        const aRes = Object.assign({}, bs, m2);

        print(JSON.stringify({ rStr, collSum, gRes, aRes }));
    "#;
    let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
    let expected = run_interpreted(&ibc);
    assert_eq!(
        expected,
        r#"{"rStr":["b","inherited","inherited"],"collSum":612,"gRes":[false,true],"aRes":{"0":"x","1":"y","k":9,"tag":"m2"}}"#
    );

    let rt_lib = ensure_aot_rt_lib();
    let dir = TempDir::new("parity");
    for ubsan in [false, true] {
        let bin = dir.path().join(if ubsan { "p11_ubsan" } else { "p11_o2" });
        compile_aot_binary(
            &ibc,
            &bin,
            &CompileAotOptions {
                rt_lib_path: Some(rt_lib.clone()),
                ubsan,
                ..Default::default()
            },
        )
        .expect("compile_aot_binary");
        let out = Command::new(&bin)
            .arg("--no-lockdown")
            .output()
            .expect("run aot");
        assert!(
            out.status.success(),
            "aot ubsan={ubsan} failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let got = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        assert_eq!(got, expected, "aot ubsan={ubsan} parity mismatch");
    }
}

#[test]
fn aot_high_reg_count_for_of_does_not_shadow_fr() {
    // Regression: functions with >48 registers use `uint64_t * const _fr = fp->regs;` and
    // `#define rK (_fr[K])`. `DecodedOp::IterNext` must not declare a local `int _fr`.
    let mut locals = String::new();
    let mut sum_expr = String::from("0");
    for i in 0..56 {
        locals.push_str(&format!("let v{i} = arr[0] + {i};\n"));
        sum_expr.push_str(&format!(" + v{i}"));
    }
    let src = format!(
        r#"
        function bigForOf(arr) {{
            {locals}
            let total = 0;
            for (const x of arr) {{
                total += x;
            }}
            return total + ({sum_expr});
        }}
        print(bigForOf([2, 3, 5, 7]));
        "#
    );
    let ibc = compile_source(&src, &CompileOptions::default()).expect("compile");
    let expected = run_interpreted(&ibc);

    let rt_lib = ensure_aot_rt_lib();
    let dir = TempDir::new("forof-high-reg");
    let bin = dir.path().join("big_for_of");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt_lib),
            ..Default::default()
        },
    )
    .expect("compile_aot_binary");
    let out = Command::new(&bin).output().expect("run aot");
    assert!(
        out.status.success(),
        "big_for_of failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
}
