//! Pass 12 AOT soundness, UBSan, trim, and parity regression tests (Bugs A1, A3-A7, A9-A13).

use ibex_aot::trim::analyze_required_subsystems;
use ibex_aot::{CompileAotOptions, compile_aot_binary, find_aot_rt_lib};
use ibex_bc::verify::verify_module_header;
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{Vm, VmConfig};
use std::path::PathBuf;
use std::process::Command;
use std::sync::{Arc, Mutex};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "ibex_pass12_aot_{tag}_{}_{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        std::fs::create_dir_all(&p).unwrap();
        Self(p)
    }
    fn path(&self) -> &std::path::Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn ensure_aot_rt_lib() -> PathBuf {
    if let Some(p) = find_aot_rt_lib() {
        return p;
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let status = Command::new("cargo")
        .args(["build", "--release", "-p", "ibex-aot-rt"])
        .current_dir(&root)
        .status()
        .expect("cargo build ibex-aot-rt");
    assert!(status.success(), "building libibex_aot_rt.a failed");
    root.join("target/release/libibex_aot_rt.a")
}

fn compile_js(src: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            is_typescript: false,
            ..Default::default()
        },
    )
    .expect("compile_source failed")
}

fn run_interpreted(ibc: &[u8]) -> String {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let logs: Arc<Mutex<Vec<String>>> = Arc::new(Mutex::new(Vec::new()));
    let logs_cb = Arc::clone(&logs);
    vm.print_sink = Some(Box::new(move |line| {
        logs_cb.lock().unwrap().push(line.to_owned());
    }));
    vm.run_module(ibc.to_vec()).expect("interpreted run failed");
    logs.lock().unwrap().join("\n")
}

fn assert_aot_ubsan_parity(tag: &str, src: &str, expected: &str) {
    let ibc = compile_js(src);
    let interp = run_interpreted(&ibc);
    assert_eq!(interp, expected, "{tag}: interpreted output mismatch");

    let rt_lib = ensure_aot_rt_lib();
    let td = TempDir::new(tag);
    let bin = td.path().join(tag);
    let opts = CompileAotOptions {
        rt_lib_path: Some(rt_lib),
        ubsan: true,
        ..Default::default()
    };
    compile_aot_binary(&ibc, &bin, &opts).expect("compile_aot_binary failed");
    let out = Command::new(&bin).output().expect("execute aot binary");
    assert!(
        out.status.success(),
        "{tag}: AOT+UBSan binary failed (status {:?}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let aot_stdout = String::from_utf8_lossy(&out.stdout).trim_end().to_owned();
    assert_eq!(aot_stdout, interp, "{tag}: AOT vs interpreted parity mismatch");
}

#[test]
fn pass12_aot_soundness_and_ubsan_parity() {
    let src = r#"
        // Bug A6: typeof Function.prototype === "function" in AOT & fast-leaf
        function isFn(x) { return typeof x === "function"; }
        print("A6", isFn(Function.prototype), typeof Function.prototype === "object");

        // Bug A5: pow2(63) and f(n-1)+f(n-1) must NOT overflow int64_t under BoundedDecreasingFib
        function pow2(n) {
            if (n <= 0) return 1;
            let r = pow2(n - 1);
            return r + r;
        }
        function doubleRec(n) {
            if (n <= 0) return 1;
            return doubleRec(n - 1) + doubleRec(n - 1);
        }
        print("A5", pow2(63), pow2(64), doubleRec(12));

        // Bug A3: CallProp0 PIC_OWN_INLINE when two objects share shape_id with different inline_cap
        function makeSmall() { const o = {}; o.f = function() { return 11; }; return o; }
        function makeBig() { return { f: function() { return 22; } }; }
        function callLoop(obj, n) {
            let s = 0;
            for (let i = 0; i < n; i++) s += obj.f();
            return s;
        }
        print("A3", callLoop(makeBig(), 5), callLoop(makeSmall(), 5));

        // Bug A4: TypedArray sum on resizable ArrayBuffer shrunk mid-use & own indexed prop
        function sumI32(a) {
            let s = 0;
            for (let i = 0; i < a.length; i++) s += a[i];
            return s;
        }
        const rab = new ArrayBuffer(16, { maxByteLength: 64 });
        const view = new Int32Array(rab);
        view[0] = 1; view[1] = 2; view[2] = 3; view[3] = 4;
        const s1 = sumI32(view);
        rab.resize(8);
        const s2 = sumI32(view);
        print("A4", s1, s2);

        // Bug A7: Hoisted Math.sqrt(a[i]) inside typed loop that hits OOB bailout
        function sqrtSum(a, n) {
            let s = 0;
            for (let i = 0; i < n; i++) {
                s += Math.sqrt(a[i]);
            }
            return s;
        }
        const fa = new Float64Array([4, 9, 16]);
        print("A7", sqrtSum(fa, 3), Number.isNaN(sqrtSum(fa, 4)));

        // Bug A11: Unassigned local read in recursive function & leaf function
        function recUndef(n) {
            let x;
            if (n <= 0) return 0;
            if (n > 100) x = 1;
            return x + recUndef(n - 1);
        }
        function leafUndef(a) {
            let y;
            if (a > 100) y = 1;
            return y + a;
        }
        let leafAcc = 0;
        for (let i = 0; i < 4; i++) leafAcc = leafUndef(i);
        print("A11", Number.isNaN(recUndef(2)), Number.isNaN(leafAcc));

        // Bug A12: Int32Array dot with INT32_MAX (no signed 32-bit UB) & Float32Array store of 1e300 (Infinity)
        function dotI32(a, b) {
            let s = 0;
            for (let i = 0; i < a.length; i++) s += a[i] * b[i];
            return s;
        }
        function fillF32(dst, src) {
            for (let i = 0; i < dst.length; i++) dst[i] = src[i];
        }
        const bigA = new Int32Array([2147483647, -2147483648]);
        const bigB = new Int32Array([2, -1]);
        const f32Dst = new Float32Array(2);
        const f64Src = new Float64Array([1e300, -1e300]);
        fillF32(f32Dst, f64Src);
        print("A12", dotI32(bigA, bigB), f32Dst[0], f32Dst[1]);

        // Bug A13: CountMatch with -0.0 initial accumulator must yield +0 when adding 1 or stay -0 when 0 matches
        function countChar(s, init) {
            let c = init;
            for (let i = 0; i < s.length; i++) {
                if (s.charCodeAt(i) === 97) c += 1;
            }
            return c;
        }
        print("A13", Object.is(countChar("bbb", -0), -0), Object.is(countChar("aba", -0), 2));
    "#;
    let expected = [
        "A6 true false",
        "A5 9223372036854776000 18446744073709552000 4096",
        "A3 110 55",
        "A4 10 3",
        "A7 9 true",
        "A11 true true",
        "A12 6442450942 Infinity -Infinity",
        "A13 true true",
    ]
    .join("\n");
    assert_aot_ubsan_parity("pass12_all", src, &expected);
}

#[test]
fn pass12_trim_conservatively_retains_subsystems() {
    // Reflect / Proxy / dynamic global lookup / CallBuiltin 406 (ArrayBuffer/TypedArray)
    let cases = [
        ("Reflect.get({a:1}, 'a')", true),
        ("new Proxy({}, {})", true),
        ("globalThis['Ma' + 'th']", true),
        ("const k = 'JS' + 'ON'; this[k]", true),
        ("({}).constructor", true),
    ];
    for (src, expect_all) in cases {
        let ibc = compile_js(src);
        let view = verify_module_header(&ibc).unwrap();
        let req = analyze_required_subsystems(&view);
        if expect_all {
            assert_eq!(
                req,
                ibex_aot::trim::RequiredSubsystems::all(),
                "trim should retain all subsystems for dynamic escape `{src}`"
            );
        }
    }
}
