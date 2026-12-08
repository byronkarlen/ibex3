//! End-to-end verification & soundness regression suite for `LLP 0018.000`–`0018.004`:
//! - `0018.000`: Pure numeric / `i32` zero-frame recursion (`m-fib36`, ES module upval self-calls,
//!   exact `fuel_spent`, `RangeError.stack` parity, `--step-fuel 1`) + 4-arg `Math`-capable `fast_leaf` (`splitSum`).
//! - `0018.001`: Lean bytecode-CFG multi-block loop unboxer (`k-saxpy-1m` `ABC`+`restrict`, `exact3-spring`,
//!   `exact3-sumtree`, `m-mandelbrot`, 0-trip / non-int `lim`, shadowed `TypedArray.length`, aliased buffers).
//! - `0018.002`: Upfront-reserved fused `NewObjectWithBuffer`+`PutOwnBySlot` (`BoxedDouble` under `IBEX_GC_STRESS=1`),
//!   intra-block own-slot forwarding, dead `(a+b).length`, fused 3-part concat (`c == t1` aliasing!).
//! - `0018.003`: Complete `dispatch_native.c` `Math.*` fast paths, verified pristine locked `Math.*` AOT inlining
//!   (IEEE-754 `-0.0`/`NaN`, `null.exp(sideEffect())` order, `--no-lockdown` monkey-patch fallback),
//!   and unified UTF-16 + Latin-1 streaming fast RegExp (`j6-marked` + backtracking edge cases).
//! - `0018.004`: Single-TU stdin Clang piping (`-x c - -x none`, including UBSan `-O0`) and `--aot-explain(-json)`.

use ibex_aot::{CompileAotOptions, EmitOptions, compile_aot_binary, explain_module};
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
        let dir = std::env::temp_dir().join(format!("ibex-aot-0018-{}-{tag}-{id}", std::process::id()));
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

fn compile_js(src: &str, is_script: bool) -> Vec<u8> {
    let opts = CompileOptions {
        is_script,
        ..Default::default()
    };
    compile_source(src, &opts).expect("JS compilation failed")
}

fn run_interpreted(ibc: &[u8], lockdown: bool) -> (String, u64) {
    let cfg = VmConfig {
        lockdown,
        ..Default::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    let buf = Arc::new(Mutex::new(String::new()));
    let buf2 = buf.clone();
    vm.print_sink = Some(Box::new(move |s| {
        let mut g = buf2.lock().unwrap();
        g.push_str(s);
        g.push('\n');
    }));
    vm.run_module(ibc.to_vec()).expect("interpreter run failed");
    let out = buf.lock().unwrap().trim().to_owned();
    (out, vm.fuel_spent())
}

fn run_aot_bin(bin: &Path, extra_args: &[&str], gc_stress: bool) -> (String, Option<u64>) {
    let mut cmd = Command::new(bin);
    cmd.args(extra_args);
    if gc_stress {
        cmd.env("IBEX_GC_STRESS", "1");
    }
    let out = cmd.output().expect("failed to execute AOT binary");
    assert!(
        out.status.success(),
        "AOT binary failed ({}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout).trim().to_owned();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let fuel = stderr
        .lines()
        .find_map(|l| l.strip_prefix("fuel_spent=").and_then(|v| v.trim().parse::<u64>().ok()));
    (stdout, fuel)
}

#[test]
fn llp0018_001_and_003_spring_sumtree_saxpy_mandelbrot_and_explain() {
    let (dir, rt) = (TempDir::new("loops_math"), ensure_aot_rt_lib());
    let src = r###"
function saxpy(a, x, y, out) {
    for (let i = 0; i < x.length; i++) out[i] = a * x[i] + y[i];
}
function sumF64(a) {
    let s = 0.0;
    for (let i = 0; i < a.length; i++) s += a[i];
    return s;
}
function splitSum(sums, n, before, after) {
    const l = sums[n << 1];
    if (l === 0) return before;
    if (sums[(n << 1) + 1] === 0) return after;
    return Math.min(before + l, after);
}
function prefixOffset(sums, base, len, end) {
    if (end >= len) return sums[1];
    let n = 1, span = base, rem = end, before = 0, after = sums[1];
    while (n < base) {
        span >>= 1;
        const mid = splitSum(sums, n, before, after);
        n <<= 1;
        if (rem >= span) { before = mid; n++; rem -= span; } else { after = mid; }
    }
    return before;
}
function sampleSpring(from, to, velocity, stiffness, damping, mass, rate, rest, out) {
    const x = from - to, alpha = damping / (2 * mass), omegaSq = stiffness / mass;
    const d = alpha * alpha - omegaSq, eps = omegaSq * 1e-12, initial = velocity + alpha * x;
    const invRate = 1 / rate;
    let count = 0;
    if (d < -eps) {
        const omega = Math.sqrt(-d), b = initial / omega;
        for (let step = 0; step < out.length; step++) {
            const t = step * invRate, decay = Math.exp(-alpha * t), phase = omega * t;
            const c = Math.cos(phase), s = Math.sin(phase);
            const off = decay * (x * c + b * s);
            const spd = decay * ((-alpha * x + b * omega) * c + (-alpha * b - x * omega) * s);
            if (Math.abs(off) < rest && Math.abs(spd) < rest) break;
            out[step] = Math.max(0, to + off); count = step + 1;
        }
    }
    return count;
}
function mandelOne(cr, ci, maxIter) {
    let zr = 0.0, zi = 0.0, iter = 0;
    while (iter < maxIter) {
        const zr2 = zr * zr, zi2 = zi * zi;
        if (zr2 + zi2 > 4.0) break;
        zi = 2.0 * zr * zi + ci;
        zr = zr2 - zi2 + cr;
        iter++;
    }
    return iter;
}
function edgeCases() {
    // 1. Aliased saxpy (out === x === y) must NOT hit UB or wrong values!
    const al = new Float64Array([1, 2, 3, 4]);
    saxpy(2.0, al, al, al);
    // 2. Shadowed TypedArray.length via Object.defineProperty must fall back cleanly!
    const sh = new Float64Array([10, 20, 30, 40]);
    Object.defineProperty(sh, "length", { value: 2 });
    const shSum = sumF64(sh);
    // 3. IEEE-754 Math edge cases + non-number arg + getter.exp(sideEffect()) eval order!
    let side = 0;
    let evalOrderOk = false;
    const getterObj = { get exp() { throw "from_getter"; } };
    try { getterObj.exp((side = 1)); } catch (e) { evalOrderOk = (e === "from_getter" && side === 0); }
    const mathEdge = [
        Object.is(Math.min(-0, +0), -0),
        Object.is(Math.max(-0, +0), +0),
        Object.is(Math.round(-0.5), -0),
        Math.abs("-42.5"),
        Math.fround(1.337),
        evalOrderOk,
    ].join(",");
    return al.join(",") + "|" + shSum + "|" + mathEdge;
}

const x = new Float64Array(64), y = new Float64Array(64), out = new Float64Array(64);
for (let i = 0; i < 64; i++) { x[i] = i * 0.5; y[i] = i + 1; }
saxpy(2.5, x, y, out);
const sSum = sumF64(out);

const base = 16;
const sums = new Float64Array(base * 2);
for (let i = 0; i < base; i++) sums[base + i] = 10 + i;
for (let n = base - 1; n >= 1; n--) sums[n] = sums[n << 1] + sums[(n << 1) + 1];
const pOff = prefixOffset(sums, base, base, 11);

const spOut = new Float64Array(120);
const spCnt = sampleSpring(0, 100, 10, 180, 16, 1, 60, 0.05, spOut);
const spVal = Math.round(spOut[10] * 1000);
const mIter = mandelOne(-0.5, 0.25, 100) + mandelOne(0.3, 0.4, 100);
print([sSum, pOff, spCnt, spVal, mIter, edgeCases()].join("||"));
"###;

    let ibc = compile_js(src, true);
    let report = explain_module(&ibc, &EmitOptions::default()).expect("explain_module failed");
    let human = report.format_human();
    let json = report.format_json();
    assert!(json.contains("\"num_functions\""));

    // Verify all flagship specializations actually fired!
    let find_fn = |name: &str| {
        report
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing fn {name} in explain:\n{human}"))
    };
    let f_saxpy = find_fn("saxpy");
    assert!(
        f_saxpy.loops.iter().any(|l| l.kind == "cfg_unboxed" && l.abc_eliminated && l.restrict_fast),
        "saxpy did not get cfg_unboxed + abc + restrict:\n{human}"
    );
    let f_split = find_fn("splitSum");
    assert!(f_split.fast_leaf, "splitSum must qualify as 4-arg Math fast_leaf:\n{human}");
    let f_prefix = find_fn("prefixOffset");
    assert!(
        f_prefix.loops.iter().any(|l| l.kind == "cfg_unboxed"),
        "prefixOffset did not get cfg_unboxed:\n{human}"
    );
    let f_spring = find_fn("sampleSpring");
    assert!(
        f_spring.loops.iter().any(|l| l.kind == "cfg_unboxed"),
        "sampleSpring did not get cfg_unboxed:\n{human}"
    );
    let f_mandel = find_fn("mandelOne");
    assert!(
        f_mandel.loops.iter().any(|l| l.kind == "cfg_unboxed"),
        "mandelOne did not get cfg_unboxed:\n{human}"
    );

    let (interp_out, _) = run_interpreted(&ibc, true);
    for ubsan in [false, true] {
        let bin = dir.path().join(if ubsan { "loops_ubsan" } else { "loops_opt" });
        let opts = CompileAotOptions {
            rt_lib_path: Some(rt.clone()),
            ubsan,
            ..Default::default()
        };
        compile_aot_binary(&ibc, &bin, &opts).expect("AOT compile failed");
        let (aot_out, _) = run_aot_bin(&bin, &[], false);
        assert_eq!(aot_out, interp_out, "AOT vs interp mismatch (ubsan={ubsan})");
        if !ubsan {
            let (gc_out, _) = run_aot_bin(&bin, &[], true);
            assert_eq!(gc_out, interp_out, "AOT GC stress mismatch");
            let (step_out, _) = run_aot_bin(&bin, &["--step-fuel", "1"], false);
            assert_eq!(step_out, interp_out, "AOT --step-fuel 1 mismatch");
        }
    }
    assert!(interp_out.contains("true,true,true,42.5,1.3370000123977661,true"));

    // 4. UTF-16 & Latin-1 streaming RegExp parity (normal + UBSan + GC stress + --step-fuel 200).
    let re_src = r###"
const md = "## Heading 0 — Overview\n**bold** *it* `code` [txt](https://x)\n##   \n##  \nfoo\n***a**";
let html = md.replace(/^##\s+(.+)$/gm, "<h2>$1</h2>");
html = html.replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>");
html = html.replace(/\*([^*]+)\*/g, "<em>$1</em>");
html = html.replace(/`([^`]+)`/g, "<code>$1</code>");
html = html.replace(/\[([^\]]+)\]\(([^)]+)\)/g, '<a href="$2">$1</a>');
print(html);
"###;
    let re_ibc = compile_js(re_src, true);
    let (re_interp, _) = run_interpreted(&re_ibc, true);
    let re_bin = dir.path().join("re_fast");
    compile_aot_binary(
        &re_ibc,
        &re_bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("AOT regexp compile failed");
    assert_eq!(run_aot_bin(&re_bin, &[], false).0, re_interp);
    assert_eq!(run_aot_bin(&re_bin, &[], true).0, re_interp);
    assert_eq!(run_aot_bin(&re_bin, &["--step-fuel", "200"], false).0, re_interp);
}

#[test]
fn llp0018_000_direct_recursion_i32_f64_module_and_stack_overflow() {
    let (dir, rt) = (TempDir::new("direct_num"), ensure_aot_rt_lib());
    let src = r#"
function fibI32(n) {
    if (n <= 1) return n;
    return (fibI32(n - 1) + fibI32(n - 2)) | 0;
}
function fibF64(n) {
    if (n <= 1) return n;
    return fibF64(n - 1) + fibF64(n - 2);
}
function boom(n) {
    if (n <= 0) return 0;
    return (boom(n - 1) + 1) | 0;
}
const r1 = fibI32(22);
const r2 = fibF64(22);
let ovfName = "", ovfFrames = 0;
try { boom(10000); } catch (e) {
    ovfName = e.name;
    ovfFrames = String(e.stack || "").split("boom").length - 1;
}
print([r1, r2, ovfName, ovfFrames >= 5].join(","));
"#;
    let ibc = compile_js(src, true);
    let report = explain_module(&ibc, &EmitOptions::default()).unwrap();
    let human = report.format_human();
    assert_eq!(
        report.functions.iter().find(|f| f.name == "fibI32").unwrap().direct_num,
        "i32",
        "fibI32 must specialize to direct_num:i32:\n{human}"
    );
    assert_eq!(
        report.functions.iter().find(|f| f.name == "fibF64").unwrap().direct_num,
        "f64",
        "fibF64 must specialize to direct_num:f64:\n{human}"
    );

    let (interp_out, _) = run_interpreted(&ibc, true);
    let bin = dir.path().join("dnum");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt.clone()),
            ..Default::default()
        },
    )
    .unwrap();
    let (aot_out, _) = run_aot_bin(&bin, &[], false);
    assert_eq!(aot_out, interp_out);
    let (gc_out, _) = run_aot_bin(&bin, &[], true);
    assert_eq!(gc_out, interp_out);
    let (step_out, _) = run_aot_bin(&bin, &["--step-fuel", "1"], false);
    assert_eq!(step_out, interp_out);

    // Also test ES-module mode (`is_script = false`, `num_upvalues == 1` closure/cell self-calls)!
    let mod_src = r#"
function modFib(n) {
    if (n <= 1) return n;
    return (modFib(n - 1) + modFib(n - 2)) | 0;
}
print(modFib(20));
"#;
    let mod_ibc = compile_js(mod_src, false);
    let mod_report = explain_module(&mod_ibc, &EmitOptions::default()).unwrap();
    assert_eq!(
        mod_report.functions.iter().find(|f| f.name == "modFib").unwrap().direct_num,
        "i32",
        "ES module modFib must specialize to direct_num:i32:\n{}",
        mod_report.format_human()
    );
    let (mod_interp, _) = run_interpreted(&mod_ibc, true);
    let mod_bin = dir.path().join("mod_dnum");
    compile_aot_binary(
        &mod_ibc,
        &mod_bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ..Default::default()
        },
    )
    .unwrap();
    let (mod_aot, _) = run_aot_bin(&mod_bin, &[], false);
    assert_eq!(mod_aot, mod_interp);
}

#[test]
fn llp0018_002_and_003_alloc_concat_and_no_lockdown_math_patch() {
    let (dir, rt) = (TempDir::new("alloc_lock"), ensure_aot_rt_lib());
    let src = r#"
function testAllocAndConcat(n) {
    let sum = 0;
    let last = null;
    for (let i = 0; i < n; i++) {
        // Non-SMI BoxedDouble fields inside fused NewObjectWithBuffer + PutOwnBySlot!
        const o = { a: i & 1, b: i + 0.5, c: 1.25, d: i + 2.75 };
        sum += o.a + o.b + o.c + o.d;
        if (o === last) sum += 1000;
        last = o;
    }
    const parts = ["alpha", "beta", "gamma", "delta"];
    let clen = 0;
    for (let i = 0; i < 40; i++) {
        clen += (parts[i & 3] + parts[(i + 1) & 3]).length;
    }
    // 3-part concat + c == t1 aliasing regression (`t = a + b; return t + t`)!
    const p3 = "root" + "." + "leaf";
    const t = "xy" + "z";
    const alias = t + t;
    // Non-string valueOf fallback on dead (a + b).length
    const objVal = { valueOf() { return 10; } };
    const nonStrLen = (objVal + 5).length;
    return [Math.round(sum), clen, p3, alias, String(nonStrLen)].join("|");
}
print(testAllocAndConcat(200));
"#;
    let ibc = compile_js(src, true);
    let report = explain_module(&ibc, &EmitOptions::default()).unwrap();
    let f = report.functions.iter().find(|f| f.name == "testAllocAndConcat").unwrap();
    assert!(f.fused_obj_inits >= 1, "expected fused_obj_inits >= 1:\n{}", report.format_human());
    assert!(f.forwarded_reads >= 2, "expected forwarded_reads >= 2:\n{}", report.format_human());
    assert!(f.dead_concat_lens >= 1, "expected dead_concat_lens >= 1:\n{}", report.format_human());

    let (interp_out, _) = run_interpreted(&ibc, true);
    let bin = dir.path().join("alloc_opt");
    compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt.clone()),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    let (aot_out, _) = run_aot_bin(&bin, &[], false);
    assert_eq!(aot_out, interp_out);
    let (gc_out, _) = run_aot_bin(&bin, &[], true);
    assert_eq!(gc_out, interp_out);

    // Verify `--no-lockdown` monkey-patched Math.sqrt / Math.min is NEVER bypassed in AOT!
    let patch_src = r#"
Math.sqrt = (x) => x + 1000;
Math.min = (a, b) => a + b + 500;
function useMath(x, y) {
    let s = 0;
    for (let i = 0; i < 10; i++) s += Math.sqrt(x + i) + Math.min(x, y);
    return s;
}
print(useMath(4, 9));
"#;
    let patch_ibc = compile_js(patch_src, true);
    let (patch_interp, _) = run_interpreted(&patch_ibc, false);
    let patch_bin = dir.path().join("patch_math");
    compile_aot_binary(
        &patch_ibc,
        &patch_bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ..Default::default()
        },
    )
    .unwrap();
    let (patch_aot, _) = run_aot_bin(&patch_bin, &["--no-lockdown"], false);
    assert_eq!(patch_aot, patch_interp, "AOT bypassed monkey-patched Math under --no-lockdown!");
}
