//! Comprehensive v0.9.0 verification suite covering all 9 release gates of `LLP 0020.006 §6.1`:
//! 1. Namespaced C11 POD ABI (`alpha` + `beta` collision, zero bare `IbxS_`, `_Static_assert` type check)
//! 2. Real Swift 6 (`swiftc`) execution with flat PODs, `Brand`, and `Ranged` wrappers
//! 3. Real OpenJDK 21 (`javac` + `java -Xcheck:jni`) flat PODs across scalar, Direct, and Heap JNI
//! 4. Real `rustc --edition=2024 -D warnings` with `Brand`/`Ranged` newtypes, no dead comparisons, `.d.ts`
//! 5. Real `node` `@ibex/prelude` (`ValueArray` Proxy, `openSlab` lazy ranged) + checked `IbxI128`/`BigInt` parity
//! 6. FV & Red-Team soundness closure (DBM overflow, erasable `requires`, globals, slab ranged traps, opaque Brand, cross-target collisions)
//! 7. `RepairPacket` v2 verbatim mechanical splice (`add_guard`, `strengthen_requires`, `insertAt`, honest CTIs)

use std::path::PathBuf;
use std::process::Command;

use ibex_seam::{DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode, TypedSlabBuilder, TypedSlabSchema};

use crate::{
    CEmitOptions, ContractMode, IBEX_TS_PRELUDE_DTS, IBEX_TS_PRELUDE_JS, JsEmitOptions,
    RepairClass, check_and_certify, compile_c_to_binary, compile_c_to_static_lib, emit_bundle,
    emit_bundle_with_package, emit_c, emit_dts, emit_h, emit_js, emit_kt, emit_proguard, emit_rs,
    format_diagnostics_human, format_repair_packets_json, self_audit_module, SelfAuditOptions,
};

fn find_openjdk_home() -> Option<PathBuf> {
    let candidates = [
        "/opt/homebrew/Cellar/openjdk@21/21.0.12/libexec/openjdk.jdk/Contents/Home",
        "/opt/homebrew/opt/openjdk@21/libexec/openjdk.jdk/Contents/Home",
        "/opt/homebrew/opt/openjdk/libexec/openjdk.jdk/Contents/Home",
    ];
    for c in candidates {
        let p = PathBuf::from(c);
        if p.join("bin/javac").is_file() && p.join("include/jni.h").is_file() {
            return Some(p);
        }
    }
    if let Ok(home) = std::env::var("JAVA_HOME") {
        let p = PathBuf::from(home);
        if p.join("bin/javac").is_file() && p.join("include/jni.h").is_file() {
            return Some(p);
        }
    }
    None
}

fn has_tool(name: &str) -> bool {
    Command::new(name)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn temp_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v09_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn build_ranged_doc_slab(score0: i32, score1: i32) -> Vec<u8> {
    let schema = TypedSlabSchema::new(
        0xD0C5_0900,
        vec![
            ("score".into(), SlabFieldKind::U32, false),
            ("weight".into(), SlabFieldKind::F64, false),
        ],
    )
    .unwrap();
    let mut b = TypedSlabBuilder::new(&schema, 1, 2, StringOffsetMode::Utf8Bytes, DEFAULT_DECODE_BUDGET_BYTES);
    b.begin_row(0, 1, 0).unwrap();
    b.set_u32(0, score0 as u32).unwrap();
    b.set_f64(1, 1.5).unwrap();
    b.finish_row().unwrap();
    b.begin_row(1, 2, 0).unwrap();
    b.set_u32(0, score1 as u32).unwrap();
    b.set_f64(1, 2.5).unwrap();
    b.finish_row().unwrap();
    b.finish().unwrap().as_bytes().to_vec()
}

#[test]
fn v09_c11_two_bundle_pod_namespacing_and_static_assert() {
    let dir = temp_dir("c11_ns");
    let src_a = r#"
type Pt = Value<{ readonly x: f64; readonly y: f64 }>;
export function mkPt(x: f64, y: f64): Pt { return { x, y }; }
export function sumPt(p: Pt): f64 { return p.x + p.y; }
"#;
    let src_b = r#"
type Pt = Value<{ readonly x: i32; readonly y: i32; readonly active: boolean }>;
export function mkPt(x: i32, y: i32, active: boolean): Pt { return { x, y, active }; }
export function sumPt(p: Pt): i32 { return p.active ? (p.x + p.y) : 0; }
"#;
    let ca = check_and_certify("alpha.ibx.ts", src_a, false).unwrap();
    let cb = check_and_certify("beta.ibx.ts", src_b, false).unwrap();
    let ma = emit_bundle(&ca, "alpha", &dir.join("alpha"), &CEmitOptions { fast_build: true, ..Default::default() }).unwrap();
    let mb = emit_bundle(&cb, "beta", &dir.join("beta"), &CEmitOptions { fast_build: true, ..Default::default() }).unwrap();

    // Verify ABI v2 + ZERO bare `IbxS_Pt` / `IbxU_` / `IbxVA_` across `.h`, `.c`, `.swift`, `_jni.c`!
    for (m, tag) in [(&ma, "alpha"), (&mb, "beta")] {
        let h = std::fs::read_to_string(&m.h_path).unwrap();
        let c = std::fs::read_to_string(&m.c_path).unwrap();
        let sw = std::fs::read_to_string(&m.swift_path).unwrap();
        let jni = std::fs::read_to_string(&m.jni_c_path).unwrap();
        let cert = std::fs::read_to_string(&m.cert_json_path).unwrap();
        assert!(h.contains("_IBX_ABI_VERSION 2u"), "header must bump ABI version to 2u");
        assert!(cert.contains("\"abi_version\": 2"), "cert must record abi_version 2");
        assert!(h.contains(&format!("IbxS_{tag}__Pt")), "header must namespace POD struct");
        assert!(h.contains("_Static_assert(") && h.contains("_Generic("), "header must emit layout+type _Static_assert");
        for (lbl, txt) in [("h", &h), ("c", &c), ("swift", &sw), ("jni", &jni)] {
            assert!(!txt.contains("IbxS_Pt"), "bare IbxS_Pt leaked into {tag}.{lbl}:\n{txt}");
            assert!(!txt.contains("IbxU_"), "bare IbxU_ leaked into {tag}.{lbl}");
            assert!(!txt.contains("IbxVA_"), "bare IbxVA_ leaked into {tag}.{lbl}");
        }
    }

    // Compile BOTH headers together in ONE strict ISO C11 TU and execute!
    let main_c = dir.join("two_mods.c");
    std::fs::write(
        &main_c,
        r#"
#include <stdio.h>
#include "alpha/alpha.h"
#include "beta/beta.h"
int main(void) {
    const char *msg = NULL;
    IbxS_alpha__Pt pa;
    IbxS_beta__Pt pb;
    double sa = 0.0;
    int32_t sb = 0;
    if (alpha_mkPt(1.5, 2.5, &pa, &msg) != 0u) return 1;
    if (alpha_sumPt(pa, &sa, &msg) != 0u) return 2;
    if (beta_mkPt(10, 25, 1u, &pb, &msg) != 0u) return 3;
    if (beta_sumPt(pb, &sb, &msg) != 0u) return 4;
    printf("%.1f|%d\n", sa, sb);
    return 0;
}
"#,
    )
    .unwrap();
    let bin = dir.join("two_mods");
    let cc = Command::new("clang")
        .args(["-std=c11", "-pedantic-errors", "-Wall", "-Wextra", "-Werror", "-O1"])
        .arg("-I").arg(dir.join("alpha/include"))
        .arg("-I").arg(dir.join("beta/include"))
        .arg(&main_c)
        .arg(&ma.static_lib_path)
        .arg(&mb.static_lib_path)
        .args(["-lm", "-o"])
        .arg(&bin)
        .output()
        .expect("clang two_mods");
    assert!(cc.status.success(), "two-header C11 link failed:\n{}", String::from_utf8_lossy(&cc.stderr));
    let out = String::from_utf8_lossy(&Command::new(&bin).output().unwrap().stdout).trim().to_owned();
    assert_eq!(out, "4.0|35");

    // Same-size type-swap (`f64` vs `i53`) under a deliberate duplicate prefix MUST fail `_Static_assert(_Generic)`!
    let src_swap = r#"
type Pt = Value<{ readonly x: i53; readonly y: i53 }>;
export function mkPt(x: i53, y: i53): Pt { return { x, y }; }
"#;
    let c_swap = check_and_certify("alpha_swap.ibx.ts", src_swap, false).unwrap();
    let h_swap = emit_h(&c_swap.module, "alpha_");
    let h_orig = emit_h(&ca.module, "alpha_");
    let clash_c = dir.join("clash.c");
    std::fs::write(&clash_c, format!("{h_orig}\n#undef IBX_MOD_ALPHA_H\n{h_swap}\nint main(void){{return 0;}}\n")).unwrap();
    let clash = Command::new("clang")
        .args(["-std=c11", "-pedantic-errors", "-fsyntax-only"])
        .arg(&clash_c)
        .output()
        .expect("clang clash");
    assert!(!clash.status.success(), "incompatible same-prefix POD headers MUST fail _Static_assert!");
    let clash_err = String::from_utf8_lossy(&clash.stderr);
    assert!(clash_err.contains("ibex-ts POD field type mismatch"), "expected _Generic mismatch: {clash_err}");

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v09_real_swift6_pod_and_brand_wrappers() {
    if !has_tool("swiftc") {
        return;
    }
    let dir = temp_dir("swift6");
    let src = r#"
type RowId = Brand<u32, "RowId">;
type SafeScore = Brand<Ranged<0, 100>, "Score">;
type Pt = Value<{ readonly x: f64; readonly port: u32; readonly active: boolean; readonly score: SafeScore }>;

export function shiftPt(p: Pt, dx: f64, id: RowId): Pt {
    const bonus: i32 = unbrand(id) > u32(10) ? 1 : 0;
    const raw: i32 = unbrand(p.score) + bonus;
    const clamped: i32 = raw > 100 ? 100 : raw;
    return { x: p.x + dx, port: p.port, active: p.active, score: brand<SafeScore>(clamped) };
}

export function bumpScore(s: SafeScore): SafeScore {
    const v: i32 = unbrand(s);
    return brand<SafeScore>(v < 100 ? v + 1 : 100);
}
"#;
    let src2 = r#"
type Pt = Value<{ readonly a: i32; readonly b: i32 }>;
export function addPt(p: Pt): i32 { return p.a + p.b; }
"#;
    let c1 = check_and_certify("sw_one.ibx.ts", src, false)
        .unwrap_or_else(|d| panic!("sw_one failed:\n{}", format_diagnostics_human(&d)));
    let c2 = check_and_certify("sw_two.ibx.ts", src2, false).unwrap();
    let m1 = emit_bundle(&c1, "sw_one", &dir.join("one"), &CEmitOptions { fast_build: true, ..Default::default() }).unwrap();
    let m2 = emit_bundle(&c2, "sw_two", &dir.join("two"), &CEmitOptions { fast_build: true, ..Default::default() }).unwrap();

    let main_sw = dir.join("main.swift");
    std::fs::write(
        &main_sw,
        r#"
func run() {
    let sc = try! SwOneKernel.SafeScore(99)
    let id = SwOneKernel.RowId(20)
    let p = SwOneKernel.Pt(x: 1.5, port: 443, active: true, score: sc)
    let out = try! SwOneKernel.shiftPt(p, 2.5, id)
    precondition(out.x == 4.0 && out.port == 443 && out.active && out.score.rawValue == 100)

    let b = try! SwOneKernel.bumpScore(try! SwOneKernel.SafeScore(41))
    precondition(b.rawValue == 42)

    var caughtRange = false
    do {
        _ = try SwOneKernel.SafeScore(101)
    } catch let err as SwOneKernel.TrapError {
        precondition(err.code == .contract)
        caughtRange = true
    } catch {
        preconditionFailure("unexpected error: \(error)")
    }
    precondition(caughtRange, "SafeScore(101) must throw TrapError(.contract)")

    let sum2 = try! SwTwoKernel.addPt(SwTwoKernel.Pt(a: 13, b: 29))
    precondition(sum2 == 42)
    print("SWIFT_V09_OK|\(out.x)|\(out.score.rawValue)|\(b.rawValue)|\(sum2)")
}
run()
"#,
    )
    .unwrap();
    let bin = dir.join("sw_app");
    let sc = Command::new("swiftc")
        .args(["-swift-version", "6", "-default-isolation", "MainActor", "-O"])
        .arg("-I").arg(&m1.include_dir)
        .arg("-I").arg(&m2.include_dir)
        .arg("-L").arg(dir.join("one"))
        .arg("-L").arg(dir.join("two"))
        .arg(&m1.swift_path)
        .arg(&m2.swift_path)
        .arg(&main_sw)
        .args(["-o"])
        .arg(&bin)
        .output()
        .expect("swiftc v09");
    assert!(sc.status.success(), "swiftc v09 failed:\n{}\n--- swift ---\n{}", String::from_utf8_lossy(&sc.stderr), std::fs::read_to_string(&m1.swift_path).unwrap());
    let out = String::from_utf8_lossy(&Command::new(&bin).output().unwrap().stdout).trim().to_owned();
    assert_eq!(out, "SWIFT_V09_OK|4.0|100|42|42");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v09_real_openjdk21_jni_pod_scalar_direct_heap() {
    let Some(jdk) = find_openjdk_home() else {
        return;
    };
    let dir = temp_dir("jni_pod");
    let src = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
type Pt = Value<{
    readonly x: f64;
    readonly y: i32;
    readonly port: u32;
    readonly big: i53;
    readonly active: boolean;
}>;

export function shiftPt(p: Pt, dx: f64, s: SafeScore): Pt {
    return {
        x: p.x + dx + f64(unbrand(s)),
        y: p.y + 1,
        port: p.port,
        big: p.big + i53(10),
        active: !p.active
    };
}

export function scaleAndPack(buf: Float64Array, p: Pt, idx: i32): Pt {
    const v: f64 = buf[idx];
    buf[idx] = v + p.x;
    return {
        x: v + p.x,
        y: p.y + idx,
        port: p.port,
        big: p.big,
        active: p.active
    };
}
"#;
    let cm = check_and_certify("pod_jni.ibx.ts", src, false)
        .unwrap_or_else(|d| panic!("pod_jni failed:\n{}", format_diagnostics_human(&d)));
    let pkg = "ibx.v09_pod";
    let m = emit_bundle_with_package(&cm, "pod_jni", pkg, &dir.join("bundle"), &CEmitOptions { fast_build: true, ..Default::default() })
        .expect("emit pod_jni bundle");

    let kt = emit_kt(&cm.module, "pod_jni", pkg);
    assert!(kt.contains("data class Pt("), "Kotlin must emit nested data class Pt:\n{kt}");
    assert!(kt.contains("private fun ibxMkPt("), "Kotlin must emit ibxMkPt factory:\n{kt}");
    assert!(kt.contains("@param s Brand `SafeScore` in [0, 100]"), "Kotlin must emit KDoc for Brand/Ranged:\n{kt}");
    let pg = emit_proguard("pod_jni", pkg);
    assert!(pg.contains("-keep class ibx.v09_pod.PodJniKernel$* { *; }"), "ProGuard must keep nested PODs:\n{pg}");
    assert!(pg.contains("private static *** ibxMk*(...);"), "ProGuard must keep ibxMk* factories:\n{pg}");

    // Compile JNI shared library strictly with `-std=c11 -pedantic-errors -Wall -Wextra -Werror -fvisibility=hidden`!
    let jni_inc = jdk.join("include");
    let jni_os = if cfg!(target_os = "macos") { "darwin" } else { "linux" };
    let dylib = dir.join(format!("libpod_jni_jni.{}", std::env::consts::DLL_EXTENSION));
    let cc = Command::new("clang")
        .args(["-std=c11", "-pedantic-errors", "-Wall", "-Wextra", "-Werror", "-fvisibility=hidden", "-O2", "-shared", "-fPIC"])
        .arg("-I").arg(&jni_inc)
        .arg("-I").arg(jni_inc.join(jni_os))
        .arg("-I").arg(&m.include_dir)
        .arg(&m.jni_c_path)
        .arg(&m.static_lib_path)
        .args(["-lm", "-o"])
        .arg(&dylib)
        .output()
        .expect("clang jni pod");
    assert!(cc.status.success(), "JNI POD C11 compile failed:\n{}\n--- jni.c ---\n{}", String::from_utf8_lossy(&cc.stderr), std::fs::read_to_string(&m.jni_c_path).unwrap());

    let java_dir = dir.join("java/ibx/v09_pod");
    std::fs::create_dir_all(&java_dir).unwrap();
    std::fs::write(
        java_dir.join("PodJniKernel.java"),
        r#"
package ibx.v09_pod;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;

public final class PodJniKernel {
    public static final class TrapException extends RuntimeException {
        public final int code;
        public TrapException(int code, String message) { super(message); this.code = code; }
    }
    public static final class Pt {
        public final double x;
        public final int y;
        public final int port;
        public final long big;
        public final boolean active;
        public Pt(double x, int y, int port, long big, boolean active) {
            this.x = x; this.y = y; this.port = port; this.big = big; this.active = active;
        }
    }
    private static Pt ibxMkPt(double f0, int f1, int f2, long f3, boolean f4) {
        return new Pt(f0, f1, f2, f3, f4);
    }
    private static native Pt nShiftPt(double p0_f0, int p0_f1, int p0_f2, long p0_f3, boolean p0_f4, double p1, int p2);
    private static native Pt nScaleAndPackDirect(ByteBuffer b, int bPos, int bRem, double p1_f0, int p1_f1, int p1_f2, long p1_f3, boolean p1_f4, int idx);
    private static native Pt nScaleAndPackHeap(double[] b, double p1_f0, int p1_f1, int p1_f2, long p1_f3, boolean p1_f4, int idx);

    public static void main(String[] args) {
        System.load(args[0]);
        // 1. Scalar POD param + return + unsigned port preservation (0x80000001u)!
        Pt r1 = nShiftPt(1.5, 10, (int)0x80000001L, 100000000000L, true, 2.5, 50);
        if (r1.x != 54.0 || r1.y != 11 || r1.port != (int)0x80000001L || r1.big != 100000000010L || r1.active) {
            throw new AssertionError("scalar POD mismatch");
        }
        // 2. Scalar POD ranged trap returns NULL + throws TrapException(CONTRACT=10)!
        boolean caughtContract = false;
        try {
            nShiftPt(1.0, 0, 80, 0L, false, 0.0, 101);
        } catch (TrapException e) {
            if (e.code != 10) throw new AssertionError("expected CONTRACT=10, got " + e.code);
            caughtContract = true;
        }
        if (!caughtContract) throw new AssertionError("must throw TrapException on ranged arg");

        // 3. Direct ByteBuffer POD param + return + OOB trap!
        ByteBuffer db = ByteBuffer.allocateDirect(16).order(ByteOrder.nativeOrder());
        db.putDouble(10.0).putDouble(20.0);
        db.flip();
        Pt r2 = nScaleAndPackDirect(db, 0, 16, 3.5, 7, 443, 99L, true, 1);
        if (r2.x != 23.5 || r2.y != 8 || r2.port != 443 || r2.big != 99L || !r2.active || db.getDouble(8) != 23.5) {
            throw new AssertionError("direct POD mismatch");
        }
        boolean caughtDirectOob = false;
        try {
            nScaleAndPackDirect(db, 0, 16, 1.0, 0, 0, 0L, false, 5);
        } catch (TrapException e) {
            if (e.code != 1) throw new AssertionError("expected BOUNDS=1");
            caughtDirectOob = true;
        }
        if (!caughtDirectOob) throw new AssertionError("direct OOB must throw");

        // 4. Heap array POD param + return + OOB trap!
        double[] ha = new double[]{5.0, 15.0};
        Pt r3 = nScaleAndPackHeap(ha, 2.5, 4, 8080, 77L, false, 0);
        if (r3.x != 7.5 || r3.y != 4 || r3.port != 8080 || r3.big != 77L || r3.active || ha[0] != 7.5) {
            throw new AssertionError("heap POD mismatch");
        }
        boolean caughtHeapOob = false;
        try {
            nScaleAndPackHeap(ha, 1.0, 0, 0, 0L, false, 9);
        } catch (TrapException e) {
            if (e.code != 1) throw new AssertionError("expected BOUNDS=1");
            caughtHeapOob = true;
        }
        if (!caughtHeapOob) throw new AssertionError("heap OOB must throw");

        System.out.println("JNI_POD_OK|" + r1.x + "|" + r2.x + "|" + r3.x);
    }
}
"#,
    )
    .unwrap();
    let jc = Command::new(jdk.join("bin/javac"))
        .arg(java_dir.join("PodJniKernel.java"))
        .output()
        .expect("javac");
    assert!(jc.status.success(), "javac failed:\n{}", String::from_utf8_lossy(&jc.stderr));
    let jrun = Command::new(jdk.join("bin/java"))
        .args(["-Xcheck:jni", "-cp"])
        .arg(dir.join("java"))
        .arg("ibx.v09_pod.PodJniKernel")
        .arg(&dylib)
        .output()
        .expect("java -Xcheck:jni");
    assert!(
        jrun.status.success(),
        "java -Xcheck:jni failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&jrun.stdout),
        String::from_utf8_lossy(&jrun.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&jrun.stdout).trim(), "JNI_POD_OK|54.0|23.5|7.5");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v09_real_rustc2024_brand_ranged_and_dts_interop() {
    let dir = temp_dir("rust24");
    let src = r#"
type RowId = Brand<u32, "RowId">;
type SafeScore = Brand<Ranged<0, 100>, "Score">;
type U8Tag = Brand<Ranged<u32, 0, 255>, "U8Tag">;
type Metric = Value<{ readonly score: SafeScore; readonly tag: U8Tag; readonly ok: boolean }>;

export function combine(rawSlab: Uint8Array, id: RowId, m: Metric): SafeScore {
    const bonus: i32 = rawSlab.length > 0 && unbrand(id) > u32(0) ? 1 : 0;
    const next: i32 = unbrand(m.score) + bonus;
    return brand<SafeScore>(next > 100 ? 100 : next);
}
"#;
    let cm = check_and_certify("rust24.ibx.ts", src, false)
        .unwrap_or_else(|d| panic!("rust24 failed:\n{}", format_diagnostics_human(&d)));
    let c_src = emit_c(&cm.module, &CEmitOptions { emit_main: false, symbol_prefix: "r24_".into(), fast_build: true, ..Default::default() });
    let rs_src = emit_rs(&cm.module, "r24_", None);
    let dts_src = emit_dts(&cm.module);

    // Metric has ranged-brand fields -> Rust emitter MUST NOT derive `Default` on Metric!
    assert!(!rs_src.contains("Default)]\npub struct Metric"), "Metric with ranged-brand fields must not derive Default");
    // `.d.ts` uses shared phantom `__ibx_brand__` and parses cleanly via Oxc!
    assert!(dts_src.contains("readonly __ibx_brand__: { readonly tag: Tag; readonly base: T };"), "dts must emit shared phantom Brand:\n{dts_src}");
    assert!(dts_src.contains("export type SafeScore = Brand<i32, \"Score\"> & Ranged<i32, 0, 100>;"), "dts must emit SafeScore brand+range alias:\n{dts_src}");
    let alloc = oxc_allocator::Allocator::default();
    let combined_dts = format!("{IBEX_TS_PRELUDE_DTS}\n{dts_src}");
    let parsed = oxc_parser::Parser::new(&alloc, &combined_dts, oxc_span::SourceType::d_ts()).parse();
    assert!(parsed.diagnostics.is_empty(), "combined prelude + module .d.ts parse errors: {:?}", parsed.diagnostics);

    let lib = dir.join("libr24.a");
    compile_c_to_static_lib(&c_src, &lib, &CEmitOptions { emit_main: false, symbol_prefix: "r24_".into(), fast_build: true, ..Default::default() }).unwrap();
    std::fs::write(dir.join("r24_mod.rs"), &rs_src).unwrap();
    std::fs::write(
        dir.join("main.rs"),
        r#"
mod r24_mod;
fn main() {
    let sc = r24_mod::SafeScore::try_new(99).unwrap();
    assert!(r24_mod::SafeScore::try_new(101).is_err());
    assert!(r24_mod::SafeScore::try_from(-1).is_err());
    let tag = r24_mod::U8Tag::try_new(255).unwrap();
    assert!(r24_mod::U8Tag::try_new(256).is_err());
    let m = r24_mod::Metric { score: sc, tag, ok: true };
    let res = r24_mod::combine(&[1, 2], r24_mod::RowId(7), m).unwrap();
    println!("RUST24_OK|{}", res.get());
}
"#,
    )
    .unwrap();
    let bin = dir.join("r24_bin");
    let rc = Command::new("rustc")
        .args(["--edition=2024", "-D", "warnings"])
        .arg(dir.join("main.rs"))
        .arg("-L").arg(&dir)
        .args(["-l", "static=r24", "-o"])
        .arg(&bin)
        .output()
        .expect("rustc 2024");
    assert!(rc.status.success(), "rustc --edition=2024 -D warnings failed:\n{}\n--- rs ---\n{rs_src}", String::from_utf8_lossy(&rc.stderr));
    let out = String::from_utf8_lossy(&Command::new(&bin).output().unwrap().stdout).trim().to_owned();
    assert_eq!(out, "RUST24_OK|100");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v09_node_prelude_parity_and_checked_i128_narrowing() {
    let dir = temp_dir("node_i128");
    // 1. Test `@ibex/prelude` (`ValueArray` Proxy, `openSlab` lazy ranged + stride check + missing layout) in real Node!
    std::fs::write(dir.join("prelude.mjs"), IBEX_TS_PRELUDE_JS).unwrap();
    let slab_ok = build_ranged_doc_slab(42, 999); // row 0 valid [0,100], row 1 corrupt (999)
    let slab_csv: String = slab_ok.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(",");
    std::fs::write(
        dir.join("prelude_test.mjs"),
        format!(
            r#"
import {{ ValueArray, openSlab, brand, unbrand }} from "./prelude.mjs";
const va = new ValueArray(2);
const pt = {{ x: 1, y: 2 }};
va.push(pt);
pt.x = 99;
if (va[0].x !== 1 || !Object.isFrozen(va[0])) throw new Error("ValueArray must clone + freeze");
va[0] = {{ x: 5, y: 6 }};
if (va[0].x !== 5 || va.get(0).y !== 6) throw new Error("ValueArray Proxy write/read failed");
let oob = 0;
for (const bad of [-1, 1, 1.5]) {{
    try {{ void va[bad]; }} catch (e) {{ if (e instanceof RangeError) oob++; }}
    try {{ va[bad] = {{ x: 0, y: 0 }}; }} catch (e) {{ if (e instanceof RangeError) oob++; }}
}}
if (oob !== 6) throw new Error("ValueArray Proxy must trap negative/OOB/float: " + oob);
if (va.pop().x !== 5 || va.length !== 0) throw new Error("ValueArray pop failed");

const raw = new Uint8Array([{slab_csv}]);
let noLayout = false;
try {{ openSlab(raw).at(0); }} catch (e) {{ if (e instanceof RangeError) noLayout = true; }}
if (!noLayout) throw new Error("openSlab without layout must throw RangeError on .at(0)");
let badStride = false;
try {{ openSlab(raw, [["only", "i32"]]); }} catch (e) {{ if (e instanceof RangeError) badStride = true; }}
if (!badStride) throw new Error("openSlab with wrong stride layout must throw RangeError");

const layout = [["score", "i32", 0, 100], ["weight", "f64"]];
const sl = openSlab(raw, layout);
// Row 0 is valid even though unread sibling row 1 has corrupt score 999!
if (sl.at(0).score !== 42 || sl.at(0).weight !== 1.5) throw new Error("valid row 0 read failed");
let lazyTrap = false;
try {{ void sl.at(1).score; }} catch (e) {{ if (e instanceof RangeError) lazyTrap = true; }}
if (!lazyTrap) throw new Error("corrupt row 1 ranged read must trap");
if (sl.at(1).weight !== 2.5) throw new Error("non-ranged field on row 1 should still read");

if (unbrand(brand(7)) !== 7) throw new Error("brand/unbrand identity failed");
console.log("PRELUDE_OK");
"#
        ),
    )
    .unwrap();
    let p_out = Command::new("node").arg(dir.join("prelude_test.mjs")).output().expect("node prelude");
    assert!(p_out.status.success(), "prelude test failed:\n{}", String::from_utf8_lossy(&p_out.stderr));
    assert_eq!(String::from_utf8_lossy(&p_out.stdout).trim(), "PRELUDE_OK");

    // 2. Checked `IbxI128` / `BigInt` contract narrowing parity + short-circuit safety (C11 vs JS)!
    let src = r#"
export function narrowOvfI53(a: i53, b: i53): i32 {
    ensures(idiv(a * b, i53(2)) >= i53(0));
    return 1;
}
export function narrowOvfI32(x: i32, y: i32): i32 {
    ensures(((x * y) >> 1) >= 0);
    return 1;
}
export function shortCircuitSafe(flag: boolean, a: i53, b: i53): i32 {
    ensures(!flag || idiv(a * b, i53(2)) >= i53(0));
    ensures((flag ? idiv(a * b, i53(2)) : i53(0)) >= i53(0));
    return 1;
}
"#;
    let cm = check_and_certify("i128_narrow.ibx.ts", src, false).unwrap();
    let c_src = emit_c(&cm.module, &CEmitOptions { emit_main: false, symbol_prefix: "n128_".into(), contracts: ContractMode::Check, fast_build: true, ..Default::default() });
    let h_src = emit_h(&cm.module, "n128_");
    let js_src = emit_js(&cm.module, &JsEmitOptions { esm_exports: true, emit_runner: false, contracts: ContractMode::Check, force_checked_bounds: false });
    std::fs::write(dir.join("n128.h"), &h_src).unwrap();
    let lib = dir.join("libn128.a");
    compile_c_to_static_lib(&c_src, &lib, &CEmitOptions { emit_main: false, symbol_prefix: "n128_".into(), contracts: ContractMode::Check, fast_build: true, ..Default::default() }).unwrap();
    let harness = dir.join("n128_main.c");
    std::fs::write(
        &harness,
        r#"
#include <stdio.h>
#include "n128.h"
int main(void) {
    const char *msg = NULL;
    int32_t out = 0;
    uint32_t s_ok = n128_narrowOvfI53(INT64_C(100), INT64_C(200), &out, &msg);
    uint32_t s_ovf53 = n128_narrowOvfI53(INT64_C(1000000000), INT64_C(1000000000), &out, &msg);
    uint32_t s_ovf32 = n128_narrowOvfI32(100000, 100000, &out, &msg);
    uint32_t s_sc = n128_shortCircuitSafe(0u, INT64_C(1000000000), INT64_C(1000000000), &out, &msg);
    printf("%u|%u|%u|%u\n", s_ok, s_ovf53, s_ovf32, s_sc);
    return 0;
}
"#,
    )
    .unwrap();
    let bin = dir.join("n128_bin");
    let cc = Command::new("clang")
        .args(["-std=c11", "-pedantic-errors", "-Wall", "-Wextra", "-Werror", "-O1"])
        .arg("-I").arg(&dir)
        .arg(&harness).arg(&lib).args(["-lm", "-o"]).arg(&bin)
        .output().unwrap();
    assert!(cc.status.success(), "n128 C11 failed:\n{}", String::from_utf8_lossy(&cc.stderr));
    let c_out = String::from_utf8_lossy(&Command::new(&bin).output().unwrap().stdout).trim().to_owned();
    assert_eq!(c_out, "0|11|11|0", "C11 must pass small, trap IBX_TRAP_ARITH(11) on i53 & i32 overflow, and NOT trap untaken short-circuit/ternary");

    std::fs::write(dir.join("n128.mjs"), &js_src).unwrap();
    std::fs::write(
        dir.join("n128_test.mjs"),
        r#"
import { narrowOvfI53, narrowOvfI32, shortCircuitSafe } from "./n128.mjs";
const s_ok = narrowOvfI53(100, 200) === 1 ? 0 : 99;
let s_ovf53 = 0, s_ovf32 = 0;
try { narrowOvfI53(1000000000, 1000000000); } catch (e) { s_ovf53 = e instanceof RangeError ? 11 : 99; }
try { narrowOvfI32(100000, 100000); } catch (e) { s_ovf32 = e instanceof RangeError ? 11 : 99; }
const s_sc = shortCircuitSafe(false, 1000000000, 1000000000) === 1 ? 0 : 99;
console.log(`${s_ok}|${s_ovf53}|${s_ovf32}|${s_sc}`);
"#,
    )
    .unwrap();
    let j_out = String::from_utf8_lossy(&Command::new("node").arg(dir.join("n128_test.mjs")).output().unwrap().stdout).trim().to_owned();
    assert_eq!(j_out, c_out, "JS and C11 checked narrowing parity mismatch!");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v09_fv_soundness_and_red_team_closure() {
    let dir = temp_dir("fv_rt");

    // 1. MAX_DBM_VARS (>72 locals) overflow MUST fail closed on a ranged StructLit!
    let mut big_src = String::from("type Safe = Value<{ readonly s: Ranged<0, 10> }>;\nexport function big(x: i32): i32 {\n");
    for i in 0..76 {
        big_src.push_str(&format!("    const v{i}: i32 = x + {i};\n"));
    }
    big_src.push_str("    const p: Safe = { s: x };\n    return p.s + v0;\n}\n");
    let err_big = check_and_certify("big_dbm.ibx.ts", &big_src, false).unwrap_err();
    assert!(err_big.iter().any(|d| d.code == "IBX2014"), "DBM overflow must fail closed IBX2014: {:?}", err_big);

    // 2. Erasable `requires(...)` MUST NOT launder unconstrained param into `Ranged` return!
    let req_launder = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
export function launder(x: i32): SafeScore {
    requires(x >= 0 && x <= 100);
    return brand<SafeScore>(x);
}
"#;
    let err_launder = check_and_certify("launder.ibx.ts", req_launder, false).unwrap_err();
    assert!(err_launder.iter().any(|d| d.code == "IBX2014"), "erasable requires must not launder Ranged: {:?}", err_launder);

    // 3. Global ranged violation MUST fail IBX2014!
    let bad_global = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
const BAD: SafeScore = brand<SafeScore>(999);
export function getBad(): SafeScore { return BAD; }
"#;
    let err_glob = check_and_certify("bad_glob.ibx.ts", bad_global, false).unwrap_err();
    assert!(err_glob.iter().any(|d| d.code == "IBX2014"), "invalid ranged global must fail IBX2014: {:?}", err_glob);

    // 4. Ranged SlabAtField: traps at runtime on corrupt slab in C11 & JS, rejects `no-trap`, respects short-circuit!
    let slab_src = r#"
type DocRow = Value<{ readonly score: Ranged<0, 100>; readonly weight: f64 }>;
export function readRow(slab: SlabView<DocRow>, idx: i32, flag: boolean): i32 {
    if (idx < 0 || idx >= slab.length) return -1;
    if (flag && slab.at(idx).score > 50) return 1;
    return 0;
}
"#;
    let cm_sl = check_and_certify("slab_rng.ibx.ts", slab_src, false).unwrap();
    let audit_sl = self_audit_module(&cm_sl, &SelfAuditOptions::default()).unwrap();
    assert!(audit_sl.ok);
    // Verify `no-trap` certification rejects a function reading a ranged slab field!
    let slab_notrap = "type DocRow = Value<{ readonly score: Ranged<0, 100>; readonly weight: f64 }>;\nexport function r(s: SlabView<DocRow>): i32 { certify(\"no-trap\"); if (s.length <= 0) return 0; return s.at(0).score; }\n";
    let err_nt = check_and_certify("slab_notrap.ibx.ts", slab_notrap, false).unwrap_err();
    assert!(err_nt.iter().any(|d| d.code == "IBX2007" || d.code == "IBX2013"), "ranged slab read must reject no-trap: {:?}", err_nt);

    // Execute C11 & JS on corrupt row 1 (score = 999): flag=false short-circuits (0), flag=true traps!
    let corrupt_slab = build_ranged_doc_slab(42, 999);
    let csv: String = corrupt_slab.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(",");
    let c_sl = emit_c(&cm_sl.module, &CEmitOptions { emit_main: false, symbol_prefix: "slr_".into(), fast_build: true, ..Default::default() });
    let h_sl = emit_h(&cm_sl.module, "slr_");
    let js_sl = emit_js(&cm_sl.module, &JsEmitOptions { esm_exports: true, emit_runner: false, ..Default::default() });
    std::fs::write(dir.join("slr.h"), &h_sl).unwrap();
    let lib_sl = dir.join("libslr.a");
    compile_c_to_static_lib(&c_sl, &lib_sl, &CEmitOptions { emit_main: false, symbol_prefix: "slr_".into(), fast_build: true, ..Default::default() }).unwrap();
    let main_sl = dir.join("slr_main.c");
    std::fs::write(
        &main_sl,
        format!(
            r#"
#include <stdio.h>
#include "slr.h"
int main(void) {{
    const uint8_t raw[] = {{ {csv} }};
    const char *msg = NULL;
    int32_t out = 0;
    uint32_t s_ok = slr_readRow(raw, (uint32_t)sizeof(raw), 0, 1u, &out, &msg);
    uint32_t s_sc = slr_readRow(raw, (uint32_t)sizeof(raw), 1, 0u, &out, &msg);
    uint32_t s_trap = slr_readRow(raw, (uint32_t)sizeof(raw), 1, 1u, &out, &msg);
    printf("%u|%u|%u\n", s_ok, s_sc, s_trap);
    return 0;
}}
"#
        ),
    )
    .unwrap();
    let bin_sl = dir.join("slr_bin");
    let cc = Command::new("clang")
        .args(["-std=c11", "-pedantic-errors", "-Wall", "-Wextra", "-Werror", "-O1"])
        .arg("-I").arg(&dir).arg(&main_sl).arg(&lib_sl).args(["-lm", "-o"]).arg(&bin_sl)
        .output().unwrap();
    assert!(cc.status.success(), "slr clang failed:\n{}", String::from_utf8_lossy(&cc.stderr));
    let sl_c = String::from_utf8_lossy(&Command::new(&bin_sl).output().unwrap().stdout).trim().to_owned();
    assert_eq!(sl_c, "0|0|10");
    std::fs::write(dir.join("slr.mjs"), &js_sl).unwrap();
    std::fs::write(
        dir.join("slr_test.mjs"),
        format!(
            r#"
import {{ readRow }} from "./slr.mjs";
const raw = new Uint8Array([{csv}]);
const s_ok = readRow(raw, 0, true) === 0 ? 0 : 99;
const s_sc = readRow(raw, 1, false) === 0 ? 0 : 99;
let s_trap = 0;
try {{ readRow(raw, 1, true); }} catch (e) {{ s_trap = e instanceof RangeError ? 10 : 99; }}
console.log(`${{s_ok}}|${{s_sc}}|${{s_trap}}`);
"#
        ),
    )
    .unwrap();
    let sl_js = String::from_utf8_lossy(&Command::new("node").arg(dir.join("slr_test.mjs")).output().unwrap().stdout).trim().to_owned();
    assert_eq!(sl_js, sl_c);

    // 5. `assert` zero-circularity: `assert(brand<SafeScore>(x) >= 0)` MUST fail IBX2014!
    let circ = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
export function f(x: i32): i32 {
    assert(unbrand(brand<SafeScore>(x)) >= 0);
    return x;
}
"#;
    let err_circ = check_and_certify("circ.ibx.ts", circ, false).unwrap_err();
    assert!(err_circ.iter().any(|d| d.code == "IBX2014"), "assert RangedCheck must not be circular: {:?}", err_circ);

    // 6. Aliased `&mut` inside `brand<SafeScore>(mutAlias(a, a))` MUST fail IBX2010!
    let alias_brand = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
function touch(a: Int32Array, b: Int32Array): i32 { if (a.length > 0) a[0] = 1; if (b.length > 0) b[0] = 2; return 5; }
export function bad(a: Int32Array): SafeScore { return brand<SafeScore>(touch(a, a)); }
"#;
    let err_alias = check_and_certify("alias_b.ibx.ts", alias_brand, false).unwrap_err();
    assert!(err_alias.iter().any(|d| d.code == "IBX2010"), "aliased call inside brand() must fail IBX2010: {:?}", err_alias);

    // 7. 10-var cascading non-inductive loop fails IBX2014; clamped loop passes; Ranged widening works!
    let cascade_bad = r#"
export function badCascade(n: i32): Ranged<0, 10> {
    let v0: Ranged<0, 10> = 0;
    let v1: Ranged<0, 10> = 0;
    let v2: Ranged<0, 10> = 0;
    let v3: Ranged<0, 10> = 0;
    let v4: Ranged<0, 10> = 0;
    let v5: Ranged<0, 10> = 0;
    let v6: Ranged<0, 10> = 0;
    let v7: Ranged<0, 10> = 0;
    let v8: Ranged<0, 10> = 0;
    let v9: Ranged<0, 10> = 0;
    for (let i: i32 = 0; i < n; i++) {
        v0 = v1; v1 = v2; v2 = v3; v3 = v4; v4 = v5;
        v5 = v6; v6 = v7; v7 = v8; v8 = v9; v9 = v9 + 1;
    }
    return v0;
}
"#;
    assert!(check_and_certify("cascade.ibx.ts", cascade_bad, false).unwrap_err().iter().any(|d| d.code == "IBX2014"));

    let wide_ok = r#"
export function widen(x: Ranged<0, 10>): Ranged<0, 100> {
    let cur: Ranged<0, 10> = x;
    for (let i: i32 = 0; i < 5; i++) {
        cur = cur < 10 ? cur + 1 : 10;
    }
    return cur;
}
"#;
    check_and_certify("wide.ibx.ts", wide_ok, false).expect("clamped loop + Ranged widening must pass");

    // 8. Strict opaque Brand arithmetic rejection (`IBX1045`) + same-brand / literal comparison acceptance!
    let brand_arith_bad = r#"
type Cents = Brand<i32, "Cents">;
export function badOps(a: Cents, b: Cents): i32 {
    const s1 = a + b;
    let c: Cents = a;
    c += b;
    const m = Math.abs(a);
    const n = -a;
    return s1 + unbrand(c) + m + n;
}
"#;
    let err_ba = check_and_certify("brand_bad.ibx.ts", brand_arith_bad, false).unwrap_err();
    assert!(err_ba.iter().filter(|d| d.code == "IBX1045").count() >= 4, "expected >=4 IBX1045 on opaque brand ops: {:?}", err_ba);

    let brand_cmp_ok = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
export function cmpOk(a: SafeScore, b: SafeScore): boolean {
    return a === b || a >= 50;
}
"#;
    check_and_certify("brand_cmp.ibx.ts", brand_cmp_ok, false).expect("same-brand & literal comparisons must pass");

    // 9. Cross-target identifier collision (`IBX1006`) + reserved `ibxMk*` + JVM >255 slot cap!
    let kw_clash = r#"
export function ibxMkBad(gen: i32): i32 { return gen; }
"#;
    let err_kw = check_and_certify("kw.ibx.ts", kw_clash, false).unwrap_err();
    assert!(err_kw.iter().any(|d| d.code == "IBX1006"), "reserved ibxMk* must fail IBX1006: {:?}", err_kw);

    let mut huge_pod = String::from("type Huge = Value<{");
    for i in 0..130 {
        huge_pod.push_str(&format!(" readonly f{i}: f64;"));
    }
    huge_pod.push_str(" }>;\nexport function mkHuge(p: Huge): Huge { return p; }\n");
    let err_slots = check_and_certify("slots.ibx.ts", &huge_pod, false).unwrap_err();
    assert!(err_slots.iter().any(|d| d.code == "IBX1006"), ">255 JVM slots must fail IBX1006: {:?}", err_slots);

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v09_repair_packet_v2_mechanical_splice_and_honest_ctis() {
    // 1. Verbatim mechanical splice of `add_guard` on failing `Ranged` + `Brand` return!
    let src_brand_ret = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
export function mk(x: i32): SafeScore {
    return brand<SafeScore>(x);
}
"#;
    let cm_fail = check_and_certify("splice_brand.ibx.ts", src_brand_ret, false);
    assert!(cm_fail.is_err());
    // Also inspect via `check_module` + `certify_module` to grab `repair_packets`!
    let src_bounds = r#"
export function get(a: Int32Array, k: i32): i32 {
    return a[k];
}
"#;
    let cm_b = check_and_certify("splice_bounds.ibx.ts", src_bounds, false).unwrap();
    let pkt_b = cm_b.report.repair_packets.iter().find(|p| p.fn_name == "get").expect("bounds packet");
    assert_eq!(pkt_b.classification, RepairClass::ReachableCounterexample, "outside loop with valid vertex must be ReachableCounterexample");
    assert!(!pkt_b.vertex.is_empty(), "negated bounds counter_dbm must produce a concrete vertex");
    let sp_guard = pkt_b.suggested_patches.iter().find(|p| p.edit_class == "add_guard").expect("add_guard");
    let anchor = sp_guard.insert_at.expect("block statement must have insertAt anchor");
    let spliced_bounds = format!(
        "{}{}{}",
        &src_bounds[..anchor.start as usize],
        sp_guard.patch,
        &src_bounds[anchor.end as usize..]
    );
    let spliced_with_cert = spliced_bounds.replacen(
        "export function get(a: Int32Array, k: i32): i32 {",
        "export function get(a: Int32Array, k: i32): i32 { certify(\"bounds-eliminated\");",
        1,
    );
    let cm_b_fixed = check_and_certify("splice_bounds_fixed.ibx.ts", &spliced_with_cert, false)
        .unwrap_or_else(|d| panic!("spliced bounds failed:\n{spliced_with_cert}\n{}", format_diagnostics_human(&d)));
    assert!(cm_b_fixed.report.certified_ok, "spliced add_guard must certify bounds: true!\n{spliced_with_cert}");

    // 2. Verbatim mechanical splice of `strengthen_requires`!
    let sp_req = pkt_b.suggested_patches.iter().find(|p| p.edit_class == "strengthen_requires").expect("strengthen_requires");
    let req_anchor = sp_req.insert_at.expect("fn open brace anchor");
    let spliced_req = format!(
        "{}{}{}",
        &src_bounds[..req_anchor.start as usize],
        sp_req.patch,
        &src_bounds[req_anchor.end as usize..]
    );
    let cm_req_fixed = check_and_certify("splice_req_fixed.ibx.ts", &spliced_req, false)
        .unwrap_or_else(|d| panic!("spliced requires failed:\n{spliced_req}\n{}", format_diagnostics_human(&d)));
    assert!(cm_req_fixed.report.repair_packets.is_empty(), "spliced requires must discharge bounds!\n{spliced_req}");

    // 3. Verify `add_guard` on branded return emits `return brand<SafeScore>(0);` & verbatim splices!
    let src_brand_guard = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
export function pick(a: Int32Array, k: i32): SafeScore {
    const v: i32 = a[k];
    if (v < 0 || v > 100) return brand<SafeScore>(0);
    return brand<SafeScore>(v);
}
"#;
    let cm_bg = check_and_certify("brand_guard.ibx.ts", src_brand_guard, false).unwrap();
    let pkt_bg = cm_bg.report.repair_packets.iter().find(|p| p.fn_name == "pick").expect("pick bounds packet");
    let g_bg = pkt_bg.suggested_patches.iter().find(|p| p.edit_class == "add_guard").expect("add_guard");
    assert!(g_bg.patch.ends_with("return brand<SafeScore>(0);"), "branded return guard must use alias: {}", g_bg.patch);
    let a_bg = g_bg.insert_at.expect("anchor");
    let spliced_bg = format!("{}{}{}", &src_brand_guard[..a_bg.start as usize], g_bg.patch, &src_brand_guard[a_bg.end as usize..]);
    let cm_bg_ok = check_and_certify("brand_guard_ok.ibx.ts", &spliced_bg, false)
        .unwrap_or_else(|d| panic!("spliced brand guard failed:\n{spliced_bg}\n{}", format_diagnostics_human(&d)));
    assert!(cm_bg_ok.report.repair_packets.is_empty(), "spliced brand guard must discharge all obligations!\n{spliced_bg}");

    // 4. Brace-less `if` -> `insertAt: null` + local var suppresses `strengthen_requires` + all residual kinds emit packets!
    let src_misc = r#"
type Row = Value<{ readonly v: i32 }>;
export function braceless(a: Int32Array, k: i32, flag: boolean): i32 {
    const idx: i32 = k + 1;
    if (flag) return a[idx];
    return 0;
}
export function loopBounds(a: Int32Array, n: i32): i32 {
    let s: i32 = 0;
    let i: i32 = 0;
    while (i < n) {
        s = (s + a[i]) | 0;
        i = (i + 1) | 0;
    }
    return s;
}
export function divAndSub(a: Int32Array, x: i32, y: i32, s: SlabView<Row>): i32 {
    const q: i32 = idiv(x, y);
    const sub: Int32Array = a.subarray(x, y);
    const sv: i32 = s.at(x).v;
    return (((q + sub.length) | 0) + sv) | 0;
}
export function nonCodeEnsures(x: i32): i32 {
    ensures(x * x >= 0);
    return x;
}
"#;
    let cm_m = check_and_certify("misc_rp.ibx.ts", src_misc, false).unwrap();
    let json = format_repair_packets_json(&cm_m.report.repair_packets);
    // Brace-less `if` must have `"insertAt":null` and NO `strengthen_requires` (because `idx` is a local)!
    let p_bl = cm_m.report.repair_packets.iter().find(|p| p.fn_name == "braceless" && p.kind == "bounds").expect("braceless bounds packet");
    let g_bl = p_bl.suggested_patches.iter().find(|p| p.edit_class == "add_guard").expect("braceless add_guard");
    assert!(g_bl.insert_at.is_none(), "brace-less if branch MUST have insertAt: null!");
    assert!(!p_bl.suggested_patches.iter().any(|p| p.edit_class == "strengthen_requires"), "local var `idx` MUST NOT emit strengthen_requires!");
    assert!(json.contains("\"insertAt\":null"), "JSON must serialize insertAt:null");
    // Loop residual must be `InvariantTooWeak`!
    let p_lp = cm_m.report.repair_packets.iter().find(|p| p.fn_name == "loopBounds").expect("loopBounds packet");
    assert_eq!(p_lp.classification, RepairClass::InvariantTooWeak);
    // Div, Subarray, SlabAtField must all emit structured packets!
    assert!(cm_m.report.repair_packets.iter().any(|p| p.kind == "div-zero"), "div-zero packet missing");
    assert!(cm_m.report.repair_packets.iter().any(|p| p.kind == "subarray-bounds"), "subarray-bounds packet missing");
    assert!(cm_m.report.repair_packets.iter().any(|p| p.kind == "slab-bounds"), "slab-bounds packet missing");
    // Nonlinear `ensures(x * x >= 0)` must be `DomainLimit` with empty vertex & zero bogus `postcondition` guard!
    let p_nl = cm_m.report.repair_packets.iter().find(|p| p.fn_name == "nonCodeEnsures").expect("nonCodeEnsures packet");
    assert_eq!(p_nl.classification, RepairClass::DomainLimit);
    assert!(p_nl.vertex.is_empty(), "DomainLimit must leave vertex empty: {:?}", p_nl.vertex);
    assert!(p_nl.suggested_patches.is_empty(), "DomainLimit must not emit bogus patches");

    // 5. Verify compile_c_to_binary works cleanly on a v0.9.0 branded + ranged kernel!
    let dir = temp_dir("c_bin");
    let bin_src = r#"
type SafeScore = Brand<Ranged<0, 100>, "Score">;
export function main(): i32 {
    const s: SafeScore = brand<SafeScore>(42);
    return unbrand(s);
}
"#;
    let cm_bin = check_and_certify("bin_v09.ibx.ts", bin_src, false).unwrap();
    let c_bin = emit_c(&cm_bin.module, &CEmitOptions { emit_main: true, fast_build: true, ..Default::default() });
    let bin_path = dir.join("bin_v09");
    compile_c_to_binary(&c_bin, &bin_path, &CEmitOptions { emit_main: true, fast_build: true, ..Default::default() }).unwrap();
    let out = String::from_utf8_lossy(&Command::new(&bin_path).output().unwrap().stdout).trim().to_owned();
    assert_eq!(out, "OK 42");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v091_panel_hardening_closure() {
    let dir = temp_dir("v091_panel");

    // 1. Seat 1: `mk(x).id` preserves Brand tag & `i32(rowId)` rejects implicit unbranding!
    let brand_call_field = r#"
type RowId = Brand<i32, "RowId">;
type ColId = Brand<i32, "ColId">;
type Rec = Value<{ readonly id: RowId }>;
function mk(x: RowId): Rec { return { id: x }; }
export function bad1(x: RowId): i32 { return mk(x).id + 5; }
export function bad2(x: RowId): ColId { return brand<ColId>(mk(x).id); }
export function bad3(x: RowId): ColId { return brand<ColId>(i32(x)); }
"#;
    let err_b = check_and_certify("brand_field.ibx.ts", brand_call_field, false).unwrap_err();
    assert!(
        err_b.iter().filter(|d| d.code == "IBX1045").count() >= 3,
        "mk(x).id and i32(x) must enforce IBX1045:\n{}",
        format_diagnostics_human(&err_b)
    );

    // 2. Seat 2 Critical #1: Pre-DBM / post-LinFactStore state mixing MUST NOT prove `x = a + b`!
    let state_mix = r#"
export function badMix(a: i32, b: i32): Ranged<0, 100> {
    let x: Ranged<0, 100> = 50;
    x = a + b;
    return x;
}
"#;
    let err_mix = check_and_certify("state_mix.ibx.ts", state_mix, false).unwrap_err();
    assert!(err_mix.iter().any(|d| d.code == "IBX2014"), "pre/post fact mixing must reject x = a + b: {:?}", err_mix);

    // 3. Seat 2 Critical #2: Unproved `requires` call summary & transitive erasable `requires` MUST fail!
    let unproved_req = r#"
function h(x: i32): i32 {
    requires(x >= 0 && x <= 10);
    return x;
}
export function badDirect(a: i32): Ranged<0, 10> {
    return h(a);
}
"#;
    let err_ur = check_and_certify("unproved_req.ibx.ts", unproved_req, false).unwrap_err();
    assert!(err_ur.iter().any(|d| d.code == "IBX2014"), "unproved callee requires must not trust summary: {:?}", err_ur);

    let trans_req = r#"
function inner(x: i32): Ranged<0, 10> {
    requires(x >= 0 && x <= 10);
    return x;
}
export function outer(x: i32): Ranged<0, 10> {
    requires(x >= 0 && x <= 10);
    return inner(x);
}
"#;
    let err_tr = check_and_certify("trans_req.ibx.ts", trans_req, false).unwrap_err();
    assert!(err_tr.iter().any(|d| d.code == "IBX2014"), "transitive erasable requires must not launder Ranged: {:?}", err_tr);

    // 4. Seat 2 High #3: Global call `param_ranges` check & mutable `Ranged` param under erasable `requires`!
    let glob_call = r#"
function idR(x: Ranged<0, 100>): Ranged<0, 100> { return x; }
const G: Ranged<0, 100> = idR(999);
export function getG(): Ranged<0, 100> { return G; }
"#;
    let err_gc = check_and_certify("glob_call.ibx.ts", glob_call, false).unwrap_err();
    assert!(err_gc.iter().any(|d| d.code == "IBX2014"), "global call arg must verify param_ranges: {:?}", err_gc);

    let mut_param = r#"
export function badMutParam(p: Ranged<0, 100>, x: i32): i32 {
    requires(x >= 0 && x <= 100);
    p = x;
    return p;
}
"#;
    let err_mp = check_and_certify("mut_param.ibx.ts", mut_param, false).unwrap_err();
    assert!(err_mp.iter().any(|d| d.code == "IBX2014"), "reassigned Ranged param under erasable requires must fail: {:?}", err_mp);

    // 5. Seat 2 High #4: `Cast` on `spec_exact` (`i32(x * y)` & `u32(x * y)`) checks `i32`/`u32` bounds in BOTH C11 & JS!
    let cast_spec = r#"
export function castNarrow(x: i32, y: i32): i32 {
    ensures(i32(x * y) >= 0);
    ensures(u32(x * y) >= u32(0));
    return 1;
}
"#;
    let cm_cs = check_and_certify("cast_spec.ibx.ts", cast_spec, false).unwrap();
    let c_cs = emit_c(&cm_cs.module, &CEmitOptions { emit_main: false, symbol_prefix: "cs_".into(), contracts: ContractMode::Check, fast_build: true, ..Default::default() });
    let h_cs = emit_h(&cm_cs.module, "cs_");
    let js_cs = emit_js(&cm_cs.module, &JsEmitOptions { esm_exports: true, emit_runner: false, contracts: ContractMode::Check, force_checked_bounds: false });
    std::fs::write(dir.join("cs.h"), &h_cs).unwrap();
    let lib_cs = dir.join("libcs.a");
    compile_c_to_static_lib(&c_cs, &lib_cs, &CEmitOptions { emit_main: false, symbol_prefix: "cs_".into(), contracts: ContractMode::Check, fast_build: true, ..Default::default() }).unwrap();
    let main_cs = dir.join("cs_main.c");
    std::fs::write(&main_cs, "#include <stdio.h>\n#include \"cs.h\"\nint main(void){ const char *m=NULL; int32_t o=0; uint32_t s1=cs_castNarrow(10,20,&o,&m); uint32_t s2=cs_castNarrow(100000,100000,&o,&m); printf(\"%u|%u\\n\",s1,s2); return 0; }\n").unwrap();
    let bin_cs = dir.join("cs_bin");
    assert!(Command::new("clang").args(["-std=c11", "-pedantic-errors", "-Wall", "-Wextra", "-Werror", "-O1"]).arg("-I").arg(&dir).arg(&main_cs).arg(&lib_cs).args(["-lm", "-o"]).arg(&bin_cs).output().unwrap().status.success());
    let c_cs_out = String::from_utf8_lossy(&Command::new(&bin_cs).output().unwrap().stdout).trim().to_owned();
    assert_eq!(c_cs_out, "0|11");
    std::fs::write(dir.join("cs.mjs"), &js_cs).unwrap();
    std::fs::write(dir.join("cs_test.mjs"), "import { castNarrow } from './cs.mjs'; const s1 = castNarrow(10, 20) === 1 ? 0 : 99; let s2 = 0; try { castNarrow(100000, 100000); } catch (e) { s2 = e instanceof RangeError ? 11 : 99; } console.log(`${s1}|${s2}`);\n").unwrap();
    let js_cs_out = String::from_utf8_lossy(&Command::new("node").arg(dir.join("cs_test.mjs")).output().unwrap().stdout).trim().to_owned();
    assert_eq!(js_cs_out, c_cs_out);

    // 6. Seat 3 High #2: Header compiles cleanly under strict C++17 (`clang++ -std=c++17 -pedantic-errors`)!
    let cpp_src = r#"
type Pt = Value<{ readonly x: f64; readonly y: i32 }>;
export function mk(x: f64, y: i32): Pt { return { x, y }; }
"#;
    let cm_cpp = check_and_certify("cpp_hdr.ibx.ts", cpp_src, false).unwrap();
    let h_cpp = emit_h(&cm_cpp.module, "cpph_");
    let cpp_file = dir.join("check_cpp.cc");
    std::fs::write(&cpp_file, format!("{h_cpp}\nint main() {{ return 0; }}\n")).unwrap();
    let cxx = Command::new("clang++")
        .args(["-std=c++17", "-pedantic-errors", "-Wall", "-Wextra", "-Werror", "-fsyntax-only"])
        .arg(&cpp_file)
        .output()
        .expect("clang++");
    assert!(cxx.status.success(), "C++17 header check failed:\n{}", String::from_utf8_lossy(&cxx.stderr));

    // 7. Seat 4 & 5: `@ibex/prelude` `openSlab` passed directly into compiled `.mjs` + honest non-negatable CTI + Kotlin/Swift reserved names!
    let sl_mod = r#"
type DocRow = Value<{ readonly score: Ranged<0, 100>; readonly weight: f64 }>;
export function sumW(s: SlabView<DocRow>): f64 {
    let acc: f64 = 0.0;
    for (let i: i32 = 0; i < s.length; i++) acc += s.at(i).weight;
    return acc;
}
"#;
    let cm_sm = check_and_certify("sl_interop.ibx.ts", sl_mod, false).unwrap();
    let js_sm = emit_js(&cm_sm.module, &JsEmitOptions { esm_exports: true, emit_runner: false, ..Default::default() });
    std::fs::write(dir.join("prelude.mjs"), IBEX_TS_PRELUDE_JS).unwrap();
    std::fs::write(dir.join("sl_interop.mjs"), &js_sm).unwrap();
    let raw_sl = build_ranged_doc_slab(10, 20);
    let csv: String = raw_sl.iter().map(|b| b.to_string()).collect::<Vec<_>>().join(",");
    std::fs::write(
        dir.join("sl_interop_test.mjs"),
        format!("import {{ openSlab }} from './prelude.mjs'; import {{ sumW }} from './sl_interop.mjs'; const sl = openSlab(new Uint8Array([{csv}]), [['score', 'i32', 0, 100], ['weight', 'f64']]); console.log(sumW(sl));\n"),
    ).unwrap();
    let sl_out = Command::new("node").arg(dir.join("sl_interop_test.mjs")).output().unwrap();
    assert!(sl_out.status.success(), "prelude SlabView -> .mjs failed:\n{}", String::from_utf8_lossy(&sl_out.stderr));
    assert_eq!(String::from_utf8_lossy(&sl_out.stdout).trim(), "4");

    // Non-negatable `assert(x + y >= 0)` must NOT fabricate a satisfying vertex as `ReachableCounterexample`!
    let non_neg = r#"
export function sumAssert(x: i32, y: i32): i32 {
    assert(x + y >= 0);
    return 0;
}
"#;
    let cm_nn = check_and_certify("non_neg.ibx.ts", non_neg, false).unwrap();
    let p_nn = cm_nn.report.repair_packets.iter().find(|p| p.kind == "assert").expect("assert packet");
    assert_eq!(p_nn.classification, RepairClass::NoCounterexampleFound, "non-negatable assert must not emit ReachableCounterexample: {:?}", p_nn);
    assert!(p_nn.vertex.is_empty(), "non-negatable assert must omit vertex: {:?}", p_nn.vertex);

    // Reserved Kotlin/Swift type names (`ByteBuffer`, `UnsafeBufferPointer`) must fail IBX1006!
    let bad_kt_ty = "type ByteBuffer = Value<{ readonly x: i32 }>;\nexport function mk(p: ByteBuffer): ByteBuffer { return p; }\n";
    assert!(check_and_certify("bad_kt_ty.ibx.ts", bad_kt_ty, false).unwrap_err().iter().any(|d| d.code == "IBX1006"));

    let _ = std::fs::remove_dir_all(&dir);
}
