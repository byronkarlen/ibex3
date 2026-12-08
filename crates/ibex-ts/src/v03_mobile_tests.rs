//! End-to-end v0.3 verification (`LLP 0020.003 §7`):
//! - Real Apple Swift 6 execution (`swiftc -swift-version 6 -default-isolation MainActor`) linking
//!   TWO distinct `.ibx.ts` bundles into ONE executable, testing happy paths, small/heap `String`,
//!   unaligned `SlabView`, empty `[]`, and caught `TrapError` without crashing,
//! - Real OpenJDK 21 JNI execution (`clang -std=c11 -pedantic-errors -Werror -fvisibility=hidden`,
//!   `javac`, `java -Xcheck:jni`) testing direct `ByteBuffer`, slices, 0-capacity direct buffers,
//!   `asReadOnlyBuffer`, unaligned/non-direct rejection, heap `IsSameObject` aliasing, mode-`0`
//!   partial writes on trap, `SlabView`, and caught `TrapException` with exact numeric `code`.
//! - Real Rust (`rustc --edition=2024`) linking TWO static libraries + `IbxSlab<'a>: Send + Sync`,
//! - Strict C11 `-std=c11 -pedantic-errors -Wall -Wextra -Werror` + ASan/UBSan + `-flto` trap tests,
//!   post-trap written-buffer parity, `out_result` untouched on trap, `IBX_TRAP_STACK` parity,
//!   8-thread concurrent stress test, and `IBX1020`/`IBX1021` embeddability rejections.

use std::path::{Path, PathBuf};
use std::process::Command;

use ibex_seam::{
    DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode, TypedSlabBuilder,
    TypedSlabSchema,
};

use crate::{
    CEmitOptions, JsEmitOptions, check_and_certify, compile_c_to_binary, compile_to_ibc,
    emit_bundle, emit_bundle_with_package, emit_c, emit_js,
};

fn build_sample_doc_slab() -> Vec<u8> {
    let schema = TypedSlabSchema::new(
        0xCAFE_1234,
        vec![
            ("score".into(), SlabFieldKind::F64, false),
            ("title".into(), SlabFieldKind::Str, false),
        ],
    )
    .unwrap();
    let mut b = TypedSlabBuilder::new(
        &schema,
        1,
        2,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    b.begin_row(1, 1, 0).unwrap();
    b.set_f64(0, 12.5).unwrap();
    b.set_str(1, "swift-fast-kernel").unwrap();
    b.finish_row().unwrap();
    b.begin_row(2, 1, 0).unwrap();
    b.set_f64(0, 7.5).unwrap();
    b.set_str(1, "other-row").unwrap();
    b.finish_row().unwrap();
    b.finish().unwrap().as_bytes().to_vec()
}

#[test]
fn v03_real_swift6_two_bundles_mainactor_and_caught_traps() {
    if Command::new("swiftc").arg("--version").output().is_err() {
        eprintln!("skipping swiftc test (swiftc not available)");
        return;
    }

    let src_alpha = r#"
type DocRow = Value<{ readonly score: f64; readonly title: StrSlice }>;

export function scaleAdd(a: f64, x: Float64Array, y: Float64Array): f64 {
    let sum: f64 = 0.0;
    for (let i = 0; i < x.length; i++) {
        const v: f64 = a * x[i] + y[i];
        y[i] = v;
        sum += v;
    }
    return sum;
}

export function matchScore(slab: SlabView<DocRow>, needle: StrSlice): f64 {
    let total: f64 = 0.0;
    for (let i = 0; i < slab.length; i++) {
        if (strContainsAsciiFold(slab.at(i).title, needle)) {
            total += slab.at(i).score;
        }
    }
    return total;
}

export function recurse(n: i32): i32 {
    if (n <= 0) return 0;
    return 1 + recurse(n - 1);
}
"#;
    let src_beta = r#"
export function hashPair(a: StrSlice, b: StrSlice): u32 {
    return (strHash32(a) ^ strHash32(b)) >>> 0;
}
"#;

    let ch_a = check_and_certify("mod_alpha.ibx.ts", src_alpha, false).expect("check alpha");
    let ch_b = check_and_certify("mod_beta.ibx.ts", src_beta, false).expect("check beta");

    let root = std::env::temp_dir().join(format!("ibx_v03_swift_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let dir_a = root.join("alpha");
    let dir_b = root.join("beta");

    let ma = emit_bundle(&ch_a, "mod_alpha", &dir_a, &CEmitOptions::default()).expect("bundle a");
    let mb = emit_bundle(&ch_b, "mod_beta", &dir_b, &CEmitOptions::default()).expect("bundle b");

    let slab_bytes = build_sample_doc_slab();
    let slab_csv: String = slab_bytes
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(", ");

    let main_swift = root.join("main.swift");
    std::fs::write(
        &main_swift,
        format!(
            r#"
// Exercises TWO independently bundled Ibex TS modules in ONE Swift 6 file under `-default-isolation MainActor`!
func runAll() {{
    // 1. Happy path: inout [Double] + [Double]
    let x: [Double] = [1.0, 2.0, 3.0, 4.0]
    var y: [Double] = [10.0, 20.0, 30.0, 40.0]
    let sum = try! ModAlphaKernel.scaleAdd(2.0, x, &y)
    precondition(sum == 120.0 && y == [12.0, 24.0, 36.0, 48.0], "scaleAdd mismatch: \(sum)")

    // 2. Empty arrays (baseAddress == nil -> (NULL, 0) zero UB)
    var emptyY: [Double] = []
    let emptySum = try! ModAlphaKernel.scaleAdd(2.0, [], &emptyY)
    precondition(emptySum == 0.0, "empty mismatch")

    // 3. Bounds trap caught via typed `throws(TrapError)` without crashing!
    var shortY: [Double] = [1.0, 2.0]
    var caughtBounds = false
    do {{
        _ = try ModAlphaKernel.scaleAdd(2.0, x, &shortY)
    }} catch let err {{
        precondition(err.code == .bounds && err.rawCode == 1, "expected bounds trap, got \(err)")
        caughtBounds = true
    }}
    precondition(caughtBounds, "must catch bounds trap")

    // 4. Alias trap caught via raw UnsafeMutableBufferPointer overload!
    var shared: [Double] = [1.0, 2.0, 3.0, 4.0]
    var caughtAlias = false
    shared.withUnsafeMutableBufferPointer {{ mptr in
        let rptr = UnsafeBufferPointer(mptr)
        do {{
            _ = try ModAlphaKernel.scaleAdd(2.0, rptr, mptr)
        }} catch let err as ModAlphaKernel.TrapError {{
            precondition(err.code == .alias && err.rawCode == 2, "expected alias trap, got \(err)")
            caughtAlias = true
        }} catch {{
            preconditionFailure("unexpected error: \(error)")
        }}
    }}
    precondition(caughtAlias, "must catch alias trap")

    // 5. SlabView with UNALIGNED (+1 byte offset) UnsafeRawBufferPointer + inline small String (<=15 bytes) & heap String!
    let rawSlab: [UInt8] = [0xAA, {slab_csv}]
    let matchedSmall = rawSlab.withUnsafeBytes {{ full in
        let unaligned = UnsafeRawBufferPointer(rebasing: full[1...])
        return try! ModAlphaKernel.matchScore(unaligned, "SWIFT")
    }}
    precondition(matchedSmall == 12.5, "small string slab mismatch: \(matchedSmall)")

    let matchedHeap = rawSlab.withUnsafeBytes {{ full in
        let unaligned = UnsafeRawBufferPointer(rebasing: full[1...])
        return try! ModAlphaKernel.matchScore(unaligned, "swift-fast-kernel")
    }}
    precondition(matchedHeap == 12.5, "heap string slab mismatch: \(matchedHeap)")

    // 6. Corrupted slab caught as `.slab` without crashing!
    let badSlab: [UInt8] = [1, 2, 3, 4]
    var caughtSlab = false
    badSlab.withUnsafeBytes {{ ptr in
        do {{
            _ = try ModAlphaKernel.matchScore(ptr, "x")
        }} catch let err as ModAlphaKernel.TrapError {{
            precondition(err.code == .slab && err.rawCode == 3, "expected slab trap, got \(err)")
            caughtSlab = true
        }} catch {{
            preconditionFailure("unexpected error: \(error)")
        }}
    }}
    precondition(caughtSlab, "must catch slab trap")

    // 7. Recursion depth trap `.stack` caught cleanly!
    precondition((try! ModAlphaKernel.recurse(20)) == 20)
    var caughtStack = false
    do {{
        _ = try ModAlphaKernel.recurse(400)
    }} catch let err {{
        precondition(err.code == .stack && err.rawCode == 7, "expected stack trap, got \(err)")
        caughtStack = true
    }}
    precondition(caughtStack, "must catch stack trap")

    // 8. Second independently bundled module in the SAME Swift executable!
    let h = try! ModBetaKernel.hashPair("short", "a-much-longer-heap-allocated-swift-string")
    precondition(h != 0)

    print("SWIFT6_OK:\(sum):\(matchedSmall):\(h)")
}}

runAll()
"#
        ),
    )
    .unwrap();

    let swift_bin = root.join("swift_app");
    let compile = Command::new("swiftc")
        .arg("-swift-version")
        .arg("6")
        .arg("-default-isolation")
        .arg("MainActor")
        .arg("-O")
        .arg("-I")
        .arg(&ma.include_dir)
        .arg("-I")
        .arg(&mb.include_dir)
        .arg("-L")
        .arg(&dir_a)
        .arg("-L")
        .arg(&dir_b)
        .arg(&ma.swift_path)
        .arg(&mb.swift_path)
        .arg(&main_swift)
        .arg("-o")
        .arg(&swift_bin)
        .output()
        .expect("invoke swiftc");
    assert!(
        compile.status.success(),
        "swiftc failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&swift_bin).output().expect("run swift_app");
    assert!(
        run.status.success(),
        "swift_app failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(
        stdout.trim().starts_with("SWIFT6_OK:120.0:12.5:"),
        "unexpected swift output: {stdout}"
    );
    let _ = std::fs::remove_dir_all(&root);
}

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

#[test]
fn v03_real_openjdk21_jni_xcheck_direct_heap_and_caught_traps() {
    let Some(jdk) = find_openjdk_home() else {
        eprintln!("skipping OpenJDK JNI test (JDK not found)");
        return;
    };

    // Includes both T0 (bounds-eliminated) and T1 (partial-write-on-trap) exports + SlabView!
    let src = r#"
type DocRow = Value<{ readonly score: f64; readonly title: StrSlice }>;

export function partialWrite(out: Float64Array, count: i32): i32 {
    let i: i32 = 0;
    while (i < count) {
        out[i] = f64(i + 1) * 10.0;
        i = i + 1;
    }
    return i;
}

export function saxpy(a: f64, x: Float64Array, y: Float64Array): f64 {
    let sum: f64 = 0.0;
    for (let i = 0; i < x.length; i++) {
        const v: f64 = a * x[i] + y[i];
        y[i] = v;
        sum += v;
    }
    return sum;
}

export function scanDocs(slab: SlabView<DocRow>, needle: StrSlice): f64 {
    let total: f64 = 0.0;
    for (let i = 0; i < slab.length; i++) {
        if (strContainsAsciiFold(slab.at(i).title, needle)) {
            total += slab.at(i).score;
        }
    }
    return total;
}
"#;
    let checked = check_and_certify("jni_kern.ibx.ts", src, false).expect("check jni_kern");
    let root = std::env::temp_dir().join(format!("ibx_v03_jni_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let bdir = root.join("bundle");

    // Package intentionally includes `_` to verify JNI `_1` escaping!
    let pkg = "ibx.test_pkg";
    let m = emit_bundle_with_package(&checked, "jni_kern", pkg, &bdir, &CEmitOptions::default())
        .expect("emit bundle");

    // Verify generated Kotlin and ProGuard consumer rules!
    let kt_src = std::fs::read_to_string(&m.kt_path).unwrap();
    assert!(kt_src.contains("package ibx.test_pkg"));
    assert!(kt_src.contains("object JniKernKernel"));
    assert!(kt_src.contains("ReadOnlyBufferException"));
    assert!(kt_src.contains("@JvmStatic"));
    let pg_src = std::fs::read_to_string(&m.proguard_path).unwrap();
    assert!(pg_src.contains("-keep class ibx.test_pkg.JniKernKernel$TrapException"));
    assert!(pg_src.contains("public <init>(int, java.lang.String);"));

    // Compile `<stem>_jni.c` + `lib<stem>.a` into a real JNI shared library with `-std=c11 -pedantic-errors -Werror -fvisibility=hidden`!
    let jni_inc = jdk.join("include");
    let jni_os = if cfg!(target_os = "macos") { "darwin" } else { "linux" };
    let jni_platform = jni_inc.join(jni_os);
    let dylib_path = root.join(format!("libjni_kern_jni.{}", std::env::consts::DLL_EXTENSION));
    let cc = Command::new("clang")
        .arg("-std=c11")
        .arg("-pedantic-errors")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-fvisibility=hidden")
        .arg("-O2")
        .arg("-shared")
        .arg("-fPIC")
        .arg("-I")
        .arg(&jni_inc)
        .arg("-I")
        .arg(&jni_platform)
        .arg("-I")
        .arg(&m.include_dir)
        .arg(&m.jni_c_path)
        .arg(&m.static_lib_path)
        .arg("-lm")
        .arg("-o")
        .arg(&dylib_path)
        .output()
        .expect("compile jni dylib");
    assert!(
        cc.status.success(),
        "clang jni dylib failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );

    // Compile Java class matching the exact Kotlin `object JniKernKernel` JVM ABI & run under `java -Xcheck:jni`!
    let java_dir = root.join("java/ibx/test_pkg");
    std::fs::create_dir_all(&java_dir).unwrap();
    let slab_bytes = build_sample_doc_slab();
    let slab_signed_csv: String = slab_bytes
        .iter()
        .map(|&b| (b as i8).to_string())
        .collect::<Vec<_>>()
        .join(", ");

    std::fs::write(
        java_dir.join("JniKernKernel.java"),
        format!(
            r#"
package ibx.test_pkg;
import java.nio.ByteBuffer;
import java.nio.ByteOrder;
import java.nio.ReadOnlyBufferException;
import java.nio.charset.StandardCharsets;

public final class JniKernKernel {{
    public static final class TrapException extends RuntimeException {{
        public final int code;
        public TrapException(int code, String message) {{
            super(message);
            this.code = code;
        }}
    }}

    private static native int nPartialWriteDirect(ByteBuffer out, int outPos, int outRem, int count);
    private static native int nPartialWriteHeap(double[] out, int count);
    private static native double nSaxpyDirect(double a, ByteBuffer x, int xPos, int xRem, ByteBuffer y, int yPos, int yRem);
    private static native double nSaxpyHeap(double a, double[] x, double[] y);
    private static native double nScanDocsDirect(ByteBuffer slab, int sPos, int sRem, ByteBuffer needle, int nPos, int nRem);
    private static native double nScanDocsHeap(byte[] slab, byte[] needle);

    public static void main(String[] args) {{
        System.load(args[0]);

        // 1. Direct ByteBuffer happy path + sliced position() > 0!
        ByteBuffer xBuf = ByteBuffer.allocateDirect(40).order(ByteOrder.nativeOrder());
        xBuf.position(8); // 8-byte aligned slice offset
        xBuf.putDouble(1.0).putDouble(2.0).putDouble(3.0).putDouble(4.0);
        xBuf.position(8);
        xBuf.limit(40);
        ByteBuffer yBuf = ByteBuffer.allocateDirect(32).order(ByteOrder.nativeOrder());
        yBuf.putDouble(10.0).putDouble(20.0).putDouble(30.0).putDouble(40.0);
        yBuf.flip();
        double sDirect = nSaxpyDirect(2.0, xBuf, xBuf.position(), xBuf.remaining(), yBuf, yBuf.position(), yBuf.remaining());
        if (sDirect != 120.0 || yBuf.getDouble(0) != 12.0 || yBuf.getDouble(24) != 48.0) {{
            throw new AssertionError("direct saxpy mismatch: " + sDirect);
        }}

        // 2. Zero-capacity direct ByteBuffer (GetDirectBufferAddress may be NULL -> (NULL, 0) zero UB!)
        ByteBuffer emptyDirect = ByteBuffer.allocateDirect(0).order(ByteOrder.nativeOrder());
        double sEmpty = nSaxpyDirect(2.0, emptyDirect, 0, 0, emptyDirect, 0, 0);
        if (sEmpty != 0.0) throw new AssertionError("empty direct mismatch");

        // 3. Non-direct ByteBuffer rejected cleanly (`cap < 0` check before unsigned cast!)
        ByteBuffer heapBuf = ByteBuffer.allocate(32);
        boolean caughtNonDirect = false;
        try {{
            nSaxpyDirect(2.0, heapBuf, 0, 32, yBuf, 0, 32);
        }} catch (IllegalArgumentException e) {{
            caughtNonDirect = true;
        }}
        if (!caughtNonDirect) throw new AssertionError("must reject non-direct ByteBuffer");

        // 4. Unaligned direct ByteBuffer rejected cleanly!
        ByteBuffer unaligned = ByteBuffer.allocateDirect(40);
        boolean caughtUnaligned = false;
        try {{
            nSaxpyDirect(2.0, unaligned, 1, 32, yBuf, 0, 32);
        }} catch (IllegalArgumentException e) {{
            caughtUnaligned = true;
        }}
        if (!caughtUnaligned) throw new AssertionError("must reject unaligned direct ByteBuffer");

        // 5. Direct buffer overlap (two slices of ONE ByteBuffer) caught as TrapException(code=2 ALIAS)!
        ByteBuffer oneBuf = ByteBuffer.allocateDirect(64).order(ByteOrder.nativeOrder());
        boolean caughtDirectAlias = false;
        try {{
            nSaxpyDirect(2.0, oneBuf, 0, 32, oneBuf, 16, 32);
        }} catch (TrapException e) {{
            if (e.code != 2) throw new AssertionError("expected ALIAS=2, got " + e.code);
            caughtDirectAlias = true;
        }}
        if (!caughtDirectAlias) throw new AssertionError("must catch direct buffer overlap");

        // 6. Heap array happy path + IsSameObject aliasing check!
        double[] hx = new double[]{{1.0, 2.0, 3.0, 4.0}};
        double[] hy = new double[]{{10.0, 20.0, 30.0, 40.0}};
        double sHeap = nSaxpyHeap(2.0, hx, hy);
        if (sHeap != 120.0 || hy[3] != 48.0) throw new AssertionError("heap saxpy mismatch");

        boolean caughtHeapAlias = false;
        try {{
            nSaxpyHeap(2.0, hx, hx);
        }} catch (TrapException e) {{
            if (e.code != 2) throw new AssertionError("expected ALIAS=2, got " + e.code);
            caughtHeapAlias = true;
        }}
        if (!caughtHeapAlias) throw new AssertionError("must catch heap IsSameObject alias");

        // 7. Partial-write commit (mode 0) on heap array trap!
        double[] pw = new double[]{{0.0, 0.0}};
        boolean caughtPw = false;
        try {{
            nPartialWriteHeap(pw, 4);
        }} catch (TrapException e) {{
            if (e.code != 1) throw new AssertionError("expected BOUNDS=1, got " + e.code);
            caughtPw = true;
        }}
        if (!caughtPw || pw[0] != 10.0 || pw[1] != 20.0) {{
            throw new AssertionError("mode-0 partial writes must commit on trap: " + pw[0] + "," + pw[1]);
        }}

        // 8. SlabView direct (BIG_ENDIAN default accepted!) & heap + invalid slab TrapException(code=3)!
        byte[] slabArr = new byte[]{{ {slab_signed_csv} }};
        byte[] needleArr = "SWIFT".getBytes(StandardCharsets.UTF_8);
        double docHeap = nScanDocsHeap(slabArr, needleArr);
        if (docHeap != 12.5) throw new AssertionError("heap slab mismatch: " + docHeap);

        ByteBuffer slabDirect = ByteBuffer.allocateDirect(slabArr.length); // BIG_ENDIAN default!
        slabDirect.put(slabArr).flip();
        ByteBuffer needleDirect = ByteBuffer.allocateDirect(needleArr.length);
        needleDirect.put(needleArr).flip();
        double docDirect = nScanDocsDirect(slabDirect, 0, slabDirect.remaining(), needleDirect, 0, needleDirect.remaining());
        if (docDirect != 12.5) throw new AssertionError("direct slab mismatch: " + docDirect);

        boolean caughtBadSlab = false;
        try {{
            nScanDocsHeap(new byte[]{{1, 2, 3}}, needleArr);
        }} catch (TrapException e) {{
            if (e.code != 3) throw new AssertionError("expected SLAB=3, got " + e.code);
            caughtBadSlab = true;
        }}
        if (!caughtBadSlab) throw new AssertionError("must catch bad slab");

        System.out.println("JNI_XCHECK_OK:" + sDirect + ":" + docDirect + ":" + pw[1]);
    }}
}}
"#
        ),
    )
    .unwrap();

    let classes_dir = root.join("classes");
    std::fs::create_dir_all(&classes_dir).unwrap();
    let javac = Command::new(jdk.join("bin/javac"))
        .arg("-d")
        .arg(&classes_dir)
        .arg(java_dir.join("JniKernKernel.java"))
        .output()
        .expect("run javac");
    assert!(
        javac.status.success(),
        "javac failed:\n{}",
        String::from_utf8_lossy(&javac.stderr)
    );

    let java = Command::new(jdk.join("bin/java"))
        .arg("-Xcheck:jni")
        .arg("-cp")
        .arg(&classes_dir)
        .arg("ibx.test_pkg.JniKernKernel")
        .arg(&dylib_path)
        .output()
        .expect("run java -Xcheck:jni");
    let stdout = String::from_utf8_lossy(&java.stdout);
    let stderr = String::from_utf8_lossy(&java.stderr);
    assert!(
        java.status.success(),
        "java -Xcheck:jni failed:\nstdout={stdout}\nstderr={stderr}"
    );
    assert!(
        !stderr.contains("WARNING in native method"),
        "-Xcheck:jni emitted native warnings:\n{stderr}"
    );
    assert_eq!(stdout.trim(), "JNI_XCHECK_OK:120.0:12.5:20.0");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn v03_real_rust_two_bundles_send_sync_slab_and_caught_traps() {
    let src_a = r#"
type DocRow = Value<{ readonly score: f64; readonly title: StrSlice }>;
export function matchScore(slab: SlabView<DocRow>, needle: StrSlice): f64 {
    let total: f64 = 0.0;
    for (let i = 0; i < slab.length; i++) {
        if (strContainsAsciiFold(slab.at(i).title, needle)) {
            total += slab.at(i).score;
        }
    }
    return total;
}
export function fillBuf(out: Float64Array, n: i32): i32 {
    for (let i = 0; i < n; i++) {
        out[i] = f64(i) * 2.0;
    }
    return n;
}
"#;
    let src_b = r#"
export function addMul(a: i32, b: i32): i32 {
    return a * b + 7;
}
"#;
    let ch_a = check_and_certify("rust_a.ibx.ts", src_a, false).unwrap();
    let ch_b = check_and_certify("rust_b.ibx.ts", src_b, false).unwrap();

    let root = std::env::temp_dir().join(format!("ibx_v03_rust_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let dir_a = root.join("a");
    let dir_b = root.join("b");
    let ma = emit_bundle(&ch_a, "rust_a", &dir_a, &CEmitOptions::default()).unwrap();
    let mb = emit_bundle(&ch_b, "rust_b", &dir_b, &CEmitOptions::default()).unwrap();

    std::fs::copy(&ma.rs_path, root.join("rust_a.rs")).unwrap();
    std::fs::copy(&mb.rs_path, root.join("rust_b.rs")).unwrap();

    let slab_bytes = build_sample_doc_slab();
    let slab_csv: String = slab_bytes
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(", ");

    let main_rs = root.join("main.rs");
    std::fs::write(
        &main_rs,
        format!(
            r#"
mod rust_a;
mod rust_b;

fn assert_send_sync<T: Send + Sync>() {{}}
fn assert_std_error<T: core::error::Error>() {{}}

fn main() {{
    assert_send_sync::<rust_a::IbxSlab<'static>>();
    assert_std_error::<rust_a::TrapError>();

    let raw: &[u8] = &[{slab_csv}];
    let slab = rust_a::open_ibsl_view(raw, rust_a::DOC_ROW_SLAB_STRIDE).expect("open_ibsl_view");
    let s = rust_a::match_score(slab, "SWIFT").expect("match_score");
    assert_eq!(s, 12.5);

    // Invalid slab caught as Err(TrapError) without panicking/exiting!
    let bad = rust_a::match_score(&[1u8, 2, 3], "x").unwrap_err();
    assert_eq!(bad.code, rust_a::TrapCode::Slab);

    // Empty slice & bounds trap caught cleanly!
    let mut empty = [];
    assert_eq!(rust_a::fill_buf(&mut empty, 0).unwrap(), 0);
    let mut small = [0.0f64; 2];
    let oob = rust_a::fill_buf(&mut small, 5).unwrap_err();
    assert_eq!(oob.code, rust_a::TrapCode::Bounds);
    assert_eq!(small, [0.0, 0.0]); // T0 hoisted guard trapped before writing!

    // Second linked static archive works in same Rust binary with zero symbol collisions!
    assert_eq!(rust_b::add_mul(6, 7).unwrap(), 49);
    println!("RUST2_OK:{{}}:{{}}", s, rust_b::add_mul(6, 7).unwrap());
}}
"#
        ),
    )
    .unwrap();

    let bin = root.join("rs_multi");
    let out = Command::new("rustc")
        .arg("--edition=2024")
        .arg("-O")
        .arg("-L")
        .arg(format!("native={}", dir_a.display()))
        .arg("-L")
        .arg(format!("native={}", dir_b.display()))
        .arg(&main_rs)
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("invoke rustc");
    assert!(
        out.status.success(),
        "rustc multi-bundle failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let run = Command::new(&bin).output().expect("run rs_multi");
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "RUST2_OK:12.5:49");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn v03_embeddability_gates_c11_edge_cases_multithread_and_4arm_post_trap_parity() {
    // 1. Embeddability rejections: IBX1020 (mutable global / const new TypedArray) & IBX1021 (allocating export).
    let mut_global_src = r#"
let counter: i32 = 0;
export function readCounter(): i32 { return counter; }
"#;
    let ch_mg = check_and_certify("mg.ibx.ts", mut_global_src, false).unwrap();
    let err_mg = crate::check_embeddable_module(&ch_mg.module, &ch_mg.report).unwrap_err();
    assert!(err_mg.contains("IBX1020"), "expected IBX1020, got {err_mg}");

    let const_alloc_global_src = r#"
const scratch: Float64Array = new Float64Array(8);
export function get0(): f64 { return scratch[0]; }
"#;
    let ch_cag = check_and_certify("cag.ibx.ts", const_alloc_global_src, false).unwrap();
    let err_cag = crate::check_embeddable_module(&ch_cag.module, &ch_cag.report).unwrap_err();
    assert!(err_cag.contains("IBX1020"), "expected IBX1020 on const TypedArray global, got {err_cag}");

    let alloc_export_src = r#"
export function mk(n: i32): f64 {
    const tmp = new Float64Array(n);
    return tmp.length > 0 ? tmp[0] : 0.0;
}
"#;
    let err_ae = check_and_certify("ae.ibx.ts", alloc_export_src, false).unwrap_err();
    assert!(
        err_ae.iter().any(|d| d.code == "IBX2001"),
        "expected IBX2001 on allocating export, got {err_ae:?}"
    );

    // 2. Strict C11 edge cases + ASan/UBSan + 8-thread concurrent stress + post-trap buffer parity!
    let edge_src = r#"
type DocRow = Value<{ readonly score: f64; readonly title: StrSlice }>;

export function partialT1(out: Float64Array, n: i32): i32 {
    let i: i32 = 0;
    while (i < n) {
        out[i] = f64(i + 1) * 3.0;
        i = i + 1;
    }
    return i;
}

export function writeWithSlab(out: Uint8Array, slab: SlabView<DocRow>): f64 {
    if (out.length > 0) {
        out[0] = slab.length;
    }
    return slab.length > 0 ? slab.at(0).score : 0.0;
}

export function recDepth(n: i32): i32 {
    if (n <= 0) return 0;
    return 1 + recDepth(n - 1);
}
"#;
    let ch = check_and_certify("edge.ibx.ts", edge_src, false).unwrap();
    let mut c_src = emit_c(
        &ch.module,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: "edge_".into(),
            ..Default::default()
        },
    );
    let slab_bytes = build_sample_doc_slab();
    let slab_csv: String = slab_bytes
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(", ");

    // Append C11 + pthread stress harness verifying every ABI corner case!
    c_src.push_str(&format!(
        r#"
#include <pthread.h>
#include <stdio.h>

static void *worker_fn(void *arg) {{
    int tid = *(int *)arg;
    for (int iter = 0; iter < 200; iter++) {{
        double buf[4] = {{0.0, 0.0, 0.0, 0.0}};
        int32_t res = 999;
        const char *msg = NULL;
        if ((iter + tid) % 2 == 0) {{
            uint32_t st = edge_partialT1(buf, 4u, 4, &res, &msg);
            if (st != IBX_OK || res != 4 || buf[3] != 12.0 || msg != NULL) return (void *)1;
        }} else {{
            uint32_t st = edge_partialT1(buf, 2u, 4, &res, &msg);
            if (st != IBX_TRAP_BOUNDS || res != 999 || buf[0] != 3.0 || buf[1] != 6.0 || !msg) return (void *)2;
        }}
    }}
    return NULL;
}}

int main(void) {{
    const char *msg = NULL;
    int32_t sentinel = 777;
    /* (a) NULL out_result -> IBX_TRAP_OTHER */
    if (edge_partialT1(NULL, 0u, 0, NULL, &msg) != IBX_TRAP_OTHER) return 10;
    /* (b) (NULL, len > 0) -> IBX_TRAP_OTHER, *out_result untouched */
    if (edge_partialT1(NULL, 4u, 2, &sentinel, &msg) != IBX_TRAP_OTHER || sentinel != 777) return 11;
    /* (c) (NULL, 0) legal empty buffer */
    int32_t zero_res = -1;
    if (edge_partialT1(NULL, 0u, 0, &zero_res, &msg) != IBX_OK || zero_res != 0) return 12;
    /* (d) out_result overlapping writable buffer -> IBX_TRAP_ALIAS, *out_result untouched */
    double overlap_buf[4] = {{0}};
    if (edge_partialT1(overlap_buf, 4u, 1, (int32_t *)(void *)overlap_buf, &msg) != IBX_TRAP_ALIAS) return 13;
    /* (e) Writable buffer overlapping SlabView raw bytes -> IBX_TRAP_ALIAS */
    uint8_t slab_rw[] = {{ {slab_csv} }};
    double s_out = 55.0;
    if (edge_writeWithSlab(slab_rw, 8u, slab_rw, (uint32_t)sizeof(slab_rw), &s_out, &msg) != IBX_TRAP_ALIAS || s_out != 55.0) return 14;
    /* (f) Recursion depth limit IBX_TRAP_STACK (256) */
    int32_t r_ok = 0;
    if (edge_recDepth(100, &r_ok, &msg) != IBX_OK || r_ok != 100) return 15;
    int32_t r_trapped = 888;
    if (edge_recDepth(300, &r_trapped, &msg) != IBX_TRAP_STACK || r_trapped != 888) return 16;
    /* (g) 8-thread concurrent happy + trap stress */
    pthread_t th[8];
    int tids[8];
    for (int i = 0; i < 8; i++) {{
        tids[i] = i;
        if (pthread_create(&th[i], NULL, worker_fn, &tids[i]) != 0) return 17;
    }}
    for (int i = 0; i < 8; i++) {{
        void *ret = NULL;
        pthread_join(th[i], &ret);
        if (ret != NULL) return 18;
    }}
    printf("EDGE_OK\n");
    return 0;
}}
"#
    ));

    let root = std::env::temp_dir().join(format!("ibx_v03_edge_{}", std::process::id()));
    let _ = std::fs::create_dir_all(&root);
    let bin = root.join("edge_asan");
    compile_c_to_binary(
        &c_src,
        &bin,
        &CEmitOptions {
            emit_main: false,
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("compile edge ASan+UBSan");
    let run = Command::new(&bin).output().expect("run edge_asan");
    assert!(
        run.status.success(),
        "edge_asan failed (code={:?}):\nstdout={}\nstderr={}",
        run.status.code(),
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "EDGE_OK");

    // Verify JS/.ibc post-trap buffer & recursion-depth parity!
    let mut js = emit_js(
        &ch.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            ..Default::default()
        },
    );
    js.push_str(
        r#"
const out = new Float64Array(2);
let caughtOob = false;
try { partialT1(out, 4); } catch (e) { caughtOob = (e instanceof RangeError); }
if (!caughtOob || out[0] !== 3 || out[1] !== 6) throw new Error("JS partial write mismatch");
let caughtStack = false;
try { recDepth(300); } catch (e) { caughtStack = (e instanceof RangeError); }
if (!caughtStack) throw new Error("JS stack depth parity mismatch");
console.log("JS_PARITY_OK");
"#,
    );
    let js_path = root.join("edge.mjs");
    std::fs::write(&js_path, &js).unwrap();
    let node = Command::new("node").arg(&js_path).output().expect("run node");
    assert!(
        node.status.success(),
        "node parity failed:\n{}",
        String::from_utf8_lossy(&node.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&node.stdout).trim(), "JS_PARITY_OK");

    // Verify `.ibc` catches recursion depth parity cleanly inside `ibex-vm`!
    let ibc_bytes = compile_to_ibc(&ch.module, false).unwrap();
    let mut vm = ibex_vm::Vm::new(ibex_vm::VmConfig::default()).unwrap();
    vm.run_module(ibc_bytes).unwrap();
    let f_rec = vm.get_global("recDepth");
    assert_eq!(
        vm.call_value(f_rec, ibex_value::Value::UNDEFINED, &[ibex_value::Value::from_f64(100.0)])
            .unwrap()
            .as_f64(),
        Some(100.0)
    );
    assert!(
        vm.call_value(f_rec, ibex_value::Value::UNDEFINED, &[ibex_value::Value::from_f64(300.0)])
            .is_err(),
        ".ibc must trap at 256 recursion depth matching C11"
    );

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn v03_seam_native_trap_surfaces_catchable_js_range_error() {
    // Also verify `seam_bridge_test` style native C11 leaf traps surface as catchable JS `RangeError`
    // inside `ibex-vm` WITHOUT terminating the host process!
    let src = r#"
export function writeAt(buf: Float64Array, idx: i32, val: f64): f64 {
    buf[idx] = val;
    return buf[idx];
}
"#;
    let ch = check_and_certify("seam_trap.ibx.ts", src, false).unwrap();
    let root = std::env::temp_dir().join(format!("ibx_v03_seam_trap_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let m = emit_bundle(&ch, "seam_trap", &root, &CEmitOptions::default()).unwrap();
    // Verify generated `<stem>_seam.rs` uses `vm.make_range_error` and flat non-aborting C ABI!
    let seam_rs = std::fs::read_to_string(&m.seam_rs_path).unwrap();
    assert!(seam_rs.contains("vm.make_range_error(&msg)"));
    assert!(seam_rs.contains("fn ibx_fueled_seam_trap_writeAt("));
    assert!(seam_rs.contains("SEAM_ABI_VERSION: u32 = 3u32"));
    assert!(!seam_rs.contains("vm.call_value"));
    assert!(!seam_rs.contains("exit(1)"));
    assert!(Path::new(&m.h_path).is_file());
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn v04_fueled_c11_budget_refill_substring_dos_zero_len_ubsan_and_cert_manifest() {
    use crate::{
        is_valid_leaf_stem, module_all_exports_bounded_t0, sha256_hex,
    };
    // 1. Injective stem grammar checks (`LLP 0020.004 §3.1`)
    assert!(is_valid_leaf_stem("search_rank"));
    assert!(is_valid_leaf_stem("a0_b1"));
    assert!(!is_valid_leaf_stem(""));
    assert!(!is_valid_leaf_stem("SearchRank"));
    assert!(!is_valid_leaf_stem("foo-bar"));
    assert!(!is_valid_leaf_stem("a__b"));
    assert!(!is_valid_leaf_stem("1abc"));
    assert!(!is_valid_leaf_stem("foo$bar"));

    // 2. T0 vs T1 classification (while loop -> T1, counted unit-step no-alloc -> T0)
    let t1_src = r#"
export function spin(n: i32): i32 {
    let i: i32 = 0;
    while (i < n) { i = (i + 1) | 0; }
    return i;
}
"#;
    let ch_t1 = check_and_certify("spin.ibx.ts", t1_src, false).unwrap();
    assert!(!module_all_exports_bounded_t0(&ch_t1.module, &ch_t1.report));

    let src = r#"
export function scanFold(hay: StrSlice, needle: StrSlice): i32 {
    return strContainsAsciiFold(hay, needle) ? 1 : 0;
}
export function sumHoisted(xs: Float64Array, out: Float64Array): f64 {
    let acc: f64 = 0.0;
    for (let i = 0; i < xs.length; i++) {
        out[i] = xs[i] * 2.0;
        acc += xs[i];
    }
    return acc;
}
export function strChecks(a: StrSlice, b: StrSlice): i32 {
    let r: i32 = 0;
    if (strEq(a, b)) r = (r + 1) | 0;
    if (strStartsWith(a, b)) r = (r + 2) | 0;
    if (strContains(a, b)) r = (r + 4) | 0;
    if (strCompare(a, b) === 0) r = (r + 8) | 0;
    if (strHash32(a) === 2166136261) r = (r + 16) | 0;
    return r;
}
"#;
    let ch = check_and_certify("budget_kern.ibx.ts", src, false).unwrap();
    assert!(module_all_exports_bounded_t0(&ch.module, &ch.report));

    let root = std::env::temp_dir().join(format!("ibx_v04_budget_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    let ubsan_opts = CEmitOptions {
        ubsan: true,
        ..Default::default()
    };
    let m = emit_bundle(&ch, "budget_kern", &root, &ubsan_opts).unwrap();

    // 3. Verify cert.json embeds cryptographic SHA-256 digests matching actual files on disk!
    let cert = std::fs::read_to_string(&m.cert_json_path).unwrap();
    let src_sha = sha256_hex(src.as_bytes());
    let c_sha = sha256_hex(&std::fs::read(&m.c_path).unwrap());
    let seam_rs_sha = sha256_hex(&std::fs::read(&m.seam_rs_path).unwrap());
    let seam_mjs_sha = sha256_hex(&std::fs::read(&m.seam_mjs_path).unwrap());
    assert!(cert.contains(&format!("\"source_sha256\": \"{src_sha}\"")));
    assert!(cert.contains(&format!("\"budget_kern.c\": \"{c_sha}\"")));
    assert!(cert.contains(&format!("\"budget_kern_seam.rs\": \"{seam_rs_sha}\"")));
    assert!(cert.contains(&format!("\"budget_kern.seam.mjs\": \"{seam_mjs_sha}\"")));
    assert!(!cert.contains("/Users/"));

    // 4. Compile & run C11 UBSan+ASan harness exercising:
    //    - Adversarial `"a"*4096` vs `"a"*2048 + "b"` substring DoS halting with IBX_TRAP_TIMEOUT=9,
    //    - Refill callback spanning multiple chunks on `sumHoisted`,
    //    - Zero-length NULL pointers to `strChecks(NULL, 0, NULL, 0)` with zero UBSan errors!
    let harness_c = root.join("harness.c");
    std::fs::write(
        &harness_c,
        r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t fuel;
    uint8_t timed_out;
    uint8_t (*refill)(void *ctx, uint64_t *fuel, uint64_t needed);
    void *ctx;
} IbxBudget;

extern uint32_t ibx_fueled_budget_kern_scanFold(
    const uint8_t *h, uint32_t hlen, const uint8_t *n, uint32_t nlen,
    IbxBudget *b, int32_t *out, const char **msg);
extern uint32_t ibx_fueled_budget_kern_sumHoisted(
    const double *xs, uint32_t xlen, double *out_arr, uint32_t olen,
    IbxBudget *b, double *out, const char **msg);
extern uint32_t ibx_fueled_budget_kern_strChecks(
    const uint8_t *a, uint32_t alen, const uint8_t *b, uint32_t blen,
    IbxBudget *bud, int32_t *out, const char **msg);

typedef struct { uint64_t reserve; uint64_t granted; uint32_t calls; } Ctx;
static uint8_t refill_cb(void *p, uint64_t *fuel, uint64_t needed) {
    Ctx *c = (Ctx *)p;
    c->calls++;
    uint64_t deficit = needed > *fuel ? (needed - *fuel) : 0u;
    if (c->reserve < deficit) return 0u;
    uint64_t g = 4096u > deficit ? 4096u : deficit;
    if (g > c->reserve) g = c->reserve;
    c->reserve -= g;
    c->granted += g;
    *fuel += g;
    return 1u;
}

int main(void) {
    const char *msg = NULL;
    // (a) Adversarial repeated-char substring DoS -> halts with status 9 (IBX_TRAP_TIMEOUT)!
    uint8_t hay[4096];
    uint8_t ndl[2049];
    memset(hay, 'a', sizeof(hay));
    memset(ndl, 'a', 2048);
    ndl[2048] = 'b';
    IbxBudget b1 = { 5000u, 0u, NULL, NULL };
    int32_t found = -1;
    uint32_t st = ibx_fueled_budget_kern_scanFold(hay, sizeof(hay), ndl, sizeof(ndl), &b1, &found, &msg);
    if (st != 9u || b1.timed_out != 1u || found != -1) {
        fprintf(stderr, "FAIL dos: st=%u to=%u found=%d\n", st, b1.timed_out, found);
        return 1;
    }

    // (b) Hoisted leaf loop with chunked deadline-style refill callback spanning multiple chunks!
    const uint32_t N = 150000u;
    double *xs = (double *)calloc(N, sizeof(double));
    double *ys = (double *)calloc(N, sizeof(double));
    for (uint32_t i = 0; i < N; i++) xs[i] = 1.0;
    Ctx ctx = { 2000000u, 4096u, 0u };
    IbxBudget b2 = { 4096u, 0u, refill_cb, &ctx };
    double acc = 0.0;
    st = ibx_fueled_budget_kern_sumHoisted(xs, N, ys, N, &b2, &acc, &msg);
    if (st != 0u || acc != (double)N || ys[N - 1] != 2.0 || ctx.calls < 2u) {
        fprintf(stderr, "FAIL hoisted: st=%u acc=%.1f calls=%u\n", st, acc, ctx.calls);
        return 2;
    }
    // Same hoisted loop with tiny reserve MUST trap status 9!
    Ctx ctx_low = { 100u, 100u, 0u };
    IbxBudget b3 = { 100u, 0u, refill_cb, &ctx_low };
    st = ibx_fueled_budget_kern_sumHoisted(xs, N, ys, N, &b3, &acc, &msg);
    if (st != 9u) {
        fprintf(stderr, "FAIL hoisted low: st=%u\n", st);
        return 3;
    }
    free(xs);
    free(ys);

    // (c) Zero-length NULL pointers to all string helpers under UBSan+ASan!
    IbxBudget b4 = { 1000u, 0u, NULL, NULL };
    int32_t mask = 0;
    st = ibx_fueled_budget_kern_strChecks(NULL, 0u, NULL, 0u, &b4, &mask, &msg);
    if (st != 0u || mask != 31) {
        fprintf(stderr, "FAIL zero-len: st=%u mask=%d\n", st, mask);
        return 4;
    }
    printf("PASS_V04_BUDGET\n");
    return 0;
}
"#,
    )
    .unwrap();
    let bin = root.join("harness_bin");
    let cc = Command::new("clang")
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-O2")
        .arg("-fsanitize=undefined,address")
        .arg("-fno-sanitize-recover=all")
        .arg(&harness_c)
        .arg(&m.static_lib_path)
        .arg("-o")
        .arg(&bin)
        .arg("-lm")
        .output()
        .expect("clang harness");
    assert!(
        cc.status.success(),
        "clang v04 harness failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&bin)
        .env("ASAN_OPTIONS", "detect_leaks=0:halt_on_error=1")
        .output()
        .expect("run v04 harness");
    assert!(
        run.status.success(),
        "v04 harness failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "PASS_V04_BUDGET"
    );
    let _ = std::fs::remove_dir_all(&root);
}
