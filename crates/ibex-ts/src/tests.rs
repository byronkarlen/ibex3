//! End-to-end differential parity (`native == js (Node) == ibc (ibex-vm)`), Clang UBSan/ASan,
//! zero-copy `IBSL` v1 `TypedSlab` round-trip, C/Rust FFI header, and diagnostic tests.
//!
//! @ref LLP 0017#phased-verification--benchmarks — cross-target differential parity & certification

use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use ibex_seam::{
    DEFAULT_DECODE_BUDGET_BYTES, SlabFieldKind, StringOffsetMode, TypedSlabBuilder, TypedSlabSchema,
};
use ibex_vm::{Vm, VmConfig};

use crate::{
    CEmitOptions, JsEmitOptions, check_and_certify, check_source, compile_c_to_binary,
    compile_to_ibc, emit_c, emit_h, emit_js,
};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn unique_tmp(name: &str) -> std::path::PathBuf {
    let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("ibex_ts_test_{}_{}_{}", std::process::id(), id, name))
}

/// Compile `src` to ALL THREE targets (`native` with Clang UBSan, `plain JS` run on Node,
/// and `.ibc` run on `ibex-vm`) and assert bit-identical `OK <answer>` output!
fn assert_three_way_parity(name: &str, src: &str, expected: &str) {
    let checked = check_and_certify(name, src, false)
        .unwrap_or_else(|d| panic!("{name} failed check:\n{}", crate::format_diagnostics_human(&d)));

    // 1. Native C11 (with UBSan + ASan enabled!)
    let c_opts = CEmitOptions {
        emit_main: true,
        symbol_prefix: String::new(),
        fast_build: false,
        ubsan: true,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &c_opts);
    let bin = unique_tmp(name);
    compile_c_to_binary(&c_src, &bin, &c_opts)
        .unwrap_or_else(|e| panic!("{name} clang compile failed:\n{e}\n--- C ---\n{c_src}"));
    let nat_out = Command::new(&bin).output().expect("run native binary");
    let _ = std::fs::remove_file(&bin);
    assert!(
        nat_out.status.success(),
        "{name} native binary failed (status {:?}): stderr={}",
        nat_out.status,
        String::from_utf8_lossy(&nat_out.stderr)
    );
    let nat_stdout = String::from_utf8_lossy(&nat_out.stdout).trim().to_owned();
    assert_eq!(
        nat_stdout, expected,
        "{name} native mismatch (expected {expected}, got {nat_stdout})"
    );

    // 2. Plain JS run directly on Node (zero Wasm, zero runtime!)
    let js_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            ..Default::default()
        },
    );
    let js_file = unique_tmp(&format!("{name}.mjs"));
    std::fs::write(&js_file, &js_src).expect("write js");
    let node_out = Command::new("node").arg(&js_file).output().expect("run node");
    let _ = std::fs::remove_file(&js_file);
    assert!(
        node_out.status.success(),
        "{name} node failed: stderr={}\n--- JS ---\n{js_src}",
        String::from_utf8_lossy(&node_out.stderr)
    );
    let node_stdout = String::from_utf8_lossy(&node_out.stdout).trim().to_owned();
    assert_eq!(
        node_stdout, expected,
        "{name} node JS mismatch (expected {expected}, got {node_stdout})\n--- JS ---\n{js_src}"
    );

    // 3. `.ibc` bytecode compiled via `--target js -> ibex-compile` and run in `ibex-vm`!
    let ibc = compile_to_ibc(&checked.module, false)
        .unwrap_or_else(|e| panic!("{name} ibc compile failed: {e}"));
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    vm.run_module(ibc).expect("run ibc module");
    let entry = vm.get_global("benchMain");
    let val = vm
        .call_value(entry, ibex_value::Value::UNDEFINED, &[])
        .unwrap_or_else(|e| panic!("{name} ibc runtime err: {}", vm.format_value(e)));
    let ibc_str = format!("OK {}", vm.format_value(val));
    assert_eq!(
        ibc_str, expected,
        "{name} ibc mismatch (expected {expected}, got {ibc_str})"
    );
}

#[test]
fn parity_i32_u32_wrapping_and_idiv() {
    let src = r#"
export function benchMain(): i32 {
    const a: i32 = 2147483647;
    const wrapAdd: i32 = (a + 1) | 0;      // -2147483648
    const wrapSub: i32 = (wrapAdd - 1) | 0;//  2147483647
    const wrapMul: i32 = Math.imul(100000, 100000);
    const d1: i32 = idiv(-2147483648, 2);  // -1073741824
    const d2: i32 = idiv(42, 7);           // 6
    const d3: i32 = idiv(-17, 5);          // -3
    const m1: i32 = imod(-17, 5);          // -2
    const u1: u32 = udiv(4000000000, 7);
    const s1: i32 = (wrapAdd >> 4) ^ (wrapSub & 255);
    return (wrapMul + d1 + d2 + d3 + m1 + (u1 | 0) + s1 + Math.clz32(256)) | 0;
}
"#;
    let wrap_add: i32 = i32::MAX.wrapping_add(1);
    let wrap_sub: i32 = wrap_add.wrapping_sub(1);
    let wrap_mul: i32 = 100_000i32.wrapping_mul(100_000);
    let d1: i32 = i32::MIN / 2;
    let d2: i32 = 42 / 7;
    let d3: i32 = -17 / 5;
    let m1: i32 = -17 % 5;
    let u1: u32 = 4_000_000_000u32 / 7;
    let s1: i32 = (wrap_add >> 4) ^ (wrap_sub & 255);
    let ans = wrap_mul
        .wrapping_add(d1)
        .wrapping_add(d2)
        .wrapping_add(d3)
        .wrapping_add(m1)
        .wrapping_add(u1 as i32)
        .wrapping_add(s1)
        .wrapping_add(256u32.leading_zeros() as i32);
    assert_three_way_parity("i32_wrap", src, &format!("OK {ans}"));
}

#[test]
fn parity_value_array_dot_product_certified_t0() {
    let src = r#"
type Point = Value<{ readonly x: f64; readonly y: f64; readonly z: f64 }>;

// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call, disjoint-buffers)
function sumDots(pts: ValueArray<Point>): f64 {
    let acc: f64 = 0.0;
    for (let i = 0; i < pts.length; i++) {
        const p: Point = pts[i];
        acc += p.x * p.y + p.y * p.z + p.z * p.x;
    }
    return acc;
}

function benchMain(): f64 {
    const pts = new ValueArray<Point>(256);
    for (let i: i32 = 0; i < 256; i++) {
        const x: f64 = f64((i & 31) + 1);
        const y: f64 = f64(((i + 1) & 31) + 1);
        const z: f64 = f64(((i + 2) & 31) + 1);
        pts.push({ x: x, y: y, z: z });
    }
    return sumDots(pts);
}
"#;
    let mut expected = 0.0f64;
    for i in 0..256i32 {
        let x = ((i & 31) + 1) as f64;
        let y = (((i + 1) & 31) + 1) as f64;
        let z = (((i + 2) & 31) + 1) as f64;
        expected += x * y + y * z + z * x;
    }
    let checked = check_and_certify("dot.ibx.ts", src, false).expect("certified");
    assert_eq!(checked.report.functions[0].tier, "T0");
    assert!(checked.report.functions[0].no_alloc);
    assert!(checked.report.functions[0].bounds_eliminated);
    assert_three_way_parity("value_array_dot", src, &format!("OK {expected}"));
}

#[test]
fn parity_discriminated_union_and_flat_tree_pool() {
    let src = r#"
type Node = Value<{ readonly op: i32; readonly val: f64; readonly left: i32; readonly right: i32 }>;
type Shape =
    | Value<{ readonly kind: 0; readonly r: f64 }>
    | Value<{ readonly kind: 1; readonly w: f64; readonly h: f64 }>;

// @ibx:require(no-alloc, no-indirect-call)
function area(s: Shape): f64 {
    switch (s.kind) {
        case 0: return 3.0 * s.r * s.r;
        case 1: return s.w * s.h;
    }
    return 0.0;
}

// @ibx:require(no-alloc, no-indirect-call)
function evalPool(nodes: ValueArray<Node>, idx: i32): f64 {
    const n: Node = nodes[idx];
    switch (n.op) {
        case 0: return n.val;
        case 1: return evalPool(nodes, n.left) + evalPool(nodes, n.right);
        case 2: return evalPool(nodes, n.left) * evalPool(nodes, n.right);
        default: return 0.0;
    }
}

function benchMain(): f64 {
    const nodes = new ValueArray<Node>(8);
    nodes.push({ op: 0, val: 3.0, left: -1, right: -1 });
    nodes.push({ op: 0, val: 4.0, left: -1, right: -1 });
    nodes.push({ op: 1, val: 0.0, left: 0, right: 1 });   // 3 + 4 = 7
    nodes.push({ op: 0, val: 6.0, left: -1, right: -1 });
    nodes.push({ op: 2, val: 0.0, left: 2, right: 3 });   // 7 * 6 = 42
    const c: Shape = { kind: 0, r: 2.0 };                 // 12
    const r: Shape = { kind: 1, w: 5.0, h: 4.0 };         // 20
    return evalPool(nodes, 4) + area(c) + area(r);        // 74
}
"#;
    assert_three_way_parity("union_tree", src, "OK 74");
}

#[test]
fn parity_disjoint_buffers_restrict_saxpy_and_entry_exclusivity() {
    let src = r#"
// @ibx:require(no-alloc, bounds-eliminated, disjoint-buffers)
export function saxpy(a: f64, x: Float64Array, y: Float64Array, out: Float64Array): void {
    for (let i = 0; i < out.length; i++) {
        out[i] = a * x[i] + y[i];
    }
}

// In-place mutation takes a single mutable buffer parameter (LLP 0017.001 §2.2).
// @ibx:require(no-alloc, bounds-eliminated, disjoint-buffers)
export function addInPlace(out: Float64Array, y: Float64Array): void {
    for (let i = 0; i < out.length; i++) {
        out[i] = out[i] + y[i];
    }
}

function benchMain(): f64 {
    const n: i32 = 128;
    const x = new Float64Array(n);
    const y = new Float64Array(n);
    const out = new Float64Array(n);
    for (let i = 0; i < n; i++) {
        x[i] = f64(i);
        y[i] = f64(i * 2);
    }
    saxpy(2.5, x, y, out);
    addInPlace(out, y);
    let sum: f64 = 0.0;
    for (let i = 0; i < n; i++) {
        sum += out[i];
    }
    return sum;
}
"#;
    let checked = check_and_certify("saxpy.ibx.ts", src, false).expect("certified");
    assert_eq!(checked.report.functions[0].entry_exclusivity_checks, 2); // (out, x), (out, y)
    assert_eq!(checked.report.functions[0].loops[0].alias_guard_count, 0); // single restrict loop, no duplicate fallback!
    let c_src = emit_c(&checked.module, &CEmitOptions::default());
    assert!(c_src.contains("restrict"), "expected `restrict` fast path in C11");
    assert!(c_src.contains("aliased mutable buffer"), "expected entry exclusivity guard in C11");

    let mut expected = 0.0f64;
    for i in 0..128 {
        let xi = i as f64;
        let yi = (i * 2) as f64;
        let o1 = 2.5 * xi + yi;
        let o2 = o1 + yi;
        expected += o2;
    }
    assert_three_way_parity("saxpy", src, &format!("OK {expected}"));
}

#[test]
fn zero_copy_ibsl_v1_typed_slab_rust_to_native_and_js() {
    // 1. Build a real IBSL v1 TypedSlab using `ibex-seam` in Rust!
    let schema = TypedSlabSchema::new(
        0xCAFE_BABE,
        vec![
            ("ts".into(), SlabFieldKind::F64, false),
            ("flags".into(), SlabFieldKind::U32, false),
            ("active".into(), SlabFieldKind::Bool, false),
        ],
    )
    .expect("schema");
    assert_eq!(schema.row_stride, 16); // f64 (0..8) + u32 (8..12) + bool (12..16)

    let mut builder = TypedSlabBuilder::new(
        &schema,
        7,
        100,
        StringOffsetMode::Utf8Bytes,
        DEFAULT_DECODE_BUDGET_BYTES,
    );
    let mut expected_sum = 0.0f64;
    for i in 0u32..100 {
        let ts = 1000.0 + (i as f64) * 1.5;
        let flags = i & 3;
        let active = (i & 1) == 0;
        let rev = 10 + i;
        builder.begin_row(i as u64, rev as u64, 0).expect("begin_row");
        builder.set_f64(0, ts).expect("set_f64");
        builder.set_u32(1, flags).expect("set_u32");
        builder.set_bool(2, active).expect("set_bool");
        builder.finish_row().expect("finish_row");
        if active && (flags & 1) == 0 {
            expected_sum += ts + (rev as f64);
        }
    }
    let slab = builder.finish().expect("finish slab");
    let raw_bytes = slab.as_bytes();

    // 2. Ibex TS kernel scanning the exact IBSL v1 slab zero-copy!
    let src = r#"
type MsgRow = Value<{ readonly ts: f64; readonly flags: u32; readonly active: boolean }>;

// @ibx:require(no-alloc, bounds-eliminated, no-indirect-call)
export function scanSlab(slab: SlabView<MsgRow>): f64 {
    let acc: f64 = 0.0;
    for (let i = 0; i < slab.length; i++) {
        if (slab.at(i).active && (slab.at(i).flags & 1) === 0) {
            acc += slab.at(i).ts + f64(slab.rowRev(i));
        }
    }
    return acc;
}
"#;
    let checked = check_and_certify("slab.ibx.ts", src, false).expect("certified");
    assert_eq!(checked.report.functions[0].tier, "T0");
    assert!(checked.report.functions[0].bounds_eliminated);

    // 3. Test native C11 directly over Rust's IBSL bytes (compiled with -Wall -Wextra -Werror + UBSan!).
    let mut c_src = emit_c(
        &checked.module,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: String::new(),
            fast_build: false,
            ubsan: true,
            ..Default::default()
        },
    );
    let bytes_csv: String = raw_bytes
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(",");
    c_src.push_str(&format!(
        "\n#include <stdio.h>\nint main(void) {{\n    static const uint8_t RAW[] = {{ {bytes_csv} }};\n    double out = 0.0; const char *msg = NULL;\n    uint32_t st = ibx_scanSlab(RAW, (uint32_t)sizeof(RAW), &out, &msg);\n    if (st != IBX_OK) {{ fprintf(stderr, \"trap: %s\\n\", msg ? msg : \"err\"); return 1; }}\n    printf(\"OK %.17g\\n\", out);\n    return 0;\n}}\n"
    ));
    let bin = unique_tmp("slab_native");
    compile_c_to_binary(
        &c_src,
        &bin,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: String::new(),
            fast_build: false,
            ubsan: true,
            ..Default::default()
        },
    )
    .expect("compile slab native");
    let nat = Command::new(&bin).output().expect("run slab native");
    let _ = std::fs::remove_file(&bin);
    assert!(nat.status.success(), "stderr={}", String::from_utf8_lossy(&nat.stderr));
    assert_eq!(
        String::from_utf8_lossy(&nat.stdout).trim(),
        format!("OK {expected_sum}")
    );

    // 4. Test plain JS over the EXACT SAME IBSL v1 byte array in Node!
    let mut js_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            ..Default::default()
        },
    );
    js_src.push_str(&format!(
        "\nconst RAW = new Uint8Array([{bytes_csv}]);\n"
    ));
    // Open via openSlab helper from a small wrapper kernel so we test full JS path too.
    let js_full = r#"
type MsgRow = Value<{ readonly ts: f64; readonly flags: u32; readonly active: boolean }>;
export function scanBytes(buf: Uint8Array): f64 {
    const slab: SlabView<MsgRow> = openSlab<MsgRow>(buf);
    let acc: f64 = 0.0;
    for (let i = 0; i < slab.length; i++) {
        if (slab.at(i).active && (slab.at(i).flags & 1) === 0) {
            acc += slab.at(i).ts + f64(slab.rowRev(i));
        }
    }
    return acc;
}
"#;
    let checked_js = check_and_certify("slab_js.ibx.ts", js_full, false).expect("check js");
    let mut emitted_js = emit_js(
        &checked_js.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            ..Default::default()
        },
    );
    emitted_js.push_str(&format!(
        "\nconst RAW = new Uint8Array([{bytes_csv}]);\nconsole.log(\"OK \" + scanBytes(RAW));\n"
    ));
    let js_path = unique_tmp("slab_js.mjs");
    std::fs::write(&js_path, &emitted_js).expect("write slab js");
    let node = Command::new("node").arg(&js_path).output().expect("run node");
    let _ = std::fs::remove_file(&js_path);
    assert!(node.status.success(), "stderr={}", String::from_utf8_lossy(&node.stderr));
    assert_eq!(
        String::from_utf8_lossy(&node.stdout).trim(),
        format!("OK {expected_sum}")
    );

    // 5. Verify C/Rust FFI header emits valid C11 syntax.
    let h = emit_h(&checked.module, "ibx_");
    assert!(
        h.contains("uint32_t ibx_scanSlab(const uint8_t * IBX_NULLABLE p_0_ptr, uint32_t p_0_len, double * IBX_NONNULL out_result, const char * IBX_NULLABLE * IBX_NULLABLE out_trap_msg);"),
        "unexpected header:\n{h}"
    );
}

#[test]
fn diagnostics_all_at_once_and_rejections() {
    let bad = r#"
// @ibx:allow IBX1001
type BadRec = Value<{ readonly x: f64; readonly next: BadRec }>;
type Pt = Value<{ readonly x: f64; readonly y: f64 }>;

function badFn(a: any, b: i32): i32 {
    const c = b / 2;
    const p1: Pt = { x: 1.0, y: 2.0 };
    const p2: Pt = { x: 1.0, y: 2.0 };
    if (p1 === p2) {
        return c as i32;
    }
    return b;
}
"#;
    let err = check_source("bad.ibx.ts", bad).expect_err("must reject invalid ibx.ts");
    let codes: Vec<&str> = err.iter().map(|d| d.code).collect();
    assert!(codes.contains(&"IBX1013"), "missing IBX1013 (@ibx:allow): {codes:?}");
    assert!(codes.contains(&"IBX1006"), "missing IBX1006 (recursive Value): {codes:?}");
    assert!(codes.contains(&"IBX1001"), "missing IBX1001 (any): {codes:?}");
    assert!(codes.contains(&"IBX1012"), "missing IBX1012 (bare i32 /): {codes:?}");
    assert!(codes.contains(&"IBX1007"), "missing IBX1007 (=== on Value): {codes:?}");
    assert!(codes.contains(&"IBX1004"), "missing IBX1004 (as cast): {codes:?}");
}

#[test]
fn certify_rejects_unmet_no_alloc_and_bounds_requirements() {
    let src = r#"
// @ibx:require(no-alloc)
export function allocates(n: i32): f64 {
    const a = new Float64Array(n);
    return a[0];
}

// @ibx:require(bounds-eliminated)
export function dynamicIdx(a: Float64Array, k: i32): f64 {
    let s: f64 = 0.0;
    for (let i = 0; i < a.length; i++) {
        s += a[i + k];
    }
    return s;
}
"#;
    let err = check_and_certify("fail_cert.ibx.ts", src, false).expect_err("must fail cert");
    let codes: Vec<&str> = err.iter().map(|d| d.code).collect();
    assert!(codes.contains(&"IBX2001"), "expected IBX2001 (no-alloc): {codes:?}");
    assert!(codes.contains(&"IBX2002"), "expected IBX2002 (bounds-eliminated): {codes:?}");
}

#[test]
fn ergonomics_direct_union_value_array_cast_expr_and_combined_diags() {
    // 1. Direct ValueArray<ExprNode> (discriminated union) + `u32(10 + imod(i, 7) * 5)`
    let src = r#"
type Lit = Value<{ readonly kind: 0; readonly val: f64 }>;
type Add = Value<{ readonly kind: 1; readonly left: i32; readonly right: i32 }>;
type ExprNode = Lit | Add;

// @ibx:require(no-alloc, no-indirect-call)
function evalNode(pool: ValueArray<ExprNode>, idx: i32): f64 {
    const n: ExprNode = pool[idx];
    switch (n.kind) {
        case 0: return n.val;
        case 1: return evalNode(pool, n.left) + evalNode(pool, n.right);
    }
}

function benchMain(): f64 {
    const pool = new ValueArray<ExprNode>(8);
    const q: u32 = u32(10 + imod(9, 7) * 5); // 10 + 2*5 = 20
    pool.push({ kind: 0, val: f64(q) });
    pool.push({ kind: 0, val: 22.5 });
    pool.push({ kind: 1, left: 0, right: 1 });
    return evalNode(pool, 2);
}
"#;
    assert_three_way_parity("union_va", src, "OK 42.5");

    // 2. Combined type + certification diagnostics in a single pass when porting messy TS.
    let messy = r#"
// @ibx:require(no-alloc, bounds-eliminated)
export function portMe(a: Float64Array, scale: any): f64 {
    const tmp = new Float64Array(a.length);
    let i = 0;
    let s: f64 = 0.0;
    while (i < a.length) {
        tmp[i] = a[i + 1];
        s += tmp[i];
        i++;
    }
    return s;
}
"#;
    let err = check_and_certify("messy.ibx.ts", messy, false).expect_err("must fail");
    let codes: Vec<&str> = err.iter().map(|d| d.code).collect();
    assert!(codes.contains(&"IBX1001"), "missing IBX1001 (any): {codes:?}");
    assert!(codes.contains(&"IBX2001"), "missing IBX2001 (no-alloc) alongside type errors: {codes:?}");
    assert!(codes.contains(&"IBX2002"), "missing IBX2002 (bounds-eliminated) alongside type errors: {codes:?}");
}

#[test]
fn step0_pure_2a_export_rejections_decoupled_safety_and_alias_trap_parity() {
    // 1. Exported kernels must reject non-flat struct params (containing slices), ValueArray<T>, buffer returns, non-POD returns, and any transitive alloc!
    let bad_exports = r#"
type Pt = Value<{ readonly x: f64; readonly y: f64 }>;
type Named = Value<{ readonly label: StrSlice; readonly x: f64 }>;
export function badParam(p: Named, arr: ValueArray<Pt>): Named {
    return { label: bytes("x"), x: p.x };
}
export function badRet(n: i32): Float64Array {
    return new Float64Array(n);
}
function helperAlloc(n: i32): f64 {
    const a = new Float64Array(n);
    return a[0];
}
export function badTransitiveAlloc(n: i32): f64 {
    return helperAlloc(n);
}
"#;
    let err = check_and_certify("bad_exports.ibx.ts", bad_exports, false).expect_err("must reject");
    let codes: Vec<&str> = err.iter().map(|d| d.code).collect();
    assert!(
        codes.iter().filter(|&&c| c == "IBX1014").count() >= 4,
        "expected >=4 IBX1014 export ABI rejections: {codes:?}"
    );
    assert!(
        codes.iter().filter(|&&c| c == "IBX2001").count() >= 2,
        "expected >=2 IBX2001 mandatory export no-alloc rejections: {codes:?}"
    );

    // 2. Tier 1 relational DBM proves `lowerBound` binary search T0 with ZERO annotations,
    // while genuinely data-dependent indirect gather stays `export_safe=true`, `tier="T1"`!
    let bsearch = r#"
export function lowerBound(sorted: Int32Array, target: i32): i32 {
    let lo: i32 = 0;
    let hi: i32 = i32(sorted.length);
    while (lo < hi) {
        const mid: i32 = lo + ((hi - lo) >> 1);
        if (sorted[mid] < target) {
            lo = (mid + 1) | 0;
        } else {
            hi = mid;
        }
    }
    return lo;
}
export function indirectGather(vals: Int32Array, indices: Int32Array): i32 {
    let acc: i32 = 0;
    for (let i = 0; i < indices.length; i++) {
        acc = (acc + vals[indices[i]]) | 0;
    }
    return acc;
}
function benchMain(): i32 {
    const a = new Int32Array(8);
    for (let i = 0; i < 8; i++) a[i] = (i * 10) | 0;
    return lowerBound(a, 35);
}
"#;
    let checked = check_and_certify("bsearch.ibx.ts", bsearch, false).expect("safe export passes");
    assert!(checked.report.functions[0].export_safe);
    assert!(checked.report.functions[0].no_alloc);
    assert!(checked.report.functions[0].bounds_eliminated);
    assert_eq!(checked.report.functions[0].tier, "T0");
    assert!(checked.report.functions[1].export_safe);
    assert!(checked.report.functions[1].no_alloc);
    assert!(!checked.report.functions[1].bounds_eliminated);
    assert_eq!(checked.report.functions[1].tier, "T1");
    assert_three_way_parity("bsearch", bsearch, "OK 4");

    // 3. Entry-checked `&mut` exclusivity traps identically on Native C11, Node plain JS, and ibex-vm .ibc!
    let aliased = r#"
export function saxpy(a: f64, x: Float64Array, y: Float64Array, out: Float64Array): void {
    for (let i = 0; i < out.length; i++) {
        out[i] = a * x[i] + y[i];
    }
}
function benchMain(): f64 {
    const a = new Float64Array(16);
    const b = new Float64Array(16);
    saxpy(2.0, a, b, a); // mutable `out` aliases read-only `x` -> MUST trap identically!
    return a[0];
}
"#;
    let ch_alias = check_and_certify("alias_trap.ibx.ts", aliased, false).expect("check alias");

    // Native C11 must trap with non-zero exit + "aliased mutable buffer"
    let c_src = emit_c(&ch_alias.module, &CEmitOptions { ubsan: true, ..Default::default() });
    let bin = unique_tmp("alias_trap_bin");
    compile_c_to_binary(&c_src, &bin, &CEmitOptions { ubsan: true, ..Default::default() })
        .expect("compile alias_trap");
    let nat = Command::new(&bin).output().expect("run alias_trap");
    let _ = std::fs::remove_file(&bin);
    assert!(!nat.status.success(), "native must trap on aliased mutable buffer");
    assert!(
        String::from_utf8_lossy(&nat.stderr).contains("aliased mutable buffer"),
        "unexpected native stderr: {}",
        String::from_utf8_lossy(&nat.stderr)
    );

    // Node plain JS must throw RangeError("ibex-ts trap: aliased mutable buffer")
    let js_src = emit_js(&ch_alias.module, &JsEmitOptions { esm_exports: false, emit_runner: true, ..Default::default() });
    let js_path = unique_tmp("alias_trap.mjs");
    std::fs::write(&js_path, &js_src).expect("write alias_trap.mjs");
    let node_out = Command::new("node").arg(&js_path).output().expect("run node alias_trap");
    let _ = std::fs::remove_file(&js_path);
    assert!(!node_out.status.success(), "node JS must throw on aliased mutable buffer");
    assert!(
        String::from_utf8_lossy(&node_out.stderr).contains("aliased mutable buffer"),
        "unexpected node stderr: {}",
        String::from_utf8_lossy(&node_out.stderr)
    );

    // ibex-vm .ibc must throw identically
    let ibc = compile_to_ibc(&ch_alias.module, false).expect("compile alias_trap ibc");
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    vm.run_module(ibc).expect("load alias_trap module");
    let entry = vm.get_global("benchMain");
    let ibc_err = vm
        .call_value(entry, ibex_value::Value::UNDEFINED, &[])
        .expect_err("ibex-vm must throw on aliased mutable buffer");
    let err_str = vm.format_value(ibc_err);
    assert!(
        err_str.contains("aliased mutable buffer"),
        "unexpected ibex-vm error: {err_str}"
    );
}
