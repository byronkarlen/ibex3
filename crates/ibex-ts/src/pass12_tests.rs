//! Pass 12 soundness & isolation regression tests for Ibex TS (Bugs B1–B10).

use crate::verify_farkas::LinForm;
use crate::{
    CEmitOptions, JsEmitOptions, WasmEmitOptions, WasmTranscendentals, check_and_certify,
    check_and_certify_path, check_source, emit_c, emit_js, emit_wasm_c, emit_wasm_mjs,
};
use std::collections::BTreeMap;

#[test]
fn b1_linform_checked_overflow_fails_closed() {
    let mut coeffs = BTreeMap::new();
    coeffs.insert(1usize, i128::MAX);
    let lf = LinForm {
        coeffs,
        constant: i128::MAX,
    };
    assert!(lf.checked_scale(2).is_none());
    assert!(lf.checked_add(&lf, 1).is_none());
    let min_lf = LinForm {
        coeffs: BTreeMap::from([(1usize, i128::MIN)]),
        constant: i128::MIN,
    };
    assert!(min_lf.checked_scale(-1).is_none());
}

#[test]
fn b2_verify_forall_wrapping_negation_does_not_prove_oob() {
    // Negating u32(1) wraps to 0xFFFFFFFF in u32; verify_forall must NOT treat `-u32(1)` as -1
    // and contradict `idx[i] >= 0` (which would create DBM BOTTOM and unsafely mark OOB unchecked).
    let src = r#"
export function bad(idx: Uint32Array, data: Float64Array, n: i32): f64 {
    requires(n >= 0 && n <= idx.length);
    requires(forall(0, n, (i) => idx[i] >= u32(0) && idx[i] < u32(data.length)));
    requires(forall(0, n, (i) => idx[i] <= -u32(1)));
    let s: f64 = 0.0;
    for (let i: i32 = 0; i < n; i++) {
        s = s + data[idx[i] + 100];
    }
    return s;
}
"#;
    let cm = check_and_certify("b2.ibx.ts", src, false).expect("check b2");
    // `data[idx[i] + 100]` MUST stay bounds-checked (not discharged by an inconsistent DBM).
    let c = emit_c(&cm.module, &CEmitOptions::default());
    assert!(
        c.contains("IBX_TRAP_BOUNDS"),
        "expected bounds trap check for OOB access, got:\n{c}"
    );
}

#[test]
fn b3_stack_promote_blocks_escape_via_view_returning_callee_or_value_array() {
    let src = r#"
type Tok = Value<{ readonly text: StrSlice }>;

function makeTok(buf: Uint8Array): Tok {
    return { text: strSlice(buf, 0, 4) };
}

function pushTok(buf: Uint8Array, out: ValueArray<Tok>): void {
    out.push({ text: strSlice(buf, 0, 4) });
}

function retViaHelper(): i32 {
    const tmp = new Uint8Array(32);
    tmp[0] = 65;
    const t: Tok = makeTok(tmp);
    return t.text.length;
}

function pushViaHelper(out: ValueArray<Tok>): i32 {
    const tmp = new Uint8Array(32);
    tmp[0] = 66;
    pushTok(tmp, out);
    return out.length;
}

export function entry(x: i32): i32 {
    const out = new ValueArray<Tok>(4);
    return x + retViaHelper() + pushViaHelper(out);
}
"#;
    // Notice `entry` uses `new ValueArray<Tok>` so check with non-exported root or inspect module directly.
    let err_or_ok = crate::check_and_certify_with_report("b3.ibx.ts", src, false);
    // Exported `entry` fails mandatory no-alloc (IBX2001) because neither `retViaHelper`'s nor `pushViaHelper`'s
    // `new Uint8Array(32)` was stack-promoted. Also verify via `check_source` + `promote_stack_arrays_and_check_budgets`.
    assert!(err_or_ok.is_err());
    let mut module = check_source("b3.ibx.ts", src).expect("check_source b3");
    let mut diags = crate::diag::DiagBag::new("b3.ibx.ts", src);
    crate::stack_promote::promote_stack_arrays_and_check_budgets(&mut module, &mut diags);
    for f in &module.functions {
        if f.name == "retViaHelper" || f.name == "pushViaHelper" {
            let mut found = false;
            for stmt in &f.body {
                if let crate::ir::Stmt::Let { init, .. } = stmt
                    && let crate::ir::ExprKind::NewTypedArray { stack_promoted, .. } = init.kind
                {
                    found = true;
                    assert!(
                        !stack_promoted,
                        "buffer in `{}` must NOT be stack-promoted when passed to view-escaping callee",
                        f.name
                    );
                }
            }
            assert!(found, "expected NewTypedArray in {}", f.name);
        }
    }
}

#[test]
fn b4_b9_exhaustive_walkers_detect_checked_index_and_buf_format_in_new_exprs() {
    // Checked index nested inside Wrap64Bin & FixedArrayLit must prevent bogus `bounds-eliminated`
    // and `module_uses_buf_format` must emit writeI32Dec runtime helpers when nested inside Wrap64Bin.
    let src = r#"
export function fmtInWrap64(out: Uint8Array, v: i32): u64 {
    return u64AddWrap(u64(writeI32Dec(out, 0, v)), u64(1n));
}

export function checkedInFixedArray(xs: Float64Array, k: i32): f64 {
    certify("bounds-eliminated");
    let acc: f64 = 0.0;
    for (let i: i32 = 0; i < xs.length; i++) {
        const pair: FixedArray<f64, 2> = fixedArrayOf(xs[i], xs[k]);
        acc = acc + pair[0] + pair[1];
    }
    return acc;
}
"#;
    let err = check_and_certify("b4.ibx.ts", src, true)
        .expect_err("unchecked xs[k] inside FixedArrayLit must fail bounds-eliminated");
    assert!(
        err.iter().any(|d| d.code.starts_with("IBX2")),
        "expected certification failure, got {err:?}"
    );

    let fmt_only = r#"
export function fmtInWrap64(out: Uint8Array, v: i32): u64 {
    return u64AddWrap(u64(writeI32Dec(out, 0, v)), u64(1n));
}
"#;
    let cm = check_and_certify("b9.ibx.ts", fmt_only, false).expect("check b9");
    let c = emit_c(&cm.module, &CEmitOptions::default());
    assert!(
        c.contains("ibx_write_i32_dec"),
        "expected ibx_write_i32_dec helper emitted when nested inside Wrap64Bin"
    );
}

#[test]
fn b6_i64_u64_inc_dec_and_index_int_rejection() {
    let ok_src = r#"
export function step64(a: i64, b: u64): i64 {
    let x: i64 = a;
    let y: u64 = b;
    x++;
    y++;
    x--;
    return i64AddWrap(x, i64(y));
}
"#;
    let cm = check_and_certify("b6_ok.ibx.ts", ok_src, false).expect("i64/u64 ++/-- must typecheck");
    let c = emit_c(&cm.module, &CEmitOptions::default());
    assert!(
        c.contains("ibx_checked_i64_add(l_2, INT64_C(1)")
            && c.contains("ibx_checked_u64_add(l_3, UINT64_C(1)"),
        "i64/u64 ++/-- must emit INT64_C(1)/UINT64_C(1) in C:\n{c}"
    );
    let js = emit_js(&cm.module, &JsEmitOptions::default());
    assert!(js.contains("1n"), "i64/u64 ++/-- must emit BigInt 1n in JS:\n{js}");

    // i64/u64 must be rejected for slice/subarray/subview/ValueArray cap arguments.
    let bad_cases = [
        "export function f(a: Uint8Array, k: i64): i32 { return a.subarray(k).length; }",
        "export function f(a: BytesView, k: u64): i32 { return strSlice(a, k, 1).length; }",
        "export function f(a: Uint8Array, k: i64): i32 { return subview(a, k, 1).length; }",
        "type P = Value<{ x: i32 }>; export function f(k: i64): i32 { const v = new ValueArray<P>(k); return v.length; }",
    ];
    for bad in bad_cases {
        assert!(
            check_source("b6_bad.ibx.ts", bad).is_err(),
            "expected i64/u64 index/cap to be rejected: {bad}"
        );
    }
}

#[test]
fn b7_b10_esm_isolation_no_comment_spoof_duplicate_imports_and_internal_struct_collision() {
    // 1. Spoofing /*ibx-linked*/\n in single-file check_source must NOT bypass reserved ibxm_ guard.
    let spoof = "export function ibxm_evil(x: i32): i32 { return x; }\n/*ibx-linked*/\n";
    let err = check_source("spoof.ibx.ts", spoof).expect_err("spoofed /*ibx-linked*/ must fail");
    assert!(
        err.iter().any(|d| d.code == "IBX1025"),
        "expected IBX1025 for spoofed ibxm_ identifier, got {err:?}"
    );

    // 2. Duplicate local import binding & import/local collision must be rejected by module_link.
    let tmp = std::env::temp_dir().join(format!("ibx_p12_esm_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).unwrap();
    std::fs::write(
        tmp.join("a.ibx.ts"),
        "export function helper(x: i32): i32 { return x + 1; }\nexport type Pair = Value<{ readonly x: i32 }>;\n",
    )
    .unwrap();
    std::fs::write(
        tmp.join("b.ibx.ts"),
        "export function helper(x: i32): i32 { return x + 2; }\n",
    )
    .unwrap();
    let dup_entry = tmp.join("dup.ibx.ts");
    std::fs::write(
        &dup_entry,
        r#"
import { helper } from "./a.ibx.ts";
import { helper } from "./b.ibx.ts";
export function run(x: i32): i32 { return helper(x); }
"#,
    )
    .unwrap();
    assert!(
        check_and_certify_path(&dup_entry, false).is_err(),
        "duplicate local import binding must fail"
    );

    let collide_entry = tmp.join("collide.ibx.ts");
    std::fs::write(
        &collide_entry,
        r#"
import { helper } from "./a.ibx.ts";
function helper(x: i32): i32 { return x; }
export function run(x: i32): i32 { return helper(x); }
"#,
    )
    .unwrap();
    assert!(
        check_and_certify_path(&collide_entry, false).is_err(),
        "import colliding with local top-level decl must fail"
    );

    // 3. Bug B10: exported imported struct `Pair` colliding with entry internal-only struct `Pair` (with f32x4).
    let b10_entry = tmp.join("b10.ibx.ts");
    std::fs::write(
        &b10_entry,
        r#"
import type { Pair } from "./a.ibx.ts";
type Pair = Value<{ readonly v: f32x4 }>;
export function run(p: Pair): i32 { return 0; }
"#,
    )
    .unwrap();
    assert!(
        check_and_certify_path(&b10_entry, false).is_err(),
        "collision with entry internal-only struct must fail"
    );

    // 4. Bug B10 via alias: `import type { Pair as APair }` crossing boundary while entry has internal-only `type Pair`.
    let b10_alias = tmp.join("b10_alias.ibx.ts");
    std::fs::write(
        &b10_alias,
        r#"
import type { Pair as APair } from "./a.ibx.ts";
type Pair = Value<{ readonly v: f32x4 }>;
function useInternal(x: f32x4): f32x4 { const p: Pair = { v: x }; return p.v; }
export function run(p: APair): i32 {
    const _v = useInternal(f32x4Splat(1.0));
    return p.x + i32(f32x4Lane0(_v));
}
"#,
    )
    .unwrap();
    let b10_err = check_and_certify_path(&b10_alias, false)
        .expect_err("exported imported struct Pair must collide with internal-only entry struct Pair");
    assert!(
        b10_err.iter().any(|d| d.code == "IBX1026"),
        "expected IBX1026 on C11 IbxPair collision, got {b10_err:?}"
    );
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn b8_wasm_arena_bounds_and_js_memory_grow_rematerialize() {
    let src = r#"
export function incBytes(buf: Uint8Array): i32 {
    let s: i32 = 0;
    for (let i: i32 = 0; i < buf.length; i++) {
        buf[i] = (buf[i] + 1) & 255;
        s = (s + buf[i]) | 0;
    }
    return s;
}
"#;
    let cm = check_and_certify("b8.ibx.ts", src, false).expect("check b8");
    let wc = emit_wasm_c(&cm.module, &WasmEmitOptions::default());
    assert!(wc.contains("ibx_wasm_inited"), "missing explicit wasm init flag");
    assert!(
        wc.contains("end_off >= UINT64_C(0x100000000)"),
        "wasm ensure_end must reject >= 4 GiB to avoid cursor wrap"
    );
    assert!(
        wc.contains("pages > 65535u"),
        "wasm set_max_pages must cap at 65535 pages"
    );

    let wjs = emit_wasm_mjs(&cm.module, "ibx", WasmTranscendentals::default());
    assert!(
        wjs.contains("const inMem0 = b0.buffer === memory.buffer"),
        "wasm JS glue must detect views backed by wasm memory.buffer:\n{wjs}"
    );
    assert!(
        wjs.contains("inMem0 ? new Uint8Array(memory.buffer, off0, blen0) : b0"),
        "wasm JS glue must re-materialize memory.buffer views after scratchAlloc / call:\n{wjs}"
    );
}
