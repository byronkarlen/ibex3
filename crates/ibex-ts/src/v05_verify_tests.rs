//! End-to-end verification tests for `LLP 0017.005` Milestones 1–3:
//! - Milestone 1: Soundness & parity gaps `G1`–`G6`, `G8`, `G9`, strict ISO C11 `-pedantic-errors -Wconversion`,
//!   unaligned `SlabView`, canonical NaN `BytesView`, zero-alloc C11, `.rodata` `ConstTable`, erased-TS 4th arm.
//! - Milestone 2: Pure-Rust Tier 1 DBM relational verifier + independent loop witness checker across
//!   all 4 research-slice kernels (`search_rank.ibx.ts` zero-annotation T0, binary frame parser,
//!   checked `i53` ledger + `SwitchUnion`, 1D stencil + `while` binary search with `decreases`).
//! - Milestone 3: Executable TS spec intrinsics (`requires`/`ensures`/`invariant`/`decreases`/`assert`/`old`/`result`/`forall`/`exists`),
//!   `<5 ms` vacuity check (`IBX3003`), 50 ms falsifier + runnable `*.cex.test.ts` (`IBX3001` vs `IBX3002`),
//!   and `.cert.json` v2 obligation/witness/TCB ledger.

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::{
    CEmitOptions, ContractMode, FalsifyOptions, FindingKind, JsEmitOptions, ObligationStatus,
    apply_diagnostic_fixes, check_and_certify, compile_c_to_binary, emit_bundle, emit_c, emit_js,
    falsify_module,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn tmp_file(stem: &str, ext: &str) -> PathBuf {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("ibx_v05_{stem}_{}_{id}.{ext}", std::process::id()))
}

fn compile_strict_c11_obj(c_src: &str, stem: &str) -> PathBuf {
    let c_path = tmp_file(stem, "c");
    let o_path = tmp_file(stem, "o");
    std::fs::write(&c_path, c_src).expect("write c");
    let out = Command::new("clang")
        .args([
            "-std=c11",
            "-pedantic-errors",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wconversion",
            "-O3",
            "-ffp-contract=off",
            "-fno-fast-math",
            "-c",
        ])
        .arg(&c_path)
        .arg("-o")
        .arg(&o_path)
        .output()
        .expect("run clang");
    let _ = std::fs::remove_file(&c_path);
    assert!(
        out.status.success(),
        "strict C11 -pedantic-errors -Wconversion failed for {stem}:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    o_path
}

fn run_native_and_node(stem: &str, src: &str, contracts: ContractMode) -> (String, String) {
    let checked = check_and_certify(&format!("{stem}.ibx.ts"), src, false)
        .unwrap_or_else(|d| panic!("{stem} check failed:\n{}", crate::format_diagnostics_human(&d)));
    let c_opts = CEmitOptions {
        emit_main: true,
        ubsan: true,
        contracts,
        ..Default::default()
    };
    let c_src = emit_c(&checked.module, &c_opts);
    let bin = tmp_file(stem, "bin");
    compile_c_to_binary(&c_src, &bin, &c_opts)
        .unwrap_or_else(|e| panic!("{stem} clang failed:\n{e}\n--- C ---\n{c_src}"));
    let nat = Command::new(&bin).output().expect("run native");
    let _ = std::fs::remove_file(&bin);
    assert!(
        nat.status.success(),
        "{stem} native failed: {}",
        String::from_utf8_lossy(&nat.stderr)
    );
    let nat_out = String::from_utf8_lossy(&nat.stdout).trim().to_owned();

    let js_src = emit_js(
        &checked.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: true,
            contracts,
            force_checked_bounds: false,
        },
    );
    let js_path = tmp_file(stem, "mjs");
    std::fs::write(&js_path, &js_src).expect("write js");
    let node = Command::new("node").arg(&js_path).output().expect("run node");
    let _ = std::fs::remove_file(&js_path);
    assert!(
        node.status.success(),
        "{stem} node failed: {}",
        String::from_utf8_lossy(&node.stderr)
    );
    let js_out = String::from_utf8_lossy(&node.stdout).trim().to_owned();
    (nat_out, js_out)
}

/// Build a tiny valid IBSL v1 catalog slab in Rust for end-to-end unaligned & search_rank parity tests.
fn make_catalog_slab(rows: &[(&str, u32, u32, u32, bool)]) -> Vec<u8> {
    let row_count = rows.len();
    // CatalogRow: title(StrSlice:8), priceCents(u32:4), category(u32:4), popularity(u32:4), inStock(bool:4) -> stride 24
    let stride = 24usize;
    let dir_off = 64usize;
    let dir_bytes = row_count * 24;
    let rows_off = (dir_off + dir_bytes + 7) & !7;
    let rows_bytes = row_count * stride;
    let pool_off = (rows_off + rows_bytes + 7) & !7;

    let mut pool = Vec::new();
    let mut str_spans = Vec::with_capacity(row_count);
    for &(title, ..) in rows {
        let off = pool.len() as u32;
        pool.extend_from_slice(title.as_bytes());
        str_spans.push((off, title.len() as u32));
    }
    let pool_len = pool.len();
    let total_bytes = (pool_off + pool_len + 7) & !7;
    let mut buf = vec![0u8; total_bytes];
    buf[0..4].copy_from_slice(b"IBSL");
    buf[4..8].copy_from_slice(&1u32.to_le_bytes());
    buf[24..28].copy_from_slice(&(row_count as u32).to_le_bytes());
    buf[28..32].copy_from_slice(&(stride as u32).to_le_bytes());
    buf[32..36].copy_from_slice(&1u32.to_le_bytes()); // ASCII_ONLY
    buf[36..40].copy_from_slice(&(dir_off as u32).to_le_bytes());
    buf[40..44].copy_from_slice(&(rows_off as u32).to_le_bytes());
    buf[44..48].copy_from_slice(&(pool_off as u32).to_le_bytes());
    buf[48..52].copy_from_slice(&(pool_len as u32).to_le_bytes());
    buf[56..64].copy_from_slice(&(total_bytes as u64).to_le_bytes());

    for (i, &(_, price, cat, pop, in_stock)) in rows.iter().enumerate() {
        let d = dir_off + i * 24;
        buf[d + 8..d + 12].copy_from_slice(&((i as u32) + 1).to_le_bytes());
        let r = rows_off + i * stride;
        let (so, sl) = str_spans[i];
        buf[r..r + 4].copy_from_slice(&so.to_le_bytes());
        buf[r + 4..r + 8].copy_from_slice(&sl.to_le_bytes());
        buf[r + 8..r + 12].copy_from_slice(&price.to_le_bytes());
        buf[r + 12..r + 16].copy_from_slice(&cat.to_le_bytes());
        buf[r + 16..r + 20].copy_from_slice(&pop.to_le_bytes());
        buf[r + 20..r + 24].copy_from_slice(&(u32::from(in_stock)).to_le_bytes());
    }
    buf[pool_off..pool_off + pool_len].copy_from_slice(&pool);
    buf
}

#[test]
fn m1_soundness_and_parity_gaps_g1_to_g9() {
    // 1. G1 + G2: Inclusive loop up to INT32_MAX, wrapping i32 edge ops, canonical NaN BytesView, f64TotalCmp
    let arith_src = r#"
// @ibx:require(no-alloc, no-mutable-global, bit-exact, pure)
export function arithAndNanEdge(): i32 {
    let sum: i32 = 0;
    for (let i: i32 = 2147483645; i <= 2147483647; i++) {
        sum = (sum + 1) | 0;
    }
    const min32: i32 = -2147483647 - 1;
    const negMin: i32 = (-min32) | 0;
    const shrMin: i32 = min32 >> 1;
    const cmpZero: i32 = f64TotalCmp(-0.0, 0.0);
    const cmpNan: i32 = f64TotalCmp(0.0 / 0.0, 1.0);
    const cmpNanEq: i32 = f64TotalCmp(0.0 / 0.0, -(0.0 / 0.0));
    return (sum + (negMin === min32 ? 10 : 0) + (shrMin === -1073741824 ? 100 : 0)
        + (cmpZero === -1 ? 1000 : 0) + (cmpNan === 1 ? 10000 : 0) + (cmpNanEq === 0 ? 100000 : 0)) | 0;
}
function benchMain(): i32 {
    return arithAndNanEdge();
}
"#;
    let (nat, js) = run_native_and_node("m1_arith_edge", arith_src, ContractMode::Erase);
    assert_eq!(nat, "OK 111113");
    assert_eq!(nat, js);

    // 2. G3a: Canonical NaN bit-pattern parity in writeF32LE / writeF64LE across C11 and JS
    let nan_src = r#"
export function writeCanonicalNans(buf: Uint8Array): u32 {
    const negNan: f64 = -(0.0 / 0.0);
    writeF32LE(buf, 0, negNan);
    writeF64LE(buf, 4, negNan);
    let h: u32 = u32(0);
    for (let i = 0; i < 12; i++) {
        h = ((h * u32(31)) + u32(buf[i])) >>> 0;
    }
    return h;
}
function benchMain(): u32 {
    const b = new Uint8Array(12);
    return writeCanonicalNans(b);
}
"#;
    let (nat_nan, js_nan) = run_native_and_node("m1_canon_nan", nan_src, ContractMode::Erase);
    assert_eq!(nat_nan, js_nan, "canonical NaN bytes must match C11 == JS");

    // 3. G3b: Unaligned SlabView (Uint8Array.subarray(1..7)) parity between C11 and JS
    let slab_bytes = make_catalog_slab(&[
        ("Alpha Shoe", 4500, 1, 80, true),
        ("Beta Boot", 9900, 2, 50, true),
    ]);
    let slab_src = r#"
type CatalogRow = Value<{
    readonly title: StrSlice;
    readonly priceCents: u32;
    readonly category: u32;
    readonly popularity: u32;
    readonly inStock: boolean;
}>;
export function sumPrices(raw: Uint8Array): u32 {
    const s = openSlab<CatalogRow>(raw);
    let acc: u32 = u32(0);
    for (let i = 0; i < s.length; i++) {
        if (s.at(i).inStock) acc = (acc + s.at(i).priceCents) >>> 0;
    }
    return acc;
}
"#;
    let ch_slab = check_and_certify("unaligned_slab.ibx.ts", slab_src, false).expect("check slab");
    let mut js_unaligned = emit_js(
        &ch_slab.module,
        &JsEmitOptions {
            esm_exports: false,
            emit_runner: false,
            contracts: ContractMode::Erase,
            force_checked_bounds: false,
        },
    );
    let csv: String = slab_bytes
        .iter()
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(",");
    js_unaligned.push_str(&format!(
        "\nconst src = new Uint8Array([{csv}]);\nfor (let pad = 1; pad <= 7; pad++) {{\n  const big = new Uint8Array(src.length + pad);\n  big.set(src, pad);\n  const sub = big.subarray(pad);\n  if (sumPrices(sub) !== 14400) throw new Error('unaligned slab failed at pad=' + pad);\n}}\nconsole.log('UNALIGNED_OK');\n"
    ));
    let js_u_path = tmp_file("unaligned_slab", "mjs");
    std::fs::write(&js_u_path, &js_unaligned).expect("write unaligned js");
    let u_out = Command::new("node").arg(&js_u_path).output().expect("run unaligned node");
    let _ = std::fs::remove_file(&js_u_path);
    assert!(
        u_out.status.success() && String::from_utf8_lossy(&u_out.stdout).trim() == "UNALIGNED_OK",
        "unaligned SlabView JS failed: {}",
        String::from_utf8_lossy(&u_out.stderr)
    );

    // 4. G4 + G5: Zero calloc/malloc/realloc/stdlib in no-alloc C11 + .rodata ConstTable (nm check)
    let rodata_src = r#"
const WEIGHTS = f64Table([1.5, 2.5, 3.5, 4.5]);
// @ibx:require(no-alloc, no-mutable-global, bounds-eliminated, bit-exact, pure)
export function dotWeights(xs: In<Float64Array>): f64 {
    let acc: f64 = 0.0;
    for (let i = 0; i < WEIGHTS.length; i++) {
        acc += xs[i] * WEIGHTS[i];
    }
    return acc;
}
"#;
    let ch_ro = check_and_certify("rodata.ibx.ts", rodata_src, false).expect("check rodata");
    let c_ro = emit_c(
        &ch_ro.module,
        &CEmitOptions {
            emit_main: false,
            ..Default::default()
        },
    );
    assert!(!c_ro.contains("calloc"), "no-alloc C11 must not mention calloc");
    assert!(!c_ro.contains("malloc"), "no-alloc C11 must not mention malloc");
    assert!(!c_ro.contains("realloc"), "no-alloc C11 must not mention realloc");
    assert!(!c_ro.contains("stdlib.h"), "no-alloc C11 must not include stdlib.h");
    assert!(c_ro.contains("static const double g_WEIGHTS_data[]"));
    let obj = compile_strict_c11_obj(&c_ro, "rodata_strict");
    let nm_out = Command::new("nm").arg(&obj).output().expect("run nm");
    let _ = std::fs::remove_file(&obj);
    let nm_s = String::from_utf8_lossy(&nm_out.stdout);
    for line in nm_s.lines() {
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() >= 2 {
            let sym_ty = parts[parts.len() - 2];
            assert!(
                !matches!(sym_ty, "d" | "D" | "b" | "B"),
                "ConstTable module must have zero writable data/bss symbols, found: {line}"
            );
        }
    }

    // 5. G5/G6/G8/G9 rejections: IBX1040 (readonly), IBX2010 (local/internal alias), IBX1041 (erased-ts-exact + --fix),
    // IBX2006 (bit-exact), IBX2007 (total), IBX2008 (pure), IBX2009 (no-mutable-global).
    let ro_err = check_and_certify(
        "ro_err.ibx.ts",
        "export function f(a: In<Int32Array>): void { a[0] = 1; }",
        false,
    )
    .unwrap_err();
    assert!(ro_err.iter().any(|d| d.code == "IBX1040"), "expected IBX1040: {ro_err:?}");

    let alias_err = check_and_certify(
        "local_alias.ibx.ts",
        r#"
function helper(a: Int32Array, b: Int32Array): void { a[0] = b[0]; }
export function entry(x: Int32Array): void {
    const y = x;
    y[0] = 1;
    helper(x, x);
}
"#,
        false,
    )
    .unwrap_err();
    assert!(
        alias_err.iter().filter(|d| d.code == "IBX2010").count() >= 2,
        "expected >=2 IBX2010 (local alias write + aliased internal call): {alias_err:?}"
    );

    let erased_bad = r#"
// @ibx:require(erased-ts-exact)
export function mulWrap(a: i32, b: i32): i32 {
    return a * b;
}
"#;
    let erased_err = check_and_certify("erased_bad.ibx.ts", erased_bad, false).unwrap_err();
    assert!(erased_err.iter().any(|d| d.code == "IBX1041"));
    let (fixed, count) = apply_diagnostic_fixes(erased_bad, &erased_err);
    assert_eq!(count, 1);
    assert!(fixed.contains("Math.imul(a, b)"), "auto-fix failed: {fixed}");
    check_and_certify("erased_fixed.ibx.ts", &fixed, false).expect("fixed passes erased-ts-exact");

    // 6. G8: Erased-TS 4th differential arm (stock Node executing type-stripped `.ibx.ts`!)
    let erased_exact_src = r#"
// @ibx:require(no-alloc, no-mutable-global, bit-exact, pure, erased-ts-exact)
export function hashMix(a: i32, b: i32): i32 {
    const p: i32 = Math.imul(a, b);
    const q: i32 = (p + 17) | 0;
    return q ^ (q >> 3);
}
function benchMain(): i32 {
    return hashMix(123456, 78901);
}
"#;
    let (nat_e, js_e) = run_native_and_node("m1_erased_arm", erased_exact_src, ContractMode::Erase);
    assert_eq!(nat_e, js_e);
    // Strip `: i32` annotations (exact TypeScript erasure) and run directly on stock Node!
    let stripped = erased_exact_src
        .replace(": i32", "")
        .replace("export ", "")
        + "\nconsole.log('OK ' + benchMain());\n";
    let erased_path = tmp_file("m1_erased_direct", "mjs");
    std::fs::write(&erased_path, &stripped).expect("write erased js");
    let erased_out = Command::new("node").arg(&erased_path).output().expect("run erased node");
    let _ = std::fs::remove_file(&erased_path);
    assert!(erased_out.status.success());
    assert_eq!(
        String::from_utf8_lossy(&erased_out.stdout).trim(),
        nat_e,
        "4th arm erased-TS must match C11 & emitted JS bit-for-bit!"
    );

    // 7. G9: Effect requirements (IBX2006 bit-exact, IBX2007 total, IBX2008 pure, IBX2009 no-mutable-global)
    let effects_err = check_and_certify(
        "effects.ibx.ts",
        r#"
let mutG: i32 = 0;
// @ibx:require(no-mutable-global, bit-exact, pure, total)
export function badEffects(x: f64, out: Int32Array): f64 {
    out[0] = mutG;
    while (mutG > 0) {
        return badEffects(x - 1.0, out);
    }
    return Math.sin(x);
}
"#,
        false,
    )
    .unwrap_err();
    let codes: Vec<&str> = effects_err.iter().map(|d| d.code).collect();
    assert!(codes.contains(&"IBX2006"), "missing IBX2006: {codes:?}");
    assert!(codes.contains(&"IBX2007"), "missing IBX2007: {codes:?}");
    assert!(codes.contains(&"IBX2008"), "missing IBX2008: {codes:?}");
    assert!(codes.contains(&"IBX2009"), "missing IBX2009: {codes:?}");
}

#[test]
fn m2_four_kernel_research_slice_and_search_rank_zero_annotation_t0() {
    // === Kernel 1: Length-delimited binary frame parser + encoder round-trip ===
    let frame_src = r#"
// @ibx:require(no-alloc, no-mutable-global, total)
export function countFrames(buf: In<Uint8Array>): i32 {
    requires(buf.length <= 1073741824);
    ensures(result() >= -1);
    const n: i32 = i32(buf.length);
    let pos: i32 = 0;
    let count: i32 = 0;
    while (pos + 2 <= n) {
        decreases(n - pos);
        const frameLen: i32 = i32(readU16LE(buf, pos));
        const rem: i32 = (n - pos - 2) | 0;
        if (frameLen > rem) {
            return -1;
        }
        pos = (pos + 2 + frameLen) | 0;
        count = (count + 1) | 0;
    }
    return count;
}
export function encodeOneFrame(out: Uint8Array, tag: u32, payload: u32): i32 {
    requires(out.length >= 6);
    writeU16LE(out, 0, u32(4));
    writeU16LE(out, 2, tag);
    writeU16LE(out, 4, payload);
    return 6;
}
function benchMain(): i32 {
    const buf = new Uint8Array(12);
    writeU16LE(buf, 0, u32(4));
    writeU16LE(buf, 2, u32(11));
    writeU16LE(buf, 4, u32(22));
    writeU16LE(buf, 6, u32(4));
    writeU16LE(buf, 8, u32(33));
    writeU16LE(buf, 10, u32(44));
    return countFrames(buf);
}
"#;
    let ch_frame = check_and_certify("frame_parser.ibx.ts", frame_src, false)
        .unwrap_or_else(|d| panic!("frame parser check failed:\n{}", crate::format_diagnostics_human(&d)));
    assert!(
        ch_frame.report.loop_witnesses.iter().any(|w| w.fn_name == "countFrames" && w.decreases_proved),
        "expected Tier 1 decreases proof on countFrames while loop: {:?}",
        ch_frame.report.loop_witnesses
    );
    let (nat_f, js_f) = run_native_and_node("m2_frame", frame_src, ContractMode::Check);
    assert_eq!(nat_f, "OK 2");
    assert_eq!(nat_f, js_f);

    // === Kernel 2: Checked `i53` ledger transition + SwitchUnion + checkedDiv elision ===
    let ledger_src = r#"
type Tx =
  | Value<{ readonly kind: 0; readonly credit: i53 }>
  | Value<{ readonly kind: 1; readonly debit: i53 }>;

// @ibx:require(no-alloc, no-mutable-global, pure, bit-exact, total)
export function applyLedgerStep(bal: i53, delta: i53, isDebit: boolean, divisor: i32): i53 {
    requires(bal >= i53(0) && bal <= i53(1000000000000));
    requires(delta >= i53(0) && delta <= i53(1000000000));
    requires(divisor > 0);
    ensures(result() >= i53(-1000000000));
    const tx: Tx = isDebit
        ? { kind: 1, debit: delta }
        : { kind: 0, credit: delta };
    let next: i53 = bal;
    switch (tx.kind) {
        case 0:
            next = bal + tx.credit;
            break;
        case 1:
            next = bal - tx.debit;
            break;
    }
    const fee: i32 = checkedDiv(100, divisor);
    return next - i53(fee);
}
export function uncheckedI53Add(a: i53, b: i53): i53 {
    return a + b;
}
function benchMain(): i53 {
    return applyLedgerStep(i53(500000000000), i53(250000), false, 4);
}
"#;
    let ch_led = check_and_certify("ledger.ibx.ts", ledger_src, false)
        .unwrap_or_else(|d| panic!("ledger failed:\n{}", crate::format_diagnostics_human(&d)));
    assert!(
        ch_led.report.obligations.iter().any(|o| o.fn_name == "applyLedgerStep" && o.kind == "div-zero" && o.status == ObligationStatus::Proved),
        "expected checkedDiv to be proved safe in applyLedgerStep: {:?}",
        ch_led.report.obligations
    );
    // Soundness: under `--contracts=boundary`, `requires(divisor > 0)` is enforced at entry so
    // `ibx_checked_i32_div` IS safely eliminated; under `--contracts=erase`, the div check MUST stay!
    let c_led_boundary = emit_c(
        &ch_led.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Boundary,
            ..Default::default()
        },
    );
    let step_fn_boundary = c_led_boundary
        .split("ibx_impl_0_applyLedgerStep")
        .nth(2)
        .and_then(|s| s.split("ibx_applyLedgerStep").next())
        .unwrap_or("");
    assert!(
        !step_fn_boundary.contains("ibx_checked_i32_div"),
        "Tier 1 should eliminate runtime div check when divisor > 0 in Boundary mode:\n{step_fn_boundary}"
    );
    let c_led_erase = emit_c(
        &ch_led.module,
        &CEmitOptions {
            emit_main: false,
            contracts: ContractMode::Erase,
            ..Default::default()
        },
    );
    let step_fn_erase = c_led_erase
        .split("ibx_impl_0_applyLedgerStep")
        .nth(2)
        .and_then(|s| s.split("ibx_applyLedgerStep").next())
        .unwrap_or("");
    assert!(
        step_fn_erase.contains("ibx_checked_i32_div"),
        "Soundness: Erase mode must retain runtime div check when `requires(divisor > 0)` is erased:\n{step_fn_erase}"
    );
    let (nat_l, js_l) = run_native_and_node("m2_ledger", ledger_src, ContractMode::Check);
    assert_eq!(nat_l, "OK 500000249975");
    assert_eq!(nat_l, js_l);

    // Verify `i53` overflow traps identically in C11 and JS when unguarded!
    let i53_trap_src = r#"
export function addOverflow(a: i53, b: i53): i53 { return a + b; }
function benchMain(): i53 { return addOverflow(i53(9007199254740991), i53(1)); }
"#;
    let ch_ovf = check_and_certify("i53_ovf.ibx.ts", i53_trap_src, false).expect("check i53 ovf");
    let c_ovf = emit_c(&ch_ovf.module, &CEmitOptions { ubsan: true, ..Default::default() });
    let bin_ovf = tmp_file("i53_ovf", "bin");
    compile_c_to_binary(&c_ovf, &bin_ovf, &CEmitOptions { ubsan: true, ..Default::default() }).expect("compile ovf");
    let nat_ovf = Command::new(&bin_ovf).output().expect("run ovf");
    let _ = std::fs::remove_file(&bin_ovf);
    assert!(!nat_ovf.status.success());
    assert!(String::from_utf8_lossy(&nat_ovf.stderr).contains("i53 overflow"));
    let js_ovf = emit_js(&ch_ovf.module, &JsEmitOptions { esm_exports: false, emit_runner: true, contracts: ContractMode::Erase, force_checked_bounds: false });
    let jsp_ovf = tmp_file("i53_ovf", "mjs");
    std::fs::write(&jsp_ovf, &js_ovf).expect("write ovf js");
    let node_ovf = Command::new("node").arg(&jsp_ovf).output().expect("run ovf node");
    let _ = std::fs::remove_file(&jsp_ovf);
    assert!(!node_ovf.status.success());
    assert!(String::from_utf8_lossy(&node_ovf.stderr).contains("i53 overflow"));

    // === Kernel 3: `search_rank.ibx.ts` (`searchCatalogSlab`) — ZERO annotations, ZERO bounds checks, ZERO clones! ===
    let search_rank_src = r#"
type CatalogRow = Value<{
  readonly title: StrSlice;
  readonly priceCents: u32;
  readonly category: u32;
  readonly popularity: u32;
  readonly inStock: boolean;
}>;

// @ibx:require(no-alloc, bounds-eliminated)
function asciiPrefixMatch(title: StrSlice, query: StrSlice): boolean {
  const qlen: i32 = i32(query.length);
  if (qlen === 0) return true;
  if (i32(title.length) < qlen) return false;
  for (let i = 0; i < query.length; i++) {
    let a: i32 = i32(title[i]);
    let b: i32 = i32(query[i]);
    if (a >= 65 && a <= 90) a = (a + 32) | 0;
    if (b >= 65 && b <= 90) b = (b + 32) | 0;
    if (a !== b) return false;
  }
  return true;
}

// @ibx:require(no-alloc, bounds-eliminated, disjoint-buffers)
function searchCatalogSlab(
  slab: SlabView<CatalogRow>,
  query: StrSlice,
  categoryMask: u32,
  maxPriceCents: u32,
  outRowIds: Int32Array,
  outScores: Int32Array,
  topK: i32,
): i32 {
  if (topK <= 0) return 0;
  let cap: i32 = topK;
  const idCap: i32 = i32(outRowIds.length);
  const scCap: i32 = i32(outScores.length);
  if (idCap < cap) cap = idCap;
  if (scCap < cap) cap = scCap;
  if (cap <= 0) return 0;

  const qlen: i32 = i32(query.length);
  let found: i32 = 0;

  for (let i = 0; i < slab.length; i++) {
    if (!slab.at(i).inStock) continue;
    const catBit: u32 = u32(1) << (slab.at(i).category & u32(31));
    if ((catBit & categoryMask) === u32(0)) continue;
    const price: u32 = slab.at(i).priceCents;
    if (maxPriceCents !== u32(0) && price > maxPriceCents) continue;

    const title: StrSlice = slab.at(i).title;
    if (qlen > 0 && !strContainsAsciiFold(title, query)) continue;

    let score: i32 = 100;
    if (qlen > 0) {
      if (i32(title.length) === qlen) {
        score = (score + 500) | 0;
      } else if (asciiPrefixMatch(title, query)) {
        score = (score + 200) | 0;
      }
    }
    score = (score + i32(slab.at(i).popularity & u32(1023))) | 0;
    const tlen: i32 = i32(title.length);
    if (tlen < 64) {
      score = (score + (64 - tlen)) | 0;
    }

    if (found < cap || score > outScores[(found - 1) | 0]) {
      let pos: i32 = found < cap ? found : (cap - 1) | 0;
      if (found < cap) {
        found = (found + 1) | 0;
      }
      for (let shift = pos; shift > 0; shift--) {
        const prev: i32 = (shift - 1) | 0;
        if (score > outScores[prev]) {
          outScores[shift] = outScores[prev];
          outRowIds[shift] = outRowIds[prev];
          pos = prev;
        } else {
          break;
        }
      }
      outScores[pos] = score;
      outRowIds[pos] = i;
    }
  }
  return found;
}

// @ibx:require(no-alloc)
export function searchAndRank(
  rawSlab: Uint8Array,
  query: StrSlice,
  categoryMask: u32,
  maxPriceCents: u32,
  outRowIds: Int32Array,
  outScores: Int32Array,
  topK: i32,
): i32 {
  const slab: SlabView<CatalogRow> = openSlab<CatalogRow>(rawSlab);
  return searchCatalogSlab(slab, query, categoryMask, maxPriceCents, outRowIds, outScores, topK);
}
"#;
    let ch_sr = check_and_certify("search_rank.ibx.ts", search_rank_src, false)
        .unwrap_or_else(|d| panic!("search_rank failed:\n{}", crate::format_diagnostics_human(&d)));
    for f in &ch_sr.report.functions {
        assert_eq!(f.tier, "T0", "fn {} must certify T0", f.name);
        assert!(f.bounds_eliminated, "fn {} must have bounds_eliminated=true", f.name);
        assert!(f.disjoint_buffers, "fn {} must have disjoint_buffers=true", f.name);
        for l in &f.loops {
            assert_eq!(l.alias_guard_count, 0, "fn {} loop {}:{} must have 0 alias guards", f.name, l.line, l.col);
        }
    }
    assert!(
        ch_sr.report.obligations.iter().all(|o| o.status == ObligationStatus::Proved),
        "all Tier 1 obligations in search_rank must be Proved: {:?}",
        ch_sr.report.obligations
    );
    let c_sr = emit_c(&ch_sr.module, &CEmitOptions { emit_main: false, ..Default::default() });
    let after_header = c_sr.split("#endif /* IBX_KERNEL_H */").nth(1).unwrap_or("");
    assert!(
        !after_header.contains("IBX_TRAP_BOUNDS"),
        "search_rank C11 body must contain ZERO dynamic bounds checks!"
    );
    assert!(
        !c_sr.contains("calloc") && !c_sr.contains("malloc") && !c_sr.contains("stdlib.h"),
        "search_rank C11 must be strictly zero-alloc!"
    );
    let sr_obj = compile_strict_c11_obj(&c_sr, "search_rank_t0");
    let _ = std::fs::remove_file(&sr_obj);

    // === Kernel 4: 1D stencil + `while`-loop binary search with `decreases(hi - lo)` & `forall` ===
    let stencil_bsearch_src = r#"
// @ibx:require(no-alloc, bounds-eliminated, total, pure, bit-exact)
export function lowerBoundVerified(sorted: In<Int32Array>, target: i32): i32 {
    ensures(result() >= 0 && result() <= i32(sorted.length));
    ensures(forall(0, result(), (k) => sorted[k] < target));
    let lo: i32 = 0;
    let hi: i32 = i32(sorted.length);
    while (lo < hi) {
        decreases(hi - lo);
        invariant(lo >= 0 && lo <= hi && hi <= i32(sorted.length));
        const mid: i32 = lo + ((hi - lo) >> 1);
        if (sorted[mid] < target) {
            lo = (mid + 1) | 0;
        } else {
            hi = mid;
        }
    }
    return lo;
}

// @ibx:require(no-alloc, bounds-eliminated, disjoint-buffers, total, bit-exact)
export function stencil3(src: In<Float64Array>, dst: Out<Float64Array>): void {
    const n: i32 = i32(dst.length);
    if (n <= 0 || i32(src.length) < n + 2) return;
    for (let i: i32 = 0; i < n; i++) {
        dst[i] = 0.25 * src[i] + 0.5 * src[i + 1] + 0.25 * src[i + 2];
    }
}

function benchMain(): i32 {
    const a = new Int32Array(6);
    a[0] = 10; a[1] = 20; a[2] = 30; a[3] = 40; a[4] = 50; a[5] = 60;
    const idx: i32 = lowerBoundVerified(a, 35);
    const s = new Float64Array(6);
    const d = new Float64Array(4);
    for (let i = 0; i < 6; i++) s[i] = f64(i * 4);
    stencil3(s, d);
    return (idx * 100 + i32(d[0] + d[3])) | 0;
}
"#;
    let ch_sb = check_and_certify("stencil_bsearch.ibx.ts", stencil_bsearch_src, false)
        .unwrap_or_else(|d| panic!("stencil_bsearch failed:\n{}", crate::format_diagnostics_human(&d)));
    assert_eq!(ch_sb.report.functions[0].tier, "T0");
    assert!(ch_sb.report.functions[0].bounds_eliminated);
    assert_eq!(ch_sb.report.functions[1].tier, "T0");
    assert!(ch_sb.report.functions[1].bounds_eliminated);
    assert!(
        ch_sb.report.loop_witnesses.iter().any(|w| w.fn_name == "lowerBoundVerified" && w.checked && w.decreases_proved),
        "expected checked + decreases_proved loop witness for lowerBoundVerified: {:?}",
        ch_sb.report.loop_witnesses
    );
    // Run BOTH `--contracts=check` (executes `forall` & `decreases`!) and `--contracts=erase`!
    let (nat_chk, js_chk) = run_native_and_node("m2_sb_check", stencil_bsearch_src, ContractMode::Check);
    let (nat_ers, js_ers) = run_native_and_node("m2_sb_erase", stencil_bsearch_src, ContractMode::Erase);
    assert_eq!(nat_chk, "OK 320");
    assert_eq!(nat_chk, js_chk);
    assert_eq!(nat_ers, "OK 320");
    assert_eq!(nat_ers, js_ers);
    let c_erased = emit_c(&ch_sb.module, &CEmitOptions { emit_main: false, contracts: ContractMode::Erase, ..Default::default() });
    let c_erased_body = c_erased.split("#endif /* IBX_KERNEL_H */").nth(1).unwrap_or("");
    assert!(!c_erased_body.contains("IBX_TRAP_CONTRACT"), "erased C11 body must emit zero contract checks");
}

#[test]
fn m3_vacuity_falsifier_classification_and_cert_v2_bundle() {
    // 1. Vacuity check rejects contradictory preconditions (`IBX3003`)
    let vac_src = r#"
export function vacuous(x: i32): i32 {
    requires(x > 0 && x < 0, "impossible");
    return x;
}
"#;
    let vac_err = check_and_certify("vacuous.ibx.ts", vac_src, false).unwrap_err();
    assert!(
        vac_err.iter().any(|d| d.code == "IBX3003"),
        "expected IBX3003 vacuity error: {vac_err:?}"
    );

    // 2. Falsifier catches seeded bug (`IBX3001 [CONFIRMED_BUG]`) and produces a runnable `*.cex.test.ts`!
    let buggy_src = r#"
export function clampBug(x: i32): i32 {
    requires(x >= 0);
    ensures(result() > 0, "strictly positive");
    return x;
}
"#;
    let ch_bug = check_and_certify("clamp_bug.ibx.ts", buggy_src, false).expect("check buggy");
    let frep = falsify_module(
        &ch_bug,
        &FalsifyOptions {
            budget_ms: 50,
            import_specifier: Some("./clamp_bug_target.mjs".to_owned()),
            ..Default::default()
        },
    )
    .expect("run falsify");
    assert!(!frep.ok, "falsifier must detect seeded bug");
    assert_eq!(frep.findings.len(), 1);
    assert_eq!(frep.findings[0].kind, FindingKind::ConfirmedBug);
    assert!(frep.diagnostics.iter().any(|d| d.code == "IBX3001"));
    assert_eq!(frep.findings[0].args_display, "0", "shrinker should minimize counterexample to 0");

    // Actually RUN the generated `*.cex.test.ts` on Node against the emitted `--contracts=check` `.mjs`!
    let dir = tmp_file("cex_dir", "d");
    std::fs::create_dir_all(&dir).expect("mkdir cex");
    let mjs_target = dir.join("clamp_bug_target.mjs");
    let cex_file = dir.join("clamp_bug.cex.test.mjs");
    let mjs_src = emit_js(
        &ch_bug.module,
        &JsEmitOptions {
            esm_exports: true,
            emit_runner: false,
            contracts: ContractMode::Check,
            force_checked_bounds: false,
        },
    );
    std::fs::write(&mjs_target, &mjs_src).expect("write target mjs");
    std::fs::write(&cex_file, &frep.findings[0].cex_test_ts).expect("write cex");
    let cex_out = Command::new("node").arg(&cex_file).output().expect("run cex");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(!cex_out.status.success(), "generated *.cex.test.ts must reproduce the bug when run!");
    assert!(
        String::from_utf8_lossy(&cex_out.stderr).contains("strictly positive"),
        "unexpected cex stderr: {}",
        String::from_utf8_lossy(&cex_out.stderr)
    );

    // 3. Falsifier classifies non-linear sound contract as `IBX3002 [WEAK_INVARIANT]` (entry passes, T1 residual)!
    let weak_src = r#"
export function squareNonNeg(x: i32): i32 {
    requires(x >= -1000 && x <= 1000);
    ensures(result() >= 0, "square non-negative");
    return Math.imul(x, x);
}
"#;
    let ch_weak = check_and_certify("weak_inv.ibx.ts", weak_src, false).expect("check weak");
    let wrep = falsify_module(&ch_weak, &FalsifyOptions::default()).expect("falsify weak");
    assert!(wrep.ok, "sound kernel should have zero confirmed bugs");
    assert!(
        wrep.findings
            .iter()
            .any(|f| f.kind == FindingKind::NoCounterexampleFound),
        "expected honest IBX3002 [NO_COUNTEREXAMPLE_FOUND]: {wrep:?}"
    );
    assert!(wrep.diagnostics.iter().any(|d| d.code == "IBX3002"));

    // 4. `old(...)` + `result()` + `exists(...)` executable parity in BOTH C11 and JS (`--contracts=check`)!
    let spec_src = r#"
export function incrementBounded(x: i32, arr: In<Int32Array>): i32 {
    requires(x >= 0 && x < 1000);
    requires(arr.length > 0 && exists(0, i32(arr.length), (i) => arr[i] > 0));
    ensures(result() === old(x) + 1, "incremented by 1");
    let y: i32 = (x + 1) | 0;
    assert(y > 0);
    return y;
}
function benchMain(): i32 {
    const a = new Int32Array(3);
    a[0] = -1; a[1] = 5; a[2] = 0;
    return incrementBounded(41, a);
}
"#;
    let (nat_sp, js_sp) = run_native_and_node("m3_specs", spec_src, ContractMode::Check);
    assert_eq!(nat_sp, "OK 42");
    assert_eq!(nat_sp, js_sp);

    // 5. `.cert.json` v2 bundle verification (obligations, loopWitnesses, vacuityChecked, tcb_ledger)
    let bdir = tmp_file("bundle_v2", "d");
    std::fs::create_dir_all(&bdir).expect("mkdir bundle");
    let bsrc = r#"
// @ibx:require(no-alloc, bounds-eliminated, total, pure, bit-exact)
export function binaryFind(a: In<Int32Array>, target: i32): i32 {
    ensures(result() >= 0 && result() <= i32(a.length));
    let lo: i32 = 0;
    let hi: i32 = i32(a.length);
    while (lo < hi) {
        decreases(hi - lo);
        const mid: i32 = lo + ((hi - lo) >> 1);
        if (a[mid] < target) lo = (mid + 1) | 0;
        else hi = mid;
    }
    return lo;
}
"#;
    let ch_b = check_and_certify("binary_find.ibx.ts", bsrc, false).expect("check bundle");
    let manifest = emit_bundle(&ch_b, "binary_find", &bdir, &CEmitOptions::default()).expect("emit bundle");
    let cert_text = std::fs::read_to_string(&manifest.cert_json_path).expect("read cert.json");
    let _ = std::fs::remove_dir_all(&bdir);
    assert!(cert_text.contains("\"cert_version\": 2"));
    assert!(cert_text.contains("\"tcb_ledger\""));
    assert!(cert_text.contains("\"vacuityChecked\":true"));
    assert!(cert_text.contains("\"loopWitnesses\":["));
    assert!(cert_text.contains("\"obligations\":["));
    assert!(cert_text.contains("\"decreasesProved\":true"));
}
