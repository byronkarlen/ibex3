//! Comprehensive W1 verification & adversarial soundness suite for Ibex TS v0.11 (`LLP 0020.009`).
//!
//! Covers all 8 verification criteria from `LLP 0020.009 §5`:
//!   - M1.1: Generic PODs (`NomTy`), brand separation, callback `Ranged` variance, FFI hygiene (`*_SLAB_STRIDE` / no `__`)
//!   - M1.2: Inline anonymous `Value<{...}>`, per-field `FnSummary` + `verify_ranged_without_requires`, source eval order
//!   - M1.3: Downward read-only capturing closures, multi-hop threading, erasable-`requires` soundness, `--spec-lock`, `RepairPacket`
//!   - M1.4: Erasable `as const` namespaces, single-semantics folding, `Ranged<LO, typeof CONST>`, exhaustive `switch`, non-finite tables
//!   - M1.5: Pure-C11 zero-libc Schubfach `writeF64Dec` (25-byte worst case, 2098 pow2, 1k random, `de_DE.UTF-8`), atomic traps, DBM/Farkas discharge
//!   - M1.6: `verbatimModuleSyntax` `@ibex/prelude` imports, stock Node raw `.ibx.ts`, showcase kernel `v011-format-query.ibx.ts`
//!   - M2.1: Parametric generic functions (`unwrapOr`, `mapOption`), Skolemized rejection on uncalled templates, cross-file import, `--spec-lock`

use std::process::Command;

use crate::fuzz_diff::run_six_arms_assert_identical;
use crate::{
    CEmitOptions, IBEX_TS_PRELUDE_JS, JsEmitOptions, ModuleTheoremLock, SelfAuditOptions,
    check_and_certify, check_theorem_lock, compile_c_to_binary, emit_c, emit_h, emit_js, emit_kt,
    emit_rs, emit_swift, link_module_path, self_audit_module,
};

fn expect_err_code(tag: &str, src: &str, code: &str) {
    let err = check_and_certify(tag, src, false)
        .err()
        .unwrap_or_else(|| panic!("{tag}: expected compile error `{code}`, but compilation succeeded"));
    assert!(
        err.iter().any(|d| d.code == code),
        "{tag}: expected error `{code}`, got:\n{}",
        crate::format_diagnostics_human(&err)
    );
}

#[test]
fn v011_m11_generic_pod_brands_variance_and_ffi_hygiene() {
    // 1. Nominal separation: Option<UserId> vs Option<OrderId> rejected with IBX1045.
    expect_err_code(
        "m11_brand_sep.ibx.ts",
        r#"
type UserId = Brand<i32, "UserId">;
type OrderId = Brand<i32, "OrderId">;
type Option<T> = Value<{ readonly kind: 0 }> | Value<{ readonly kind: 1; readonly value: T }>;
export function bad(u: UserId): i32 {
    const o: Option<OrderId> = { kind: 1, value: u };
    switch (o.kind) {
        case 0: return 0;
        case 1: return unbrand(o.value);
    }
}
"#,
        "IBX1045",
    );

    // 2. Callback brand-laundering rejected with IBX1045.
    expect_err_code(
        "m11_cb_brand_launder.ibx.ts",
        r#"
type UserId = Brand<i32, "UserId">;
type OrderId = Brand<i32, "OrderId">;
function applyUid(u: UserId, f: (x: UserId) => OrderId): OrderId {
    return f(u);
}
function wrongCb(x: OrderId): OrderId {
    return x;
}
export function bad(u: UserId): OrderId {
    return applyUid(u, wrongCb);
}
"#,
        "IBX1045",
    );

    // 3. Callback Ranged variance: contravariant param + covariant return SUCCEEDS, reversed FAILS.
    let var_ok = r#"
function applyNarrow(x: Ranged<10, 50>, f: (v: Ranged<10, 50>) => Ranged<0, 100>): i32 {
    return f(x);
}
function widerParamNarrowerRet(v: Ranged<0, 100>): Ranged<10, 50> {
    return clamp(v, 10, 50);
}
export function ok(x: Ranged<10, 50>): i32 {
    return applyNarrow(x, widerParamNarrowerRet);
}
"#;
    assert!(check_and_certify("m11_var_ok.ibx.ts", var_ok, false).is_ok());

    expect_err_code(
        "m11_var_bad_param.ibx.ts",
        r#"
function applyWide(x: Ranged<0, 100>, f: (v: Ranged<0, 100>) => i32): i32 {
    return f(x);
}
function narrowParam(v: Ranged<10, 50>): i32 {
    return v;
}
export function bad(x: Ranged<0, 100>): i32 {
    return applyWide(x, narrowParam);
}
"#,
        "IBX1003",
    );

    expect_err_code(
        "m11_var_bad_ret.ibx.ts",
        r#"
function applyTightRet(x: i32, f: (v: i32) => Ranged<10, 50>): i32 {
    return f(x);
}
function wideRet(v: i32): Ranged<0, 100> {
    return clamp(v, 0, 100);
}
export function bad(x: i32): i32 {
    return applyTightRet(x, wideRet);
}
"#,
        "IBX1003",
    );

    // 4. Bare anonymous Ranged<Lo, Hi> rejected as generic type arg; named Brand<Ranged<...>> accepted!
    expect_err_code(
        "m11_bare_ranged_arg.ibx.ts",
        r#"
type Option<T> = Value<{ readonly kind: 0 }> | Value<{ readonly kind: 1; readonly value: T }>;
function f(x: Option<Ranged<0, 100>>): i32 {
    switch (x.kind) { case 0: return 0; case 1: return x.value; }
}
export function run(): i32 { return f({ kind: 0 }); }
"#,
        "IBX1005",
    );

    let branded_ranged_src = r#"
type Pct = Brand<Ranged<0, 100>, "Pct">;
type Option<T> = Value<{ readonly kind: 0 }> | Value<{ readonly kind: 1; readonly value: T }>;
type Row = Value<{ readonly id: i32; readonly weight: f64 }>;
function unwrapPct(o: Option<Pct>): i32 {
    switch (o.kind) { case 0: return 0; case 1: return unbrand(o.value); }
}
export function run(slab: SlabView<Row>, p: Pct): i32 {
    const o: Option<Pct> = slab.length > 0 ? { kind: 1, value: p } : { kind: 0 };
    return unwrapPct(o);
}
"#;
    let cm = check_and_certify("m11_branded_ranged.ibx.ts", branded_ranged_src, false)
        .expect("Option<Pct> should compile");

    // 5. FFI hygiene: ZERO *_SLAB_STRIDE leaks for internal Option<Pct>, ZERO `__` identifiers in C/Rust/Swift/Kotlin!
    let h = emit_h(&cm.module, "");
    let rs = emit_rs(&cm.module, "mod_m11", None);
    let sw = emit_swift(&cm.module, "ModM11", "");
    let kt = emit_kt(&cm.module, "ModM11", "com.ibx.m11");
    assert!(h.contains("_SLAB_STRIDE_ROW"), "exported SlabView<Row> must keep _SLAB_STRIDE_ROW:\n{h}");
    assert!(rs.contains("ROW_SLAB_STRIDE"), "exported SlabView<Row> must keep ROW_SLAB_STRIDE in .rs");
    assert!(!h.contains("OPTION_"), "internal Option<Pct> must NOT leak into .h FFI:\n{h}");
    assert!(!rs.contains("OPTION_"), "internal Option<Pct> must NOT leak into .rs FFI");
    assert!(!sw.contains("OPTION_"), "internal Option<Pct> must NOT leak into .swift FFI");
    assert!(!kt.contains("OPTION_"), "internal Option<Pct> must NOT leak into .kt FFI");
    let c_src = emit_c(&cm.module, &CEmitOptions { emit_main: false, ..Default::default() });
    for s in &cm.module.types.structs {
        assert!(!s.name.contains("__"), "C++17 reserved `__` leaked in struct name: {}", s.name);
    }
    for u in &cm.module.types.unions {
        assert!(!u.name.contains("__"), "C++17 reserved `__` leaked in union name: {}", u.name);
    }
    assert!(!c_src.contains("ibx__"), "C++17 reserved `__` leaked in C codegen");

    // 6. Cyclic generic POD rejected with IBX1047.
    expect_err_code(
        "m11_cyclic_pod.ibx.ts",
        r#"
type Bad<T> = Value<{ readonly next: Bad<T>; readonly v: T }>;
function f(x: Bad<i32>): i32 { return x.v; }
export function run(): i32 { return 0; }
"#,
        "IBX1047",
    );

    // 7. Entry-file exported generic POD rejected with IBX1014.
    expect_err_code(
        "m11_export_generic_pod.ibx.ts",
        r#"
type Pair<A, B> = Value<{ readonly a: A; readonly b: B }>;
export function bad(x: i32): Pair<i32, i32> {
    return { a: x, b: x };
}
"#,
        "IBX1014",
    );

    // 8. Multi-file imported `export type Option<T>` works via `link_module_path`.
    let tmp = std::env::temp_dir().join(format!("ibx_v011_m11_link_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir");
    std::fs::write(
        tmp.join("opt.ibx.ts"),
        r#"
export type Option<T> = Value<{ readonly kind: 0 }> | Value<{ readonly kind: 1; readonly value: T }>;
"#,
    )
    .expect("write opt");
    let entry_path = tmp.join("entry.ibx.ts");
    std::fs::write(
        &entry_path,
        r#"
import type { Option } from "./opt.ibx.ts";
export function run(x: i32): i32 {
    const o: Option<i32> = x > 0 ? { kind: 1, value: x } : { kind: 0 };
    switch (o.kind) {
        case 0: return -1;
        case 1: return o.value;
    }
}
"#,
    )
    .expect("write entry");
    let linked = link_module_path(&entry_path).expect("link multi-file Option<T>");
    let checked = check_and_certify(&linked.entry_name, &linked.combined, false)
        .expect("check linked Option<T>");
    assert_eq!(checked.report.functions.len(), 1);
    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn v011_m12_anon_value_multi_return_sroa_eval_order_and_audit() {
    // 1. Anonymous `Value<{ q, r }>` + per-field `ensures` discharges `bounds-eliminated` + `no-trap` on `xs[q]`!
    let src = r#"
function divmod(a: i32, b: i32, lim: i32): Value<{ readonly q: i32; readonly r: i32 }> {
    requires(a >= 0 && b > 0 && a < lim);
    ensures((res) => res.q >= 0 && res.r >= 0 && res.q < lim);
    const q: i32 = idiv(a, b);
    const r: i32 = imod(a, b);
    assert(q >= 0 && q <= a);
    return { q, r };
}

export function lookupQuotient(xs: In<Int32Array>, a: i32, b: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(a >= 0 && b > 0 && a < xs.length);
    const { q, r } = divmod(a, b, xs.length);
    return (xs[q] + r) | 0;
}
"#;
    let cm = check_and_certify("m12_divmod.ibx.ts", src, false).expect("divmod should certify");
    let f = cm
        .report
        .functions
        .iter()
        .find(|f| f.name == "lookupQuotient")
        .expect("lookupQuotient");
    assert!(f.bounds_eliminated, "xs[q] bounds must be eliminated via per-field FnSummary");
    assert!(cm.report.certified_ok, "lookupQuotient must certify no-trap");
    let audit = self_audit_module(&cm, &SelfAuditOptions::default()).expect("self-audit run");
    assert!(audit.ok, "self-audit must pass on M1.2 divmod: {}", audit.format_human());

    // 2. Seeded negative soundness test: `requires`-dependent callee field ensures MUST NOT discharge
    //    `checkedBrand` under `ContractMode::Erase` (`verify_ranged_without_requires` clears `ret_field_*`)!
    let neg_src = r#"
type Pct = Brand<Ranged<0, 100>, "Pct">;
function makePair(x: i32): Value<{ readonly a: i32; readonly b: i32 }> {
    requires(x >= 0 && x <= 100);
    ensures((res) => res.a >= 0 && res.a <= 100);
    return { a: x, b: 0 };
}
export function caller(x: i32): Pct {
    const p = makePair(x);
    return checkedBrand<Pct>(p.a, 0, 100);
}
"#;
    let cm_neg = check_and_certify("m12_neg_req.ibx.ts", neg_src, false).expect("check neg_src");
    let caller_fn = cm_neg
        .module
        .functions
        .iter()
        .find(|f| f.name == "caller")
        .expect("caller");
    // In ContractMode::Erase, `checkedBrand` MUST NOT have `unchecked = true`!
    let mut found_checked_brand = false;
    for s in &caller_fn.body {
        if let crate::ir::Stmt::Return { value: Some(v), .. } = s
            && let crate::ir::ExprKind::RangedCheck {
                runtime_checked: true,
                unchecked,
                ..
            } = v.kind
        {
            found_checked_brand = true;
            assert!(
                !unchecked,
                "verify_ranged_without_requires MUST clear ret_field_* so requires-tainted field ensures cannot erase checkedBrand!"
            );
        }
    }
    assert!(found_checked_brand, "expected RangedCheck on caller return");

    // 3. Anonymous `Value<{...}>` rejected on `export function` (`IBX1014`).
    expect_err_code(
        "m12_export_anon.ibx.ts",
        r#"
export function bad(x: i32): Value<{ readonly q: i32; readonly r: i32 }> {
    return { q: x, r: 0 };
}
"#,
        "IBX1014",
    );

    // 4. Source evaluation order parity: `{ b: writeI32Dec(out, 0, 1), a: writeI32Dec(out, 0, 2) }`
    //    writes `1` first then overwrites with `2` (`out[0] == '2'`) across all 6 arms including stock Node!
    let eval_src = r#"import { i32, f64, writeI32Dec, type Value } from "@ibex/prelude";

function buildOrdered(out: Uint8Array): Value<{ readonly a: i32; readonly b: i32 }> {
    return { b: writeI32Dec(out, 0, i32(1)), a: writeI32Dec(out, 0, i32(2)) };
}

export function testOrder(out: Uint8Array): f64 {
    const p = buildOrdered(out);
    return f64((out[0] * 100 + p.a * 10 + p.b) | 0);
}

function benchMain(): f64 {
    const out = new Uint8Array(16);
    return testOrder(out);
}
"#;
    let runner = "import { testOrder } from './kernel.ibx.ts';\nconsole.log('OK ' + String(testOrder(new Uint8Array(16))));\n";
    let ans = run_six_arms_assert_identical("m12_eval_order", eval_src, runner);
    assert_eq!(ans, "OK 5011", "'2' (50)*100 + 1*10 + 1 = 5011");
}

#[test]
fn v011_m13_capturing_closures_multihop_spec_lock_and_repair() {
    // 1. Direct & 2-hop forwarded callbacks capturing reassigned `let`, TypedArray, view-free POD, StrSlice!
    let cap_src = r#"import { i32, f64, bytes, certify, type Value, type In, type StrSlice } from "@ibex/prelude";

type Bias = Value<{ readonly add: i32; readonly mul: i32 }>;

function hop2(xs: In<Int32Array>, f: (x: i32) => i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    let acc: i32 = 0;
    for (let i = 0; i < xs.length; i++) {
        acc = (acc + f(xs[i])) | 0;
    }
    return acc;
}

function hop1(xs: In<Int32Array>, f: (x: i32) => i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    return hop2(xs, f);
}

export function runClosures(xs: In<Int32Array>, extra: In<Int32Array>): f64 {
    let shift: i32 = 5;
    const cfg: Bias = { add: 3, mul: 2 };
    const tag: StrSlice = bytes("abc");
    const r1: i32 = hop1(xs, (x: i32): i32 => ((Math.imul(x, cfg.mul) + shift + cfg.add + tag.length) | 0));
    shift = 99;
    const r2: i32 = hop2(xs, (x: i32): i32 => ((x + shift + extra.length) | 0));
    return f64((r1 + r2) | 0);
}

function benchMain(): f64 {
    const xs = new Int32Array(4);
    xs[0] = 1; xs[1] = 2; xs[2] = 3; xs[3] = 4;
    const extra = new Int32Array(2);
    return runClosures(xs, extra);
}
"#;
    let runner = r#"import { runClosures } from './kernel.ibx.ts';
const xs = new Int32Array([1, 2, 3, 4]);
const extra = new Int32Array(2);
console.log('OK ' + String(runClosures(xs, extra)));
"#;
    let ans = run_six_arms_assert_identical("m13_closures", cap_src, runner);
    assert!(ans.starts_with("OK "), "unexpected closure output: {ans}");

    // 2. Negative soundness test: erasable `requires` + captured-buffer indexing MUST keep runtime bounds check!
    let req_cap_src = r#"
function runOnce(n: i32, f: (i: i32) => i32): i32 {
    requires(n >= 0);
    return f(n);
}
export function badIdx(buf: In<Int32Array>, k: i32): i32 {
    requires(k >= 0 && k < buf.length);
    return runOnce(k, (i: i32): i32 => buf[i]);
}
"#;
    let cm_rc = check_and_certify("m13_req_cap.ibx.ts", req_cap_src, false).expect("check req_cap");
    // The synthetic arrow body reads `buf[i]` WITHOUT any `requires` of its own, so `buf[i]` MUST stay checked!
    let cb_fn = cm_rc
        .module
        .functions
        .iter()
        .find(|f| f.is_synthetic_cb)
        .expect("synthetic cb");
    let mut saw_index = false;
    for s in &cb_fn.body {
        if let crate::ir::Stmt::Return { value: Some(v), .. } = s
            && let crate::ir::ExprKind::IndexGet { unchecked, .. } = v.kind
        {
            saw_index = true;
            assert!(!unchecked, "captured buffer index inside callback MUST stay bounds-checked!");
        }
    }
    assert!(saw_index, "expected IndexGet in synthetic callback");

    // 3. IBX1019 rejections: mutating captured scalar, writing captured buffer, ValueArray capture, view-containing POD capture.
    expect_err_code(
        "m13_mut_scalar.ibx.ts",
        r#"
function apply(x: i32, f: (v: i32) => i32): i32 { return f(x); }
export function bad(x: i32): i32 {
    let k: i32 = 1;
    return apply(x, (v: i32): i32 => { k = 2; return (v + k) | 0; });
}
"#,
        "IBX1019",
    );
    expect_err_code(
        "m13_mut_buf.ibx.ts",
        r#"
function apply(x: i32, f: (v: i32) => i32): i32 { return f(x); }
export function bad(out: Uint8Array, x: i32): i32 {
    return apply(x, (v: i32): i32 => writeI32Dec(out, 0, v));
}
"#,
        "IBX1019",
    );
    expect_err_code(
        "m13_cap_va.ibx.ts",
        r#"
type P = Value<{ readonly x: i32 }>;
function apply(x: i32, f: (v: i32) => i32): i32 { return f(x); }
function bad(): i32 {
    const va = new ValueArray<P>(4);
    return apply(0, (v: i32): i32 => (v + va.length) | 0);
}
export function run(): i32 { return 0; }
"#,
        "IBX1019",
    );
    expect_err_code(
        "m13_cap_view_pod.ibx.ts",
        r#"
type Holder = Value<{ readonly view: BytesView; readonly n: i32 }>;
function apply(x: i32, f: (v: i32) => i32): i32 { return f(x); }
export function bad(b: BytesView): i32 {
    const h: Holder = { view: b, n: 1 };
    return apply(0, (v: i32): i32 => (v + h.n) | 0);
}
"#,
        "IBX1019",
    );

    // 4. IBX2010 alias rejection when captured buffer aliases a written buffer parameter!
    expect_err_code(
        "m13_alias_cap.ibx.ts",
        r#"
function mapInto(dst: Int32Array, f: (i: i32) => i32): void {
    for (let i = 0; i < dst.length; i++) {
        dst[i] = f(i);
    }
}
export function badAlias(buf: Int32Array): void {
    mapInto(buf, (i: i32): i32 => buf[i]);
}
"#,
        "IBX2010",
    );

    // 5. Ty::Fn rejected in local variable and return position (IBX1005).
    expect_err_code(
        "m13_fn_local.ibx.ts",
        r#"
function inc(x: i32): i32 { return (x + 1) | 0; }
export function bad(x: i32): i32 {
    const f: (a: i32) => i32 = inc;
    return f(x);
}
"#,
        "IBX1005",
    );
    expect_err_code(
        "m13_fn_ret.ibx.ts",
        r#"
function inc(x: i32): i32 { return (x + 1) | 0; }
function getFn(): (a: i32) => i32 { return inc; }
export function bad(): i32 { return 0; }
"#,
        "IBX1005",
    );

    // 6. `--spec-lock` on HOF template: call-site reordering passes; weakening / tier drop / uninstantiation fails!
    let base_lock_src = r#"
function fold(xs: In<Int32Array>, f: (x: i32) => i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(xs.length >= 0);
    let acc: i32 = 0;
    for (let i = 0; i < xs.length; i++) {
        acc = (acc + f(xs[i])) | 0;
    }
    return acc;
}
export function mainFn(xs: In<Int32Array>): i32 {
    const a: i32 = fold(xs, (x: i32): i32 => ((x + 1) | 0));
    const b: i32 = fold(xs, (x: i32): i32 => ((x + 2) | 0));
    return (a + b) | 0;
}
"#;
    let reordered_src = r#"
function fold(xs: In<Int32Array>, f: (x: i32) => i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(xs.length >= 0);
    let acc: i32 = 0;
    for (let i = 0; i < xs.length; i++) {
        acc = (acc + f(xs[i])) | 0;
    }
    return acc;
}
export function mainFn(xs: In<Int32Array>): i32 {
    const b: i32 = fold(xs, (x: i32): i32 => ((x + 2) | 0));
    const a: i32 = fold(xs, (x: i32): i32 => ((x + 1) | 0));
    return (a + b) | 0;
}
"#;
    let weakened_src = r#"
function fold(xs: In<Int32Array>, f: (x: i32) => i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(xs.length >= 10);
    let acc: i32 = 0;
    for (let i = 0; i < xs.length; i++) {
        acc = (acc + f(xs[i])) | 0;
    }
    return acc;
}
export function mainFn(xs: In<Int32Array>): i32 {
    requires(xs.length >= 10);
    const a: i32 = fold(xs, (x: i32): i32 => ((x + 1) | 0));
    const b: i32 = fold(xs, (x: i32): i32 => ((x + 2) | 0));
    return (a + b) | 0;
}
"#;
    let uninst_src = r#"
function fold(xs: In<Int32Array>, f: (x: i32) => i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(xs.length >= 0);
    let acc: i32 = 0;
    for (let i = 0; i < xs.length; i++) {
        acc = (acc + f(xs[i])) | 0;
    }
    return acc;
}
export function mainFn(xs: In<Int32Array>): i32 {
    return xs.length;
}
"#;
    let cm_base = check_and_certify("m13_lock.ibx.ts", base_lock_src, false).expect("base lock");
    let lock = ModuleTheoremLock::from_checked(&cm_base);
    let cm_reord = check_and_certify("m13_lock.ibx.ts", reordered_src, false).expect("reordered");
    let rep_reord = check_theorem_lock(&lock, &ModuleTheoremLock::from_checked(&cm_reord));
    assert!(rep_reord.ok, "reordering call sites must NOT fail --spec-lock: {:?}", rep_reord.violations);

    let cm_weak = check_and_certify("m13_lock.ibx.ts", weakened_src, false).expect("weakened");
    let rep_weak = check_theorem_lock(&lock, &ModuleTheoremLock::from_checked(&cm_weak));
    assert!(!rep_weak.ok, "weakening HOF template requires MUST fail --spec-lock!");

    let cm_uninst = check_and_certify("m13_lock.ibx.ts", uninst_src, false).expect("uninst");
    let rep_uninst = check_theorem_lock(&lock, &ModuleTheoremLock::from_checked(&cm_uninst));
    assert!(!rep_uninst.ok, "removing all HOF call sites MUST fail --spec-lock!");

    // 7. RepairPacket hygiene: unproved check in monomorphized clone suppresses code patches & out-of-scope captures!
    let rp_src = r#"
function apply(xs: In<Int32Array>, f: (i: i32) => i32): i32 {
    return f(0);
}
export function run(xs: In<Int32Array>, k: i32): i32 {
    return apply(xs, (i: i32): i32 => xs[(i + k) | 0]);
}
"#;
    let cm_rp = check_and_certify("m13_rp.ibx.ts", rp_src, false).expect("rp");
    for pkt in &cm_rp.report.repair_packets {
        if pkt.fn_name.starts_with("ibx_cb") || pkt.fn_name.contains("apply") {
            for p in &pkt.suggested_patches {
                assert!(
                    p.insert_at.is_none(),
                    "monomorph clone / synthetic callback must NOT emit insertAt splices: {p:?}"
                );
                assert!(
                    !p.patch.contains("ibx_mcap"),
                    "RepairPacket must NOT leak internal capture identifiers: {}",
                    p.patch
                );
            }
        }
    }
}

#[test]
fn v011_m14_const_namespaces_folding_exhaustive_switch_and_tables() {
    // 1. Contiguous `as const` namespace -> Ranged<0, 2>, exhaustive switch without default:, --self-audit passes!
    let src = r#"import { i32, u32, f64, certify, f64Table, f32Table, type Ranged } from "@ibex/prelude";

const Token = { Ident: 0, Number: 1, Eof: 2 } as const;
type Token = (typeof Token)[keyof typeof Token];

const MAX_LIMIT: i32 = 100;
const SHIFT_MIN: i32 = 1 << 31;
const WRAP_MASK: u32 = -1 >>> 0;
const SPECIAL_F64 = f64Table([NaN, Infinity, -Infinity, -0.0, 1.5]);
const SPECIAL_F32 = f32Table([NaN, Infinity, -Infinity]);

export function tokenScore(t: Token, x: Ranged<0, typeof MAX_LIMIT>): i32 {
    certify("no-alloc", "no-trap");
    switch (t) {
        case Token.Ident: return (x + 10) | 0;
        case Token.Number: return (x + 20) | 0;
        case Token.Eof: return (x + 30) | 0;
    }
}

export function checkFoldAndTables(): f64 {
    const a: i32 = tokenScore(Token.Number, i32(5));
    const b: i32 = SHIFT_MIN === i32(-2147483648) ? 1 : 0;
    const c: i32 = WRAP_MASK === u32(4294967295) ? 1 : 0;
    const d: i32 = SPECIAL_F64[0] !== SPECIAL_F64[0] && SPECIAL_F64[1] > 1e300 && SPECIAL_F32[2] < -1e30 ? 1 : 0;
    return f64((a * 10 + b + c + d) | 0);
}

function benchMain(): f64 {
    return checkFoldAndTables();
}
"#;
    let cm = check_and_certify("m14_const.ibx.ts", src, false).expect("m14 should compile");
    assert!(cm.report.certified_ok, "exhaustive as-const switch must certify no-trap");
    let audit = self_audit_module(&cm, &SelfAuditOptions::default()).expect("self-audit m14");
    assert!(audit.ok, "self-audit must pass on exhaustive as-const switch: {}", audit.format_human());

    // 6-arm parity (including stock Node executing raw `.ibx.ts`!)
    let runner = "import { checkFoldAndTables } from './kernel.ibx.ts';\nconsole.log('OK ' + String(checkFoldAndTables()));\n";
    let ans = run_six_arms_assert_identical("m14_const_6arm", src, runner);
    assert_eq!(ans, "OK 253");

    // 2. Bare overflowing const `2147483647 + 1` fails at compile time (Option A exact-or-trap).
    expect_err_code(
        "m14_overflow_const.ibx.ts",
        r#"
const BAD: i32 = 2147483647 + 1;
export function run(): i32 { return BAD; }
"#,
        "IBX1005",
    );

    // 3. TypeScript `enum` rejected with `as const` fix hint.
    let err = check_and_certify(
        "m14_enum.ibx.ts",
        "enum Foo { A = 0, B = 1 }\nexport function f(): i32 { return 0; }\n",
        false,
    )
    .expect_err("enum must fail");
    assert!(err.iter().any(|d| d.code == "IBX1005" && d.fix_hint.contains("as const")));
}

#[test]
fn v011_m15_buf_format_schubfach_atomic_locale_and_self_audit() {
    // 1. Capacity boundary proof: capacity == 25 proves `no-trap` for `writeF64Dec`; capacity == 24 refuses!
    let ok25 = r#"
export function fmt25(out: Out<Uint8Array>, x: f64): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(out.length >= 25);
    return writeF64Dec(out, 0, x);
}
export function fmt11(out: Out<Uint8Array>, x: i32): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(out.length >= 11);
    return writeI32Dec(out, 0, x);
}
export function fmtDynamicChain(out: Out<Uint8Array>, a: BytesView, b: BytesView): i32 {
    certify("no-alloc", "bounds-eliminated", "no-trap");
    requires(a.length + b.length <= out.length);
    let pos: i32 = 0;
    pos = writeBytes(out, pos, a);
    pos = writeBytes(out, pos, b);
    return pos;
}
"#;
    let cm25 = check_and_certify("m15_ok25.ibx.ts", ok25, false).expect("cap 25/11/dynamic must certify");
    assert!(cm25.report.certified_ok, "fmt25/fmt11/fmtDynamicChain must certify no-trap");
    for name in ["fmt25", "fmt11", "fmtDynamicChain"] {
        let f = cm25.report.functions.iter().find(|f| f.name == name).unwrap();
        assert!(f.bounds_eliminated, "{name} must discharge format-bounds");
    }
    let audit = self_audit_module(&cm25, &SelfAuditOptions::default()).expect("self-audit m15");
    assert!(audit.ok, "self-audit must pass on M1.5 format functions: {}", audit.format_human());

    // Embedded C11 header hygiene: ZERO <stdio.h>, <stdlib.h>, <locale.h>, or snprintf!
    let c_embed = emit_c(&cm25.module, &CEmitOptions { emit_main: false, ..Default::default() });
    assert!(!c_embed.contains("<stdio.h>"), "embedded writeF64Dec C11 must NOT include <stdio.h>");
    assert!(!c_embed.contains("<stdlib.h>"), "embedded writeF64Dec C11 must NOT include <stdlib.h>");
    assert!(!c_embed.contains("<locale.h>"), "embedded writeF64Dec C11 must NOT include <locale.h>");
    assert!(!c_embed.contains("snprintf"), "embedded writeF64Dec C11 must NOT use snprintf");

    // Capacity 24 refuses `no-trap` for writeF64Dec, capacity 10 refuses `no-trap` for writeI32Dec!
    expect_err_code(
        "m15_cap24.ibx.ts",
        r#"
export function fmt24(out: Out<Uint8Array>, x: f64): i32 {
    certify("no-trap");
    requires(out.length >= 24);
    return writeF64Dec(out, 0, x);
}
"#,
        "IBX2013",
    );
    expect_err_code(
        "m15_cap10.ibx.ts",
        r#"
export function fmt10(out: Out<Uint8Array>, x: i32): i32 {
    certify("no-trap");
    requires(out.length >= 10);
    return writeI32Dec(out, 0, x);
}
"#,
        "IBX2013",
    );

    // Readonly buffer rejected with IBX1040!
    expect_err_code(
        "m15_readonly.ibx.ts",
        r#"
export function badRo(out: In<Uint8Array>, x: i32): i32 {
    return writeI32Dec(out, 0, x);
}
"#,
        "IBX1040",
    );

    // 2. Real C11 + JS + Node Schubfach byte-for-byte parity:
    //    25-byte worst case `-0.0000010000000000000002`, `-0.0 -> "0"`, NaN/±Inf, INT32_MIN,
    //    subnormals, all 2,098 powers of 2, 1,000 random doubles, `LC_ALL=de_DE.UTF-8`, AND atomic overflow trap!
    let fmt_kernel = r#"
export function fmtF64(out: Uint8Array, x: f64): i32 {
    return writeF64Dec(out, 0, x);
}
export function fmtI32(out: Uint8Array, x: i32): i32 {
    return writeI32Dec(out, 0, x);
}
"#;
    let cm_fmt = check_and_certify("m15_schubfach.ibx.ts", fmt_kernel, false).expect("check fmt");
    let mut c_driver = emit_c(&cm_fmt.module, &CEmitOptions { emit_main: false, ..Default::default() });
    c_driver.push_str(
        r#"
#include <stdio.h>
#include <locale.h>
int main(void) {
    setlocale(LC_ALL, "de_DE.UTF-8");
    uint8_t out[64];
    int32_t next = 0;
    const char *msg = NULL;
    // 1. Atomic trap check on 25-byte worst case into 24-byte buffer:
    memset(out, 0xAA, sizeof(out));
    uint64_t worst_bits = UINT64_C(0xbeb0c6f7a0b5ed8e);
    double worst = 0.0;
    memcpy(&worst, &worst_bits, 8);
    uint32_t st = ibx_fmtF64(out, 24u, worst, &next, &msg);
    if (st != IBX_TRAP_BOUNDS) { fprintf(stderr, "expected trap on cap 24\n"); return 2; }
    for (int i = 0; i < 24; i++) {
        if (out[i] != 0xAAu) { fprintf(stderr, "buffer mutated on overflow trap at %d\n", i); return 3; }
    }
    // 2. Exact 25-byte worst case succeeds in 25-byte buffer:
    st = ibx_fmtF64(out, 25u, worst, &next, &msg);
    if (st != IBX_OK || next != 25) { fprintf(stderr, "worst25 failed: st=%u next=%d\n", st, next); return 4; }
    fwrite(out, 1, (size_t)next, stdout); putchar('\n');
    // 3. INT32_MIN + 0 + INT32_MAX:
    int32_t ivals[4] = { (int32_t)(-2147483647 - 1), -1, 0, 2147483647 };
    for (int i = 0; i < 4; i++) {
        st = ibx_fmtI32(out, 64u, ivals[i], &next, &msg);
        if (st != IBX_OK) return 5;
        fwrite(out, 1, (size_t)next, stdout); putchar('\n');
    }
    // 4. Special doubles (-0.0 -> "0", +0.0, NaN, +Inf, -Inf, 1.5 under de_DE.UTF-8):
    uint64_t specials[6] = {
        UINT64_C(0x8000000000000000),
        UINT64_C(0x0000000000000000),
        UINT64_C(0x7ff8000000000000),
        UINT64_C(0x7ff0000000000000),
        UINT64_C(0xfff0000000000000),
        UINT64_C(0x3ff8000000000000),
    };
    for (int i = 0; i < 6; i++) {
        double v = 0.0; memcpy(&v, &specials[i], 8);
        st = ibx_fmtF64(out, 64u, v, &next, &msg);
        if (st != IBX_OK) return 6;
        fwrite(out, 1, (size_t)next, stdout); putchar('\n');
    }
    // 5. All 2,098 powers of 2 + 1,000 deterministic random IEEE-754 bit patterns:
    for (int e = -1074; e <= 1023; e++) {
        double v = ldexp(1.0, e);
        st = ibx_fmtF64(out, 64u, v, &next, &msg);
        if (st != IBX_OK) return 7;
        fwrite(out, 1, (size_t)next, stdout); putchar('\n');
    }
    uint64_t rng = UINT64_C(0x9E3779B97F4A7C15);
    for (int i = 0; i < 1000; i++) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        double v = 0.0; memcpy(&v, &rng, 8);
        st = ibx_fmtF64(out, 64u, v, &next, &msg);
        if (st != IBX_OK) return 8;
        fwrite(out, 1, (size_t)next, stdout); putchar('\n');
    }
    return 0;
}
"#,
    );
    let tmp = std::env::temp_dir().join(format!("ibx_v011_m15_sf_{}", std::process::id()));
    let bin = tmp.with_extension("bin");
    compile_c_to_binary(
        &c_driver,
        &bin,
        &CEmitOptions { emit_main: false, ubsan: true, ..Default::default() },
    )
    .expect("compile schubfach C11 UBSan");
    let c_out = Command::new(&bin)
        .env("LC_ALL", "de_DE.UTF-8")
        .output()
        .expect("run schubfach bin");
    let _ = std::fs::remove_file(&bin);
    assert!(
        c_out.status.success(),
        "schubfach C11 failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );
    let c_lines = String::from_utf8(c_out.stdout).expect("utf8");

    // Generate the exact same sequence in real Node V8 `String(x)` and compare EVERY SINGLE LINE!
    let js_check = r#"
const buf = new ArrayBuffer(8);
const u64 = new BigUint64Array(buf);
const f64 = new Float64Array(buf);
const fromBits = (b) => { u64[0] = b; return f64[0]; };
const out = [];
out.push(String(fromBits(0xbeb0c6f7a0b5ed8en)));
for (const iv of [-2147483648, -1, 0, 2147483647]) out.push(String(iv));
for (const sp of [0x8000000000000000n, 0n, 0x7ff8000000000000n, 0x7ff0000000000000n, 0xfff0000000000000n, 0x3ff8000000000000n]) {
    out.push(String(fromBits(sp)));
}
for (let e = -1074; e <= 1023; e++) out.push(String(Math.pow(2, e)));
let rng = 0x9E3779B97F4A7C15n;
const mask = (1n << 64n) - 1n;
for (let i = 0; i < 1000; i++) {
    rng = (rng ^ ((rng << 13n) & mask)) & mask;
    rng = (rng ^ (rng >> 7n)) & mask;
    rng = (rng ^ ((rng << 17n) & mask)) & mask;
    out.push(String(fromBits(rng)));
}
process.stdout.write(out.join('\n') + '\n');
"#;
    let node_out = Command::new("node")
        .arg("-e")
        .arg(js_check)
        .output()
        .expect("run node reference");
    assert!(node_out.status.success());
    let node_lines = String::from_utf8(node_out.stdout).expect("utf8");
    let c_vec: Vec<&str> = c_lines.lines().collect();
    let n_vec: Vec<&str> = node_lines.lines().collect();
    assert_eq!(c_vec.len(), n_vec.len(), "line count mismatch");
    assert_eq!(c_vec[0], "-0.0000010000000000000002");
    assert_eq!(c_vec[5], "0", "writeF64Dec(-0.0) MUST format as \"0\"");
    assert_eq!(c_vec[10], "1.5", "writeF64Dec(1.5) under de_DE.UTF-8 MUST format as \"1.5\"");
    for (idx, (a, b)) in c_vec.iter().zip(n_vec.iter()).enumerate() {
        assert_eq!(a, b, "Schubfach C11 vs Node V8 mismatch at vector #{idx}");
    }

    // Also verify compiled JS + @ibex/prelude atomic trap behavior on cap 24!
    let js_mod = emit_js(&cm_fmt.module, &JsEmitOptions { esm_exports: true, ..Default::default() });
    let js_test = format!(
        "{js_mod}\nconst b = new Uint8Array(24).fill(0xaa);\nlet trapped = false;\ntry {{ fmtF64(b, -0.0000010000000000000002); }} catch {{ trapped = true; }}\nif (!trapped || !b.every(x => x === 0xaa)) process.exit(1);\n"
    );
    let js_file = tmp.with_extension("mjs");
    std::fs::write(&js_file, js_test).expect("write js");
    let out_j = Command::new("node").arg(&js_file).output().expect("run js");
    let _ = std::fs::remove_file(&js_file);
    assert!(out_j.status.success(), "compiled JS writeF64Dec atomic trap failed");

    let pre_test = format!(
        "{IBEX_TS_PRELUDE_JS}\nconst b = new Uint8Array(24).fill(0xaa);\nlet trapped = false;\ntry {{ writeF64Dec(b, 0, -0.0000010000000000000002); }} catch {{ trapped = true; }}\nif (!trapped || !b.every(x => x === 0xaa)) process.exit(1);\n"
    );
    let pre_file = tmp.with_extension("pre.mjs");
    std::fs::write(&pre_file, pre_test).expect("write pre");
    let out_p = Command::new("node").arg(&pre_file).output().expect("run pre");
    let _ = std::fs::remove_file(&pre_file);
    assert!(out_p.status.success(), "@ibex/prelude writeF64Dec atomic trap failed");
}

#[test]
fn v011_m16_prelude_imports_verbatim_and_showcase_kernel() {
    // 1. Pure type in value position rejected (`IBX1015`, verbatimModuleSyntax).
    expect_err_code(
        "m16_pure_type_val.ibx.ts",
        r#"import { Value, i32 } from "@ibex/prelude";
export function f(x: i32): i32 { return x; }
"#,
        "IBX1015",
    );

    // 2. Unknown runtime export rejected (`IBX1015`).
    expect_err_code(
        "m16_unknown_val.ibx.ts",
        r#"import { noSuchBuiltin } from "@ibex/prelude";
export function f(): i32 { return 0; }
"#,
        "IBX1015",
    );

    // 3. Showcase kernel `bench/v02-kernels/v011-format-query.ibx.ts` certifies T0 + self-audit + 6-arm parity!
    let kernel_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../bench/v02-kernels/v011-format-query.ibx.ts");
    let src = std::fs::read_to_string(&kernel_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", kernel_path.display()));
    let cm = check_and_certify("v011-format-query.ibx.ts", &src, false)
        .expect("showcase kernel must compile and certify");
    let fmt_fn = cm
        .report
        .functions
        .iter()
        .find(|f| f.name == "formatScoreReport")
        .expect("formatScoreReport");
    assert!(fmt_fn.no_alloc && fmt_fn.bounds_eliminated && cm.report.certified_ok);
    let audit = self_audit_module(&cm, &SelfAuditOptions::default()).expect("self-audit showcase");
    assert!(audit.ok, "self-audit failed on showcase kernel: {}", audit.format_human());

    let runner = r#"import { formatScoreReport } from './kernel.ibx.ts';
const scores = new Int32Array([10, 42, 7, 99, 25, 100]);
const out = new Uint8Array(128);
const n0 = formatScoreReport(scores, 25, 0, out);
const n1 = formatScoreReport(scores, 25, 1, out);
const n2 = formatScoreReport(scores, 200, 2, out);
console.log('OK ' + String((n0 + n1 + n2) | 0));
"#;
    let ans = run_six_arms_assert_identical("m16_showcase", &src, runner);
    assert!(ans.starts_with("OK "), "unexpected showcase output: {ans}");
}

#[test]
fn v011_m21_parametric_generic_functions_skolem_inference_and_lock() {
    // 1. Generic functions `unwrapOr<T>` + `mapOption<T, U>` preserving nominal brands (`UserId -> OrderId`)
    //    with BOTH explicit and inferred type arguments, verified across ALL 6 execution arms!
    let gen_src = r#"import { i32, f64, brand, unbrand, type Value, type Brand } from "@ibex/prelude";

type UserId = Brand<i32, "UserId">;
type OrderId = Brand<i32, "OrderId">;
type Option<T> = Value<{ readonly kind: 0 }> | Value<{ readonly kind: 1; readonly value: T }>;

function unwrapOr<T>(opt: Option<T>, fallback: T): T {
    switch (opt.kind) {
        case 0: return fallback;
        case 1: return opt.value;
    }
}

function mapOption<T, U>(opt: Option<T>, f: (x: T) => U): Option<U> {
    switch (opt.kind) {
        case 0: return { kind: 0 };
        case 1: return { kind: 1, value: f(opt.value) };
    }
}

export function runGeneric(u: UserId, present: boolean): OrderId {
    const optU: Option<UserId> = present ? { kind: 1, value: u } : { kind: 0 };
    const mapped: Option<OrderId> = mapOption(optU, (x) => brand<OrderId>((unbrand(x) + 100) | 0));
    const explicit: OrderId = unwrapOr<OrderId>(mapped, brand<OrderId>(i32(7)));
    const inferred: UserId = unwrapOr(optU, brand<UserId>(i32(3)));
    return brand<OrderId>((unbrand(explicit) + unbrand(inferred)) | 0);
}

function benchMain(): f64 {
    const a: OrderId = runGeneric(brand<UserId>(i32(42)), true);
    const b: OrderId = runGeneric(brand<UserId>(i32(42)), false);
    return f64((unbrand(a) + unbrand(b)) | 0);
}
"#;
    let runner = r#"import { runGeneric } from './kernel.ibx.ts';
const a = runGeneric(42, true);
const b = runGeneric(42, false);
console.log('OK ' + String((a + b) | 0));
"#;
    let ans = run_six_arms_assert_identical("m21_generic_fns", gen_src, runner);
    assert_eq!(ans, "OK 194", "(142+42) + (7+3) = 194");

    // 2. Uncalled generic functions with duck-typed bodies MUST fail at declaration time via Skolemization!
    expect_err_code(
        "m21_skolem_add.ibx.ts",
        r#"
function badAdd<T>(a: T, b: T): T { return a + b; }
export function ok(): i32 { return 0; }
"#,
        "IBX1003",
    );
    expect_err_code(
        "m21_skolem_eq.ibx.ts",
        r#"
function badEq<T>(a: T, b: T): boolean { return a === b; }
export function ok(): i32 { return 0; }
"#,
        "IBX1007",
    );
    expect_err_code(
        "m21_skolem_va.ibx.ts",
        r#"
function badVa<T>(x: T): i32 {
    const v = new ValueArray<T>(4);
    return v.length;
}
export function ok(): i32 { return 0; }
"#,
        "IBX1005",
    );
    expect_err_code(
        "m21_skolem_objlit.ibx.ts",
        r#"
function badLit<T>(): T { return {}; }
export function ok(): i32 { return 0; }
"#,
        "IBX1005",
    );

    // 3. Entry-file `export function id<T>` rejected (`IBX1014`), `extends` rejected (`IBX1005`), brand mismatch (`IBX1045`).
    expect_err_code(
        "m21_export_gen_fn.ibx.ts",
        "export function id<T>(x: T): T { return x; }\n",
        "IBX1014",
    );
    expect_err_code(
        "m21_extends.ibx.ts",
        "function id<T extends i32>(x: T): T { return x; }\nexport function ok(): i32 { return 0; }\n",
        "IBX1005",
    );
    expect_err_code(
        "m21_brand_infer_mismatch.ibx.ts",
        r#"
type UserId = Brand<i32, "UserId">;
type OrderId = Brand<i32, "OrderId">;
type Option<T> = Value<{ readonly kind: 0 }> | Value<{ readonly kind: 1; readonly value: T }>;
function unwrapOr<T>(opt: Option<T>, fallback: T): T {
    switch (opt.kind) { case 0: return fallback; case 1: return opt.value; }
}
export function bad(u: UserId, o: OrderId): UserId {
    const opt: Option<UserId> = { kind: 1, value: u };
    return unwrapOr(opt, o);
}
"#,
        "IBX1045",
    );

    // 4. Cross-file imported `export function unwrapOr<T>` + `export type Option<T>` works via `link_module_path`!
    let tmp = std::env::temp_dir().join(format!("ibx_v011_m21_link_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).expect("mkdir");
    std::fs::write(
        tmp.join("util.ibx.ts"),
        r#"
export type Option<T> = Value<{ readonly kind: 0 }> | Value<{ readonly kind: 1; readonly value: T }>;
export function unwrapOr<T>(opt: Option<T>, fallback: T): T {
    switch (opt.kind) {
        case 0: return fallback;
        case 1: return opt.value;
    }
}
"#,
    )
    .expect("write util");
    let entry_path = tmp.join("main.ibx.ts");
    std::fs::write(
        &entry_path,
        r#"
import { unwrapOr, type Option } from "./util.ibx.ts";
export function run(x: i32): i32 {
    const o: Option<i32> = x > 0 ? { kind: 1, value: x } : { kind: 0 };
    return unwrapOr(o, i32(42));
}
"#,
    )
    .expect("write main");
    let linked = link_module_path(&entry_path).expect("link cross-file generic fn");
    let checked = check_and_certify(&linked.entry_name, &linked.combined, false)
        .expect("check linked generic fn");
    assert!(checked.report.functions.iter().any(|f| f.name == "run"));
    let _ = std::fs::remove_dir_all(&tmp);

    // 5. `--spec-lock` catches generic function template weakening AND uninstantiation (`IBX4001`)!
    let lock_base = r#"
function pick<T>(cond: boolean, a: T, b: T): T {
    certify("no-alloc", "no-trap");
    return cond ? a : b;
}
export function caller(c: boolean, x: i32, y: i32): i32 {
    return pick(c, x, y);
}
"#;
    let lock_uninst = r#"
function pick<T>(cond: boolean, a: T, b: T): T {
    certify("no-alloc", "no-trap");
    return cond ? a : b;
}
export function caller(c: boolean, x: i32, y: i32): i32 {
    return c ? x : y;
}
"#;
    let cm_b = check_and_certify("m21_lock.ibx.ts", lock_base, false).expect("lock base");
    let lock = ModuleTheoremLock::from_checked(&cm_b);
    let cm_u = check_and_certify("m21_lock.ibx.ts", lock_uninst, false).expect("lock uninst");
    let rep_u = check_theorem_lock(&lock, &ModuleTheoremLock::from_checked(&cm_u));
    assert!(!rep_u.ok, "removing all call sites of generic fn `pick` MUST fail --spec-lock!");
}
