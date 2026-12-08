//! Integration tests for `LLP 0018.004` §2.2 (`ibex-compile --check-boundaries`).

use ibex_compile::{
    BoundaryCastScope, BoundaryType, CompileOptions, compile_file,
    compile_file_with_boundary_report, compile_source, compile_source_with_boundary_report,
};
use ibex_vm::{Vm, VmConfig};

fn run_ibc_default(ibc: Vec<u8>) -> Result<String, String> {
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    match vm.run_module(ibc) {
        Ok(ns) => {
            let atom = vm.try_intern_atom("default").unwrap();
            let def = ibex_vm::object::get_prop_result(&mut vm, ns, atom, None).unwrap_or(ns);
            Ok(vm.format_value_inert(def))
        }
        Err(e) => Err(e.to_string()),
    }
}

fn run_checked_async_module(src: &str) -> Result<String, String> {
    let wrapped = format!(
        "{src}\nexport let __outcome = 'PENDING';\nrun().then((v: any) => {{ __outcome = 'OK:' + String(v); }}, (e: any) => {{ __outcome = 'ERR:' + String(e); }});\n"
    );
    let opts = CompileOptions {
        is_typescript: true,
        filename: "async_boundary.ts".into(),
        return_module_namespace: true,
        check_boundaries: true,
        ..CompileOptions::default()
    };
    let (ibc, _) = compile_source_with_boundary_report(&wrapped, &opts).expect("compile");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let ns = vm.run_module(ibc).map_err(|e| e.to_string())?;
    vm.drain_microtasks().map_err(|e| e.to_string())?;
    let atom = vm.try_intern_atom("__outcome").unwrap();
    let val = ibex_vm::object::get_prop_result(&mut vm, ns, atom, None).unwrap_or(ns);
    let text = vm.format_value_inert(val);
    if let Some(err) = text.strip_prefix("ERR:") {
        Err(err.to_owned())
    } else if let Some(ok) = text.strip_prefix("OK:") {
        Ok(ok.to_owned())
    } else {
        Err(format!("unexpected async outcome: {text}"))
    }
}

fn run_checked_module(
    src: &str,
    scope: BoundaryCastScope,
) -> (Result<String, String>, ibex_compile::BoundaryReport) {
    let opts = CompileOptions {
        is_typescript: true,
        filename: "boundary.ts".into(),
        return_module_namespace: true,
        check_boundaries: true,
        boundary_cast_scope: scope,
        ..CompileOptions::default()
    };
    let (ibc, report) =
        compile_source_with_boundary_report(src, &opts).expect("compile must succeed");
    (run_ibc_default(ibc), report)
}

#[test]
fn non_null_assertion_catches_member_and_call_receivers_and_allows_falsy_values() {
    // 1. `resp.data!.x` must throw BoundaryTruthError [non-null] with exact file:line:col!
    let src_member = r#"
const resp: { data?: { x: number } } = {};
export default resp.data!.x;
"#;
    let (res, rep) = run_checked_module(src_member, BoundaryCastScope::TrustBoundaries);
    assert!(rep.instrumented_non_null >= 1);
    let err = res.expect_err("nullish resp.data! must throw");
    assert!(
        err.contains("BoundaryTruthError [non-null]") && err.contains("boundary.ts:3:"),
        "unexpected error: {err}"
    );

    // 2. `fn!()` must throw BoundaryTruthError [non-null]!
    let src_call = r#"
const fn: (() => number) | null = null;
export default fn!();
"#;
    let (res2, _) = run_checked_module(src_call, BoundaryCastScope::TrustBoundaries);
    let err2 = res2.expect_err("null fn!() must throw");
    assert!(
        err2.contains("BoundaryTruthError [non-null]") && err2.contains("boundary.ts:3:"),
        "unexpected error: {err2}"
    );

    // 3. Falsy non-nullish values (0, "", false) must PASS `x!` cleanly!
    let src_falsy = r#"
const a: number | null = 0;
const b: string | undefined = "";
const c: boolean | null = false;
export default (a! === 0 && b! === "" && c! === false);
"#;
    let (res3, _) = run_checked_module(src_falsy, BoundaryCastScope::TrustBoundaries);
    assert_eq!(res3.as_deref(), Ok("true"));
}

#[test]
fn json_parse_trust_boundary_cast_and_discriminated_unions() {
    let src_bad = r#"
interface User {
    id: number;
    email: string;
    role?: "admin" | "member";
}
const raw = '{"id":"oops","email":"a@b.com"}';
const u = JSON.parse(raw) as User;
export default u.id;
"#;
    let (res, rep) = run_checked_module(src_bad, BoundaryCastScope::TrustBoundaries);
    assert_eq!(rep.instrumented_casts, 1);
    let err = res.expect_err("mismatched JSON.parse as User must throw");
    assert!(
        err.contains("BoundaryTruthError") && err.contains("$.id") && err.contains("expected number"),
        "expected $.id error, got: {err}"
    );

    let src_ok = r#"
type ResultVal = { kind: "ok"; value: number } | { kind: "err"; msg: string };
const r1 = JSON.parse('{"kind":"ok","value":42}') as ResultVal;
const r2 = JSON.parse('{"kind":"err","msg":"boom"}') as ResultVal;
export default r1.kind === "ok" && r2.kind === "err";
"#;
    let (res_ok, _) = run_checked_module(src_ok, BoundaryCastScope::TrustBoundaries);
    assert_eq!(res_ok.as_deref(), Ok("true"));
}

#[test]
fn ts_faithful_no_false_positives_for_empty_acc_nan_and_readonly_caller_mutation() {
    let src = r#"
interface Config {
    limit: number;
}
export function readLimit(cfg: Readonly<Config>): number {
    return cfg.limit;
}
// 1. Empty-literal accumulator idiom `{} as Config` must NOT throw.
const acc = {} as Config;
acc.limit = 10;
// 2. `NaN` is a valid TS `number` (`typeof NaN === "number"`).
const n = Number("bad") as number;
// 3. Calling a `Readonly<Config>` function must NEVER freeze the caller's object!
const c: Config = { limit: 5 };
const v = readLimit(c);
c.limit = 99;
export default (v === 5 && c.limit === 99 && Number.isNaN(n) && acc.limit === 10);
"#;
    let (res, rep) = run_checked_module(src, BoundaryCastScope::AllConcrete);
    assert_eq!(res.as_deref(), Ok("true"), "got {:?}", res);
    assert_eq!(rep.instrumented_params, 1);
    assert_eq!(rep.instrumented_returns, 1);
}

#[test]
fn complex_generic_and_imported_types_are_honestly_reported_unchecked_and_default_is_byte_identical() {
    let src = r#"
type Box<T> = { v: T };
export function wrap(x: Box<number>, ext: ExternalType): number {
    const k = JSON.parse('{"v":1}') as Box<number>;
    return (k.v as number) + (x ? 1 : 0) + (ext ? 0 : 0);
}
export default 1;
"#;
    let opts_default = CompileOptions {
        is_typescript: true,
        filename: "unchecked.ts".into(),
        ..CompileOptions::default()
    };
    let a = compile_source(src, &opts_default).unwrap();
    let b = compile_source(src, &opts_default).unwrap();
    assert_eq!(a, b, "default compilation must be deterministic & unaffected");

    let (_, rep) = compile_source_with_boundary_report(src, &opts_default).unwrap();
    assert!(
        rep.unchecked.iter().any(|u| u.type_name == "Box"),
        "generic Box<number> must appear in unchecked report: {:?}",
        rep.unchecked
    );
    assert!(
        rep.unchecked.iter().any(|u| u.type_name == "ExternalType"),
        "external ExternalType must appear in unchecked report: {:?}",
        rep.unchecked
    );
}

#[test]
fn finding_1_compile_file_and_multi_file_mts_preserve_boundary_checks_and_report() {
    let dir = std::env::temp_dir().join(format!("ibex-boundary-f1-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    struct Cleanup(std::path::PathBuf);
    impl Drop for Cleanup {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    let _cleanup = Cleanup(dir.clone());

    let dep = dir.join("dep.ts");
    std::fs::write(
        &dep,
        "export function doubleNum(x: number): number { return x * 2; }\n",
    )
    .unwrap();
    let entry = dir.join("entry.mts");
    std::fs::write(
        &entry,
        "import { doubleNum } from './dep.ts';\nconst bad: any = 'oops';\nexport default doubleNum(bad);\n",
    )
    .unwrap();

    let opts = CompileOptions {
        return_module_namespace: true,
        check_boundaries: true,
        ..CompileOptions::default()
    };
    let (ibc, rep) = compile_file_with_boundary_report(&entry, &opts).unwrap();
    assert_eq!(rep.instrumented_params, 1, "dep param must be instrumented");
    assert_eq!(rep.instrumented_returns, 1, "dep return must be instrumented");
    assert!(
        rep.exported_signatures.iter().any(|s| s.name == "doubleNum"),
        "aggregated report must include dep exported signature: {:?}",
        rep.exported_signatures
    );
    let err = run_ibc_default(ibc).expect_err("dep param boundary check must trigger");
    assert!(
        err.contains("BoundaryTruthError [param x]"),
        "unexpected error: {err}"
    );

    // Single-file `.mts` via `compile_file` (without report helper) must ALSO enforce checks.
    let single_mts = dir.join("single.mts");
    std::fs::write(
        &single_mts,
        "const v: number | null = null;\nexport default v!;\n",
    )
    .unwrap();
    let ibc2 = compile_file(&single_mts, &opts).unwrap();
    let err2 = run_ibc_default(ibc2).expect_err(".mts non-null check must trigger");
    assert!(
        err2.contains("BoundaryTruthError [non-null]"),
        "unexpected error: {err2}"
    );
}

#[test]
fn finding_2_generic_type_params_and_local_type_shadowing_do_not_match_outer_types() {
    let src = r#"
interface Item { id: number; }
type Data = { count: number };

export function idFn<Item>(x: Item): Item {
    const parsed = JSON.parse('"hello"') as Item;
    return parsed ? x : x;
}

export const arrowId = <Data>(x: Data): Data => x;

export function localShadow(outer: Item): number {
    type Data = { label: string };
    interface Item { name: string; }
    const d = JSON.parse('{"label":"ok"}') as Data;
    const i = JSON.parse('{"name":"ok"}') as Item;
    const inner = () => JSON.parse('{"label":"nested"}') as Data;
    return outer.id + d.label.length + i.name.length + inner().label.length;
}

class Box<Item> {
    val: Item = JSON.parse('"field"') as Item;
    read(): Item {
        return JSON.parse('"method"') as Item;
    }
}

const b = new Box<string>();
export default (
    idFn<string>("abc") === "abc"
    && arrowId<string>("xyz") === "xyz"
    && localShadow({ id: 1 }) === 11
    && b.val === "field"
    && b.read() === "method"
);
"#;
    let (res, rep) = run_checked_module(src, BoundaryCastScope::TrustBoundaries);
    assert_eq!(res.as_deref(), Ok("true"), "got {:?}", res);
    assert!(
        rep.unchecked.iter().any(|u| u.type_name == "Item"),
        "shadowed Item must be recorded unchecked: {:?}",
        rep.unchecked
    );
    assert!(
        rep.unchecked.iter().any(|u| u.type_name == "Data"),
        "shadowed Data must be recorded unchecked: {:?}",
        rep.unchecked
    );
    let id_sig = rep
        .exported_signatures
        .iter()
        .find(|s| s.name == "idFn")
        .expect("idFn signature");
    assert_eq!(id_sig.params, vec![("x".into(), None)]);
    assert_eq!(id_sig.return_type, None);

    // Outer `Item` on `localShadow`'s parameter MUST still be enforced!
    let src_bad_outer = r#"
interface Item { id: number; }
export function localShadow(outer: Item): number {
    interface Item { name: string; }
    return outer.id;
}
export default localShadow({ id: "bad" } as any);
"#;
    let (res_bad, _) = run_checked_module(src_bad_outer, BoundaryCastScope::TrustBoundaries);
    let err = res_bad.expect_err("outer param Item must still check");
    assert!(
        err.contains("BoundaryTruthError [param outer]") && err.contains("outer.id"),
        "unexpected error: {err}"
    );
}

#[test]
fn finding_3_empty_object_type_matches_non_nullish_and_void_is_ignored() {
    let src_ok = r#"
interface Empty {}
export function acceptNonNullish(x: {}): {} { return x; }
export function acceptEmptyIface(x: Empty): Empty { return x; }
export function notify(cb: () => void): void { return cb(); }
const n = notify(() => 42);
export default (
    acceptNonNullish(42) === 42
    && acceptNonNullish("hi") === "hi"
    && acceptNonNullish(false) === false
    && acceptEmptyIface(99) === 99
    && acceptEmptyIface("ok") === "ok"
    && n === 42
);
"#;
    let (res, _) = run_checked_module(src_ok, BoundaryCastScope::AllConcrete);
    assert_eq!(res.as_deref(), Ok("true"), "got {:?}", res);

    for bad in ["null", "undefined"] {
        let src_bad = format!(
            "export function f(x: {{}}): {{}} {{ return x; }}\nexport default f({bad} as any);\n"
        );
        let (r, _) = run_checked_module(&src_bad, BoundaryCastScope::TrustBoundaries);
        let err = r.expect_err("{bad} must fail {} check");
        assert!(
            err.contains("BoundaryTruthError [param x]") && err.contains("expected {}"),
            "unexpected error for {bad}: {err}"
        );
    }
}

#[test]
fn finding_4_exported_leaf_functions_are_not_inlined_past_boundary_checks() {
    let src_param = r#"
export function add1(x: number): number { return x + 1; }
export default add1("oops" as any);
"#;
    let (res, _) = run_checked_module(src_param, BoundaryCastScope::TrustBoundaries);
    let err = res.expect_err("inlinable exported leaf param check must fire");
    assert!(
        err.contains("BoundaryTruthError [param x]"),
        "unexpected error: {err}"
    );

    let src_ret = r#"
export function badLeaf(x: number): number { return ("nope" as any); }
export default badLeaf(1);
"#;
    let (res2, _) = run_checked_module(src_ret, BoundaryCastScope::TrustBoundaries);
    let err2 = res2.expect_err("inlinable exported leaf return check must fire");
    assert!(
        err2.contains("BoundaryTruthError [return value]"),
        "unexpected error: {err2}"
    );
}

#[test]
fn finding_5_return_check_runs_outside_try_catch_finally_and_on_fallthrough() {
    // 1. `try { return bad } catch { return 0 }` MUST NOT catch BoundaryTruthError!
    let src_try_catch = r#"
export function leaky(): number {
    try {
        return ("bad" as any);
    } catch {
        return 0;
    }
}
export default leaky();
"#;
    let (r1, _) = run_checked_module(src_try_catch, BoundaryCastScope::TrustBoundaries);
    let e1 = r1.expect_err("catch must not swallow return boundary error");
    assert!(
        e1.contains("BoundaryTruthError [return value]"),
        "unexpected error: {e1}"
    );

    // 2. `finally` runs before epilogue; overriding with valid return passes!
    let src_finally_override = r#"
let finRan = false;
export function fixedInFinally(): number {
    try {
        return ("bad" as any);
    } finally {
        finRan = true;
        return 42;
    }
}
export default (fixedInFinally() === 42 && finRan);
"#;
    let (r2, _) = run_checked_module(src_finally_override, BoundaryCastScope::TrustBoundaries);
    assert_eq!(r2.as_deref(), Ok("true"), "got {:?}", r2);

    // 3. `finally` without override runs, then epilogue throws outside outer catch!
    let src_nested = r#"
let finRan = false;
export function nested(): number {
    try {
        try {
            return ("bad" as any);
        } finally {
            finRan = true;
        }
    } catch {
        return 0;
    }
}
let caught = "";
try {
    nested();
} catch (e: any) {
    caught = String(e);
}
export default (finRan && caught.indexOf("BoundaryTruthError [return value]") >= 0);
"#;
    let (r3, _) = run_checked_module(src_nested, BoundaryCastScope::TrustBoundaries);
    assert_eq!(r3.as_deref(), Ok("true"), "got {:?}", r3);

    // 4. Implicit fallthrough (`RetUndef`) must check the return boundary!
    let src_fallthrough = r#"
export function maybe(ok: boolean): number {
    if (ok) return 1;
}
export default maybe(false);
"#;
    let (r4, _) = run_checked_module(src_fallthrough, BoundaryCastScope::TrustBoundaries);
    let e4 = r4.expect_err("fallthrough undefined must fail number return check");
    assert!(
        e4.contains("BoundaryTruthError [return value]"),
        "unexpected error: {e4}"
    );
}

#[test]
fn finding_6_wrappers_on_calls_optional_chains_super_constant_folding_and_updates() {
    // 1. `fn!?.()`, `((fn!))?.()`, `a?.b!?.()`, `obj.cb!()`, `fn!(...xs)`, `super[k]!?.x`
    let cases = [
        ("fn!?.()", "const fn: (() => number) | null = null; export default fn!?.();"),
        ("((fn!))?.()", "const fn: (() => number) | null = null; export default ((fn!))?.();"),
        ("a?.b!?.()", "const a: { b: (() => number) | null } | null = { b: null }; export default a?.b!?.();"),
        ("obj.cb!()", "const obj: { cb: (() => number) | null } = { cb: null }; export default obj.cb!();"),
        ("fn!(...xs)", "const fn: ((...a: number[]) => number) | null = null; const xs = [1, 2]; export default fn!(...xs);"),
        ("obj.cb!(...xs)", "const obj: { cb: ((...a: number[]) => number) | null } = { cb: null }; const xs = [1]; export default obj.cb!(...xs);"),
        (
            "super[k]!?.x",
            "class Base { m: { x: number } | null = null; }\nclass Sub extends Base { run() { const k = 'm'; return (super[k] as any)!?.x; } }\nexport default new Sub().run();",
        ),
        ("if (null!) {}", "if (null!) {} export default 1;"),
        ("while (null!) {}", "while (null!) { break; } export default 1;"),
        ("x!++", "let x: number | null = null; x!++; export default x;"),
        ("x! += 1", "let x: number | null = null; x! += 1; export default x;"),
        ("obj.n! += 1", "const obj: { n: number | undefined } = { n: undefined }; obj.n! += 1; export default obj.n;"),
    ];
    for (label, src) in cases {
        let (res, _) = run_checked_module(src, BoundaryCastScope::TrustBoundaries);
        let err = res.expect_err(&format!("{label} must throw BoundaryTruthError"));
        assert!(
            err.contains("BoundaryTruthError [non-null]"),
            "{label} unexpected error: {err}"
        );
    }

    // 2. Constant folding disabled for `1 as string` under AllConcrete (direct, if, obj, arr).
    for (label, src) in [
        ("direct 1 as string", "export default (1 as string);"),
        ("if (1 as string)", "if (1 as string) {} export default 1;"),
        ("obj literal", "export default ({ a: 1 as string }).a;"),
        ("arr literal", "export default ([1 as string, 2])[0];"),
    ] {
        let (res, _) = run_checked_module(src, BoundaryCastScope::AllConcrete);
        let err = res.expect_err(&format!("{label} must throw under AllConcrete"));
        assert!(
            err.contains("BoundaryTruthError [as string]"),
            "{label} unexpected error: {err}"
        );
    }

    // 3. Valid `obj.cb!()`, `a?.b!?.()` short-circuit when `a == null`, and `x!++` on 0.
    let src_valid = r#"
const obj = { v: 7, cb() { return this.v; }, add(...xs: number[]) { return this.v + xs[0]; } };
const nil: { b: (() => number) | null } | null = null;
let n: number | null = 0;
const prev = n!++;
n! += 4;
export default (obj.cb!() === 7 && obj.add!(...[3]) === 10 && nil?.b!?.() === undefined && prev === 0 && n === 5);
"#;
    let (res_ok, _) = run_checked_module(src_valid, BoundaryCastScope::TrustBoundaries);
    assert_eq!(res_ok.as_deref(), Ok("true"), "got {:?}", res_ok);

    // 4. Resumable `fn!(await x)`, `a?.b!?.(await x)`, and `x! += await y`!
    for (label, src) in [
        (
            "fn!(await x)",
            "async function run() { const fn: ((n: number) => number) | null = null; return fn!(await Promise.resolve(1)); }",
        ),
        (
            "a?.b!?.(await x)",
            "async function run() { const a: { b: ((n: number) => number) | null } = { b: null }; return a?.b!?.(await Promise.resolve(1)); }",
        ),
        (
            "x! += await y",
            "async function run() { let x: number | null = null; x! += await Promise.resolve(1); return x; }",
        ),
    ] {
        let err = run_checked_async_module(src).expect_err(&format!("{label} must reject"));
        assert!(
            err.contains("BoundaryTruthError [non-null]"),
            "{label} unexpected error: {err}"
        );
    }
}

#[test]
fn finding_7_unspoofable_type_error_and_fast_array_builtins() {
    let run_unlocked = |src: &str| -> Result<String, String> {
        let opts = CompileOptions {
            is_typescript: true,
            filename: "spoof.ts".into(),
            return_module_namespace: true,
            check_boundaries: true,
            ..CompileOptions::default()
        };
        let (ibc, _) = compile_source_with_boundary_report(src, &opts).unwrap();
        let mut vm = Vm::new(VmConfig {
            lockdown: false,
            ..VmConfig::default()
        })
        .expect("vm");
        match vm.run_module(ibc) {
            Ok(ns) => {
                let atom = vm.try_intern_atom("default").unwrap();
                let def = ibex_vm::object::get_prop_result(&mut vm, ns, atom, None).unwrap_or(ns);
                Ok(vm.format_value_inert(def))
            }
            Err(e) => Err(e.to_string()),
        }
    };

    // 1. Poisoned `globalThis.TypeError` must NOT suppress `InternalThrowTypeError` (404)!
    let src_poison_err = r#"
(globalThis as any).TypeError = function Fake() { return { fake: true }; };
const x: number | null = null;
export default x!;
"#;
    let e1 = run_unlocked(src_poison_err)
        .expect_err("poisoned TypeError must not suppress BoundaryTruthError");
    assert!(
        e1.contains("TypeError") && e1.contains("BoundaryTruthError [non-null]"),
        "unexpected error: {e1}"
    );

    // 2. Poisoned `Array.isArray = () => false` must NOT break fast-array detection (`IsFastArray` 408)!
    let src_poison_arr_ok = r#"
(globalThis as any).Array = { isArray: () => false };
export function sum(xs: number[]): number { return xs[0] + xs[1]; }
export default sum([10, 20]);
"#;
    let r2 = run_unlocked(src_poison_arr_ok);
    assert_eq!(r2.as_deref(), Ok("30"), "got {:?}", r2);

    // 3. Plain object check must STILL reject real arrays even when `Array.isArray = () => false`!
    let src_poison_obj = r#"
(globalThis as any).Array = { isArray: () => false };
export function needObj(o: { a: number }): number { return o.a; }
export default needObj([1] as any);
"#;
    let e3 = run_unlocked(src_poison_obj).expect_err("array must still fail plain object check");
    assert!(
        e3.contains("BoundaryTruthError [param o]") && e3.contains("expected object"),
        "unexpected error: {e3}"
    );

    // 4. Array subclass fallback must still pass `number[]` when `Array.isArray` is intact.
    let src_subclass = r#"
class MyArr extends Array {}
const a = new MyArr();
a.push(1, 2);
export function take(xs: number[]): number { return xs.length; }
export default take(a as any);
"#;
    let (r4, _) = run_checked_module(src_subclass, BoundaryCastScope::TrustBoundaries);
    assert_eq!(r4.as_deref(), Ok("2"), "got {:?}", r4);

    // 5. Verify bytecode uses `CallBuiltin` 404/408 and burns 0 IC slots for array check!
    let opts = CompileOptions {
        is_typescript: true,
        filename: "ic.ts".into(),
        return_module_namespace: true,
        check_boundaries: true,
        ..CompileOptions::default()
    };
    let (ibc, _) = compile_source_with_boundary_report(
        "export function sum(xs: number[]): number { return xs.length; }\n",
        &opts,
    )
    .unwrap();
    let view = ibex_bc::verify_module_header(&ibc).unwrap();
    let dis = ibex_bc::disassemble_module(&view);
    assert!(
        dis.contains("ThrowError") || dis.contains("#404") || dis.contains("404"),
        "expected ThrowError / InternalThrowTypeError 404 in:\n{dis}"
    );
    assert!(dis.contains("#408") || dis.contains("408"), "expected IsFastArray 408 in:\n{dis}");
    let sum_meta = (0..view.header.num_functions)
        .filter_map(|id| view.function_meta(id))
        .find(|m| view.string_entry(m.name_str).is_some_and(|s| s.raw == b"sum"))
        .expect("sum function meta");
    assert_eq!(
        sum_meta.num_ics, 0,
        "array boundary check + error throw must burn 0 IC slots, got {}",
        sum_meta.num_ics
    );
}

#[test]
fn finding_8_interface_merging_any_override_rest_params_separated_exports_and_signatures() {
    // 1. Declaration merging keeps ALL fields.
    let src_merge_bad = r#"
interface User { a: string; }
interface User { b: number; }
export function check(u: User): number { return u.b; }
export default check({ a: "ok", b: "bad" } as any);
"#;
    let (r1, _) = run_checked_module(src_merge_bad, BoundaryCastScope::TrustBoundaries);
    let e1 = r1.expect_err("merged interface second declaration field must be checked");
    assert!(
        e1.contains("u.b") && e1.contains("expected number"),
        "unexpected error: {e1}"
    );

    // 2. Derived `any` override relaxes base field while keeping sibling fields strict.
    let src_override_ok = r#"
interface Base { x: number; y: string; }
interface Sub extends Base { x: any; }
export function useSub(s: Sub): string { return s.y; }
export default useSub({ x: "not-a-number", y: "ok" });
"#;
    let (r2, _) = run_checked_module(src_override_ok, BoundaryCastScope::TrustBoundaries);
    assert_eq!(r2.as_deref(), Ok("ok"), "got {:?}", r2);

    let src_override_bad_y = r#"
interface Base { x: number; y: string; }
interface Sub extends Base { x: any; }
export function useSub(s: Sub): string { return s.y; }
export default useSub({ x: "anything", y: 123 } as any);
"#;
    let (r3, _) = run_checked_module(src_override_bad_y, BoundaryCastScope::TrustBoundaries);
    let e3 = r3.expect_err("non-overridden sibling field y must remain checked");
    assert!(
        e3.contains("s.y") && e3.contains("expected string"),
        "unexpected error: {e3}"
    );

    // 3. Rest params `...xs: number[]` are instrumented.
    let src_rest_bad = r#"
export function sum(...xs: number[]): number {
    let t = 0;
    for (const x of xs) t += x;
    return t;
}
export default sum(1, 2, ("bad" as any));
"#;
    let (r4, _) = run_checked_module(src_rest_bad, BoundaryCastScope::TrustBoundaries);
    let e4 = r4.expect_err("rest param element mismatch must throw");
    assert!(
        e4.contains("BoundaryTruthError [param ...xs]"),
        "unexpected error: {e4}"
    );

    // 4. `export { f }` and `export default f` are recognized as exported units.
    let src_named_export = r#"
function f(x: number): number { return x + 1; }
export { f };
export default f("bad" as any);
"#;
    let (r5, _) = run_checked_module(src_named_export, BoundaryCastScope::TrustBoundaries);
    let e5 = r5.expect_err("export { f } must instrument f");
    assert!(
        e5.contains("BoundaryTruthError [param x]"),
        "unexpected error: {e5}"
    );

    let src_default_export = r#"
function g(x: number): number { return x + 1; }
export default g;
g("bad" as any);
"#;
    let (r6, _) = run_checked_module(src_default_export, BoundaryCastScope::TrustBoundaries);
    let e6 = r6.expect_err("export default g must instrument g");
    assert!(
        e6.contains("BoundaryTruthError [param x]"),
        "unexpected error: {e6}"
    );

    // 5. `exported_signatures`: no overload duplicates, includes `optional`, includes arrows/fn-exprs.
    let src_sigs = r#"
export function ov(x: number): number;
export function ov(x: string): string;
export function ov(x: number | string): number | string { return x; }
export function withOpt(a: number, b?: string): number { return a + (b ? b.length : 0); }
export const arrowFn = (n: number): number => n * 2;
export const exprFn = function(s: string): string { return s; };
"#;
    let opts = CompileOptions {
        is_typescript: true,
        filename: "sigs.ts".into(),
        return_module_namespace: true,
        check_boundaries: true,
        ..CompileOptions::default()
    };
    let (_, rep) = compile_source_with_boundary_report(src_sigs, &opts).unwrap();
    let ov_count = rep
        .exported_signatures
        .iter()
        .filter(|s| s.name == "ov")
        .count();
    assert_eq!(ov_count, 1, "overload signatures must not duplicate: {:?}", rep.exported_signatures);
    let opt_sig = rep
        .exported_signatures
        .iter()
        .find(|s| s.name == "withOpt")
        .expect("withOpt signature");
    assert_eq!(
        opt_sig.params,
        vec![
            ("a".into(), Some(BoundaryType::Number)),
            (
                "b".into(),
                Some(BoundaryType::Union(vec![
                    BoundaryType::String,
                    BoundaryType::Undefined
                ]))
            ),
        ]
    );
    let arrow_sig = rep
        .exported_signatures
        .iter()
        .find(|s| s.name == "arrowFn")
        .expect("arrowFn signature must be included");
    assert_eq!(arrow_sig.params, vec![("n".into(), Some(BoundaryType::Number))]);
    assert_eq!(arrow_sig.return_type, Some(BoundaryType::Number));
    let expr_sig = rep
        .exported_signatures
        .iter()
        .find(|s| s.name == "exprFn")
        .expect("exprFn signature must be included");
    assert_eq!(expr_sig.params, vec![("s".into(), Some(BoundaryType::String))]);
    assert_eq!(expr_sig.return_type, Some(BoundaryType::String));
}
