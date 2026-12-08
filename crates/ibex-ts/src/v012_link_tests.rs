//! LLP 0020.010 M0 verification: ESM-scoped module linking, `IBX1024`/`IBX1025`/`IBX1026`,
//! aliased imports, canonical exported-boundary POD names, target-aware dead-item pruning,
//! and `--spec-lock` stability across unrelated imports.

use std::path::PathBuf;

use crate::dead_prune::{PruneRoots, prune_dead_items};
use crate::{
    CEmitOptions, JsEmitOptions, ModuleTheoremLock, check_and_certify, check_and_certify_path,
    check_theorem_lock, compile_c_to_binary, emit_c, emit_h, emit_js,
};

fn tmp_link_dir(tag: &str) -> PathBuf {
    let d = std::env::temp_dir().join(format!("ibx_v012_link_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).expect("mkdir");
    d
}

#[test]
fn v012_esm_module_isolation_aliases_and_boundary_ffi() {
    let dir = tmp_link_dir("iso");

    // Two modules with colliding private `helper()`, colliding private `State`, colliding `SCALE`,
    // and exported generic `Box<T>` + `Point` crossing the entry ABI boundary.
    std::fs::write(
        dir.join("mod_a.ibx.ts"),
        r#"
type State = Value<{ readonly x: i32 }>;
const SCALE: i32 = 10;
function helper(v: i32): i32 {
    const s: State = { x: v };
    return (s.x * SCALE + 1) | 0;
}
export type Point = Value<{ readonly x: i32; readonly y: i32 }>;
export type Box<T> = Value<{ readonly val: T }>;
export function compute(v: i32): i32 {
    return helper(v);
}
export function unusedImportedHelper(v: i32): i32 {
    return (v * 999) | 0;
}
export function unusedGeneric<T>(x: T): T {
    return x;
}
"#,
    )
    .unwrap();

    std::fs::write(
        dir.join("mod_b.ibx.ts"),
        r#"
type State = Value<{ readonly x: i32; readonly y: i32 }>;
const SCALE: i32 = 100;
function helper(v: i32): i32 {
    const s: State = { x: v, y: 2 };
    return (s.x * SCALE + s.y) | 0;
}
export function compute(v: i32): i32 {
    // Local variable shadowing `helper` must not corrupt top-level rewrite.
    const base: i32 = helper(v);
    {
        const helper: i32 = 7;
        return (base + helper) | 0;
    }
}
"#,
    )
    .unwrap();

    let entry = dir.join("entry.ibx.ts");
    std::fs::write(
        &entry,
        r#"
import { compute as calcA, type Point, type Box as BoxA } from "./mod_a.ibx.ts";
import { compute as calcB } from "./mod_b.ibx.ts";

export function combine(p: Point): Point {
    const b: BoxA<i32> = { val: calcA(p.x) };
    const nx: i32 = b.val;
    const ny: i32 = calcB(p.y);
    return { x: nx, y: ny };
}

function benchMain(): i32 {
    const r: Point = combine({ x: 3, y: 4 });
    return (r.x + r.y) | 0;
}
"#,
    )
    .unwrap();

    let checked = check_and_certify_path(&entry, false).expect("linked module must certify");
    // Entry `benchMain` retained under EntryAll; unused imported functions & templates pruned!
    assert!(
        checked.module.functions.iter().any(|f| f.name == "benchMain"),
        "EntryAll must retain entry benchMain"
    );
    assert!(
        !checked
            .module
            .functions
            .iter()
            .any(|f| f.name.ends_with("unusedImportedHelper")),
        "EntryAll must prune unused imported functions"
    );
    assert!(
        !checked
            .module
            .template_specs
            .iter()
            .any(|t| t.name.ends_with("unusedGeneric")),
        "EntryAll must prune unused imported generic templates"
    );

    // Emitted C header must have canonical `Point` (not `ibxm_..._Point`) and ZERO `__` identifiers!
    let c_hdr = emit_h(&checked.module, "");
    let c_src = emit_c(
        &checked.module,
        &CEmitOptions {
            emit_main: true,
            ..Default::default()
        },
    );
    assert!(
        c_hdr.contains("IbxS_Point"),
        "exported boundary struct must use canonical public name Point:\n{c_hdr}"
    );
    for tok in c_hdr.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if tok.starts_with("IbxS_") || tok.starts_with("ibx_") || tok.starts_with("IBX_S_") {
            assert!(
                !tok.contains("__"),
                "emitted C identifier `{tok}` must contain zero C++17-reserved `__`"
            );
        }
    }
    for tok in c_src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        if tok.starts_with("IbxS_") || tok.starts_with("ibx_impl_") {
            assert!(
                !tok.contains("__"),
                "emitted C impl identifier `{tok}` must contain zero C++17-reserved `__`"
            );
        }
    }

    // Compile and run C11 binary + JS and assert exact match:
    // calcA(3) = 3 * 10 + 1 = 31; calcB(4) = 4 * 100 + 2 + 7 = 409; sum = 440.
    let bin = dir.join("iso_bin");
    compile_c_to_binary(&c_src, &bin, &CEmitOptions::default()).expect("compile C11");
    let c_out = std::process::Command::new(&bin).output().expect("run C11");
    assert!(c_out.status.success());
    let c_stdout = String::from_utf8_lossy(&c_out.stdout).trim().to_owned();
    assert_eq!(c_stdout, "OK 440", "C11 benchMain output must be OK 440");

    let js = emit_js(
        &checked.module,
        &JsEmitOptions {
            emit_runner: true,
            ..Default::default()
        },
    );
    let js_path = dir.join("iso.mjs");
    std::fs::write(&js_path, &js).unwrap();
    let js_out = std::process::Command::new("node")
        .arg(&js_path)
        .output()
        .expect("run JS");
    assert!(js_out.status.success());
    assert_eq!(String::from_utf8_lossy(&js_out.stdout).trim(), "OK 440");

    // ExportsOnly prunes `benchMain` cleanly while retaining `combine` + its transitive callees!
    let mut lib_mod = checked.module.clone();
    prune_dead_items(&mut lib_mod, PruneRoots::ExportsOnly);
    assert!(lib_mod.functions.iter().any(|f| f.name == "combine"));
    assert!(!lib_mod.functions.iter().any(|f| f.name == "benchMain"));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v012_esm_w1_rejections_ibx1024_ibx1025_ibx1026_and_spec_lock_stability() {
    let dir = tmp_link_dir("w1");

    // 1. IBX1025 on standalone single-file user `ibxm_` identifier.
    let e_single = check_and_certify(
        "bad.ibx.ts",
        "export function ibxm_foo(x: i32): i32 { return x; }\n",
        false,
    )
    .unwrap_err();
    assert!(
        e_single.iter().any(|d| d.code == "IBX1025"),
        "single-file ibxm_ fn must fail IBX1025: {e_single:?}"
    );
    let e_local = check_and_certify(
        "bad2.ibx.ts",
        "export function ok(x: i32): i32 { const ibxm_tmp: i32 = x; return ibxm_tmp; }\n",
        false,
    )
    .unwrap_err();
    assert!(
        e_local.iter().any(|d| d.code == "IBX1025"),
        "single-file ibxm_ local must fail IBX1025: {e_local:?}"
    );

    // 2. IBX1024 on unimported cross-module function or type reference.
    std::fs::write(
        dir.join("lib_a.ibx.ts"),
        r#"
export type Secret = Value<{ readonly v: i32 }>;
export function secretFn(x: i32): i32 { return (x + 1) | 0; }
export function publicFn(x: i32): i32 { return secretFn(x); }
"#,
    )
    .unwrap();
    let e_unimp_fn = dir.join("unimp_fn.ibx.ts");
    std::fs::write(
        &e_unimp_fn,
        "import { publicFn } from \"./lib_a.ibx.ts\";\nexport function run(x: i32): i32 { return (publicFn(x) + secretFn(x)) | 0; }\n",
    )
    .unwrap();
    let d1 = check_and_certify_path(&e_unimp_fn, false).unwrap_err();
    assert!(
        d1.iter().any(|d| d.code == "IBX1024"),
        "unimported cross-module fn call must fail IBX1024: {d1:?}"
    );

    let e_unimp_ty = dir.join("unimp_ty.ibx.ts");
    std::fs::write(
        &e_unimp_ty,
        "import { publicFn } from \"./lib_a.ibx.ts\";\nexport function run(x: i32): i32 { const s: Secret = { v: publicFn(x) }; return s.v; }\n",
    )
    .unwrap();
    let d2 = check_and_certify_path(&e_unimp_ty, false).unwrap_err();
    assert!(
        d2.iter().any(|d| d.code == "IBX1024"),
        "unimported cross-module type ref must fail IBX1024: {d2:?}"
    );

    // 3. Missing `.ibx.ts` extension or missing `type` modifier -> IBX1015.
    let e_no_ext = dir.join("no_ext.ibx.ts");
    std::fs::write(
        &e_no_ext,
        "import { publicFn } from \"./lib_a\";\nexport function run(x: i32): i32 { return publicFn(x); }\n",
    )
    .unwrap();
    let d_ext = check_and_certify_path(&e_no_ext, false).unwrap_err();
    assert!(
        d_ext.iter().any(|d| d.code == "IBX1015"),
        "missing extension must fail IBX1015: {d_ext:?}"
    );

    let e_no_type_kw = dir.join("no_type_kw.ibx.ts");
    std::fs::write(
        &e_no_type_kw,
        "import { Secret } from \"./lib_a.ibx.ts\";\nexport function run(s: Secret): i32 { return s.v; }\n",
    )
    .unwrap();
    let d_tk = check_and_certify_path(&e_no_type_kw, false).unwrap_err();
    assert!(
        d_tk.iter().any(|d| d.code == "IBX1015"),
        "type-only import without `type` modifier must fail IBX1015: {d_tk:?}"
    );

    // 4. IBX1026 on exported-boundary POD struct public-name collision!
    std::fs::write(
        dir.join("p1.ibx.ts"),
        "export type Rec = Value<{ readonly a: i32 }>;\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("p2.ibx.ts"),
        "export type Rec = Value<{ readonly b: f64 }>;\n",
    )
    .unwrap();
    let e_col = dir.join("col.ibx.ts");
    std::fs::write(
        &e_col,
        "import type { Rec as Rec1 } from \"./p1.ibx.ts\";\nimport type { Rec as Rec2 } from \"./p2.ibx.ts\";\nexport function f1(r: Rec1): i32 { return r.a; }\nexport function f2(r: Rec2): f64 { return r.b; }\n",
    )
    .unwrap();
    let d_col = check_and_certify_path(&e_col, false).unwrap_err();
    assert!(
        d_col.iter().any(|d| d.code == "IBX1026"),
        "exported boundary public_name collision must fail IBX1026: {d_col:?}"
    );

    // 5. `--spec-lock` stability: adding an unrelated import + unused generic leaves baseline 100% green!
    std::fs::write(
        dir.join("extra.ibx.ts"),
        "export function unusedExtra<T>(x: T): T { return x; }\nexport function extraVal(x: i32): i32 { return (x + 2) | 0; }\n",
    )
    .unwrap();
    let lock_v1 = dir.join("lock_v1.ibx.ts");
    let lock_v2 = dir.join("lock_v2.ibx.ts");
    std::fs::write(
        &lock_v1,
        "import { publicFn } from \"./lib_a.ibx.ts\";\nexport function kernel(x: i32): i32 {\n  requires(x >= 0 && x < 1000);\n  ensures((r) => r >= 1);\n  return publicFn(x);\n}\n",
    )
    .unwrap();
    std::fs::write(
        &lock_v2,
        "import { extraVal } from \"./extra.ibx.ts\";\nimport { publicFn } from \"./lib_a.ibx.ts\";\nexport function kernel(x: i32): i32 {\n  requires(x >= 0 && x < 1000);\n  ensures((r) => r >= 1);\n  const _unused: i32 = extraVal(0) & 0;\n  return (publicFn(x) + _unused) | 0;\n}\n",
    )
    .unwrap();
    let cm1 = check_and_certify_path(&lock_v1, false).expect("lock v1");
    let cm2 = check_and_certify_path(&lock_v2, false).expect("lock v2");
    let l1 = ModuleTheoremLock::from_checked(&cm1);
    let l2 = ModuleTheoremLock::from_checked(&cm2);
    assert!(
        !l2.functions.iter().any(|f| f.fn_name.contains("unusedExtra")),
        "unused imported generic must not appear in ModuleTheoremLock: {:?}",
        l2.functions
    );
    let rep = check_theorem_lock(&l1, &l2);
    assert!(
        rep.ok,
        "adding unrelated import must not break --spec-lock: {:?}",
        rep.violations
    );

    let _ = std::fs::remove_dir_all(&dir);
}
