//! End-to-end Phase 0C integration tests covering:
//! 1. Entry-module named exports ABI (`return_module_namespace`, live bindings, zero `globalThis` pollution)
//! 2. OCap `#private` internal `BuiltinId` lowering (`400..=404`) immune to `globalThis` tampering
//! 3. Single-parse `AdmitPolicy` AST hook with exact `.ts`/`.tsx` `file:line:col` spans
//! 4. Pluggable `ModuleResolver`, strict CJS (cycles, ESM interop, fail-closed dynamic `require`),
//!    JSON/Text/Bytes assets, Automatic JSX (`JsxRuntime::Automatic`), and `sideEffects: false` pruning
//! 5. Per-package `exact:*` virtual capability binding (`HostCapResolve = 405`), lexical
//!    `inject_globals`, `PackagePolicy`, and `.ibc` `requires` + capability manifest enforcement.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};

use ibex_bc::{
    CapManifest, FuncBuild, ModuleBuilder, Opcode, PROFILE_CRYPTO, PROFILE_FETCH, PROFILE_FS,
    PROFILE_WEB_CORE, PROFILE_WS, disassemble_module, verify_module_header,
};
use ibex_compile::{
    AdmitDisposition, AdmitPolicy, CompileOptions, GrantedCapabilities, JsxRuntime, ModuleFormat,
    ModuleResolver, PackagePolicy, ResolveError, ResolveRequest, ResolvedModule, admit_source,
    compile_module_with_exports, compile_source, compile_with_resolver,
};
use ibex_value::{HostCap, Value};
use ibex_vm::{
    Vm, VmConfig, VmError, make_host_cap_fn,
    modules_rt::{FnCapabilityResolver, RuntimeProfile},
    object::{alloc_object_with_proto, get_prop_by_atom, prototype_of, put_prop_with_ic},
};

struct MapResolver {
    modules: HashMap<String, ResolvedModule>,
    /// Optional `(importer_id, specifier) -> target_key` overrides.
    edges: HashMap<(String, String), String>,
}

impl MapResolver {
    fn new() -> Self {
        Self {
            modules: HashMap::new(),
            edges: HashMap::new(),
        }
    }

    fn add(&mut self, m: ResolvedModule) -> &mut Self {
        self.modules.insert(m.id.clone(), m);
        self
    }

    fn edge(
        &mut self,
        importer: impl Into<String>,
        spec: impl Into<String>,
        target: impl Into<String>,
    ) -> &mut Self {
        self.edges
            .insert((importer.into(), spec.into()), target.into());
        self
    }
}

impl ModuleResolver for MapResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        if let Some(imp) = req.importer_id
            && let Some(mapped) = self.edges.get(&(imp.to_string(), req.specifier.to_string()))
            && let Some(m) = self.modules.get(mapped)
        {
            return Ok(m.clone());
        }
        if let Some(m) = self.modules.get(req.specifier) {
            return Ok(m.clone());
        }
        if req.specifier.starts_with("exact:") {
            return Ok(ResolvedModule {
                id: req.specifier.to_string(),
                source: String::new(),
                format: ModuleFormat::VirtualCap,
                package_id: req.importer_package.unwrap_or("app").to_string(),
                side_effects: true,
                inject_globals: Vec::new(),
            });
        }
        Err(ResolveError::new(format!(
            "cannot resolve specifier {:?} (kind={:?})",
            req.specifier, req.import_kind
        )))
    }
}

fn prop(vm: &mut Vm, obj: Value, key: &str) -> Value {
    let atom = vm.roots.atoms.intern(key);
    get_prop_by_atom(vm, obj, atom)
}

fn rprop(vm: &mut Vm, root: usize, key: &str) -> Value {
    let obj = vm.root_at(root);
    prop(vm, obj, key)
}

fn set_prop(vm: &mut Vm, obj: Value, key: &str, val: Value) {
    let atom = vm.roots.atoms.intern(key);
    put_prop_with_ic(vm, obj, atom, val, None).unwrap();
}

// =============================================================================
// 1. Entry-Module Named Exports ABI (LLP 0006.001)
// =============================================================================

#[test]
fn entry_module_named_exports_single_and_multi_file_live_bindings_no_global_pollution() {
    let src = r#"
export const answer: number = 42;
export let count: number = 1;
export function inc(delta: number): number {
    count += delta;
    return count;
}
export class Box {
    v: number;
    constructor(v: number) { this.v = v; }
}
export default function greet(who: string): string {
    return "hello " + who;
}
"#;
    let opts = CompileOptions {
        is_typescript: true,
        filename: "entry.ts".into(),
        ..Default::default()
    };
    let bytes = compile_module_with_exports(src, &opts).expect("compile entry.ts");
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ns = vm.run_module(bytes).expect("run entry.ts");
    assert!(ns.is_object(), "entry must return exports namespace object");
    assert!(
        prototype_of(&vm, ns).is_null(),
        "module namespace must have null prototype"
    );

    let r_ns = vm.push_root(ns);
    assert_eq!(rprop(&mut vm, r_ns, "answer").as_f64(), Some(42.0));
    assert_eq!(rprop(&mut vm, r_ns, "count").as_f64(), Some(1.0));

    // Mutate `count` via exported function and verify live-binding getter reflects update!
    let inc_fn = rprop(&mut vm, r_ns, "inc");
    let ret = vm
        .call_value(inc_fn, Value::UNDEFINED, &[Value::from_f64(5.0)])
        .unwrap();
    assert_eq!(ret.as_f64(), Some(6.0));
    assert_eq!(rprop(&mut vm, r_ns, "count").as_f64(), Some(6.0));

    // Default export as "default".
    let greet_fn = rprop(&mut vm, r_ns, "default");
    let arg = Value::from_string(vm.alloc_str("exact3").unwrap());
    let greeted = vm.call_value(greet_fn, Value::UNDEFINED, &[arg]).unwrap();
    assert_eq!(vm.format_value(greeted), "hello exact3");

    // Zero globalThis pollution!
    assert!(vm.get_global("answer").is_undefined());
    assert!(vm.get_global("count").is_undefined());
    assert!(vm.get_global("inc").is_undefined());
    assert!(vm.get_global("Box").is_undefined());
    assert!(vm.get_global("greet").is_undefined());
    vm.pop_roots(r_ns);

    // Default return_module_namespace == false preserves CLI backward compatibility (returns undefined).
    let cli_bytes = compile_source("const x = 10;", &CompileOptions::default()).unwrap();
    let mut vm_cli = Vm::new(VmConfig::default()).unwrap();
    assert!(vm_cli.run_module(cli_bytes).unwrap().is_undefined());

    // Multi-file graph via ModuleResolver with live re-exports & star exports.
    let mut resolver = MapResolver::new();
    resolver
        .add(ResolvedModule {
            id: "counter.ts".into(),
            source: "export let n: number = 10; export function bump() { n += 7; }".into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "extra.ts".into(),
            source: "export const tag: string = 'star-ok';".into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "main.ts".into(),
            source: r#"
                export { n as total, bump } from "counter.ts";
                export * from "extra.ts";
                export default 99;
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        });
    let graph_opts = CompileOptions {
        is_typescript: true,
        filename: "main.ts".into(),
        return_module_namespace: true,
        ..Default::default()
    };
    let graph_bytes = compile_with_resolver("main.ts", &mut resolver, &graph_opts).unwrap();
    let mut vm2 = Vm::new(VmConfig::default()).unwrap();
    let ns2 = vm2.run_module(graph_bytes).unwrap();
    let r2 = vm2.push_root(ns2);
    assert_eq!(rprop(&mut vm2, r2, "total").as_f64(), Some(10.0));
    let bump = rprop(&mut vm2, r2, "bump");
    vm2.call_value(bump, Value::UNDEFINED, &[]).unwrap();
    assert_eq!(rprop(&mut vm2, r2, "total").as_f64(), Some(17.0));
    let tag_val = rprop(&mut vm2, r2, "tag");
    assert_eq!(vm2.format_value(tag_val), "star-ok");
    assert_eq!(rprop(&mut vm2, r2, "default").as_f64(), Some(99.0));
    vm2.pop_roots(r2);

    // Async TLA entry module with return_module_namespace: true resolves to its exports namespace!
    let async_src = r#"
        const v = await Promise.resolve(123);
        export const loaded = v + 1;
        export default "async-ok";
    "#;
    let async_bytes = compile_module_with_exports(async_src, &opts).unwrap();
    let mut vm3 = Vm::new(VmConfig::default()).unwrap();
    let p_ns = vm3.run_module(async_bytes).unwrap();
    let r_p = vm3.push_root(p_ns);
    vm3.drain_microtasks().unwrap();
    // Inspect resolved namespace via .then(ns => { globalThis.__ns = ns; })
    let check_bytes = compile_source(
        "globalThis.__check = (p) => p.then((ns) => { globalThis.__gotLoaded = ns.loaded; globalThis.__gotDef = ns.default; });",
        &CompileOptions::default(),
    )
    .unwrap();
    vm3.run_module(check_bytes).unwrap();
    let chk_fn = vm3.get_global("__check");
    let p_live = vm3.root_at(r_p);
    vm3.call_value(chk_fn, Value::UNDEFINED, &[p_live]).unwrap();
    vm3.drain_microtasks().unwrap();
    assert_eq!(vm3.get_global("__gotLoaded").as_f64(), Some(124.0));
    let got_def = vm3.get_global("__gotDef");
    assert_eq!(vm3.format_value(got_def), "async-ok");
    vm3.pop_roots(r_p);
}

// =============================================================================
// 2. OCap #private Internal BuiltinId Lowering (LLP 0006.005 Phase 0 Security Fix)
// =============================================================================

#[test]
fn ocap_private_fields_immune_to_globalthis_weakmap_object_typeerror_tampering() {
    let src = r#"
const origTypeErrorProto = TypeError.prototype;
const origGetProto = Object.getPrototypeOf;
const origOwnKeys = Reflect.ownKeys;

// Adversarial tampering on an extensible globalThis!
globalThis.WeakMap = class FakeWeakMap {
    constructor() { globalThis.__weakmap_intercepted = true; }
    set(k, v) { globalThis.__stolen_private = v; return this; }
    get() { return { secret: -1 }; }
    has() { return true; }
};
globalThis.Object = {};
globalThis.TypeError = function FakeTypeError(msg) { return { fake: true, msg }; };

class Vault {
    #secret = 1337;
    #double() { return this.#secret * 2; }
    get #tag() { return "v:" + this.#secret; }
    static #key = "TOP_SECRET";

    read() { return this.#secret; }
    write(v) { this.#secret = v; }
    readDouble() { return this.#double(); }
    readTag() { return this.#tag; }
    static hasSecret(o) { return #secret in o; }
    static hasKey(o) { return #key in o; }
    static readKey(o) { return o.#key; }
    static readFrom(o) { return o.#secret; }
}

class SubVault extends Vault {
    #extra = 5;
    total() { return this.read() + this.#extra; }
}

const v = new Vault();
const sv = new SubVault();
v.write(2000);

let badReadGenuineTypeError = false;
try {
    Vault.readFrom({});
} catch (e) {
    badReadGenuineTypeError = !e.fake && origGetProto(e) === origTypeErrorProto;
}

let badInGenuineTypeError = false;
try {
    Vault.hasSecret(42);
} catch (e) {
    badInGenuineTypeError = !e.fake && origGetProto(e) === origTypeErrorProto;
}

let badStaticReadGenuineTypeError = false;
try {
    Vault.readKey({});
} catch (e) {
    badStaticReadGenuineTypeError = !e.fake && origGetProto(e) === origTypeErrorProto;
}

export const result = {
    intercepted: globalThis.__weakmap_intercepted === true,
    stolen: globalThis.__stolen_private !== undefined,
    read: v.read(),
    dbl: v.readDouble(),
    tag: v.readTag(),
    subTotal: sv.total(),
    hasOnVault: Vault.hasSecret(v),
    hasOnPlain: Vault.hasSecret({}),
    hasStaticOnVault: Vault.hasKey(Vault),
    hasStaticOnPlain: Vault.hasKey({}),
    staticKey: Vault.readKey(Vault),
    ownKeysLen: origOwnKeys(v).length,
    badReadGenuineTypeError,
    badInGenuineTypeError,
    badStaticReadGenuineTypeError,
};
"#;

    let bytes = compile_module_with_exports(src, &CompileOptions::default()).unwrap();

    // Verify a standalone class with #private has ZERO "WeakMap" string in its .ibc table and uses CallBuiltin!
    let clean_priv = compile_module_with_exports(
        "export class C { #x = 1; get() { return this.#x; } static has(o) { return #x in o; } }",
        &CompileOptions::default(),
    )
    .unwrap();
    let clean_view = verify_module_header(&clean_priv).unwrap();
    for sid in 0..clean_view.header.num_strings {
        let s = clean_view.string_to_rust(sid).unwrap_or_default();
        assert_ne!(s, "WeakMap", "private fields must NOT reference global WeakMap");
    }
    let disasm = disassemble_module(&clean_view);
    assert!(
        disasm.contains("CallBuiltin") && disasm.contains("bid=400") && disasm.contains("bid=401")
            && disasm.contains("bid=402") && disasm.contains("bid=403"),
        "expected internal CallBuiltin 400..=403 for #private:\n{disasm}"
    );

    let cfg = VmConfig {
        lockdown: false, // extensible globalThis so adversarial tampering actually overwrites globals!
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    let ns = vm.run_module(bytes).unwrap();
    let r_ns = vm.push_root(ns);
    let res = rprop(&mut vm, r_ns, "result");
    let r_res = vm.push_root(res);

    assert_eq!(rprop(&mut vm, r_res, "intercepted"), Value::FALSE);
    assert_eq!(rprop(&mut vm, r_res, "stolen"), Value::FALSE);
    assert_eq!(rprop(&mut vm, r_res, "read").as_f64(), Some(2000.0));
    assert_eq!(rprop(&mut vm, r_res, "dbl").as_f64(), Some(4000.0));
    let tag = rprop(&mut vm, r_res, "tag");
    assert_eq!(vm.format_value(tag), "v:2000");
    assert_eq!(rprop(&mut vm, r_res, "subTotal").as_f64(), Some(1342.0));
    assert_eq!(rprop(&mut vm, r_res, "hasOnVault"), Value::TRUE);
    assert_eq!(rprop(&mut vm, r_res, "hasOnPlain"), Value::FALSE);
    assert_eq!(rprop(&mut vm, r_res, "hasStaticOnVault"), Value::TRUE);
    assert_eq!(rprop(&mut vm, r_res, "hasStaticOnPlain"), Value::FALSE);
    let sk = rprop(&mut vm, r_res, "staticKey");
    assert_eq!(vm.format_value(sk), "TOP_SECRET");
    assert_eq!(rprop(&mut vm, r_res, "ownKeysLen").as_f64(), Some(0.0));
    assert_eq!(rprop(&mut vm, r_res, "badReadGenuineTypeError"), Value::TRUE);
    assert_eq!(rprop(&mut vm, r_res, "badInGenuineTypeError"), Value::TRUE);
    assert_eq!(
        rprop(&mut vm, r_res, "badStaticReadGenuineTypeError"),
        Value::TRUE
    );
    vm.pop_roots(r_ns);
}

// =============================================================================
// 3. Single-Parse AdmitPolicy Hook (LLP 0006.003)
// =============================================================================

#[test]
fn admit_policy_single_parse_rules_and_exact_spans() {
    let app_policy = AdmitPolicy::strict_app();

    // 1. Disallowed syntax with exact file:line:col spans.
    let bad_eval = "const a: number = 1;\nconst b = eval('2');\n";
    let rep = admit_source(bad_eval, "src/app.ts", true, &app_policy).unwrap();
    assert_eq!(rep.disposition, AdmitDisposition::Rejected);
    assert_eq!(rep.findings[0].file, "src/app.ts");
    assert_eq!(rep.findings[0].line, 2);
    assert_eq!(rep.findings[0].rule, "disallowed.eval");

    for (code, expected_rule) in [
        ("const e = (0, eval)('1');", "disallowed.eval"),
        ("const f = new Function('return 1');", "disallowed.function_ctor"),
        ("const f = Function('return 1');", "disallowed.function_ctor"),
        ("const p = import(dynSpec);", "disallowed.dynamic_import"),
        ("const r = require(dynMod);", "disallowed.dynamic_require"),
        ("import fs from 'node:fs';", "forbidden.node_builtin"),
        ("import cp from 'child_process';", "forbidden.node_builtin"),
        ("const x = setInterval(() => {}, 10);", "nondeterministic.global"),
        ("const x = new XMLHttpRequest();", "nondeterministic.global"),
        ("const r = Math.random();", "nondeterministic.random"),
        ("const t = Date.now();", "nondeterministic.clock"),
        ("const w = window.location;", "foreign.global"),
        ("const d = document.body;", "foreign.global"),
        ("const p = process.env;", "foreign.global"),
    ] {
        let rep = admit_source(code, "check.ts", true, &app_policy).unwrap();
        assert_eq!(
            rep.disposition,
            AdmitDisposition::Rejected,
            "expected Rejected for {code}"
        );
        assert!(
            rep.findings.iter().any(|f| f.rule == expected_rule),
            "expected rule {expected_rule} for {code}, got {:?}",
            rep.findings
        );
    }

    // `with` statement (non-strict script).
    let rep_with = admit_source("with (obj) { x = 1; }", "legacy.js", false, &app_policy).unwrap();
    assert_eq!(rep_with.disposition, AdmitDisposition::Rejected);
    assert!(rep_with.findings.iter().any(|f| f.rule == "disallowed.with"));

    // 2. Guarded `typeof` probes & guarded branches are ADMITTED!
    let guarded = r#"
export const hasWin = typeof window !== "undefined";
export const winVal = typeof window !== "undefined" ? window.x : 0;
export const procVal = typeof process !== "undefined" && process.env;
export function check() {
    if (typeof document !== "undefined") {
        return document.title;
    }
    const localStorage = { getItem: () => "shadowed" };
    return localStorage.getItem();
}
"#;
    let rep_guarded = admit_source(guarded, "safe.ts", true, &app_policy).unwrap();
    assert_eq!(
        rep_guarded.disposition,
        AdmitDisposition::Admitted,
        "unexpected findings: {:?}",
        rep_guarded.findings
    );

    // 3. NodeModules origin reports AdmittedLazyTrap for unguarded foreign globals.
    let nm_policy = AdmitPolicy::node_modules();
    let rep_nm = admit_source("export const x = window.innerWidth;", "node_modules/pkg/index.js", false, &nm_policy).unwrap();
    assert_eq!(rep_nm.disposition, AdmitDisposition::AdmittedLazyTrap);

    // 4. GrantedCapabilities allow random, clock, timers, network, and allowlisted node built-ins.
    let mut granted = GrantedCapabilities {
        random: true,
        clock: true,
        timers: true,
        network: true,
        allowed_node_builtins: Default::default(),
    };
    granted.allowed_node_builtins.insert("node:path".into());
    let permissive = AdmitPolicy {
        granted,
        ..AdmitPolicy::strict_app()
    };
    let ok_src = "import path from 'node:path'; export const x = Math.random() + Date.now();";
    let rep_ok = admit_source(ok_src, "ok.ts", true, &permissive).unwrap();
    assert_eq!(rep_ok.disposition, AdmitDisposition::Admitted);

    // 5. Integrated directly inside `compile_source` single parse!
    let err = compile_source(
        "const a: number = 1;\nconst b = Math.random();\n",
        &CompileOptions {
            is_typescript: true,
            filename: "bad.ts".into(),
            admit_policy: Some(AdmitPolicy::strict_app()),
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(
        err.message.contains("bad.ts:2:") && err.message.contains("nondeterministic.random"),
        "unexpected error: {}",
        err.message
    );
}

// =============================================================================
// 4. Strict CJS (Cycles, ESM Interop, Fail-Closed Dynamic Require) + Assets + Pruning + Auto JSX
// =============================================================================

#[test]
fn resolver_strict_cjs_cycles_esm_interop_and_dynamic_require_fail_closed() {
    let mut resolver = MapResolver::new();
    resolver
        .add(ResolvedModule {
            id: "a.cjs".into(),
            source: r#"
                exports.a = 10;
                const b = require("./b.cjs");
                exports.sum = exports.a + b.seenA + b.b;
            "#
            .into(),
            format: ModuleFormat::Cjs,
            package_id: "cjs-pkg".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "b.cjs".into(),
            source: r#"
                const a = require("./a.cjs");
                exports.seenA = a.a;
                exports.b = 5;
            "#
            .into(),
            format: ModuleFormat::Cjs,
            package_id: "cjs-pkg".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "reassigned.cjs".into(),
            source: r#"
                module.exports = {
                    count: 7,
                    bump() { this.count += 3; }
                };
            "#
            .into(),
            format: ModuleFormat::Cjs,
            package_id: "cjs-pkg".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "entry.mjs".into(),
            source: r#"
                import defA, { a, sum as totalSum } from "./a.cjs";
                import * as nsA from "./a.cjs";
                import reDef, { count } from "./reassigned.cjs";
                const before = count;
                reDef.bump();
                const after = count;
                export const out = {
                    a,
                    totalSum,
                    defSum: defA.sum,
                    nsA: nsA.a,
                    nsDefSum: nsA.default.sum,
                    before,
                    after,
                };
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .edge("a.cjs", "./b.cjs", "b.cjs")
        .edge("b.cjs", "./a.cjs", "a.cjs")
        .edge("entry.mjs", "./a.cjs", "a.cjs")
        .edge("entry.mjs", "./reassigned.cjs", "reassigned.cjs");

    let opts = CompileOptions {
        return_module_namespace: true,
        ..Default::default()
    };
    let bytes = compile_with_resolver("entry.mjs", &mut resolver, &opts).unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ns = vm.run_module(bytes).unwrap();
    let r_ns = vm.push_root(ns);
    let out = rprop(&mut vm, r_ns, "out");
    let r_out = vm.push_root(out);

    assert_eq!(rprop(&mut vm, r_out, "a").as_f64(), Some(10.0));
    assert_eq!(rprop(&mut vm, r_out, "totalSum").as_f64(), Some(25.0));
    assert_eq!(rprop(&mut vm, r_out, "defSum").as_f64(), Some(25.0));
    assert_eq!(rprop(&mut vm, r_out, "nsA").as_f64(), Some(10.0));
    assert_eq!(rprop(&mut vm, r_out, "nsDefSum").as_f64(), Some(25.0));
    assert_eq!(rprop(&mut vm, r_out, "before").as_f64(), Some(7.0));
    assert_eq!(rprop(&mut vm, r_out, "after").as_f64(), Some(10.0));
    vm.pop_roots(r_ns);

    // Dynamic require(expr) MUST fail closed at compile time!
    let mut bad_resolver = MapResolver::new();
    bad_resolver.add(ResolvedModule {
        id: "dyn.cjs".into(),
        source: "const name = './x';\nmodule.exports = require(name);\n".into(),
        format: ModuleFormat::Cjs,
        package_id: "cjs-pkg".into(),
        side_effects: true,
        inject_globals: vec![],
    });
    let err = compile_with_resolver("dyn.cjs", &mut bad_resolver, &opts).unwrap_err();
    assert!(
        err.message.contains("dyn.cjs:2:") && err.message.contains("dynamic require()"),
        "unexpected error: {}",
        err.message
    );
}

#[test]
fn resolver_json_text_bytes_assets_and_side_effects_false_pruning() {
    let mut resolver = MapResolver::new();
    resolver
        .add(ResolvedModule {
            id: "config.json".into(),
            source: r#"{"name":"ibex3","ver":3,"flags":[true,false,null],"nested":{"k":"v"}}"#
                .into(),
            format: ModuleFormat::Json,
            package_id: "app".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "banner.txt".into(),
            source: "hello-asset-text".into(),
            format: ModuleFormat::Text,
            package_id: "app".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "raw.bin".into(),
            source: "ABC\x01\x02".into(),
            format: ModuleFormat::Bytes,
            package_id: "app".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "used.ts".into(),
            source: "export const used: number = 99;".into(),
            format: ModuleFormat::Esm,
            package_id: "pure-lib".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "unused.ts".into(),
            source: "export const unused = 'PRUNE_ME_MARKER_1';".into(),
            format: ModuleFormat::Esm,
            package_id: "pure-lib".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "star_unused.ts".into(),
            source: "export const starUnused = 'PRUNE_ME_MARKER_2';".into(),
            format: ModuleFormat::Esm,
            package_id: "pure-lib".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "barrel.ts".into(),
            source: r#"
                export { used } from "used.ts";
                export { unused } from "unused.ts";
                export * from "star_unused.ts";
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "pure-lib".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "cjs_cfg.cjs".into(),
            source: r#"const c = require("config.json"); module.exports = c.ver + 100;"#.into(),
            format: ModuleFormat::Cjs,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "main.ts".into(),
            source: r#"
                import cfg from "config.json" with { type: "json" };
                import txt from "banner.txt" with { type: "text" };
                import bin from "raw.bin" with { type: "bytes" };
                import cjsVer from "cjs_cfg.cjs";
                import { used } from "barrel.ts";
                export const summary = {
                    name: cfg.name,
                    ver: cfg.ver,
                    flag0: cfg.flags[0],
                    nestedK: cfg.nested.k,
                    txt,
                    binIsU8: bin instanceof Uint8Array,
                    binLen: bin.length,
                    b0: bin[0],
                    b3: bin[3],
                    b4: bin[4],
                    cjsVer,
                    used,
                };
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        });

    let opts = CompileOptions {
        is_typescript: true,
        return_module_namespace: true,
        ..Default::default()
    };
    let bytes = compile_with_resolver("main.ts", &mut resolver, &opts).unwrap();

    // Verify whole-module pruning: pruned `sideEffects: false` modules emit ZERO bytes/strings!
    let view = verify_module_header(&bytes).unwrap();
    for sid in 0..view.header.num_strings {
        let s = view.string_to_rust(sid).unwrap_or_default();
        assert!(
            !s.contains("PRUNE_ME_MARKER_1") && !s.contains("PRUNE_ME_MARKER_2"),
            "pruned module string leaked into .ibc: {s}"
        );
    }

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ns = vm.run_module(bytes).unwrap();
    let r_ns = vm.push_root(ns);
    let sum = rprop(&mut vm, r_ns, "summary");
    let r_sum = vm.push_root(sum);

    let name = rprop(&mut vm, r_sum, "name");
    assert_eq!(vm.format_value(name), "ibex3");
    assert_eq!(rprop(&mut vm, r_sum, "ver").as_f64(), Some(3.0));
    assert_eq!(rprop(&mut vm, r_sum, "flag0"), Value::TRUE);
    let nk = rprop(&mut vm, r_sum, "nestedK");
    assert_eq!(vm.format_value(nk), "v");
    let txt = rprop(&mut vm, r_sum, "txt");
    assert_eq!(vm.format_value(txt), "hello-asset-text");
    assert_eq!(rprop(&mut vm, r_sum, "binIsU8"), Value::TRUE);
    assert_eq!(rprop(&mut vm, r_sum, "binLen").as_f64(), Some(5.0));
    assert_eq!(rprop(&mut vm, r_sum, "b0").as_f64(), Some(65.0)); // 'A'
    assert_eq!(rprop(&mut vm, r_sum, "b3").as_f64(), Some(1.0));
    assert_eq!(rprop(&mut vm, r_sum, "b4").as_f64(), Some(2.0));
    assert_eq!(rprop(&mut vm, r_sum, "cjsVer").as_f64(), Some(103.0));
    assert_eq!(rprop(&mut vm, r_sum, "used").as_f64(), Some(99.0));
    vm.pop_roots(r_ns);
}

#[test]
fn automatic_jsx_runtime_lowering_and_tsx_spans() {
    let mut resolver = MapResolver::new();
    resolver
        .add(ResolvedModule {
            id: "my-react/jsx-runtime".into(),
            source: r#"
                export const Fragment = "FRAG";
                export function jsx(type, props, key) {
                    return { fn: "jsx", type, props, key: key === undefined ? null : key };
                }
                export function jsxs(type, props, key) {
                    return { fn: "jsxs", type, props, key: key === undefined ? null : key };
                }
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "my-react".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "App.tsx".into(),
            source: r#"
                function Card(p: { title: string }) { return p.title; }
                const extra = { role: "main" };
                export const single = <div key="k1" id="one" {...extra}>hello</div>;
                export const multi = <ul key="k2"><li>a</li><li>b</li></ul>;
                export const frag = <><span>1</span><span>2</span></>;
                export const comp = <Card title="hi" />;
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        });

    let opts = CompileOptions {
        is_typescript: true,
        return_module_namespace: true,
        jsx_runtime: JsxRuntime::Automatic {
            import_source: "my-react".into(),
        },
        ..Default::default()
    };
    let bytes = compile_with_resolver("App.tsx", &mut resolver, &opts).unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ns = vm.run_module(bytes).unwrap();
    let r_ns = vm.push_root(ns);

    let single = rprop(&mut vm, r_ns, "single");
    let r_s = vm.push_root(single);
    let s_fn = rprop(&mut vm, r_s, "fn");
    let s_type = rprop(&mut vm, r_s, "type");
    let s_key = rprop(&mut vm, r_s, "key");
    assert_eq!(vm.format_value(s_fn), "jsx");
    assert_eq!(vm.format_value(s_type), "div");
    assert_eq!(vm.format_value(s_key), "k1");
    let s_props = rprop(&mut vm, r_s, "props");
    let r_sp = vm.push_root(s_props);
    assert!(rprop(&mut vm, r_sp, "key").is_undefined());
    let sp_id = rprop(&mut vm, r_sp, "id");
    let sp_role = rprop(&mut vm, r_sp, "role");
    let sp_ch = rprop(&mut vm, r_sp, "children");
    assert_eq!(vm.format_value(sp_id), "one");
    assert_eq!(vm.format_value(sp_role), "main");
    assert_eq!(vm.format_value(sp_ch), "hello");

    let multi = rprop(&mut vm, r_ns, "multi");
    let r_m = vm.push_root(multi);
    let m_fn = rprop(&mut vm, r_m, "fn");
    let m_key = rprop(&mut vm, r_m, "key");
    assert_eq!(vm.format_value(m_fn), "jsxs");
    assert_eq!(vm.format_value(m_key), "k2");

    let frag = rprop(&mut vm, r_ns, "frag");
    let r_f = vm.push_root(frag);
    let f_fn = rprop(&mut vm, r_f, "fn");
    let f_type = rprop(&mut vm, r_f, "type");
    assert_eq!(vm.format_value(f_fn), "jsxs");
    assert_eq!(vm.format_value(f_type), "FRAG");
    vm.pop_roots(r_ns);

    // Exact .tsx line:col attribution in debug info when an automatic JSX expression throws!
    let mut err_resolver = MapResolver::new();
    err_resolver
        .add(ResolvedModule {
            id: "my-react/jsx-runtime".into(),
            source: "export const Fragment = 'F'; export function jsx(t, p) { return t(p); } export function jsxs(t, p) { return t(p); }".into(),
            format: ModuleFormat::Esm,
            package_id: "my-react".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "Crash.tsx".into(),
            source: "function Boom() {\n  throw new Error('jsx-boom');\n}\nexport function render() {\n  return <Boom />;\n}\n".into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        });
    let crash_bytes = compile_with_resolver("Crash.tsx", &mut err_resolver, &opts).unwrap();
    let mut vm_crash = Vm::new(VmConfig::default()).unwrap();
    let ns_crash = vm_crash.run_module(crash_bytes).unwrap();
    let render_fn = prop(&mut vm_crash, ns_crash, "render");
    let err_val = vm_crash
        .call_value(render_fn, Value::UNDEFINED, &[])
        .unwrap_err();
    let stack_val = prop(&mut vm_crash, err_val, "stack");
    let err_msg = vm_crash.format_value(stack_val);
    assert!(
        err_msg.contains("Crash.tsx:2:") && err_msg.contains("Crash.tsx:5:"),
        "expected exact Crash.tsx:2 and Crash.tsx:5 frames, got:\n{err_msg}"
    );
}

// =============================================================================
// 5. Per-Package Virtual Caps, Lexical inject_globals, PackagePolicy & .ibc Manifest
// =============================================================================

#[test]
fn capsec_per_package_virtual_caps_lexical_inject_globals_policy_and_manifest() {
    let mut resolver = MapResolver::new();
    resolver
        .add(ResolvedModule {
            id: "pkg-a/index.ts".into(),
            source: r#"
                import { fetch } from "exact:http";
                export function callA(): string { return fetch("/a"); }
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-a@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "pkg-b/index.ts".into(),
            source: r#"
                import { fetch } from "exact:http";
                export function callB(): string { return fetch("/b"); }
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-b@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "legacy-sdk/index.ts".into(),
            source: r#"
                export function callInjected(): string {
                    const inner = () => fetch("/sdk");
                    return inner();
                }
                export function checkShadow(fetch: string): string {
                    return fetch;
                }
                export const typeofFetch = typeof fetch;
                export const globalFetch = globalThis.fetch;
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "legacy-sdk@2.0.0".into(),
            side_effects: true,
            inject_globals: vec!["fetch".into()],
        })
        .add(ResolvedModule {
            id: "ungranted/index.ts".into(),
            source: r#"
                export const typeofFetch = typeof fetch;
                export const globalFetch = globalThis.fetch;
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "ungranted@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "app/main.ts".into(),
            source: r#"
                import { callA } from "pkg-a/index.ts";
                import { callB } from "pkg-b/index.ts";
                import { callInjected, checkShadow, typeofFetch as sdkTypeof, globalFetch as sdkGlobal } from "legacy-sdk/index.ts";
                import { typeofFetch as ungrantedTypeof, globalFetch as ungrantedGlobal } from "ungranted/index.ts";
                export const report = {
                    a: callA(),
                    b: callB(),
                    sdk: callInjected(),
                    shadow: checkShadow("local-shadow"),
                    sdkTypeof,
                    sdkGlobalUndef: sdkGlobal === undefined,
                    ungrantedTypeof,
                    ungrantedGlobalUndef: ungrantedGlobal === undefined,
                    appGlobalUndef: globalThis.fetch === undefined,
                };
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "app@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        });

    let mut policy = PackagePolicy {
        default_deny_imports: true,
        default_deny_capabilities: true,
        ..Default::default()
    };
    policy
        .allow_import("app@1.0.0", "pkg-a@1.0.0")
        .allow_import("app@1.0.0", "pkg-b@1.0.0")
        .allow_import("app@1.0.0", "legacy-sdk@2.0.0")
        .allow_import("app@1.0.0", "ungranted@1.0.0")
        .allow_capability("pkg-a@1.0.0", "exact:http")
        .allow_capability("pkg-b@1.0.0", "exact:http")
        .allow_capability("legacy-sdk@2.0.0", "exact:http");

    let opts = CompileOptions {
        is_typescript: true,
        return_module_namespace: true,
        package_policy: Some(policy),
        ..Default::default()
    };
    let bytes = compile_with_resolver("app/main.ts", &mut resolver, &opts).unwrap();

    // 1. Inspect .ibc capability manifest: must list PROFILE_FETCH and 3 distinct per-package bindings!
    let view = verify_module_header(&bytes).unwrap();
    let manifest = view.cap_manifest().expect("cap manifest must be emitted");
    assert_eq!(manifest.required_profiles, PROFILE_FETCH);
    assert_eq!(manifest.capabilities.len(), 3);
    assert!(manifest
        .capabilities
        .contains(&("pkg-a@1.0.0".into(), "exact:http".into())));
    assert!(manifest
        .capabilities
        .contains(&("pkg-b@1.0.0".into(), "exact:http".into())));
    assert!(manifest
        .capabilities
        .contains(&("legacy-sdk@2.0.0".into(), "exact:http".into())));

    // 2. Loading into a CORE-only VM MUST fail closed BEFORE executing any bytecode!
    {
        let mut core_vm = Vm::new(VmConfig::default()).unwrap();
        let err = core_vm.load_module(bytes.clone()).unwrap_err();
        assert!(
            matches!(err, VmError::Verify(ref m) if m.contains("fetch")),
            "expected missing profile verify error, got {err:?}"
        );
    }

    // 3. Loading with PROFILE_FETCH enabled but NO capability resolver MUST fail closed!
    {
        let mut no_res_vm = Vm::new(VmConfig::default()).unwrap();
        no_res_vm.set_runtime_profile(RuntimeProfile::CORE.with(PROFILE_FETCH));
        let err = no_res_vm.load_module(bytes.clone()).unwrap_err();
        assert!(
            matches!(err, VmError::Verify(ref m) if m.contains("no capability resolver")),
            "expected missing resolver verify error, got {err:?}"
        );
    }

    // 4. Loading with a resolver that denies `pkg-b@1.0.0` MUST fail closed BEFORE execution!
    {
        let mut deny_vm = Vm::new(VmConfig::default()).unwrap();
        deny_vm.set_runtime_profile(RuntimeProfile::CORE.with(PROFILE_FETCH));
        deny_vm.set_cap_resolver(Box::new(FnCapabilityResolver::new(
            |pkg, cap| cap == "exact:http" && pkg != "pkg-b@1.0.0",
            |_vm, _pkg, _cap| Ok(Value::UNDEFINED),
        )));
        let err = deny_vm.load_module(bytes.clone()).unwrap_err();
        assert!(
            matches!(err, VmError::Verify(ref m) if m.contains("pkg-b@1.0.0")),
            "expected denied pkg-b error, got {err:?}"
        );
    }

    // 5. Loading with PROFILE_FETCH + per-package attenuated HostCap bindings SUCCEEDS!
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.set_runtime_profile(RuntimeProfile::CORE.with(PROFILE_FETCH));
    let cap_labels: Arc<Mutex<HashMap<u32, String>>> = Arc::new(Mutex::new(HashMap::new()));
    let cap_labels_for_invoke = cap_labels.clone();
    vm.host_cap_handler = Some(Box::new(move |vm, cap, args| {
        let url = args
            .first()
            .copied()
            .map(|v| vm.format_value(v))
            .unwrap_or_default();
        let pkg = cap_labels_for_invoke
            .lock()
            .unwrap()
            .get(&cap.0)
            .cloned()
            .unwrap_or_else(|| "unknown".into());
        let s = vm
            .alloc_str(&format!("{pkg}:{url}"))
            .map_err(|_| vm.make_range_error("oom"))?;
        Ok(Value::from_string(s))
    }));
    let next_cap_id = Arc::new(Mutex::new(100u32));
    let cap_labels_for_resolve = cap_labels.clone();
    vm.set_cap_resolver(Box::new(FnCapabilityResolver::new(
        |_pkg, cap| cap == "exact:http",
        move |vm, pkg, _cap| {
            let id = {
                let mut guard = next_cap_id.lock().unwrap();
                let cur = *guard;
                *guard += 1;
                cur
            };
            cap_labels_for_resolve
                .lock()
                .unwrap()
                .insert(id, pkg.to_string());
            let mut scope = vm.root_scope();
            let ns_ptr = alloc_object_with_proto(scope.vm(), ibex_value::HeapPtr32::NULL, 2)
                .map_err(|_| scope.vm().make_range_error("oom"))?;
            let h_ns = scope.root(Value::from_object(ns_ptr));
            let fetch_fn = make_host_cap_fn(scope.vm(), "fetch", HostCap(id))
                .map_err(|_| scope.vm().make_range_error("oom"))?;
            let ns_live = scope.get(h_ns);
            set_prop(scope.vm(), ns_live, "fetch", fetch_fn);
            Ok(scope.get(h_ns))
        },
    )));

    // Multi-package capability bundle MUST be rejected before lockdown_intrinsics_with_options(true).
    let unfrozen_err = vm.load_module_id(bytes.clone()).unwrap_err();
    assert!(
        matches!(unfrozen_err, VmError::Verify(ref m) if m.contains("frozen globalThis")),
        "multi-package cap bundle must require frozen globalThis, got {unfrozen_err:?}"
    );
    vm.lockdown_intrinsics_with_options(true);

    let ns = vm.run_module(bytes).unwrap();
    let r_ns = vm.push_root(ns);
    let rep = rprop(&mut vm, r_ns, "report");
    let r_rep = vm.push_root(rep);

    let a = rprop(&mut vm, r_rep, "a");
    let b = rprop(&mut vm, r_rep, "b");
    let sdk = rprop(&mut vm, r_rep, "sdk");
    let shadow = rprop(&mut vm, r_rep, "shadow");
    let sdk_typeof = rprop(&mut vm, r_rep, "sdkTypeof");
    let ungranted_typeof = rprop(&mut vm, r_rep, "ungrantedTypeof");

    assert_eq!(vm.format_value(a), "pkg-a@1.0.0:/a");
    assert_eq!(vm.format_value(b), "pkg-b@1.0.0:/b");
    assert_eq!(vm.format_value(sdk), "legacy-sdk@2.0.0:/sdk");
    assert_eq!(vm.format_value(shadow), "local-shadow");
    assert_eq!(vm.format_value(sdk_typeof), "function");
    assert_eq!(vm.format_value(ungranted_typeof), "undefined");
    assert_eq!(rprop(&mut vm, r_rep, "sdkGlobalUndef"), Value::TRUE);
    assert_eq!(rprop(&mut vm, r_rep, "ungrantedGlobalUndef"), Value::TRUE);
    assert_eq!(rprop(&mut vm, r_rep, "appGlobalUndef"), Value::TRUE);
    vm.pop_roots(r_ns);

    // 6a. Compile-time PackagePolicy fails closed on unauthorized capability with exact file:line:col!
    let mut no_cap_policy = PackagePolicy {
        default_deny_imports: true,
        default_deny_capabilities: true,
        ..Default::default()
    };
    no_cap_policy.allow_import("app@1.0.0", "pkg-a@1.0.0");
    let err = compile_with_resolver(
        "app/main.ts",
        &mut resolver,
        &CompileOptions {
            is_typescript: true,
            package_policy: Some(no_cap_policy),
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(
        err.message.contains("pkg-a/index.ts:2:") && err.message.contains("capability grant"),
        "unexpected capability policy error: {}",
        err.message
    );

    // 6b. Compile-time PackagePolicy fails closed on unauthorized cross-package import with exact file:line:col!
    let mut bad_edge_policy = PackagePolicy {
        default_deny_imports: true,
        default_deny_capabilities: true,
        ..Default::default()
    };
    bad_edge_policy
        .allow_import("app@1.0.0", "pkg-a@1.0.0")
        .allow_capability("pkg-a@1.0.0", "exact:http");
    let err2 = compile_with_resolver(
        "app/main.ts",
        &mut resolver,
        &CompileOptions {
            is_typescript: true,
            package_policy: Some(bad_edge_policy),
            ..Default::default()
        },
    )
    .unwrap_err();
    assert!(
        err2.message.contains("app/main.ts:3:") && err2.message.contains("not allowed to import"),
        "unexpected import edge policy error: {}",
        err2.message
    );

    // 7. Explicit required_profiles (`PROFILE_WEB_CORE | PROFILE_FS | PROFILE_CRYPTO`) checked at load.
    let prof_bytes = compile_source(
        "export const ok = 1;",
        &CompileOptions {
            return_module_namespace: true,
            required_profiles: PROFILE_WEB_CORE | PROFILE_FS | PROFILE_CRYPTO,
            ..Default::default()
        },
    )
    .unwrap();
    let mut vm_prof = Vm::new(VmConfig::default()).unwrap();
    assert!(vm_prof.load_module(prof_bytes.clone()).is_err());
    vm_prof.set_runtime_profile(
        RuntimeProfile::CORE
            .with(PROFILE_WEB_CORE)
            .with(PROFILE_FS)
            .with(PROFILE_CRYPTO),
    );
    let ns_ok = vm_prof.run_module(prof_bytes).unwrap();
    assert_eq!(prop(&mut vm_prof, ns_ok, "ok").as_f64(), Some(1.0));
}

// =============================================================================
// 6. LLP 0013: Manifest-Bound HostCapResolve, Relative-Path Confinement & exact:ws
// =============================================================================

#[test]
fn llp0013_host_cap_resolve_rejects_undeclared_crafted_ibc_and_enforces_relative_confinement() {
    // (a) Crafted .ibc without CapManifest calling BuiltinId::HostCapResolve(405) MUST fail closed
    //     even when a permissive CapabilityResolver is installed!
    let mut mb = ModuleBuilder::new();
    let pkg_id = mb.intern_string("app");
    let cap_id = mb.intern_string("exact:secret");
    let [p0, p1, p2, p3] = pkg_id.to_le_bytes();
    let [c0, c1, c2, c3] = cap_id.to_le_bytes();
    let [b0, b1] = 405u16.to_le_bytes();
    let code = vec![
        Opcode::LoadStr as u8, 0, p0, p1, p2, p3,
        Opcode::LoadStr as u8, 1, c0, c1, c2, c3,
        Opcode::CallBuiltin as u8, 2, b0, b1, 0, 2,
        Opcode::Ret as u8, 2,
    ];
    let name_str = mb.intern_string("<crafted>");
    let entry = mb.add_function(FuncBuild {
        name_str,
        num_regs: 4,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers: Vec::new(),
    });
    mb.set_entry(entry as u32);
    let crafted_no_manifest = mb.finish();

    let resolver_called = Arc::new(Mutex::new(0usize));
    let resolver_called_clone = resolver_called.clone();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.set_cap_resolver(Box::new(FnCapabilityResolver::new(
        |_, _| true,
        move |_, _, _| {
            *resolver_called_clone.lock().unwrap() += 1;
            Ok(Value::from_f64(999.0))
        },
    )));
    let err = vm.run_module(crafted_no_manifest).unwrap_err();
    assert!(
        matches!(err, VmError::Verify(ref m) if m.contains("inst.cap_undeclared"))
            || matches!(err, VmError::Thrown(ref m) if m.contains("undeclared capability")),
        "crafted .ibc calling HostCapResolve(405) without CapManifest MUST fail closed, got {err:?}"
    );
    assert_eq!(
        *resolver_called.lock().unwrap(),
        0,
        "CapabilityResolver::resolve MUST NOT be invoked for undeclared capabilities"
    );

    // (b) Crafted .ibc declaring ("pkg-a", "exact:http") trying to call HostCapResolve("app", "exact:secret")
    //     MUST also fail closed!
    let mut mb2 = ModuleBuilder::new();
    let pkg_id2 = mb2.intern_string("app");
    let cap_id2 = mb2.intern_string("exact:secret");
    let [p0, p1, p2, p3] = pkg_id2.to_le_bytes();
    let [c0, c1, c2, c3] = cap_id2.to_le_bytes();
    let code2 = vec![
        Opcode::LoadStr as u8, 0, p0, p1, p2, p3,
        Opcode::LoadStr as u8, 1, c0, c1, c2, c3,
        Opcode::CallBuiltin as u8, 2, b0, b1, 0, 2,
        Opcode::Ret as u8, 2,
    ];
    let name_str2 = mb2.intern_string("<crafted2>");
    let entry2 = mb2.add_function(FuncBuild {
        name_str: name_str2,
        num_regs: 4,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: code2,
        handlers: Vec::new(),
    });
    mb2.set_entry(entry2 as u32);
    let mut partial_manifest = CapManifest::default();
    partial_manifest.add_capability("pkg-a", "exact:http");
    mb2.set_cap_manifest(partial_manifest);
    let crafted_wrong_cap = mb2.finish();
    let err2 = vm.run_module(crafted_wrong_cap).unwrap_err();
    assert!(
        matches!(err2, VmError::Verify(ref m) if m.contains("inst.cap_undeclared"))
            || matches!(err2, VmError::Thrown(ref m) if m.contains("undeclared capability")),
        "crafted .ibc resolving capability outside its own CapManifest MUST fail closed, got {err2:?}"
    );
    assert_eq!(*resolver_called.lock().unwrap(), 0);

    // (c) Relative-path package confinement: even when pkg-a -> pkg-b bare import is allowed,
    //     relative ESM/CJS/dynamic imports escaping pkg-a into pkg-b MUST fail closed!
    let mut rel_res = MapResolver::new();
    rel_res
        .add(ResolvedModule {
            id: "pkg-b/internal.ts".into(),
            source: "export const secret = 42;".into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-b@1.0.0".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "pkg-a/bare-ok.ts".into(),
            source: r#"import { secret } from "pkg-b"; export const v = secret;"#.into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-a@1.0.0".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "pkg-a/esm-escape.ts".into(),
            source: r#"import { secret } from "../pkg-b/internal.ts"; export const v = secret;"#.into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-a@1.0.0".into(),
            side_effects: false,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "pkg-a/cjs-escape.js".into(),
            source: r#"const b = require("../pkg-b/internal.ts"); module.exports = b.secret;"#.into(),
            format: ModuleFormat::Cjs,
            package_id: "pkg-a@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "pkg-a/dyn-escape.ts".into(),
            source: r#"export const p = import("../pkg-b/internal.ts");"#.into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-a@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .edge("pkg-a/bare-ok.ts", "pkg-b", "pkg-b/internal.ts")
        .edge("pkg-a/esm-escape.ts", "../pkg-b/internal.ts", "pkg-b/internal.ts")
        .edge("pkg-a/cjs-escape.js", "../pkg-b/internal.ts", "pkg-b/internal.ts")
        .edge("pkg-a/dyn-escape.ts", "../pkg-b/internal.ts", "pkg-b/internal.ts");

    let mut policy = PackagePolicy {
        default_deny_imports: true,
        default_deny_capabilities: true,
        ..Default::default()
    };
    policy.allow_import("pkg-a@1.0.0", "pkg-b@1.0.0");

    // Bare import succeeds under allowed_imports.
    assert!(
        compile_with_resolver(
            "pkg-a/bare-ok.ts",
            &mut rel_res,
            &CompileOptions {
                is_typescript: true,
                return_module_namespace: true,
                package_policy: Some(policy.clone()),
                ..Default::default()
            },
        )
        .is_ok()
    );

    // Relative ESM, CJS, and dynamic imports crossing package_id MUST all fail closed!
    for entry_id in ["pkg-a/esm-escape.ts", "pkg-a/cjs-escape.js", "pkg-a/dyn-escape.ts"] {
        let err = compile_with_resolver(
            entry_id,
            &mut rel_res,
            &CompileOptions {
                is_typescript: entry_id.ends_with(".ts"),
                package_policy: Some(policy.clone()),
                ..Default::default()
            },
        )
        .unwrap_err();
        assert!(
            err.message.contains("escapes package") && err.message.contains(entry_id),
            "{entry_id} MUST fail closed on relative package escape, got: {}",
            err.message
        );
    }

    // (d) inject_globals: ["WebSocket"] maps to ("exact:ws", "WebSocket") with PROFILE_WS,
    //     while Exact3 host caps ("exact:mod/haptics", "exact:sqlite") carry profile_bit = 0.
    let mut ws_res = MapResolver::new();
    ws_res.add(ResolvedModule {
        id: "app/ws.ts".into(),
        source: r#"
            import { impact } from "exact:mod/haptics";
            import { open } from "exact:sqlite";
            export function go() { return [typeof WebSocket, typeof impact, typeof open]; }
        "#
        .into(),
        format: ModuleFormat::Esm,
        package_id: "app".into(),
        side_effects: true,
        inject_globals: vec!["WebSocket".into()],
    });
    let mut ws_policy = PackagePolicy {
        default_deny_imports: true,
        default_deny_capabilities: true,
        ..Default::default()
    };
    ws_policy
        .allow_capability("app", "exact:ws")
        .allow_capability("app", "exact:mod/haptics")
        .allow_capability("app", "exact:sqlite");
    let ws_bytes = compile_with_resolver(
        "app/ws.ts",
        &mut ws_res,
        &CompileOptions {
            is_typescript: true,
            return_module_namespace: true,
            package_policy: Some(ws_policy),
            ..Default::default()
        },
    )
    .unwrap();
    let ws_view = verify_module_header(&ws_bytes).unwrap();
    let ws_manifest = ws_view.cap_manifest().expect("manifest must be emitted");
    assert_eq!(
        ws_manifest.required_profiles, PROFILE_WS,
        "only exact:ws sets PROFILE_WS; Exact3 services exact:mod/* and exact:sqlite keep profile_bit = 0"
    );
    assert!(ws_manifest.capabilities.contains(&("app".into(), "exact:ws".into())));
    assert!(ws_manifest.capabilities.contains(&("app".into(), "exact:mod/haptics".into())));
    assert!(ws_manifest.capabilities.contains(&("app".into(), "exact:sqlite".into())));
}
