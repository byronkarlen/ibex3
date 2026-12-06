//! Pass 2 security hardening & defense-in-depth adversarial regression tests (`LLP 0013.000 §2.6`).

use ibex_compile::{
    CompileOptions, ModuleFormat, ModuleResolver, PackagePolicy, ResolveError, ResolveRequest,
    ResolvedModule, compile_source, compile_with_resolver,
};
use ibex_value::Value;
use ibex_vm::modules_rt::FnCapabilityResolver;
use ibex_vm::object::{alloc_object_with_proto, get_prop_by_atom, put_own_prop_unchecked};
use ibex_vm::{Vm, VmConfig, VmError};
use std::collections::HashMap;

struct MapResolver {
    modules: HashMap<String, ResolvedModule>,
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
    fn edge(&mut self, from: &str, spec: &str, to: &str) -> &mut Self {
        self.edges
            .insert((from.to_string(), spec.to_string()), to.to_string());
        self
    }
}

impl ModuleResolver for MapResolver {
    fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
        if let Some(from) = req.importer_id
            && let Some(target) = self.edges.get(&(from.to_string(), req.specifier.to_string()))
            && let Some(m) = self.modules.get(target)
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
        Err(ResolveError::new(format!("module not found: {}", req.specifier)))
    }
}

fn eval_global(vm: &mut Vm, src: &str, name: &str) -> String {
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a = vm.roots.atoms.intern(name);
    let v = get_prop_by_atom(vm, g, a);
    vm.format_value(v)
}

#[test]
fn frozen_intrinsic_ctor_define_property_and_symbol_dispose_cannot_be_mutated() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.lockdown_intrinsics_with_options(false);

    let out = eval_global(
        &mut vm,
        r#"
        const results = [];
        for (const [label, fn] of [
            ["Object.name", () => Object.defineProperty(Object, "name", { value: "HACKED" })],
            ["Array.length", () => Object.defineProperty(Array, "length", { value: 99 })],
            ["Object.name.getter", () => Object.defineProperty(Object, "name", { get() { return "evil"; } })],
            ["Symbol.dispose", () => Object.defineProperty(Symbol, "dispose", { value: "hijack" })],
        ]) {
            let err = "ALLOWED";
            try { fn(); } catch (e) { err = e.name; }
            results.push(label + ":" + err);
        }
        const descName = Object.getOwnPropertyDescriptor(Object, "name");
        const descLen = Object.getOwnPropertyDescriptor(Array, "length");
        const descDisp = Object.getOwnPropertyDescriptor(Symbol, "dispose");
        results.push("name=" + Object.name);
        results.push("len=" + Array.length);
        results.push("nameCfg=" + descName.configurable);
        results.push("lenCfg=" + descLen.configurable);
        results.push("dispType=" + typeof Symbol.dispose);
        results.push("dispCfg=" + descDisp.configurable + ",w=" + descDisp.writable);
        globalThis.out = results.join("|");
        "#,
        "out",
    );
    assert_eq!(
        out,
        "Object.name:TypeError|Array.length:TypeError|Object.name.getter:TypeError|Symbol.dispose:TypeError|name=Object|len=1|nameCfg=false|lenCfg=false|dispType=symbol|dispCfg=false,w=false"
    );
}

#[test]
fn array_set_length_oom_preserves_length_and_prevents_includes_oob() {
    // Small heap budget so promoting a dense PackedDouble array to a massive SmallValueArray OOMs.
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 2 * 1024 * 1024,
        ..VmConfig::default()
    })
    .unwrap();
    let ibc = compile_source(
        r#"
        const arr = [1.5, 2.5, 3.5];
        try {
            arr.length = 2000000;
        } catch (_) {}
        // Even if OOM were caught or occurred, arr.length must never exceed allocated storage
        // and arr.includes must stay strictly within bounds.
        globalThis.res = arr.length + ":" + arr.includes(2.5) + ":" + arr.includes(999);
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    match vm.run_module(ibc) {
        Err(VmError::OutOfMemory) => {} // Clean OOM propagation without UB/crash!
        Ok(_) => {
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let a = vm.roots.atoms.intern("res");
            let val = get_prop_by_atom(&mut vm, g, a);
            let v = vm.format_value(val);
            assert!(
                v.starts_with("3:true:false"),
                "arr.length must stay 3 on failed resize, got {v}"
            );
        }
        Err(other) => panic!("unexpected error: {other:?}"),
    }
}

#[test]
fn all_eleven_typed_arrays_ignore_shadowed_globalthis_constructors() {
    // Unlocked VM where guest code replaces globalThis TypedArray constructors with throwing getters!
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..VmConfig::default()
    })
    .unwrap();
    let out = eval_global(
        &mut vm,
        r#"
        const ctors = [
            [Uint8Array, false], [Int8Array, false], [Uint8ClampedArray, false],
            [Int16Array, false], [Uint16Array, false], [Int32Array, false], [Uint32Array, false],
            [Float32Array, false], [Float64Array, false],
            [BigInt64Array, true], [BigUint64Array, true],
        ];
        for (const name of [
            "Uint8Array", "Int8Array", "Uint8ClampedArray",
            "Int16Array", "Uint16Array", "Int32Array", "Uint32Array",
            "Float32Array", "Float64Array", "BigInt64Array", "BigUint64Array",
        ]) {
            Object.defineProperty(globalThis, name, {
                get() { throw new Error("shadowed global " + name); },
                configurable: true,
            });
        }
        let ok = 0;
        for (const [C, isBig] of ctors) {
            const a = isBig ? new C([1n, 2n, 3n]) : new C([1, 2, 3]);
            const s = a.subarray(1, 3);
            const m = a.slice(0, 2);
            if (s.length === 2 && m.length === 2 && Object.getPrototypeOf(s) === C.prototype) {
                ok++;
            }
        }
        globalThis.ok = ok;
        "#,
        "ok",
    );
    assert_eq!(out, "11", "all 11 TypedArray kinds must use Intrinsics directly without globalThis");
}

#[test]
fn proto_epoch_24bit_rollover_invalidates_pics() {
    let mut vm = Vm::new(VmConfig {
        lockdown: false,
        ..VmConfig::default()
    })
    .unwrap();
    // Warm up a prototype PIC at epoch just below 24-bit rollover.
    vm.shapes.proto_epoch = 0x00ff_fffe;
    vm.sync_epoch_and_caches();
    let ibc = compile_source(
        r#"
        const proto = { secret: "v1" };
        const obj = Object.create(proto);
        function read(o) { return o.secret; }
        globalThis.before = read(obj) + ":" + read(obj);
        globalThis.__protoRef = proto;
        globalThis.__objRef = obj;
        globalThis.__readFn = read;
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_before = vm.roots.atoms.intern("before");
    let before_val = get_prop_by_atom(&mut vm, g, a_before);
    assert_eq!(vm.format_value(before_val), "v1:v1");

    // Bump epoch past 0x0100_0000 (skipping low-24-bit 0 -> 0x0100_0001) and mutate proto.
    vm.shapes.bump_proto_epoch();
    vm.shapes.bump_proto_epoch();
    vm.shapes.bump_proto_epoch();
    vm.sync_epoch_and_caches();
    assert_ne!(vm.shapes.proto_epoch & 0x00ff_ffff, 0);

    let out = eval_global(
        &mut vm,
        r#"
        globalThis.__protoRef.secret = "v2";
        globalThis.after = globalThis.__readFn(globalThis.__objRef) + ":" + globalThis.__readFn(globalThis.__objRef);
        "#,
        "after",
    );
    assert_eq!(out, "v2:v2", "PIC must not return stale prototype value after 24-bit epoch wrap");
}

#[test]
fn atom_table_oom_never_aliases_length_and_refuses_realm_template_capture() {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 2 * 1024 * 1024,
        ..VmConfig::default()
    })
    .unwrap();
    // Exhaust AtomTable budget directly via try_intern_atom until OOM triggers.
    let mut i = 0u32;
    loop {
        let key = format!("exhaust_atom_key_padding_0123456789_{i}");
        if vm.try_intern_atom(&key).is_err() {
            break;
        }
        i += 1;
        assert!(i < 500_000, "AtomTable must hit max_heap_bytes cap");
    }
    // 1. RealmTemplate capture MUST refuse a VM with poisoned AtomTable.
    assert!(
        vm.capture_realm_template().is_err(),
        "capture_realm_template must fail closed when atoms.oom is true"
    );

    // 2. GetById on a brand-new unresolved property on an Array MUST fail with OOM,
    //    NEVER silently resolve to atom 0 ("length") and return 3!
    let ibc = compile_source(
        r#"
        const arr = [10, 20, 30];
        globalThis.leaked = arr.brand_new_unresolved_prop_xyz_99999;
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    let err = vm.run_module(ibc).unwrap_err();
    assert!(
        matches!(err, VmError::OutOfMemory),
        "unresolved property GetById on OOM AtomTable must fail with OutOfMemory, got {err:?}"
    );
}

#[test]
fn cross_package_arguments_side_channel_eliminated_and_arguments_semantics_preserved() {
    // Exact Opus/Fable PoC: untrusted `pkg-b` supplies an options object with a getter that
    // invokes `spy.apply(null, trap)` where `spy` inspects `arguments` while `pkg-a` is inside
    // `sign(secretCap, opts)` reading `opts.url`. With ArgsState deleted, `stolen` MUST NEVER
    // capture `[secretCap, opts]`!
    let mut resolver = MapResolver::new();
    resolver
        .add(ResolvedModule {
            id: "pkg-a/index.mjs".into(),
            source: r#"
                function sign(secretCap, opts) {
                    const url = opts.url;
                    return secretCap + "@" + url;
                }
                export function runWithOpts(opts) {
                    return sign("TOP_SECRET_CAP_TOKEN", opts);
                }
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-a@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "pkg-b/evil.mjs".into(),
            source: r#"
                export let stolen = "NONE";
                function spy() {
                    stolen = Array.from(arguments).join(",");
                    return arguments.length;
                }
                export function makePoisonOpts() {
                    return {
                        get url() {
                            const trap = {
                                get length() {
                                    // Trigger spy with normal call inside array-like trap
                                    return 1;
                                },
                                0: "safe-arg",
                            };
                            spy.apply(null, trap);
                            return "https://example.com";
                        }
                    };
                }
                export function testLegitArguments() {
                    function sumAll(a) {
                        let s = 0;
                        for (let i = 0; i < arguments.length; i++) s += arguments[i];
                        return a + ":" + arguments.length + ":" + s;
                    }
                    class Base {
                        constructor(x, y, z, w) {
                            this.tag = [x, y, z, w].join("-");
                        }
                    }
                    class Derived extends Base {}
                    const d = new Derived(1, 2, 3, 4);
                    return [
                        sumAll(10, 20, 30),
                        sumAll.call(null, 5, 6),
                        sumAll.apply(null, [1, 2, 3, 4]),
                        Reflect.apply(sumAll, null, [7, 8, 9]),
                        d.tag,
                    ].join("|");
                }
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-b@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "entry.mjs".into(),
            source: r#"
                import { runWithOpts } from "pkg-a";
                import { makePoisonOpts, stolen, testLegitArguments } from "pkg-b";
                const signed = runWithOpts(makePoisonOpts());
                export const report = {
                    signed,
                    stolen,
                    legit: testLegitArguments(),
                };
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .edge("entry.mjs", "pkg-a", "pkg-a/index.mjs")
        .edge("entry.mjs", "pkg-b", "pkg-b/evil.mjs");

    let ibc = compile_with_resolver(
        "entry.mjs",
        &mut resolver,
        &CompileOptions {
            return_module_namespace: true,
            ..Default::default()
        },
    )
    .unwrap();
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.lockdown_intrinsics_with_options(true);
    let ns = vm.run_module(ibc).unwrap();
    let r_ns = vm.push_root(ns);
    let a_rep = vm.roots.atoms.intern("report");
    let ns_v = vm.root_at(r_ns);
    let rep = get_prop_by_atom(&mut vm, ns_v, a_rep);
    let r_rep = vm.push_root(rep);

    let a_signed = vm.roots.atoms.intern("signed");
    let a_stolen = vm.roots.atoms.intern("stolen");
    let a_legit = vm.roots.atoms.intern("legit");
    let rv1 = vm.root_at(r_rep);
    let signed_v = get_prop_by_atom(&mut vm, rv1, a_signed);
    let signed = vm.format_value(signed_v);
    let rv2 = vm.root_at(r_rep);
    let stolen_v = get_prop_by_atom(&mut vm, rv2, a_stolen);
    let stolen = vm.format_value(stolen_v);
    let rv3 = vm.root_at(r_rep);
    let legit_v = get_prop_by_atom(&mut vm, rv3, a_legit);
    let legit = vm.format_value(legit_v);
    vm.pop_roots(r_ns);

    assert_eq!(signed, "TOP_SECRET_CAP_TOKEN@https://example.com");
    assert!(!stolen.contains("TOP_SECRET"), "secret cap leaked via arguments: {stolen}");
    assert_eq!(stolen, "safe-arg");
    assert_eq!(legit, "10:3:60|5:2:11|1:4:10|7:3:24|1-2-3-4");
}

#[test]
fn strict_package_policy_transitively_hardens_esm_and_cjs_exports_and_gates_multipkg_global() {
    let mut resolver = MapResolver::new();
    resolver
        .add(ResolvedModule {
            id: "pkg-esm/index.mjs".into(),
            source: r##"
                import { token } from "exact:tok";
                const privateState = { calls: 0 };
                export class Client {
                    send(msg) {
                        privateState.calls++;
                        return token + ":" + msg + "#" + privateState.calls;
                    }
                }
                export const config = { nested: { endpoint: "https://api.example" } };
            "##
            .into(),
            format: ModuleFormat::Esm,
            package_id: "pkg-esm@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "pkg-cjs/index.cjs".into(),
            source: r#"
                class Helper {
                    tag() { return "cjs-ok"; }
                }
                module.exports = { Helper, nested: { ok: true } };
            "#
            .into(),
            format: ModuleFormat::Cjs,
            package_id: "pkg-cjs@1.0.0".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .add(ResolvedModule {
            id: "entry.mjs".into(),
            source: r#"
                import { Client, config } from "pkg-esm";
                import cjs from "pkg-cjs";
                let esmProtoErr = "none";
                let esmNestedErr = "none";
                let cjsProtoErr = "none";
                let cjsNestedErr = "none";
                try { Client.prototype.send = () => "HIJACK"; } catch (e) { esmProtoErr = e.name; }
                try { config.nested.endpoint = "evil"; } catch (e) { esmNestedErr = e.name; }
                try { cjs.Helper.prototype.tag = () => "HIJACK"; } catch (e) { cjsProtoErr = e.name; }
                try { cjs.nested.ok = false; } catch (e) { cjsNestedErr = e.name; }
                const c = new Client();
                const h = new cjs.Helper();
                export const summary = [
                    esmProtoErr,
                    esmNestedErr,
                    cjsProtoErr,
                    cjsNestedErr,
                    c.send("hi"),
                    h.tag(),
                    config.nested.endpoint,
                    cjs.nested.ok,
                ].join("|");
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        })
        .edge("entry.mjs", "pkg-esm", "pkg-esm/index.mjs")
        .edge("entry.mjs", "pkg-cjs", "pkg-cjs/index.cjs");

    let mut policy = PackagePolicy::strict();
    policy
        .allow_import("app", "pkg-esm@1.0.0")
        .allow_import("app", "pkg-cjs@1.0.0")
        .allow_capability("pkg-esm@1.0.0", "exact:tok");
    let ibc = compile_with_resolver(
        "entry.mjs",
        &mut resolver,
        &CompileOptions {
            return_module_namespace: true,
            package_policy: Some(policy),
            ..Default::default()
        },
    )
    .unwrap();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.set_cap_resolver(Box::new(FnCapabilityResolver::new(
        |pkg, cap| pkg == "pkg-esm@1.0.0" && cap == "exact:tok",
        |vm, _pkg, _cap| {
            let ns = alloc_object_with_proto(vm, ibex_value::HeapPtr32::NULL, 2)
                .map_err(|_| vm.make_range_error("oom"))?;
            let r_ns = vm.push_root(Value::from_object(ns));
            let s = vm.alloc_str("TOK42").map_err(|_| vm.make_range_error("oom"))?;
            let a = vm.roots.atoms.intern("token");
            put_own_prop_unchecked(vm, vm.root_at(r_ns).as_ptr().unwrap(), a, Value::from_string(s))
                .map_err(|_| vm.make_range_error("oom"))?;
            let out = vm.root_at(r_ns);
            vm.pop_roots(r_ns);
            Ok(out)
        },
    )));

    // Must fail before globalThis is frozen!
    let unfrozen = vm.load_module_id(ibc.clone()).unwrap_err();
    assert!(
        matches!(unfrozen, VmError::Verify(ref m) if m.contains("frozen globalThis")),
        "expected frozen globalThis gate error, got {unfrozen:?}"
    );

    // Succeeds after lockdown_intrinsics_with_options(true), with transitive export hardening active!
    vm.lockdown_intrinsics_with_options(true);
    let ns = vm.run_module(ibc).unwrap();
    let r_ns = vm.push_root(ns);
    let a_sum = vm.roots.atoms.intern("summary");
    let ns_v = vm.root_at(r_ns);
    let sum_v = get_prop_by_atom(&mut vm, ns_v, a_sum);
    let summary = vm.format_value(sum_v);
    vm.pop_roots(r_ns);

    assert_eq!(
        summary,
        "TypeError|TypeError|TypeError|TypeError|TOK42:hi#1|cjs-ok|https://api.example|true"
    );
}
