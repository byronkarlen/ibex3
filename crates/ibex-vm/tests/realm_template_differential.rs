use ibex_compile::{CompileOptions, compile_source};
use ibex_value::Value;
use ibex_vm::object::put_own_prop_unchecked;
use ibex_vm::string::heap_string_to_rust;
use ibex_vm::{CapCallback, CapSlot, Vm, VmConfig, VmError};
use std::cell::RefCell;
use std::rc::Rc;

const PRELUDE_MODULE: &str = r#"
globalThis.__buf = new Uint8Array([10, 20, 30, 40]);
globalThis.__state = { count: 0, log: [] };
globalThis.__boundAdd = (function(base) { return base + this.delta; }).bind({ delta: 5 });

globalThis.__runTurn = function(turnId, shouldThrow) {
    // Mutate external ArrayBuffer backing store (must be cleanly reset on next turn!)
    const beforeSum = __buf[0] + __buf[1] + __buf[2] + __buf[3];
    __buf[0] = (turnId * 7) & 255;
    __buf[3] = 255;

    // Mutate JS global state (must NOT leak to next turn!)
    __state.count += 1;
    __state.log.push("t:" + turnId);

    // Invoke prelude-captured BoundCallback (must survive template reset!)
    const boundRes = __boundAdd(turnId);

    // Invoke static prelude HostCap rebound per turn!
    const hostVal = __hostEmit(turnId, beforeSum);

    if (shouldThrow) {
        throw new RangeError("turn_boom:" + turnId + ":" + hostVal);
    }
    return beforeSum + ":" + __state.count + ":" + __state.log.length + ":" + boundRes + ":" + hostVal;
};
"#;

fn make_emit_callback(log: Rc<RefCell<Vec<(i32, i32)>>>, turn_salt: i32) -> CapCallback {
    Box::new(move |_vm, _slot, args| {
        let a = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0) as i32;
        let b = args.get(1).and_then(|v| v.as_f64()).unwrap_or(0.0) as i32;
        log.borrow_mut().push((a, b));
        Ok(Value::from_f64((a * 10 + b + turn_salt) as f64))
    })
}

fn value_as_string(vm: &Vm, v: Value) -> String {
    if v.is_string() {
        unsafe { heap_string_to_rust(&vm.heap, v.as_ptr().unwrap()) }
    } else {
        format!("{v:?}")
    }
}

fn run_turn_on_vm(vm: &mut Vm, turn_id: i32, should_throw: bool) -> Result<String, String> {
    let f = vm.get_global("__runTurn");
    let args = [Value::from_f64(turn_id as f64), Value::from_bool(should_throw)];
    match vm.call_value(f, Value::UNDEFINED, &args) {
        Ok(v) => Ok(value_as_string(vm, v)),
        Err(exc) => {
            let a_msg = vm.wk.message;
            let mv = ibex_vm::object::get_prop_by_atom(vm, exc, a_msg);
            Err(value_as_string(vm, mv))
        }
    }
}

#[test]
fn realm_template_with_prelude_caps_matches_fresh_vm_across_20_turns() {
    let bc = compile_source(PRELUDE_MODULE, &CompileOptions::default()).expect("compile");

    // 1. Build template VM once with static prelude HostCap + loaded module + mutable Uint8Array + BoundCallback.
    let mut tmpl_vm = Vm::new(VmConfig::default()).expect("tmpl vm");
    let (cap_val, cap_slot) = tmpl_vm.mint_prelude_cap("__hostEmit").expect("mint prelude cap");
    let g = tmpl_vm.roots.intrinsics.global_obj;
    let atom = tmpl_vm.roots.atoms.intern("__hostEmit");
    put_own_prop_unchecked(&mut tmpl_vm, g, atom, cap_val).expect("install prelude cap");
    tmpl_vm.run_module(bc.clone()).expect("init prelude module");

    let tmpl = tmpl_vm
        .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &[cap_slot])
        .expect("capture template with prelude cap");
    assert_eq!(tmpl.prelude_caps(), &[cap_slot]);

    // 2. Pooled VM shell reused across 20 turns (zero mmap per turn) vs fresh VM oracle per turn!
    let mut pooled = Vm::new(VmConfig::default()).expect("pooled vm");
    for turn in 0..20i32 {
        let should_throw = turn % 4 == 3;
        let salt = 100 + turn;

        // Fresh reference VM oracle
        let oracle_log = Rc::new(RefCell::new(Vec::new()));
        let mut fresh = Vm::new(VmConfig::default()).expect("fresh vm");
        let (fcap, _fslot) = fresh
            .mint_host_cap("__hostEmit", make_emit_callback(Rc::clone(&oracle_log), salt))
            .expect("mint oracle cap");
        let fg = fresh.roots.intrinsics.global_obj;
        let fatom = fresh.roots.atoms.intern("__hostEmit");
        put_own_prop_unchecked(&mut fresh, fg, fatom, fcap).expect("install oracle cap");
        fresh.run_module(bc.clone()).expect("run fresh");
        let expected = run_turn_on_vm(&mut fresh, turn, should_throw);

        // Pooled VM reset from RealmTemplate with rebound prelude HostCap
        let pooled_log = Rc::new(RefCell::new(Vec::new()));
        pooled
            .reset_from_template_with_caps(
                &tmpl,
                vec![(cap_slot, make_emit_callback(Rc::clone(&pooled_log), salt))],
            )
            .expect("reset_from_template_with_caps");
        let actual = run_turn_on_vm(&mut pooled, turn, should_throw);

        assert_eq!(actual, expected, "turn {turn} result/exception mismatch");
        assert_eq!(
            *pooled_log.borrow(),
            *oracle_log.borrow(),
            "turn {turn} host-cap side-effect trace mismatch"
        );
    }
}

#[test]
fn realm_template_refuses_init_time_cap_invocation_and_mismatched_rebinds() {
    // 1. Invoking a prelude HostCap during template init (even caught in try/catch!) disqualifies capture.
    let init_calling_cap = compile_source(
        r#"
        try { __preludeCap(); } catch (e) {}
        "#,
        &CompileOptions::default(),
    )
    .expect("compile");
    let mut vm = Vm::new(VmConfig::default()).expect("vm");
    let (cap_val, cap_slot) = vm.mint_prelude_cap("__preludeCap").expect("mint");
    let g = vm.roots.intrinsics.global_obj;
    let a = vm.roots.atoms.intern("__preludeCap");
    put_own_prop_unchecked(&mut vm, g, a, cap_val).expect("install");
    vm.run_module(init_calling_cap).expect("run");
    let err = vm
        .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &[cap_slot])
        .err()
        .expect("must reject capture after init-time cap invocation");
    assert!(
        matches!(err, VmError::Verify(ref m) if m.contains("invoked during initialization")),
        "unexpected error: {err:?}"
    );

    // 2. Valid prelude cap template refuses plain reset_from_template and wrong/missing bindings.
    let mut vm2 = Vm::new(VmConfig::default()).expect("vm2");
    let (c2, slot2) = vm2.mint_prelude_cap("__cap").expect("mint");
    let g2 = vm2.roots.intrinsics.global_obj;
    let a2 = vm2.roots.atoms.intern("__cap");
    put_own_prop_unchecked(&mut vm2, g2, a2, c2).expect("install");
    let tmpl = vm2
        .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &[slot2])
        .expect("capture");

    let mut target = Vm::new(VmConfig::default()).expect("target");
    assert!(target.reset_from_template(&tmpl).is_err());
    assert!(target.reset_from_template_with_caps(&tmpl, vec![]).is_err());
    let wrong_slot = CapSlot {
        slot: slot2.slot + 99,
        generation: 1,
    };
    assert!(
        target
            .reset_from_template_with_caps(
                &tmpl,
                vec![(wrong_slot, Box::new(|_, _, _| Ok(Value::UNDEFINED)))],
            )
            .is_err()
    );
}

#[test]
fn gate1_module_verifier_rejects_unapproved_ibc_and_offline_session_throws_frozen_cap_denied() {
    use ibex_compile::{
        ModuleFormat, ModuleResolver, PackagePolicy, ResolveError, ResolveRequest, ResolvedModule,
        compile_with_resolver,
    };
    use ibex_vm::modules_rt::{FnCapabilityResolver, RuntimeProfile};
    use std::sync::{Arc, Mutex};

    struct SingleModuleResolver {
        module: ResolvedModule,
    }
    impl ModuleResolver for SingleModuleResolver {
        fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
            if req.specifier == self.module.id {
                Ok(self.module.clone())
            } else if req.specifier.starts_with("exact:") {
                Ok(ResolvedModule {
                    id: req.specifier.to_string(),
                    source: String::new(),
                    format: ModuleFormat::VirtualCap,
                    package_id: req.importer_package.unwrap_or("app").to_string(),
                    side_effects: true,
                    inject_globals: Vec::new(),
                })
            } else {
                Err(ResolveError::new(format!("unknown specifier {}", req.specifier)))
            }
        }
    }

    // 1. Plain module with NO CapManifest must still pass through verify_module_load!
    let plain_bc = compile_source("export const x = 42;", &CompileOptions::default()).unwrap();
    let mut tampered_bc = plain_bc.clone();
    tampered_bc.push(0);
    let approved_plain = Arc::new(plain_bc.clone());

    let mut vm_plain = Vm::new(VmConfig::default()).unwrap();
    let expected = Arc::clone(&approved_plain);
    vm_plain.set_cap_resolver(Box::new(
        FnCapabilityResolver::new(|_, _| true, |vm, _, _| Ok(Value::from_f64(vm.modules.len() as f64)))
            .with_module_verifier(move |bytes, _manifest| {
                if bytes == expected.as_slice() {
                    Ok(())
                } else {
                    Err("artifact_approval_digest mismatch".into())
                }
            }),
    ));
    let err = vm_plain
        .run_module(tampered_bc)
        .expect_err("unapproved .ibc without CapManifest must fail closed at Gate 1");
    assert!(
        matches!(err, VmError::Verify(ref m) if m.contains("artifact_approval_digest mismatch")),
        "unexpected Gate 1 error: {err:?}"
    );
    vm_plain.run_module(plain_bc).expect("approved plain .ibc loads");

    // 2. Approved bundle importing exact:http loads even in an offline session (Gate 1 checks
    //    static policy, NOT live session!), and Gate 3 throws a frozen structured CAP_DENIED TypeError.
    let mut resolver = SingleModuleResolver {
        module: ResolvedModule {
            id: "app/index.js".into(),
            source: r#"
                import { fetch } from "exact:http";
                export function probeOffline() {
                    try {
                        fetch("https://api.example.com/v1");
                        return "UNEXPECTED_ALLOW";
                    } catch (e) {
                        return JSON.stringify({
                            isTypeError: e instanceof TypeError,
                            frozen: Object.isFrozen(e),
                            code: e.code,
                            reason: e.reason,
                            cap: e.cap,
                            codeWritable: Object.getOwnPropertyDescriptor(e, "code").writable,
                            codeConfigurable: Object.getOwnPropertyDescriptor(e, "code").configurable,
                        });
                    }
                }
            "#
            .into(),
            format: ModuleFormat::Esm,
            package_id: "app".into(),
            side_effects: true,
            inject_globals: vec![],
        },
    };
    let mut pkg_policy = PackagePolicy {
        default_deny_imports: true,
        default_deny_capabilities: true,
        ..Default::default()
    };
    pkg_policy.allow_capability("app", "exact:http");
    let bundle_bc = compile_with_resolver(
        "app/index.js",
        &mut resolver,
        &CompileOptions {
            return_module_namespace: true,
            package_policy: Some(pkg_policy),
            ..Default::default()
        },
    )
    .expect("compile exact:http bundle");

    let approved_bundle = Arc::new(bundle_bc.clone());
    let live_online = Arc::new(Mutex::new(false));
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.set_runtime_profile(RuntimeProfile::CORE.with(ibex_bc::PROFILE_FETCH));
    let live_for_cb = Arc::clone(&live_online);
    let expected_bundle = Arc::clone(&approved_bundle);
    vm.set_cap_resolver(Box::new(
        FnCapabilityResolver::new(
            |pkg, cap| pkg == "app" && cap == "exact:http",
            move |vm, _pkg, cap| {
                if cap != "exact:http" {
                    return Err(vm.make_cap_denied_error("outside_grant", cap, "unsupported cap"));
                }
                let live_flag = Arc::clone(&live_for_cb);
                let (fetch_fn, _slot) = vm
                    .mint_host_cap(
                        "fetch",
                        Box::new(move |vm, _slot, _args| {
                            if !*live_flag.lock().unwrap() {
                                return Err(vm.make_cap_denied_error(
                                    "outside_grant",
                                    "exact:http",
                                    "offline session has no http grant",
                                ));
                            }
                            let s = vm.alloc_str("ONLINE_OK").map_err(|_| vm.make_range_error("oom"))?;
                            Ok(Value::from_string(s))
                        }),
                    )
                    .map_err(|_| vm.make_range_error("oom"))?;
                let r_fn = vm.push_root(fetch_fn);
                let ns = ibex_vm::object::alloc_object_with_proto(vm, ibex_value::HeapPtr32::NULL, 2)
                    .map_err(|_| vm.make_range_error("oom"))?;
                let r_ns = vm.push_root(Value::from_object(ns));
                let a_fetch = vm.roots.atoms.intern("fetch");
                let ns_ptr = vm.root_at(r_ns).as_ptr().unwrap();
                let fn_v = vm.root_at(r_fn);
                put_own_prop_unchecked(vm, ns_ptr, a_fetch, fn_v).map_err(|_| vm.make_range_error("oom"))?;
                let out = vm.root_at(r_ns);
                vm.pop_roots(r_fn);
                Ok(out)
            },
        )
        .with_module_verifier(move |bytes, manifest| {
            if bytes != expected_bundle.as_slice() {
                return Err("bundle digest mismatch".into());
            }
            if manifest.is_none() {
                return Err("missing CapManifest".into());
            }
            Ok(())
        }),
    ));

    let ns = vm.run_module(bundle_bc).expect("Gate 1 allows approved bundle even offline");
    let r_ns = vm.push_root(ns);
    let a_probe = vm.roots.atoms.intern("probeOffline");
    let ns_live = vm.root_at(r_ns);
    let probe_fn = ibex_vm::object::get_prop_by_atom(&mut vm, ns_live, a_probe);
    let r_probe = vm.push_root(probe_fn);
    let f1 = vm.root_at(r_probe);
    let res = vm.call_value(f1, Value::UNDEFINED, &[]).expect("probe returns json");
    assert_eq!(
        value_as_string(&vm, res),
        r#"{"isTypeError":true,"frozen":true,"code":"CAP_DENIED","reason":"outside_grant","cap":"exact:http","codeWritable":false,"codeConfigurable":false}"#
    );

    // Flip live session online without reloading bundle -> cached closure immediately reflects live policy!
    *live_online.lock().unwrap() = true;
    let f2 = vm.root_at(r_probe);
    let res2 = vm.call_value(f2, Value::UNDEFINED, &[]).expect("probe after online");
    assert_eq!(value_as_string(&vm, res2), "UNEXPECTED_ALLOW");
    vm.pop_roots(r_ns);
}

#[test]
fn pooled_realm_template_rebinds_prelude_ctor_cap_and_isolates_live_session_grants() {
    use std::sync::{Arc, Mutex};

    let prelude_src = r#"
    globalThis.__runSession = function(envKey, url) {
        const sock = new __CapSocket(url);
        const isInst = sock instanceof __CapSocket;
        let envVal;
        try {
            envVal = "ok:" + __capEnvGet(envKey);
        } catch (e) {
            envVal = "err:" + e.code + ":" + e.reason + ":" + e.cap + ":" + Object.isFrozen(e);
        }
        return JSON.stringify({ isInst, url: sock.url, envVal });
    };
    "#;
    let bc = compile_source(prelude_src, &CompileOptions::default()).unwrap();

    // Build shared immutable RealmTemplate with a frozen prelude prototype + prelude ctor cap + prelude fn cap.
    let mut tmpl_vm = Vm::new(VmConfig::default()).unwrap();
    let obj_proto = tmpl_vm.roots.intrinsics.object_proto;
    let proto_ptr = ibex_vm::object::alloc_object_with_proto(&mut tmpl_vm, obj_proto, 2).unwrap();
    let proto_val = Value::from_object(proto_ptr);
    let r_proto = tmpl_vm.push_root(proto_val);
    ibex_vm::object::freeze_object(&mut tmpl_vm, proto_ptr);

    let (ctor_val, ctor_slot) = tmpl_vm
        .mint_prelude_ctor_cap("CapSocket", tmpl_vm.root_at(r_proto))
        .expect("mint prelude ctor cap");
    let r_ctor = tmpl_vm.push_root(ctor_val);
    let (env_val, env_slot) = tmpl_vm
        .mint_prelude_cap("envGet")
        .expect("mint prelude env cap");
    let r_env = tmpl_vm.push_root(env_val);

    let g = tmpl_vm.roots.intrinsics.global_obj;
    let a_sock = tmpl_vm.roots.atoms.intern("__CapSocket");
    let a_env = tmpl_vm.roots.atoms.intern("__capEnvGet");
    let ctor_v = tmpl_vm.root_at(r_ctor);
    let env_v = tmpl_vm.root_at(r_env);
    put_own_prop_unchecked(&mut tmpl_vm, g, a_sock, ctor_v).unwrap();
    put_own_prop_unchecked(&mut tmpl_vm, g, a_env, env_v).unwrap();
    tmpl_vm.pop_roots(r_proto);

    tmpl_vm.run_module(bc).unwrap();
    let tmpl = tmpl_vm
        .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &[ctor_slot, env_slot])
        .expect("capture template with prelude ctor + fn caps");

    // Rebind onto a pooled VM across two sessions with disjoint live session grants!
    let mut pooled = Vm::new(VmConfig::default()).unwrap();
    for (session_idx, allowed_key, allowed_prefix) in [
        (1, "API_KEY", "wss://sess1.example/"),
        (2, "OTHER_KEY", "wss://sess2.example/"),
    ] {
        let live_allowed_key = Arc::new(Mutex::new(Some(allowed_key.to_string())));
        let key_cb_state = Arc::clone(&live_allowed_key);
        let prefix = allowed_prefix.to_string();

        let ctor_cb: CapCallback = Box::new(move |vm, _slot, args| {
            let url = args
                .first()
                .map(|v| value_as_string(vm, *v))
                .unwrap_or_default();
            if !url.starts_with(&prefix) {
                return Err(vm.make_cap_denied_error("outside_grant", "exact:ws", "origin denied"));
            }
            // Retrieve the frozen prototype directly from __CapSocket.prototype on the reset VM!
            let ctor = vm.get_global("__CapSocket");
            let a_proto = vm.wk.prototype;
            let p_val = ibex_vm::object::get_prop_by_atom(vm, ctor, a_proto);
            let inst = ibex_vm::object::alloc_object_with_proto(vm, p_val.as_ptr().unwrap(), 2)
                .map_err(|_| vm.make_range_error("oom"))?;
            let r_inst = vm.push_root(Value::from_object(inst));
            let s = vm.alloc_str(&url).map_err(|_| vm.make_range_error("oom"))?;
            let a_url = vm.roots.atoms.intern("url");
            let inst_ptr = vm.root_at(r_inst).as_ptr().unwrap();
            put_own_prop_unchecked(vm, inst_ptr, a_url, Value::from_string(s))
                .map_err(|_| vm.make_range_error("oom"))?;
            let out = vm.root_at(r_inst);
            vm.pop_roots(r_inst);
            Ok(out)
        });

        let env_cb: CapCallback = Box::new(move |vm, _slot, args| {
            let req = args
                .first()
                .map(|v| value_as_string(vm, *v))
                .unwrap_or_default();
            let guard = key_cb_state.lock().unwrap();
            match guard.as_deref() {
                Some(k) if k == req => {
                    let v = format!("secret-{session_idx}");
                    let s = vm.alloc_str(&v).map_err(|_| vm.make_range_error("oom"))?;
                    Ok(Value::from_string(s))
                }
                None => Err(vm.make_cap_denied_error("revoked", "exact:env", "env revoked")),
                _ => Err(vm.make_cap_denied_error("outside_grant", "exact:env", "env key denied")),
            }
        });

        pooled
            .reset_from_template_with_caps(&tmpl, vec![(ctor_slot, ctor_cb), (env_slot, env_cb)])
            .expect("reset pooled VM with prelude ctor + fn caps");

        let k_ok = Value::from_string(pooled.alloc_str(allowed_key).unwrap());
        let r_k = pooled.push_root(k_ok);
        let u_ok = Value::from_string(pooled.alloc_str(&format!("{allowed_prefix}live")).unwrap());
        let r_u = pooled.push_root(u_ok);
        let run_fn1 = pooled.get_global("__runSession");
        let a0 = pooled.root_at(r_k);
        let a1 = pooled.root_at(r_u);
        let out = pooled.call_value(run_fn1, Value::UNDEFINED, &[a0, a1]).unwrap();
        pooled.pop_roots(r_k);
        assert_eq!(
            value_as_string(&pooled, out),
            format!(
                r#"{{"isInst":true,"url":"{allowed_prefix}live","envVal":"ok:secret-{session_idx}"}}"#
            )
        );

        // Live mid-session narrowing (revoking env grant) takes effect immediately on the next call!
        *live_allowed_key.lock().unwrap() = None;
        let k2 = Value::from_string(pooled.alloc_str(allowed_key).unwrap());
        let r_k2 = pooled.push_root(k2);
        let u2 = Value::from_string(pooled.alloc_str(&format!("{allowed_prefix}live2")).unwrap());
        let r_u2 = pooled.push_root(u2);
        let run_fn2 = pooled.get_global("__runSession");
        let b0 = pooled.root_at(r_k2);
        let b1 = pooled.root_at(r_u2);
        let out2 = pooled.call_value(run_fn2, Value::UNDEFINED, &[b0, b1]).unwrap();
        pooled.pop_roots(r_k2);
        assert_eq!(
            value_as_string(&pooled, out2),
            format!(
                r#"{{"isInst":true,"url":"{allowed_prefix}live2","envVal":"err:CAP_DENIED:revoked:exact:env:true"}}"#
            )
        );
    }
}

#[test]
fn security_hardening_esm_freeze_cjs_strict_template_cache_and_reentrant_resolver() {
    use ibex_compile::{
        ModuleFormat, ModuleResolver, PackagePolicy, ResolveError, ResolveRequest, ResolvedModule,
        compile_with_resolver,
    };
    use ibex_vm::modules_rt::CapabilityResolver;
    use std::collections::HashMap;

    struct MapResolver {
        files: HashMap<String, (String, ModuleFormat, String)>,
    }
    impl ModuleResolver for MapResolver {
        fn resolve(&mut self, req: ResolveRequest<'_>) -> Result<ResolvedModule, ResolveError> {
            let key = match req.specifier {
                "./a.mjs" => "a.mjs",
                "./b.mjs" => "b.mjs",
                "./counter.mjs" => "counter.mjs",
                "./empty.mjs" => "empty.mjs",
                "shared-cjs" => "shared.cjs",
                "exact:reenter" => {
                    return Ok(ResolvedModule {
                        id: "exact:reenter".into(),
                        source: String::new(),
                        format: ModuleFormat::VirtualCap,
                        package_id: req.importer_package.unwrap_or("app").into(),
                        side_effects: true,
                        inject_globals: Vec::new(),
                    });
                }
                other => other,
            };
            let (src, fmt, pkg) = self
                .files
                .get(key)
                .ok_or_else(|| ResolveError::new(format!("not found: {key}")))?;
            Ok(ResolvedModule {
                id: key.into(),
                source: src.clone(),
                format: *fmt,
                package_id: pkg.clone(),
                side_effects: true,
                inject_globals: Vec::new(),
            })
        }
    }

    // 1. Multi-file tagged template collision (identical byte offsets) + frozen ESM namespaces
    //    (live `let` bindings preserved, `.then` mutation blocked, 0-export ESM frozen) +
    //    PackagePolicy::strict() freezing shared CJS module.exports.
    let mut files = HashMap::new();
    files.insert(
        "a.mjs".into(),
        (
            "export const tag = (s) => s;\nexport function getT() { return tag`alpha`; }\n".into(),
            ModuleFormat::Esm,
            "app".into(),
        ),
    );
    files.insert(
        "b.mjs".into(),
        (
            "export const tag = (s) => s;\nexport function getT() { return tag`beta!`; }\n".into(),
            ModuleFormat::Esm,
            "app".into(),
        ),
    );
    files.insert(
        "counter.mjs".into(),
        (
            "export let count = 1;\nexport function inc() { count += 1; }\n".into(),
            ModuleFormat::Esm,
            "app".into(),
        ),
    );
    files.insert(
        "empty.mjs".into(),
        ("const internalOnly = 1;\n".into(), ModuleFormat::Esm, "app".into()),
    );
    files.insert(
        "shared.cjs".into(),
        (
            "module.exports = { token: 'ok', count: 7 };\n".into(),
            ModuleFormat::Cjs,
            "pkg-shared".into(),
        ),
    );
    files.insert(
        "entry.mjs".into(),
        (
            r#"
            import { getT as getA } from "./a.mjs";
            import { getT as getB } from "./b.mjs";
            import * as counter from "./counter.mjs";
            import * as emptyNs from "./empty.mjs";
            import shared from "shared-cjs";

            const ta1 = getA();
            const ta2 = getA();
            const tb1 = getB();
            const tplDistinct = ta1 === ta2 && ta1 !== tb1 && ta1[0] === "alpha" && tb1[0] === "beta!"
                && Object.isFrozen(ta1) && Object.isFrozen(tb1)
                && globalThis["\0#tpl_cache"] === undefined;

            const before = counter.count;
            counter.inc();
            const after = counter.count;
            let nsThenThrew = false;
            try { counter.then = () => {}; } catch (e) { nsThenThrew = e instanceof TypeError; }
            let emptyNsThrew = false;
            try { emptyNs.x = 1; } catch (e) { emptyNsThrew = e instanceof TypeError; }
            const esmOk = before === 1 && after === 2
                && Object.isFrozen(counter) && !Object.isExtensible(counter)
                && Object.isFrozen(emptyNs) && !Object.isExtensible(emptyNs)
                && nsThenThrew && emptyNsThrew;

            let cjsMutThrew = false;
            try { shared.token = "pwn"; } catch (e) { cjsMutThrew = e instanceof TypeError; }
            const cjsOk = Object.isFrozen(shared) && cjsMutThrew && shared.token === "ok";

            export const summary = JSON.stringify({ tplDistinct, esmOk, cjsOk });
            "#
            .into(),
            ModuleFormat::Esm,
            "app".into(),
        ),
    );

    let mut policy = PackagePolicy::strict();
    policy.allow_import("app", "pkg-shared");
    let opts = CompileOptions {
        package_policy: Some(policy),
        return_module_namespace: true,
        ..CompileOptions::default()
    };
    let mut resolver = MapResolver { files };
    let ibc = compile_with_resolver("entry.mjs", &mut resolver, &opts).expect("compile bundle");

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.lockdown_intrinsics_with_options(true);
    let ns = vm.run_module(ibc.clone()).expect("run bundle");
    let a_sum = vm.roots.atoms.intern("summary");
    let sv = ibex_vm::object::get_prop_by_atom(&mut vm, ns, a_sum);
    assert_eq!(
        value_as_string(&vm, sv),
        r#"{"tplDistinct":true,"esmOk":true,"cjsOk":true}"#
    );

    // 2. RealmTemplate::verify_host_caps rejects a HostCap hidden inside BoundCallback::BoundFn!
    {
        let mut cap_vm = Vm::new(VmConfig::default()).unwrap();
        let (cap_val, _slot) = cap_vm
            .mint_host_cap("secretCap", Box::new(|_, _, _| Ok(Value::TRUE)))
            .unwrap();
        let g = cap_vm.roots.intrinsics.global_obj;
        let a_cap = cap_vm.roots.atoms.intern("__secretCap");
        put_own_prop_unchecked(&mut cap_vm, g, a_cap, cap_val).unwrap();
        let bind_ibc = compile_source(
            "globalThis.__bound = Function.prototype.bind.call(function(x){ return x; }, null, __secretCap); delete globalThis.__secretCap;",
            &CompileOptions::default(),
        )
        .unwrap();
        cap_vm.run_module(bind_ibc).unwrap();
        let err = cap_vm.capture_realm_template().err().expect("must reject HostCap in BoundCallback");
        assert!(matches!(err, VmError::Verify(_)), "expected Verify error, got {err:?}");
    }

    // 3. Re-entrant load_module_id inside CapabilityResolver::resolve fails closed with VmError::Verify.
    {
        struct ReentrantResolver {
            nested_ibc: Vec<u8>,
            nested_err: std::sync::Arc<std::sync::Mutex<Option<String>>>,
        }
        impl CapabilityResolver for ReentrantResolver {
            fn allows(&self, _package_id: &str, _cap_spec: &str) -> bool {
                true
            }
            fn resolve(
                &mut self,
                vm: &mut Vm,
                _package_id: &str,
                _cap_spec: &str,
            ) -> Result<Value, Value> {
                match vm.load_module_id(self.nested_ibc.clone()) {
                    Ok(_) => *self.nested_err.lock().unwrap() = Some("unexpected ok".into()),
                    Err(e) => *self.nested_err.lock().unwrap() = Some(format!("{e:?}")),
                }
                Ok(Value::UNDEFINED)
            }
        }
        let mut rfiles = HashMap::new();
        rfiles.insert(
            "reentry.mjs".into(),
            (
                "import cap from 'exact:reenter'; export const v = cap;\n".into(),
                ModuleFormat::Esm,
                "app".into(),
            ),
        );
        let mut rres = MapResolver { files: rfiles };
        let cap_ibc = compile_with_resolver(
            "reentry.mjs",
            &mut rres,
            &CompileOptions {
                return_module_namespace: true,
                ..CompileOptions::default()
            },
        )
        .unwrap();
        let nested_ibc = compile_source("1 + 1;", &CompileOptions::default()).unwrap();
        let nested_err = std::sync::Arc::new(std::sync::Mutex::new(None));
        let mut vm_re = Vm::new(VmConfig::default()).unwrap();
        vm_re.set_cap_resolver(Box::new(ReentrantResolver {
            nested_ibc,
            nested_err: std::sync::Arc::clone(&nested_err),
        }));
        let _ = vm_re.run_module(cap_ibc);
        let msg = nested_err.lock().unwrap().clone().expect("resolver ran");
        assert!(
            msg.contains("Verify") && msg.contains("re-entrant"),
            "expected re-entrant load_module_id Verify error, got {msg}"
        );
    }
}

/// @ref LLP 0007.003#21-preserving-funcexecmetaaot_fn-in-realmtemplate — AOT pointers survive RealmTemplate reset
#[test]
fn realm_template_preserves_aot_fn_across_resets() {
    use ibex_vm::abi::{CallFrame, DISPATCH_OK, IBEX_AOT_ABI_VERSION, IbexAotFn, VmState};
    use std::sync::atomic::{AtomicU64, Ordering};

    static AOT_CALLS: AtomicU64 = AtomicU64::new(0);
    unsafe extern "C" fn stub_aot_add(
        _vm: *mut VmState,
        fp: *mut CallFrame,
        out_ret: *mut u64,
    ) -> i32 {
        AOT_CALLS.fetch_add(1, Ordering::Relaxed);
        let a = Value(unsafe { *(*fp).regs }).as_f64().unwrap_or(0.0);
        unsafe { *out_ret = Value::from_f64(a + 100.0).raw() };
        DISPATCH_OK
    }

    let ibc = compile_source(
        "function addOne(x) { return x + 1; } globalThis.addOne = addOne;",
        &CompileOptions {
            is_script: true,
            ..CompileOptions::default()
        },
    )
    .unwrap();
    let hash = ibex_vm::aot_rt::fnv1a64(&ibc);

    let mut cap_vm = Vm::new(VmConfig::default()).unwrap();
    cap_vm.load_module(ibc).unwrap();
    let fns: [Option<IbexAotFn>; 2] = [None, Some(stub_aot_add)];
    cap_vm
        .register_aot_functions(hash, IBEX_AOT_ABI_VERSION, &fns)
        .unwrap();
    cap_vm.run_loaded_module_stepped().unwrap();
    let fn_val = cap_vm.get_global("addOne");
    let tmpl = cap_vm.capture_realm_template_with_root(fn_val).unwrap();

    // 1. Resetting the SAME VM must keep AOT active on turn 1 and subsequent turns!
    AOT_CALLS.store(0, Ordering::Relaxed);
    for turn in 0..4 {
        let f = cap_vm.reset_from_template_with_root(&tmpl).unwrap();
        let res = cap_vm
            .call_value(f, Value::UNDEFINED, &[Value::from_f64(turn as f64)])
            .unwrap();
        assert_eq!(res.as_f64(), Some(turn as f64 + 100.0));
    }
    assert_eq!(AOT_CALLS.load(Ordering::Relaxed), 4);

    // 2. Resetting a BRAND-NEW pooled VM shell must ALSO execute via AOT immediately!
    let mut fresh_vm = Vm::new(VmConfig::default()).unwrap();
    for turn in 0..3 {
        let f = fresh_vm.reset_from_template_with_root(&tmpl).unwrap();
        let res = fresh_vm
            .call_value(f, Value::UNDEFINED, &[Value::from_f64(turn as f64)])
            .unwrap();
        assert_eq!(res.as_f64(), Some(turn as f64 + 100.0));
    }
    assert_eq!(AOT_CALLS.load(Ordering::Relaxed), 7);
}

/// @ref LLP 0007.003#22-oδ-shapetablerewind_to-with-sound-pic-invalidation — O(Δ) ShapeTable rewind + PIC soundness
#[test]
fn realm_template_shape_rewind_pic_soundness_and_taint_fallback() {
    let ibc = compile_source(
        r#"
        globalThis.tmplObj = { base: 7 };
        globalThis.tmplProto = { p: 1 };
        globalThis.tmplChild = Object.create(globalThis.tmplProto);
        function runTurn(mode) {
            if (mode === 0) {
                // Dynamically create shape S with { a: slot 0, b: slot 1 } and warm GetById PIC on `.a`
                const o = {}; o.a = 11; o.b = 22;
                return readA(o) + o["b"];
            } else if (mode === 1) {
                // After rewind, shape ID S is recycled for { x: slot 0, a: slot 1 }!
                // If PIC were stale, readA(o) would wrongly read slot 0 (100) instead of slot 1 (99)!
                const o = {}; o.x = 100; o.a = 99;
                return readA(o) + o["x"];
            } else {
                // Taint a template shape in-place / bump proto_epoch on a mutable template prototype
                Object.freeze(globalThis.tmplObj);
                globalThis.tmplProto.leakedProp = 123;
                return globalThis.tmplObj.base + globalThis.tmplChild.leakedProp;
            }
        }
        function readA(o) { return o.a; }
        globalThis.runTurn = runTurn;
        "#,
        &CompileOptions {
            is_script: true,
            ..CompileOptions::default()
        },
    )
    .unwrap();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let run_fn = vm.get_global("runTurn");
    let tmpl = vm.capture_realm_template_with_root(run_fn).unwrap();

    // First reset establishes rewind base; record base shape count.
    let f0 = vm.reset_from_template_with_root(&tmpl).unwrap();
    let base_shapes = vm.shapes.len();
    let r0 = vm
        .call_value(f0, Value::UNDEFINED, &[Value::from_f64(0.0)])
        .unwrap();
    assert_eq!(r0.as_f64(), Some(33.0));
    assert!(vm.shapes.len() > base_shapes, "turn 0 should append new shapes");

    // Second reset rewinds shapes to base_shapes and MUST invalidate recycled-shape PICs!
    let f1 = vm.reset_from_template_with_root(&tmpl).unwrap();
    assert_eq!(vm.shapes.len(), base_shapes, "ShapeTable::rewind_to must restore exact base len");
    let r1 = vm
        .call_value(f1, Value::UNDEFINED, &[Value::from_f64(1.0)])
        .unwrap();
    assert_eq!(r1.as_f64(), Some(199.0), "recycled shape ID must NOT hit stale PIC slot 0!");

    // 30 repeated resets keep shape count bounded and deterministic.
    for i in 0..30 {
        let f = vm.reset_from_template_with_root(&tmpl).unwrap();
        assert_eq!(vm.shapes.len(), base_shapes);
        let mode = (i & 1) as f64;
        let r = vm.call_value(f, Value::UNDEFINED, &[Value::from_f64(mode)]).unwrap();
        assert_eq!(r.as_f64(), Some(if i & 1 == 0 { 33.0 } else { 199.0 }));
    }

    // Taint turn: mutates template object + Object.prototype -> next reset falls back cleanly to clone!
    let ft = vm.reset_from_template_with_root(&tmpl).unwrap();
    let rt = vm
        .call_value(ft, Value::UNDEFINED, &[Value::from_f64(2.0)])
        .unwrap();
    assert_eq!(rt.as_f64(), Some(130.0));

    let f_after = vm.reset_from_template_with_root(&tmpl).unwrap();
    assert_eq!(vm.shapes.len(), base_shapes);
    // Verify template object is unfrozen again and Object.prototype.leakedProp is gone!
    let r_after = vm
        .call_value(f_after, Value::UNDEFINED, &[Value::from_f64(0.0)])
        .unwrap();
    assert_eq!(r_after.as_f64(), Some(33.0));
    let check_ibc = compile_source(
        "globalThis.tmplObj.base = 42; globalThis.__chk = globalThis.tmplObj.base + (typeof globalThis.tmplChild.leakedProp === 'undefined' ? 1000 : 0);",
        &CompileOptions { is_script: true, ..CompileOptions::default() },
    )
    .unwrap();
    vm.run_module(check_ibc).unwrap();
    assert_eq!(vm.get_global("__chk").as_f64(), Some(1042.0));
}

/// @ref LLP 0007.004#22-selective-pic-pruning-on-shapetablerewind_to-cratesibex-vmsrcrealm_templaters — selective PIC pruning preserves SYNTH_SHAPE_* PICs while pruning reclaimed shapes
#[test]
fn realm_template_selective_pic_pruning_and_shallow_global_shape() {
    let ibc = compile_source(
        r#"
        const RE = /abc/;
        function checkReq(s, mode) {
            const u8 = new Uint8Array(4);
            const ok = s.startsWith("hello") && RE.test(s) && u8.byteLength === 4;
            const o = mode === 0 ? { a: 10, b: 20 } : { x: 77, a: 33 };
            return (ok ? 1000 : 0) + readA(o) + (typeof globalThis.perReqCap === "number" ? globalThis.perReqCap : 0);
        }
        function readA(o) { return o.a; }
        globalThis.checkReq = checkReq;
        "#,
        &CompileOptions {
            is_script: true,
            ..CompileOptions::default()
        },
    )
    .unwrap();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.slow_stats.detail = true;
    vm.run_module(ibc).unwrap();
    let fn_val = vm.get_global("checkReq");
    let tmpl = vm.capture_realm_template_with_root(fn_val).unwrap();

    // Warm turn 0
    let mut non_obj_after_turn0 = 0u64;
    for turn in 0..10 {
        let f = vm.reset_from_template_with_root(&tmpl).unwrap();
        let rf = vm.push_root(f);
        // Add 4 per-request globals to globalThis (must NOT build 60-entry prop_maps on shallow children!)
        vm.set_global("perReqCap", Value::from_f64(5.0)).unwrap();
        vm.set_global("perReqExtra1", Value::from_f64(1.0)).unwrap();
        vm.set_global("perReqExtra2", Value::from_f64(2.0)).unwrap();
        vm.set_global("perReqExtra3", Value::from_f64(3.0)).unwrap();
        let s = vm.alloc_ascii_fast(b"hello_abc").unwrap();
        let f_live = vm.root_at(rf);
        let res = vm
            .call_value(f_live, Value::UNDEFINED, &[Value::from_string(s), Value::from_f64((turn & 1) as f64)])
            .unwrap();
        vm.pop_roots(rf);
        assert_eq!(res.as_f64(), Some(if turn & 1 == 0 { 1015.0 } else { 1038.0 }));
        if turn == 0 {
            non_obj_after_turn0 = vm.slow_stats.get_id_non_obj;
        }
    }
    // String.prototype.startsWith PIC (SYNTH_SHAPE_STRING) MUST stay warm across resets 1..9!
    // Under IBEX_GC_STRESS=1, every allocation triggers a moving GC that intentionally advances
    // `proto_epoch` and forces full IC invalidation on reset for relocation soundness, so only
    // assert zero slow-path re-misses when GC stress is off.
    if !vm.heap.gc_stress {
        assert_eq!(
            vm.slow_stats.get_id_non_obj, non_obj_after_turn0,
            "SYNTH_SHAPE_STRING PIC must survive ShapeTable::rewind_to selective PIC pruning"
        );
    }
}

#[test]
fn realm_template_prewarms_handler_mod_strings_and_atoms() {
    let ibc = compile_source(
        r#"
        function handle(flag) {
            const o = {
                asciiKey: "never_run_before_capture",
                latinVal: "caf\xE9_value",
                utf16Val: "日本語🚀",
            };
            return flag ? (o.asciiKey + "|" + o.latinVal + "|" + o.utf16Val) : o.asciiKey.length;
        }
        globalThis.__handle = handle;
        "#,
        &CompileOptions::default(),
    )
    .unwrap();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let h = vm.get_global("__handle");
    // Capture template BEFORE `handle` has ever executed!
    let tmpl = vm.capture_realm_template_with_root(h).unwrap();

    let atoms_before = vm.roots.atoms.cells.len();
    for turn in 0..4 {
        let f = vm.reset_from_template_with_root(&tmpl).unwrap();
        // Object literal templates inside the unexecuted handler must already be pre-warmed.
        assert!(
            vm.modules[0].obj_tmpls.iter().all(|t| t.ready != 0),
            "expected all handler obj_tmpls to be pre-warmed in RealmTemplate"
        );
        let rf = vm.push_root(f);
        let f_live = vm.root_at(rf);
        let out = vm
            .call_value(f_live, Value::UNDEFINED, &[Value::from_bool(turn % 2 == 0)])
            .unwrap();
        vm.pop_roots(rf);
        if turn % 2 == 0 {
            let s = unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, out.as_ptr().unwrap()) };
            assert_eq!(s, "never_run_before_capture|café_value|日本語🚀");
        } else {
            assert_eq!(out.as_f64(), Some(24.0));
        }
        // All ASCII/UTF-16 handler atoms were pre-warmed into the template, so executing `handle`
        // adds zero new atoms to `AtomTable`.
        assert_eq!(vm.roots.atoms.cells.len(), atoms_before);
    }
}

#[test]
fn wave11_template_prefix_module_reuse_and_in_place_external_restore() {
    let base_ibc = compile_source(
        r#"
        const buf = new Uint8Array(64);
        for (let i = 0; i < 64; i++) buf[i] = i + 1;
        globalThis.__buf = buf;
        globalThis.__readSum = function() {
            let s = 0;
            for (let i = 0; i < globalThis.__buf.length; i++) s += globalThis.__buf[i];
            return s;
        };
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    let extra_ibc = compile_source(
        r#"
        for (let i = 0; i < globalThis.__buf.length; i++) globalThis.__buf[i] = 99;
        globalThis.__extra = 777;
        "#,
        &CompileOptions::default(),
    )
    .unwrap();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.run_module(base_ibc).unwrap();
    let tmpl = vm.capture_realm_template().unwrap();
    let base_mods = vm.modules.len();

    // Mutate the captured external ArrayBuffer AND append an extra module, then reset 5 times:
    // every reset must truncate extra modules back to base_mods and restore original buffer bytes.
    for _ in 0..5 {
        vm.run_module(extra_ibc.clone()).unwrap();
        assert_eq!(vm.modules.len(), base_mods + 1);
        assert_eq!(vm.get_global("__extra").as_f64(), Some(777.0));
        vm.reset_from_template(&tmpl).unwrap();
        assert_eq!(vm.modules.len(), base_mods);
        assert!(vm.get_global("__extra").is_undefined());
        let f = vm.get_global("__readSum");
        let sum = vm.call_value(f, Value::UNDEFINED, &[]).unwrap();
        assert_eq!(sum.as_f64(), Some((64 * 65 / 2) as f64));
    }
}
