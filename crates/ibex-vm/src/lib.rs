//! Ibex 3 JavaScript / TypeScript virtual machine runtime (`ibex-vm`).
//!
//! Zero parser/compiler (`oxc`) dependencies in the default runtime build so the stripped
//! `ibex3` binary stays tiny (< 1 MiB) and boots faster than Hermes.
//!
//! @ref LLP 0001#3-core-vm-architecture — ibex3 VM runtime

pub mod abi;
pub mod aot_rt;
pub mod array;
pub mod array_generic;
pub mod aux_budget;
pub mod bigint;
pub mod builtin_ids;
pub mod builtins;
pub mod builtins_extra;
pub mod callbacks;
pub mod cap_table;
pub mod cap_table_core;
pub mod coerce;
pub mod collection_hash;
pub mod collections;
pub mod console;
pub mod dataview;
pub mod date;
pub mod descriptor;
pub mod diagnostics;
pub mod es2024_ops;
pub mod es2024_wave;
mod es2024_wave2;
pub mod fast_host;
pub mod fast_host_desc;
pub mod fast_host_str;
pub mod fast_paths;
pub mod fast_paths_w17;
pub mod fast_paths_w18;
pub mod fast_paths_w21;
#[cfg(test)]
mod fast_paths_w19;
#[cfg(test)]
mod fast_paths_w20;
pub mod fuel;
pub mod host;
pub mod inspect_fmt;
pub mod inspect_hooks;
pub mod interrupt;
#[cfg(feature = "intl")]
pub mod intl_bridge;
pub mod intrinsics;
pub mod iter_ops;
pub mod compact_slow;
pub mod json;
pub mod json_stringify;
pub mod lockdown;
pub(crate) mod pic_cache;
pub mod modules_rt;
pub mod object;
pub mod object_es2024;
mod object_fast;
pub mod promise;
pub mod promise_es2024;
pub mod proxy;
pub mod realm_template;
pub mod regexp;
pub(crate) mod regexp_dfa;
pub mod regexp_es2024;
pub mod regexp_exec;
mod regexp_fast;
pub mod regexp_js;
pub mod regexp_parse;
pub mod regexp_unicode;
pub mod root;
pub mod shape;
pub mod simd;
pub mod slow;
pub mod slow_stats;
pub mod snapshot;
pub mod stack_trace;
pub mod string;
pub mod string_es2024;
pub mod string_ops;
pub mod subsystems;
pub mod subsystems_init;
pub mod symbol;
pub mod typed_array;
pub mod typed_array_es2024;
pub mod typed_array_methods;
#[cfg(feature = "shared-memory")]
pub mod typed_array_shared;
pub mod verify_hooks;
pub mod vm;
pub mod weakref;
#[cfg(feature = "web-apis")]
pub mod web_apis;

#[cfg(test)]
mod object_tests;

pub use builtins::{
    ExternalNativeFn, alloc_external_native_fn, alloc_external_native_method, make_host_cap_fn,
    register_external_native, register_named_external_native,
};
#[cfg(feature = "shared-memory")]
pub use typed_array_shared::SharedMemSlot;
pub use cap_table::{CapCallback, CapSlot, CapTable, MethodCapCallback, RevocationEpoch};
pub use console::ConsoleState;
pub use diagnostics::{
    MAX_TRACKED_UNHANDLED_REJECTIONS, OomSource, RealmDescription, StopContext, StopReason,
    ThrownReport,
};
pub use host::{
    AbortHookCallback, AbortHookTable, ConsoleLevel, HostClock, HostConsole, HostCryptoRng,
    HostEnv, HostPromise, HostRng, HostRngSource, HostRoot, HostRootSlot,
};
pub use ibex_heap::HeapStats;
pub use inspect_fmt::{InspectFormatOptions, format_console_args, format_inspect, summarize_value_shape};
pub use interrupt::{InterruptHandle, InterruptKind, PauseReason};
pub use realm_template::RealmTemplate;
pub use root::{Handle, HandleSlice, RootScope};
pub use snapshot::{
    restore_snapshot, restore_snapshot_with_caps, save_snapshot, save_snapshot_with_prelude_caps,
};
pub use vm::{RunOutcome, Vm, VmConfig, VmError};

#[cfg(test)]
mod tests {
    use super::*;
    use ibex_bc::{Emitter, ExceptionHandler, FuncBuild, LiteralConst, ModuleBuilder, Opcode};
    use ibex_value::{HostCap, Value};
    use std::sync::{Arc, Mutex};

    #[test]
    fn tight_numeric_loop_and_inc_and_jless() {
        // Compute sum_{i=0}^{9999} i = 49995000 using IncAndJLessN
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("main");
        let mut e = Emitter::new();
        e.emit_u8(Opcode::LoadZero, 0); // r0 = sum = 0
        e.emit_u8(Opcode::LoadZero, 1); // r1 = i = 0
        e.emit_u8_i32(Opcode::LoadI32, 2, 10_000); // r2 = 10000
        let loop_top = e.pos();
        e.emit_u8_u8_u8(Opcode::AddN, 0, 0, 1); // sum += i
        let (inc_start, inc_patch) = e.emit_jcond2(Opcode::IncAndJLessN, 1, 2);
        e.patch_i16(inc_start, inc_patch, loop_top);
        e.emit_u8(Opcode::Ret, 0);

        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 4,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let res = vm.run_module(bytes).unwrap();
        assert_eq!(res.as_f64(), Some(49_995_000.0));
    }

    #[test]
    fn four_shape_pic_dot_product_and_object_templates() {
        // Allocate 4 different object shapes via NewObjectWithBuffer + PutOwnBySlot,
        // then sum o.x * o.y + o.z across a loop exercising a 4-entry polymorphic IC!
        let mut mb = ModuleBuilder::new();
        let s_main = mb.intern_string("main");
        let s_x = mb.intern_string("x");
        let s_y = mb.intern_string("y");
        let s_z = mb.intern_string("z");
        let s_a = mb.intern_string("a");
        let s_b = mb.intern_string("b");

        let t0 = mb.add_obj_template(vec![
            (s_x, LiteralConst::F64(2.0)),
            (s_y, LiteralConst::F64(3.0)),
            (s_z, LiteralConst::F64(4.0)),
        ]);
        let t1 = mb.add_obj_template(vec![
            (s_a, LiteralConst::F64(0.0)),
            (s_x, LiteralConst::F64(5.0)),
            (s_y, LiteralConst::F64(6.0)),
            (s_z, LiteralConst::F64(7.0)),
        ]);
        let t2 = mb.add_obj_template(vec![
            (s_b, LiteralConst::F64(0.0)),
            (s_a, LiteralConst::F64(0.0)),
            (s_x, LiteralConst::F64(8.0)),
            (s_y, LiteralConst::F64(9.0)),
            (s_z, LiteralConst::F64(10.0)),
        ]);
        let t3 = mb.add_obj_template(vec![
            (s_z, LiteralConst::F64(1.0)),
            (s_y, LiteralConst::F64(2.0)),
            (s_x, LiteralConst::F64(3.0)),
        ]);

        let mut e = Emitter::new();
        e.emit_u8_u16(Opcode::NewArray, 0, 4); // r0 = arr
        for (i, t) in [t0, t1, t2, t3].into_iter().enumerate() {
            e.emit_u8_u16(Opcode::NewObjectWithBuffer, 1, t);
            e.emit_u8_i8(Opcode::LoadI8, 2, i as i8);
            e.emit_u8_u8_u8(Opcode::PutByVal, 0, 2, 1);
        }
        e.emit_u8(Opcode::LoadZero, 3); // r3 = acc
        e.emit_u8(Opcode::LoadZero, 4); // r4 = i
        e.emit_u8_i32(Opcode::LoadI32, 5, 400); // r5 = 400 iterations
        let top = e.pos();
        e.emit_u8_u8_i8(Opcode::BitAndI8N, 6, 4, 3); // r6 = i & 3
        e.emit_u8_u8_u8(Opcode::GetByVal, 7, 0, 6); // r7 = arr[i & 3]
        e.emit_u8_u8_u16_u8(Opcode::GetById, 8, 7, s_x as u16, 0);
        e.emit_u8_u8_u16_u8(Opcode::GetById, 9, 7, s_y as u16, 1);
        e.emit_u8_u8_u16_u8(Opcode::GetById, 10, 7, s_z as u16, 2);
        e.emit_u8_u8_u8(Opcode::MulN, 8, 8, 9);
        e.emit_u8_u8_u8(Opcode::AddN, 8, 8, 10);
        e.emit_u8_u8_u8(Opcode::AddN, 3, 3, 8);
        let (js, jp) = e.emit_jcond2(Opcode::IncAndJLessN, 4, 5);
        e.patch_i16(js, jp, top);
        e.emit_u8(Opcode::Ret, 3);

        let fid = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 12,
            num_params: 0,
            num_ics: 3,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let res = vm.run_module(bytes).unwrap();
        // Each 4-item cycle: (2*3+4) + (5*6+7) + (8*9+10) + (3*2+1) = 10 + 37 + 82 + 7 = 136; * 100 = 13600
        assert_eq!(res.as_f64(), Some(13_600.0));
    }

    #[test]
    fn closure_upvalues_calls_and_try_catch() {
        // inner(x): loads upval cell c0, adds x, stores back, returns new val
        // main(): c = cell(10); fn = closure(inner, [c]); fn(5); try { throw fn(7); } catch (e) { return e; }
        let mut mb = ModuleBuilder::new();
        let s_inner = mb.intern_string("inner");
        let s_main = mb.intern_string("main");

        let mut ei = Emitter::new();
        ei.emit_u8_u8(Opcode::GetUpval, 1, 0); // r1 = cell
        ei.emit_u8_u8(Opcode::LoadCell, 2, 1); // r2 = *cell
        ei.emit_u8_u8_u8(Opcode::Add, 2, 2, 0); // r2 += arg0
        ei.emit_u8_u8(Opcode::StoreCell, 1, 2); // *cell = r2
        ei.emit_u8(Opcode::Ret, 2);
        let inner_id = mb.add_function(FuncBuild {
            name_str: s_inner,
            num_regs: 4,
            num_params: 1,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: ei.finish(),
            handlers: vec![],
        });

        let mut em = Emitter::new();
        em.emit_u8_i8(Opcode::LoadI8, 0, 10);
        em.emit_u8_u8(Opcode::NewCell, 1, 0); // r1 = cell(10)
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, inner_id, 1);
        em.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 0, 1);
        // Call fn(5): base=3 -> r3=callee, r4=this, r5=5
        em.emit_u8_u8(Opcode::Mov, 3, 2);
        em.emit_u8(Opcode::LoadUndef, 4);
        em.emit_u8_i8(Opcode::LoadI8, 5, 5);
        em.emit_u8_u8_u8(Opcode::Call, 6, 3, 1);
        // try { Call fn(7); throw result } catch (r7) { return r7 }
        let try_start = em.pos() as u32;
        em.emit_u8_i8(Opcode::LoadI8, 5, 7);
        em.emit_u8_u8_u8(Opcode::Call, 6, 3, 1);
        em.emit_u8(Opcode::Throw, 6);
        let try_end = em.pos() as u32;
        let handler_pc = em.pos() as u32;
        em.emit_u8(Opcode::Ret, 7);

        let main_id = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 8,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![ExceptionHandler {
                try_start,
                try_end,
                handler_pc,
                exc_reg: 7,
                pad: 0,
            }],
        });
        mb.set_entry(main_id as u32);
        let bytes = mb.finish();

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let res = vm.run_module(bytes).unwrap();
        assert_eq!(res.as_f64(), Some(22.0));
    }

    #[test]
    fn capability_security_immutable_proto_override_safe_and_host_cap() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        assert!(vm.locked_down);

        // 1. Direct mutation of Object.prototype MUST fail (TypeError)!
        let obj_proto = Value::from_object(vm.roots.intrinsics.object_proto);
        let atom_pollute = vm.roots.atoms.intern("polluted");
        assert!(
            object::put_prop_with_ic(&mut vm, obj_proto, atom_pollute, Value::TRUE, None).is_err()
        );

        // 2. Override-safe `[[Set]]` on a derived user object inheriting from Object.prototype
        //    MUST SUCCEED (e.g., `o.toString = custom` shadows without mutating Object.prototype)!
        let obj_proto_ptr = vm.roots.intrinsics.object_proto;
        let derived = object::alloc_object_with_proto(&mut vm, obj_proto_ptr, 4).unwrap();
        let atom_to_str = vm.wk.to_string;
        assert!(
            object::put_prop_with_ic(
                &mut vm,
                Value::from_object(derived),
                atom_to_str,
                Value::from_f64(99.0),
                None,
            )
            .is_ok()
        );
        assert_eq!(
            object::get_prop_by_atom(&mut vm, Value::from_object(derived), atom_to_str).as_f64(),
            Some(99.0)
        );
        // Object.prototype.toString remains intact!
        let obj_proto_live = Value::from_object(vm.roots.intrinsics.object_proto);
        assert!(object::get_prop_by_atom(&mut vm, obj_proto_live, atom_to_str).is_object());

        // 3. Unforgeable HostCap invocation
        let called = Arc::new(Mutex::new(Vec::<(u32, f64)>::new()));
        let called_clone = called.clone();
        vm.host_cap_handler = Some(Box::new(move |_vm, cap, args| {
            let n = args.first().and_then(|v| v.as_f64()).unwrap_or(0.0);
            called_clone.lock().unwrap().push((cap.0, n));
            Ok(Value::from_f64(n * 2.0))
        }));
        let cap_fn = make_host_cap_fn(&mut vm, "hostDouble", HostCap(42)).unwrap();
        let r = vm
            .call_value(cap_fn, Value::UNDEFINED, &[Value::from_f64(21.0)])
            .unwrap();
        assert_eq!(r.as_f64(), Some(42.0));
        assert_eq!(*called.lock().unwrap(), vec![(42, 21.0)]);
    }

    #[test]
    fn json_parse_and_stringify_roundtrip() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let src = r#"{"a":1,"b":[2,3.5,"hi",true,null],"c":{"nested":42}}"#;
        let parsed = json::json_parse(&mut vm, src).unwrap();
        let out = json::json_stringify(&mut vm, parsed).unwrap();
        assert_eq!(vm.format_value(out), src);
    }

    #[test]
    fn es2024_regexp_bigint_promise_collections_proxy_and_snapshot() {
        let mut vm = Vm::new(VmConfig::default()).unwrap();

        // 1. RegExp exec + String.replace with named group
        let re = regexp_js::alloc_regexp(&mut vm, r"(?<w>[a-z]+)-(\d+)", "g").unwrap();
        let r_re = vm.push_root(re);
        let s = Value::from_string(vm.alloc_str("foo-12 bar-34").unwrap());
        let r_s = vm.push_root(s);
        let repl = Value::from_string(vm.alloc_str("$2:$<w>").unwrap());
        let s_live = vm.root_at(r_s);
        let re_live = vm.root_at(r_re);
        let replaced =
            regexp_js::string_replace_regexp(&mut vm, s_live, re_live, repl, false).unwrap();
        assert_eq!(vm.format_value(replaced), "12:foo 34:bar");
        vm.pop_roots(r_re);

        // 2. BigInt arbitrary precision (> 64 bits)
        let big = bigint::BigIntVal::from_i64(2)
            .pow(&bigint::BigIntVal::from_i64(100))
            .unwrap();
        let bi_val = bigint::alloc_bigint(&mut vm, &big).unwrap();
        let r_bi = vm.push_root(bi_val);
        let bi_cur = vm.root_at(r_bi);
        assert_eq!(vm.format_value(bi_cur), "1267650600228229401496703205376");

        // 3. Map & Set SameValueZero + Symbol
        let m = collections::builtin_map_ctor(&mut vm, &[]).unwrap();
        let r_m = vm.push_root(m);
        let m1 = vm.root_at(r_m);
        let _ =
            collections::builtin_map_method(&mut vm, m1, &[Value::NAN, Value::from_f64(77.0)], 1)
                .unwrap();
        let m2 = vm.root_at(r_m);
        let got = collections::builtin_map_method(&mut vm, m2, &[Value::NAN], 0).unwrap();
        assert_eq!(got.as_f64(), Some(77.0));
        assert_eq!(
            collections::collection_size(&vm, vm.root_at(r_m).as_ptr().unwrap()),
            1
        );

        // 4. Promise.resolve + .then + microtask drain
        let p = promise::builtin_promise_resolve(&mut vm, &[Value::from_f64(21.0)]).unwrap();
        let p2 = promise::builtin_promise_then(&mut vm, p, &[]).unwrap();
        let r_p2 = vm.push_root(p2);
        vm.drain_microtasks().unwrap();
        let state = unsafe {
            (*(vm.heap.ptr_to_raw(vm.root_at(r_p2).as_ptr().unwrap())
                as *const ibex_heap::PromiseCell))
                .header
                .aux()
        };
        assert_eq!(state, promise::PROMISE_FULFILLED);

        // 5. IBS0 snapshot roundtrip preserves globals, RegExp, BigInt, Map, TypedArray!
        let bi_live = vm.root_at(r_bi);
        vm.set_global("savedBig", bi_live).unwrap();
        let m_live = vm.root_at(r_m);
        vm.set_global("savedMap", m_live).unwrap();
        vm.pop_roots(r_bi);

        let re2 = regexp_js::alloc_regexp(&mut vm, r"^hello\s+(\w+)$", "i").unwrap();
        vm.set_global("savedRe", re2).unwrap();
        let ta = object::alloc_typed_array(&mut vm, ibex_heap::TypedArrayKind::Uint8, 4).unwrap();
        object::typed_array_set(&vm, ta, 2, Value::from_f64(99.0));
        vm.set_global("savedTa", Value::from_object(ta)).unwrap();

        let snap = save_snapshot(&mut vm).unwrap();
        drop(vm); // Original heap & external buffers are completely freed!

        let mut vm2 = restore_snapshot(&snap, VmConfig::default()).unwrap();
        let sb = vm2.get_global("savedBig");
        assert_eq!(vm2.format_value(sb), "1267650600228229401496703205376");
        let sm = vm2.get_global("savedMap");
        assert_eq!(
            collections::builtin_map_method(&mut vm2, sm, &[Value::NAN], 0)
                .unwrap()
                .as_f64(),
            Some(77.0)
        );
        let sta = vm2.get_global("savedTa").as_ptr().unwrap();
        assert_eq!(object::typed_array_get(&vm2, sta, 2).as_f64(), Some(99.0));
        let sre = vm2.get_global("savedRe");
        let r_sre = vm2.push_root(sre);
        let test_s = Value::from_string(vm2.alloc_str("HELLO ibex3").unwrap());
        let sre_live = vm2.root_at(r_sre);
        assert_eq!(
            regexp_js::builtin_regexp_test(&mut vm2, sre_live, &[test_s]).unwrap(),
            Value::TRUE
        );
        vm2.pop_roots(r_sre);

        // 6. Snapshot MUST reject any realm holding a live HostCap!
        let cap_fn = make_host_cap_fn(&mut vm2, "secretCap", HostCap(7)).unwrap();
        vm2.set_global("secretCap", cap_fn).unwrap();
        assert!(save_snapshot(&mut vm2).is_err());
    }

    #[test]
    fn deterministic_fuel_accounting_and_resumable_pause_resume() {
        // Build sum_{i=0}^{9999} i = 49_995_000 (9,999 backward jumps!)
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("main");
        let mut e = Emitter::new();
        e.emit_u8(Opcode::LoadZero, 0);
        e.emit_u8(Opcode::LoadZero, 1);
        e.emit_u8_i32(Opcode::LoadI32, 2, 10_000);
        let top = e.pos();
        e.emit_u8_u8_u8(Opcode::AddN, 0, 0, 1);
        let (js, jp) = e.emit_jcond2(Opcode::IncAndJLessN, 1, 2);
        e.patch_i16(js, jp, top);
        e.emit_u8(Opcode::Ret, 0);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 4,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();

        // 1. Unpaused run with unlimited fuel -> exact deterministic fuel_spent == 9_999
        let mut vm_unpaused = Vm::new(VmConfig::default()).unwrap();
        let unpaused_res = vm_unpaused.run_module(bytes.clone()).unwrap();
        assert_eq!(unpaused_res.as_f64(), Some(49_995_000.0));
        assert_eq!(vm_unpaused.fuel_spent(), 9_999);

        // 2. Stepped run pausing every 500 fuel units -> exact same answer AND exact same total fuel_spent!
        let cfg = VmConfig {
            fuel_budget: 500,
            ..VmConfig::default()
        };
        let mut vm_stepped = Vm::new(cfg).unwrap();
        let mut pauses = 0u32;
        let mut outcome = vm_stepped.run_module_stepped(bytes).unwrap();
        while matches!(outcome, RunOutcome::OutOfFuel) {
            pauses += 1;
            outcome = vm_stepped.resume_with_fuel(500).unwrap();
        }
        let RunOutcome::Completed(stepped_val) = outcome else {
            panic!("expected completion");
        };
        assert_eq!(pauses, 19); // 19 pauses * 500 = 9,500 + final 499 = 9,999!
        assert_eq!(stepped_val.as_f64(), Some(49_995_000.0));
        assert_eq!(vm_stepped.fuel_spent(), vm_unpaused.fuel_spent());
        assert_eq!(vm_stepped.fuel_remaining(), 1);
    }

    #[test]
    fn fast_closure1_and_specialized_calls_gc_and_ubsan_safe() {
        let mut mb = ModuleBuilder::new();
        let s_main = mb.intern_string("main");
        let s_uv = mb.intern_string("read_uv");
        let s_add3 = mb.intern_string("add3");
        let s_method = mb.intern_string("method");
        let s_m = mb.intern_string("m");
        let s_x = mb.intern_string("x");
        let c_pi = mb.add_const_f64(3.25);

        // fn#0: () => upval[0]
        let mut e_uv = Emitter::new();
        e_uv.emit_u8_u8(Opcode::GetUpval, 0, 0);
        e_uv.emit_u8(Opcode::Ret, 0);
        let f_uv = mb.add_function(FuncBuild {
            name_str: s_uv,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: e_uv.finish(),
            handlers: vec![],
        });

        // fn#1: (a, b, c) => a + b + c
        let mut e_add3 = Emitter::new();
        e_add3.emit_u8_u8_u8(Opcode::AddN, 0, 0, 1);
        e_add3.emit_u8_u8_u8(Opcode::AddN, 0, 0, 2);
        e_add3.emit_u8(Opcode::Ret, 0);
        let f_add3 = mb.add_function(FuncBuild {
            name_str: s_add3,
            num_regs: 3,
            num_params: 3,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e_add3.finish(),
            handlers: vec![],
        });

        // fn#2: method() { return this.x; }
        let mut e_meth = Emitter::new();
        e_meth.emit_u8(Opcode::LoadThis, 0);
        e_meth.emit_u8_u8_u16_u8(Opcode::GetById, 0, 0, s_x as u16, 0);
        e_meth.emit_u8(Opcode::Ret, 0);
        let f_meth = mb.add_function(FuncBuild {
            name_str: s_method,
            num_regs: 1,
            num_params: 0,
            num_ics: 1,
            num_upvalues: 0,
            flags: 0,
            code: e_meth.finish(),
            handlers: vec![],
        });

        // fn#3: main — exercises NewClosure1 (SMI, non-SMI boxed double, dst==uv aliasing),
        // Call0, Call1, Call2, Call3, and CallProp0 (miss + PIC hit)!
        let mut em = Emitter::new();
        // 1. NewClosure1 with SMI (10) + dst==uv aliasing
        em.emit_u8_i8(Opcode::LoadI8, 0, 10);
        em.emit_raw(&[
            Opcode::NewClosure1 as u8,
            0,
            f_uv as u8,
            (f_uv >> 8) as u8,
            0,
        ]);
        em.emit_u8_u8(Opcode::Call0, 1, 0); // r1 = 10
        // 2. NewClosure1 with non-SMI double (3.25) -> boxes double cleanly
        em.emit_u8_u16(Opcode::LoadConstF64, 7, c_pi);
        em.emit_raw(&[
            Opcode::NewClosure1 as u8,
            2,
            f_uv as u8,
            (f_uv >> 8) as u8,
            7,
        ]);
        em.emit_u8_u8(Opcode::Call0, 3, 2); // r3 = 3.25
        em.emit_u8_u8_u8(Opcode::AddN, 1, 1, 3); // r1 = 13.25
        // 3. Call3 on f_add3(1, 2, 4) -> 7
        em.emit_u8_u16_u8(Opcode::NewClosure, 4, f_add3, 0);
        em.emit_u8_i8(Opcode::LoadI8, 5, 1);
        em.emit_u8_i8(Opcode::LoadI8, 6, 2);
        em.emit_u8_i8(Opcode::LoadI8, 7, 4);
        em.emit_raw(&[Opcode::Call3 as u8, 3, 4, 5, 6, 7]);
        em.emit_u8_u8_u8(Opcode::AddN, 1, 1, 3); // r1 = 20.25
        // 4. CallProp0 on own method twice (miss + PIC_OWN_INLINE hit): o = { x: 5, m: f_meth }
        em.emit_u8_u8(Opcode::NewObject, 4, 4);
        em.emit_u8_i8(Opcode::LoadI8, 5, 5);
        em.emit_u8_u8_u16_u8(Opcode::PutById, 4, 5, s_x as u16, 0);
        em.emit_u8_u16_u8(Opcode::NewClosure, 6, f_meth, 0);
        em.emit_u8_u8_u16_u8(Opcode::PutById, 4, 6, s_m as u16, 1);
        em.emit_u8_u8_u16_u8(Opcode::CallProp0, 3, 4, s_m as u16, 2);
        em.emit_u8_u8_u8(Opcode::AddN, 1, 1, 3); // 25.25
        em.emit_u8_u8_u16_u8(Opcode::CallProp0, 3, 4, s_m as u16, 2);
        em.emit_u8_u8_u8(Opcode::AddN, 1, 1, 3); // 30.25
        // 5. Call1 & Call2 (passing extra/fewer args to f_uv)
        em.emit_raw(&[Opcode::Call1 as u8, 3, 0, 5]); // f_uv(5) -> 10
        em.emit_u8_u8_u8(Opcode::AddN, 1, 1, 3); // 40.25
        em.emit_raw(&[Opcode::Call2 as u8, 3, 0, 5, 6]); // f_uv(5, 6) -> 10
        em.emit_u8_u8_u8(Opcode::AddN, 1, 1, 3); // 50.25
        em.emit_u8(Opcode::Ret, 1);

        let f_main = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 8,
            num_params: 0,
            num_ics: 3,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![],
        });
        mb.set_entry(f_main as u32);
        let bytes = mb.finish();

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        let res = vm.run_module(bytes).unwrap();
        assert_eq!(res.as_f64(), Some(50.25));
    }
}
