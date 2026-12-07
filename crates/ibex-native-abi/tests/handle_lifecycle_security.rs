//! Pass 2 Native ABI security regression tests (`LLP 0013.000 §2.6`):
//! - Multi-listener `NativeType::Handle` refcounting (zero double-free, zero sibling UAF when
//!   listener #1 synchronously calls `.dispose()` inside its event callback or is revoked).
//! - Deferred `vtable.destroy_handle` while `active_ops > 0` (fires strictly once when the
//!   in-flight async op settles).
//! - Cross-principal async ops pinned to a revoked handle wrapper are cancelled BEFORE
//!   `vtable.destroy_handle` runs.

use ibex_compile::{CompileOptions, compile_source};
use ibex_native_abi::c_abi::{ibex_wire_out_push_handle, ibex_wire_out_write};
use ibex_native_abi::{
    ClassDecl, EventDecl, ExecutionAffinity, FieldDecl, IBEX_NATIVE_ABI_VERSION, IbexAsyncTokenC,
    IbexCallContextC, IbexHandleC, IbexNativeInbox, IbexNativeVTable, IbexWireOut, IbexWireSliceC,
    NativeModuleBinding, NativeModuleHost, NativeModuleSchema, NativeType, OpDecl, OverflowPolicy,
    WireWriter,
};
use ibex_seam::OpaqueHandleId;
use ibex_vm::object::{get_prop_by_atom, put_own_prop_unchecked};
use ibex_vm::{Vm, VmConfig};
use std::ffi::c_void;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

struct LifecycleState {
    next_handle: AtomicU32,
    destroyed: Mutex<Vec<u32>>,
    cancelled: Mutex<Vec<u64>>,
    pending_tokens: Mutex<Vec<IbexAsyncTokenC>>,
    ping_calls: AtomicUsize,
}

fn lifecycle_schema() -> NativeModuleSchema {
    NativeModuleSchema {
        package_id: "test.lifecycle".into(),
        module_name: "life".into(),
        enums: vec![],
        records: vec![],
        classes: vec![ClassDecl {
            class_id: 1,
            name: "Res".into(),
            external_bytes: 128,
            max_live_handles: 8,
        }],
        ops: vec![
            OpDecl {
                op_id: 1,
                name: "create".into(),
                class_id: Some(1),
                is_constructor: true,
                is_async: false,
                affinity: ExecutionAffinity::Sync,
                params: vec![],
                ret: NativeType::Handle("Res".into()),
            },
            OpDecl {
                op_id: 2,
                name: "ping".into(),
                class_id: Some(1),
                is_constructor: false,
                is_async: false,
                affinity: ExecutionAffinity::Sync,
                params: vec![FieldDecl {
                    name: "self".into(),
                    ty: NativeType::Handle("Res".into()),
                }],
                ret: NativeType::F64,
            },
            OpDecl {
                op_id: 3,
                name: "slowWork".into(),
                class_id: Some(1),
                is_constructor: false,
                is_async: true,
                affinity: ExecutionAffinity::Pool,
                params: vec![FieldDecl {
                    name: "self".into(),
                    ty: NativeType::Handle("Res".into()),
                }],
                ret: NativeType::F64,
            },
            OpDecl {
                op_id: 4,
                name: "useHandleAsync".into(),
                class_id: None,
                is_constructor: false,
                is_async: true,
                affinity: ExecutionAffinity::Pool,
                params: vec![FieldDecl {
                    name: "r".into(),
                    ty: NativeType::Handle("Res".into()),
                }],
                ret: NativeType::F64,
            },
        ],
        events: vec![EventDecl {
            event_id: 1,
            name: "handleArrived".into(),
            payload: NativeType::Handle("Res".into()),
            overflow: OverflowPolicy::DropOldest,
            capacity: 4,
        }],
    }
}

unsafe extern "C" fn life_sync(
    userdata: *mut c_void,
    op_id: u16,
    _ctx: *const IbexCallContextC,
    _args: *const IbexWireSliceC,
    out: *mut IbexWireOut,
) -> i32 {
    let st = unsafe { &*(userdata as *const LifecycleState) };
    match op_id {
        1 => {
            let id = st.next_handle.fetch_add(1, Ordering::SeqCst);
            let h = IbexHandleC {
                id,
                generation: 1,
                tag: 1,
                reserved: 0,
                account_partition_epoch: 1,
            };
            let idx = unsafe { ibex_wire_out_push_handle(out, h) };
            let bytes = idx.to_le_bytes();
            unsafe { ibex_wire_out_write(out, bytes.as_ptr(), bytes.len()) };
            0
        }
        2 => {
            let n = st.ping_calls.fetch_add(1, Ordering::SeqCst) + 1;
            let bytes = (n as f64).to_le_bytes();
            unsafe { ibex_wire_out_write(out, bytes.as_ptr(), bytes.len()) };
            0
        }
        _ => -1,
    }
}

unsafe extern "C" fn life_async(
    userdata: *mut c_void,
    op_id: u16,
    _ctx: *const IbexCallContextC,
    token: IbexAsyncTokenC,
    _cancel_token: u64,
    _inbox: *mut IbexNativeInbox,
    _args: *const IbexWireSliceC,
) -> i32 {
    let st = unsafe { &*(userdata as *const LifecycleState) };
    if matches!(op_id, 3 | 4) {
        st.pending_tokens.lock().unwrap().push(token);
        0
    } else {
        -1
    }
}

unsafe extern "C" fn life_cancel(userdata: *mut c_void, cancel_token: u64) {
    let st = unsafe { &*(userdata as *const LifecycleState) };
    st.cancelled.lock().unwrap().push(cancel_token);
}

unsafe extern "C" fn life_destroy(userdata: *mut c_void, _class_id: u16, handle: IbexHandleC) {
    let st = unsafe { &*(userdata as *const LifecycleState) };
    st.destroyed.lock().unwrap().push(handle.id);
}

fn eval_global(vm: &mut Vm, src: &str, prop: &str) -> String {
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let g = ibex_value::Value::from_object(vm.roots.intrinsics.global_obj);
    let a = vm.roots.atoms.intern(prop);
    let v = get_prop_by_atom(vm, g, a);
    vm.format_value(v)
}

#[test]
fn multi_listener_handle_refcounting_deferred_active_op_destroy_and_cross_principal_cancel() {
    let state = Arc::new(LifecycleState {
        next_handle: AtomicU32::new(100),
        destroyed: Mutex::new(Vec::new()),
        cancelled: Mutex::new(Vec::new()),
        pending_tokens: Mutex::new(Vec::new()),
        ping_calls: AtomicUsize::new(0),
    });
    let schema = lifecycle_schema();
    let vtable = IbexNativeVTable {
        abi_version: IBEX_NATIVE_ABI_VERSION,
        reserved: 0,
        schema_hash: schema.schema_hash(),
        module_name_ptr: schema.module_name.as_ptr(),
        module_name_len: schema.module_name.len(),
        userdata: Arc::as_ptr(&state) as *mut c_void,
        invoke_sync: Some(life_sync),
        invoke_async: Some(life_async),
        cancel_async: Some(life_cancel),
        destroy_handle: Some(life_destroy),
        observe_event: None,
    };
    let host = NativeModuleHost::new(1, 1, 1);
    let mid = host
        .register_module(NativeModuleBinding::new(schema, vtable).unwrap())
        .unwrap();

    // Test with unlocked globals so test script can bind namespaces to pkgA/pkgB cleanly,
    // while intrinsics (including pre-registered Symbol.dispose) are already locked down!
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ns_a = host.build_module_namespace_for_principal(&mut vm, "life", "pkg-a").unwrap();
    let r_a = vm.push_root(ns_a);
    let ns_b = host.build_module_namespace_for_principal(&mut vm, "life", "pkg-b").unwrap();
    let r_b = vm.push_root(ns_b);
    let g = vm.roots.intrinsics.global_obj;
    let a_pa = vm.roots.atoms.intern("pkgA");
    let a_pb = vm.roots.atoms.intern("pkgB");
    let va = vm.root_at(r_a);
    let vb = vm.root_at(r_b);
    put_own_prop_unchecked(&mut vm, g, a_pa, va).unwrap();
    put_own_prop_unchecked(&mut vm, g, a_pb, vb).unwrap();
    vm.pop_roots(r_a);

    // 1. Multi-listener NativeType::Handle event:
    //    Listener 1 (pkg-a) SYNCHRONOUSLY calls `h.dispose()` inside its callback!
    //    Listener 2 (pkg-b) MUST still receive a valid live handle, call `h.ping()` cleanly,
    //    and `destroy_handle(777)` MUST fire strictly ONCE only when pkg-b also disposes!
    let setup = r#"
        globalThis.evLog = [];
        globalThis.bHandle = null;
        pkgA.addListener("handleArrived", (h) => {
            globalThis.evLog.push("a_ping=" + h.ping());
            h.dispose();
            let postErr = "none";
            try { h.ping(); } catch (e) { postErr = e.name; }
            globalThis.evLog.push("a_after=" + postErr);
        });
        pkgB.addListener("handleArrived", (h) => {
            globalThis.evLog.push("b_ping=" + h.ping());
            globalThis.bHandle = h;
        });
        globalThis.setupOk = "ok";
    "#;
    assert_eq!(eval_global(&mut vm, setup, "setupOk"), "ok");

    let mut w = WireWriter::new();
    let idx = w
        .push_handle(OpaqueHandleId {
            id: 777,
            generation: 1,
            tag: 1,
            account_partition_epoch: 1,
        })
        .unwrap();
    w.write_u16(idx).unwrap();
    assert!(host.inbox().emit_event(mid, 1, w.finish()));
    host.drain_turn(&mut vm).unwrap();

    // pkg-a disposed inside callback, pkg-b still holds handle 777 -> MUST NOT be destroyed yet!
    assert_eq!(
        *state.destroyed.lock().unwrap(),
        Vec::<u32>::new(),
        "handle 777 must remain alive while sibling listener pkg-b holds a wrapper"
    );
    let log = eval_global(&mut vm, "globalThis.evLogStr = globalThis.evLog.join('|');", "evLogStr");
    assert_eq!(log, "a_ping=1|a_after=TypeError|b_ping=2");

    // Disposing pkg-b's wrapper now drops refcount 1 -> 0 -> destroys handle 777 STRICTLY ONCE!
    assert_eq!(
        eval_global(&mut vm, "bHandle.dispose(); bHandle.dispose(); globalThis.d = 'ok';", "d"),
        "ok"
    );
    assert_eq!(*state.destroyed.lock().unwrap(), vec![777]);

    // 2. Deferred destroy while `active_ops > 0`:
    //    pkg-a creates handle #100, starts async `slowWork()`, then IMMEDIATELY calls `dispose()`.
    //    New method calls on the disposed handle throw immediately, `destroy_handle(100)` MUST wait
    //    until the async op completes, and then fire STRICTLY ONCE!
    let step2 = eval_global(
        &mut vm,
        r#"
        const r = new pkgA.Res();
        globalThis.pDone = "pending";
        r.slowWork().then((v) => { globalThis.pDone = "val:" + v; });
        r.dispose();
        let afterDisp = "none";
        try { r.ping(); } catch (e) { afterDisp = e.name; }
        globalThis.s2 = afterDisp;
        "#,
        "s2",
    );
    assert_eq!(step2, "TypeError");
    assert_eq!(
        *state.destroyed.lock().unwrap(),
        vec![777],
        "handle 100 MUST NOT be destroyed while active_ops == 1"
    );
    let tok = state.pending_tokens.lock().unwrap().pop().unwrap();
    let mut rw = WireWriter::new();
    rw.write_f64(42.0).unwrap();
    assert!(host.inbox().resolve_async(tok, rw.finish()));
    host.drain_turn(&mut vm).unwrap();
    let _ = vm.drain_microtasks();
    assert_eq!(
        *state.destroyed.lock().unwrap(),
        vec![777, 100],
        "handle 100 must be destroyed strictly once after in-flight async op settles"
    );
    assert_eq!(eval_global(&mut vm, "globalThis.pDone;", "pDone"), "val:42");

    // 3. Cross-principal async op pinned to another principal's handle:
    //    pkg-a creates handle #101; pkg-b calls `pkgB.useHandleAsync(hA)`.
    //    Revoking `pkg-a` MUST cancel pkg-b's pending op BEFORE destroying handle #101!
    let step3 = eval_global(
        &mut vm,
        r#"
        const hA = new pkgA.Res();
        globalThis.crossErr = "pending";
        pkgB.useHandleAsync(hA).catch((e) => { globalThis.crossErr = e.code || e.name; });
        globalThis.s3 = "launched";
        "#,
        "s3",
    );
    assert_eq!(step3, "launched");
    let cancelled_before = state.cancelled.lock().unwrap().len();
    host.revoke_principal(&mut vm, "pkg-a");
    let _ = vm.drain_microtasks();
    assert_eq!(
        state.cancelled.lock().unwrap().len(),
        cancelled_before + 1,
        "revoking pkg-a MUST cancel cross-principal async op pinned to pkg-a's handle"
    );
    assert_eq!(
        *state.destroyed.lock().unwrap(),
        vec![777, 100, 101],
        "handle 101 must be destroyed strictly once after cross-principal op is cancelled"
    );
    assert_eq!(eval_global(&mut vm, "globalThis.crossErr;", "crossErr"), "CAP_DENIED");

    host.teardown(&mut vm);
}

unsafe extern "C" fn decline_then_succeed_async(
    userdata: *mut c_void,
    op_id: u16,
    _ctx: *const IbexCallContextC,
    token: IbexAsyncTokenC,
    _cancel: u64,
    _inbox: *mut IbexNativeInbox,
    _args: *const IbexWireSliceC,
) -> i32 {
    let st = unsafe { &*(userdata as *const LifecycleState) };
    if op_id == 3 && st.ping_calls.fetch_add(1, Ordering::SeqCst) == 0 {
        return -7; // Decline to launch synchronously
    }
    st.pending_tokens.lock().unwrap().push(token);
    0
}

#[test]
fn async_launch_error_rejects_cleanly_without_double_borrow_abort() {
    let state = Arc::new(LifecycleState {
        next_handle: AtomicU32::new(500),
        destroyed: Mutex::new(Vec::new()),
        cancelled: Mutex::new(Vec::new()),
        pending_tokens: Mutex::new(Vec::new()),
        ping_calls: AtomicUsize::new(0),
    });
    let schema = lifecycle_schema();
    let vtable = IbexNativeVTable {
        abi_version: IBEX_NATIVE_ABI_VERSION,
        reserved: 0,
        schema_hash: schema.schema_hash(),
        module_name_ptr: schema.module_name.as_ptr(),
        module_name_len: schema.module_name.len(),
        userdata: Arc::as_ptr(&state) as *mut c_void,
        invoke_sync: Some(life_sync),
        invoke_async: Some(decline_then_succeed_async),
        cancel_async: Some(life_cancel),
        destroy_handle: Some(life_destroy),
        observe_event: None,
    };
    let host = NativeModuleHost::new(1, 1, 1);
    let _mid = host
        .register_module(NativeModuleBinding::new(schema, vtable).unwrap())
        .unwrap();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ns = host
        .build_module_namespace_for_principal(&mut vm, "life", "pkg-err")
        .unwrap();
    let r_ns = vm.push_root(ns);
    let g = vm.roots.intrinsics.global_obj;
    let a_pkg = vm.roots.atoms.intern("pkgErr");
    let v_ns = vm.root_at(r_ns);
    put_own_prop_unchecked(&mut vm, g, a_pkg, v_ns).unwrap();
    vm.pop_roots(r_ns);

    // First call declines to launch (status == -7): MUST reject promise without RefCell abort!
    let step1 = eval_global(
        &mut vm,
        r#"
        globalThis.h1 = new pkgErr.Res();
        globalThis.launchErr = "none";
        globalThis.h1.slowWork().catch(e => { globalThis.launchErr = e.name + ":" + e.message; });
        globalThis.s1 = "ran";
        "#,
        "s1",
    );
    assert_eq!(step1, "ran");
    let _ = vm.drain_microtasks();
    let err_msg = eval_global(&mut vm, "globalThis.launchErr;", "launchErr");
    assert!(
        err_msg.contains("invoke_async launch failed") && err_msg.contains("-7"),
        "expected async launch rejection, got {err_msg}"
    );
    assert_eq!(
        host.pending_async_count(),
        0,
        "pending async count MUST return to 0 after synchronous launch failure"
    );

    // Same VM & handle can cleanly run a second async operation and settle it.
    let step2 = eval_global(
        &mut vm,
        r#"
        globalThis.okVal = "pending";
        globalThis.h1.slowWork().then(v => { globalThis.okVal = "ok:" + v; });
        globalThis.s2 = "launched2";
        "#,
        "s2",
    );
    assert_eq!(step2, "launched2");
    assert_eq!(host.pending_async_count(), 1);
    let tok = state.pending_tokens.lock().unwrap().pop().unwrap();
    let mut rw = WireWriter::new();
    rw.write_f64(99.0).unwrap();
    assert!(host.inbox().resolve_async(tok, rw.finish()));
    host.drain_turn(&mut vm).unwrap();
    let _ = vm.drain_microtasks();
    assert_eq!(host.pending_async_count(), 0);
    assert_eq!(eval_global(&mut vm, "globalThis.okVal;", "okVal"), "ok:99");
    host.teardown(&mut vm);
}
