//! End-to-end verification of `ibex-native-abi` (`LLP 0011`):
//! - Real C99 compiler verification (`cc -std=c99 -Wall -Wextra -Werror`) of `include/ibex_native_abi.h`
//!   struct layout (`sizeof`/`offsetof` exact parity with Rust `#[repr(C)]`)
//! - Real JVM (`javac` + `java`) binary `IBW1` wire parity test
//! - Sync & off-thread async C-ABI calls, `SharedBytes`, `Dynamic`, records, enums, arrays
//! - `AbortSignal` pre-aborted + in-flight cancellation + single-settlement + late-completion ignore
//! - Native class `OpaqueHandleId` `#private` slot, `instanceof`, `dispose()` / `[Symbol.dispose]()`,
//!   quota enforcement, deterministic `WeakRef` backstop, snapshot fail-closed gate
//! - Bounded `CoalesceLatest` event ring + `observe_event(1/0)` refcounting
//! - Safe teardown & `Vm::drop` while background OS thread still holds retained `IbexNativeInbox*`
//! - Fail-closed `schema_hash` / `abi_version` / `Sync + Main` checks + Swift 6 / Kotlin / TS codegen

use ibex_compile::{CompileOptions, compile_source};
use ibex_native_abi::c_abi::{
    ibex_async_reject, ibex_async_resolve, ibex_bytes_from_copy, ibex_emit_event,
    ibex_inbox_release, ibex_inbox_retain, ibex_wire_out_push_bytes_copy,
    ibex_wire_out_push_handle, ibex_wire_out_set_error, ibex_wire_out_write,
};
use ibex_native_abi::{
    ClassDecl, EnumDecl, EventDecl, ExecutionAffinity, FieldDecl, IBEX_NATIVE_ABI_VERSION,
    IbexAsyncTokenC, IbexCallContextC, IbexHandleC, IbexNativeInbox, IbexNativeVTable,
    IbexWireOut, IbexWireSliceC, NativeModuleBinding, NativeModuleHost, NativeModuleSchema,
    NativeType, OpDecl, OverflowPolicy, RecordDecl, WirePayload, WireReader, WireWriter,
    generate_kotlin_bridge, generate_swift6_bridge, generate_ts_dts, wire_slice_to_owned,
};
use ibex_seam::ffi::ibex_bytes_release;
use ibex_vm::{Vm, VmConfig};
use ibex_vm::object::put_own_prop_unchecked;
use std::ffi::c_void;
use std::process::Command;
use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Mutex};
use std::time::{Duration, Instant};

fn sample_schema() -> NativeModuleSchema {
    NativeModuleSchema {
        package_id: "expo.audio".into(),
        module_name: "audio".into(),
        enums: vec![EnumDecl {
            name: "Quality".into(),
            variants: vec!["low".into(), "high".into()],
        }],
        records: vec![RecordDecl {
            name: "PlayReport".into(),
            fields: vec![
                FieldDecl {
                    name: "ok".into(),
                    ty: NativeType::Bool,
                },
                FieldDecl {
                    name: "rate".into(),
                    ty: NativeType::F64,
                },
                FieldDecl {
                    name: "quality".into(),
                    ty: NativeType::Enum("Quality".into()),
                },
                FieldDecl {
                    name: "pcm".into(),
                    ty: NativeType::Bytes,
                },
            ],
        }],
        classes: vec![ClassDecl {
            class_id: 1,
            name: "Player".into(),
            external_bytes: 4096,
            max_live_handles: 2,
        }],
        ops: vec![
            // op 1: sync sum + echo record/bytes
            OpDecl {
                op_id: 1,
                name: "echoReport".into(),
                class_id: None,
                is_constructor: false,
                is_async: false,
                affinity: ExecutionAffinity::Sync,
                params: vec![
                    FieldDecl {
                        name: "quality".into(),
                        ty: NativeType::Enum("Quality".into()),
                    },
                    FieldDecl {
                        name: "data".into(),
                        ty: NativeType::Bytes,
                    },
                ],
                ret: NativeType::Record("PlayReport".into()),
            },
            // op 2: sync dynamic roundtrip
            OpDecl {
                op_id: 2,
                name: "echoDynamic".into(),
                class_id: None,
                is_constructor: false,
                is_async: false,
                affinity: ExecutionAffinity::Sync,
                params: vec![FieldDecl {
                    name: "val".into(),
                    ty: NativeType::Dynamic,
                }],
                ret: NativeType::Dynamic,
            },
            // op 3: class Player constructor (sync)
            OpDecl {
                op_id: 3,
                name: "createPlayer".into(),
                class_id: Some(1),
                is_constructor: true,
                is_async: false,
                affinity: ExecutionAffinity::Sync,
                params: vec![FieldDecl {
                    name: "uri".into(),
                    ty: NativeType::String,
                }],
                ret: NativeType::Handle("Player".into()),
            },
            // op 4: Player.prototype.play(rate)
            OpDecl {
                op_id: 4,
                name: "play".into(),
                class_id: Some(1),
                is_constructor: false,
                is_async: false,
                affinity: ExecutionAffinity::Sync,
                params: vec![
                    FieldDecl {
                        name: "self".into(),
                        ty: NativeType::Handle("Player".into()),
                    },
                    FieldDecl {
                        name: "rate".into(),
                        ty: NativeType::F64,
                    },
                ],
                ret: NativeType::String,
            },
            // op 5: async off-thread compute (supports AbortSignal!)
            OpDecl {
                op_id: 5,
                name: "computeAsync".into(),
                class_id: None,
                is_constructor: false,
                is_async: true,
                affinity: ExecutionAffinity::Pool,
                params: vec![
                    FieldDecl {
                        name: "x".into(),
                        ty: NativeType::I32,
                    },
                    FieldDecl {
                        name: "delayMs".into(),
                        ty: NativeType::I32,
                    },
                ],
                ret: NativeType::I32,
            },
            // op 6: Main-thread async op (for Swift 6 @MainActor codegen test)
            OpDecl {
                op_id: 6,
                name: "showToast".into(),
                class_id: None,
                is_constructor: false,
                is_async: true,
                affinity: ExecutionAffinity::Main,
                params: vec![FieldDecl {
                    name: "msg".into(),
                    ty: NativeType::String,
                }],
                ret: NativeType::Unit,
            },
        ],
        events: vec![EventDecl {
            event_id: 1,
            name: "frame".into(),
            payload: NativeType::I32,
            overflow: OverflowPolicy::CoalesceLatest,
            capacity: 4,
        }],
    }
}

struct MockNativeState {
    next_handle_id: AtomicU32,
    destroyed_handles: Mutex<Vec<(u16, IbexHandleC)>>,
    cancelled_tokens: Mutex<Vec<u64>>,
    observe_log: Mutex<Vec<(u16, u8)>>,
    async_launches: AtomicUsize,
    late_resolve_results: Mutex<Vec<u8>>,
    /// Optional barrier used by teardown test to hold a worker thread past `Vm::drop`.
    teardown_gate: Mutex<Option<(Arc<Barrier>, Arc<Barrier>)>>,
    player_uris: Mutex<std::collections::HashMap<u32, String>>,
}

impl MockNativeState {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            next_handle_id: AtomicU32::new(100),
            destroyed_handles: Mutex::new(Vec::new()),
            cancelled_tokens: Mutex::new(Vec::new()),
            observe_log: Mutex::new(Vec::new()),
            async_launches: AtomicUsize::new(0),
            late_resolve_results: Mutex::new(Vec::new()),
            teardown_gate: Mutex::new(None),
            player_uris: Mutex::new(std::collections::HashMap::new()),
        })
    }
}

unsafe extern "C" fn mock_invoke_sync(
    userdata: *mut c_void,
    op_id: u16,
    _ctx: *const IbexCallContextC,
    args: *const IbexWireSliceC,
    out_buf: *mut IbexWireOut,
) -> i32 {
    let st = unsafe { &*(userdata as *const MockNativeState) };
    let owned = unsafe { wire_slice_to_owned(args) };
    let mut reader = WireReader::new(&owned);

    match op_id {
        1 => {
            // echoReport(quality, data) -> PlayReport { ok, rate, quality, pcm }
            let qual = reader.read_u16().unwrap();
            let b_idx = reader.read_u16().unwrap();
            let sb = reader.get_bytes(b_idx).unwrap();
            let mut flipped: Vec<u8> = sb.as_slice().iter().map(|b| b ^ 0xFF).collect();
            if flipped.is_empty() {
                flipped.push(42);
            }
            let out_b_idx =
                unsafe { ibex_wire_out_push_bytes_copy(out_buf, flipped.as_ptr(), flipped.len()) };
            let mut w = WireWriter::new();
            w.write_u8(1).unwrap(); // ok = true
            w.write_f64(2.5).unwrap(); // rate = 2.5
            w.write_u16(qual).unwrap(); // quality
            w.write_u16(out_b_idx).unwrap(); // pcm attachment index
            unsafe { ibex_wire_out_write(out_buf, w.data.as_ptr(), w.data.len()) };
            0
        }
        2 => {
            // echoDynamic: verbatim bytes + bytes attachments
            for sb in &owned.attachments.bytes {
                let slice = sb.as_slice();
                unsafe { ibex_wire_out_push_bytes_copy(out_buf, slice.as_ptr(), slice.len()) };
            }
            unsafe { ibex_wire_out_write(out_buf, owned.data.as_ptr(), owned.data.len()) };
            0
        }
        3 => {
            // createPlayer(uri) -> Handle(Player)
            let uri = reader.read_str().unwrap().to_owned();
            if uri == "bad://fail" {
                let code = b"NotFoundError";
                let msg = b"audio source not found";
                unsafe {
                    ibex_wire_out_set_error(
                        out_buf,
                        code.as_ptr(),
                        code.len(),
                        msg.as_ptr(),
                        msg.len(),
                    );
                }
                return 1;
            }
            let id = st.next_handle_id.fetch_add(1, Ordering::Relaxed);
            st.player_uris.lock().unwrap().insert(id, uri);
            let h = IbexHandleC {
                id,
                generation: 1,
                tag: 1,
                reserved: 0,
                account_partition_epoch: 1,
            };
            let idx = unsafe { ibex_wire_out_push_handle(out_buf, h) };
            let bytes = idx.to_le_bytes();
            unsafe { ibex_wire_out_write(out_buf, bytes.as_ptr(), bytes.len()) };
            0
        }
        4 => {
            // Player.play(self, rate) -> String
            let h_idx = reader.read_u16().unwrap();
            let h = reader.get_handle(h_idx).unwrap();
            let rate = reader.read_f64().unwrap();
            let uri = st
                .player_uris
                .lock()
                .unwrap()
                .get(&h.id)
                .cloned()
                .unwrap_or_else(|| "missing".into());
            let resp = format!("playing:{uri}@{rate}");
            let mut w = WireWriter::new();
            w.write_str(&resp).unwrap();
            unsafe { ibex_wire_out_write(out_buf, w.data.as_ptr(), w.data.len()) };
            0
        }
        _ => {
            let code = b"NotSupportedError";
            let msg = b"unknown sync op";
            unsafe {
                ibex_wire_out_set_error(out_buf, code.as_ptr(), code.len(), msg.as_ptr(), msg.len());
            }
            1
        }
    }
}

unsafe extern "C" fn mock_invoke_async(
    userdata: *mut c_void,
    op_id: u16,
    _ctx: *const IbexCallContextC,
    token: IbexAsyncTokenC,
    _cancel_token: u64,
    inbox: *mut IbexNativeInbox,
    args: *const IbexWireSliceC,
) -> i32 {
    let st = unsafe { Arc::from_raw(userdata as *const MockNativeState) };
    let st_for_thread = Arc::clone(&st);
    core::mem::forget(st); // keep caller's strong ref intact

    st_for_thread.async_launches.fetch_add(1, Ordering::SeqCst);
    let owned = unsafe { wire_slice_to_owned(args) };
    let retained_inbox = unsafe { ibex_inbox_retain(inbox) } as usize;

    std::thread::spawn(move || {
        let inbox_ptr = retained_inbox as *mut IbexNativeInbox;
        let mut reader = WireReader::new(&owned);
        match op_id {
            5 => {
                let x = reader.read_i32().unwrap();
                let delay_ms = reader.read_i32().unwrap();
                if delay_ms < 0 {
                    // Teardown barrier mode: wait until main thread drops Vm!
                    let gate = st_for_thread.teardown_gate.lock().unwrap().clone();
                    if let Some((b_ready, b_go)) = gate {
                        b_ready.wait();
                        b_go.wait();
                    }
                    let mut w = WireWriter::new();
                    w.write_i32(x * 10).unwrap();
                    let slice = IbexWireSliceC {
                        data: w.data.as_ptr(),
                        len: w.data.len(),
                        bytes_items: core::ptr::null(),
                        bytes_count: 0,
                        slab_items: core::ptr::null(),
                        slab_count: 0,
                        frame_items: core::ptr::null(),
                        frame_count: 0,
                        handle_items: core::ptr::null(),
                        handle_count: 0,
                    };
                    let ok1 = unsafe { ibex_async_resolve(inbox_ptr, token, &slice) };
                    let ok2 = unsafe { ibex_emit_event(inbox_ptr, 0, 1, &slice) };
                    st_for_thread.late_resolve_results.lock().unwrap().push(ok1);
                    st_for_thread.late_resolve_results.lock().unwrap().push(ok2);
                } else {
                    if delay_ms > 0 {
                        std::thread::sleep(Duration::from_millis(delay_ms as u64));
                    }
                    if x < 0 {
                        let code = b"RangeError";
                        let msg = b"negative x rejected";
                        let ok = unsafe {
                            ibex_async_reject(
                                inbox_ptr,
                                token,
                                code.as_ptr(),
                                code.len(),
                                msg.as_ptr(),
                                msg.len(),
                            )
                        };
                        st_for_thread.late_resolve_results.lock().unwrap().push(ok);
                    } else {
                        let mut w = WireWriter::new();
                        w.write_i32(x * 2).unwrap();
                        let slice = IbexWireSliceC {
                            data: w.data.as_ptr(),
                            len: w.data.len(),
                            bytes_items: core::ptr::null(),
                            bytes_count: 0,
                            slab_items: core::ptr::null(),
                            slab_count: 0,
                            frame_items: core::ptr::null(),
                            frame_count: 0,
                            handle_items: core::ptr::null(),
                            handle_count: 0,
                        };
                        let ok = unsafe { ibex_async_resolve(inbox_ptr, token, &slice) };
                        st_for_thread.late_resolve_results.lock().unwrap().push(ok);
                    }
                }
            }
            6 => {
                let slice = IbexWireSliceC {
                    data: core::ptr::null(),
                    len: 0,
                    bytes_items: core::ptr::null(),
                    bytes_count: 0,
                    slab_items: core::ptr::null(),
                    slab_count: 0,
                    frame_items: core::ptr::null(),
                    frame_count: 0,
                    handle_items: core::ptr::null(),
                    handle_count: 0,
                };
                unsafe { ibex_async_resolve(inbox_ptr, token, &slice) };
            }
            _ => {}
        }
        unsafe { ibex_inbox_release(inbox_ptr) };
    });
    0
}

unsafe extern "C" fn mock_cancel_async(userdata: *mut c_void, cancel_token: u64) {
    let st = unsafe { &*(userdata as *const MockNativeState) };
    st.cancelled_tokens.lock().unwrap().push(cancel_token);
}

unsafe extern "C" fn mock_destroy_handle(
    userdata: *mut c_void,
    class_id: u16,
    handle: IbexHandleC,
) {
    let st = unsafe { &*(userdata as *const MockNativeState) };
    st.destroyed_handles.lock().unwrap().push((class_id, handle));
}

unsafe extern "C" fn mock_observe_event(userdata: *mut c_void, event_id: u16, active: u8) {
    let st = unsafe { &*(userdata as *const MockNativeState) };
    st.observe_log.lock().unwrap().push((event_id, active));
}

fn make_mock_vtable(schema: &NativeModuleSchema, state: &Arc<MockNativeState>) -> IbexNativeVTable {
    IbexNativeVTable {
        abi_version: IBEX_NATIVE_ABI_VERSION,
        reserved: 0,
        schema_hash: schema.schema_hash(),
        module_name_ptr: schema.module_name.as_ptr(),
        module_name_len: schema.module_name.len(),
        userdata: Arc::as_ptr(state) as *mut c_void,
        invoke_sync: Some(mock_invoke_sync),
        invoke_async: Some(mock_invoke_async),
        cancel_async: Some(mock_cancel_async),
        destroy_handle: Some(mock_destroy_handle),
        observe_event: Some(mock_observe_event),
    }
}

fn eval_js(vm: &mut Vm, src: &str) -> String {
    let bc = compile_source(src, &CompileOptions::default()).expect("compile failed");
    let _ = vm.run_module(bc).expect("exec failed");
    let g = ibex_value::Value::from_object(vm.roots.intrinsics.global_obj);
    let a = vm.roots.atoms.intern("__out");
    let v = ibex_vm::object::get_prop_by_atom(vm, g, a);
    vm.format_value(v)
}

fn install_audio_module(vm: &mut Vm, host: &NativeModuleHost, state: &Arc<MockNativeState>) -> u32 {
    ibex_web_core::install(vm).expect("install web_core");
    let schema = sample_schema();
    let vtable = make_mock_vtable(&schema, state);
    let binding = NativeModuleBinding::new(schema, vtable).expect("valid binding");
    let mid = host.register_module(binding).expect("register");
    let ns = host
        .build_module_namespace(vm, "audio")
        .expect("build namespace");
    let r_ns = vm.push_root(ns);
    let a = vm.roots.atoms.intern("Audio");
    let g = vm.roots.intrinsics.global_obj;
    put_own_prop_unchecked(vm, g, a, vm.root_at(r_ns)).expect("attach global");
    vm.pop_roots(r_ns);
    mid
}

#[test]
fn c99_header_compiles_strict_and_matches_rust_abi_layout() {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let include_dir = manifest_dir.join("include");
    let tmp = std::env::temp_dir().join(format!("ibex_c_abi_test_{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let c_path = tmp.join("abi_check.c");
    let bin_path = tmp.join("abi_check");

    let c_src = r#"
#include <stdio.h>
#include <stddef.h>
#include "ibex_native_abi.h"

int main(void) {
    printf("%zu,%zu,%zu,%zu,%zu\n",
        sizeof(IbexCallContextC),
        sizeof(IbexHandleC),
        sizeof(IbexAsyncTokenC),
        sizeof(IbexWireSliceC),
        sizeof(IbexNativeVTable));
    printf("%zu,%zu,%zu,%zu\n",
        offsetof(IbexNativeVTable, schema_hash),
        offsetof(IbexNativeVTable, userdata),
        offsetof(IbexNativeVTable, invoke_sync),
        offsetof(IbexNativeVTable, observe_event));
    return 0;
}
"#;
    std::fs::write(&c_path, c_src).unwrap();

    let status = Command::new("cc")
        .args([
            "-std=c99",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            include_dir.to_str().unwrap(),
            c_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .status()
        .expect("cc must be installed to verify C99 header");
    assert!(status.success(), "C99 header failed strict cc -Werror compilation");

    let out = Command::new(&bin_path).output().expect("run abi_check");
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), 2);

    let expected_sizes = format!(
        "{},{},{},{},{}",
        core::mem::size_of::<IbexCallContextC>(),
        core::mem::size_of::<IbexHandleC>(),
        core::mem::size_of::<IbexAsyncTokenC>(),
        core::mem::size_of::<IbexWireSliceC>(),
        core::mem::size_of::<IbexNativeVTable>(),
    );
    assert_eq!(lines[0], expected_sizes, "C99 struct sizes must match Rust #[repr(C)]");

    let expected_offsets = format!(
        "{},{},{},{}",
        core::mem::offset_of!(IbexNativeVTable, schema_hash),
        core::mem::offset_of!(IbexNativeVTable, userdata),
        core::mem::offset_of!(IbexNativeVTable, invoke_sync),
        core::mem::offset_of!(IbexNativeVTable, observe_event),
    );
    assert_eq!(lines[1], expected_offsets, "C99 VTable offsets must match Rust #[repr(C)]");

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn jvm_java_ibw1_wire_cross_language_parity() {
    // Compile & run a real JVM program mirroring the generated Kotlin IBW1 codec and
    // exchange real binary IBW1 payloads between Rust and the JVM!
    let tmp = std::env::temp_dir().join(format!("ibex_jvm_wire_test_{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let java_path = tmp.join("Ibw1Echo.java");
    let in_path = tmp.join("in.ibw1");
    let out_path = tmp.join("out.ibw1");

    let java_src = r#"
import java.nio.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.*;

public class Ibw1Echo {
    public static void main(String[] args) throws Exception {
        byte[] raw = Files.readAllBytes(Path.of(args[0]));
        ByteBuffer r = ByteBuffer.wrap(raw).order(ByteOrder.LITTLE_ENDIAN);
        boolean flag = r.get() != 0;
        int n32 = r.getInt();
        long n64 = r.getLong();
        double f64 = r.getDouble();
        int slen = r.getInt();
        byte[] sbytes = new byte[slen];
        r.get(sbytes);
        String s = new String(sbytes, StandardCharsets.UTF_8);
        int enumId = Short.toUnsignedInt(r.getShort());

        ByteBuffer w = ByteBuffer.allocate(1024).order(ByteOrder.LITTLE_ENDIAN);
        w.put((byte)(!flag ? 1 : 0));
        w.putInt(n32 + 100);
        w.putLong(n64 * 2L);
        w.putDouble(f64 + 0.5);
        byte[] outStr = ("jvm:" + s).getBytes(StandardCharsets.UTF_8);
        w.putInt(outStr.length);
        w.put(outStr);
        w.putShort((short)(enumId ^ 1));
        byte[] outBytes = new byte[w.position()];
        w.flip();
        w.get(outBytes);
        Files.write(Path.of(args[1]), outBytes);
    }
}
"#;
    std::fs::write(&java_path, java_src).unwrap();

    let mut writer = WireWriter::new();
    writer.write_u8(1).unwrap();
    writer.write_i32(-42).unwrap();
    writer.write_i64(9_000_000_001).unwrap();
    writer.write_f64(3.25).unwrap();
    writer.write_str("héllo-ibex").unwrap();
    writer.write_u16(0).unwrap();
    std::fs::write(&in_path, &writer.data).unwrap();

    let st_c = Command::new("javac")
        .arg(java_path.to_str().unwrap())
        .status()
        .expect("javac must be installed");
    assert!(st_c.success(), "javac failed");

    let st_r = Command::new("java")
        .args([
            "-cp",
            tmp.to_str().unwrap(),
            "Ibw1Echo",
            in_path.to_str().unwrap(),
            out_path.to_str().unwrap(),
        ])
        .status()
        .expect("java must be installed");
    assert!(st_r.success(), "java Ibw1Echo failed");

    let resp_bytes = std::fs::read(&out_path).unwrap();
    let payload = WirePayload {
        data: resp_bytes,
        attachments: Default::default(),
    };
    let mut reader = WireReader::new(&payload);
    assert_eq!(reader.read_u8().unwrap(), 0);
    assert_eq!(reader.read_i32().unwrap(), 58);
    assert_eq!(reader.read_i64().unwrap(), 18_000_000_002);
    assert_eq!(reader.read_f64().unwrap(), 3.75);
    assert_eq!(reader.read_str().unwrap(), "jvm:héllo-ibex");
    assert_eq!(reader.read_u16().unwrap(), 1);
    assert_eq!(reader.remaining(), 0);

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn sync_record_bytes_dynamic_and_class_handles_end_to_end() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    let state = MockNativeState::new();
    let host = NativeModuleHost::new(1, 1, 1);
    install_audio_module(&mut vm, &host, &state);

    // 1. Sync record + enum + SharedBytes roundtrip + Dynamic escape hatch
    let res = eval_js(
        &mut vm,
        r#"
        const rep = Audio.echoReport("high", new Uint8Array([0x00, 0x0F, 0xF0]));
        const dyn = Audio.echoDynamic({ a: 1, b: [true, null, "hi"], c: new Uint8Array([7, 8]) });
        globalThis.__out = JSON.stringify({
            ok: rep.ok,
            rate: rep.rate,
            quality: rep.quality,
            pcm: Array.from(rep.pcm),
            dynA: dyn.a,
            dynB: dyn.b,
            dynC: Array.from(dyn.c),
        });
        "#,
    );
    assert_eq!(
        res,
        r#"{"ok":true,"rate":2.5,"quality":"high","pcm":[255,240,15],"dynA":1,"dynB":[true,null,"hi"],"dynC":[7,8]}"#
    );

    // 2. Class constructor, instanceof, #private invisibility, forgery refusal, explicit dispose & [Symbol.dispose]
    let res2 = eval_js(
        &mut vm,
        r#"
        const p = new Audio.Player("file:///song.mp3");
        const isInst = p instanceof Audio.Player;
        const keysLen = Object.keys(p).length + Reflect.ownKeys(p).length;
        const played = p.play(1.5);
        let forgedErr = "";
        try { Audio.Player.prototype.play.call({}, 1.0); } catch (e) { forgedErr = e.name; }
        p.dispose();
        let staleErr = "";
        try { p.play(1.0); } catch (e) { staleErr = e.name; }
        const p2 = new Audio.Player("file:///two.mp3");
        p2[Symbol.dispose]();
        let notFoundErr = "";
        try { new Audio.Player("bad://fail"); } catch (e) { notFoundErr = e.name + ":" + e.message; }
        globalThis.__out = JSON.stringify({ isInst, keysLen, played, forgedErr, staleErr, notFoundErr });
        "#,
    );
    assert_eq!(
        res2,
        r#"{"isInst":true,"keysLen":0,"played":"playing:file:///song.mp3@1.5","forgedErr":"TypeError","staleErr":"TypeError","notFoundErr":"NotFoundError:audio source not found"}"#
    );
    assert_eq!(state.destroyed_handles.lock().unwrap().len(), 2);
    assert_eq!(vm.abort_hooks.live_resource_count(), 0);

    // 3. Per-class max_live_handles quota (2) + snapshot gate + deterministic WeakRef backstop!
    let res3 = eval_js(
        &mut vm,
        r#"
        globalThis.__keep1 = new Audio.Player("a");
        { let tmp = new Audio.Player("b"); tmp.play(1); } // becomes unreachable!
        let quotaErr = "";
        try { new Audio.Player("c"); } catch (e) { quotaErr = e.name; }
        globalThis.__out = quotaErr;
        "#,
    );
    assert_eq!(res3, "QuotaExceededError");
    // Overflow handle "c" was destroyed immediately on native side (destroyed count = 2 + 1 = 3).
    assert_eq!(state.destroyed_handles.lock().unwrap().len(), 3);
    // Live handles block snapshot!
    assert_eq!(vm.abort_hooks.live_resource_count(), 2);

    // Deterministic between-turn WeakRef backstop reclaims unreachable "b"!
    let reclaimed = host.gc_and_reclaim_handles(&mut vm).unwrap();
    assert_eq!(reclaimed, 1, "WeakRef backstop must reclaim unreachable Player 'b'");
    assert_eq!(state.destroyed_handles.lock().unwrap().len(), 4);
    assert_eq!(vm.abort_hooks.live_resource_count(), 1);

    // Clean teardown destroys remaining handle "__keep1" and resets live_resources to 0.
    host.teardown(&mut vm);
    assert_eq!(state.destroyed_handles.lock().unwrap().len(), 5);
    assert_eq!(vm.abort_hooks.live_resource_count(), 0);
}

#[test]
fn async_off_thread_abort_signal_and_bounded_coalesce_events() {
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    let state = MockNativeState::new();
    let host = NativeModuleHost::new(7, 1, 1);
    let mid = install_audio_module(&mut vm, &host, &state);

    // 1. Pre-aborted AbortSignal -> rejects immediately, 0 native calls!
    eval_js(
        &mut vm,
        r#"
        globalThis.__results = {};
        const pre = AbortSignal.abort("already-aborted-reason");
        Audio.computeAsync(10, 5, { signal: pre }).then(
            v => { globalThis.__results.pre = "ok:" + v; },
            e => { globalThis.__results.pre = "err:" + e; }
        );
        "#,
    );
    vm.drain_microtasks().unwrap();
    assert_eq!(state.async_launches.load(Ordering::SeqCst), 0);

    // 2. Normal async resolve + async reject + in-flight AbortSignal cancel
    eval_js(
        &mut vm,
        r#"
        Audio.computeAsync(21, 5).then(v => { globalThis.__results.ok = v; });
        Audio.computeAsync(-1, 5).catch(e => { globalThis.__results.neg = e.name + ":" + e.message; });

        const ac = new AbortController();
        Audio.computeAsync(99, 80, { signal: ac.signal }).then(
            v => { globalThis.__results.aborted = "unexpected:" + v; },
            e => { globalThis.__results.aborted = "reason:" + e; }
        );
        ac.abort("custom-user-cancel");
        "#,
    );

    // Pump turns until all async ops settle.
    let deadline = Instant::now() + Duration::from_secs(3);
    while host.pending_async_count() > 0 && Instant::now() < deadline {
        host.drain_turn(&mut vm).unwrap();
        vm.drain_microtasks().unwrap();
        std::thread::sleep(Duration::from_millis(5));
    }
    host.drain_turn(&mut vm).unwrap();
    vm.drain_microtasks().unwrap();

    // Wait briefly for the aborted background thread to finish its late ibex_async_resolve call.
    std::thread::sleep(Duration::from_millis(120));
    host.drain_turn(&mut vm).unwrap();
    vm.drain_microtasks().unwrap();

    let summary = eval_js(
        &mut vm,
        "const r = globalThis.__results; globalThis.__out = JSON.stringify({ pre: r.pre, aborted: r.aborted, ok: r.ok, neg: r.neg });",
    );
    assert_eq!(
        summary,
        r#"{"pre":"err:already-aborted-reason","aborted":"reason:custom-user-cancel","ok":42,"neg":"RangeError:negative x rejected"}"#
    );
    assert_eq!(
        state.cancelled_tokens.lock().unwrap().len(),
        1,
        "cancel_async must fire once for in-flight AbortSignal"
    );

    // 3. Bounded CoalesceLatest events + observe_event(1/0) refcounting!
    eval_js(
        &mut vm,
        r#"
        globalThis.__frames = [];
        globalThis.__sub1 = Audio.addListener("frame", v => globalThis.__frames.push(v));
        globalThis.__sub2 = Audio.addListener("frame", () => {});
        "#,
    );
    assert_eq!(
        *state.observe_log.lock().unwrap(),
        vec![(1, 1)],
        "observe_event(1, 1) must fire only on 0->1 transition"
    );

    // Blast 100 rapid events from a background thread into CoalesceLatest ring!
    let inbox = host.inbox();
    let t = std::thread::spawn(move || {
        for i in 1..=100i32 {
            let mut w = WireWriter::new();
            w.write_i32(i).unwrap();
            assert!(inbox.emit_event(mid, 1, w.finish()));
        }
    });
    t.join().unwrap();

    host.drain_turn(&mut vm).unwrap();
    assert_eq!(
        eval_js(&mut vm, "globalThis.__out = JSON.stringify(globalThis.__frames);"),
        "[100]",
        "CoalesceLatest must deliver only the single latest event"
    );
    assert_eq!(host.inbox().dropped_event_count(mid, 1), 99);

    eval_js(&mut vm, "globalThis.__sub1.remove(); globalThis.__sub2.remove();");
    assert_eq!(
        *state.observe_log.lock().unwrap(),
        vec![(1, 1), (1, 0)],
        "observe_event(1, 0) must fire only on 1->0 transition"
    );

    // Also test ibex_bytes_from_copy C export directly.
    let ptr = unsafe { ibex_bytes_from_copy(b"hello".as_ptr(), 5) };
    assert!(!ptr.is_null());
    unsafe { ibex_bytes_release(ptr) };

    host.teardown(&mut vm);
}

#[test]
fn late_background_completion_after_vm_drop_has_zero_uaf() {
    let state = MockNativeState::new();
    let b_ready = Arc::new(Barrier::new(2));
    let b_go = Arc::new(Barrier::new(2));
    *state.teardown_gate.lock().unwrap() = Some((Arc::clone(&b_ready), Arc::clone(&b_go)));

    {
        let mut vm = Vm::new(VmConfig::default()).expect("vm init");
        let host = NativeModuleHost::new(99, 1, 1);
        install_audio_module(&mut vm, &host, &state);
        eval_js(&mut vm, "Audio.computeAsync(5, -1);");
        // Wait until worker thread has retained IbexNativeInbox* and entered barrier.
        b_ready.wait();
        // Close inbox & drop Vm completely BEFORE releasing the background thread!
        host.teardown(&mut vm);
    }

    // Now let the background worker call ibex_async_resolve & ibex_emit_event AFTER Vm::drop!
    b_go.wait();
    let deadline = Instant::now() + Duration::from_secs(2);
    while state.late_resolve_results.lock().unwrap().len() < 2 && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(5));
    }
    assert_eq!(
        *state.late_resolve_results.lock().unwrap(),
        vec![0, 0],
        "late ibex_async_resolve and ibex_emit_event after Vm::drop must return 0 cleanly"
    );
}

#[test]
fn fail_closed_validation_and_multi_target_codegen() {
    let schema = sample_schema();
    let state = MockNativeState::new();

    // Wrong abi_version -> rejected
    let mut bad_abi = make_mock_vtable(&schema, &state);
    bad_abi.abi_version = 999;
    assert!(NativeModuleBinding::new(schema.clone(), bad_abi).is_err());

    // Wrong schema_hash -> rejected
    let mut bad_hash = make_mock_vtable(&schema, &state);
    bad_hash.schema_hash ^= 1;
    assert!(NativeModuleBinding::new(schema.clone(), bad_hash).is_err());

    // Sync + Main affinity -> rejected by schema.validate()
    let mut bad_schema = schema.clone();
    bad_schema.ops[0].affinity = ExecutionAffinity::Main;
    assert!(bad_schema.validate().is_err());

    // Multi-target codegen: Swift 6, Kotlin, TypeScript .d.ts
    let expected_hash = format!("0x{:016x}", schema.schema_hash());

    let swift = generate_swift6_bridge(&schema).expect("swift codegen");
    assert_eq!(swift.filename, "AudioBridge.swift");
    assert!(swift.content.contains(&expected_hash));
    assert!(swift.content.contains("public protocol AudioModule: Sendable"));
    assert!(swift.content.contains("@MainActor func showToast"));
    assert!(swift.content.contains("@_cdecl(\"ibex_audio_invoke_sync\")"));
    assert!(swift.content.contains("ibex_inbox_retain"));
    assert!(!swift.content.contains("[String: Any]"), "Swift 6 codegen must never use [String: Any]");

    let kotlin = generate_kotlin_bridge(&schema, "com.example.audio").expect("kotlin codegen");
    assert_eq!(kotlin.filename, "AudioBridge.kt");
    assert!(kotlin.content.contains(&expected_hash));
    assert!(kotlin.content.contains("suspend fun computeAsync"));
    assert!(kotlin.content.contains("input.use { owned ->"));
    assert!(kotlin.content.contains("@JvmInline value class PlayerHandle"));

    let dts = generate_ts_dts(&schema).expect("ts codegen");
    assert_eq!(dts.filename, "audio.d.ts");
    assert!(dts.content.contains(&expected_hash));
    assert!(dts.content.contains("declare module \"exact:mod/audio\""));
    assert!(dts.content.contains("options?: { signal?: AbortSignal }"));
    assert!(dts.content.contains("[Symbol.dispose](): void;"));

    // Verify shipped Swift 6 and Kotlin support runtime packages exist and define every bridged symbol.
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let swift_rt = std::fs::read_to_string(
        manifest_dir.join("swift/Sources/IbexNativeABI/IbexNativeABI.swift"),
    )
    .expect("read Swift 6 runtime");
    for sym in [
        "public enum IbexWireError",
        "public enum IbexDynamicValue",
        "public final class IbexBytes",
        "public final class IbexOpaqueSlab",
        "public final class IbexOpaqueFrame",
        "public struct IbexOwnedWireInput",
        "public struct IbexWireReader",
        "public struct IbexWireWriter",
        "Data(",
        "bytesNoCopy:",
    ] {
        assert!(swift_rt.contains(sym), "Swift 6 runtime missing symbol {sym}");
    }
    let kotlin_rt = std::fs::read_to_string(
        manifest_dir.join("kotlin/src/main/kotlin/dev/ibex/abi/IbexNativeABI.kt"),
    )
    .expect("read Kotlin runtime");
    for sym in [
        "data class IbexCallContext",
        "data class IbexHandle",
        "data class IbexAsyncToken",
        "class IbexBytes",
        "class IbexWireReader",
        "class IbexWireWriter",
        "class IbexInbox",
        "interface IbexKotlinModuleAdapter",
        "object IbexJniBridge",
    ] {
        assert!(kotlin_rt.contains(sym), "Kotlin runtime missing symbol {sym}");
    }
}

#[test]
fn multi_package_principal_attribution_shared_prototypes_illegal_ctor_and_scoped_listeners() {
    use ibex_native_abi::{NativeCallDecision, NativeHostHooks};

    struct PrincipalAuditHooks {
        calls: Arc<Mutex<Vec<(String, String)>>>,
        denied_principal: &'static str,
        denied_op: &'static str,
    }

    impl NativeHostHooks for PrincipalAuditHooks {
        fn before_call_for_principal(
            &mut self,
            principal: &str,
            _module_id: u32,
            _module_name: &str,
            op: &OpDecl,
            _args: &WirePayload,
            default_ctx: IbexCallContextC,
        ) -> NativeCallDecision {
            self.calls
                .lock()
                .unwrap()
                .push((principal.to_string(), op.name.clone()));
            if principal == self.denied_principal && op.name == self.denied_op {
                return NativeCallDecision::Deny {
                    code: "CAP_DENIED:outside_grant:exact:mod/audio".into(),
                    message: format!("op {} denied for {principal}", op.name),
                };
            }
            NativeCallDecision::Allow(default_ctx)
        }
    }

    let state = MockNativeState::new();
    let calls = Arc::new(Mutex::new(Vec::new()));
    let mut vm = Vm::new(VmConfig::default()).expect("vm init");
    ibex_web_core::install(&mut vm).expect("install web_core");

    let host = NativeModuleHost::with_hooks(
        77,
        1,
        1,
        Box::new(PrincipalAuditHooks {
            calls: Arc::clone(&calls),
            denied_principal: "pkg-b@2.0.0",
            denied_op: "echoDynamic",
        }),
    );

    let schema = sample_schema();
    let vtable = make_mock_vtable(&schema, &state);
    let binding = NativeModuleBinding::new(schema, vtable).expect("valid binding");
    let mid = host.register_module(binding).expect("register");

    // Bind two distinct per-package namespaces for the same native module.
    let ns_a = host
        .build_module_namespace_for_principal(&mut vm, "audio", "pkg-a@1.0.0")
        .expect("build pkg-a namespace");
    let r_a = vm.push_root(ns_a);
    let ns_b = host
        .build_module_namespace_for_principal(&mut vm, "audio", "pkg-b@2.0.0")
        .expect("build pkg-b namespace");
    let r_b = vm.push_root(ns_b);

    let g = vm.roots.intrinsics.global_obj;
    let ka = vm.roots.atoms.intern("AudioA");
    let kb = vm.roots.atoms.intern("AudioB");
    let va = vm.root_at(r_a);
    let vb = vm.root_at(r_b);
    put_own_prop_unchecked(&mut vm, g, ka, va).unwrap();
    put_own_prop_unchecked(&mut vm, g, kb, vb).unwrap();
    vm.pop_roots(r_a);

    // 1. Module ops attribute per principal; pkg-b denied op throws frozen structured CAP_DENIED;
    //    shared Player prototype supports simultaneous handles from pkg-a & pkg-b, instanceof across
    //    both constructors, per-handle principal attribution on play(), and blocks new a.constructor(...)!
    let res = eval_js(
        &mut vm,
        r#"
        const echoA = AudioA.echoDynamic("ok-a");
        let deniedB = null;
        try {
            AudioB.echoDynamic("nope-b");
        } catch (e) {
            deniedB = {
                isTypeError: e instanceof TypeError,
                frozen: Object.isFrozen(e),
                code: e.code,
                reason: e.reason,
                cap: e.cap,
            };
        }

        const a = new AudioA.Player("track-a");
        const b = new AudioB.Player("track-b");
        const sharedProto = Object.getPrototypeOf(a) === Object.getPrototypeOf(b);
        const instCheck = (a instanceof AudioA.Player)
            && (a instanceof AudioB.Player)
            && (b instanceof AudioA.Player)
            && (b instanceof AudioB.Player);
        const playA = a.play(1.5);
        const playB = b.play(2.0);

        let ctorEscapeBlocked = false;
        try {
            new a.constructor("escape");
        } catch (e) {
            ctorEscapeBlocked = (e instanceof TypeError) && String(e.message).includes("Illegal constructor");
        }

        let protoFrozen = false;
        try {
            Object.getPrototypeOf(a).evil = 1;
        } catch (e) {
            protoFrozen = true;
        }

        globalThis.__framesA = [];
        globalThis.__framesB = [];
        AudioA.addListener("frame", v => globalThis.__framesA.push(v));
        AudioB.addListener("frame", v => globalThis.__framesB.push(v));

        // pkg-b calling removeAllListeners() MUST only clear pkg-b's listeners!
        AudioB.removeAllListeners();

        globalThis.__out = JSON.stringify({
            echoA,
            deniedB,
            sharedProto,
            instCheck,
            playA,
            playB,
            ctorEscapeBlocked,
            protoFrozen,
        });
        "#,
    );
    assert_eq!(
        res,
        r#"{"echoA":"ok-a","deniedB":{"isTypeError":true,"frozen":true,"code":"CAP_DENIED","reason":"outside_grant","cap":"exact:mod/audio"},"sharedProto":true,"instCheck":true,"playA":"playing:track-a@1.5","playB":"playing:track-b@2","ctorEscapeBlocked":true,"protoFrozen":true}"#
    );

    // Verify exact per-principal call attribution across module ops, constructors, and handle methods!
    assert_eq!(
        *calls.lock().unwrap(),
        vec![
            ("pkg-a@1.0.0".to_string(), "echoDynamic".to_string()),
            ("pkg-b@2.0.0".to_string(), "echoDynamic".to_string()),
            ("pkg-a@1.0.0".to_string(), "createPlayer".to_string()),
            ("pkg-b@2.0.0".to_string(), "createPlayer".to_string()),
            ("pkg-a@1.0.0".to_string(), "play".to_string()),
            ("pkg-b@2.0.0".to_string(), "play".to_string()),
        ]
    );

    // observe_event(1, 0) must NOT have fired yet because pkg-a's listener is still active!
    assert_eq!(*state.observe_log.lock().unwrap(), vec![(1, 1)]);

    // Emit an event: pkg-a receives it, pkg-b does not!
    let mut w = WireWriter::new();
    w.write_i32(42).unwrap();
    assert!(host.inbox().emit_event(mid, 1, w.finish()));
    host.drain_turn(&mut vm).unwrap();
    assert_eq!(
        eval_js(
            &mut vm,
            r#"globalThis.__out = JSON.stringify({ a: globalThis.__framesA, b: globalThis.__framesB });"#
        ),
        r#"{"a":[42],"b":[]}"#
    );

    // Now pkg-a removes its listeners -> observe_event(1, 0) fires!
    eval_js(&mut vm, r#"AudioA.removeAllListeners(); globalThis.__out = "done";"#);
    assert_eq!(*state.observe_log.lock().unwrap(), vec![(1, 1), (1, 0)]);

    host.teardown(&mut vm);
}

#[test]
fn security_hardening_event_isolation_subscribe_hook_zero_cap_slots_and_revoke_principal() {
    use ibex_native_abi::wire::{DYN_OBJECT, DYN_UTF8};
    use ibex_native_abi::{NativeCallDecision, NativeHostHooks};
    use ibex_seam::OpaqueHandleId;

    let mut schema = sample_schema();
    schema.classes[0].max_live_handles = 16;
    schema.events.push(EventDecl {
        event_id: 2,
        name: "dynamicEvt".into(),
        payload: NativeType::Dynamic,
        capacity: 4,
        overflow: OverflowPolicy::DropOldest,
    });
    schema.events.push(EventDecl {
        event_id: 3,
        name: "handleEvt".into(),
        payload: NativeType::Handle("Player".into()),
        capacity: 4,
        overflow: OverflowPolicy::DropOldest,
    });
    schema.events.push(EventDecl {
        event_id: 4,
        name: "blocked".into(),
        payload: NativeType::I32,
        capacity: 4,
        overflow: OverflowPolicy::DropOldest,
    });

    struct IsoHooks {
        calls: Arc<Mutex<Vec<(String, String)>>>,
        subscribes: Arc<Mutex<Vec<(String, String)>>>,
    }
    impl NativeHostHooks for IsoHooks {
        fn before_call_for_principal(
            &mut self,
            principal: &str,
            _module_id: u32,
            _module_name: &str,
            op: &OpDecl,
            _args: &WirePayload,
            default_ctx: IbexCallContextC,
        ) -> NativeCallDecision {
            self.calls
                .lock()
                .unwrap()
                .push((principal.to_string(), op.name.clone()));
            NativeCallDecision::Allow(default_ctx)
        }

        fn before_subscribe_for_principal(
            &mut self,
            principal: &str,
            _module_id: u32,
            _module_name: &str,
            event: &EventDecl,
        ) -> Result<(), (String, String)> {
            self.subscribes
                .lock()
                .unwrap()
                .push((principal.to_string(), event.name.clone()));
            if principal == "pkg-b@2.0.0" && event.name == "blocked" {
                return Err((
                    "CAP_DENIED:outside_grant:exact:mod/audio".into(),
                    "pkg-b cannot subscribe".into(),
                ));
            }
            Ok(())
        }
    }

    let state = MockNativeState::new();
    let calls = Arc::new(Mutex::new(Vec::new()));
    let subscribes = Arc::new(Mutex::new(Vec::new()));
    let vtable = make_mock_vtable(&schema, &state);
    let host = NativeModuleHost::with_hooks(
        88,
        1,
        1,
        Box::new(IsoHooks {
            calls: Arc::clone(&calls),
            subscribes: Arc::clone(&subscribes),
        }),
    );
    host.set_max_listeners_per_principal(4);
    let binding = NativeModuleBinding::new(schema, vtable).unwrap();
    let mid = host.register_module(binding).unwrap();

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ns_a = host
        .build_module_namespace_for_principal(&mut vm, "audio", "pkg-a@1.0.0")
        .unwrap();
    let r_a = vm.push_root(ns_a);
    let ns_b = host
        .build_module_namespace_for_principal(&mut vm, "audio", "pkg-b@2.0.0")
        .unwrap();
    let r_b = vm.push_root(ns_b);
    let g = vm.roots.intrinsics.global_obj;
    let a_a = vm.roots.atoms.intern("AudioA");
    let a_b = vm.roots.atoms.intern("AudioB");
    let va = vm.root_at(r_a);
    let vb = vm.root_at(r_b);
    put_own_prop_unchecked(&mut vm, g, a_a, va).unwrap();
    put_own_prop_unchecked(&mut vm, g, a_b, vb).unwrap();
    vm.pop_roots(r_a);

    // 1. Subscribing checks before_subscribe_for_principal, consumes 0 CapTable slots per
    //    addListener (after the 1 shared subscription prototype), and enforces per-principal quota!
    let sub_check = eval_js(
        &mut vm,
        r#"
        let blockedDenied = null;
        try {
            AudioB.addListener("blocked", () => {});
        } catch (e) {
            blockedDenied = { frozen: Object.isFrozen(e), code: e.code, reason: e.reason, cap: e.cap };
        }
        globalThis.__seenA = [];
        globalThis.__seenB = [];
        globalThis.__handleA = null;
        globalThis.__handleB = null;
        const s1 = AudioA.addListener("dynamicEvt", (o) => { o.tag = "mutated-by-a"; globalThis.__seenA.push(o.tag); });
        const s2 = AudioB.addListener("dynamicEvt", (o) => { globalThis.__seenB.push(o.tag); });
        const s3 = AudioA.addListener("handleEvt", (h) => { globalThis.__handleA = h; });
        const s4 = AudioB.addListener("handleEvt", (h) => { globalThis.__handleB = h; });
        const s5 = AudioB.addListener("frame", () => {});
        const s6 = AudioB.addListener("frame", () => {});
        let quotaThrew = false;
        try {
            AudioB.addListener("frame", () => {}); // 5th listener for pkg-b (> limit 4)
        } catch (e) {
            quotaThrew = (e instanceof TypeError) && Object.isFrozen(e)
                && e.code === "CAP_DENIED" && e.reason === "budget_exhausted" && e.cap === "exact:mod/audio";
        }
        s5.remove();
        s6.remove();
        globalThis.__out = JSON.stringify({ blockedDenied, quotaThrew, protoShared: Object.getPrototypeOf(s1) === Object.getPrototypeOf(s2) });
        "#,
    );
    assert_eq!(
        sub_check,
        r#"{"blockedDenied":{"frozen":true,"code":"CAP_DENIED","reason":"outside_grant","cap":"exact:mod/audio"},"quotaThrew":true,"protoShared":true}"#
    );
    let caps_before = vm.cap_live_count();
    eval_js(
        &mut vm,
        r#"
        const tmp1 = AudioA.addListener("frame", () => {});
        const tmp2 = AudioA.addListener("frame", () => {});
        tmp1.remove();
        tmp2.remove();
        globalThis.__out = "ok";
        "#,
    );
    assert_eq!(
        vm.cap_live_count(),
        caps_before,
        "addListener MUST allocate 0 CapTable slots per subscription"
    );

    // 2. Event isolation: Dynamic object decoded freshly per listener (no cross-package mutation),
    //    and Handle(Player) event attributed to each listener's principal (NOT "app")!
    let mut wd = WireWriter::new();
    wd.write_u8(DYN_OBJECT).unwrap();
    wd.write_u32(1).unwrap();
    wd.write_str("tag").unwrap();
    wd.write_u8(DYN_UTF8).unwrap();
    wd.write_str("orig").unwrap();
    assert!(host.inbox().emit_event(mid, 2, wd.finish()));

    let mut wh = WireWriter::new();
    let h_raw = state.next_handle_id.fetch_add(1, Ordering::Relaxed);
    state.player_uris.lock().unwrap().insert(h_raw, "evt-track".into());
    let h_idx = wh
        .push_handle(OpaqueHandleId {
            id: h_raw,
            generation: 1,
            tag: 1,
            account_partition_epoch: 1,
        })
        .unwrap();
    wh.write_u16(h_idx).unwrap();
    assert!(host.inbox().emit_event(mid, 3, wh.finish()));
    host.drain_turn(&mut vm).unwrap();

    let iso_out = eval_js(
        &mut vm,
        r#"
        const playA = globalThis.__handleA.play(1.0);
        const playB = globalThis.__handleB.play(2.0);
        globalThis.__out = JSON.stringify({
            seenA: globalThis.__seenA,
            seenB: globalThis.__seenB,
            playA,
            playB,
        });
        "#,
    );
    assert_eq!(
        iso_out,
        r#"{"seenA":["mutated-by-a"],"seenB":["orig"],"playA":"playing:evt-track@1","playB":"playing:evt-track@2"}"#
    );
    assert_eq!(
        *calls.lock().unwrap(),
        vec![
            ("pkg-a@1.0.0".to_string(), "play".to_string()),
            ("pkg-b@2.0.0".to_string(), "play".to_string()),
        ]
    );

    // 3. Per-principal revocation revokes pkg-b's functions, handles, and listeners while leaving pkg-a intact!
    host.revoke_principal(&mut vm, "pkg-b@2.0.0");
    let rev_out = eval_js(
        &mut vm,
        r#"
        let bFnRevoked = false;
        try { AudioB.echoDynamic("x"); } catch (e) { bFnRevoked = e instanceof TypeError; }
        let bHandleRevoked = false;
        try { globalThis.__handleB.play(3.0); } catch (e) { bHandleRevoked = e instanceof TypeError; }
        const aStillWorks = AudioA.echoDynamic("ok") === "ok"
            && globalThis.__handleA.play(4.0) === "playing:evt-track@4";
        globalThis.__out = JSON.stringify({ bFnRevoked, bHandleRevoked, aStillWorks });
        "#,
    );
    assert_eq!(
        rev_out,
        r#"{"bFnRevoked":true,"bHandleRevoked":true,"aStillWorks":true}"#
    );

    host.teardown(&mut vm);
}
