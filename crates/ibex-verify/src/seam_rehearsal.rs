//! Hostless `ibex-seam` lifetime & shape rehearsal (`LLP 0018.004 §2.4`).
//!
//! Exercises real `DetachedBufferScope` expiry (`with_detached_buffers`), `HandleTable`
//! revocation, and `TypedSlab` / `ContractShape` round-trips against guest JS/TS modules on CI
//! without iOS/Android emulators.
//!
//! @ref LLP 0018.004#24-hostless-ibex-seam-lifetime-rehearsal-cratesibex-verifysrcseam_rehearsalrs — DetachedBuffer, HandleTable & TypedSlab guest rehearsals

use crate::report::Finding;
use crate::world::TestWorld;
use crate::verify_rt::{
    FifoSchedulePolicy, JsonValue, PromisePoll, TurnDriver, drive_turn_with_policy, poll_promise,
    with_active_driver_scope,
};
use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, ObjectCell, TypedArrayCell};
use ibex_seam::direct::{BufferOwnership, read_uint8_bytes, with_detached_buffers};
use ibex_seam::handle::{
    HandleTable, OpaqueHandleBrand, mint_opaque_handle_js, read_opaque_handle_js,
};
use ibex_seam::{ContractShape, ContractValue, TypedSlab, TypedSlabSchema, read_contract_value};
use ibex_value::{HeapPtr32, Value};
use ibex_vm::inspect_hooks::{
    HeapEdgeKind, HeapEdgeLabel, HeapGraphVisitor, HeapNodeInfo, HeapNodeRef, RootCategory,
};
use ibex_vm::{ThrownReport, Vm, array};
use std::sync::{Arc, Mutex};

/// Summary returned by each hostless seam rehearsal helper.
#[derive(Clone, Debug, Default)]
pub struct SeamRehearsalReport {
    pub passed: bool,
    pub findings: Vec<Finding>,
}

struct DetachedTypedArrayDetector {
    ptrs: Vec<HeapPtr32>,
}

impl HeapGraphVisitor for DetachedTypedArrayDetector {
    fn on_node(&mut self, info: HeapNodeInfo) {
        if let HeapNodeRef::Cell(ptr) = info.node_ref {
            self.ptrs.push(ptr);
        }
    }
    fn on_root_edge(&mut self, _: RootCategory, _: HeapEdgeLabel<'_>, _: HeapNodeRef) {}
    fn on_edge(&mut self, _: HeapNodeRef, _: HeapEdgeKind, _: HeapEdgeLabel<'_>, _: HeapNodeRef) {}
}

fn count_rooted_detached_buffers(vm: &mut Vm) -> Result<usize, String> {
    let mut det = DetachedTypedArrayDetector { ptrs: Vec::new() };
    vm.visit_heap_graph(false, &mut det)
        .map_err(|e| format!("visit_heap_graph failed during detached buffer check: {e}"))?;
    let mut count = 0usize;
    for ptr in det.ptrs {
        if ptr.is_null() {
            continue;
        }
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::TypedArray) => {
                let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
                if ibex_vm::typed_array::is_typed_array_detached(vm, ta) {
                    count += 1;
                }
            }
            Some(CellKind::ArrayBuffer) => {
                let ab = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell) };
                if !vm.heap.ept.is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER) {
                    count += 1;
                }
            }
            _ => {}
        }
    }
    Ok(count)
}

fn load_export(vm: &mut Vm, ns: Value, name: &str) -> Result<Value, String> {
    let atom = vm
        .try_intern_atom(name)
        .map_err(|_| "OOM interning export name".to_owned())?;
    let val = ibex_vm::object::get_prop_result(vm, ns, atom, None)
        .map_err(|_| format!("export '{name}' not found on module"))?;
    if !ibex_vm::proxy::is_callable(vm, val) {
        return Err(format!("export '{name}' is not a callable function"));
    }
    Ok(val)
}

enum ExportCallError {
    Thrown(Box<ThrownReport>),
    Runtime(String),
}

/// Invoke `callee(args)` and settle any returned Promise (or drain queued microtasks for sync
/// returns) so async exports and `Promise.resolve().then(...)` callbacks actually execute.
fn call_and_settle_export(
    vm: &mut Vm,
    driver: &mut TurnDriver,
    callee: Value,
    args: &[Value],
) -> Result<Value, ExportCallError> {
    let ret = match with_active_driver_scope(vm, driver, |vm| {
        vm.call_value(callee, Value::UNDEFINED, args)
    }) {
        Ok(v) => v,
        Err(exc) => {
            if vm.budget_exhausted() {
                return Err(ExportCallError::Runtime("fuel budget exceeded".into()));
            }
            if vm.memory_exhausted() {
                return Err(ExportCallError::Runtime("out of memory".into()));
            }
            return Err(ExportCallError::Thrown(Box::new(vm.inspect_thrown(exc))));
        }
    };
    let top_root = vm.pin_host_root(ret, 0);
    let is_promise = !matches!(poll_promise(vm, ret), PromisePoll::NotAPromise(_));
    let drive_res = if is_promise {
        let mut policy = FifoSchedulePolicy;
        drive_turn_with_policy(vm, driver, Some(&top_root), &mut policy).map(|_| ())
    } else {
        with_active_driver_scope(vm, driver, |vm| vm.drain_microtasks())
    };
    let final_val = vm.read_host_root(&top_root).unwrap_or(Value::UNDEFINED);
    vm.unpin_host_root(top_root);
    if let Err(e) = drive_res {
        return match e {
            ibex_vm::VmError::Thrown(_) => {
                Err(ExportCallError::Thrown(Box::new(vm.inspect_pending_exception())))
            }
            other => Err(ExportCallError::Runtime(other.to_string())),
        };
    }
    match poll_promise(vm, final_val) {
        PromisePoll::Fulfilled(v) | PromisePoll::NotAPromise(v) => Ok(v),
        PromisePoll::Rejected(err_v) => {
            vm.mark_promise_rejection_observed(final_val);
            Err(ExportCallError::Thrown(Box::new(vm.inspect_thrown(err_v))))
        }
        PromisePoll::Pending => Err(ExportCallError::Runtime(
            "export promise remained pending after quiescence".into(),
        )),
    }
}

/// Rehearse `BufferOwnership::DetachedOnReturn` lifetime discipline (`LLP 0018.004 §2.4`):
/// 1. Calls `ingest_export(borrowedUint8Array)` inside `with_detached_buffers`.
/// 2. Exits the scope (deterministically detaching the backing `ArrayBuffer`) and runs `collect_major()`.
/// 3. Checks both whether any rooted `TypedArray` still points to a detached buffer AND calls
///    `followup_export()`, verifying it returns the intact payload bytes without reading detached memory!
pub fn rehearse_detached_buffer_retention(
    world: &TestWorld,
    ingest_export: &str,
    followup_export: &str,
    payload: &[u8],
) -> Result<SeamRehearsalReport, String> {
    let (mut vm, mut driver, _model, _st) = world.boot_persistent_vm()?;
    vm.set_fuel_budget(world.host_config().fuel_budget);

    let ns = with_active_driver_scope(&mut vm, &mut driver, |vm| {
        vm.run_module(world.ibc_bytes().to_vec())
    })
    .map_err(|e| format!("seam rehearsal module load failed: {e}"))?;
    let r_ns = vm.pin_host_root(ns, 0);

    let ns_live = vm.read_host_root(&r_ns).unwrap();
    let ingest_fn = load_export(&mut vm, ns_live, ingest_export)?;
    let r_ingest = vm.pin_host_root(ingest_fn, 0);
    let ns_live = vm.read_host_root(&r_ns).unwrap();
    let followup_fn = load_export(&mut vm, ns_live, followup_export)?;
    let r_followup = vm.pin_host_root(followup_fn, 0);

    let mut findings = Vec::new();

    // 1. Invoke ingest_export with a DetachedOnReturn Uint8Array inside DetachedBufferScope.
    let ingest_res: Result<(), String> = with_detached_buffers(&mut vm, |scope| {
        let buf_val = scope
            .alloc_uint8_array(payload, BufferOwnership::DetachedOnReturn)
            .map_err(|e| e.to_string())?;
        let r_buf = scope.vm().pin_host_root(buf_val, 0);
        let live_ingest = scope.vm().read_host_root(&r_ingest).unwrap();
        let live_buf = scope.vm().read_host_root(&r_buf).unwrap();
        let res = call_and_settle_export(scope.vm(), &mut driver, live_ingest, &[live_buf]);
        scope.vm().unpin_host_root(r_buf);
        match res {
            Ok(_) => Ok(()),
            Err(ExportCallError::Thrown(rep)) => Err(rep.format_with_stack()),
            Err(ExportCallError::Runtime(msg)) => Err(msg),
        }
    });
    if let Err(msg) = ingest_res {
        findings.push(Finding::error(
            "seam",
            "SEAM_INGEST_FAILED",
            format!("guest '{ingest_export}' failed during DetachedBufferScope turn: {msg}"),
        ));
    }

    // 2. Scope dropped -> buffer detached! Compact heap with collect_major().
    crate::world::vm_collect_major(&mut vm)
        .map_err(|e| format!("collect_major after detached scope failed: {e}"))?;

    // Check if guest improperly retained a reference to the now-detached TypedArray or ArrayBuffer!
    let retained_detached = count_rooted_detached_buffers(&mut vm)?;
    if retained_detached > 0 {
        findings.push(
            Finding::error(
                "seam",
                "SEAM_DETACHED_RETENTION",
                format!(
                    "guest retained {retained_detached} detached buffer/TypedArray view(s) past DetachedBufferScope expiry (must copy via .slice() before returning)"
                ),
            )
            .with_details(JsonValue::object([(
                "retainedDetachedViews",
                JsonValue::Number(retained_detached as f64),
            )])),
        );
    }

    // 3. Call follow-up export and check bytes / exception.
    let live_followup = vm.read_host_root(&r_followup).unwrap();
    let follow_res = call_and_settle_export(&mut vm, &mut driver, live_followup, &[]);
    match follow_res {
        Ok(val) => {
            if let Some(bytes) = read_uint8_bytes(&vm, val) {
                if bytes != payload {
                    findings.push(
                        Finding::error(
                            "seam",
                            "SEAM_DETACHED_RETENTION",
                            format!(
                                "guest '{followup_export}' returned {} bytes (expected {} intact bytes; likely read detached buffer)",
                                bytes.len(),
                                payload.len()
                            ),
                        )
                        .with_details(JsonValue::object([
                            ("expectedLen", JsonValue::Number(payload.len() as f64)),
                            ("actualLen", JsonValue::Number(bytes.len() as f64)),
                        ])),
                    );
                }
            } else if !payload.is_empty() && val.as_f64() != Some(payload.len() as f64) {
                // Allow returning either the copied Uint8Array or its intact byteLength.
                if findings.is_empty() {
                    findings.push(Finding::error(
                        "seam",
                        "SEAM_DETACHED_RETENTION",
                        format!(
                            "guest '{followup_export}' did not preserve detached buffer payload (returned unexpected value)"
                        ),
                    ));
                }
            }
        }
        Err(ExportCallError::Thrown(rep)) => {
            findings.push(
                Finding::error(
                    "seam",
                    "SEAM_DETACHED_RETENTION",
                    format!(
                        "guest '{followup_export}' threw after DetachedBufferScope expiry: {}",
                        rep.summary
                    ),
                )
                .with_stack(rep.vm_frames),
            );
        }
        Err(ExportCallError::Runtime(msg)) => {
            findings.push(Finding::error(
                "seam",
                "SEAM_DETACHED_RETENTION",
                format!("guest '{followup_export}' failed after DetachedBufferScope expiry: {msg}"),
            ));
        }
    }

    vm.unpin_host_root(r_followup);
    vm.unpin_host_root(r_ingest);
    vm.unpin_host_root(r_ns);

    let passed = findings.is_empty();
    Ok(SeamRehearsalReport { passed, findings })
}

/// Rehearse `ibex_seam::handle::HandleTable` revocation across a legal turn boundary
/// (`LLP 0018.004 §2.4`).
///
/// Installs `globalThis.readNativeHandle(handle)` backed by a real `HandleTable<String>` +
/// `OpaqueHandleBrand`: returns the payload while live, throws frozen `CAP_DENIED` after
/// revocation (`close` / `bump_partition_epoch`). Calls `ingest_export(handle)`, revokes the
/// handle, runs `collect_major()`, calls `after_revoke_export()`, and asserts graceful handling
/// with zero unhandled rejections or uncaught crashes!
pub fn rehearse_handle_revocation(
    world: &TestWorld,
    ingest_export: &str,
    after_revoke_export: &str,
    bump_partition: bool,
) -> Result<SeamRehearsalReport, String> {
    let (mut vm, mut driver, _model, _st) = world.boot_persistent_vm()?;
    vm.set_fuel_budget(world.host_config().fuel_budget);

    let brand = OpaqueHandleBrand::register_in_vm(&mut vm);
    let table = Arc::new(Mutex::new(HandleTable::<String>::new(1)));
    let handle_id = table.lock().unwrap().insert(1, "secret_native_resource".into());

    // Expose readNativeHandle host cap backed by HandleTable::get.
    let tbl_c = Arc::clone(&table);
    let (deref_fn, _slot) = vm
        .mint_host_cap(
            "readNativeHandle",
            Box::new(move |vm, _slot, args| {
                let raw = args.first().copied().unwrap_or(Value::UNDEFINED);
                let id = read_opaque_handle_js(vm, brand, raw, Some(1)).map_err(|e| {
                    vm.make_cap_denied_error("invalid_handle", "handle", &e.to_string())
                })?;
                let g = tbl_c.lock().unwrap();
                match g.get(id, Some(1)) {
                    Ok(s) => {
                        let ptr = vm.alloc_str(s).map_err(|_| Value::UNDEFINED)?;
                        Ok(Value::from_string(ptr))
                    }
                    Err(e) => Err(vm.make_cap_denied_error(
                        "handle_revoked",
                        "handle",
                        &e.to_string(),
                    )),
                }
            }),
        )
        .map_err(|e| e.to_string())?;
    vm.set_global("readNativeHandle", deref_fn)
        .map_err(|e| e.to_string())?;

    let ns = with_active_driver_scope(&mut vm, &mut driver, |vm| {
        vm.run_module(world.ibc_bytes().to_vec())
    })
    .map_err(|e| format!("handle rehearsal module load failed: {e}"))?;
    let r_ns = vm.pin_host_root(ns, 0);
    let ns_live = vm.read_host_root(&r_ns).unwrap();
    let ingest_fn = load_export(&mut vm, ns_live, ingest_export)?;
    let r_ingest = vm.pin_host_root(ingest_fn, 0);
    let ns_live = vm.read_host_root(&r_ns).unwrap();
    let after_fn = load_export(&mut vm, ns_live, after_revoke_export)?;
    let r_after = vm.pin_host_root(after_fn, 0);

    let js_handle = mint_opaque_handle_js(&mut vm, brand, handle_id).map_err(|e| e.to_string())?;
    let r_handle = vm.pin_host_root(js_handle, 0);

    let mut findings = Vec::new();
    let live_ingest = vm.read_host_root(&r_ingest).unwrap();
    let live_handle = vm.read_host_root(&r_handle).unwrap();
    match call_and_settle_export(&mut vm, &mut driver, live_ingest, &[live_handle]) {
        Ok(_) => {}
        Err(ExportCallError::Thrown(rep)) => {
            findings.push(
                Finding::error(
                    "seam",
                    "SEAM_HANDLE_INGEST_FAILED",
                    format!("guest '{ingest_export}' failed with live handle: {}", rep.summary),
                )
                .with_stack(rep.vm_frames),
            );
        }
        Err(ExportCallError::Runtime(msg)) => {
            findings.push(Finding::error(
                "seam",
                "SEAM_HANDLE_INGEST_FAILED",
                format!("guest '{ingest_export}' failed with live handle: {msg}"),
            ));
        }
    }
    vm.unpin_host_root(r_handle);

    // Revoke handle at legal turn boundary!
    {
        let mut g = table.lock().unwrap();
        if bump_partition {
            g.bump_partition_epoch();
        } else {
            let _ = g.close(handle_id, Some(1));
        }
    }
    crate::world::vm_collect_major(&mut vm)
        .map_err(|e| format!("collect_major after handle revoke failed: {e}"))?;

    let live_after = vm.read_host_root(&r_after).unwrap();
    match call_and_settle_export(&mut vm, &mut driver, live_after, &[]) {
        Ok(_) => {}
        Err(ExportCallError::Thrown(rep)) => {
            findings.push(
                Finding::error(
                    "seam",
                    "SEAM_REVOKED_HANDLE_UNHANDLED",
                    format!(
                        "guest '{after_revoke_export}' crashed after handle revocation: {}",
                        rep.summary
                    ),
                )
                .with_stack(rep.vm_frames),
            );
        }
        Err(ExportCallError::Runtime(msg)) => {
            findings.push(Finding::error(
                "seam",
                "SEAM_REVOKED_HANDLE_UNHANDLED",
                format!("guest '{after_revoke_export}' failed after handle revocation: {msg}"),
            ));
        }
    }

    let (unhandled, overflow) = vm.take_unhandled_rejections();
    if !unhandled.is_empty() || overflow > 0 {
        findings.push(Finding::error(
            "seam",
            "SEAM_REVOKED_HANDLE_UNHANDLED_REJECTION",
            format!(
                "handle revocation left {} unhandled rejection(s)",
                unhandled.len() + overflow
            ),
        ));
    }

    vm.unpin_host_root(r_after);
    vm.unpin_host_root(r_ingest);
    vm.unpin_host_root(r_ns);

    let passed = !findings
        .iter()
        .any(|f| f.severity == crate::report::Severity::Error);
    Ok(SeamRehearsalReport { passed, findings })
}

/// Rehearse `TypedSlab` materialization into JS, guest export execution, and typed `ContractShape`
/// read-back validation (plus optional advisory monomorphic shape check per `LLP 0018.004 §2.4`).
pub fn rehearse_typed_slab_roundtrip(
    world: &TestWorld,
    export_name: &str,
    schema: &TypedSlabSchema,
    slab: &TypedSlab,
    expected_output_shape: &ContractShape,
    check_monomorphic_shape: bool,
) -> Result<(SeamRehearsalReport, Option<ContractValue>), String> {
    let (mut vm, mut driver, _model, _st) = world.boot_persistent_vm()?;
    vm.set_fuel_budget(world.host_config().fuel_budget);

    let reg = schema
        .register_in_vm(&mut vm)
        .map_err(|e| format!("register slab schema failed: {e}"))?;
    let ns = with_active_driver_scope(&mut vm, &mut driver, |vm| {
        vm.run_module(world.ibc_bytes().to_vec())
    })
    .map_err(|e| format!("slab rehearsal module load failed: {e}"))?;
    let r_ns = vm.pin_host_root(ns, 0);
    let ns_live = vm.read_host_root(&r_ns).unwrap();
    let callee = load_export(&mut vm, ns_live, export_name)?;
    let r_callee = vm.pin_host_root(callee, 0);

    let rows_val = slab
        .materialize_range_to_js(&mut vm, &reg, 0..slab.row_count())
        .map_err(|e| format!("materialize_range_to_js failed: {e}"))?;
    let r_rows = vm.pin_host_root(rows_val, 0);

    let live_callee = vm.read_host_root(&r_callee).unwrap();
    let live_rows = vm.read_host_root(&r_rows).unwrap();
    let call_res = call_and_settle_export(&mut vm, &mut driver, live_callee, &[live_rows]);
    vm.unpin_host_root(r_rows);

    let mut findings = Vec::new();
    let mut parsed_value = None;

    match call_res {
        Ok(ret_val) => {
            let r_ret = vm.pin_host_root(ret_val, 0);
            let live_ret = vm.read_host_root(&r_ret).unwrap();
            match read_contract_value(&mut vm, expected_output_shape, live_ret, "$") {
                Ok(cv) => {
                    parsed_value = Some(cv);
                }
                Err(e) => {
                    findings.push(Finding::error(
                        "seam",
                        "SEAM_CONTRACT_OUTPUT_MISMATCH",
                        format!("guest '{export_name}' output violated ContractShape: {e}"),
                    ));
                }
            }

            // Reload `r_ret` after `read_contract_value` because getters may allocate and trigger GC,
            // and guard against corrupt heap if OOM occurred mid-major-GC!
            let live_ret = vm.read_host_root(&r_ret).unwrap_or(Value::UNDEFINED);
            // Optional advisory monomorphic shape check on returned row arrays (Warning only!).
            if check_monomorphic_shape
                && !vm.heap.is_corrupt()
                && let Some(arr_ptr) = live_ret.as_ptr().filter(|p| !p.is_null() && live_ret.is_object())
            {
                let hdr = unsafe { *(vm.heap.ptr_to_raw(arr_ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::Array) {
                    let len = array::array_len(&vm, arr_ptr).min(65_536);
                    let mut shapes_seen = std::collections::HashSet::new();
                    for i in 0..len {
                        let elem = array::array_get(&vm, arr_ptr, i);
                        if let Some(ep) = elem.as_ptr().filter(|p| !p.is_null() && elem.is_object()) {
                            let eh = unsafe { *(vm.heap.ptr_to_raw(ep) as *const CellHeader) };
                            if eh.kind() == Some(CellKind::Object) {
                                let sh = unsafe {
                                    (*(vm.heap.ptr_to_raw(ep) as *const ObjectCell))
                                        .header
                                        .extra
                                };
                                shapes_seen.insert(sh);
                            }
                        }
                    }
                    if shapes_seen.len() > 1 {
                        findings.push(
                            Finding::warning(
                                "seam",
                                "SEAM_POLYMORPHIC_OUTPUT_SHAPE",
                                format!(
                                    "advisory: returned array rows span {} distinct hidden-class shapes (polymorphic seam output)",
                                    shapes_seen.len()
                                ),
                            )
                            .with_details(JsonValue::object([(
                                "distinctShapes",
                                JsonValue::Number(shapes_seen.len() as f64),
                            )])),
                        );
                    }
                }
            }
            vm.unpin_host_root(r_ret);
        }
        Err(ExportCallError::Thrown(rep)) => {
            findings.push(
                Finding::error(
                    "seam",
                    "SEAM_SLAB_EXEC_FAILED",
                    format!("guest '{export_name}' threw on TypedSlab rows: {}", rep.summary),
                )
                .with_stack(rep.vm_frames),
            );
        }
        Err(ExportCallError::Runtime(msg)) => {
            findings.push(Finding::error(
                "seam",
                "SEAM_SLAB_EXEC_FAILED",
                format!("guest '{export_name}' failed on TypedSlab rows: {msg}"),
            ));
        }
    }

    vm.unpin_host_root(r_callee);
    vm.unpin_host_root(r_ns);

    let passed = !findings
        .iter()
        .any(|f| f.severity == crate::report::Severity::Error);
    Ok((SeamRehearsalReport { passed, findings }, parsed_value))
}
