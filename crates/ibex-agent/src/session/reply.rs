//! Async tool reply settlement, taint propagation onto returned artifacts, lossless slab
//! journaling, and inert `__ibex$scope` register/cell helpers.

use super::*;

impl AgentSession {
    pub(super) fn apply_async_reply(
        &mut self,
        reply: AsyncCallReply,
        active_run_generation: u64,
        in_flight: &mut HashMap<u64, TrackedAsyncCall>,
        replay_journal: &Option<Arc<Mutex<ReplayJournal>>>,
        replay_artifacts: Option<&BTreeMap<String, Vec<u8>>>,
    ) -> Result<(), TurnRunErr> {
        // Strict run-generation fence: drop late replies from expired/cancelled/rolled-back turns!
        if reply.run_generation != active_run_generation {
            return Ok(());
        }
        let Some(tracked) = in_flight.remove(&reply.call_id) else {
            return Ok(());
        };
        let propagated_input_taint = if tracked.allows_declassify {
            0
        } else {
            tracked.req.input_artifact_taint
        };
        let combined_out_taint = reply.taint_bits | tracked.meta_taints | propagated_input_taint;

        match reply.outcome {
            Ok(payload) => {
                let mut is_artifact_return = false;
                let mut is_tainted_artifact = false;
                let mut candidate_shape: Option<String> = None;
                let mat_res: Result<(Value, ReplayPayload, Option<JsonValue>), MaterializeErr> =
                    match payload {
                        AsyncReturnPayload::Json(j) => match json_to_js(&mut self.vm, &j) {
                            Ok(v) => {
                                candidate_shape = Some(crate::json::infer_ts_type_of_json(&j, 0));
                                let rp = ReplayPayload::from_json(&j);
                                Ok((v, rp, Some(j)))
                            }
                            Err(e) => Err(MaterializeErr::Reject(e)),
                        },
                        AsyncReturnPayload::Bytes(b) => {
                            candidate_shape = Some(format!("Uint8Array /* len={} */", b.len()));
                            let rp = ReplayPayload::Bytes(b.clone());
                            match alloc_vm_u8_array(&mut self.vm, b) {
                                Ok(v) => Ok((v, rp, None)),
                                Err(_) => Err(MaterializeErr::FatalVm(VmError::OutOfMemory)),
                            }
                        }
                        AsyncReturnPayload::Artifact(hid) => {
                            is_artifact_return = true;
                            let rec_opt = self.artifact_store.lock().unwrap().get(hid).cloned();
                            match rec_opt {
                                None => Err(MaterializeErr::Reject(
                                    "async tool returned invalid ArtifactRef".into(),
                                )),
                                Some(mut rec) => {
                                    // Stamp tool/reply/input taint onto returned handle (minting a
                                    // fresh handle if taint increases so shared handles are never mutated!).
                                    let target_hid = if (combined_out_taint & !rec.taint_mask) != 0
                                    {
                                        rec.taint_mask |= combined_out_taint;
                                        match self.artifact_store.lock().unwrap().put(rec.clone()) {
                                            Ok(new_hid) => Ok(new_hid),
                                            Err(e) => Err(MaterializeErr::Reject(e)),
                                        }
                                    } else {
                                        Ok(hid)
                                    };
                                    is_tainted_artifact = rec.taint_mask != 0;
                                    candidate_shape = Some("ArtifactRef".to_owned());
                                    match target_hid {
                                        Err(e) => Err(e),
                                        Ok(final_hid) => {
                                            if let Some(journal) = replay_journal
                                                && (self.config.record_tainted_outputs
                                                    || (rec.guest_readable && rec.taint_mask == 0))
                                            {
                                                journal.lock().unwrap().store_artifact_bytes(
                                                    &rec.internal_sha256,
                                                    &rec.bytes,
                                                );
                                            }
                                            let rp = ReplayPayload::Artifact {
                                                sha256: rec.internal_sha256,
                                                byte_len: rec.bytes.len(),
                                                media_type: rec.media_type,
                                                label: rec.label,
                                                taint_mask: rec.taint_mask,
                                                guest_readable: rec.guest_readable,
                                            };
                                            match mint_artifact_ref_js(
                                                &mut self.vm,
                                                self.artifact_brand,
                                                final_hid,
                                            ) {
                                                Ok(v) => Ok((v, rp, None)),
                                                Err(e) => Err(MaterializeErr::FatalVm(e)),
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        AsyncReturnPayload::NewArtifact(mut rec) => {
                            is_artifact_return = true;
                            rec.taint_mask |= combined_out_taint;
                            is_tainted_artifact = rec.taint_mask != 0;
                            candidate_shape = Some("ArtifactRef".to_owned());
                            if let Some(journal) = replay_journal
                                && (self.config.record_tainted_outputs
                                    || (rec.guest_readable && rec.taint_mask == 0))
                            {
                                journal
                                    .lock()
                                    .unwrap()
                                    .store_artifact_bytes(&rec.internal_sha256, &rec.bytes);
                            }
                            let rp = ReplayPayload::Artifact {
                                sha256: rec.internal_sha256.clone(),
                                byte_len: rec.bytes.len(),
                                media_type: rec.media_type.clone(),
                                label: rec.label.clone(),
                                taint_mask: rec.taint_mask,
                                guest_readable: rec.guest_readable,
                            };
                            match self.artifact_store.lock().unwrap().put(rec) {
                                Err(e) => Err(MaterializeErr::Reject(e)),
                                Ok(hid) => match mint_artifact_ref_js(
                                    &mut self.vm,
                                    self.artifact_brand,
                                    hid,
                                ) {
                                    Ok(v) => Ok((v, rp, None)),
                                    Err(e) => {
                                        let _ = self.artifact_store.lock().unwrap().close(hid);
                                        Err(MaterializeErr::FatalVm(e))
                                    }
                                },
                            }
                        }
                        AsyncReturnPayload::Slab { slab, schema } => {
                            let reg = {
                                let st = self.tool_state.lock().unwrap();
                                st.slab_shape_cache.get(&schema.schema_id).cloned()
                            };
                            let reg_res = match reg {
                                Some(r) => Ok(r),
                                None => match schema.register_in_vm(&mut self.vm) {
                                    Ok(fresh) => {
                                        self.tool_state
                                            .lock()
                                            .unwrap()
                                            .slab_shape_cache
                                            .insert(schema.schema_id, fresh.clone());
                                        Ok(fresh)
                                    }
                                    Err(e) => Err(MaterializeErr::Reject(format!(
                                        "slab schema: {e}"
                                    ))),
                                },
                            };
                            match reg_res {
                                Err(e) => Err(e),
                                Ok(reg) => {
                                    let rows = slab.row_count();
                                    match slab.materialize_range_to_js(&mut self.vm, &reg, 0..rows) {
                                        Ok(v) => {
                                            candidate_shape = Some(infer_ts_type_of_js(
                                                &self.vm,
                                                v,
                                                Some(self.artifact_brand),
                                                0,
                                            ));
                                            let rv = ReplayValue::from_js(&self.vm, v)
                                                .unwrap_or(ReplayValue::Undefined);
                                            Ok((v, ReplayPayload::Value(rv), None))
                                        }
                                        Err(e) => Err(MaterializeErr::Reject(format!(
                                            "slab materialize: {e}"
                                        ))),
                                    }
                                }
                            }
                        }
                        AsyncReturnPayload::Replay(rp) => {
                            if let ReplayPayload::Artifact { taint_mask, .. } = &rp {
                                is_artifact_return = true;
                                is_tainted_artifact = *taint_mask != 0;
                            }
                            match materialize_replay_payload(
                                &mut self.vm,
                                &rp,
                                Some(self.artifact_brand),
                                Some(&self.artifact_store),
                                replay_artifacts,
                            ) {
                                Ok(v) => {
                                    candidate_shape = Some(infer_ts_type_of_js(
                                        &self.vm,
                                        v,
                                        Some(self.artifact_brand),
                                        0,
                                    ));
                                    Ok((v, rp, None))
                                }
                                Err(e) => Err(MaterializeErr::Reject(e)),
                            }
                        }
                    };

                let (js_val, replay_payload, out_json_opt) = match mat_res {
                    Ok(triple) => triple,
                    Err(MaterializeErr::Reject(err_msg)) => {
                        self.reject_and_finalize_async(
                            tracked,
                            combined_out_taint,
                            err_msg,
                            None,
                            replay_journal,
                        );
                        return Ok(());
                    }
                    Err(MaterializeErr::FatalVm(vm_err)) => {
                        // Never leak pinned HostRoot or leave ledger Pending on fatal VM OOM!
                        self.vm
                            .unpin_host_root(tracked.host_promise.into_host_root());
                        let msg = vm_err.to_string();
                        self.finalize_async_unlocked(
                            tracked.req.call_id,
                            tracked.req.call_seq,
                            false,
                            Some(msg.clone()),
                            combined_out_taint,
                            EffectReceiptStatus::Failed {
                                error: msg,
                                cap_denied_reason: None,
                            },
                        );
                        return Err(TurnRunErr::Vm(vm_err));
                    }
                };

                // Optional runtime `output_schema` validation (with redacted error values).
                let validate_out = self.tool_state.lock().unwrap().validate_outputs;
                if validate_out && let Some(ref os) = tracked.output_schema {
                    let schema_err = if let Some(ref out_j) = out_json_opt {
                        validate_json_schema_with_artifacts(os, out_j, &HashSet::new(), true).err()
                    } else if matches!(replay_payload, ReplayPayload::Bytes(_))
                        && matches!(
                            os.get("type").and_then(JsonValue::as_str),
                            Some("string" | "number" | "integer" | "boolean" | "array")
                        )
                    {
                        Some("expected JSON value matching outputSchema, got binary bytes".into())
                    } else {
                        None
                    };
                    if let Some(msg) = schema_err {
                        let err_msg = format!(
                            "tools.{}: output schema violation: {msg}",
                            tracked.req.tool_name
                        );
                        self.reject_and_finalize_async(
                            tracked,
                            combined_out_taint,
                            err_msg,
                            None,
                            replay_journal,
                        );
                        return Ok(());
                    }
                }

                let taint_to_latch = if is_artifact_return {
                    0 // Blind artifact return does NOT taint session until read!
                } else {
                    combined_out_taint
                };
                self.finalize_async_unlocked(
                    tracked.req.call_id,
                    tracked.req.call_seq,
                    true,
                    None,
                    taint_to_latch,
                    EffectReceiptStatus::Committed {
                        payload: replay_payload.clone(),
                        taint_bits: taint_to_latch,
                    },
                );
                // Strict confidentiality gate (`LLP 0017.002 §2.4`): record purely structural
                // `result_shape` ONLY when completely untainted!
                {
                    let mut st = self.tool_state.lock().unwrap();
                    if combined_out_taint == 0
                        && tracked.meta_taints == 0
                        && st.taint_mask == 0
                        && !is_tainted_artifact
                    {
                        st.set_call_result_shape(tracked.req.call_id, candidate_shape);
                    }
                }
                if let Some(journal) = replay_journal {
                    let rec_payload = crate::tools::dispatch::redact_replay_payload_for_journal(
                        replay_payload,
                        taint_to_latch | combined_out_taint,
                        self.config.record_tainted_outputs,
                        self.config.secret_redactor.as_ref(),
                    );
                    let mut jg = journal.lock().unwrap();
                    let (ev_seq, at_tick) = jg.alloc_seq();
                    jg.push(ReplayEvent::PromiseSettle {
                        seq: ev_seq,
                        at_tick,
                        call_seq: tracked.req.call_seq,
                        fulfilled: true,
                        payload: rec_payload,
                        error: None,
                        cap_denied_reason: None,
                        taint_bits: taint_to_latch,
                    });
                }
                if let Err(e) = self.vm.resolve_host_promise(&tracked.host_promise, js_val) {
                    self.vm
                        .unpin_host_root(tracked.host_promise.into_host_root());
                    return Err(TurnRunErr::Vm(e));
                }
            }
            Err(AsyncCallError {
                message,
                cap_denied_reason,
            }) => {
                self.reject_and_finalize_async(
                    tracked,
                    combined_out_taint,
                    message,
                    cap_denied_reason,
                    replay_journal,
                );
            }
        }
        Ok(())
    }

    pub(super) fn reject_and_finalize_async(
        &mut self,
        tracked: TrackedAsyncCall,
        taint_to_latch: u64,
        message: String,
        cap_denied_reason: Option<String>,
        replay_journal: &Option<Arc<Mutex<ReplayJournal>>>,
    ) {
        self.finalize_async_unlocked(
            tracked.req.call_id,
            tracked.req.call_seq,
            false,
            Some(message.clone()),
            taint_to_latch,
            EffectReceiptStatus::Failed {
                error: message.clone(),
                cap_denied_reason: cap_denied_reason.clone(),
            },
        );
        if let Some(journal) = replay_journal {
            let rec_err = if (taint_to_latch | tracked.meta_taints) != 0
                && !self.config.record_tainted_outputs
            {
                crate::sandbox::REDACTED_TAINTED_MARKER.to_owned()
            } else if let Some(ref red) = self.config.secret_redactor {
                red.redact(&message)
            } else {
                message.clone()
            };
            let mut jg = journal.lock().unwrap();
            let (ev_seq, at_tick) = jg.alloc_seq();
            jg.push(ReplayEvent::PromiseSettle {
                seq: ev_seq,
                at_tick,
                call_seq: tracked.req.call_seq,
                fulfilled: false,
                payload: ReplayPayload::Value(ReplayValue::Undefined),
                error: Some(rec_err),
                cap_denied_reason: cap_denied_reason.clone(),
                taint_bits: taint_to_latch,
            });
        }
        let js_err = if let Some(ref reason) = cap_denied_reason {
            self.vm
                .make_cap_denied_error(reason, &tracked.req.tool_name, &message)
        } else {
            let proto = self.vm.roots.intrinsics.error_proto;
            self.vm.make_error_with_proto(proto, "Error", &message)
        };
        if self
            .vm
            .reject_host_promise(&tracked.host_promise, js_err)
            .is_err()
        {
            self.vm
                .unpin_host_root(tracked.host_promise.into_host_root());
        }
    }

    pub(super) fn finalize_async_unlocked(
        &self,
        call_id: u64,
        call_seq: u64,
        ok: bool,
        error: Option<String>,
        taint_bits: u64,
        status: EffectReceiptStatus,
    ) {
        let sink = {
            let mut st = self.tool_state.lock().unwrap();
            st.taint_mask |= taint_bits;
            st.finalize_async_call_record_no_sink(
                call_id,
                call_seq,
                ok,
                error,
                taint_bits,
                status.clone(),
            )
        };
        if let Some(sink) = sink {
            sink.record_outcome(call_seq, &status);
        }
    }
}

enum MaterializeErr {
    Reject(String),
    FatalVm(VmError),
}

pub(super) fn store_result_register(vm: &mut Vm, val: Value) -> bool {
    let Some(scope_val) = get_session_scope_object(vm) else {
        return false;
    };
    let r_val = vm.push_root(val);
    let r_scope = vm.push_root(scope_val);
    let Ok(cell) = new_plain_object(vm, 2) else {
        vm.pop_roots(r_val);
        return false;
    };
    let r_cell = vm.push_root(cell);
    let live_v = vm.root_at(r_val);
    let live_c = vm.root_at(r_cell);
    let ok = set_plain_prop(vm, live_c, "v", live_v).is_ok()
        && set_plain_prop(vm, vm.root_at(r_cell), "c", Value::from_bool(false)).is_ok()
        && set_plain_prop(vm, vm.root_at(r_scope), "$_", vm.root_at(r_cell)).is_ok();
    vm.pop_roots(r_val);
    ok
}

pub(super) fn extract_scope_cell_inert(vm: &Vm, cell_val: Value) -> (Value, bool) {
    let Some(ptr) = cell_val.as_ptr().filter(|_| cell_val.is_object()) else {
        return (cell_val, false);
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return (cell_val, false);
    }
    let sh = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
    let mut inner = Value::UNDEFINED;
    let mut is_const = false;
    let mut saw_v = false;
    for (atom, desc) in vm.shapes.own_keys_in_order(sh) {
        if (desc.attrs & PROP_ACCESSOR) != 0 || (atom as usize) >= vm.roots.atoms.cells.len() {
            continue;
        }
        match vm.roots.atoms.get_str(atom) {
            "v" => {
                inner = read_own_slot(vm, ptr, desc.slot);
                saw_v = true;
            }
            "c" => {
                is_const = read_own_slot(vm, ptr, desc.slot).as_bool().unwrap_or(false);
            }
            _ => {}
        }
    }
    if saw_v { (inner, is_const) } else { (cell_val, false) }
}
