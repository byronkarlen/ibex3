//! Tool invocation dispatch callback, sync/async admission, taint propagation, and replay materialization.

use super::*;

impl ToolRegistry {
    pub(crate) fn make_callback(
        tool: &RegisteredTool,
        state: Arc<Mutex<ToolRuntimeState>>,
    ) -> CapCallback {
        let meta = tool.meta.clone();
        let dispatch = tool.dispatch.clone();
        Box::new(move |vm: &mut Vm, _slot: CapSlot, args: &[Value]| {
            // 1. Consistent runtime arity > 1 rejection (matches 0016.003 pre-flight!).
            if args.len() > 1 {
                return Err(vm.make_type_error(&format!(
                    "tools.{}: expected at most 1 argument object, got {}",
                    meta.name,
                    args.len()
                )));
            }
            let raw_arg = args.first().copied().unwrap_or(Value::UNDEFINED);

            // 2. Unforgeable out-of-band artifact extraction BEFORE JSON conversion!
            let (brand, store_arc) = {
                let st = state.lock().unwrap();
                (st.artifact_brand, st.artifact_store.clone())
            };
            let (json_arg, raw_artifact_handles) = if raw_arg.is_undefined() {
                let empty = if meta.input_schema.get("type").and_then(JsonValue::as_str)
                    == Some("object")
                {
                    JsonValue::Object(Default::default())
                } else {
                    JsonValue::Null
                };
                (empty, Vec::new())
            } else {
                js_to_json_with_artifacts(vm, raw_arg, brand, Some(ARTIFACT_HANDLE_TAG)).map_err(
                    |e| {
                        vm.make_type_error(&format!(
                            "tools.{}: invalid argument: {e}",
                            meta.name
                        ))
                    },
                )?
            };

            // Resolve authentic artifact records & compute input artifact taint + digests.
            let mut resolved_artifacts: Vec<(String, ArtifactHandleRecord)> = Vec::new();
            let mut artifact_paths: HashSet<String> = HashSet::new();
            let mut artifact_digests: Vec<(String, String)> = Vec::new();
            let mut input_artifact_taint: u64 = 0;
            if !raw_artifact_handles.is_empty() {
                let Some(ref store) = store_arc else {
                    return Err(vm.make_type_error("artifact store not initialized"));
                };
                let store_guard = store.lock().unwrap();
                for (path, hid) in raw_artifact_handles {
                    let Some(rec) = store_guard.get(hid).cloned() else {
                        return Err(vm.make_type_error(&format!(
                            "tools.{}: stale or closed ArtifactRef at {path}",
                            meta.name
                        )));
                    };
                    input_artifact_taint |= rec.taint_mask;
                    artifact_digests.push((path.clone(), rec.internal_sha256.clone()));
                    artifact_paths.insert(path.clone());
                    resolved_artifacts.push((path, rec));
                }
            }

            if let Err(msg) = validate_json_schema_with_artifacts(
                &meta.input_schema,
                &json_arg,
                &artifact_paths,
                false,
            ) {
                return Err(vm.make_type_error(&format!(
                    "tools.{}: argument schema violation: {msg}",
                    meta.name
                )));
            }

            let requested_args_sha256 = canonical_args_sha256(&json_arg, &artifact_digests);

            // Charge deterministic fuel unit BEFORE mutating TaskBudget, sequence counters,
            // resume cursor, approval resolver, or effect ledger (`LLP 0016.002`).
            if vm.charge_runtime_fuel(1).is_err() {
                return Err(Value::UNDEFINED);
            }

            // 3. Policy, grant attenuation, taint, effect mode, budget, and resume check!
            let call_id = alloc_global_call_id();
            enum AdmissionAction {
                ProceedSync {
                    seq: u64,
                    effective_args: JsonValue,
                    effective_artifacts: Vec<(String, ArtifactHandleRecord)>,
                    effective_input_taint: u64,
                    replay_journal: Option<Arc<Mutex<ReplayJournal>>>,
                },
                EnqueueAsync {
                    seq: u64,
                    approx_bytes: usize,
                    idempotency_key: String,
                    run_generation: u64,
                    requires_approval: bool,
                    replay_journal: Option<Arc<Mutex<ReplayJournal>>>,
                },
                ReturnStaged(JsonValue),
                ReturnResumed(ReplayPayload),
                ReturnResumedFailed {
                    error: String,
                    cap_denied_reason: Option<String>,
                },
            }

            let mut pending_sync_intent: Option<(Arc<dyn EffectSink>, EffectLedgerEntry)> = None;
            let action = {
                let mut st = state.lock().unwrap();

                // 3a. Per-turn manifest / Only attenuation -> genuine FLAG_CAP_DENIED!
                if let Some(ref allowed) = st.allowed_tools
                    && !allowed.contains(&meta.name)
                {
                    let msg = format!(
                        "tools.{} denied by turn capability grant/manifest attenuation",
                        meta.name
                    );
                    return Err(vm.make_cap_denied_error("manifest_denied", &meta.name, &msg));
                }

                // 3b. Taint policy against BOTH session taint AND input-artifact taint!
                let combined_taint = st.taint_mask | input_artifact_taint;
                if meta.forbids_taint != 0 && (combined_taint & meta.forbids_taint) != 0 {
                    let blocked = combined_taint & meta.forbids_taint;
                    let msg = format!(
                        "tools.{} blocked by taint policy (active=0x{:x}, forbidden=0x{:x})",
                        meta.name, blocked, meta.forbids_taint
                    );
                    return Err(vm.make_cap_denied_error("taint_denied", &meta.name, &msg));
                }

                // 3c. Rollback / dry-run effect policy!
                match st.effect_mode {
                    EffectMode::Forbid if meta.effect == EffectClass::Effect => {
                        let msg = format!(
                            "tools.{} has effect='effect' and cannot run inside eval_with_heap_rollback",
                            meta.name
                        );
                        return Err(vm.make_cap_denied_error(
                            "rollback_forbids_effect",
                            &meta.name,
                            &msg,
                        ));
                    }
                    EffectMode::StageDryRun
                        if matches!(meta.effect, EffectClass::Effect | EffectClass::Idempotent) =>
                    {
                        if let Err(msg) = st
                            .task_budget
                            .try_consume_tool_call(&meta.name, meta.max_calls_per_task)
                        {
                            return Err(vm.make_cap_denied_error(
                                "budget_exceeded",
                                &meta.name,
                                &msg,
                            ));
                        }
                        let seq = st.next_seq;
                        st.next_seq += 1;
                        st.taint_mask |= meta.taints;
                        st.staged_effects.push(StagedEffect {
                            seq,
                            tool: meta.name.clone(),
                            args: json_arg.clone(),
                        });
                        st.call_records.push(ToolCallRecord {
                            seq,
                            call_id,
                            tool: meta.name.clone(),
                            args: json_arg.clone(),
                            ok: true,
                            staged: true,
                            effect: meta.effect,
                            error: None,
                            taint_bits: meta.taints,
                        });
                        AdmissionAction::ReturnStaged(JsonValue::object([
                            ("staged", JsonValue::Bool(true)),
                            ("tool", JsonValue::String(meta.name.clone())),
                            ("args", json_arg.clone()),
                        ]))
                    }
                    _ => {
                        // 3d. Check EffectLedger prefix resume (if active)!
                        enum ResumeMatch {
                            None,
                            Committed(ReplayPayload, u64),
                            Failed {
                                error: String,
                                cap_denied_reason: Option<String>,
                            },
                            ReuseIdemKey(String),
                        }
                        let mut resume_match = ResumeMatch::None;
                        if let Some(ref mut resume) = st.resume_state
                            && !resume.diverged_to_live
                        {
                            let should_match = matches!(
                                meta.effect,
                                EffectClass::Effect | EffectClass::Idempotent
                            ) || resume.options.replay_reads;
                            if should_match {
                                // Advance past any skipped Read/Pure entries when !replay_reads.
                                while !resume.options.replay_reads
                                    && resume.cursor < resume.options.ledger.entries.len()
                                    && !matches!(
                                        resume.options.ledger.entries[resume.cursor].effect_class,
                                        EffectClass::Effect | EffectClass::Idempotent
                                    )
                                {
                                    resume.cursor += 1;
                                }
                                if let Some(entry) =
                                    resume.options.ledger.entries.get(resume.cursor).cloned()
                                {
                                    if entry.tool == meta.name
                                        && entry.requested_args_sha256 == requested_args_sha256
                                    {
                                        match entry.status {
                                            EffectReceiptStatus::Committed {
                                                payload,
                                                taint_bits,
                                            } => {
                                                resume.cursor += 1;
                                                resume_match =
                                                    ResumeMatch::Committed(payload, taint_bits);
                                            }
                                            EffectReceiptStatus::Failed {
                                                error,
                                                cap_denied_reason,
                                            } => {
                                                resume.cursor += 1;
                                                resume_match = ResumeMatch::Failed {
                                                    error,
                                                    cap_denied_reason,
                                                };
                                            }
                                            EffectReceiptStatus::Pending
                                            | EffectReceiptStatus::Indeterminate => {
                                                // Reuse original idempotency key so deduplicating
                                                // hosts never double-execute an in-doubt effect!
                                                resume.cursor += 1;
                                                resume.diverged_to_live = true;
                                                resume_match =
                                                    ResumeMatch::ReuseIdemKey(entry.idempotency_key);
                                            }
                                            EffectReceiptStatus::NotDispatched => {
                                                resume.cursor += 1;
                                                resume.diverged_to_live = true;
                                                st.turn_epoch = st.turn_epoch.saturating_add(1);
                                            }
                                        }
                                    } else {
                                        // Diverged! Check for orphaned committed Effects in remaining suffix!
                                        let orphans: Vec<String> = resume.options.ledger.entries
                                            [resume.cursor..]
                                            .iter()
                                            .filter(|e| {
                                                e.effect_class == EffectClass::Effect
                                                    && matches!(
                                                        e.status,
                                                        EffectReceiptStatus::Committed { .. }
                                                    )
                                            })
                                            .map(|e| {
                                                format!("{}#{}", e.tool, e.call_seq)
                                            })
                                            .collect();
                                        if !orphans.is_empty()
                                            && resume.options.divergence_policy
                                                == DivergencePolicy::FailOnOrphanedCommitted
                                        {
                                            let div_seq = entry.call_seq;
                                            resume.orphaned_error = Some((div_seq, orphans.clone()));
                                            let msg = format!(
                                                "resume diverged at call #{div_seq} with orphaned committed effects: [{}]",
                                                orphans.join(", ")
                                            );
                                            return Err(vm.make_cap_denied_error(
                                                "orphaned_committed_effects",
                                                &meta.name,
                                                &msg,
                                            ));
                                        }
                                        resume.diverged_to_live = true;
                                        // Fresh post-divergence turn_epoch prevents key collisions!
                                        st.turn_epoch = st.turn_epoch.saturating_add(1);
                                    }
                                } else {
                                    // Reached clean frontier: switch live under bumped turn_epoch!
                                    resume.diverged_to_live = true;
                                    st.turn_epoch = st.turn_epoch.saturating_add(1);
                                }
                            }
                        }

                        match resume_match {
                            ResumeMatch::Committed(payload, taint_bits) => {
                                let seq = st.next_seq;
                                st.next_seq += 1;
                                // Blind artifact returns must NOT latch session taint until read!
                                let latch = if matches!(payload, ReplayPayload::Artifact { .. }) {
                                    0
                                } else {
                                    taint_bits | meta.taints
                                };
                                st.taint_mask |= latch;
                                st.call_records.push(ToolCallRecord {
                                    seq,
                                    call_id,
                                    tool: meta.name.clone(),
                                    args: json_arg.clone(),
                                    ok: true,
                                    staged: false,
                                    effect: meta.effect,
                                    error: None,
                                    taint_bits: latch,
                                });
                                AdmissionAction::ReturnResumed(payload)
                            }
                            ResumeMatch::Failed {
                                error,
                                cap_denied_reason,
                            } => {
                                let seq = st.next_seq;
                                st.next_seq += 1;
                                st.call_records.push(ToolCallRecord {
                                    seq,
                                    call_id,
                                    tool: meta.name.clone(),
                                    args: json_arg.clone(),
                                    ok: false,
                                    staged: false,
                                    effect: meta.effect,
                                    error: Some(error.clone()),
                                    taint_bits: 0,
                                });
                                AdmissionAction::ReturnResumedFailed {
                                    error,
                                    cap_denied_reason,
                                }
                            }
                            ResumeMatch::None | ResumeMatch::ReuseIdemKey(_) => {
                                let reused_key = match resume_match {
                                    ResumeMatch::ReuseIdemKey(k) => Some(k),
                                    _ => None,
                                };
                                // 3e. Task-wide call quota check.
                                if let Err(msg) = st
                                    .task_budget
                                    .try_consume_tool_call(&meta.name, meta.max_calls_per_task)
                                {
                                    return Err(vm.make_cap_denied_error(
                                        "budget_exceeded",
                                        &meta.name,
                                        &msg,
                                    ));
                                }
                                let seq = st.next_seq;
                                st.next_seq += 1;
                                let idem_key = reused_key.unwrap_or_else(|| {
                                    compute_idempotency_key(
                                        &st.session_id,
                                        &st.branch_id,
                                        st.turn_epoch,
                                        seq,
                                        &meta.name,
                                        &requested_args_sha256,
                                    )
                                });
                                let run_gen = st.run_generation;
                                let replay_journal = st.replay_journal.clone();
                                let gate_opt = st.approval_gate.clone();
                                let resolver_opt = st.approval_resolver.clone();

                                // Evaluate ApprovalGate WITHOUT holding `state` lock!
                                let approval_req = ApprovalRequest {
                                    approval_id: call_id,
                                    call_id,
                                    call_seq: seq,
                                    run_generation: run_gen,
                                    tool: meta.name.clone(),
                                    effect_class: meta.effect,
                                    args: json_arg.clone(),
                                    requested_args_sha256: requested_args_sha256.clone(),
                                    artifact_paths: artifact_paths.iter().cloned().collect(),
                                    taint_mask: combined_taint,
                                };
                                drop(st);
                                let rule = gate_opt
                                    .as_ref()
                                    .map(|g| g.evaluate(&approval_req))
                                    .unwrap_or(ApprovalRule::Allow);

                                match rule {
                                    ApprovalRule::Deny(reason) => {
                                        return Err(vm.make_cap_denied_error(
                                            "approval_denied",
                                            &meta.name,
                                            &reason,
                                        ));
                                    }
                                    ApprovalRule::RequireApproval
                                        if !matches!(dispatch, ToolDispatchKind::AsyncHost) =>
                                    {
                                        // Synchronous tool: resolve via ApprovalResolver while
                                        // suspending turn wall-clock deadline!
                                        let Some(resolver) = resolver_opt else {
                                            return Err(vm.make_cap_denied_error(
                                                "approval_requires_async",
                                                &meta.name,
                                                "sync tool requires an ApprovalResolver or is_async=true",
                                            ));
                                        };
                                        let wait_start = std::time::Instant::now();
                                        let decision = resolver.resolve(&approval_req);
                                        if let Some(dl) = vm.deadline() {
                                            vm.set_deadline(Some(dl + wait_start.elapsed()));
                                        }
                                        match decision {
                                            ApprovalDecision::Deny(reason) => {
                                                return Err(vm.make_cap_denied_error(
                                                    "approval_denied",
                                                    &meta.name,
                                                    &reason,
                                                ));
                                            }
                                            ApprovalDecision::Approve => {
                                                let mut st2 = state.lock().unwrap();
                                                pending_sync_intent = record_sync_intent_locked(
                                                    &mut st2,
                                                    seq,
                                                    &idem_key,
                                                    &meta,
                                                    &requested_args_sha256,
                                                    &requested_args_sha256,
                                                );
                                                AdmissionAction::ProceedSync {
                                                    seq,
                                                    effective_args: json_arg.clone(),
                                                    effective_artifacts: resolved_artifacts.clone(),
                                                    effective_input_taint: input_artifact_taint,
                                                    replay_journal,
                                                }
                                            }
                                            ApprovalDecision::ApproveWithArgs(new_args) => {
                                                let rec = reconcile_artifacts_for_args(
                                                    &new_args,
                                                    &resolved_artifacts,
                                                );
                                                if let Err(msg) = validate_json_schema_with_artifacts(
                                                    &meta.input_schema,
                                                    &new_args,
                                                    &rec.paths,
                                                    false,
                                                ) {
                                                    return Err(vm.make_type_error(&format!(
                                                        "tools.{}: approval override args invalid: {msg}",
                                                        meta.name
                                                    )));
                                                }
                                                let eff_sha =
                                                    canonical_args_sha256(&new_args, &rec.digests);
                                                if let Some(ref j) = replay_journal {
                                                    let mut jg = j.lock().unwrap();
                                                    let (ev_seq, at_tick) = jg.alloc_seq();
                                                    jg.push(ReplayEvent::ApprovalDecision {
                                                        seq: ev_seq,
                                                        at_tick,
                                                        call_seq: seq,
                                                        approved: true,
                                                        requested_args_sha256: requested_args_sha256
                                                            .clone(),
                                                        effective_args_sha256: eff_sha.clone(),
                                                        reason: None,
                                                    });
                                                }
                                                let mut st2 = state.lock().unwrap();
                                                pending_sync_intent = record_sync_intent_locked(
                                                    &mut st2,
                                                    seq,
                                                    &idem_key,
                                                    &meta,
                                                    &requested_args_sha256,
                                                    &eff_sha,
                                                );
                                                AdmissionAction::ProceedSync {
                                                    seq,
                                                    effective_args: new_args,
                                                    effective_artifacts: rec.artifacts,
                                                    effective_input_taint: rec.taint_mask,
                                                    replay_journal,
                                                }
                                            }
                                        }
                                    }
                                    ApprovalRule::RequireApproval => {
                                        let mut st2 = state.lock().unwrap();
                                        if st2.queued_async_calls.len() >= st2.max_queued_calls {
                                            return Err(vm.make_cap_denied_error(
                                                "queue_full",
                                                &meta.name,
                                                "async tool call queue capacity exceeded",
                                            ));
                                        }
                                        let approx_bytes = json_arg.to_json_string().len();
                                        if st2.queued_async_bytes.saturating_add(approx_bytes)
                                            > st2.max_queued_bytes
                                        {
                                            return Err(vm.make_cap_denied_error(
                                                "queue_bytes_exceeded",
                                                &meta.name,
                                                "async tool call queue byte budget exceeded",
                                            ));
                                        }
                                        st2.queued_async_bytes += approx_bytes;
                                        AdmissionAction::EnqueueAsync {
                                            seq,
                                            approx_bytes,
                                            idempotency_key: idem_key,
                                            run_generation: run_gen,
                                            requires_approval: true,
                                            replay_journal,
                                        }
                                    }
                                    ApprovalRule::Allow => {
                                        let mut st2 = state.lock().unwrap();
                                        if matches!(dispatch, ToolDispatchKind::AsyncHost) {
                                            if st2.queued_async_calls.len() >= st2.max_queued_calls
                                            {
                                                return Err(vm.make_cap_denied_error(
                                                    "queue_full",
                                                    &meta.name,
                                                    "async tool call queue capacity exceeded",
                                                ));
                                            }
                                            let approx_bytes = json_arg.to_json_string().len();
                                            if st2.queued_async_bytes.saturating_add(approx_bytes)
                                                > st2.max_queued_bytes
                                            {
                                                return Err(vm.make_cap_denied_error(
                                                    "queue_bytes_exceeded",
                                                    &meta.name,
                                                    "async tool call queue byte budget exceeded",
                                                ));
                                            }
                                            st2.queued_async_bytes += approx_bytes;
                                            AdmissionAction::EnqueueAsync {
                                                seq,
                                                approx_bytes,
                                                idempotency_key: idem_key,
                                                run_generation: run_gen,
                                                requires_approval: false,
                                                replay_journal,
                                            }
                                        } else {
                                            pending_sync_intent = record_sync_intent_locked(
                                                &mut st2,
                                                seq,
                                                &idem_key,
                                                &meta,
                                                &requested_args_sha256,
                                                &requested_args_sha256,
                                            );
                                            AdmissionAction::ProceedSync {
                                                seq,
                                                effective_args: json_arg.clone(),
                                                effective_artifacts: resolved_artifacts.clone(),
                                                effective_input_taint: input_artifact_taint,
                                                replay_journal,
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            };

            if let Some((sink, entry)) = pending_sync_intent {
                sink.record_intent(&entry);
            }

            match action {
                AdmissionAction::ReturnStaged(staged_val) => {
                    let js_staged =
                        json_to_js(vm, &staged_val).map_err(|e| vm.make_type_error(&e))?;
                    if meta.is_async {
                        wrap_resolved_promise(vm, js_staged)
                    } else {
                        Ok(js_staged)
                    }
                }
                AdmissionAction::ReturnResumed(payload) => {
                    let js_val = materialize_replay_payload(
                        vm,
                        &payload,
                        brand,
                        store_arc.as_ref(),
                        None,
                    )
                    .map_err(|e| vm.make_type_error(&e))?;
                    if meta.is_async {
                        wrap_resolved_promise(vm, js_val)
                    } else {
                        Ok(js_val)
                    }
                }
                AdmissionAction::ReturnResumedFailed {
                    error,
                    cap_denied_reason,
                } => {
                    let js_err = if let Some(ref reason) = cap_denied_reason {
                        vm.make_cap_denied_error(reason, &meta.name, &error)
                    } else {
                        let proto = vm.roots.intrinsics.error_proto;
                        vm.make_error_with_proto(proto, "Error", &error)
                    };
                    Err(js_err)
                }
                AdmissionAction::EnqueueAsync {
                    seq,
                    approx_bytes,
                    idempotency_key,
                    run_generation,
                    requires_approval,
                    replay_journal,
                } => {
                    let (js_promise, host_promise) = match vm.create_host_promise(call_id as u32) {
                        Ok(pair) => pair,
                        Err(_) => {
                            let mut st = state.lock().unwrap();
                            st.queued_async_bytes =
                                st.queued_async_bytes.saturating_sub(approx_bytes);
                            return Err(Value::UNDEFINED);
                        }
                    };
                    if let Some(ref journal) = replay_journal {
                        let mut jg = journal.lock().unwrap();
                        let (ev_seq, at_tick) = jg.alloc_seq();
                        jg.push(ReplayEvent::CapInvoke {
                            seq: ev_seq,
                            at_tick,
                            call_seq: seq,
                            tool: meta.name.clone(),
                            requested_args_sha256: requested_args_sha256.clone(),
                            effect_class: meta.effect,
                            is_async: true,
                        });
                    }
                    let req = AsyncCallRequest {
                        call_id,
                        call_seq: seq,
                        idempotency_key: idempotency_key.clone(),
                        run_generation,
                        tool_name: meta.name.clone(),
                        effect_class: meta.effect,
                        args: json_arg.clone(),
                        requested_args_sha256: requested_args_sha256.clone(),
                        effective_args_sha256: requested_args_sha256,
                        artifacts: resolved_artifacts,
                        input_artifact_taint,
                        cancel_token: CancelToken::new(),
                    };
                    let mut st = state.lock().unwrap();
                    st.call_records.push(ToolCallRecord {
                        seq,
                        call_id,
                        tool: meta.name.clone(),
                        args: json_arg,
                        ok: false, // finalized accurately upon settlement!
                        staged: false,
                        effect: meta.effect,
                        error: None,
                        taint_bits: 0,
                    });
                    st.queued_async_calls.push_back(TrackedAsyncCall {
                        req,
                        host_promise,
                        requires_approval,
                        output_schema: meta.output_schema.clone(),
                        meta_taints: meta.taints,
                        allows_declassify: meta.allows_declassify,
                    });
                    Ok(js_promise)
                }
                AdmissionAction::ProceedSync {
                    seq,
                    effective_args,
                    effective_artifacts,
                    effective_input_taint,
                    replay_journal,
                } => {
                    if let Some(ref journal) = replay_journal {
                        let mut jg = journal.lock().unwrap();
                        let (ev_seq, at_tick) = jg.alloc_seq();
                        jg.push(ReplayEvent::CapInvoke {
                            seq: ev_seq,
                            at_tick,
                            call_seq: seq,
                            tool: meta.name.clone(),
                            requested_args_sha256: requested_args_sha256.clone(),
                            effect_class: meta.effect,
                            is_async: meta.is_async,
                        });
                    }
                    let prev_taint = {
                        let mut st = state.lock().unwrap();
                        let prev = st.taint_mask;
                        // Pre-latch `meta.taints` BEFORE invoking the handler so re-entrant JS
                        // callbacks inside a tool handler can never observe an untainted mask!
                        st.taint_mask |= meta.taints;
                        prev
                    };
                    let res = match &dispatch {
                        ToolDispatchKind::Sync(h) => (h)(vm, effective_args.clone()),
                        ToolDispatchKind::WithArtifacts(h) => (h)(
                            vm,
                            ToolCallInput {
                                args: effective_args.clone(),
                                artifacts: effective_artifacts,
                            },
                        ),
                        ToolDispatchKind::AsyncHost => unreachable!(),
                    };
                    let propagated_taint = if meta.allows_declassify {
                        meta.taints
                    } else {
                        meta.taints | effective_input_taint
                    };
                    // Preserve taint-on-read for opaque `ArtifactRef` returns (when no re-entrant
                    // code latched additional taint during the handler).
                    if matches!(res, Ok(ToolOutcome::Artifact(_))) {
                        let mut st = state.lock().unwrap();
                        if st.taint_mask == (prev_taint | meta.taints) {
                            st.taint_mask = prev_taint;
                        }
                    }
                    match res {
                        Ok(ToolOutcome::Sync(out_json)) => {
                            let validate_out = state.lock().unwrap().validate_outputs;
                            if validate_out
                                && let Some(ref os) = meta.output_schema
                                && let Err(msg) = validate_json_schema_with_artifacts(
                                    os,
                                    &out_json,
                                    &HashSet::new(),
                                    true,
                                )
                            {
                                let err_msg =
                                    format!("tools.{}: output schema violation: {msg}", meta.name);
                                record_sync_failure(
                                    &state,
                                    &replay_journal,
                                    seq,
                                    call_id,
                                    &meta,
                                    effective_args,
                                    propagated_taint,
                                    &err_msg,
                                    None,
                                );
                                return Err(vm.make_type_error(&err_msg));
                            }
                            let payload = ReplayPayload::from_json(&out_json);
                            record_sync_success(
                                &state,
                                &replay_journal,
                                seq,
                                call_id,
                                &meta,
                                effective_args,
                                propagated_taint,
                                payload,
                            );
                            let js_val =
                                json_to_js(vm, &out_json).map_err(|e| vm.make_type_error(&e))?;
                            if meta.is_async {
                                wrap_resolved_promise(vm, js_val)
                            } else {
                                Ok(js_val)
                            }
                        }
                        Ok(ToolOutcome::Bytes(bytes)) => {
                            let payload = ReplayPayload::Bytes(bytes.clone());
                            record_sync_success(
                                &state,
                                &replay_journal,
                                seq,
                                call_id,
                                &meta,
                                effective_args,
                                propagated_taint,
                                payload,
                            );
                            let js_val = alloc_vm_u8_array(vm, bytes)?;
                            if meta.is_async {
                                wrap_resolved_promise(vm, js_val)
                            } else {
                                Ok(js_val)
                            }
                        }
                        Ok(ToolOutcome::Artifact(handle_id)) => {
                            // Returning an opaque ArtifactRef does NOT latch taint onto the
                            // session, but DOES propagate tool + input taint onto the handle!
                            let Some(b) = brand else {
                                return Err(vm.make_type_error("artifact brand not initialized"));
                            };
                            let Some(ref store) = store_arc else {
                                return Err(vm.make_type_error("artifact store not initialized"));
                            };
                            let mut art_rec = store
                                .lock()
                                .unwrap()
                                .get(handle_id)
                                .cloned()
                                .ok_or_else(|| {
                                    vm.make_type_error("tool returned invalid ArtifactRef")
                                })?;
                            let final_hid = if (propagated_taint & !art_rec.taint_mask) != 0 {
                                art_rec.taint_mask |= propagated_taint;
                                store
                                    .lock()
                                    .unwrap()
                                    .put(art_rec.clone())
                                    .map_err(|e| vm.make_range_error(&e))?
                            } else {
                                handle_id
                            };
                            let payload = ReplayPayload::Artifact {
                                sha256: art_rec.internal_sha256.clone(),
                                byte_len: art_rec.bytes.len(),
                                media_type: art_rec.media_type.clone(),
                                label: art_rec.label.clone(),
                                taint_mask: art_rec.taint_mask,
                                guest_readable: art_rec.guest_readable,
                            };
                            if let Some(ref journal) = replay_journal {
                                let record_tainted = state.lock().unwrap().record_tainted_outputs;
                                if record_tainted
                                    || (art_rec.guest_readable && art_rec.taint_mask == 0)
                                {
                                    journal.lock().unwrap().store_artifact_bytes(
                                        &art_rec.internal_sha256,
                                        &art_rec.bytes,
                                    );
                                }
                            }
                            record_sync_success(
                                &state,
                                &replay_journal,
                                seq,
                                call_id,
                                &meta,
                                effective_args,
                                0, // taint-on-read!
                                payload,
                            );
                            let js_val = mint_artifact_ref_js(vm, b, final_hid)
                                .map_err(|_| vm.make_range_error("Out of memory"))?;
                            if meta.is_async {
                                wrap_resolved_promise(vm, js_val)
                            } else {
                                Ok(js_val)
                            }
                        }
                        Ok(ToolOutcome::Slab { slab, schema }) => {
                            let reg = {
                                let st = state.lock().unwrap();
                                if let Some(cached) = st.slab_shape_cache.get(&schema.schema_id) {
                                    cached.clone()
                                } else {
                                    drop(st);
                                    let fresh = schema
                                        .register_in_vm(vm)
                                        .map_err(|e| vm.make_type_error(&format!("slab schema: {e}")))?;
                                    state
                                        .lock()
                                        .unwrap()
                                        .slab_shape_cache
                                        .insert(schema.schema_id, fresh.clone());
                                    fresh
                                }
                            };
                            let row_count = slab.row_count();
                            let js_val = slab
                                .materialize_range_to_js(vm, &reg, 0..row_count)
                                .map_err(|e| vm.make_range_error(&format!("slab materialize: {e}")))?;
                            let rv = ReplayValue::from_js(vm, js_val)
                                .unwrap_or(ReplayValue::Undefined);
                            record_sync_success(
                                &state,
                                &replay_journal,
                                seq,
                                call_id,
                                &meta,
                                effective_args,
                                propagated_taint,
                                ReplayPayload::Value(rv),
                            );
                            if meta.is_async {
                                wrap_resolved_promise(vm, js_val)
                            } else {
                                Ok(js_val)
                            }
                        }
                        Ok(ToolOutcome::RawJs(raw_val)) => {
                            let is_art = brand.is_some_and(|b| {
                                ibex_seam::handle::read_opaque_handle_js(
                                    vm,
                                    b,
                                    raw_val,
                                    Some(ARTIFACT_HANDLE_TAG),
                                )
                                .is_ok()
                            });
                            let latch = if is_art { 0 } else { propagated_taint };
                            let rv = ReplayValue::from_js(vm, raw_val)
                                .unwrap_or(ReplayValue::Undefined);
                            record_sync_success(
                                &state,
                                &replay_journal,
                                seq,
                                call_id,
                                &meta,
                                effective_args,
                                latch,
                                ReplayPayload::Value(rv),
                            );
                            Ok(raw_val)
                        }
                        Ok(ToolOutcome::Async(js_promise)) => {
                            record_sync_success(
                                &state,
                                &replay_journal,
                                seq,
                                call_id,
                                &meta,
                                effective_args,
                                propagated_taint,
                                ReplayPayload::Value(ReplayValue::Undefined),
                            );
                            Ok(js_promise)
                        }
                        Err(err) => {
                            let (err_msg, cap_reason, js_err) = match err {
                                ToolError::InvalidArgs(m) => {
                                    let full = format!("tools.{}: {m}", meta.name);
                                    (full.clone(), None, vm.make_type_error(&full))
                                }
                                ToolError::Denied { reason, message } => (
                                    message.clone(),
                                    Some(reason.clone()),
                                    vm.make_cap_denied_error(&reason, &meta.name, &message),
                                ),
                                ToolError::Failed(m) => {
                                    let full = format!("tools.{}: {m}", meta.name);
                                    let proto = vm.roots.intrinsics.error_proto;
                                    (
                                        full.clone(),
                                        None,
                                        vm.make_error_with_proto(proto, "Error", &full),
                                    )
                                }
                            };
                            record_sync_failure(
                                &state,
                                &replay_journal,
                                seq,
                                call_id,
                                &meta,
                                effective_args,
                                propagated_taint,
                                &err_msg,
                                cap_reason,
                            );
                            Err(js_err)
                        }
                    }
                }
            }
        })
    }

}

pub(crate) struct ReconciledArtifacts {
    pub artifacts: Vec<(String, ArtifactHandleRecord)>,
    pub paths: HashSet<String>,
    pub digests: Vec<(String, String)>,
    pub taint_mask: u64,
}

/// Reconcile authenticated artifact sidecar attachments against approval-overridden `new_args`,
/// keeping ONLY attachments whose RFC 6901 JSON Pointer path still points to an `$artifact`
/// marker object in `new_args`!
pub(crate) fn reconcile_artifacts_for_args(
    new_args: &JsonValue,
    resolved: &[(String, ArtifactHandleRecord)],
) -> ReconciledArtifacts {
    let mut artifacts = Vec::new();
    let mut paths = HashSet::new();
    let mut digests = Vec::new();
    let mut taint_mask = 0u64;
    for (path, rec) in resolved {
        if json_pointer_is_artifact_marker(new_args, path) {
            taint_mask |= rec.taint_mask;
            paths.insert(path.clone());
            digests.push((path.clone(), rec.internal_sha256.clone()));
            artifacts.push((path.clone(), rec.clone()));
        }
    }
    ReconciledArtifacts {
        artifacts,
        paths,
        digests,
        taint_mask,
    }
}

fn json_pointer_is_artifact_marker(root: &JsonValue, path: &str) -> bool {
    let mut cur = root;
    if path != "$" {
        let rest = path.strip_prefix('$').unwrap_or(path);
        for seg in rest.split('/').skip(1) {
            let unescaped = seg.replace("~1", "/").replace("~0", "~");
            match cur {
                JsonValue::Object(map) => match map.get(&unescaped) {
                    Some(v) => cur = v,
                    None => return false,
                },
                JsonValue::Array(arr) => match unescaped.parse::<usize>().ok().and_then(|i| arr.get(i)) {
                    Some(v) => cur = v,
                    None => return false,
                },
                _ => return false,
            }
        }
    }
    cur.get("$artifact").is_some()
}

fn record_sync_intent_locked(
    st: &mut ToolRuntimeState,
    seq: u64,
    idem_key: &str,
    meta: &ToolMeta,
    requested_sha: &str,
    effective_sha: &str,
) -> Option<(Arc<dyn EffectSink>, EffectLedgerEntry)> {
    let entry = EffectLedgerEntry {
        call_seq: seq,
        idempotency_key: idem_key.to_owned(),
        tool: meta.name.clone(),
        effect_class: meta.effect,
        requested_args_sha256: requested_sha.to_owned(),
        effective_args_sha256: effective_sha.to_owned(),
        is_async: meta.is_async,
        status: EffectReceiptStatus::Pending,
    };
    let sink_pair = st.effect_sink.clone().map(|s| (s, entry.clone()));
    st.ledger_entries.push(entry);
    sink_pair
}

#[allow(clippy::too_many_arguments)]
fn record_sync_success(
    state: &Arc<Mutex<ToolRuntimeState>>,
    replay_journal: &Option<Arc<Mutex<ReplayJournal>>>,
    seq: u64,
    call_id: u64,
    meta: &ToolMeta,
    json_arg: JsonValue,
    taint_bits: u64,
    payload: ReplayPayload,
) {
    let status = EffectReceiptStatus::Committed {
        payload: payload.clone(),
        taint_bits,
    };
    let (sink, record_tainted_outputs, secret_redactor) = {
        let mut st = state.lock().unwrap();
        st.taint_mask |= taint_bits;
        st.call_records.push(ToolCallRecord {
            seq,
            call_id,
            tool: meta.name.clone(),
            args: json_arg,
            ok: true,
            staged: false,
            effect: meta.effect,
            error: None,
            taint_bits,
        });
        if let Some(entry) = st.ledger_entries.iter_mut().find(|e| e.call_seq == seq) {
            entry.status = status.clone();
        }
        (
            st.effect_sink.clone(),
            st.record_tainted_outputs,
            st.secret_redactor.clone(),
        )
    };
    if let Some(sink) = sink {
        sink.record_outcome(seq, &status);
    }
    if let Some(journal) = replay_journal {
        let rec_payload = redact_replay_payload_for_journal(
            payload,
            taint_bits | meta.taints,
            record_tainted_outputs,
            secret_redactor.as_ref(),
        );
        let mut jg = journal.lock().unwrap();
        let (ev_seq, at_tick) = jg.alloc_seq();
        jg.push(ReplayEvent::SyncCapReturn {
            seq: ev_seq,
            at_tick,
            call_seq: seq,
            ok: true,
            payload: rec_payload,
            error: None,
            cap_denied_reason: None,
            taint_bits,
        });
    }
}

pub(crate) fn redact_replay_payload_for_journal(
    payload: ReplayPayload,
    taint: u64,
    record_tainted_outputs: bool,
    secret_redactor: Option<&crate::sandbox::SecretRedactor>,
) -> ReplayPayload {
    if !record_tainted_outputs {
        match payload {
            ReplayPayload::Artifact {
                sha256,
                byte_len,
                media_type,
                label,
                taint_mask,
                guest_readable,
            } => {
                if !guest_readable || (taint | taint_mask) != 0 {
                    return ReplayPayload::Artifact {
                        sha256: crate::sandbox::REDACTED_TAINTED_MARKER.into(),
                        byte_len,
                        media_type,
                        label: None,
                        taint_mask,
                        guest_readable,
                    };
                }
                return ReplayPayload::Artifact {
                    sha256,
                    byte_len,
                    media_type,
                    label,
                    taint_mask,
                    guest_readable,
                };
            }
            _ if taint != 0 => {
                return ReplayPayload::Value(ReplayValue::String(
                    crate::sandbox::REDACTED_TAINTED_MARKER.into(),
                ));
            }
            other => {
                return if let Some(red) = secret_redactor {
                    match other {
                        ReplayPayload::Value(rv) => {
                            ReplayPayload::Value(rv.redact_strings(red.0.as_ref()))
                        }
                        other => other,
                    }
                } else {
                    other
                };
            }
        }
    }
    if let Some(red) = secret_redactor {
        return match payload {
            ReplayPayload::Value(rv) => ReplayPayload::Value(rv.redact_strings(red.0.as_ref())),
            other => other,
        };
    }
    payload
}

#[allow(clippy::too_many_arguments)]
fn record_sync_failure(
    state: &Arc<Mutex<ToolRuntimeState>>,
    replay_journal: &Option<Arc<Mutex<ReplayJournal>>>,
    seq: u64,
    call_id: u64,
    meta: &ToolMeta,
    json_arg: JsonValue,
    taint_bits: u64,
    err_msg: &str,
    cap_denied_reason: Option<String>,
) {
    let status = EffectReceiptStatus::Failed {
        error: err_msg.to_owned(),
        cap_denied_reason: cap_denied_reason.clone(),
    };
    let (sink, record_tainted_outputs, secret_redactor) = {
        let mut st = state.lock().unwrap();
        st.taint_mask |= taint_bits;
        st.call_records.push(ToolCallRecord {
            seq,
            call_id,
            tool: meta.name.clone(),
            args: json_arg,
            ok: false,
            staged: false,
            effect: meta.effect,
            error: Some(err_msg.to_owned()),
            taint_bits,
        });
        if let Some(entry) = st.ledger_entries.iter_mut().find(|e| e.call_seq == seq) {
            entry.status = status.clone();
        }
        (
            st.effect_sink.clone(),
            st.record_tainted_outputs,
            st.secret_redactor.clone(),
        )
    };
    if let Some(sink) = sink {
        sink.record_outcome(seq, &status);
    }
    if let Some(journal) = replay_journal {
        let rec_err = if (taint_bits != 0 || meta.taints != 0) && !record_tainted_outputs {
            crate::sandbox::REDACTED_TAINTED_MARKER.to_owned()
        } else if let Some(ref red) = secret_redactor {
            red.redact(err_msg)
        } else {
            err_msg.to_owned()
        };
        let mut jg = journal.lock().unwrap();
        let (ev_seq, at_tick) = jg.alloc_seq();
        jg.push(ReplayEvent::SyncCapReturn {
            seq: ev_seq,
            at_tick,
            call_seq: seq,
            ok: false,
            payload: ReplayPayload::Value(ReplayValue::Undefined),
            error: Some(rec_err),
            cap_denied_reason,
            taint_bits,
        });
    }
}

pub fn wrap_resolved_promise(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_val = scope.root(val);
    let p_ptr = ibex_vm::promise::alloc_promise(scope.vm()).map_err(|_| Value::UNDEFINED)?;
    let h_p = scope.root(Value::from_object(p_ptr));
    let live_p = scope.get_ptr(h_p);
    let live_v = scope.get(h_val);
    ibex_vm::promise::resolve_promise(scope.vm(), live_p, live_v).map_err(|_| Value::UNDEFINED)?;
    Ok(scope.get(h_p))
}

pub fn alloc_vm_u8_array(vm: &mut Vm, bytes: Vec<u8>) -> Result<Value, Value> {
    let len = bytes.len();
    let ab = alloc_array_buffer_from_box(vm, bytes.into_boxed_slice())
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let r_ab = vm.push_root(Value::from_object(ab));
    let ab_live = vm.root_at(r_ab).as_ptr().unwrap();
    let ta = alloc_typed_array_view(vm, ibex_heap::TypedArrayKind::Uint8, ab_live, 0, len);
    vm.pop_roots(r_ab);
    match ta {
        Ok(ptr) => Ok(Value::from_object(ptr)),
        Err(_) => Err(vm.make_range_error("Out of memory")),
    }
}

/// Materialize a [`ReplayPayload`] back into a live JS [`Value`] (shared across `eval_resuming`
/// and offline `ReplayBundle` playback).
pub fn materialize_replay_payload(
    vm: &mut Vm,
    payload: &ReplayPayload,
    brand: Option<OpaqueHandleBrand>,
    store: Option<&Arc<Mutex<ArtifactStore>>>,
    replay_artifacts: Option<&BTreeMap<String, Vec<u8>>>,
) -> Result<Value, String> {
    match payload {
        ReplayPayload::Value(rv) => rv.to_js(vm),
        ReplayPayload::Bytes(b) => {
            alloc_vm_u8_array(vm, b.clone()).map_err(|_| "Out of memory".to_owned())
        }
        ReplayPayload::Artifact {
            sha256,
            media_type,
            label,
            taint_mask,
            guest_readable,
            ..
        } => {
            let b = brand.ok_or("missing artifact brand")?;
            let st = store.ok_or("missing artifact store")?;
            // Resolve from replay bundle bytes first, falling back to live ArtifactStore for
            // `eval_resuming`! Never expose raw private `sha256` in guest-facing errors.
            let bytes = replay_artifacts
                .and_then(|m| m.get(sha256))
                .cloned()
                .or_else(|| {
                    st.lock()
                        .unwrap()
                        .find_by_sha256(sha256)
                        .map(|r| r.bytes.to_vec())
                })
                .ok_or_else(|| "missing artifact bytes for resumed/replayed handle".to_owned())?;
            let rec = ArtifactHandleRecord::new(
                bytes,
                media_type.clone(),
                label.clone(),
                *taint_mask,
                *guest_readable,
            );
            let id = st.lock().unwrap().put(rec)?;
            mint_artifact_ref_js(vm, b, id).map_err(|e| format!("mint artifact: {e}"))
        }
    }
}
