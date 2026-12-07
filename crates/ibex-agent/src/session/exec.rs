//! Core compiled turn execution, stepped macrotask/async/approval/pause driver, and reply settlement.

use super::*;

impl AgentSession {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn execute_compiled(
        &mut self,
        compiled: CompiledSnippet,
        source: &str,
        filename: &str,
        effect_mode: EffectMode,
        replay_journal: Option<Arc<Mutex<ReplayJournal>>>,
        replay_ctx: Option<(&mut ReplayAsyncHost, &BTreeMap<String, Vec<u8>>)>,
        opts: TurnOptions<'_>,
    ) -> AgentTurnReport {
        self.execute_compiled_with_plan_guard(
            compiled,
            source,
            filename,
            effect_mode,
            replay_journal,
            replay_ctx,
            None,
            opts,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn execute_compiled_with_plan_guard(
        &mut self,
        compiled: CompiledSnippet,
        source: &str,
        _filename: &str,
        effect_mode: EffectMode,
        replay_journal: Option<Arc<Mutex<ReplayJournal>>>,
        mut replay_ctx: Option<(&mut ReplayAsyncHost, &BTreeMap<String, Vec<u8>>)>,
        plan_guard: Option<crate::tools::PlanEffectGuard>,
        mut opts: TurnOptions<'_>,
    ) -> AgentTurnReport {
        // Optional pre-turn checkpoint for safe `rollback_on_invalid_result` (ONLY used when 0
        // Effect/Idempotent calls ran during the turn, ~33 µs zero-mmap!) (`LLP 0017.002 §2.4`).
        let pre_schema_ckpt = if opts.result_schema.is_some()
            && opts.rollback_on_invalid_result
            && self.stateful_session
        {
            self.checkpoint().ok()
        } else {
            None
        };
        self.turn_count += 1;
        let base_state_digest = self.compute_base_state_digest();
        let grant_policy = opts
            .grant_policy
            .clone()
            .unwrap_or_else(|| self.config.grant_policy.clone());

        // Enforce `TurnGrantPolicy::Manifest { reject_open: true }` BEFORE running guest code!
        let prev_allowed = self.tool_state.lock().unwrap().allowed_tools.clone();
        let effective_allowed = match &grant_policy {
            TurnGrantPolicy::All => prev_allowed.clone(),
            TurnGrantPolicy::Only(set) => Some(match &prev_allowed {
                Some(prev) => prev.intersection(set).cloned().collect(),
                None => set.clone(),
            }),
            TurnGrantPolicy::Manifest { reject_open } => {
                if *reject_open && compiled.manifest.open {
                    let msg = format!(
                        "turn rejected by manifest policy: open capability escape ({})",
                        compiled.manifest.open_reasons.join("; ")
                    );
                    return AgentTurnReport {
                        ok: false,
                        result_json: None,
                        result_summary: None,
                        result_replay: None,
                        result_artifact_id: None,
                        logs: Vec::new(),
                        logs_truncated: false,
                        tool_calls: Vec::new(),
                        staged_effects: Vec::new(),
                        effect_ledger: Default::default(),
                        manifest: Some(compiled.manifest),
                        preflight_diagnostics: compiled.preflight_diagnostics,
                        unhandled_rejections: Vec::new(),
                        cancelled_dangling_calls: 0,
                        fuel_spent: 0,
                        heap_charged_bytes: self.vm.heap.charged_bytes(),
                        taint_mask: self.taint_mask(),
                        error: Some(TurnError {
                            kind: "cap_denied".into(),
                            message: msg,
                            diagnostics: Vec::new(),
                            thrown: None,
                            stop_context: None,
                        }),
                        hint: Some(
                            "avoid dynamic `tools[key]` or aliasing `tools`/`globalThis` under `grant: manifest`"
                                .into(),
                        ),
                        trace: None,
                        rendered: None,
                    };
                }
                let set = compiled.manifest.tools.clone();
                Some(match &prev_allowed {
                    Some(prev) => prev.intersection(&set).cloned().collect(),
                    None => set,
                })
            }
        };

        let enable_trace = opts.enable_trace.unwrap_or(self.config.enable_turn_trace);
        let bindings_before = if enable_trace && self.stateful_session {
            self.bindings()
        } else {
            Vec::new()
        };

        // Reserve fuel atomically from shared `TaskBudget`!
        let task_budget = self.task_budget();
        let req_fuel = opts.fuel_budget.unwrap_or(self.config.fuel_budget);
        let reserved_fuel = task_budget.reserve_fuel(req_fuel);
        if reserved_fuel == 0 && req_fuel > 0 {
            return AgentTurnReport {
                ok: false,
                result_json: None,
                result_summary: None,
                result_replay: None,
                result_artifact_id: None,
                logs: Vec::new(),
                logs_truncated: false,
                tool_calls: Vec::new(),
                staged_effects: Vec::new(),
                effect_ledger: Default::default(),
                manifest: Some(compiled.manifest),
                preflight_diagnostics: compiled.preflight_diagnostics,
                unhandled_rejections: Vec::new(),
                cancelled_dangling_calls: 0,
                fuel_spent: 0,
                heap_charged_bytes: self.vm.heap.charged_bytes(),
                taint_mask: self.taint_mask(),
                error: Some(TurnError {
                    kind: "budget_exhausted".into(),
                    message: format!(
                        "task fuel budget exhausted ({} / {})",
                        task_budget.fuel_used(),
                        task_budget.max_total_fuel
                    ),
                    diagnostics: Vec::new(),
                    thrown: None,
                    stop_context: None,
                }),
                hint: None,
                trace: None,
                rendered: None,
            };
        }

        // Prepare per-turn tool state (monotonic run_generation & turn_epoch!).
        let run_generation = {
            let mut st = self.tool_state.lock().unwrap();
            st.begin_turn(effect_mode, self.stateful_session);
            st.plan_guard = plan_guard;
            st.run_generation = st.run_generation.saturating_add(1);
            st.allowed_tools = effective_allowed;
            st.replay_journal = replay_journal.clone();
            st.run_generation
        };
        self.driver.set_replay_journal(replay_journal.clone());

        // Set up bounded log capture WITH immediate per-emission taint redaction!
        let logs_buf: Arc<Mutex<(Vec<AgentLogEntry>, usize, bool)>> =
            Arc::new(Mutex::new((Vec::new(), 0, false)));
        let logs_for_cb = Arc::clone(&logs_buf);
        let state_for_log = Arc::clone(&self.tool_state);
        let redaction_for_log = self.config.redaction.clone();
        let secret_redactor_for_log = self.config.secret_redactor.clone();
        let stream_sink = opts.stream_log_sink.take();
        let console = HostConsole::new(move |level, msg| {
            let cur_taint = state_for_log.lock().unwrap().taint_mask;
            let mut safe_msg = redaction_for_log.redact_log_if_needed(cur_taint, msg.to_owned());
            if let Some(ref red) = secret_redactor_for_log {
                safe_msg = red.redact(&safe_msg);
            }
            if let Some(ref sink) = stream_sink {
                sink(level, &safe_msg);
            }
            let mut guard = logs_for_cb.lock().unwrap();
            if guard.0.len() >= MAX_LOG_ENTRIES
                || guard.1.saturating_add(safe_msg.len()) > MAX_LOG_BYTES
            {
                guard.2 = true;
                return;
            }
            guard.1 += safe_msg.len();
            guard.0.push(AgentLogEntry {
                level,
                message: safe_msg,
            });
        });

        let host_env = build_host_env(
            &self.driver,
            &self.config,
            Arc::clone(&self.rng_state),
            Some(console),
            replay_journal.clone(),
            self.custom_rng.clone(),
        );
        *self.vm.host_env_mut() = host_env;
        self.vm.set_fuel_budget(reserved_fuel);
        let effective_timeout = opts.timeout.unwrap_or(self.config.timeout);
        let turn_deadline = effective_timeout.map(|d| Instant::now() + d);
        self.vm.set_deadline(turn_deadline);
        self.vm.set_interrupt_handle(opts.interrupt.clone());

        // Attach cold `ProfilerSink` when trace is enabled (0 dispatch.c edits, 0 fuel delta!).
        let profiler_samples = if enable_trace {
            let (prof, samples) = AgentFuelProfiler::new();
            self.vm.set_profiler(Some(Box::new(prof)));
            Some(samples)
        } else {
            None
        };

        let interrupt_ref = opts.interrupt.as_ref();
        let mut pause_handler = opts.pause_handler;

        // 1. Load & evaluate the ESM module (driving any transitive workspace top-level `await`
        //    module-namespace Promise cleanly before reading `.default`!).
        let mut in_flight: HashMap<u64, TrackedAsyncCall> = HashMap::new();
        let mut cancelled_dangling_calls = 0usize;
        let run_result: Result<Value, TurnRunErr> = (|| {
            let mod_val = with_active_driver_scope(&mut self.vm, &mut self.driver, |vm| {
                run_stepped_with_pause(vm, interrupt_ref, &mut pause_handler, |vm| {
                    vm.run_module_stepped(compiled.ibc_bytes.clone())
                })
            })
            .map_err(TurnRunErr::Vm)?;

            // If a transitive workspace module had top-level `await`, `mod_val` is a Promise for
            // the namespace — drive it to settlement first!
            let ns_val = self.drive_value_to_settlement(
                mod_val,
                run_generation,
                &mut in_flight,
                opts.async_host.as_deref_mut(),
                replay_ctx.as_mut(),
                interrupt_ref,
                &mut pause_handler,
                &replay_journal,
            )?;

            // Read `.default` wrapper function `(__ibex$scope, __ibex$in) => Promise<result>`,
            // rooting every JS `Value` across every potential allocating/interning call!
            let r_ns = self.vm.push_root(ns_val);
            let default_atom = match self.vm.try_intern_atom("default") {
                Ok(a) => a,
                Err(_) => {
                    self.vm.pop_roots(r_ns);
                    return Err(TurnRunErr::Vm(VmError::OutOfMemory));
                }
            };
            let live_ns = self.vm.root_at(r_ns);
            let entry_fn = get_prop_by_atom(&mut self.vm, live_ns, default_atom);
            let r_fn = self.vm.push_root(entry_fn);
            let scope_val =
                get_session_scope_object(&mut self.vm).unwrap_or(Value::UNDEFINED);
            let r_scope = self.vm.push_root(scope_val);
            let input_val = match &opts.input {
                Some(j) => match json_to_js(&mut self.vm, j) {
                    Ok(v) => v,
                    Err(e) => {
                        self.vm.pop_roots(r_ns);
                        return Err(TurnRunErr::Internal(format!("input conversion: {e}")));
                    }
                },
                None => Value::UNDEFINED,
            };
            let r_in = self.vm.push_root(input_val);
            let f_live = self.vm.root_at(r_fn);
            let s_live = self.vm.root_at(r_scope);
            let i_live = self.vm.root_at(r_in);
            let call_res = with_active_driver_scope(&mut self.vm, &mut self.driver, |vm| {
                run_stepped_with_pause(vm, interrupt_ref, &mut pause_handler, |vm| {
                    vm.call_value_stepped(f_live, Value::UNDEFINED, &[s_live, i_live])
                })
            });
            self.vm.pop_roots(r_ns);
            let promise_val = call_res.map_err(TurnRunErr::Vm)?;

            // Drive turn Promise to settlement across microtasks, timers, async tools, and approvals!
            self.drive_value_to_settlement(
                promise_val,
                run_generation,
                &mut in_flight,
                opts.async_host.as_deref_mut(),
                replay_ctx.as_mut(),
                interrupt_ref,
                &mut pause_handler,
                &replay_journal,
            )
        })();

        // Pin the settled JS return/rejection Value across dangling-call cancellation (which may
        // allocate errors/jobs on `self.vm` and trigger GC!).
        let mut result_root = if !self.vm.heap.is_corrupt() {
            match &run_result {
                Ok(v) | Err(TurnRunErr::Rejected(v)) => Some(self.vm.push_root(*v)),
                _ => None,
            }
        } else {
            None
        };

        // Detach profiler & interrupt cleanly.
        let _ = self.vm.take_profiler();
        self.vm.set_interrupt_handle(None);
        self.vm.set_deadline(None);
        self.driver.set_replay_journal(None);

        // Clean up any dangling timers or unfinished async calls (`LLP 0016.002 §2.1`)!
        let is_abnormal_stop = matches!(
            &run_result,
            Err(TurnRunErr::Vm(VmError::BudgetExceeded | VmError::OutOfMemory))
        );
        let mut to_cancel_on_host: Vec<u64> = Vec::new();
        let mut dangling_to_finalize: Vec<(u64, u64, String, EffectReceiptStatus)> = Vec::new();
        let finished_plan_guard = {
            let mut st = self.tool_state.lock().unwrap();
            // Cancel still-queued calls (`NotDispatched` — never sent to host!).
            while let Some(queued) = st.queued_async_calls.pop_front() {
                queued.req.cancel_token.cancel();
                let call_id = queued.req.call_id;
                let call_seq = queued.req.call_seq;
                if !self.vm.heap.is_corrupt() {
                    let cancel_err = self.vm.make_cap_denied_error(
                        "turn_cancelled",
                        &queued.req.tool_name,
                        "async call cancelled on turn end",
                    );
                    if self
                        .vm
                        .reject_host_promise(&queued.host_promise, cancel_err)
                        .is_err()
                    {
                        self.vm
                            .unpin_host_root(queued.host_promise.into_host_root());
                    }
                } else {
                    self.vm
                        .unpin_host_root(queued.host_promise.into_host_root());
                }
                dangling_to_finalize.push((
                    call_id,
                    call_seq,
                    "cancelled before dispatch".into(),
                    EffectReceiptStatus::NotDispatched,
                ));
                cancelled_dangling_calls += 1;
            }
            st.queued_async_bytes = 0;
            // Cancel in-flight calls that were ALREADY dispatched (`Indeterminate` for Effect!).
            for (_, tracked) in in_flight.drain() {
                tracked.req.cancel_token.cancel();
                to_cancel_on_host.push(tracked.req.call_id);
                if !self.vm.heap.is_corrupt() {
                    let cancel_err = self.vm.make_cap_denied_error(
                        "turn_cancelled",
                        &tracked.req.tool_name,
                        "async call cancelled on turn end",
                    );
                    if self
                        .vm
                        .reject_host_promise(&tracked.host_promise, cancel_err)
                        .is_err()
                    {
                        self.vm
                            .unpin_host_root(tracked.host_promise.into_host_root());
                    }
                } else {
                    self.vm
                        .unpin_host_root(tracked.host_promise.into_host_root());
                }
                let status = if matches!(
                    tracked.req.effect_class,
                    crate::tools::EffectClass::Effect | crate::tools::EffectClass::Idempotent
                ) {
                    EffectReceiptStatus::Indeterminate
                } else {
                    EffectReceiptStatus::Failed {
                        error: "cancelled on turn end".into(),
                        cap_denied_reason: None,
                    }
                };
                dangling_to_finalize.push((
                    tracked.req.call_id,
                    tracked.req.call_seq,
                    "cancelled".into(),
                    status,
                ));
                cancelled_dangling_calls += 1;
            }
            // Bump run_generation so late replies can NEVER touch Turn N+1!
            st.run_generation = st.run_generation.saturating_add(1);
            st.allowed_tools = prev_allowed;
            st.replay_journal = None;
            st.plan_guard.take()
        };
        // Finalize dangling records & notify host AFTER dropping `tool_state` lock (zero deadlock risk!).
        for (call_id, call_seq, err_msg, status) in dangling_to_finalize {
            self.finalize_async_unlocked(call_id, call_seq, false, Some(err_msg), 0, status);
        }
        if let Some(host) = opts.async_host.as_deref_mut() {
            let reason = if is_abnormal_stop {
                "turn_aborted"
            } else {
                "turn_ended"
            };
            for cid in to_cancel_on_host {
                host.cancel(cid, reason);
            }
        }
        self.driver.clear_timers(&mut self.vm);
        // Always purge any remaining pending microtasks on error OR after cancelling dangling
        // promises so no Turn N job can EVER run in Turn N+1 under Turn N+1's grants/journal!
        if run_result.is_err() || cancelled_dangling_calls > 0 {
            self.vm.clear_pending_microtasks();
        }

        // Update persisted session binding names from actual live `__ibex$scope` keys so
        // partial progress on throw / OutOfFuel stays 100% consistent with Turn N+1!
        if self.stateful_session && !self.vm.heap.is_corrupt() {
            for b in self.bindings() {
                if b.name != "$_"
                    && !crate::snippet::NON_PERSISTED_SANDBOX_GLOBALS.contains(&b.name.as_str())
                {
                    self.session_binding_names.insert(b.name);
                }
            }
        }

        let fuel_spent = self.vm.fuel_spent();
        task_budget.settle_fuel_reservation(reserved_fuel, fuel_spent);

        let taint_mask = self.taint_mask();
        let (logs, _log_bytes, logs_truncated) = {
            let mut g = logs_buf.lock().unwrap();
            (std::mem::take(&mut g.0), g.1, g.2)
        };
        let (mut tool_calls, mut staged_effects, effect_ledger) = {
            let st = self.tool_state.lock().unwrap();
            (
                st.call_records.clone(),
                st.staged_effects.clone(),
                st.snapshot_ledger(base_state_digest),
            )
        };
        // Redact public report copies of tool arguments/errors when tainted (preserving full
        // private receipts in `effect_ledger` for resume!).
        if self.config.redaction.is_tainted(taint_mask) {
            let ph = &self.config.redaction.placeholder;
            if self.config.redaction.redact_result {
                for rec in &mut tool_calls {
                    rec.args = JsonValue::String(ph.clone());
                }
                for stg in &mut staged_effects {
                    stg.args = JsonValue::String(ph.clone());
                }
            }
            if self.config.redaction.redact_errors {
                for rec in &mut tool_calls {
                    if rec.error.is_some() {
                        rec.error = Some(ph.clone());
                    }
                }
            }
        }

        // Drain unhandled rejections safely.
        let unhandled_rejections: Vec<String> = if !self.vm.heap.is_corrupt() {
            let (reasons, _overflow) = self.vm.take_unhandled_rejections();
            reasons
                .into_iter()
                .map(|v| {
                    if self.config.redaction.redact_errors
                        && self.config.redaction.is_tainted(taint_mask)
                    {
                        self.config.redaction.placeholder.clone()
                    } else {
                        ibex_vm::format_inspect(
                            &self.vm,
                            v,
                            &ibex_vm::InspectFormatOptions::console(),
                        )
                    }
                })
                .collect()
        } else {
            Vec::new()
        };

        let mut retained_in_register = false;
        let mut schema_rolled_back = false;
        let preflight_hint = compiled
            .preflight_diagnostics
            .iter()
            .find_map(|d| d.hint.clone());

        let (mut ok, result_json, result_summary, result_replay, result_artifact_id, mut error, hint) =
            match run_result {
                Ok(raw_val) => {
                    let val = result_root
                        .map(|r| self.vm.root_at(r))
                        .unwrap_or(raw_val);
                    let is_art = read_opaque_handle_js(
                        &self.vm,
                        self.artifact_brand,
                        val,
                        Some(crate::artifacts::ARTIFACT_HANDLE_TAG),
                    )
                    .ok();
                    let tainted_res = self.config.redaction.redact_result
                        && self.config.redaction.is_tainted(taint_mask);
                    // Validate optional `resultSchema` against the ACTUAL unredacted JS value BEFORE
                    // redaction or `$_` retention (`LLP 0017.002 §2.4`).
                    // @ref LLP 0017.002#24-inert-hidden-class-dts-confidentiality-safe-observed-resultshape--safe-resultschema-gate — unredacted resultSchema gate + effect-safe rollback
                    let schema_violation: Option<String> = if let Some(ref schema) = opts.result_schema {
                        let redact_vals = taint_mask != 0 || self.config.redaction.redact_errors;
                        match crate::json::js_to_json_with_artifacts(
                            &self.vm,
                            val,
                            Some(self.artifact_brand),
                            Some(crate::artifacts::ARTIFACT_HANDLE_TAG),
                        ) {
                            Ok((unredacted_json, art_handles)) => {
                                let art_paths: HashSet<String> =
                                    art_handles.into_iter().map(|(p, _)| p).collect();
                                validate_json_schema_with_artifacts(
                                    schema,
                                    &unredacted_json,
                                    &art_paths,
                                    redact_vals,
                                )
                                .err()
                            }
                            Err(e) => Some(if redact_vals {
                                "turn result could not be validated against resultSchema [redacted]"
                                    .to_owned()
                            } else {
                                format!("turn result is not JSON-compatible for resultSchema: {e}")
                            }),
                        }
                    } else {
                        None
                    };

                    if let Some(schema_msg) = schema_violation {
                        // Zero split-brain rollback (Pass B 5/5 consensus): ONLY roll back when
                        // ZERO Effect/Idempotent calls ran during this turn!
                        let has_side_effects = tool_calls.iter().any(|c| {
                            !c.staged
                                && matches!(
                                    c.effect,
                                    crate::tools::EffectClass::Effect
                                        | crate::tools::EffectClass::Idempotent
                                )
                        });
                        if opts.rollback_on_invalid_result
                            && !has_side_effects
                            && let Some(ref ckpt) = pre_schema_ckpt
                        {
                            if let Some(r) = result_root.take() {
                                self.vm.pop_roots(r);
                            }
                            let _ = self.rollback(ckpt);
                            schema_rolled_back = true;
                        }
                        let full_msg = if opts.rollback_on_invalid_result && has_side_effects {
                            format!(
                                "resultSchema validation failed (rollback skipped because side-effecting tool(s) already ran): {schema_msg}"
                            )
                        } else {
                            format!("resultSchema validation failed: {schema_msg}")
                        };
                        (
                            false,
                            None,
                            None,
                            None,
                            None,
                            Some(TurnError {
                                kind: "result_schema_invalid".into(),
                                message: full_msg,
                                diagnostics: Vec::new(),
                                thrown: None,
                                stop_context: None,
                            }),
                            Some("return a value matching resultSchema".into()),
                        )
                    } else if let Some(hid) = is_art {
                        let rec = self.artifact_store.lock().unwrap().get(hid).cloned();
                        let art_taint = rec.as_ref().map(|r| r.taint_mask).unwrap_or(0);
                        let redact_art_meta = self.config.redaction.redact_result
                            && self.config.redaction.is_tainted(taint_mask | art_taint);
                        // Never interpolate guest-controlled `mediaType` into `result_summary`
                        // when strict result redaction applies!
                        let summary = if redact_art_meta {
                            self.config.redaction.placeholder.clone()
                        } else {
                            match rec {
                                Some(r) => format!(
                                    "ArtifactRef(id={}, mediaType={}, tainted={})",
                                    hid.id,
                                    r.media_type,
                                    r.taint_mask != 0
                                ),
                                None => format!("ArtifactRef(id={})", hid.id),
                            }
                        };
                        let j = JsonValue::object([
                            ("artifactId", JsonValue::Number(hid.id as f64)),
                            ("tainted", JsonValue::Bool(tainted_res || art_taint != 0)),
                        ]);
                        (
                            true,
                            Some(j),
                            Some(summary),
                            None,
                            Some(hid),
                            None,
                            preflight_hint,
                        )
                    } else if tainted_res {
                        (
                            true,
                            Some(JsonValue::String(self.config.redaction.placeholder.clone())),
                            Some(self.config.redaction.placeholder.clone()),
                            None,
                            None,
                            None,
                            preflight_hint,
                        )
                    } else {
                        let replay_val = ReplayValue::from_js(&self.vm, val).ok();
                        let raw_json = js_to_json(&self.vm, val).ok();
                        let summary = summarize_value_shape(&self.vm, val, 512);
                        let (final_json, final_summary) = match raw_json {
                            Some(j) => {
                                let encoded_len = j.to_json_string().len();
                                if self.stateful_session
                                    && self.config.retain_oversized_result
                                    && encoded_len > self.config.max_inline_result_bytes
                                {
                                    // Store live value in single `$_` session scope cell!
                                    if store_result_register(&mut self.vm, val) {
                                        self.session_binding_names.insert("$_".to_owned());
                                        retained_in_register = true;
                                    }
                                    (
                                        None,
                                        Some(format!(
                                            "{summary} (exceeded {} bytes; retained in session as $_)",
                                            self.config.max_inline_result_bytes
                                        )),
                                    )
                                } else {
                                    (Some(j), Some(summary))
                                }
                            }
                            None => {
                                // Non-JSON value (`Map`, `Set`, `BigInt`, `Date`, cyclic, etc.):
                                // inert fallback summary — NEVER fail the turn!
                                let text = ibex_vm::format_inspect(
                                    &self.vm,
                                    val,
                                    &ibex_vm::InspectFormatOptions::console(),
                                );
                                (None, Some(format!("{summary}: {text}")))
                            }
                        };
                        (
                            true,
                            final_json,
                            final_summary,
                            replay_val,
                            None,
                            None,
                            preflight_hint,
                        )
                    }
                }
                Err(TurnRunErr::Vm(VmError::Thrown(_))) | Err(TurnRunErr::Rejected(_)) => {
                    let mut thrown = match run_result {
                        Err(TurnRunErr::Rejected(raw_val)) => {
                            let val = result_root
                                .map(|r| self.vm.root_at(r))
                                .unwrap_or(raw_val);
                            self.vm.inspect_thrown(val)
                        }
                        _ => self.vm.inspect_pending_exception(),
                    };
                    let raw_summary = thrown.summary.clone();
                    self.config
                        .redaction
                        .redact_thrown_report(taint_mask, &mut thrown);
                    let kind = if thrown.is_cap_denied() {
                        "cap_denied".to_owned()
                    } else {
                        "thrown".to_owned()
                    };
                    let rt_hint = if self.config.redaction.redact_errors
                        && self.config.redaction.is_tainted(taint_mask)
                    {
                        None
                    } else {
                        let base_hint = runtime_error_hint(
                            &raw_summary,
                            &self.registry.metas(),
                            self.tool_state.lock().unwrap().allowed_tools.as_ref(),
                            &self.config.web_core,
                        )
                        .or(preflight_hint);
                        // On TypeError, attach the last untainted tool call's observed structural
                        // `resultShape` so the agent sees the real keys returned (`LLP 0017.002 §2.4`).
                        let shape_hint = if taint_mask == 0
                            && (raw_summary.contains("TypeError")
                                || thrown.name.as_deref() == Some("TypeError"))
                        {
                            tool_calls.iter().rev().find_map(|c| {
                                c.result_shape.as_ref().map(|sh| {
                                    format!("last untainted tool '{}' returned shape: {}", c.tool, sh)
                                })
                            })
                        } else {
                            None
                        };
                        match (base_hint, shape_hint) {
                            (Some(a), Some(b)) => Some(format!("{a}; {b}")),
                            (a, b) => a.or(b),
                        }
                    };
                    let msg = thrown.format_with_stack();
                    (
                        false,
                        None,
                        None,
                        None,
                        None,
                        Some(TurnError {
                            kind,
                            message: msg,
                            diagnostics: Vec::new(),
                            thrown: Some(thrown),
                            stop_context: None,
                        }),
                        rt_hint,
                    )
                }
                Err(TurnRunErr::Vm(e)) => {
                    let mut stop_ctx = self.vm.last_stop_context().cloned();
                    if let Some(ref mut ctx) = stop_ctx {
                        self.config
                            .redaction
                            .redact_frames(taint_mask, &mut ctx.frames);
                    }
                    let kind = stop_ctx
                        .as_ref()
                        .map(|c| c.reason.as_str().to_owned())
                        .unwrap_or_else(|| "vm_error".to_owned());
                    let msg = stop_ctx
                        .as_ref()
                        .map(|c| c.format_summary())
                        .unwrap_or_else(|| e.to_string());
                    if let Some(journal) = replay_journal {
                        let mut jg = journal.lock().unwrap();
                        let (seq, at_tick) = jg.alloc_seq();
                        jg.push(ReplayEvent::StopAtFuel {
                            seq,
                            at_tick,
                            fuel_spent,
                            reason: kind.clone(),
                        });
                    }
                    (
                        false,
                        None,
                        None,
                        None,
                        None,
                        Some(TurnError {
                            kind,
                            message: msg,
                            diagnostics: Vec::new(),
                            thrown: None,
                            stop_context: stop_ctx,
                        }),
                        preflight_hint,
                    )
                }
                Err(TurnRunErr::Internal(msg)) => (
                    false,
                    None,
                    None,
                    None,
                    None,
                    Some(TurnError {
                        kind: "internal_error".into(),
                        message: msg,
                        diagnostics: Vec::new(),
                        thrown: None,
                        stop_context: None,
                    }),
                    preflight_hint,
                ),
            };

        if let Some(r) = result_root.take()
            && !self.vm.heap.is_corrupt()
        {
            self.vm.pop_roots(r);
        }

        // Enforce PlanEffectGuard post-condition: guest `try/catch` must never swallow a
        // `plan_diverged` denial, nor silently omit approved trailing effects!
        if ok
            && let Some(ref guard) = finished_plan_guard
        {
            let mismatch = guard.diverged_reason.clone().or_else(|| {
                if guard.cursor < guard.approved_effects.len() {
                    Some(format!(
                        "commitPlan diverged: executed {} of {} approved effect(s)",
                        guard.cursor,
                        guard.approved_effects.len()
                    ))
                } else {
                    None
                }
            });
            if let Some(reason_msg) = mismatch {
                ok = false;
                let thrown_err = if !self.vm.heap.is_corrupt() {
                    let cap_val = self.vm.make_cap_denied_error(
                        "plan_diverged",
                        "commitPlan",
                        &reason_msg,
                    );
                    Some(self.vm.inspect_thrown(cap_val))
                } else {
                    None
                };
                error = Some(TurnError {
                    kind: "cap_denied".into(),
                    message: reason_msg,
                    diagnostics: Vec::new(),
                    thrown: thrown_err,
                    stop_context: None,
                });
            }
        }

        if ok && !unhandled_rejections.is_empty() {
            ok = false;
            error = Some(TurnError {
                kind: "unhandled_rejection".into(),
                message: format!(
                    "unhandled promise rejection: {}",
                    unhandled_rejections.join("; ")
                ),
                diagnostics: Vec::new(),
                thrown: None,
                stop_context: None,
            });
        }

        // Build opt-in `TurnTrace` (hot loops + guarded OOM census + shallow binding StateDiff).
        let is_oom = error
            .as_ref()
            .and_then(|e| e.stop_context.as_ref())
            .is_some_and(|c| matches!(c.reason, StopReason::Oom(_)));
        let trace = if enable_trace || is_oom || retained_in_register {
            let fuel_hotspots = profiler_samples
                .map(|s| {
                    s.lock()
                        .unwrap()
                        .top_hotspots(5, &self.config.redaction, taint_mask)
                })
                .unwrap_or_default();
            let oom_shapes = if is_oom {
                capture_oom_shape_census(&mut self.vm, 5, &self.config.redaction, taint_mask)
            } else {
                Vec::new()
            };
            let redact_state =
                self.config.redaction.redact_trace && self.config.redaction.is_tainted(taint_mask);
            let state_diff = if enable_trace && self.stateful_session && !redact_state {
                let after = self.bindings();
                StateDiff::compute(&bindings_before, &after)
            } else {
                StateDiff::default()
            };
            Some(TurnTrace {
                fuel_hotspots,
                oom_shapes,
                state_diff,
                retained_in_register,
            })
        } else {
            None
        };

        let mut report = AgentTurnReport {
            ok,
            result_json,
            result_summary,
            result_replay,
            result_artifact_id,
            logs,
            logs_truncated,
            tool_calls,
            staged_effects,
            effect_ledger,
            manifest: Some(compiled.manifest),
            preflight_diagnostics: compiled.preflight_diagnostics,
            unhandled_rejections,
            cancelled_dangling_calls,
            fuel_spent,
            heap_charged_bytes: self.vm.heap.charged_bytes(),
            taint_mask,
            error,
            hint,
            trace,
            rendered: None,
        };
        if let Some(max_render) = opts.max_render_bytes {
            report.rendered = Some(render_turn_report(
                &report,
                max_render,
                &self.config.redaction,
            ));
        }
        if !schema_rolled_back {
            self.advance_base_state_chain(source, &report);
        }
        report
    }

    /// Core unified macrotask-boundary driver handling:
    /// - queued async tool dispatch up to `max_in_flight`,
    /// - `ApprovalGate` parking with suspended turn deadline & zero-TOCTOU `ApproveWithArgs`,
    /// - unambiguous wall-bounded virtual-timer vs in-flight-tool race,
    /// - causal offline replay via `ReplayAsyncHost`,
    /// - stepped `InterruptHandle::Pause` while waiting on host replies.
    #[allow(clippy::too_many_arguments)]
    fn drive_value_to_settlement<'h>(
        &mut self,
        initial_val: Value,
        run_generation: u64,
        in_flight: &mut HashMap<u64, TrackedAsyncCall>,
        live_host: Option<&mut (dyn AsyncToolHost + 'h)>,
        mut replay_ctx: Option<&mut (&mut ReplayAsyncHost, &BTreeMap<String, Vec<u8>>)>,
        interrupt: Option<&InterruptHandle>,
        pause_handler: &mut Option<&mut dyn PauseHandler>,
        replay_journal: &Option<Arc<Mutex<ReplayJournal>>>,
    ) -> Result<Value, TurnRunErr> {
        let watched_root = self.vm.pin_host_root(initial_val, 0);
        let res = self.drive_root_loop(
            &watched_root,
            run_generation,
            in_flight,
            live_host,
            &mut replay_ctx,
            interrupt,
            pause_handler,
            replay_journal,
        );
        self.vm.unpin_host_root(watched_root);
        res
    }

    #[allow(clippy::too_many_arguments)]
    fn drive_root_loop<'h>(
        &mut self,
        watched_root: &ibex_vm::HostRoot,
        run_generation: u64,
        in_flight: &mut HashMap<u64, TrackedAsyncCall>,
        mut live_host: Option<&mut (dyn AsyncToolHost + 'h)>,
        replay_ctx: &mut Option<&mut (&mut ReplayAsyncHost, &BTreeMap<String, Vec<u8>>)>,
        interrupt: Option<&InterruptHandle>,
        pause_handler: &mut Option<&mut dyn PauseHandler>,
        replay_journal: &Option<Arc<Mutex<ReplayJournal>>>,
    ) -> Result<Value, TurnRunErr> {
        let max_clock = self
            .driver
            .now_ms()
            .saturating_add(self.driver.max_advance_ms());
        let max_in_flight = self.config.max_in_flight.max(1);

        loop {
            drain_microtasks_with_pause(&mut self.vm, &mut self.driver, interrupt, pause_handler)
                .map_err(TurnRunErr::Vm)?;

            // Check if watched value settled!
            if let Some(val) = self.vm.read_host_root(watched_root) {
                match poll_promise(&self.vm, val) {
                    PromisePoll::NotAPromise(v) | PromisePoll::Fulfilled(v) => return Ok(v),
                    PromisePoll::Rejected(reason) => return Err(TurnRunErr::Rejected(reason)),
                    PromisePoll::Pending => {}
                }
            }

            if let Some(j) = replay_journal {
                j.lock().unwrap().advance_tick();
            }

            // Dispatch queued async calls up to `max_in_flight` (processing any ApprovalGate first!).
            let mut settled_inline = false;
            while in_flight.len() < max_in_flight {
                let next_call = {
                    let mut st = self.tool_state.lock().unwrap();
                    let item = st.queued_async_calls.pop_front();
                    if let Some(ref c) = item {
                        let approx = c.req.args.to_json_string().len();
                        st.queued_async_bytes = st.queued_async_bytes.saturating_sub(approx);
                    }
                    item
                };
                let Some(mut tracked) = next_call else {
                    break;
                };

                // Re-check `forbids_taint` at dequeue time (before approval/submit) so a prior
                // concurrent call that latched taint cannot leak through a queued async call!
                if let Some(meta) = self.registry.get_meta(&tracked.req.tool_name)
                    && meta.forbids_taint != 0
                {
                    let combined_taint = self.taint_mask() | tracked.req.input_artifact_taint;
                    if (combined_taint & meta.forbids_taint) != 0 {
                        let msg = format!(
                            "tools.{}: blocked by taint policy (taint=0x{combined_taint:x}, forbids=0x{:x})",
                            tracked.req.tool_name, meta.forbids_taint
                        );
                        self.reject_and_finalize_async(
                            tracked,
                            0,
                            msg,
                            Some("taint_blocked".into()),
                            replay_journal,
                        );
                        settled_inline = true;
                        continue;
                    }
                }

                // Handle parked ApprovalGate BEFORE occupying a `max_in_flight` slot or submitting!
                if tracked.requires_approval && replay_ctx.is_none() {
                    let req = ApprovalRequest {
                        approval_id: tracked.req.call_id,
                        call_id: tracked.req.call_id,
                        call_seq: tracked.req.call_seq,
                        run_generation,
                        tool: tracked.req.tool_name.clone(),
                        effect_class: tracked.req.effect_class,
                        args: tracked.req.args.clone(),
                        requested_args_sha256: tracked.req.requested_args_sha256.clone(),
                        artifact_paths: tracked
                            .req
                            .artifacts
                            .iter()
                            .map(|(p, _)| p.clone())
                            .collect(),
                        taint_mask: self.taint_mask() | tracked.req.input_artifact_taint,
                    };
                    // Suspend turn wall-clock deadline while awaiting human approval!
                    let wait_start = Instant::now();
                    let decision = if let Some(host) = live_host.as_deref_mut()
                        && let Some(dec) =
                            host.request_approval(&req, self.config.approval_timeout, interrupt)
                    {
                        dec
                    } else if let Some(ref resolver) = self.config.approval_resolver {
                        resolver.resolve(&req)
                    } else {
                        ApprovalDecision::Deny("no approval resolver configured".into())
                    };
                    if let Some(dl) = self.vm.deadline() {
                        self.vm.set_deadline(Some(dl + wait_start.elapsed()));
                    }
                    match decision {
                        ApprovalDecision::Deny(reason) => {
                            if let Some(j) = replay_journal {
                                let mut jg = j.lock().unwrap();
                                let (ev_seq, at_tick) = jg.alloc_seq();
                                jg.push(ReplayEvent::ApprovalDecision {
                                    seq: ev_seq,
                                    at_tick,
                                    call_seq: tracked.req.call_seq,
                                    approved: false,
                                    requested_args_sha256: tracked.req.requested_args_sha256.clone(),
                                    effective_args_sha256: tracked.req.requested_args_sha256.clone(),
                                    reason: Some(reason.clone()),
                                });
                            }
                            let err_val = self.vm.make_cap_denied_error(
                                "approval_denied",
                                &tracked.req.tool_name,
                                &reason,
                            );
                            if self
                                .vm
                                .reject_host_promise(&tracked.host_promise, err_val)
                                .is_err()
                            {
                                self.vm
                                    .unpin_host_root(tracked.host_promise.into_host_root());
                            }
                            self.finalize_async_unlocked(
                                tracked.req.call_id,
                                tracked.req.call_seq,
                                false,
                                Some(reason.clone()),
                                0,
                                EffectReceiptStatus::Failed {
                                    error: reason,
                                    cap_denied_reason: Some("approval_denied".into()),
                                },
                            );
                            settled_inline = true;
                            continue;
                        }
                        ApprovalDecision::Approve => {
                            if let Some(j) = replay_journal {
                                let mut jg = j.lock().unwrap();
                                let (ev_seq, at_tick) = jg.alloc_seq();
                                jg.push(ReplayEvent::ApprovalDecision {
                                    seq: ev_seq,
                                    at_tick,
                                    call_seq: tracked.req.call_seq,
                                    approved: true,
                                    requested_args_sha256: tracked.req.requested_args_sha256.clone(),
                                    effective_args_sha256: tracked.req.requested_args_sha256.clone(),
                                    reason: None,
                                });
                            }
                        }
                        ApprovalDecision::ApproveWithArgs(new_args) => {
                            // Reconcile authenticated artifact sidecar paths against new_args AND
                            // zero-TOCTOU re-validate against tool `input_schema`!
                            let rec = crate::tools::dispatch::reconcile_artifacts_for_args(
                                &new_args,
                                &tracked.req.artifacts,
                            );
                            let schema_ok = self.registry.get_meta(&tracked.req.tool_name).map(|m| {
                                validate_json_schema_with_artifacts(
                                    &m.input_schema,
                                    &new_args,
                                    &rec.paths,
                                    false,
                                )
                            });
                            if let Some(Err(msg)) = schema_ok {
                                let err_msg = format!(
                                    "tools.{}: approval override args invalid: {msg}",
                                    tracked.req.tool_name
                                );
                                self.reject_and_finalize_async(
                                    tracked,
                                    0,
                                    err_msg,
                                    None,
                                    replay_journal,
                                );
                                settled_inline = true;
                                continue;
                            }
                            let eff_sha = canonical_args_sha256(&new_args, &rec.digests);
                            tracked.req.args = new_args;
                            tracked.req.artifacts = rec.artifacts;
                            tracked
                                .req
                                .artifact_handle_ids
                                .retain(|(p, _)| rec.paths.contains(p));
                            tracked.req.input_artifact_taint = rec.taint_mask;
                            tracked.req.effective_args_sha256 = eff_sha.clone();
                            if let Some(j) = replay_journal {
                                let mut jg = j.lock().unwrap();
                                let (ev_seq, at_tick) = jg.alloc_seq();
                                jg.push(ReplayEvent::ApprovalDecision {
                                    seq: ev_seq,
                                    at_tick,
                                    call_seq: tracked.req.call_seq,
                                    approved: true,
                                    requested_args_sha256: tracked.req.requested_args_sha256.clone(),
                                    effective_args_sha256: eff_sha,
                                    reason: None,
                                });
                            }
                        }
                    }
                }

                // Re-check `forbids_taint` after approval/override right before live submission!
                if let Some(meta) = self.registry.get_meta(&tracked.req.tool_name)
                    && meta.forbids_taint != 0
                {
                    let combined_taint = self.taint_mask() | tracked.req.input_artifact_taint;
                    if (combined_taint & meta.forbids_taint) != 0 {
                        let msg = format!(
                            "tools.{}: blocked by taint policy (taint=0x{combined_taint:x}, forbids=0x{:x})",
                            tracked.req.tool_name, meta.forbids_taint
                        );
                        self.reject_and_finalize_async(
                            tracked,
                            0,
                            msg,
                            Some("taint_blocked".into()),
                            replay_journal,
                        );
                        settled_inline = true;
                        continue;
                    }
                }

                // Write-ahead intent BEFORE submit (invoke sink AFTER dropping `tool_state` lock)!
                let intent_sink = {
                    let mut st = self.tool_state.lock().unwrap();
                    let entry = crate::replay::EffectLedgerEntry {
                        call_seq: tracked.req.call_seq,
                        idempotency_key: tracked.req.idempotency_key.clone(),
                        tool: tracked.req.tool_name.clone(),
                        effect_class: tracked.req.effect_class,
                        requested_args_sha256: tracked.req.requested_args_sha256.clone(),
                        effective_args_sha256: tracked.req.effective_args_sha256.clone(),
                        is_async: true,
                        status: EffectReceiptStatus::Pending,
                    };
                    let pair = st.effect_sink.clone().map(|s| (s, entry.clone()));
                    st.ledger_entries.push(entry);
                    pair
                };
                if let Some((sink, entry)) = intent_sink {
                    sink.record_intent(&entry);
                }

                let submit_res = if let Some((rhost, _)) = replay_ctx.as_deref_mut() {
                    rhost.submit(tracked.req.clone())
                } else if let Some(host) = live_host.as_deref_mut() {
                    host.submit(tracked.req.clone())
                } else {
                    Err("async tool invoked without an AsyncToolHost attached".into())
                };
                match submit_res {
                    Ok(()) => {
                        in_flight.insert(tracked.req.call_id, tracked);
                    }
                    Err(err_msg) => {
                        self.reject_and_finalize_async(
                            tracked,
                            0,
                            err_msg,
                            None,
                            replay_journal,
                        );
                        settled_inline = true;
                    }
                }
            }
            if settled_inline {
                continue;
            }

            // Decide next causal boundary event:
            // Case A: Offline causal replay mode (`replay_ctx` active).
            if let Some((rhost, replay_artifacts)) = replay_ctx.as_deref_mut() {
                if !in_flight.is_empty() {
                    match rhost.recv_next(None, None) {
                        AsyncWaitStatus::Reply(reply) => {
                            self.apply_async_reply(
                                reply,
                                run_generation,
                                in_flight,
                                replay_journal,
                                Some(replay_artifacts),
                            )?;
                            continue;
                        }
                        AsyncWaitStatus::Timeout => {
                            let Some((tid, fired_ms)) = rhost.take_next_replay_timer() else {
                                return Err(TurnRunErr::Internal(
                                    "replay divergence: missing recorded timer event".into(),
                                ));
                            };
                            let fired = self
                                .driver
                                .fire_one_timer_stepped(
                                    &mut self.vm,
                                    max_clock,
                                    Some((tid, fired_ms)),
                                    interrupt,
                                    pause_handler,
                                )
                                .map_err(TurnRunErr::Vm)?;
                            if !fired {
                                return Err(TurnRunErr::Internal(format!(
                                    "replay divergence: recorded timer #{tid} at {fired_ms}ms did not match live timer"
                                )));
                            }
                            continue;
                        }
                        _ => {}
                    }
                }
                // No in-flight async calls (or next event is timer): require an explicit recorded
                // TimerFire event from the journal (NEVER fire unrecorded timers in replay mode!).
                if self.driver.has_pending_timers() {
                    let target = match rhost.recv_next(None, None) {
                        AsyncWaitStatus::Timeout => rhost.take_next_replay_timer(),
                        _ => None,
                    };
                    let Some((tid, fired_ms)) = target else {
                        return Err(TurnRunErr::Internal(
                            "replay divergence: pending timer had no matching recorded TimerFire event".into(),
                        ));
                    };
                    let fired = self
                        .driver
                        .fire_one_timer_stepped(
                            &mut self.vm,
                            max_clock,
                            Some((tid, fired_ms)),
                            interrupt,
                            pause_handler,
                        )
                        .map_err(TurnRunErr::Vm)?;
                    if !fired {
                        return Err(TurnRunErr::Internal(format!(
                            "replay divergence: recorded timer #{tid} at {fired_ms}ms did not match live timer"
                        )));
                    }
                    continue;
                }
                return Err(TurnRunErr::Internal(
                    "replayed async promise remained pending with no remaining journal events"
                        .into(),
                ));
            }

            // Case B: Live execution!
            // If no async calls are in flight: fast-forward virtual timers with zero wall sleep!
            if in_flight.is_empty() {
                if self.driver.has_pending_timers() {
                    let fired = self
                        .driver
                        .fire_one_timer_stepped(
                            &mut self.vm,
                            max_clock,
                            None,
                            interrupt,
                            pause_handler,
                        )
                        .map_err(TurnRunErr::Vm)?;
                    if fired {
                        continue;
                    }
                }
                return Err(TurnRunErr::Internal(
                    "turn async promise remained pending with no active timers or tools".into(),
                ));
            }

            // Async calls ARE in flight! Check already-due virtual timers first (`due_ms <= now`).
            if let Some((_, due_ms)) = self.driver.next_timer_due_ms()
                && due_ms <= self.driver.now_ms()
                && self
                    .driver
                    .fire_one_timer_stepped(
                        &mut self.vm,
                        max_clock,
                        None,
                        interrupt,
                        pause_handler,
                    )
                    .map_err(TurnRunErr::Vm)?
            {
                continue;
            }

            // Compute wall-bounded wait deadline: `min(turn_deadline, now + (next_timer - virtual_now))`.
            let wall_now = Instant::now();
            let turn_dl = self.vm.deadline();
            let timer_due_opt = self
                .driver
                .next_timer_due_ms()
                .filter(|&(_, due_ms)| due_ms <= max_clock);
            let timer_wall_dl = timer_due_opt.map(|(_, due_ms)| {
                let delta_ms = (due_ms - self.driver.now_ms()).max(0) as u64;
                wall_now + Duration::from_millis(delta_ms)
            });
            let wait_until = match (turn_dl, timer_wall_dl) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            };
            let waiting_for_timer =
                timer_wall_dl.is_some() && (turn_dl.is_none() || timer_wall_dl < turn_dl);

            let Some(host) = live_host.as_deref_mut() else {
                return Err(TurnRunErr::Internal(
                    "in-flight async tools exist without AsyncToolHost".into(),
                ));
            };
            match host.recv_next(wait_until, interrupt) {
                AsyncWaitStatus::Reply(reply) => {
                    // Advance virtual clock by elapsed wall time (clamped to `max_clock`) so
                    // unrelated async replies never reset or starve pending virtual timers!
                    if timer_due_opt.is_some() {
                        let elapsed_ms = wall_now.elapsed().as_millis().min(i64::MAX as u128) as i64;
                        if elapsed_ms > 0 {
                            let cur = self.driver.now_ms();
                            let next = cur.saturating_add(elapsed_ms).min(max_clock);
                            if next > cur {
                                self.driver.set_now_ms(next);
                            }
                        }
                    }
                    self.apply_async_reply(reply, run_generation, in_flight, replay_journal, None)?;
                }
                AsyncWaitStatus::Timeout => {
                    if let Some(dl) = turn_dl
                        && Instant::now() >= dl
                    {
                        self.vm
                            .abandon_paused_turn(Some(StopReason::DeadlineExceeded));
                        return Err(TurnRunErr::Vm(VmError::BudgetExceeded));
                    }
                    if waiting_for_timer {
                        let _ = self
                            .driver
                            .fire_one_timer_stepped(
                                &mut self.vm,
                                max_clock,
                                None,
                                interrupt,
                                pause_handler,
                            )
                            .map_err(TurnRunErr::Vm)?;
                    }
                }
                AsyncWaitStatus::Paused => {
                    if let Some(ih) = interrupt
                        && let Some(handler) = pause_handler.as_deref_mut()
                    {
                        let pause_start = Instant::now();
                        let action = handler.on_pause(Vec::new(), self.vm.fuel_spent(), true);
                        if let Some(dl) = self.vm.deadline() {
                            self.vm.set_deadline(Some(dl + pause_start.elapsed()));
                        }
                        match action {
                            PauseAction::Resume => {
                                if !ih.clear_if_paused() {
                                    self.vm.abandon_paused_turn(Some(StopReason::Interrupted));
                                    return Err(TurnRunErr::Vm(VmError::BudgetExceeded));
                                }
                            }
                            PauseAction::Abort => {
                                ih.request_abort();
                                self.vm.abandon_paused_turn(Some(StopReason::Interrupted));
                                return Err(TurnRunErr::Vm(VmError::BudgetExceeded));
                            }
                        }
                    } else {
                        // Fail closed instead of hot-spinning when paused with no PauseHandler!
                        self.vm.abandon_paused_turn(Some(StopReason::Interrupted));
                        return Err(TurnRunErr::Vm(VmError::BudgetExceeded));
                    }
                }
                AsyncWaitStatus::Interrupted => {
                    self.vm.abandon_paused_turn(Some(StopReason::Interrupted));
                    return Err(TurnRunErr::Vm(VmError::BudgetExceeded));
                }
                AsyncWaitStatus::Closed => {
                    return Err(TurnRunErr::Internal("async tool host channel closed".into()));
                }
            }
        }
    }
}

pub(super) enum TurnRunErr {
    Vm(VmError),
    Rejected(Value),
    Internal(String),
}

