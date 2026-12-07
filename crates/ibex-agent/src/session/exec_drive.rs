//! Stepped async/approval/pause/replay settlement driver for [`AgentSession`].

use super::TurnRunErr;
use super::super::*;

impl AgentSession {
    /// Core unified macrotask-boundary driver handling:
    /// - queued async tool dispatch up to `max_in_flight`,
    /// - `ApprovalGate` parking with suspended turn deadline & zero-TOCTOU `ApproveWithArgs`,
    /// - unambiguous wall-bounded virtual-timer vs in-flight-tool race,
    /// - causal offline replay via `ReplayAsyncHost`,
    /// - stepped `InterruptHandle::Pause` while waiting on host replies.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn drive_value_to_settlement<'h>(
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
