//! Offline causal v2 [`ReplayBundle`] playback engine (`LLP 0016.002 §2.2`).
//!
//! Implemented cleanly as a stub [`ToolRegistry`] + journal-fed [`AsyncToolHost`] cursor rather
//! than a special-case branch inside `sandbox.rs`:
//! - Verifies `base_state_digest`, `CapInvoke (tool, requested_args_sha256)`, and full journal
//!   consumption (`ReplayDivergence`).
//! - Delivers `PromiseSettle` via real `create_host_promise` + `resolve_host_promise` /
//!   `reject_host_promise` + `drain_microtasks_with_pause` and `TimerFire` in exact recorded
//!   causal order with ZERO wall-clock reads and ZERO live tool calls!
//!
//! @ref LLP 0016.002#22-causal-event-journal-replay-v2-cratesibex-agentsrcreplayrs-srcreplay_execrs — offline causal replay engine

use crate::artifacts::ArtifactStore;
use crate::driver::{
    AsyncCallError, AsyncCallReply, AsyncCallRequest, AsyncReturnPayload, AsyncToolHost,
    AsyncWaitStatus,
};
use crate::json::JsonValue;
use crate::replay::{
    REPLAY_FORMAT_VERSION, ReplayBundle, ReplayDivergence, ReplayEvent, ReplayPayload, ReplayValue,
    canonical_args_sha256,
};
use crate::sandbox::{AgentError, AgentSandboxConfig, AgentTurnReport, ReplayLimits, TurnOptions};
use crate::session::{AgentSession, Checkpoint};
use crate::tools::{
    TaskBudget, ToolError, ToolMeta, ToolOutcome, ToolRegistry, materialize_replay_payload,
};
use ibex_seam::handle::OpaqueHandleBrand;
use ibex_vm::InterruptHandle;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::sync::{Arc, Mutex};
use std::time::Instant;

struct ReplayCursorState {
    /// Expected `CapInvoke` events in call order.
    invokes: VecDeque<CapInvokeExpect>,
    /// Recorded `SyncCapReturn` keyed by `call_seq`.
    sync_returns: HashMap<u64, SyncReturnRecord>,
    /// Ordered causal macrotask boundary events (`PromiseSettle` and `TimerFire`).
    causal_steps: VecDeque<CausalStep>,
    /// Recorded `RngDraw` words in order.
    rng_words: VecDeque<u64>,
    /// Mapping from recorded `call_seq` -> live replay `call_id` (for async settlements).
    call_seq_to_id: HashMap<u64, (u64, u64)>,
    /// Content-addressed artifact payloads from the bundle.
    artifacts: BTreeMap<String, Vec<u8>>,
    /// First divergence encountered during replay.
    divergence: Option<ReplayDivergence>,
}

struct CapInvokeExpect {
    call_seq: u64,
    tool: String,
    requested_args_sha256: String,
}

struct SyncReturnRecord {
    ok: bool,
    payload: ReplayPayload,
    error: Option<String>,
    cap_denied_reason: Option<String>,
    taint_bits: u64,
}

enum CausalStep {
    PromiseSettle {
        call_seq: u64,
        fulfilled: bool,
        payload: ReplayPayload,
        error: Option<String>,
        cap_denied_reason: Option<String>,
        taint_bits: u64,
    },
    TimerFire {
        timer_id: u32,
        fired_at_ms: i64,
    },
}

impl ReplayCursorState {
    fn from_bundle(bundle: &ReplayBundle) -> Self {
        let mut invokes = VecDeque::new();
        let mut sync_returns = HashMap::new();
        let mut causal_steps = VecDeque::new();
        let mut rng_words = VecDeque::new();
        for ev in &bundle.events {
            match ev {
                ReplayEvent::CapInvoke {
                    call_seq,
                    tool,
                    requested_args_sha256,
                    ..
                } => {
                    invokes.push_back(CapInvokeExpect {
                        call_seq: *call_seq,
                        tool: tool.clone(),
                        requested_args_sha256: requested_args_sha256.clone(),
                    });
                }
                ReplayEvent::SyncCapReturn {
                    call_seq,
                    ok,
                    payload,
                    error,
                    cap_denied_reason,
                    taint_bits,
                    ..
                } => {
                    sync_returns.insert(
                        *call_seq,
                        SyncReturnRecord {
                            ok: *ok,
                            payload: payload.clone(),
                            error: error.clone(),
                            cap_denied_reason: cap_denied_reason.clone(),
                            taint_bits: *taint_bits,
                        },
                    );
                }
                ReplayEvent::PromiseSettle {
                    call_seq,
                    fulfilled,
                    payload,
                    error,
                    cap_denied_reason,
                    taint_bits,
                    ..
                } => {
                    causal_steps.push_back(CausalStep::PromiseSettle {
                        call_seq: *call_seq,
                        fulfilled: *fulfilled,
                        payload: payload.clone(),
                        error: error.clone(),
                        cap_denied_reason: cap_denied_reason.clone(),
                        taint_bits: *taint_bits,
                    });
                }
                ReplayEvent::TimerFire {
                    timer_id,
                    fired_at_ms,
                    ..
                } => {
                    causal_steps.push_back(CausalStep::TimerFire {
                        timer_id: *timer_id,
                        fired_at_ms: *fired_at_ms,
                    });
                }
                ReplayEvent::RngDraw { word, .. } => {
                    rng_words.push_back(*word);
                }
                ReplayEvent::ApprovalDecision {
                    call_seq,
                    approved: false,
                    reason,
                    ..
                } => {
                    // Denied async approvals settle inline without a separate PromiseSettle event.
                    if !sync_returns.contains_key(call_seq) {
                        causal_steps.push_back(CausalStep::PromiseSettle {
                            call_seq: *call_seq,
                            fulfilled: false,
                            payload: ReplayPayload::Value(ReplayValue::Undefined),
                            error: reason.clone().or_else(|| Some("approval denied".into())),
                            cap_denied_reason: Some("approval_denied".into()),
                            taint_bits: 0,
                        });
                    }
                }
                ReplayEvent::ApprovalDecision { approved: true, .. }
                | ReplayEvent::StopAtFuel { .. } => {}
            }
        }
        Self {
            invokes,
            sync_returns,
            causal_steps,
            rng_words,
            call_seq_to_id: HashMap::new(),
            artifacts: bundle.artifacts.clone(),
            divergence: None,
        }
    }

    fn verify_and_pop_invoke(
        &mut self,
        tool: &str,
        args_sha256: &str,
    ) -> Result<CapInvokeExpect, ReplayDivergence> {
        let Some(exp) = self.invokes.pop_front() else {
            let div = ReplayDivergence::UnexpectedExtraCall {
                call_seq: 0,
                tool: tool.to_owned(),
            };
            self.divergence.get_or_insert_with(|| div.clone());
            return Err(div);
        };
        if exp.tool != tool || exp.requested_args_sha256 != args_sha256 {
            let div = ReplayDivergence::ToolCallMismatch {
                call_seq: exp.call_seq,
                expected_tool: exp.tool,
                actual_tool: tool.to_owned(),
                expected_args_sha256: exp.requested_args_sha256,
                actual_args_sha256: args_sha256.to_owned(),
            };
            self.divergence.get_or_insert_with(|| div.clone());
            return Err(div);
        }
        Ok(exp)
    }
}

/// Journal-fed [`AsyncToolHost`] delivering recorded `PromiseSettle` events in exact causal order.
pub(crate) struct ReplayAsyncHost {
    cursor: Arc<Mutex<ReplayCursorState>>,
    /// Set by `session.rs` when the next causal step is a `TimerFire` so the driver fires that
    /// exact timer before popping the next `PromiseSettle`!
    pending_timer: Arc<Mutex<Option<(u32, i64)>>>,
}

impl ReplayAsyncHost {
    fn new(cursor: Arc<Mutex<ReplayCursorState>>) -> Self {
        Self {
            cursor,
            pending_timer: Arc::new(Mutex::new(None)),
        }
    }

    pub(crate) fn take_next_replay_timer(&self) -> Option<(u32, i64)> {
        self.pending_timer.lock().unwrap().take()
    }
}

impl AsyncToolHost for ReplayAsyncHost {
    fn submit(&mut self, req: AsyncCallRequest) -> Result<(), String> {
        let mut st = self.cursor.lock().unwrap();
        let exp = st
            .verify_and_pop_invoke(&req.tool_name, &req.requested_args_sha256)
            .map_err(|d| d.to_string())?;
        st.call_seq_to_id
            .insert(exp.call_seq, (req.call_id, req.run_generation));
        Ok(())
    }

    fn recv_next(
        &mut self,
        _wait_until: Option<Instant>,
        _interrupt: Option<&InterruptHandle>,
    ) -> AsyncWaitStatus {
        let mut st = self.cursor.lock().unwrap();
        match st.causal_steps.pop_front() {
            Some(CausalStep::PromiseSettle {
                call_seq,
                fulfilled,
                payload,
                error,
                cap_denied_reason,
                taint_bits,
            }) => {
                let Some((call_id, run_generation)) = st.call_seq_to_id.remove(&call_seq) else {
                    st.divergence
                        .get_or_insert(ReplayDivergence::UnexpectedExtraCall {
                            call_seq,
                            tool: "<unmatched promise_settle>".into(),
                        });
                    return AsyncWaitStatus::Closed;
                };
                let outcome = if fulfilled {
                    Ok(AsyncReturnPayload::Replay(payload))
                } else {
                    Err(AsyncCallError {
                        message: error.unwrap_or_else(|| "replayed promise rejection".into()),
                        cap_denied_reason,
                    })
                };
                AsyncWaitStatus::Reply(AsyncCallReply {
                    call_id,
                    run_generation,
                    outcome,
                    taint_bits,
                })
            }
            Some(CausalStep::TimerFire {
                timer_id,
                fired_at_ms,
            }) => {
                *self.pending_timer.lock().unwrap() = Some((timer_id, fired_at_ms));
                AsyncWaitStatus::Timeout
            }
            None => AsyncWaitStatus::Closed,
        }
    }

    fn cancel(&mut self, _call_id: u64, _reason: &str) {}
}

/// Execute a recorded v2 [`ReplayBundle`] completely offline with zero live tool calls!
pub fn replay_bundle_offline(
    bundle: &ReplayBundle,
    original_registry: &ToolRegistry,
    base_config: &AgentSandboxConfig,
    explicit_checkpoint: Option<&Checkpoint>,
) -> Result<AgentTurnReport, AgentError> {
    replay_bundle_offline_with_limits(
        bundle,
        original_registry,
        base_config,
        explicit_checkpoint,
        ReplayLimits::default(),
    )
}

/// Execute a recorded v2 [`ReplayBundle`] offline with explicit host resource ceilings!
pub fn replay_bundle_offline_with_limits(
    bundle: &ReplayBundle,
    original_registry: &ToolRegistry,
    base_config: &AgentSandboxConfig,
    explicit_checkpoint: Option<&Checkpoint>,
    limits: ReplayLimits,
) -> Result<AgentTurnReport, AgentError> {
    if bundle.format_version != REPLAY_FORMAT_VERSION {
        return Err(AgentError::Replay(format!(
            "unsupported ReplayBundle version {} (expected {REPLAY_FORMAT_VERSION})",
            bundle.format_version
        )));
    }
    if bundle.max_heap_bytes == 0 || bundle.max_heap_bytes > limits.max_heap_bytes {
        return Err(AgentError::Replay(format!(
            "replay max_heap_bytes {} exceeds limit {}",
            bundle.max_heap_bytes, limits.max_heap_bytes
        )));
    }
    if !bundle.engine_abi_tag.is_empty()
        && bundle.engine_abi_tag != crate::snippet::AGENT_COMPILER_ABI_TAG
    {
        return Err(AgentError::Replay(format!(
            "ReplayBundle ABI tag mismatch: '{}' (expected '{}')",
            bundle.engine_abi_tag,
            crate::snippet::AGENT_COMPILER_ABI_TAG
        )));
    }
    if !bundle.source_sha256.is_empty() {
        let actual_src_sha = crate::replay::sha256_hex(bundle.source.as_bytes());
        if actual_src_sha != bundle.source_sha256 {
            return Err(AgentError::Replay(format!(
                "ReplayBundle source_sha256 integrity mismatch (expected {}, actual {actual_src_sha})",
                bundle.source_sha256
            )));
        }
    }

    let cursor = Arc::new(Mutex::new(ReplayCursorState::from_bundle(bundle)));

    // Build stub ToolRegistry matching every registered tool (plus any tool named in journal)
    // with ZERO live handlers!
    let mut stub_registry = ToolRegistry::new();
    let mut seen_tools = std::collections::HashSet::new();
    let brand_holder: Arc<Mutex<Option<OpaqueHandleBrand>>> = Arc::new(Mutex::new(None));
    let store_holder: Arc<Mutex<Option<Arc<Mutex<ArtifactStore>>>>> = Arc::new(Mutex::new(None));

    // Determine which tools are async from both registry metadata and recorded CapInvoke events.
    let mut async_from_journal = std::collections::HashSet::new();
    for ev in &bundle.events {
        if let ReplayEvent::CapInvoke {
            tool, is_async, ..
        } = ev
            && *is_async
        {
            async_from_journal.insert(tool.clone());
        }
    }

    for mut meta in original_registry.metas() {
        seen_tools.insert(meta.name.clone());
        let is_async = meta.is_async || async_from_journal.contains(&meta.name);
        meta.is_async = is_async;
        if is_async {
            stub_registry
                .register_async(meta)
                .map_err(AgentError::Replay)?;
        } else {
            register_replay_sync_stub(
                &mut stub_registry,
                meta,
                Arc::clone(&cursor),
                Arc::clone(&brand_holder),
                Arc::clone(&store_holder),
            )?;
        }
    }
    for ev in &bundle.events {
        if let ReplayEvent::CapInvoke {
            tool,
            effect_class,
            is_async,
            ..
        } = ev
            && seen_tools.insert(tool.clone())
        {
            let mut meta = ToolMeta::new(
                tool.clone(),
                "replayed tool",
                JsonValue::Object(BTreeMap::new()),
            );
            meta.effect = *effect_class;
            meta.is_async = *is_async;
            if *is_async {
                stub_registry
                    .register_async(meta)
                    .map_err(AgentError::Replay)?;
            } else {
                register_replay_sync_stub(
                    &mut stub_registry,
                    meta,
                    Arc::clone(&cursor),
                    Arc::clone(&brand_holder),
                    Arc::clone(&store_holder),
                )?;
            }
        }
    }

    let mut replay_cfg = base_config.clone();
    replay_cfg.is_typescript = bundle.is_typescript;
    replay_cfg.initial_now_ms = bundle.initial_now_ms;
    replay_cfg.tz_offset_minutes = bundle.tz_offset_minutes;
    replay_cfg.seed = bundle.seed;
    replay_cfg.fuel_budget = bundle.fuel_budget.min(limits.max_fuel_budget);
    replay_cfg.max_heap_bytes = bundle.max_heap_bytes.min(limits.max_heap_bytes);
    replay_cfg.timeout = limits.timeout;
    replay_cfg.approval_gate = None;
    replay_cfg.approval_resolver = None;
    replay_cfg.effect_sink = None;
    replay_cfg.web_core.deterministic_crypto_rng = true;

    let mut session = if let Some(ckpt) = explicit_checkpoint {
        AgentSession::from_checkpoint_with_registry(ckpt, stub_registry, replay_cfg)?
    } else if let Some(ref env_bytes) = bundle.base_checkpoint_envelope {
        let blobs: BTreeMap<String, crate::sandbox::ImportBlobAuthority> = bundle
            .artifacts
            .iter()
            .map(|(sha, bytes)| {
                (
                    sha.to_ascii_lowercase(),
                    crate::sandbox::ImportBlobAuthority {
                        bytes: Arc::from(bytes.as_slice()),
                        min_taint_mask: 0,
                        allow_guest_read: true,
                    },
                )
            })
            .collect();
        let ckpt = Checkpoint::from_ibs0_bytes_with_blobs(
            env_bytes,
            &stub_registry,
            &replay_cfg,
            &blobs,
            crate::sandbox::ImportHostAuthority::default(),
        )?;
        AgentSession::from_checkpoint_with_registry(&ckpt, stub_registry, replay_cfg)?
    } else {
        AgentSession::new_with_shared_cache(
            stub_registry,
            replay_cfg,
            Arc::new(TaskBudget::default()),
            Arc::new(Mutex::new(crate::snippet::CompileCache::new(16))),
            bundle.stateful_session,
        )?
    };

    // Restore workspace modules recorded in bundle.
    for (path, src) in &bundle.workspace_modules {
        session.put_module(path, src.clone())?;
    }

    // Verify base_state_digest when present and no explicit external override was supplied.
    if !bundle.base_state_digest.is_empty() && explicit_checkpoint.is_none() && bundle.base_checkpoint_envelope.is_none() {
        let actual_digest = session.compute_base_state_digest();
        if actual_digest != bundle.base_state_digest {
            return Err(AgentError::ReplayDiverged(
                ReplayDivergence::BaseStateMismatch {
                    expected: bundle.base_state_digest.clone(),
                    actual: actual_digest,
                },
            ));
        }
    }

    *brand_holder.lock().unwrap() = Some(session.artifact_brand());
    *store_holder.lock().unwrap() = Some(session.artifact_store());

    // Attach deterministic RNG playback if RngDraw events exist in the journal.
    let has_rng_draws = !cursor.lock().unwrap().rng_words.is_empty();
    if has_rng_draws {
        let rng_cursor = Arc::clone(&cursor);
        session.install_custom_rng(ibex_vm::HostRng::from_next_u64(move || {
            rng_cursor.lock().unwrap().rng_words.pop_front().unwrap_or(0)
        }));
    }

    let mut replay_host = ReplayAsyncHost::new(Arc::clone(&cursor));
    let report = session.eval_replay_internal(
        &bundle.source,
        &bundle.filename,
        &mut replay_host,
        &bundle.artifacts,
        TurnOptions::default(),
    );

    let st = cursor.lock().unwrap();
    if let Some(ref div) = st.divergence {
        return Err(AgentError::ReplayDiverged(div.clone()));
    }
    let remaining = st.invokes.len() + st.causal_steps.len();
    if remaining > 0 {
        return Err(AgentError::ReplayDiverged(
            ReplayDivergence::UnconsumedEvents { remaining },
        ));
    }
    if bundle.final_result.is_some() && report.result_replay != bundle.final_result {
        return Err(AgentError::ReplayDiverged(
            ReplayDivergence::FinalResultMismatch,
        ));
    }
    let actual_err = report.error.as_ref().map(|e| e.message.as_str());
    if bundle.final_error.is_some() && actual_err != bundle.final_error.as_deref() {
        return Err(AgentError::ReplayDiverged(
            ReplayDivergence::FinalResultMismatch,
        ));
    }
    Ok(report)
}

fn register_replay_sync_stub(
    registry: &mut ToolRegistry,
    meta: ToolMeta,
    cursor: Arc<Mutex<ReplayCursorState>>,
    brand_holder: Arc<Mutex<Option<OpaqueHandleBrand>>>,
    store_holder: Arc<Mutex<Option<Arc<Mutex<ArtifactStore>>>>>,
) -> Result<(), AgentError> {
    let tool_name = meta.name.clone();
    let handler: crate::tools::ToolHandlerWithArtifacts =
        Arc::new(move |vm, input| {
            let art_digests: Vec<(String, String)> = input
                .artifacts
                .iter()
                .map(|(p, r)| (p.clone(), r.internal_sha256.clone()))
                .collect();
            let args_sha = canonical_args_sha256(&input.args, &art_digests);
            let mut st = cursor.lock().unwrap();
            let exp = st
                .verify_and_pop_invoke(&tool_name, &args_sha)
                .map_err(|d| ToolError::Failed(d.to_string()))?;
            let Some(ret) = st.sync_returns.remove(&exp.call_seq) else {
                return Err(ToolError::Failed(format!(
                    "replay missing SyncCapReturn for call #{}",
                    exp.call_seq
                )));
            };
            let artifacts_map = st.artifacts.clone();
            drop(st);
            let _ = ret.taint_bits;

            if ret.ok {
                let brand = *brand_holder.lock().unwrap();
                let store = store_holder.lock().unwrap().clone();
                let val = materialize_replay_payload(
                    vm,
                    &ret.payload,
                    brand,
                    store.as_ref(),
                    Some(&artifacts_map),
                )
                .map_err(|e| {
                    if e.contains("missing artifact bytes")
                        && let ReplayPayload::Artifact { ref sha256, .. } = ret.payload
                    {
                        cursor.lock().unwrap().divergence.get_or_insert(
                            ReplayDivergence::MissingArtifact {
                                sha256: sha256.clone(),
                            },
                        );
                    }
                    ToolError::Failed(e)
                })?;
                Ok(ToolOutcome::RawJs(val))
            } else if let Some(reason) = ret.cap_denied_reason {
                Err(ToolError::Denied {
                    reason,
                    message: ret.error.unwrap_or_else(|| "replayed denial".into()),
                })
            } else {
                Err(ToolError::Failed(
                    ret.error.unwrap_or_else(|| "replayed tool error".into()),
                ))
            }
        });
    registry
        .register_with_artifacts(meta, handler)
        .map_err(AgentError::Replay)
}

