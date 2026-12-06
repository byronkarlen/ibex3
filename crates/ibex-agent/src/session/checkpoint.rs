//! Fast `Arc<RealmTemplate>` [`Checkpoint`], durable `IBS0` envelope, rollback, reset, and single-`Vm` `fork()`.

use super::*;

/// Fast in-memory checkpoint backed by an immutable `Arc<RealmTemplate>` (~33 µs zero-`mmap`
/// rollback, single-`Vm` fork), plus explicit versioned `to_ibs0_bytes()` / `from_ibs0_bytes()`
/// for trusted durable storage (`LLP 0016.000 §2.5`).
#[derive(Clone)]
pub struct Checkpoint {
    pub(crate) template: Arc<RealmTemplate>,
    pub(crate) max_heap_bytes: usize,
    pub(crate) web_core: WebCoreProfile,
    pub(crate) tool_slots: Vec<(String, CapSlot)>,
    pub(crate) artifact_slots: Vec<(String, CapSlot)>,
    pub(crate) workspace: AgentWorkspace,
    pub(crate) artifact_store: ArtifactStore,
    pub(crate) session_binding_names: BTreeSet<String>,
    pub(crate) taint_mask: u64,
    pub(crate) driver_now_ms: i64,
    pub(crate) driver_initial_ms: i64,
    pub(crate) driver_next_timer_id: u32,
    pub(crate) rng_state: u64,
    pub(crate) base_state_digest: String,
    pub(crate) is_stateful: bool,
}

impl Checkpoint {
    /// Approximate heap bytes captured inside the underlying `RealmTemplate`.
    pub fn template_min_heap_bytes(&self) -> usize {
        self.template.min_heap_bytes()
    }

    pub fn taint_mask(&self) -> u64 {
        self.taint_mask
    }

    pub fn session_binding_names(&self) -> &BTreeSet<String> {
        &self.session_binding_names
    }

    /// Serialize this checkpoint to a versioned trusted durable envelope containing an `IBS0` v10
    /// snapshot plus agent metadata (workspace, binding names, clock, RNG, heap geometry).
    pub fn to_ibs0_bytes(&self) -> Result<Vec<u8>, AgentError> {
        let mut dummy_bindings = Vec::with_capacity(self.tool_slots.len() + self.artifact_slots.len());
        for (_, slot) in self.tool_slots.iter().chain(self.artifact_slots.iter()) {
            dummy_bindings.push((
                *slot,
                Box::new(|_vm: &mut Vm, _slot: CapSlot, _args: &[Value]| Ok(Value::UNDEFINED))
                    as ibex_vm::CapCallback,
            ));
        }
        let cfg = VmConfig {
            max_heap_bytes: self.max_heap_bytes,
            external_natives: agent_external_natives(&self.web_core),
            ..VmConfig::default()
        };
        let (mut vm, _) = Vm::from_template_with_caps(&self.template, cfg, dummy_bindings)?;
        let prelude_slots: Vec<CapSlot> = self
            .tool_slots
            .iter()
            .chain(self.artifact_slots.iter())
            .map(|(_, s)| *s)
            .collect();
        let ibs0 = save_snapshot_with_prelude_caps(&mut vm, &prelude_slots)
            .map_err(|e| AgentError::Snapshot(format!("IBS0 save failed: {e}")))?;

        let mut env = BTreeMap::new();
        env.insert(
            "envelopeVersion".into(),
            JsonValue::Number(CHECKPOINT_ENVELOPE_VERSION as f64),
        );
        env.insert("abiTag".into(), JsonValue::String(AGENT_COMPILER_ABI_TAG.into()));
        env.insert("maxHeapBytes".into(), JsonValue::Number(self.max_heap_bytes as f64));
        env.insert(
            "webCore".into(),
            JsonValue::String(self.web_core.fingerprint()),
        );
        env.insert(
            "taintMaskHex".into(),
            JsonValue::String(format!("0x{:x}", self.taint_mask)),
        );
        env.insert(
            "driverNowMs".into(),
            JsonValue::Number(self.driver_now_ms as f64),
        );
        env.insert(
            "driverInitialMs".into(),
            JsonValue::Number(self.driver_initial_ms as f64),
        );
        env.insert(
            "driverNextTimerId".into(),
            JsonValue::Number(self.driver_next_timer_id as f64),
        );
        env.insert(
            "rngStateHex".into(),
            JsonValue::String(format!("{:016x}", self.rng_state)),
        );
        env.insert("isStateful".into(), JsonValue::Bool(self.is_stateful));
        env.insert(
            "baseStateDigest".into(),
            JsonValue::String(self.base_state_digest.clone()),
        );
        env.insert(
            "bindingNames".into(),
            JsonValue::Array(
                self.session_binding_names
                    .iter()
                    .cloned()
                    .map(JsonValue::String)
                    .collect(),
            ),
        );
        env.insert(
            "toolSlots".into(),
            JsonValue::Array(
                self.tool_slots
                    .iter()
                    .map(|(n, s)| {
                        JsonValue::object([
                            ("name", JsonValue::String(n.clone())),
                            ("index", JsonValue::Number(s.slot as f64)),
                            ("gen", JsonValue::Number(s.generation as f64)),
                        ])
                    })
                    .collect(),
            ),
        );
        env.insert(
            "artifactSlots".into(),
            JsonValue::Array(
                self.artifact_slots
                    .iter()
                    .map(|(n, s)| {
                        JsonValue::object([
                            ("name", JsonValue::String(n.clone())),
                            ("index", JsonValue::Number(s.slot as f64)),
                            ("gen", JsonValue::Number(s.generation as f64)),
                        ])
                    })
                    .collect(),
            ),
        );
        let ws_map: BTreeMap<String, JsonValue> = self
            .workspace
            .to_source_map()
            .into_iter()
            .map(|(k, v)| (k, JsonValue::String(v)))
            .collect();
        env.insert("workspace".into(), JsonValue::Object(ws_map));
        env.insert("ibs0B64".into(), JsonValue::String(base64_encode(&ibs0)));
        Ok(JsonValue::Object(env).to_json_string().into_bytes())
    }

    /// Restore a trusted durable envelope emitted by [`Self::to_ibs0_bytes`] back into a fast
    /// `Arc<RealmTemplate>` [`Checkpoint`].
    pub fn from_ibs0_bytes(
        bytes: &[u8],
        registry: &ToolRegistry,
        config: &AgentSandboxConfig,
    ) -> Result<Self, AgentError> {
        let s = std::str::from_utf8(bytes)
            .map_err(|_| AgentError::Snapshot("checkpoint envelope is not valid UTF-8".into()))?;
        let j = JsonValue::parse(s).map_err(AgentError::Snapshot)?;
        let ver = j
            .get("envelopeVersion")
            .and_then(JsonValue::as_u64)
            .ok_or_else(|| AgentError::Snapshot("missing envelopeVersion".into()))?
            as u32;
        if ver != CHECKPOINT_ENVELOPE_VERSION {
            return Err(AgentError::Snapshot(format!(
                "unsupported checkpoint envelope version {ver}"
            )));
        }
        let abi = j
            .get("abiTag")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| AgentError::Snapshot("checkpoint missing mandatory abiTag".into()))?;
        if abi != AGENT_COMPILER_ABI_TAG {
            return Err(AgentError::Snapshot(format!(
                "checkpoint abiTag mismatch: '{abi}' (expected '{AGENT_COMPILER_ABI_TAG}')"
            )));
        }
        let wc = j
            .get("webCore")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| AgentError::Snapshot("checkpoint missing mandatory webCore".into()))?;
        if wc != config.web_core.fingerprint() {
            return Err(AgentError::Snapshot(format!(
                "checkpoint webCore profile mismatch: '{wc}' (expected '{}')",
                config.web_core.fingerprint()
            )));
        }
        let max_heap_bytes = j
            .get("maxHeapBytes")
            .and_then(JsonValue::as_u64)
            .unwrap_or(config.max_heap_bytes as u64) as usize;
        if max_heap_bytes == 0 || max_heap_bytes > config.max_heap_bytes {
            return Err(AgentError::Snapshot(format!(
                "checkpoint maxHeapBytes ({max_heap_bytes}) exceeds configured limit ({})",
                config.max_heap_bytes
            )));
        }
        let ibs0_b64 = j
            .get("ibs0B64")
            .and_then(JsonValue::as_str)
            .ok_or_else(|| AgentError::Snapshot("missing ibs0B64".into()))?;
        let ibs0 = base64_decode(ibs0_b64, 128 * 1024 * 1024).map_err(AgentError::Snapshot)?;
        let parse_slots = |key: &str, max_count: usize| -> Result<Vec<(String, CapSlot)>, AgentError> {
            let arr = j
                .get(key)
                .and_then(JsonValue::as_array)
                .ok_or_else(|| AgentError::Snapshot(format!("missing {key}")))?;
            if arr.len() > max_count {
                return Err(AgentError::Snapshot(format!(
                    "{key} exceeds maximum slot count ({} > {max_count})",
                    arr.len()
                )));
            }
            let mut out = Vec::with_capacity(arr.len());
            for item in arr {
                let name = item
                    .get("name")
                    .and_then(JsonValue::as_str)
                    .ok_or_else(|| AgentError::Snapshot("slot missing name".into()))?
                    .to_owned();
                let index_u64 = item
                    .get("index")
                    .and_then(JsonValue::as_u64)
                    .ok_or_else(|| AgentError::Snapshot("slot missing index".into()))?;
                let index = u32::try_from(index_u64).map_err(|_| {
                    AgentError::Snapshot(format!("slot index {index_u64} out of u32 range"))
                })?;
                let gen_u64 = item
                    .get("gen")
                    .and_then(JsonValue::as_u64)
                    .ok_or_else(|| AgentError::Snapshot("slot missing gen".into()))?;
                let generation = u32::try_from(gen_u64).map_err(|_| {
                    AgentError::Snapshot(format!("slot gen {gen_u64} out of u32 range"))
                })?;
                if generation == 0 {
                    return Err(AgentError::Snapshot("slot gen must be non-zero".into()));
                }
                out.push((
                    name,
                    CapSlot {
                        slot: index,
                        generation,
                    },
                ));
            }
            Ok(out)
        };
        let tool_slots = parse_slots("toolSlots", 4096)?;
        let artifact_slots = parse_slots("artifactSlots", crate::artifacts::ARTIFACT_CAP_NAMES.len())?;
        let mut seen_art_names = std::collections::HashSet::with_capacity(artifact_slots.len());
        for (name, _) in &artifact_slots {
            if !crate::artifacts::ARTIFACT_CAP_NAMES.contains(&name.as_str()) {
                return Err(AgentError::Snapshot(format!(
                    "unknown artifact cap slot name '{name}'"
                )));
            }
            if !seen_art_names.insert(name.as_str()) {
                return Err(AgentError::Snapshot(format!(
                    "duplicate artifact cap slot name '{name}'"
                )));
            }
        }
        let mut seen_slot_indices =
            std::collections::HashSet::with_capacity(tool_slots.len() + artifact_slots.len());
        for (_, slot) in tool_slots.iter().chain(artifact_slots.iter()) {
            if !seen_slot_indices.insert(slot.slot) {
                return Err(AgentError::Snapshot(format!(
                    "duplicate capability slot index {} across toolSlots/artifactSlots",
                    slot.slot
                )));
            }
        }

        let mut workspace = AgentWorkspace::default();
        if let Some(ws) = j.get("workspace").and_then(JsonValue::as_object) {
            for (k, v) in ws {
                if let Some(src) = v.as_str() {
                    workspace.put_module(k, src).map_err(AgentError::Snapshot)?;
                }
            }
        }
        let mut session_binding_names = BTreeSet::new();
        if let Some(arr) = j.get("bindingNames").and_then(JsonValue::as_array) {
            for v in arr {
                if let Some(name) = v.as_str() {
                    session_binding_names.insert(name.to_owned());
                }
            }
        }
        let taint_mask = crate::replay::parse_hex_u64(
            j.get("taintMaskHex")
                .and_then(JsonValue::as_str)
                .unwrap_or("0x0"),
        )
        .map_err(AgentError::Snapshot)?;
        let rng_state = j
            .get("rngStateHex")
            .and_then(JsonValue::as_str)
            .and_then(|h| u64::from_str_radix(h, 16).ok())
            .unwrap_or(config.seed);

        let dummy_state = Arc::new(Mutex::new(ToolRuntimeState::new(Arc::new(
            TaskBudget::default(),
        ))));
        let mut dummy_bindings = registry
            .rebind_callbacks(&tool_slots, Arc::clone(&dummy_state))
            .map_err(AgentError::Snapshot)?;
        for (_, slot) in &artifact_slots {
            dummy_bindings.push((
                *slot,
                Box::new(|_vm: &mut Vm, _slot: CapSlot, _args: &[Value]| Ok(Value::UNDEFINED)),
            ));
        }

        let cfg = VmConfig {
            max_heap_bytes,
            hardened_va_cage: config.hardened_va_cage,
            external_natives: agent_external_natives(&config.web_core),
            ..VmConfig::default()
        };
        let mut vm = restore_snapshot_with_caps(&ibs0, cfg, dummy_bindings)
            .map_err(|e| AgentError::Snapshot(format!("IBS0 restore failed: {e}")))?;
        let _ = crate::artifacts::recover_artifact_brand(&mut vm).map_err(AgentError::Snapshot)?;
        let all_slots: Vec<CapSlot> = tool_slots
            .iter()
            .chain(artifact_slots.iter())
            .map(|(_, s)| *s)
            .collect();
        let template = Arc::new(
            vm.capture_realm_template_with_prelude_caps(Value::UNDEFINED, &all_slots)
                .map_err(|e| AgentError::Snapshot(format!("template capture after restore: {e}")))?,
        );
        Ok(Self {
            template,
            max_heap_bytes,
            web_core: config.web_core.clone(),
            tool_slots,
            artifact_slots,
            workspace,
            artifact_store: ArtifactStore::default(),
            session_binding_names,
            taint_mask,
            driver_now_ms: j
                .get("driverNowMs")
                .and_then(JsonValue::as_i64)
                .unwrap_or(config.initial_now_ms),
            driver_initial_ms: j
                .get("driverInitialMs")
                .and_then(JsonValue::as_i64)
                .unwrap_or(config.initial_now_ms),
            driver_next_timer_id: j
                .get("driverNextTimerId")
                .and_then(JsonValue::as_u64)
                .unwrap_or(1) as u32,
            rng_state,
            base_state_digest: j
                .get("baseStateDigest")
                .and_then(JsonValue::as_str)
                .unwrap_or("")
                .to_owned(),
            is_stateful: j
                .get("isStateful")
                .and_then(JsonValue::as_bool)
                .unwrap_or(true),
        })
    }
}


impl AgentSession {
    /// Reset a stateless session's VM back to its clean base `RealmTemplate` (~33 µs, zero `mmap`).
    pub(crate) fn reset_stateless_for_fresh_turn(&mut self) -> Result<(), AgentError> {
        self.driver.clear_timers(&mut self.vm);
        self.driver
            .restore_state(self.config.initial_now_ms, self.config.initial_now_ms, 1);
        let seed = if self.config.seed == 0 {
            DEFAULT_SEED_NONZERO
        } else {
            self.config.seed
        };
        self.rng_state.store(seed, Ordering::Relaxed);
        self.session_binding_names.clear();
        self.artifact_store.lock().unwrap().clear();
        {
            let mut st = self.tool_state.lock().unwrap();
            st.clear_slab_cache();
            // Reset per-turn TaskBudget so isolated `AgentSandbox::eval` turns never leak quota.
            st.task_budget = Arc::new(TaskBudget::default());
        }
        self.reset_vm_to_template(&Arc::clone(&self.base_template), true)
    }

    /// Reset this session back to its clean initial boot state (preserving monotonic `TaskBudget`
    /// and monotonic `run_generation`/`turn_epoch`, clearing session bindings, artifacts, and heap state).
    pub fn reset(&mut self) -> Result<(), AgentError> {
        self.driver.clear_timers(&mut self.vm);
        self.driver
            .restore_state(self.config.initial_now_ms, self.config.initial_now_ms, 1);
        let seed = if self.config.seed == 0 {
            DEFAULT_SEED_NONZERO
        } else {
            self.config.seed
        };
        self.rng_state.store(seed, Ordering::Relaxed);
        self.session_binding_names.clear();
        self.artifact_store.lock().unwrap().clear();
        {
            let mut st = self.tool_state.lock().unwrap();
            st.run_generation = st.run_generation.saturating_add(1);
            st.turn_epoch = st.turn_epoch.saturating_add(1);
            st.clear_slab_cache();
        }
        self.reset_vm_to_template(&Arc::clone(&self.base_template), false)
    }

    /// Fast worker-reuse reset for an independent `AgentPool` speculative branch (sets exact
    /// branch checkpoint taint/budget/identity rather than latching prior unrelated branch taint!).
    pub(crate) fn rebind_for_pool_branch(
        &mut self,
        ckpt: &Checkpoint,
        session_id: String,
        fuel_budget: u64,
        task_budget: Arc<TaskBudget>,
    ) -> Result<(), AgentError> {
        self.driver.clear_timers(&mut self.vm);
        self.driver.restore_state(
            ckpt.driver_now_ms,
            ckpt.driver_initial_ms,
            ckpt.driver_next_timer_id,
        );
        self.rng_state.store(ckpt.rng_state.max(1), Ordering::Relaxed);
        self.workspace = ckpt.workspace.clone();
        *self.artifact_store.lock().unwrap() = ckpt.artifact_store.clone();
        self.session_binding_names = ckpt.session_binding_names.clone();
        self.config.session_id = session_id.clone();
        self.config.fuel_budget = fuel_budget;
        {
            let mut st = self.tool_state.lock().unwrap();
            st.session_id = session_id;
            st.task_budget = task_budget;
            st.taint_mask = ckpt.taint_mask;
            st.run_generation = st.run_generation.saturating_add(1);
            st.turn_epoch = st.turn_epoch.saturating_add(1);
            st.clear_slab_cache();
        }
        self.reset_vm_to_template(&ckpt.template, false)
    }

    fn reset_vm_to_template(
        &mut self,
        tmpl: &Arc<RealmTemplate>,
        clear_taint: bool,
    ) -> Result<(), AgentError> {
        let bindings = self.build_all_cap_bindings()?;
        let ok_inplace = if self.vm.heap.is_corrupt() {
            false
        } else {
            self.vm.reset_from_template_with_caps(tmpl, bindings).is_ok()
        };
        if !ok_inplace {
            // Transactional shell replacement on corrupt heap or failed in-place reset!
            let fresh_bindings = self.build_all_cap_bindings()?;
            let cfg = VmConfig {
                max_heap_bytes: self.config.max_heap_bytes,
                hardened_va_cage: self.config.hardened_va_cage,
                fuel_budget: u64::MAX,
                host_env: build_host_env(
                    &self.driver,
                    &self.config,
                    Arc::clone(&self.rng_state),
                    None,
                    None,
                    self.custom_rng.clone(),
                ),
                external_natives: agent_external_natives(&self.config.web_core),
                ..VmConfig::default()
            };
            let (fresh_vm, _) = Vm::from_template_with_caps(tmpl, cfg, fresh_bindings)?;
            self.vm = fresh_vm;
        }
        let brand = recover_artifact_brand(&mut self.vm).map_err(AgentError::Snapshot)?;
        self.artifact_brand = brand;
        let mut st = self.tool_state.lock().unwrap();
        st.artifact_brand = Some(brand);
        st.clear_slab_cache();
        if clear_taint {
            st.taint_mask = 0;
        }
        Ok(())
    }

    fn build_all_cap_bindings(&self) -> Result<Vec<(CapSlot, ibex_vm::CapCallback)>, AgentError> {
        let mut bindings = self
            .registry
            .rebind_callbacks(&self.tool_slots, Arc::clone(&self.tool_state))
            .map_err(AgentError::Snapshot)?;
        bindings.extend(rebind_artifact_callbacks(
            &self.artifact_slots,
            self.artifact_brand,
            Arc::clone(&self.artifact_store),
            Arc::clone(&self.tool_state),
        ));
        Ok(bindings)
    }

    /// Capture a fast quiescent `Arc<RealmTemplate>` [`Checkpoint`] (~100 µs on boot heaps).
    pub fn checkpoint(&mut self) -> Result<Checkpoint, AgentError> {
        if self.vm.heap.is_corrupt() {
            return Err(AgentError::NotQuiescent("VM heap is corrupt".into()));
        }
        if !self.vm.roots.microtasks.is_empty() {
            return Err(AgentError::NotQuiescent(
                "VM has pending microtasks; drain or finish turn before checkpoint".into(),
            ));
        }
        if self.driver.has_pending_timers() {
            return Err(AgentError::NotQuiescent(
                "TurnDriver has active timers; clear or complete timers before checkpoint".into(),
            ));
        }
        if !self.vm.abort_hooks.is_empty() {
            return Err(AgentError::NotQuiescent(
                "VM has active abort hooks / open native resources (e.g. unclosed CompressionStream)"
                    .into(),
            ));
        }
        if !self.tool_state.lock().unwrap().queued_async_calls.is_empty() {
            return Err(AgentError::NotQuiescent(
                "session has pending async tool calls".into(),
            ));
        }

        let all_slots: Vec<CapSlot> = self
            .tool_slots
            .iter()
            .chain(self.artifact_slots.iter())
            .map(|(_, s)| *s)
            .collect();
        let template = Arc::new(
            self.vm
                .capture_realm_template_with_prelude_caps(Value::UNDEFINED, &all_slots)
                .map_err(|e| AgentError::Snapshot(format!("checkpoint capture failed: {e}")))?,
        );
        let (now_ms, initial_ms, next_tid) = self.driver.state_snapshot();
        let taint = self.tool_state.lock().unwrap().taint_mask;
        let arts = self.artifact_store.lock().unwrap().clone();
        Ok(Checkpoint {
            template,
            max_heap_bytes: self.config.max_heap_bytes,
            web_core: self.config.web_core.clone(),
            tool_slots: self.tool_slots.clone(),
            artifact_slots: self.artifact_slots.clone(),
            workspace: self.workspace.clone(),
            artifact_store: arts,
            session_binding_names: self.session_binding_names.clone(),
            taint_mask: taint,
            driver_now_ms: now_ms,
            driver_initial_ms: initial_ms,
            driver_next_timer_id: next_tid,
            rng_state: self.rng_state.load(Ordering::Relaxed),
            base_state_digest: self.compute_base_state_digest(),
            is_stateful: self.stateful_session,
        })
    }

    /// Transactionally roll back heap & workspace to `ckpt` (~33 µs zero-`mmap`), strictly
    /// preserving monotonic lineage safety: `taint_mask` is OR-ed (never lowered!), `turn_epoch`
    /// and `run_generation` advance monotonically, and `TaskBudget` is never refunded!
    pub fn rollback(&mut self, ckpt: &Checkpoint) -> Result<(), AgentError> {
        self.driver.clear_timers(&mut self.vm);
        self.driver.restore_state(
            ckpt.driver_now_ms,
            ckpt.driver_initial_ms,
            ckpt.driver_next_timer_id,
        );
        self.rng_state.store(ckpt.rng_state.max(1), Ordering::Relaxed);
        self.workspace = ckpt.workspace.clone();
        *self.artifact_store.lock().unwrap() = ckpt.artifact_store.clone();
        self.session_binding_names = ckpt.session_binding_names.clone();
        {
            let mut st = self.tool_state.lock().unwrap();
            // Monotonic high-water taint & epochs (never launder taint or reuse idempotency keys!).
            st.taint_mask |= ckpt.taint_mask;
            st.run_generation = st.run_generation.saturating_add(1);
            st.turn_epoch = st.turn_epoch.saturating_add(1);
            st.clear_slab_cache();
        }
        self.reset_vm_to_template(&ckpt.template, false)
    }

    /// Adopt a winning branch [`Checkpoint`] (e.g., from `fork_batch`) into this session.
    pub fn adopt_checkpoint(&mut self, ckpt: &Checkpoint) -> Result<(), AgentError> {
        self.rollback(ckpt)
    }

    /// Single-`Vm` fork deriving a distinct `session_id` and per-branch RNG seed so forked
    /// branches never collide on idempotency keys or `randomUUID()` (`LLP 0016.000 §2.5`).
    pub fn fork(&mut self) -> Result<Self, AgentError> {
        let mut ckpt = self.checkpoint()?;
        self.fork_counter = self.fork_counter.saturating_add(1);
        let idx = self.fork_counter;
        let mut child_cfg = self.config.clone();
        child_cfg.session_id = format!("{}#fork-{idx}", self.config.session_id);
        let derived_seed = derive_branch_seed(ckpt.rng_state, &child_cfg.session_id, idx);
        child_cfg.seed = derived_seed;
        ckpt.rng_state = derived_seed;
        let budget = self.task_budget();
        let child = Self::from_checkpoint_inner(
            &ckpt,
            self.registry.clone(),
            child_cfg,
            budget,
            Some(Arc::clone(&self.cache)),
        )?;
        child.tool_state.lock().unwrap().branch_id = format!("fork-{idx}");
        Ok(child)
    }

}
