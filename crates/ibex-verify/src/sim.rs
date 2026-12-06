//! Systematic legal host-schedule explorer & commuting `HostScript` DST driver
//! (`LLP 0018.002 §2.1–§2.2`).
//!
//! Plugs directly into `ibex-agent`'s unified `TurnDriver` `SchedulePolicy` queue — exploring
//! legal `PendingHostPromise` completion orders and tied virtual timers without ever fabricating
//! illegal ECMAScript microtask reorderings — and shrinks failures via `ddmin` on stable
//! `CallKey { tool, occurrence }` vectors.
//!
//! @ref LLP 0018.002#21-commuting-hostscript-stable-keys-for-ddmin — commuting HostScript
//! @ref LLP 0018.002#22-systematic-legal-host-schedule-exploration-cratesibex-verifysrcsimrs — HostScheduleExplorer

use crate::hygiene::{HygieneConfig, check_quiescence};
use crate::protocol::{EffectRule, ProtocolOracle, check_effect_rules};
use crate::report::{Finding, Severity};
use crate::scenario::{HostConfig, WitnessArtifact};
use crate::shrink::ddmin_slice;
use crate::world::{CallKey, FaultKind, TestWorld, TrialOptions, TurnRecord};
use crate::verify_rt::{JsonValue, ReadyPromiseInfo, SchedulePolicy};
use std::collections::{HashMap, VecDeque};

/// Deterministic, commuting host-side schedule & fault script keyed by stable [`CallKey`]s.
#[derive(Clone, Debug)]
pub struct HostScript {
    pub initial_now_ms: i64,
    pub tz_offset_minutes: i32,
    pub rng_seed: u64,
    /// Preferred settlement priority list of `CallKey`s (unlisted promises settle FIFO).
    pub settle_priority: Vec<CallKey>,
    /// Recorded timer IDs chosen when multiple virtual timers shared an exact due timestamp.
    pub tied_timer_choices: Vec<u32>,
    /// Faults keyed by stable `CallKey` — deleting an entry never shifts other tools' indices.
    pub faults: Vec<(CallKey, FaultKind)>,
    /// Optional durable commit cut (1-based) for crash-restart rehearsal.
    pub crash_after_commit: Option<u32>,
}

impl HostScript {
    pub fn from_host_config(cfg: &HostConfig) -> Self {
        Self {
            initial_now_ms: cfg.initial_now_ms,
            tz_offset_minutes: cfg.tz_offset_minutes,
            rng_seed: cfg.rng_seed,
            settle_priority: Vec::new(),
            tied_timer_choices: Vec::new(),
            faults: Vec::new(),
            crash_after_commit: None,
        }
    }
}

/// Exploration strategy for [`HostScheduleExplorer`].
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum ScheduleStrategy {
    /// Exhaustively enumerate all reachable legal settlement permutations up to `max_schedules`.
    Exhaustive,
    /// Deterministic seeded Xoshiro256** random walks over legal settlement orders.
    SeededRandom,
}

/// Configuration for [`HostScheduleExplorer`].
#[derive(Clone, Debug)]
pub struct ScheduleExploreConfig {
    pub strategy: ScheduleStrategy,
    pub max_schedules: usize,
    pub seed: u64,
    pub check_hygiene: bool,
    pub hygiene_config: HygieneConfig,
    pub effect_rules: Vec<EffectRule>,
    pub shrink_budget: usize,
}

impl Default for ScheduleExploreConfig {
    fn default() -> Self {
        Self {
            strategy: ScheduleStrategy::Exhaustive,
            max_schedules: 64,
            seed: 0x517c_c1b7_2722_0a95,
            check_hygiene: true,
            hygiene_config: HygieneConfig::default(),
            effect_rules: Vec::new(),
            shrink_budget: 64,
        }
    }
}

/// Result of running [`HostScheduleExplorer::explore`].
#[derive(Clone, Debug)]
pub struct ScheduleExploreReport {
    pub schedules_explored: usize,
    pub total_fuel: u64,
    pub minimal_script: Option<HostScript>,
    pub findings: Vec<Finding>,
}

/// Deterministic Xoshiro256** PRNG shared across `sim.rs` and `explore.rs` (zero third-party deps).
#[derive(Clone, Debug)]
pub(crate) struct Xoshiro256Ss {
    s: [u64; 4],
}

impl Xoshiro256Ss {
    pub fn from_seed(mut seed: u64) -> Self {
        let mut next_sm = || {
            seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = seed;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        let s = [next_sm(), next_sm(), next_sm(), next_sm()];
        Self { s }
    }

    pub fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;
        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];
        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);
        result
    }

    pub fn next_usize(&mut self, bound: usize) -> usize {
        if bound <= 1 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

/// Maps `ReadyPromiseInfo.seq` monotonically into stable `CallKey { tool, occurrence }` per turn.
#[derive(Default)]
struct SeqToCallKey {
    by_seq: HashMap<u64, CallKey>,
    per_tool_count: HashMap<String, u32>,
}

impl SeqToCallKey {
    fn key_for(&mut self, ready: &[ReadyPromiseInfo], idx: usize) -> CallKey {
        // Assign occurrence numbers in ascending `seq` order so every promise gets a stable key
        // regardless of which order ready promises are inspected.
        let mut unseen: Vec<(u64, String)> = ready
            .iter()
            .filter(|r| !self.by_seq.contains_key(&r.seq))
            .map(|r| (r.seq, r.tool.clone()))
            .collect();
        unseen.sort_by_key(|(seq, _)| *seq);
        for (seq, tool) in unseen {
            let occ = self.per_tool_count.entry(tool.clone()).or_insert(0);
            let cur = *occ;
            *occ = cur.saturating_add(1);
            self.by_seq.insert(seq, CallKey::new(tool, cur));
        }
        self.by_seq[&ready[idx].seq].clone()
    }
}

/// Stateless DFS decision-tree policy exploring all legal promise & tied-timer orderings.
struct DecisionTreePolicy {
    prefix: Vec<usize>,
    step: usize,
    /// Recorded `(step_index, choice_made, branching_factor)` for discovering sibling schedules.
    trace: Vec<(usize, usize, usize)>,
    /// Actual `CallKey` settlement order observed during this run (for building a `HostScript`).
    settled_order: Vec<CallKey>,
    /// Actual tied timer IDs chosen during this run.
    tied_timer_choices: Vec<u32>,
    mapper: SeqToCallKey,
}

impl DecisionTreePolicy {
    fn new(prefix: Vec<usize>) -> Self {
        Self {
            prefix,
            step: 0,
            trace: Vec::new(),
            settled_order: Vec::new(),
            tied_timer_choices: Vec::new(),
            mapper: SeqToCallKey::default(),
        }
    }
}

impl SchedulePolicy for DecisionTreePolicy {
    fn allow_any_inflight_order(&self) -> bool {
        true
    }

    fn pick_promise(&mut self, ready: &[ReadyPromiseInfo]) -> usize {
        let m = ready.len();
        let choice = if m <= 1 {
            0
        } else {
            let idx = if self.step < self.prefix.len() {
                self.prefix[self.step] % m
            } else {
                0
            };
            self.trace.push((self.step, idx, m));
            self.step += 1;
            idx
        };
        let key = self.mapper.key_for(ready, choice);
        self.settled_order.push(key);
        choice
    }

    fn pick_tied_timer(&mut self, tied_timer_ids: &[u32]) -> usize {
        let m = tied_timer_ids.len();
        if m <= 1 {
            return 0;
        }
        let idx = if self.step < self.prefix.len() {
            self.prefix[self.step] % m
        } else {
            0
        };
        self.trace.push((self.step, idx, m));
        self.step += 1;
        self.tied_timer_choices.push(tied_timer_ids[idx]);
        idx
    }
}

struct SeededSchedulePolicy {
    rng: Xoshiro256Ss,
    settled_order: Vec<CallKey>,
    tied_timer_choices: Vec<u32>,
    mapper: SeqToCallKey,
}

impl SeededSchedulePolicy {
    fn new(seed: u64) -> Self {
        Self {
            rng: Xoshiro256Ss::from_seed(seed),
            settled_order: Vec::new(),
            tied_timer_choices: Vec::new(),
            mapper: SeqToCallKey::default(),
        }
    }
}

impl SchedulePolicy for SeededSchedulePolicy {
    fn allow_any_inflight_order(&self) -> bool {
        true
    }

    fn pick_promise(&mut self, ready: &[ReadyPromiseInfo]) -> usize {
        let idx = self.rng.next_usize(ready.len());
        let key = self.mapper.key_for(ready, idx);
        self.settled_order.push(key);
        idx
    }

    fn pick_tied_timer(&mut self, tied_timer_ids: &[u32]) -> usize {
        if tied_timer_ids.len() <= 1 {
            return 0;
        }
        let idx = self.rng.next_usize(tied_timer_ids.len());
        self.tied_timer_choices.push(tied_timer_ids[idx]);
        idx
    }
}

/// Replay a concrete [`HostScript`]'s `settle_priority` and tied-timer choices deterministically.
pub struct ScriptSchedulePolicy {
    priority: Vec<CallKey>,
    timer_choices: VecDeque<u32>,
    mapper: SeqToCallKey,
}

impl ScriptSchedulePolicy {
    pub fn new(priority: Vec<CallKey>) -> Self {
        Self {
            priority,
            timer_choices: VecDeque::new(),
            mapper: SeqToCallKey::default(),
        }
    }

    pub fn with_tied_timers(priority: Vec<CallKey>, tied_timer_choices: Vec<u32>) -> Self {
        Self {
            priority,
            timer_choices: tied_timer_choices.into(),
            mapper: SeqToCallKey::default(),
        }
    }
}

impl SchedulePolicy for ScriptSchedulePolicy {
    fn allow_any_inflight_order(&self) -> bool {
        !self.priority.is_empty()
    }

    fn pick_promise(&mut self, ready: &[ReadyPromiseInfo]) -> usize {
        if ready.is_empty() {
            return 0;
        }
        // Always register every ready promise in `self.mapper` BEFORE early returns so
        // `CallKey` occurrence indices stay aligned with `DecisionTreePolicy`!
        let keys: Vec<CallKey> = (0..ready.len())
            .map(|i| self.mapper.key_for(ready, i))
            .collect();
        if ready.len() <= 1 || self.priority.is_empty() {
            return 0;
        }
        let mut best_idx = 0usize;
        let mut best_key = (usize::MAX, i64::MAX, u64::MAX);
        for (i, key) in keys.iter().enumerate() {
            let rank = self
                .priority
                .iter()
                .position(|k| k == key)
                .unwrap_or(usize::MAX - 1);
            let tuple = (rank, ready[i].ready_at_ms, ready[i].seq);
            if tuple < best_key {
                best_key = tuple;
                best_idx = i;
            }
        }
        best_idx
    }

    fn pick_tied_timer(&mut self, tied_timer_ids: &[u32]) -> usize {
        if tied_timer_ids.len() <= 1 {
            return 0;
        }
        if let Some(desired) = self.timer_choices.pop_front()
            && let Some(pos) = tied_timer_ids.iter().position(|&id| id == desired)
        {
            return pos;
        }
        0
    }
}

/// Execute a single concrete [`HostScript`] against `world`.
pub fn run_host_script(world: &TestWorld, script: &HostScript) -> Result<TurnRecord, String> {
    let mut cfg = world.host_config().clone();
    cfg.initial_now_ms = script.initial_now_ms;
    cfg.tz_offset_minutes = script.tz_offset_minutes;
    cfg.rng_seed = script.rng_seed;
    let mut faults = HashMap::new();
    for (k, v) in &script.faults {
        faults.insert(k.clone(), v.clone());
    }
    let opts = TrialOptions {
        host_config: Some(cfg),
        faults,
        crash_after_commit: script.crash_after_commit,
        ..TrialOptions::default()
    };
    let mut policy = ScriptSchedulePolicy::with_tied_timers(
        script.settle_priority.clone(),
        script.tied_timer_choices.clone(),
    );
    world.run_trial_with_options(opts, &mut policy)
}

/// Optional domain invariant predicate checked on each explored schedule's [`TurnRecord`].
pub type ScheduleInvariantFn<'a> = &'a dyn Fn(&TurnRecord) -> Result<(), String>;

/// Systematic legal host-schedule explorer (`LLP 0018.002 §2.2`).
pub struct HostScheduleExplorer;

impl HostScheduleExplorer {
    /// Explore legal `PendingHostPromise` and tied-timer schedules on `world`, evaluating
    /// quiescence, `effect_rules`, optional `oracles`, and an optional domain `invariant`.
    /// On first failure, shrinks the failing [`HostScript`] via `ddmin` into a minimal witness.
    pub fn explore(
        world: &TestWorld,
        cfg: &ScheduleExploreConfig,
        oracles: &[&dyn ProtocolOracle],
        invariant: Option<ScheduleInvariantFn<'_>>,
    ) -> Result<ScheduleExploreReport, String> {
        let mut explored = 0usize;
        let mut total_fuel = 0u64;

        let eval_record = |rec: &TurnRecord| -> Vec<Finding> {
            let mut fs = Vec::new();
            if !rec.report.ok {
                let err_msg = rec
                    .report
                    .error
                    .as_ref()
                    .map(|e| e.summary())
                    .unwrap_or_else(|| "turn failed".into());
                fs.push(Finding::error(
                    "sim",
                    "SIM_TURN_FAILED",
                    format!("turn failed under explored host schedule: {err_msg}"),
                ));
            }
            if cfg.check_hygiene {
                fs.extend(check_quiescence(rec, &cfg.hygiene_config));
            }
            fs.extend(check_effect_rules(rec, &cfg.effect_rules));
            for oracle in oracles {
                fs.extend(oracle.check_trace(rec));
            }
            if let Some(inv) = invariant
                && let Err(msg) = inv(rec)
            {
                fs.push(Finding::error(
                    "sim",
                    "SIM_INVARIANT_VIOLATED",
                    format!("domain invariant violated under explored schedule: {msg}"),
                ));
            }
            fs
        };

        let mut failing: Option<(HostScript, TurnRecord, Vec<Finding>)> = None;

        match cfg.strategy {
            ScheduleStrategy::Exhaustive => {
                let mut frontier: VecDeque<Vec<usize>> = VecDeque::new();
                frontier.push_back(Vec::new());

                while let Some(prefix) = frontier.pop_front() {
                    if explored >= cfg.max_schedules {
                        break;
                    }
                    let mut policy = DecisionTreePolicy::new(prefix.clone());
                    let rec = world.run_trial_with_options(TrialOptions::default(), &mut policy)?;
                    explored += 1;
                    total_fuel = total_fuel.saturating_add(rec.report.fuel_spent);

                    // Discover unexplored sibling branches after `prefix.len()`.
                    let mut chosen: Vec<usize> = Vec::with_capacity(policy.trace.len());
                    for &(step_idx, choice, branch_factor) in &policy.trace {
                        if step_idx >= prefix.len() {
                            for alt in 1..branch_factor {
                                let mut next_prefix = chosen.clone();
                                next_prefix.push(alt);
                                frontier.push_back(next_prefix);
                            }
                        }
                        chosen.push(choice);
                    }

                    let fs = eval_record(&rec);
                    if fs.iter().any(|f| f.severity == Severity::Error) {
                        let mut script = HostScript::from_host_config(world.host_config());
                        script.settle_priority = policy.settled_order;
                        script.tied_timer_choices = policy.tied_timer_choices;
                        failing = Some((script, rec, fs));
                        break;
                    }
                }
            }
            ScheduleStrategy::SeededRandom => {
                let mut master = Xoshiro256Ss::from_seed(cfg.seed);
                for _ in 0..cfg.max_schedules {
                    let walk_seed = master.next_u64();
                    let mut policy = SeededSchedulePolicy::new(walk_seed);
                    let rec = world.run_trial_with_options(TrialOptions::default(), &mut policy)?;
                    explored += 1;
                    total_fuel = total_fuel.saturating_add(rec.report.fuel_spent);

                    let fs = eval_record(&rec);
                    if fs.iter().any(|f| f.severity == Severity::Error) {
                        let mut script = HostScript::from_host_config(world.host_config());
                        script.settle_priority = policy.settled_order;
                        script.tied_timer_choices = policy.tied_timer_choices;
                        failing = Some((script, rec, fs));
                        break;
                    }
                }
            }
        }

        if let Some((mut script, mut rec, mut findings)) = failing {
            // Shrink settle_priority via commuting CallKey `ddmin`!
            if script.settle_priority.len() > 1 && cfg.shrink_budget > 0 {
                let base_script = script.clone();
                let shrunk = ddmin_slice(&script.settle_priority, cfg.shrink_budget, |cand| {
                    let mut trial_script = base_script.clone();
                    trial_script.settle_priority = cand.to_vec();
                    match run_host_script(world, &trial_script) {
                        Ok(r) => eval_record(&r)
                            .iter()
                            .any(|f| f.severity == Severity::Error),
                        Err(_) => false,
                    }
                });
                script.settle_priority = shrunk;
                if let Ok(r_min) = run_host_script(world, &script) {
                    let fs_min = eval_record(&r_min);
                    if fs_min.iter().any(|f| f.severity == Severity::Error) {
                        rec = r_min;
                        findings = fs_min;
                    }
                }
            }

            let witness = WitnessArtifact {
                scenario: world.scenario(),
                journal: rec.journal.clone(),
                expect: None,
            };
            let priority_json: Vec<JsonValue> = script
                .settle_priority
                .iter()
                .map(|k| JsonValue::String(format!("{}#{}", k.tool, k.occurrence)))
                .collect();
            if let Some(first_err) = findings.iter_mut().find(|f| f.severity == Severity::Error) {
                first_err.witness = Some(witness);
                if let JsonValue::Object(ref mut map) = first_err.details {
                    map.insert(
                        "minimalSettlePriority".into(),
                        JsonValue::Array(priority_json),
                    );
                }
            }
            return Ok(ScheduleExploreReport {
                schedules_explored: explored,
                total_fuel,
                minimal_script: Some(script),
                findings,
            });
        }

        Ok(ScheduleExploreReport {
            schedules_explored: explored,
            total_fuel,
            minimal_script: None,
            findings: Vec::new(),
        })
    }
}
