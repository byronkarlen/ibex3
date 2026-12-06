//! Persistent-realm structural GC retention driver & GC-relocation-invariant
//! `RetainerHistogram` (`LLP 0018.001 §2.3`).
//!
//! Loads the target module ONCE into one persistent live `Vm`, invokes its export repeatedly
//! via `vm.call_value` for `warmup + k + k` turns, runs `collect_major()`, and decides
//! `RETENTION_LEAK` strictly on **user-root reachable graph bytes** (reporting raw
//! `charged_bytes()` / `aux_bytes` growth separately as advisory `RETENTION_AUX_GROWTH`).
//!
//! @ref LLP 0018.001#23-persistent-realm-structural-gc-retention-driver-cratesibex-verifysrcretentionrs — single-load call_value protocol & GC-invariant RetainerHistogram

use crate::report::Finding;
use crate::scenario::CodeSpec;
use crate::world::{TestWorld, compile_persistent_callable};
use crate::verify_rt::{
    FifoSchedulePolicy, JsonValue, PromisePoll, ReplayValue, drive_turn_with_policy, poll_promise,
    with_active_driver_scope,
};
use ibex_value::Value;
use ibex_vm::Vm;
use ibex_vm::inspect_hooks::{
    HeapEdgeKind, HeapEdgeLabel, HeapGraphVisitor, HeapNodeInfo, HeapNodeRef, RootCategory,
};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

/// Configuration for [`check_retention`].
#[derive(Clone, Debug)]
pub struct RetentionConfig {
    /// Warmup iterations run before capturing baseline `H_0` (default `4`).
    pub warmup_turns: usize,
    /// Interval length `k`; runs `k` turns for `H_k` and another `k` turns for `H_2k` (default `16`).
    pub interval_turns: usize,
    /// Maximum allowed user-root byte growth across interval 2 (`H_2k - H_k`, default `0`).
    pub max_growth_bytes: usize,
    /// Maximum number of top growing retainer paths reported in findings (default `8`).
    pub top_paths: usize,
}

impl Default for RetentionConfig {
    fn default() -> Self {
        Self {
            warmup_turns: 4,
            interval_turns: 16,
            max_growth_bytes: 0,
            top_paths: 8,
        }
    }
}

/// Aggregated object count & self-bytes at one canonical GC-relocation-invariant retainer path.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct PathStats {
    pub count: usize,
    pub total_self_bytes: usize,
}

/// Single-snapshot user-root retainer-path histogram invariant across stop-and-copy GC moves.
#[derive(Clone, Debug, Default)]
pub struct RetainerHistogram {
    pub paths: BTreeMap<String, PathStats>,
    pub total_bytes: usize,
    pub total_nodes: usize,
}

/// One growing canonical retainer chain between `H_k` and `H_2k`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GrowingRetainer {
    pub path: String,
    pub delta_count: usize,
    pub delta_bytes: usize,
    pub count_k: usize,
    pub count_2k: usize,
}

/// Structured result of [`check_retention`].
#[derive(Clone, Debug)]
pub struct RetentionReport {
    pub baseline_user_bytes: usize,
    pub user_bytes_k: usize,
    pub user_bytes_2k: usize,
    pub user_growth_2: usize,
    pub baseline_charged_bytes: usize,
    pub charged_bytes_k: usize,
    pub charged_bytes_2k: usize,
    pub aux_growth_2: usize,
    pub growing_retainers: Vec<GrowingRetainer>,
    pub findings: Vec<Finding>,
}

struct GraphSnapshot {
    nodes: HashMap<HeapNodeRef, HeapNodeInfo>,
    root_edges: Vec<(RootCategory, String, HeapNodeRef)>,
    edges: HashMap<HeapNodeRef, Vec<(HeapEdgeKind, String, HeapNodeRef)>>,
}

impl GraphSnapshot {
    fn new() -> Self {
        Self {
            nodes: HashMap::new(),
            root_edges: Vec::new(),
            edges: HashMap::new(),
        }
    }
}

fn format_edge_label(label: &HeapEdgeLabel<'_>) -> String {
    match label {
        HeapEdgeLabel::Index(_) => "[*]".to_owned(),
        HeapEdgeLabel::Name(s) => normalize_label(s),
        HeapEdgeLabel::Owned(s) => normalize_label(s),
    }
}

fn normalize_label(s: &str) -> String {
    if !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) {
        "[*]".to_owned()
    } else if s.starts_with("weakmap_value@0x") {
        // Strip stop-and-copy GC relocation hex addresses from ephemeron edge labels!
        "weakmap_value".to_owned()
    } else {
        s.to_owned()
    }
}

impl HeapGraphVisitor for GraphSnapshot {
    fn on_node(&mut self, info: HeapNodeInfo) {
        self.nodes.insert(info.node_ref, info);
    }

    fn on_root_edge(
        &mut self,
        category: RootCategory,
        label: HeapEdgeLabel<'_>,
        target: HeapNodeRef,
    ) {
        if matches!(
            category,
            RootCategory::Globals
                | RootCategory::HostRoots
                | RootCategory::Handles
                | RootCategory::Microtasks
        ) {
            self.root_edges
                .push((category, format_edge_label(&label), target));
        }
    }

    fn on_edge(
        &mut self,
        from: HeapNodeRef,
        kind: HeapEdgeKind,
        label: HeapEdgeLabel<'_>,
        to: HeapNodeRef,
    ) {
        if kind == HeapEdgeKind::Weak {
            return;
        }
        self.edges
            .entry(from)
            .or_default()
            .push((kind, format_edge_label(&label), to));
    }
}

fn root_cat_prefix(cat: RootCategory) -> &'static str {
    match cat {
        RootCategory::Globals => "Globals",
        RootCategory::HostRoots => "HostRoots",
        RootCategory::Handles => "Handles",
        RootCategory::Microtasks => "Microtasks",
        _ => "Other",
    }
}

impl RetainerHistogram {
    /// Capture a single-snapshot GC-relocation-invariant user-root retainer histogram from `vm`.
    pub fn capture(vm: &mut Vm) -> Result<Self, String> {
        let mut snap = GraphSnapshot::new();
        vm.visit_heap_graph(false, &mut snap)
            .map_err(|e| format!("visit_heap_graph failed: {e}"))?;

        let mut visited: HashSet<HeapNodeRef> = HashSet::new();
        let mut queue: VecDeque<(HeapNodeRef, String, usize)> = VecDeque::new();
        let mut paths: BTreeMap<String, PathStats> = BTreeMap::new();
        let mut total_bytes = 0usize;
        let mut total_nodes = 0usize;

        for (cat, label, target) in &snap.root_edges {
            if !visited.insert(*target) {
                continue;
            }
            let path = if *cat == RootCategory::Globals && label == "globalThis" {
                "Globals".to_owned()
            } else {
                format!("{}.{label}", root_cat_prefix(*cat))
            };
            queue.push_back((*target, path, 0));
        }

        const MAX_PATH_DEPTH: usize = 16;

        while let Some((node_ref, path, depth)) = queue.pop_front() {
            let Some(info) = snap.nodes.get(&node_ref) else {
                continue;
            };
            total_nodes += 1;
            total_bytes = total_bytes.saturating_add(info.self_size);

            let kind_label = match info.kind {
                ibex_vm::inspect_hooks::HeapNodeKind::String => "String",
                _ => info.name.as_str(),
            };
            let key = format!("{path} ({kind_label})");
            let entry = paths.entry(key).or_default();
            entry.count += 1;
            entry.total_self_bytes = entry.total_self_bytes.saturating_add(info.self_size);

            if let Some(out_edges) = snap.edges.get(&node_ref) {
                // Prioritize direct Property / Element / Context edges before Internal / Hidden.
                let mut ordered: Vec<&(HeapEdgeKind, String, HeapNodeRef)> =
                    out_edges.iter().collect();
                ordered.sort_by_key(|(k, _, _)| match k {
                    HeapEdgeKind::Property => 0u8,
                    HeapEdgeKind::Element => 1,
                    HeapEdgeKind::Context => 2,
                    HeapEdgeKind::Shortcut => 3,
                    HeapEdgeKind::Internal => 4,
                    HeapEdgeKind::Hidden => 5,
                    HeapEdgeKind::Weak => 6,
                });
                for (_, edge_label, target) in ordered {
                    if !visited.insert(*target) {
                        continue;
                    }
                    // Collapse transparent internal `ObjectOverflow` backing hops so global and
                    // large-object properties read cleanly as `Globals.cache -> ...`.
                    let target_is_overflow = snap
                        .nodes
                        .get(target)
                        .is_some_and(|n| n.name == "ObjectOverflow");
                    let next_path = if depth >= MAX_PATH_DEPTH {
                        format!("{path} -> ...")
                    } else if target_is_overflow && edge_label == "overflow" {
                        path.clone()
                    } else if path == "Globals" {
                        format!("Globals.{edge_label}")
                    } else if edge_label == "[*]" {
                        format!("{path} -> [*]")
                    } else {
                        format!("{path} -> {edge_label}")
                    };
                    let next_depth = if target_is_overflow && edge_label == "overflow" {
                        depth
                    } else {
                        depth + 1
                    };
                    queue.push_back((*target, next_path, next_depth));
                }
            }
        }

        Ok(Self {
            paths,
            total_bytes,
            total_nodes,
        })
    }

    /// Compute the top shortest growing retainer paths from `prev` (`H_k`) to `self` (`H_2k`).
    pub fn diff_growing(&self, prev: &Self, limit: usize) -> Vec<GrowingRetainer> {
        let mut growing = Vec::new();
        for (path, cur) in &self.paths {
            let old = prev.paths.get(path).copied().unwrap_or_default();
            if cur.total_self_bytes > old.total_self_bytes {
                growing.push(GrowingRetainer {
                    path: path.clone(),
                    delta_count: cur.count.saturating_sub(old.count),
                    delta_bytes: cur.total_self_bytes - old.total_self_bytes,
                    count_k: old.count,
                    count_2k: cur.count,
                });
            }
        }
        // Rank by largest byte delta first, breaking ties by shortest path!
        growing.sort_by(|a, b| {
            b.delta_bytes
                .cmp(&a.delta_bytes)
                .then_with(|| a.path.len().cmp(&b.path.len()))
                .then_with(|| a.path.cmp(&b.path))
        });
        growing.truncate(limit);
        growing
    }
}

/// Run the persistent-realm `warmup + k + k` structural GC retention audit on `world`.
pub fn check_retention(world: &TestWorld, cfg: &RetentionConfig) -> Result<RetentionReport, String> {
    check_retention_with_args(world, cfg, |_turn| match world.code() {
        CodeSpec::Module { args, .. } => args.clone(),
        CodeSpec::AgentSnippet { .. } => Vec::new(),
    })
}

/// Variant of [`check_retention`] allowing per-turn argument synthesis (e.g., distinct keys
/// across turns to distinguish bounded LRU caches from unbounded growth).
pub fn check_retention_with_args(
    world: &TestWorld,
    cfg: &RetentionConfig,
    mut make_args: impl FnMut(usize) -> Vec<ReplayValue>,
) -> Result<RetentionReport, String> {
    let (ibc_bytes, export_name) = if world.code().source().is_empty() {
        match world.code() {
            CodeSpec::Module { export_name, .. } => {
                (world.ibc_bytes().to_vec(), export_name.clone())
            }
            CodeSpec::AgentSnippet { .. } => {
                return Err(
                    "retention check on precompiled .ibc requires an explicit module export (--entry)"
                        .into(),
                );
            }
        }
    } else {
        compile_persistent_callable(world.code())?
    };
    let (mut vm, mut driver, _host_model, tool_state) = world.boot_persistent_vm()?;
    vm.set_fuel_budget(world.host_config().fuel_budget);

    // 1. Load module ONCE and pin the entry export closure as a HostRoot!
    let ns = with_active_driver_scope(&mut vm, &mut driver, |vm| vm.run_module(ibc_bytes))
        .map_err(|e| format!("retention module load failed: {e}"))?;
    let atom = vm
        .try_intern_atom(&export_name)
        .map_err(|_| "OOM interning export name".to_owned())?;
    let callee = ibex_vm::object::get_prop_result(&mut vm, ns, atom, None)
        .map_err(|_| format!("export '{export_name}' missing on module namespace"))?;
    let callee_root = vm.pin_host_root(callee, 0);

    let run_one = |vm: &mut Vm,
                   driver: &mut crate::verify_rt::TurnDriver,
                   turn_idx: usize,
                   args: &[ReplayValue]|
     -> Result<(), String> {
        tool_state
            .lock()
            .unwrap()
            .begin_turn(crate::verify_rt::EffectMode::Allow, false);
        vm.set_fuel_budget(world.host_config().fuel_budget);
        let live_callee = vm
            .read_host_root(&callee_root)
            .ok_or("pinned callee missing")?;
        let call_res = with_active_driver_scope(vm, driver, |vm| {
            let mut scope = vm.root_scope();
            let h_callee = scope.root(live_callee);
            let mut h_args = Vec::with_capacity(args.len());
            for a in args {
                let v = a.to_js(scope.vm())?;
                h_args.push(scope.root(v));
            }
            let c = scope.get(h_callee);
            let js_args: Vec<Value> = h_args.iter().map(|&h| scope.get(h)).collect();
            scope
                .vm()
                .call_value(c, Value::UNDEFINED, &js_args)
                .map_err(|exc| scope.vm().inspect_thrown(exc).format_with_stack())
        })?;
        let is_promise = !matches!(poll_promise(vm, call_res), PromisePoll::NotAPromise(_));
        let top_root = vm.pin_host_root(call_res, 0);
        let drive = if is_promise {
            let mut policy = FifoSchedulePolicy;
            drive_turn_with_policy(vm, driver, Some(&top_root), &mut policy).map(|_| ())
        } else {
            with_active_driver_scope(vm, driver, |vm| vm.drain_microtasks())
        };
        let final_val = vm.read_host_root(&top_root).unwrap_or(Value::UNDEFINED);
        vm.unpin_host_root(top_root);
        drive.map_err(|e| format!("retention turn #{turn_idx} driver error: {e}"))?;
        match poll_promise(vm, final_val) {
            PromisePoll::Rejected(err_v) => {
                vm.mark_promise_rejection_observed(final_val);
                return Err(format!(
                    "retention turn #{turn_idx} rejected: {}",
                    vm.inspect_thrown(err_v).format_with_stack()
                ));
            }
            PromisePoll::Pending => {
                return Err(format!(
                    "retention turn #{turn_idx} promise remained pending after quiescence"
                ));
            }
            PromisePoll::Fulfilled(_) | PromisePoll::NotAPromise(_) => {}
        }
        driver.clear_all(vm);
        Ok(())
    };

    let mut turn_idx = 0usize;
    for _ in 0..cfg.warmup_turns {
        let args = make_args(turn_idx);
        run_one(&mut vm, &mut driver, turn_idx, &args)?;
        turn_idx += 1;
    }
    crate::world::vm_collect_major(&mut vm)
        .map_err(|e| format!("collect_major baseline failed: {e}"))?;
    let h_0 = RetainerHistogram::capture(&mut vm)?;
    let baseline_charged_bytes = vm.heap.charged_bytes();

    for _ in 0..cfg.interval_turns {
        let args = make_args(turn_idx);
        run_one(&mut vm, &mut driver, turn_idx, &args)?;
        turn_idx += 1;
    }
    crate::world::vm_collect_major(&mut vm)
        .map_err(|e| format!("collect_major H_k failed: {e}"))?;
    let h_k = RetainerHistogram::capture(&mut vm)?;
    let charged_bytes_k = vm.heap.charged_bytes();

    for _ in 0..cfg.interval_turns {
        let args = make_args(turn_idx);
        run_one(&mut vm, &mut driver, turn_idx, &args)?;
        turn_idx += 1;
    }
    crate::world::vm_collect_major(&mut vm)
        .map_err(|e| format!("collect_major H_2k failed: {e}"))?;
    let h_2k = RetainerHistogram::capture(&mut vm)?;
    let charged_bytes_2k = vm.heap.charged_bytes();

    vm.unpin_host_root(callee_root);

    let user_growth_2 = h_2k.total_bytes.saturating_sub(h_k.total_bytes);
    let raw_charged_growth_2 = charged_bytes_2k.saturating_sub(charged_bytes_k);
    let aux_growth_2 = raw_charged_growth_2.saturating_sub(user_growth_2);
    let growing_retainers = h_2k.diff_growing(&h_k, cfg.top_paths);

    let mut findings = Vec::new();
    if user_growth_2 > cfg.max_growth_bytes {
        let top_summary = growing_retainers
            .first()
            .map(|r| format!("{} (+{} objects, +{} bytes)", r.path, r.delta_count, r.delta_bytes))
            .unwrap_or_else(|| "unknown retainer".into());
        let chains_json: Vec<JsonValue> = growing_retainers
            .iter()
            .map(|r| {
                JsonValue::object([
                    ("path", JsonValue::String(r.path.clone())),
                    ("deltaCount", JsonValue::Number(r.delta_count as f64)),
                    ("deltaBytes", JsonValue::Number(r.delta_bytes as f64)),
                    ("countK", JsonValue::Number(r.count_k as f64)),
                    ("count2k", JsonValue::Number(r.count_2k as f64)),
                ])
            })
            .collect();
        findings.push(
            Finding::error(
                "retention",
                "RETENTION_LEAK",
                format!(
                    "user-root heap grew by +{user_growth_2} bytes across {} turns (limit {} bytes); top retainer: {top_summary}",
                    cfg.interval_turns, cfg.max_growth_bytes
                ),
            )
            .with_details(JsonValue::object([
                (
                    "baselineUserBytes",
                    JsonValue::Number(h_0.total_bytes as f64),
                ),
                ("userBytesK", JsonValue::Number(h_k.total_bytes as f64)),
                ("userBytes2k", JsonValue::Number(h_2k.total_bytes as f64)),
                ("userGrowth2", JsonValue::Number(user_growth_2 as f64)),
                ("growingRetainers", JsonValue::Array(chains_json)),
            ])),
        );
    }

    if aux_growth_2 > 0 {
        findings.push(
            Finding::info(
                "retention",
                "RETENTION_AUX_GROWTH",
                format!(
                    "immortal atom/shape aux_bytes grew by +{aux_growth_2} bytes across {} turns (reported separately from user-root retention)",
                    cfg.interval_turns
                ),
            )
            .with_details(JsonValue::object([
                ("auxGrowth2", JsonValue::Number(aux_growth_2 as f64)),
                (
                    "chargedBytesK",
                    JsonValue::Number(charged_bytes_k as f64),
                ),
                (
                    "chargedBytes2k",
                    JsonValue::Number(charged_bytes_2k as f64),
                ),
            ])),
        );
    }

    Ok(RetentionReport {
        baseline_user_bytes: h_0.total_bytes,
        user_bytes_k: h_k.total_bytes,
        user_bytes_2k: h_2k.total_bytes,
        user_growth_2,
        baseline_charged_bytes,
        charged_bytes_k,
        charged_bytes_2k,
        aux_growth_2,
        growing_retainers,
        findings,
    })
}
