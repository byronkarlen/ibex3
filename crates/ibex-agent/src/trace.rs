//! Opt-in cold-path `TurnTrace`: deterministic `ProfilerSink` hot-loop sampling, guarded
//! `!vm.heap.is_corrupt()` OOM shape census, inert shallow binding `StateDiff`, and canonical
//! redaction-aware `render_turn_report(max_bytes)` (`LLP 0016.003 §2.5`).
//!
//! Zero hot-path instructions and zero fuel-count perturbation whether enabled or disabled.
//!
//! @ref LLP 0016.003#25-opt-in-turntrace-bounded-stop-explanations-_-register--turnreportrendermax_bytes-cratesibex-agentsrctracers — TurnTrace & TurnReport::render

use crate::artifacts::RedactionPolicy;
use crate::sandbox::{AgentLogEntry, AgentTurnReport, SessionBindingSummary};
use ibex_heap::{CellHeader, CellKind, ObjectCell};
use ibex_value::HeapPtr32;
use ibex_vm::inspect_hooks::{
    HeapEdgeKind, HeapEdgeLabel, HeapGraphVisitor, HeapNodeInfo, HeapNodeKind, HeapNodeRef,
    JsBoundaryKind, NativeCallee, ProfilerSink, RawFrame, ResolvedFrame, RootCategory,
};
use ibex_vm::{ConsoleLevel, StopReason, Vm};
use std::collections::{BTreeMap, HashMap};
use std::sync::{Arc, Mutex};
use std::time::Instant;

/// Canonical lowercase string label for [`ConsoleLevel`].
pub(crate) fn console_level_str(level: ConsoleLevel) -> &'static str {
    match level {
        ConsoleLevel::Log => "log",
        ConsoleLevel::Info => "info",
        ConsoleLevel::Warn => "warn",
        ConsoleLevel::Error => "error",
        ConsoleLevel::Debug => "debug",
    }
}

/// One refill-sampled hot-loop frame collected via `ibex_vm::ProfilerSink`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuelHotspot {
    pub fn_name: String,
    pub source_file: String,
    pub line: u32,
    pub col: u32,
    pub samples: u64,
}

/// Top live heap object shape observed in a guarded OOM shape census.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeapShapeSummary {
    pub shape_label: String,
    pub count: usize,
    pub approx_bytes: usize,
}

/// Shallow inert session-binding delta across one turn (`added`, `changed`, `removed`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StateDiff {
    pub added: Vec<String>,
    pub changed: Vec<String>,
    pub removed: Vec<String>,
}

impl StateDiff {
    pub fn is_empty(&self) -> bool {
        self.added.is_empty() && self.changed.is_empty() && self.removed.is_empty()
    }

    pub fn compute(before: &[SessionBindingSummary], after: &[SessionBindingSummary]) -> Self {
        let before_map: BTreeMap<&str, &SessionBindingSummary> =
            before.iter().map(|b| (b.name.as_str(), b)).collect();
        let after_map: BTreeMap<&str, &SessionBindingSummary> =
            after.iter().map(|b| (b.name.as_str(), b)).collect();
        let mut added = Vec::new();
        let mut changed = Vec::new();
        let mut removed = Vec::new();
        for (name, a) in &after_map {
            match before_map.get(name) {
                None => added.push((*name).to_owned()),
                Some(b) if b.summary != a.summary || b.is_const != a.is_const => {
                    changed.push((*name).to_owned());
                }
                _ => {}
            }
        }
        for name in before_map.keys() {
            if !after_map.contains_key(name) {
                removed.push((*name).to_owned());
            }
        }
        Self {
            added,
            changed,
            removed,
        }
    }
}

/// Optional cold-path execution trace attached to [`AgentTurnReport`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TurnTrace {
    pub fuel_hotspots: Vec<FuelHotspot>,
    pub oom_shapes: Vec<HeapShapeSummary>,
    pub state_diff: StateDiff,
    pub retained_in_register: bool,
}

const MAX_PROFILE_ENTRIES: usize = 4096;
const MAX_PROFILE_STR_BYTES: usize = 128;

fn truncate_utf8(s: &str, max_bytes: usize) -> String {
    if s.len() <= max_bytes {
        return s.to_owned();
    }
    let mut end = max_bytes;
    while end > 0 && !s.is_char_boundary(end) {
        end -= 1;
    }
    s[..end].to_owned()
}

#[derive(Default)]
pub struct FuelProfilerSamples {
    counts: HashMap<(u32, u32, u32), u64>,
    resolved_cache: HashMap<(u32, u32, u32), ResolvedFrame>,
    fn_names: HashMap<(u32, u32), (String, String)>,
}

impl FuelProfilerSamples {
    pub fn top_hotspots(
        &self,
        limit: usize,
        redaction: &RedactionPolicy,
        taint_mask: u64,
    ) -> Vec<FuelHotspot> {
        let redact = redaction.redact_trace && redaction.is_tainted(taint_mask);
        let mut entries: Vec<((u32, u32, u32), u64)> =
            self.counts.iter().map(|(&k, &v)| (k, v)).collect();
        entries.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        entries
            .into_iter()
            .take(limit)
            .filter_map(|(k, samples)| {
                let f = self.resolved_cache.get(&k)?;
                let fn_name = if redact && f.fn_name != "<module>" && f.fn_name != "<anonymous>" {
                    "<redacted>".to_owned()
                } else {
                    f.fn_name.clone()
                };
                Some(FuelHotspot {
                    fn_name,
                    source_file: f.source_file.clone(),
                    line: f.line,
                    col: f.col,
                    samples,
                })
            })
            .collect()
    }
}

/// Cold `ProfilerSink` sampling active frames strictly at fuel-slice refill boundaries
/// (`slow.rs:64-66`) — 0 `dispatch.c` edits, 0 fuel-count perturbation.
pub struct AgentFuelProfiler {
    samples: Arc<Mutex<FuelProfilerSamples>>,
}

impl AgentFuelProfiler {
    pub fn new() -> (Self, Arc<Mutex<FuelProfilerSamples>>) {
        let samples = Arc::new(Mutex::new(FuelProfilerSamples::default()));
        (
            Self {
                samples: Arc::clone(&samples),
            },
            samples,
        )
    }
}

impl ProfilerSink for AgentFuelProfiler {
    fn on_js_boundary(
        &mut self,
        vm: &Vm,
        kind: JsBoundaryKind,
        _now: Instant,
        _total_fuel: u64,
    ) {
        if kind != JsBoundaryKind::SliceRefill {
            return;
        }
        let mut raw: Vec<RawFrame> = Vec::with_capacity(8);
        vm.capture_raw_stack(&mut raw);
        let Some(&top) = raw.last() else {
            return;
        };
        let key = (top.mod_id, top.fn_id, top.pc);
        let mut guard = self.samples.lock().unwrap();
        if let Some(cnt) = guard.counts.get_mut(&key) {
            *cnt = cnt.saturating_add(1);
            return;
        }
        if guard.counts.len() >= MAX_PROFILE_ENTRIES {
            return;
        }
        guard.counts.insert(key, 1);
        let mut frame = vm.resolve_frame(top);
        let fn_key = (top.mod_id, top.fn_id);
        if let Some((cached_fn, cached_src)) = guard.fn_names.get(&fn_key) {
            frame.fn_name = cached_fn.clone();
            frame.source_file = cached_src.clone();
        } else {
            frame.fn_name = truncate_utf8(&frame.fn_name, MAX_PROFILE_STR_BYTES);
            frame.source_file = truncate_utf8(&frame.source_file, MAX_PROFILE_STR_BYTES);
            if guard.fn_names.len() < MAX_PROFILE_ENTRIES {
                guard
                    .fn_names
                    .insert(fn_key, (frame.fn_name.clone(), frame.source_file.clone()));
            }
        }
        guard.resolved_cache.insert(key, frame);
    }

    fn on_native_enter(
        &mut self,
        _vm: &Vm,
        _callee: NativeCallee,
        _now: Instant,
        _total_fuel: u64,
    ) {
    }

    fn on_native_exit(
        &mut self,
        _vm: &Vm,
        _callee: NativeCallee,
        _now: Instant,
        _total_fuel: u64,
    ) {
    }

    fn as_any(&self) -> &dyn core::any::Any {
        self
    }

    fn into_any(self: Box<Self>) -> Box<dyn core::any::Any> {
        self
    }
}

struct OomShapeCensusVisitor {
    max_nodes: usize,
    visited: usize,
    objects: Vec<(HeapPtr32, usize)>,
    arrays: (usize, usize),
    strings: (usize, usize),
}

impl HeapGraphVisitor for OomShapeCensusVisitor {
    fn on_node(&mut self, info: HeapNodeInfo) {
        self.visited += 1;
        if self.visited > self.max_nodes {
            return;
        }
        match (info.node_ref, info.kind) {
            (HeapNodeRef::Cell(ptr), HeapNodeKind::Object) => {
                self.objects.push((ptr, info.self_size));
            }
            (_, HeapNodeKind::Array) => {
                self.arrays.0 += 1;
                self.arrays.1 = self.arrays.1.saturating_add(info.self_size);
            }
            (_, HeapNodeKind::String) => {
                self.strings.0 += 1;
                self.strings.1 = self.strings.1.saturating_add(info.self_size);
            }
            _ => {}
        }
    }

    fn on_root_edge(
        &mut self,
        _category: RootCategory,
        _label: HeapEdgeLabel<'_>,
        _target: HeapNodeRef,
    ) {
    }

    fn on_edge(
        &mut self,
        _from: HeapNodeRef,
        _kind: HeapEdgeKind,
        _label: HeapEdgeLabel<'_>,
        _to: HeapNodeRef,
    ) {
    }
}

/// Guarded OOM shape census reusing `Vm::visit_heap_graph(false, ...)` (zero GC allocs).
/// Skips traversal safely whenever `vm.heap.is_corrupt()`.
pub fn capture_oom_shape_census(
    vm: &mut Vm,
    limit: usize,
    redaction: &RedactionPolicy,
    taint_mask: u64,
) -> Vec<HeapShapeSummary> {
    if vm.heap.is_corrupt() {
        return Vec::new();
    }
    let redact = redaction.redact_trace && redaction.is_tainted(taint_mask);
    let mut visitor = OomShapeCensusVisitor {
        max_nodes: 32_768,
        visited: 0,
        objects: Vec::new(),
        arrays: (0, 0),
        strings: (0, 0),
    };
    let _ = vm.visit_heap_graph(false, &mut visitor);

    let mut by_shape: HashMap<u32, (usize, usize)> = HashMap::new();
    for (ptr, size_bytes) in visitor.objects {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object) {
            let sh = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).header.extra };
            let e = by_shape.entry(sh).or_insert((0, 0));
            e.0 += 1;
            e.1 = e.1.saturating_add(size_bytes);
        }
    }

    let mut out: Vec<HeapShapeSummary> = Vec::new();
    for (sh, (count, approx_bytes)) in by_shape {
        if count < 2 {
            continue;
        }
        let shape_label = if redact {
            format!("Object(shape#{sh}, keys=<redacted>)")
        } else if (sh as usize) < vm.shapes.len() {
            let keys: Vec<String> = vm
                .shapes
                .own_keys_in_order(sh)
                .into_iter()
                .take(6)
                .filter_map(|(atom, _)| {
                    if (atom as usize) < vm.roots.atoms.cells.len() {
                        Some(vm.roots.atoms.get_str(atom).to_owned())
                    } else {
                        None
                    }
                })
                .collect();
            if keys.is_empty() {
                "{}".to_owned()
            } else {
                format!("{{{}}}", keys.join(", "))
            }
        } else {
            format!("Object(shape#{sh})")
        };
        out.push(HeapShapeSummary {
            shape_label,
            count,
            approx_bytes,
        });
    }
    if visitor.arrays.0 > 0 {
        out.push(HeapShapeSummary {
            shape_label: "Array".to_owned(),
            count: visitor.arrays.0,
            approx_bytes: visitor.arrays.1,
        });
    }
    if visitor.strings.0 > 0 {
        out.push(HeapShapeSummary {
            shape_label: "String".to_owned(),
            count: visitor.strings.0,
            approx_bytes: visitor.strings.1,
        });
    }
    out.sort_by(|a, b| {
        b.approx_bytes
            .cmp(&a.approx_bytes)
            .then_with(|| b.count.cmp(&a.count))
            .then_with(|| a.shape_label.cmp(&b.shape_label))
    });
    out.truncate(limit);
    out
}

/// Deterministic, redaction-aware, token-budgeted text rendering of an [`AgentTurnReport`].
pub fn render_turn_report(
    report: &AgentTurnReport,
    max_bytes: usize,
    redaction: &RedactionPolicy,
) -> String {
    let max_bytes = max_bytes.max(128);
    let tainted_trace = redaction.redact_trace && redaction.is_tainted(report.taint_mask);
    let mut out = String::new();

    if report.ok {
        out.push_str("STATUS: ok\n");
        if let Some(ref summary) = report.result_summary {
            out.push_str("RESULT: ");
            out.push_str(summary);
            out.push('\n');
        }
        if report
            .trace
            .as_ref()
            .is_some_and(|t| t.retained_in_register)
        {
            out.push_str("REGISTER: full value retained in session as $_\n");
        }
    } else {
        out.push_str("STATUS: error\n");
        if let Some(ref err) = report.error {
            out.push_str("ERROR: ");
            out.push_str(&err.message);
            out.push('\n');
        }
        if let Some(ref hint) = report.hint {
            out.push_str("HINT: ");
            out.push_str(hint);
            out.push('\n');
        }
    }

    if let Some(ref trace) = report.trace {
        if !trace.fuel_hotspots.is_empty() {
            out.push_str("HOT_LOOPS (refill-sampled):\n");
            for h in trace.fuel_hotspots.iter().take(3) {
                out.push_str(&format!(
                    "  - {} ({}:{}:{}) samples={}\n",
                    h.fn_name, h.source_file, h.line, h.col, h.samples
                ));
            }
        }
        if !trace.oom_shapes.is_empty() {
            out.push_str("OOM_SHAPES:\n");
            for s in trace.oom_shapes.iter().take(3) {
                out.push_str(&format!(
                    "  - {} x{} (~{} bytes)\n",
                    s.shape_label, s.count, s.approx_bytes
                ));
            }
        }
        if !trace.state_diff.is_empty() && !tainted_trace {
            let mut parts = Vec::new();
            if !trace.state_diff.added.is_empty() {
                parts.push(format!("+{}", trace.state_diff.added.join(",+")));
            }
            if !trace.state_diff.changed.is_empty() {
                parts.push(format!("~{}", trace.state_diff.changed.join(",~")));
            }
            if !trace.state_diff.removed.is_empty() {
                parts.push(format!("-{}", trace.state_diff.removed.join(",-")));
            }
            out.push_str(&format!("BINDINGS: {}\n", parts.join(" ")));
        }
    }

    if !report.logs.is_empty() {
        out.push_str(&format_head_tail_logs(&report.logs, 4, 4));
    }

    if !report.tool_calls.is_empty() {
        let ok_cnt = report.tool_calls.iter().filter(|c| c.ok).count();
        let staged_cnt = report.tool_calls.iter().filter(|c| c.staged).count();
        out.push_str(&format!(
            "TOOLS: total={} ok={} staged={}\n",
            report.tool_calls.len(),
            ok_cnt,
            staged_cnt
        ));
    }

    if let Some(stop) = report.error.as_ref().and_then(|e| e.stop_context.as_ref())
        && matches!(
            stop.reason,
            StopReason::OutOfFuel | StopReason::NestedOverdraw | StopReason::Oom(_)
        )
    {
        out.push_str(&format!("STOP_REASON: {}\n", stop.reason.as_str()));
    }

    out.push_str(&format!(
        "BUDGET: fuel={} heap={} taint=0x{:x}",
        report.fuel_spent, report.heap_charged_bytes, report.taint_mask
    ));

    if out.len() > max_bytes {
        let suffix = "\n...(truncated)";
        let mut cut = max_bytes.saturating_sub(suffix.len());
        while cut > 0 && !out.is_char_boundary(cut) {
            cut -= 1;
        }
        out.truncate(cut);
        out.push_str(suffix);
    }
    out
}

fn format_head_tail_logs(logs: &[AgentLogEntry], head: usize, tail: usize) -> String {
    let mut out = String::from("LOGS:\n");
    if logs.len() <= head + tail {
        for l in logs {
            out.push_str(&format!("  [{}] {}\n", console_level_str(l.level), l.message));
        }
    } else {
        for l in &logs[..head] {
            out.push_str(&format!("  [{}] {}\n", console_level_str(l.level), l.message));
        }
        let elided = logs.len() - head - tail;
        out.push_str(&format!("  ... ({elided} log lines elided) ...\n"));
        for l in &logs[logs.len() - tail..] {
            out.push_str(&format!("  [{}] {}\n", console_level_str(l.level), l.message));
        }
    }
    out
}
