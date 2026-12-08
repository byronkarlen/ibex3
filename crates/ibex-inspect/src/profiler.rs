//! Dual-mode profiler for `ibex3`:
//! - **Wall-clock CPU profiler (`.cpuprofile`)**: samples JS stacks via a profiler-owned deadline
//!   without mutating `DEFAULT_FUEL_SLICE`, explicitly measures native/`HostCap` entry-exit
//!   durations, excludes profiler bookkeeping overhead, and emits Chrome DevTools / speedscope
//!   forward-interval `samples` + `timeDeltas` + `endTime`.
//! - **Deterministic fuel profiler (`.folded`)**: weights stacks strictly by deterministic fuel
//!   units for reproducible CI diffs across runs.
//!
//! @ref LLP 0005.004#2-dual-mode-profiler-cratesibex-inspectsrcprofilerrs — dual-mode CPU & fuel profiler

use crate::json_util::write_json_str;
use ibex_vm::Vm;
use ibex_vm::builtins::BuiltinId;
use ibex_vm::inspect_hooks::{JsBoundaryKind, NativeCallee, ProfilerSink, RawFrame, ResolvedFrame};
use std::collections::{BTreeMap, HashMap};
use std::io::{self, BufWriter, Write};
use std::time::{Duration, Instant};

/// Default host-RAM defensive caps for [`Profiler`], preventing untrusted or long-running
/// guest workloads from exhausting host memory while profiling is attached.
pub const DEFAULT_MAX_PROFILER_NODES: usize = 65_536;
pub const DEFAULT_MAX_PROFILER_INTERVALS: usize = 262_144;
pub const DEFAULT_MAX_FUEL_STACKS: usize = 65_536;
pub const DEFAULT_MAX_RESOLVED_CACHE: usize = 65_536;
pub const DEFAULT_MAX_CALL_TARGETS: usize = 65_536;
const MAX_NATIVE_LABEL_CHARS: usize = 256;

/// Configuration for [`Profiler`].
#[derive(Clone, Debug)]
pub struct ProfilerConfig {
    /// Minimum wall-clock interval (in microseconds) between consecutive JS back-edge CPU samples.
    /// Native/host boundaries and frame exits always flush immediately so native/host time is
    /// never misattributed to a neighboring JS loop. Default: `100` µs.
    pub sample_interval_us: u64,
    /// Enable wall-clock `.cpuprofile` recording (default: `true`).
    pub record_cpu: bool,
    /// Enable deterministic `.folded` fuel recording (default: `true`).
    pub record_fuel: bool,
    /// Record direct JS->JS monomorphic `(caller_fn, call_end_pc) -> callee_fn` edges (`LLP 0023`).
    pub record_calls: bool,
    /// Hard ceiling on `.cpuprofile` call-tree nodes (default: `65_536`).
    pub max_nodes: usize,
    /// Hard ceiling on `.cpuprofile` sample intervals (default: `262_144`).
    pub max_intervals: usize,
    /// Hard ceiling on distinct `.folded` fuel stack keys; excess stacks fold into `"(overflow)"`.
    pub max_fuel_stacks: usize,
    /// Hard ceiling on cached `RawFrame -> ResolvedFrame` entries (default: `65_536`).
    pub max_resolved_cache: usize,
    /// Hard ceiling on tracked PGO `(caller_fn, call_end_pc)` call-target entries (default: `65_536`).
    pub max_call_targets: usize,
}

impl Default for ProfilerConfig {
    fn default() -> Self {
        Self {
            sample_interval_us: 100,
            record_cpu: true,
            record_fuel: true,
            record_calls: false,
            max_nodes: DEFAULT_MAX_PROFILER_NODES,
            max_intervals: DEFAULT_MAX_PROFILER_INTERVALS,
            max_fuel_stacks: DEFAULT_MAX_FUEL_STACKS,
            max_resolved_cache: DEFAULT_MAX_RESOLVED_CACHE,
            max_call_targets: DEFAULT_MAX_CALL_TARGETS,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum CallFrameKey {
    Root,
    Js {
        fn_name: String,
        source_file: String,
        line: u32,
        col: u32,
        mod_id: u32,
    },
    Native(String),
}

impl CallFrameKey {
    fn folded_label(&self) -> String {
        let raw = match self {
            Self::Root => "(root)".to_owned(),
            Self::Native(name) => name.clone(),
            Self::Js {
                fn_name,
                source_file,
                line,
                col,
                ..
            } => match (source_file.is_empty(), *line > 0) {
                (false, true) => format!("{fn_name} ({source_file}:{line}:{col})"),
                (false, false) => format!("{fn_name} ({source_file})"),
                (true, true) => format!("{fn_name} (<anonymous>:{line}:{col})"),
                (true, false) => fn_name.clone(),
            },
        };
        sanitize_folded_label(&raw)
    }
}

fn sanitize_folded_label(s: &str) -> String {
    if !s.bytes().any(|b| matches!(b, b'\n' | b'\r' | b';')) {
        return s.to_owned();
    }
    s.chars()
        .map(|c| match c {
            '\n' | '\r' => ' ',
            ';' => ':',
            other => other,
        })
        .collect()
}

struct CallTreeNode {
    /// 1-based Chrome DevTools node ID (`idx + 1`).
    id: u32,
    key: CallFrameKey,
    hit_count: u64,
    children: Vec<u32>,
    children_map: HashMap<CallFrameKey, usize>,
    /// Sub-microsecond residual wall time waiting to reach >= 1 µs.
    pending_ns: u64,
    /// Cumulative exclusive wall nanoseconds attributed to this call-tree node.
    total_self_ns: u64,
}

struct ActiveNative {
    name: String,
    js_depth: usize,
}

/// Forward-interval sample entry: `node_id` ran for `duration_us` microseconds.
#[derive(Copy, Clone)]
struct SampleInterval {
    node_id: u32,
    duration_us: u64,
}

/// Opt-in dual-mode CPU + deterministic fuel profiler implementing [`ProfilerSink`].
pub struct Profiler {
    config: ProfilerConfig,
    sample_interval: Duration,
    last_ts: Instant,
    next_sample_ts: Instant,
    last_fuel: u64,
    pending_js_ns: u64,
    last_js_node_idx: Option<usize>,
    raw_stack_buf: Vec<RawFrame>,
    resolved_cache: HashMap<RawFrame, ResolvedFrame>,
    native_stack: Vec<ActiveNative>,
    nodes: Vec<CallTreeNode>,
    overflow_node_idx: Option<usize>,
    /// Ordered execution intervals `(node_id, duration_us)`. Encoded into Chrome DevTools
    /// forward-interval format (`timeDeltas[0] = 0`, `timeDeltas[i] = intervals[i-1].duration_us`,
    /// `endTime = sum(intervals.duration_us)`) during serialization.
    intervals: Vec<SampleInterval>,
    dropped_intervals: u64,
    fuel_stacks: BTreeMap<String, u64>,
    /// Observed `(caller_fn_id, call_end_pc) -> Some((callee_fn_id, hits))` (or `None` if polymorphic).
    call_targets: BTreeMap<(u32, u32), Option<(u32, u64)>>,
    finalized: bool,
}

impl Profiler {
    /// Create a fresh profiler anchored at `initial_fuel`.
    pub fn new(config: ProfilerConfig, initial_fuel: u64) -> Self {
        let now = Instant::now();
        let sample_interval = Duration::from_micros(config.sample_interval_us);
        let root = CallTreeNode {
            id: 1,
            key: CallFrameKey::Root,
            hit_count: 0,
            children: Vec::new(),
            children_map: HashMap::new(),
            pending_ns: 0,
            total_self_ns: 0,
        };
        Self {
            config,
            sample_interval,
            last_ts: now,
            next_sample_ts: now,
            last_fuel: initial_fuel,
            pending_js_ns: 0,
            last_js_node_idx: None,
            raw_stack_buf: Vec::with_capacity(32),
            resolved_cache: HashMap::with_capacity(64),
            native_stack: Vec::with_capacity(8),
            nodes: vec![root],
            overflow_node_idx: None,
            intervals: Vec::with_capacity(256),
            dropped_intervals: 0,
            fuel_stacks: BTreeMap::new(),
            call_targets: BTreeMap::new(),
            finalized: false,
        }
    }

    /// Attach a new [`Profiler`] to `vm` (without modifying `DEFAULT_FUEL_SLICE`).
    pub fn attach(vm: &mut Vm, config: ProfilerConfig) {
        let initial_fuel = vm.live_fuel_spent();
        vm.set_profiler(Some(Box::new(Self::new(config, initial_fuel))));
    }

    /// Detach and return the active [`Profiler`] from `vm`.
    /// If another custom [`ProfilerSink`] is attached, leaves it intact and returns `None`.
    pub fn detach(vm: &mut Vm) -> Option<Self> {
        let is_self = vm
            .profiler
            .as_deref()
            .is_some_and(|s| s.as_any().is::<Self>());
        if !is_self {
            return None;
        }
        let sink = vm.take_profiler()?;
        sink.into_any().downcast::<Self>().ok().map(|b| *b)
    }

    /// Deterministic fuel table (`folded_stack -> fuel_units`).
    pub fn fuel_stacks(&self) -> &BTreeMap<String, u64> {
        &self.fuel_stacks
    }

    /// Total deterministic fuel recorded across all stacks.
    pub fn total_fuel_recorded(&self) -> u64 {
        self.fuel_stacks.values().copied().sum()
    }

    /// Number of call-tree nodes currently interned (including the synthetic root).
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Number of sample intervals currently retained.
    pub fn interval_count(&self) -> usize {
        self.intervals.len()
    }

    /// Number of sample intervals dropped due to [`ProfilerConfig::max_intervals`].
    pub fn dropped_intervals(&self) -> u64 {
        self.dropped_intervals
    }

    /// Total exclusive wall time (in nanoseconds) attributed to any call frame whose name
    /// satisfies `predicate` (useful for tests and diagnostics).
    pub fn self_ns_matching(&self, predicate: impl Fn(&str) -> bool) -> u64 {
        self.nodes
            .iter()
            .filter(|n| match &n.key {
                CallFrameKey::Root => false,
                CallFrameKey::Native(name) => predicate(name),
                CallFrameKey::Js { fn_name, .. } => predicate(fn_name),
            })
            .map(|n| n.total_self_ns)
            .sum()
    }

    /// Stream deterministic fuel stacks in standard collapsed flamegraph (`.folded`) format.
    pub fn write_folded_fuel(&self, writer: &mut impl Write) -> io::Result<()> {
        let mut w = BufWriter::new(writer);
        for (stack, &fuel) in &self.fuel_stacks {
            if fuel > 0 {
                writeln!(w, "{stack} {fuel}")?;
            }
        }
        w.flush()
    }

    /// Write monomorphic same-module `(caller_fn, call_end_pc) -> (callee_fn, hits)` PGO lines (`LLP 0023`).
    pub fn write_pgo_call_feedback(&self, writer: &mut impl Write) -> io::Result<()> {
        let mut w = BufWriter::new(writer);
        for (&(caller_fn, caller_pc), target) in &self.call_targets {
            if let Some((callee_fn, hits)) = *target {
                writeln!(w, "call {caller_fn} {caller_pc} {callee_fn} {hits}")?;
            }
        }
        w.flush()
    }

    /// Flush residual wall-clock accounting and stream Chrome DevTools `.cpuprofile` JSON
    /// using forward-interval `samples` / `timeDeltas` / `endTime` conventions.
    pub fn write_cpuprofile(&mut self, writer: &mut impl Write) -> io::Result<()> {
        self.finalize_cpu_samples();
        let mut w = BufWriter::new(writer);
        let total_us: u64 = self.intervals.iter().map(|iv| iv.duration_us).sum();

        w.write_all(b"{\"nodes\":[")?;
        for (idx, node) in self.nodes.iter().enumerate() {
            if idx > 0 {
                w.write_all(b",")?;
            }
            write!(w, "{{\"id\":{},\"callFrame\":{{\"functionName\":", node.id)?;
            match &node.key {
                CallFrameKey::Root => {
                    w.write_all(
                        b"\"(root)\",\"scriptId\":\"0\",\"url\":\"\",\"lineNumber\":-1,\"columnNumber\":-1}",
                    )?;
                }
                CallFrameKey::Native(name) => {
                    write_json_str(&mut w, name)?;
                    w.write_all(
                        b",\"scriptId\":\"0\",\"url\":\"[native]\",\"lineNumber\":-1,\"columnNumber\":-1}",
                    )?;
                }
                CallFrameKey::Js {
                    fn_name,
                    source_file,
                    line,
                    col,
                    mod_id,
                } => {
                    write_json_str(&mut w, fn_name)?;
                    write!(w, ",\"scriptId\":\"{}\",\"url\":", mod_id + 1)?;
                    write_json_str(&mut w, source_file)?;
                    let line0: i64 = if *line > 0 { (*line - 1) as i64 } else { -1 };
                    let col0: i64 = if *col > 0 { (*col - 1) as i64 } else { -1 };
                    write!(w, ",\"lineNumber\":{line0},\"columnNumber\":{col0}}}")?;
                }
            }
            write!(w, ",\"hitCount\":{}", node.hit_count)?;
            if !node.children.is_empty() {
                w.write_all(b",\"children\":[")?;
                for (ci, &child_id) in node.children.iter().enumerate() {
                    if ci > 0 {
                        w.write_all(b",")?;
                    }
                    write!(w, "{child_id}")?;
                }
                w.write_all(b"]")?;
            }
            w.write_all(b"}")?;
        }
        write!(w, "],\"startTime\":0,\"endTime\":{total_us},\"samples\":[")?;
        for (i, iv) in self.intervals.iter().enumerate() {
            if i > 0 {
                w.write_all(b",")?;
            }
            write!(w, "{}", iv.node_id)?;
        }
        // Chrome DevTools / speedscope forward-interval encoding:
        //   ts[0] = startTime + timeDeltas[0] = 0
        //   ts[i] = ts[i-1] + timeDeltas[i]   => duration(sample[i-1]) = timeDeltas[i] = intervals[i-1].duration_us
        //   endTime = ts[n-1] + intervals[n-1].duration_us => duration(sample[n-1]) = intervals[n-1].duration_us
        w.write_all(b"],\"timeDeltas\":[")?;
        for i in 0..self.intervals.len() {
            if i > 0 {
                w.write_all(b",")?;
            }
            let dt = if i == 0 {
                0
            } else {
                self.intervals[i - 1].duration_us
            };
            write!(w, "{dt}")?;
        }
        w.write_all(b"]}")?;
        w.flush()
    }

    fn finalize_cpu_samples(&mut self) {
        if self.finalized || !self.config.record_cpu {
            return;
        }
        self.finalized = true;

        // Flush any open `pending_js_ns` interval cleanly to the last observed JS node.
        if self.pending_js_ns > 0 {
            let pending = self.pending_js_ns;
            self.pending_js_ns = 0;
            if let Some(idx) = self.last_js_node_idx
                && idx > 0
                && idx < self.nodes.len()
            {
                self.record_wall_ns(idx, pending, false);
            }
        }

        // Flush any remaining pending nanoseconds >= 1 µs on individual nodes.
        let max_intervals = self.config.max_intervals.max(1);
        for idx in 1..self.nodes.len() {
            let pending = self.nodes[idx].pending_ns;
            if pending >= 1000 {
                let us = pending / 1000;
                self.nodes[idx].pending_ns %= 1000;
                let node_id = self.nodes[idx].id;
                if self.intervals.len() < max_intervals {
                    self.intervals.push(SampleInterval {
                        node_id,
                        duration_us: us,
                    });
                    self.nodes[idx].hit_count += 1;
                } else {
                    self.dropped_intervals = self.dropped_intervals.saturating_add(1);
                }
            }
        }

        // If the entire profiled execution completed in < 1 µs per node, emit a single
        // representative sample on the heaviest non-root node so the profile is non-empty.
        if self.intervals.is_empty() {
            let best = self
                .nodes
                .iter()
                .enumerate()
                .skip(1)
                .max_by_key(|(_, n)| n.total_self_ns);
            if let Some((idx, node)) = best
                && node.total_self_ns > 0
            {
                let us = (node.total_self_ns / 1000).max(1);
                let node_id = node.id;
                self.intervals.push(SampleInterval {
                    node_id,
                    duration_us: us,
                });
                self.nodes[idx].hit_count += 1;
            }
        }
    }

    fn resolve_cached(&mut self, vm: &Vm, raw: RawFrame) -> CallFrameKey {
        if let Some(resolved) = self.resolved_cache.get(&raw) {
            return CallFrameKey::Js {
                fn_name: resolved.fn_name.clone(),
                source_file: resolved.source_file.clone(),
                line: resolved.line,
                col: resolved.col,
                mod_id: resolved.mod_id,
            };
        }
        let resolved = vm.resolve_frame(raw);
        let key = CallFrameKey::Js {
            fn_name: resolved.fn_name.clone(),
            source_file: resolved.source_file.clone(),
            line: resolved.line,
            col: resolved.col,
            mod_id: resolved.mod_id,
        };
        if self.resolved_cache.len() < self.config.max_resolved_cache {
            self.resolved_cache.insert(raw, resolved);
        }
        key
    }

    fn record_call_targets_from_raw(&mut self, raw_buf: &[RawFrame]) {
        if !self.config.record_calls || raw_buf.len() < 2 {
            return;
        }
        let max_entries = self.config.max_call_targets.max(1);
        for k in 0..(raw_buf.len() - 1) {
            let caller = raw_buf[k];
            let callee = raw_buf[k + 1];
            if caller.mod_id == 0
                && callee.mod_id == 0
                && !self.native_stack.iter().any(|n| n.js_depth == k + 1)
            {
                let key = (caller.fn_id, caller.pc);
                match self.call_targets.get_mut(&key) {
                    None => {
                        if self.call_targets.len() < max_entries {
                            self.call_targets.insert(key, Some((callee.fn_id, 1)));
                        }
                    }
                    Some(Some((prev_id, hits))) if *prev_id == callee.fn_id => {
                        *hits = hits.saturating_add(1);
                    }
                    Some(slot) => {
                        *slot = None;
                    }
                }
            }
        }
    }

    fn record_raw_call_targets_only(&mut self, vm: &Vm) {
        if !self.config.record_calls {
            return;
        }
        let mut raw_buf = core::mem::take(&mut self.raw_stack_buf);
        vm.capture_raw_stack(&mut raw_buf);
        self.record_call_targets_from_raw(&raw_buf);
        self.raw_stack_buf = raw_buf;
    }

    /// Build the interleaved JS + active-native call stack from outermost to innermost.
    fn build_current_stack(&mut self, vm: &Vm) -> Vec<CallFrameKey> {
        let mut raw_buf = core::mem::take(&mut self.raw_stack_buf);
        vm.capture_raw_stack(&mut raw_buf);
        self.record_call_targets_from_raw(&raw_buf);
        let mut keys = Vec::with_capacity(raw_buf.len() + self.native_stack.len());
        let mut nat_idx = 0usize;
        for (depth, &raw) in raw_buf.iter().enumerate() {
            while nat_idx < self.native_stack.len() && self.native_stack[nat_idx].js_depth == depth
            {
                keys.push(CallFrameKey::Native(self.native_stack[nat_idx].name.clone()));
                nat_idx += 1;
            }
            keys.push(self.resolve_cached(vm, raw));
        }
        while nat_idx < self.native_stack.len() {
            keys.push(CallFrameKey::Native(self.native_stack[nat_idx].name.clone()));
            nat_idx += 1;
        }
        self.raw_stack_buf = raw_buf;
        keys
    }

    fn intern_stack_node(&mut self, stack: &[CallFrameKey]) -> usize {
        let max_nodes = self.config.max_nodes.max(2);
        let mut cur_idx = 0usize;
        for key in stack {
            if let Some(&child_idx) = self.nodes[cur_idx].children_map.get(key) {
                cur_idx = child_idx;
            } else if self.nodes.len() < max_nodes {
                let new_idx = self.nodes.len();
                let new_id = (new_idx + 1) as u32;
                self.nodes.push(CallTreeNode {
                    id: new_id,
                    key: key.clone(),
                    hit_count: 0,
                    children: Vec::new(),
                    children_map: HashMap::new(),
                    pending_ns: 0,
                    total_self_ns: 0,
                });
                self.nodes[cur_idx].children.push(new_id);
                self.nodes[cur_idx].children_map.insert(key.clone(), new_idx);
                cur_idx = new_idx;
            } else {
                if cur_idx > 0 {
                    return cur_idx;
                }
                if let Some(ov) = self.overflow_node_idx {
                    return ov;
                }
                let ov_key = CallFrameKey::Native("(overflow)".to_owned());
                let ov_idx = self.nodes.len();
                let ov_id = (ov_idx + 1) as u32;
                self.nodes.push(CallTreeNode {
                    id: ov_id,
                    key: ov_key.clone(),
                    hit_count: 0,
                    children: Vec::new(),
                    children_map: HashMap::new(),
                    pending_ns: 0,
                    total_self_ns: 0,
                });
                self.nodes[0].children.push(ov_id);
                self.nodes[0].children_map.insert(ov_key, ov_idx);
                self.overflow_node_idx = Some(ov_idx);
                return ov_idx;
            }
        }
        cur_idx
    }

    fn record_fuel_stack(&mut self, stack: &[CallFrameKey], delta_fuel: u64) {
        if !self.config.record_fuel || delta_fuel == 0 {
            return;
        }
        if stack.is_empty() {
            *self.fuel_stacks.entry("(runtime)".to_owned()).or_insert(0) += delta_fuel;
            return;
        }
        let mut folded = String::new();
        for (i, frame) in stack.iter().enumerate() {
            if i > 0 {
                folded.push(';');
            }
            folded.push_str(&frame.folded_label());
        }
        let max_stacks = self.config.max_fuel_stacks.max(1);
        if let Some(slot) = self.fuel_stacks.get_mut(&folded) {
            *slot = slot.saturating_add(delta_fuel);
        } else if self.fuel_stacks.len() < max_stacks {
            self.fuel_stacks.insert(folded, delta_fuel);
        } else {
            let slot = self.fuel_stacks.entry("(overflow)".to_owned()).or_insert(0);
            *slot = slot.saturating_add(delta_fuel);
        }
    }

    fn record_wall_ns(&mut self, node_idx: usize, delta_ns: u64, force_new_sample: bool) {
        if !self.config.record_cpu || delta_ns == 0 || node_idx == 0 {
            return;
        }
        self.finalized = false;
        self.nodes[node_idx].total_self_ns =
            self.nodes[node_idx].total_self_ns.saturating_add(delta_ns);
        self.nodes[node_idx].pending_ns = self.nodes[node_idx].pending_ns.saturating_add(delta_ns);

        if self.nodes[node_idx].pending_ns >= 1000 {
            let us = self.nodes[node_idx].pending_ns / 1000;
            self.nodes[node_idx].pending_ns %= 1000;
            let node_id = self.nodes[node_idx].id;
            if !force_new_sample
                && let Some(last) = self.intervals.last_mut()
                && last.node_id == node_id
            {
                last.duration_us = last.duration_us.saturating_add(us);
            } else if self.intervals.len() < self.config.max_intervals.max(1) {
                self.intervals.push(SampleInterval {
                    node_id,
                    duration_us: us,
                });
                self.nodes[node_idx].hit_count += 1;
            } else {
                self.dropped_intervals = self.dropped_intervals.saturating_add(1);
            }
        }
    }
}

fn truncate_native_label(s: &str) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if i >= MAX_NATIVE_LABEL_CHARS {
            out.push_str("...");
            break;
        }
        out.push(ch);
    }
    out
}

fn format_native_callee(vm: &Vm, callee: NativeCallee) -> String {
    match callee.builtin_id {
        BuiltinId::InvokeHostCap => {
            if let Some(s) = vm.read_heap_string(callee.name_str)
                && !s.is_empty()
            {
                return format!("HostCap:{}", truncate_native_label(&s));
            }
            format!("HostCap#{}", callee.bound_cap)
        }
        BuiltinId::JsonParse => "JSON.parse".to_owned(),
        BuiltinId::JsonStringify => "JSON.stringify".to_owned(),
        BuiltinId::RegExpExec => "RegExp.prototype.exec".to_owned(),
        BuiltinId::RegExpTest => "RegExp.prototype.test".to_owned(),
        BuiltinId::ArrayMap => "Array.prototype.map".to_owned(),
        BuiltinId::ArrayFilter => "Array.prototype.filter".to_owned(),
        BuiltinId::ArrayReduce => "Array.prototype.reduce".to_owned(),
        BuiltinId::ArrayForEach => "Array.prototype.forEach".to_owned(),
        BuiltinId::ArraySort => "Array.prototype.sort".to_owned(),
        BuiltinId::ArrayPush => "Array.prototype.push".to_owned(),
        BuiltinId::ArrayJoin => "Array.prototype.join".to_owned(),
        BuiltinId::ObjectKeys => "Object.keys".to_owned(),
        BuiltinId::ObjectValues => "Object.values".to_owned(),
        BuiltinId::ObjectEntries => "Object.entries".to_owned(),
        BuiltinId::ObjectAssign => "Object.assign".to_owned(),
        BuiltinId::StringReplace => "String.prototype.replace".to_owned(),
        BuiltinId::StringSplit => "String.prototype.split".to_owned(),
        BuiltinId::StringMatch => "String.prototype.match".to_owned(),
        BuiltinId::DateNow => "Date.now".to_owned(),
        other => {
            if let Some(s) = vm.read_heap_string(callee.name_str)
                && !s.is_empty()
            {
                return truncate_native_label(&s);
            }
            format!("{other:?}")
        }
    }
}

impl ProfilerSink for Profiler {
    fn on_js_boundary(&mut self, vm: &Vm, kind: JsBoundaryKind, now: Instant, total_fuel: u64) {
        let delta_ns = now.saturating_duration_since(self.last_ts).as_nanos() as u64;
        let delta_fuel = total_fuel.saturating_sub(self.last_fuel);
        self.last_fuel = total_fuel;

        match kind {
            JsBoundaryKind::TopLevelEnter => {
                // Attribute any pre-entry host/runtime fuel without charging host setup wall-time
                // (e.g., `fs::read`, module loading) to JS execution.
                if delta_fuel > 0 {
                    self.record_fuel_stack(&[], delta_fuel);
                }
                self.pending_js_ns = 0;
                let after = Instant::now();
                self.last_ts = after;
                self.next_sample_ts = after;
            }
            JsBoundaryKind::SliceRefill => {
                let due = self.config.record_cpu && now >= self.next_sample_ts;
                let need_fuel = self.config.record_fuel && delta_fuel > 0;
                self.pending_js_ns = self.pending_js_ns.saturating_add(delta_ns);
                if !due && !need_fuel {
                    self.record_raw_call_targets_only(vm);
                    self.last_ts = Instant::now();
                    return;
                }
                let stack = self.build_current_stack(vm);
                if need_fuel {
                    self.record_fuel_stack(&stack, delta_fuel);
                }
                if due {
                    let ns = self.pending_js_ns;
                    self.pending_js_ns = 0;
                    let idx = self.intern_stack_node(&stack);
                    self.last_js_node_idx = Some(idx);
                    self.record_wall_ns(idx, ns, true);
                    let after = Instant::now();
                    self.last_ts = after;
                    self.next_sample_ts = after + self.sample_interval;
                } else {
                    self.last_ts = Instant::now();
                }
            }
            JsBoundaryKind::FrameExit | JsBoundaryKind::ReentrantEnter => {
                let flush_ns = self.pending_js_ns.saturating_add(delta_ns);
                self.pending_js_ns = 0;
                if (self.config.record_cpu && flush_ns > 0)
                    || (self.config.record_fuel && delta_fuel > 0)
                {
                    let stack = self.build_current_stack(vm);
                    self.record_fuel_stack(&stack, delta_fuel);
                    if self.config.record_cpu && flush_ns > 0 {
                        let idx = self.intern_stack_node(&stack);
                        self.last_js_node_idx = Some(idx);
                        self.record_wall_ns(idx, flush_ns, false);
                    }
                } else if self.config.record_calls {
                    self.record_raw_call_targets_only(vm);
                }
                self.last_ts = Instant::now();
            }
        }
    }

    fn on_native_enter(&mut self, vm: &Vm, callee: NativeCallee, now: Instant, total_fuel: u64) {
        let delta_ns = now.saturating_duration_since(self.last_ts).as_nanos() as u64;
        let delta_fuel = total_fuel.saturating_sub(self.last_fuel);
        self.last_fuel = total_fuel;

        let flush_ns = self.pending_js_ns.saturating_add(delta_ns);
        self.pending_js_ns = 0;

        let stack = self.build_current_stack(vm);
        let js_depth = self.raw_stack_buf.len();
        if self.config.record_fuel && delta_fuel > 0 {
            self.record_fuel_stack(&stack, delta_fuel);
        }
        if self.config.record_cpu && flush_ns > 0 {
            let idx = self.intern_stack_node(&stack);
            self.last_js_node_idx = Some(idx);
            self.record_wall_ns(idx, flush_ns, false);
        }

        let name = format_native_callee(vm, callee);
        self.native_stack.push(ActiveNative { name, js_depth });
        // Re-read clock at end of hook so profiler bookkeeping is excluded from callee time.
        self.last_ts = Instant::now();
    }

    fn on_native_exit(&mut self, vm: &Vm, _callee: NativeCallee, now: Instant, total_fuel: u64) {
        let delta_ns = now.saturating_duration_since(self.last_ts).as_nanos() as u64;
        let delta_fuel = total_fuel.saturating_sub(self.last_fuel);
        self.last_fuel = total_fuel;
        self.pending_js_ns = 0;

        if (self.config.record_cpu && delta_ns > 0) || (self.config.record_fuel && delta_fuel > 0) {
            let stack = self.build_current_stack(vm);
            self.record_fuel_stack(&stack, delta_fuel);
            if self.config.record_cpu && delta_ns > 0 {
                let idx = self.intern_stack_node(&stack);
                self.record_wall_ns(idx, delta_ns, false);
            }
        }
        let _ = self.native_stack.pop();
        // Re-read clock at end of hook so profiler bookkeeping is excluded from caller JS time.
        let after = Instant::now();
        self.last_ts = after;
        self.next_sample_ts = after + self.sample_interval;
    }

    fn as_any(&self) -> &dyn core::any::Any {
        self
    }

    fn into_any(self: Box<Self>) -> Box<dyn core::any::Any> {
        self
    }
}
