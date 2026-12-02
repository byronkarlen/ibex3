//! Dual-mode profiler for `ibex3`:
//! - **Wall-clock CPU profiler (`.cpuprofile`)**: samples JS stacks via a profiler-owned deadline
//!   without mutating `DEFAULT_FUEL_SLICE`, and explicitly measures native/`HostCap` entry-exit
//!   durations so slow native/host calls are attributed to their own named frames.
//! - **Deterministic fuel profiler (`.folded`)**: weights stacks strictly by deterministic fuel
//!   units for reproducible CI diffs across runs.
//!
//! @ref LLP 0005.004#2-dual-mode-profiler-cratesibex-inspectsrcprofilerrs — dual-mode CPU & fuel profiler

use crate::json_util::write_json_str;
use ibex_vm::Vm;
use ibex_vm::inspect_hooks::{JsBoundaryKind, ProfilerSink, RawFrame, ResolvedFrame};
use std::collections::{BTreeMap, HashMap};
use std::io::{self, BufWriter, Write};
use std::time::{Duration, Instant};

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
}

impl Default for ProfilerConfig {
    fn default() -> Self {
        Self {
            sample_interval_us: 100,
            record_cpu: true,
            record_fuel: true,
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
        match self {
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
        }
    }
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

/// Opt-in dual-mode CPU + deterministic fuel profiler implementing [`ProfilerSink`].
pub struct Profiler {
    config: ProfilerConfig,
    sample_interval: Duration,
    last_ts: Instant,
    next_sample_ts: Instant,
    last_fuel: u64,
    pending_js_ns: u64,
    raw_stack_buf: Vec<RawFrame>,
    resolved_cache: HashMap<RawFrame, ResolvedFrame>,
    native_stack: Vec<ActiveNative>,
    nodes: Vec<CallTreeNode>,
    samples: Vec<u32>,
    time_deltas_us: Vec<u64>,
    fuel_stacks: BTreeMap<String, u64>,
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
            // Start deadline at `now` so the very first back-edge refill always captures a sample.
            next_sample_ts: now,
            last_fuel: initial_fuel,
            pending_js_ns: 0,
            raw_stack_buf: Vec::with_capacity(32),
            resolved_cache: HashMap::with_capacity(64),
            native_stack: Vec::with_capacity(8),
            nodes: vec![root],
            samples: Vec::with_capacity(256),
            time_deltas_us: Vec::with_capacity(256),
            fuel_stacks: BTreeMap::new(),
            finalized: false,
        }
    }

    /// Attach a new [`Profiler`] to `vm` (without modifying `DEFAULT_FUEL_SLICE`).
    pub fn attach(vm: &mut Vm, config: ProfilerConfig) {
        let initial_fuel = vm.live_fuel_spent();
        vm.set_profiler(Some(Box::new(Self::new(config, initial_fuel))));
    }

    /// Detach and return the active [`Profiler`] from `vm`, if one is attached.
    pub fn detach(vm: &mut Vm) -> Option<Self> {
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

    /// Flush residual wall-clock accounting and stream Chrome DevTools `.cpuprofile` JSON.
    pub fn write_cpuprofile(&mut self, writer: &mut impl Write) -> io::Result<()> {
        self.finalize_cpu_samples();
        let mut w = BufWriter::new(writer);
        let total_us: u64 = self.time_deltas_us.iter().copied().sum();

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
        for (i, &sid) in self.samples.iter().enumerate() {
            if i > 0 {
                w.write_all(b",")?;
            }
            write!(w, "{sid}")?;
        }
        w.write_all(b"],\"timeDeltas\":[")?;
        for (i, &dt) in self.time_deltas_us.iter().enumerate() {
            if i > 0 {
                w.write_all(b",")?;
            }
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

        // Flush any remaining pending nanoseconds >= 1 µs on individual nodes.
        for idx in 1..self.nodes.len() {
            let pending = self.nodes[idx].pending_ns;
            if pending >= 1000 {
                let us = pending / 1000;
                self.nodes[idx].pending_ns %= 1000;
                let node_id = self.nodes[idx].id;
                self.samples.push(node_id);
                self.time_deltas_us.push(us);
                self.nodes[idx].hit_count += 1;
            }
        }

        // If the entire profiled execution completed in < 1 µs per node, emit a single
        // representative sample on the heaviest non-root node so the profile is non-empty.
        if self.samples.is_empty() {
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
                self.samples.push(node_id);
                self.time_deltas_us.push(us);
                self.nodes[idx].hit_count += 1;
            }
        }
    }

    fn resolve_cached(&mut self, vm: &Vm, raw: RawFrame) -> CallFrameKey {
        let resolved = self
            .resolved_cache
            .entry(raw)
            .or_insert_with(|| vm.resolve_frame(raw));
        CallFrameKey::Js {
            fn_name: resolved.fn_name.clone(),
            source_file: resolved.source_file.clone(),
            line: resolved.line,
            col: resolved.col,
            mod_id: resolved.mod_id,
        }
    }

    /// Build the interleaved JS + active-native call stack from outermost to innermost.
    fn build_current_stack(&mut self, vm: &Vm) -> Vec<CallFrameKey> {
        let mut raw_buf = core::mem::take(&mut self.raw_stack_buf);
        vm.capture_raw_stack(&mut raw_buf);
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
        let mut cur_idx = 0usize;
        for key in stack {
            if let Some(&child_idx) = self.nodes[cur_idx].children_map.get(key) {
                cur_idx = child_idx;
            } else {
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
            }
        }
        cur_idx
    }

    fn record_fuel_stack(&mut self, stack: &[CallFrameKey], delta_fuel: u64) {
        if !self.config.record_fuel || delta_fuel == 0 || stack.is_empty() {
            return;
        }
        let mut folded = String::new();
        for (i, frame) in stack.iter().enumerate() {
            if i > 0 {
                folded.push(';');
            }
            folded.push_str(&frame.folded_label());
        }
        *self.fuel_stacks.entry(folded).or_insert(0) += delta_fuel;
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
            if !force_new_sample && self.samples.last() == Some(&node_id) {
                if let Some(last_dt) = self.time_deltas_us.last_mut() {
                    *last_dt = last_dt.saturating_add(us);
                }
            } else {
                self.samples.push(node_id);
                self.time_deltas_us.push(us);
                self.nodes[node_idx].hit_count += 1;
            }
        }
    }
}

impl ProfilerSink for Profiler {
    fn on_js_boundary(&mut self, vm: &Vm, kind: JsBoundaryKind, now: Instant, total_fuel: u64) {
        let delta_ns = now.saturating_duration_since(self.last_ts).as_nanos() as u64;
        self.last_ts = now;
        let delta_fuel = total_fuel.saturating_sub(self.last_fuel);
        self.last_fuel = total_fuel;

        match kind {
            JsBoundaryKind::SliceRefill => {
                let due = self.config.record_cpu && now >= self.next_sample_ts;
                let need_fuel = self.config.record_fuel && delta_fuel > 0;
                self.pending_js_ns = self.pending_js_ns.saturating_add(delta_ns);
                if !due && !need_fuel {
                    return;
                }
                let stack = self.build_current_stack(vm);
                if need_fuel {
                    self.record_fuel_stack(&stack, delta_fuel);
                }
                if due {
                    let ns = self.pending_js_ns;
                    self.pending_js_ns = 0;
                    self.next_sample_ts = now + self.sample_interval;
                    let idx = self.intern_stack_node(&stack);
                    self.record_wall_ns(idx, ns, true);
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
                        self.record_wall_ns(idx, flush_ns, false);
                    }
                }
            }
        }
    }

    fn on_native_enter(&mut self, vm: &Vm, callee_name: &str, now: Instant, total_fuel: u64) {
        // Flush any elapsed JS time and fuel to the caller JS stack BEFORE entering native code
        // so the native/host callee gets a clean wall-clock starting timestamp.
        let delta_ns = now.saturating_duration_since(self.last_ts).as_nanos() as u64;
        self.last_ts = now;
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
            self.record_wall_ns(idx, flush_ns, false);
        }

        self.native_stack.push(ActiveNative {
            name: callee_name.to_owned(),
            js_depth,
        });
    }

    fn on_native_exit(&mut self, vm: &Vm, _callee_name: &str, now: Instant, total_fuel: u64) {
        let delta_ns = now.saturating_duration_since(self.last_ts).as_nanos() as u64;
        self.last_ts = now;
        let delta_fuel = total_fuel.saturating_sub(self.last_fuel);
        self.last_fuel = total_fuel;
        self.pending_js_ns = 0;
        self.next_sample_ts = now + self.sample_interval;

        if (self.config.record_cpu && delta_ns > 0) || (self.config.record_fuel && delta_fuel > 0) {
            let stack = self.build_current_stack(vm);
            self.record_fuel_stack(&stack, delta_fuel);
            if self.config.record_cpu && delta_ns > 0 {
                let idx = self.intern_stack_node(&stack);
                self.record_wall_ns(idx, delta_ns, false);
            }
        }
        let _ = self.native_stack.pop();
    }

    fn into_any(self: Box<Self>) -> Box<dyn core::any::Any> {
        self
    }
}
