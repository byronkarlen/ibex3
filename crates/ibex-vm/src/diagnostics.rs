//! Structured agent diagnostics (`ThrownReport`, `StopContext`, `RealmDescription`) and
//! bounded deterministic unhandled Promise rejection tracking.
//!
//! Strictly off the hot path: populated only on uncaught throw, preemption/OOM unwind,
//! unhandled rejection settlement, or explicit host introspection.
//!
//! @ref LLP 0014.000#22-thrownreport--stopcontext-cratesibex-vmsrcdiagnosticsrs — ThrownReport & StopContext
//! @ref LLP 0014.000#23-bounded-deterministic-unhandled-promise-rejection-tracking — bounded unhandled rejections
//! @ref LLP 0014.000#25-live-realm-self-description-vmdescribe_realm — Vm::describe_realm

use crate::inspect_fmt::{InspectFormatOptions, format_inspect, read_data_prop_inert};
use crate::inspect_hooks::{RawFrame, ResolvedFrame};
use crate::string::heap_string_to_rust;
use crate::vm::Vm;
use ibex_heap::{
    CellHeader, CellKind, FLAG_CAP_DENIED, FLAG_PROMISE_UNHANDLED, ObjectCell, PromiseCell,
};
use ibex_value::{HeapPtr32, Value};

/// Maximum number of candidate unhandled Promise rejections retained in `VmRoots`.
/// Bounded so diagnostic tracking itself can never pin an unbounded object graph into OOM.
pub const MAX_TRACKED_UNHANDLED_REJECTIONS: usize = 64;

/// Specific subsystem that triggered an `OutOfMemory` stop.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum OomSource {
    Heap,
    External,
    AtomTable,
    ShapeTable,
    SymbolTable,
    CapTable,
    CorruptGc,
}

impl OomSource {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Heap => "heap",
            Self::External => "external",
            Self::AtomTable => "atom_table",
            Self::ShapeTable => "shape_table",
            Self::SymbolTable => "symbol_table",
            Self::CapTable => "cap_table",
            Self::CorruptGc => "corrupt_gc",
        }
    }
}

/// Typed cause of an abnormal execution stop (fuel, deadline, interrupt, overdraw, or OOM).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum StopReason {
    OutOfFuel,
    DeadlineExceeded,
    Interrupted,
    NestedOverdraw,
    Oom(OomSource),
}

impl StopReason {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::OutOfFuel => "out_of_fuel",
            Self::DeadlineExceeded => "deadline_exceeded",
            Self::Interrupted => "interrupted",
            Self::NestedOverdraw => "nested_overdraw",
            Self::Oom(_) => "out_of_memory",
        }
    }
}

/// Structured snapshot captured at abnormal termination (safe even on a corrupt mid-GC heap
/// because `CallFrame.mod_id` avoids all GC heap dereferences).
#[derive(Clone, Debug)]
pub struct StopContext {
    pub reason: StopReason,
    pub frames: Vec<ResolvedFrame>,
    pub fuel_spent: u64,
    pub heap_charged_bytes: usize,
    pub max_heap_bytes: usize,
    pub heap_corrupt: bool,
}

impl StopContext {
    /// Format a compact multi-line human/agent summary including the top active JS frames.
    pub fn format_summary(&self) -> String {
        let headline = match self.reason {
            StopReason::OutOfFuel => format!("execution fuel budget exceeded (fuel_spent={})", self.fuel_spent),
            StopReason::DeadlineExceeded => {
                format!("wall-clock deadline exceeded (fuel_spent={})", self.fuel_spent)
            }
            StopReason::Interrupted => format!("execution interrupted (fuel_spent={})", self.fuel_spent),
            StopReason::NestedOverdraw => {
                format!("nested fuel overdraw exceeded (fuel_spent={})", self.fuel_spent)
            }
            StopReason::Oom(src) => format!(
                "out of memory ({}, charged={} / {} bytes)",
                src.as_str(),
                self.heap_charged_bytes,
                self.max_heap_bytes
            ),
        };
        if self.frames.is_empty() {
            return headline;
        }
        let mut out = headline;
        for f in self.frames.iter().rev().take(16) {
            out.push_str("\n    at ");
            out.push_str(&format_resolved_frame(f));
        }
        out
    }
}

/// Structured report for a thrown JS value, keeping immutable VM throw-site frames strictly
/// separated from guest-writable `.stack` text.
#[derive(Clone, Debug)]
pub struct ThrownReport {
    pub summary: String,
    pub name: Option<String>,
    pub message: Option<String>,
    pub code: Option<String>,
    pub cap_reason: Option<String>,
    pub cap_name: Option<String>,
    /// True ONLY when the thrown object carries the unforgeable VM-minted `FLAG_CAP_DENIED` brand.
    pub cap_denied_branded: bool,
    pub guest_stack: Option<String>,
    pub vm_frames: Vec<ResolvedFrame>,
}

impl ThrownReport {
    /// Returns `true` ONLY when this exception is a genuine VM-minted frozen `LLP 0013`
    /// capability denial (unforgeable by guest `{ code: "CAP_DENIED" }` objects).
    pub fn is_cap_denied(&self) -> bool {
        self.cap_denied_branded
    }

    /// Format a complete diagnostic string with stack trace, strictly preferring immutable
    /// VM throw-site `vm_frames` so guest-writable `Error.stack` can never spoof frames.
    /// Falls back to clearly labeled `guest_stack` only when `vm_frames` is empty.
    ///
    /// @ref LLP 0016.000#21-vm-diagnostic--microtask-cleanup-cratesibex-vmsrcdiagnosticsrs-hostrs — immutable vm_frames priority
    pub fn format_with_stack(&self) -> String {
        if !self.vm_frames.is_empty() {
            let mut out = sanitize_single_line(&self.summary);
            for f in self.vm_frames.iter().rev().take(32) {
                out.push_str("\n    at ");
                out.push_str(&sanitize_single_line(&format_resolved_frame(f)));
            }
            return out;
        }
        if let Some(ref gs) = self.guest_stack
            && gs.contains("\n    at ")
        {
            return format!("[untrusted guest stack]\n{}", sanitize_multiline(gs));
        }
        sanitize_single_line(&self.summary)
    }
}

fn sanitize_single_line(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' | '\r' => out.push(' '),
            c if c.is_control() => {}
            c => out.push(c),
        }
    }
    out
}

fn sanitize_multiline(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\n' | '\t' => out.push(ch),
            '\r' => {}
            c if c.is_control() => {}
            c => out.push(c),
        }
    }
    out
}

/// Live-realm self-description derived directly from `globalThis`, `RuntimeProfile`, and config.
#[derive(Clone, Debug)]
pub struct RealmDescription {
    pub globals: Vec<String>,
    pub runtime_profiles: Vec<String>,
    pub locked_down: bool,
    pub allow_eval: bool,
    pub max_heap_bytes: usize,
    pub fuel_remaining: u64,
    pub max_caps: usize,
    pub intl_enabled: bool,
}

pub fn format_resolved_frame(f: &ResolvedFrame) -> String {
    match (!f.source_file.is_empty(), f.line > 0) {
        (true, true) => format!("{} ({}:{}:{})", f.fn_name, f.source_file, f.line, f.col),
        (true, false) => format!("{} ({})", f.fn_name, f.source_file),
        (false, true) => format!("{} (<anonymous>:{}:{})", f.fn_name, f.line, f.col),
        (false, false) => f.fn_name.clone(),
    }
}

fn read_inert_str_prop(vm: &Vm, val: Value, key: &str, max_len: usize) -> Option<String> {
    let atom = vm.roots.atoms.lookup(key)?;
    let prop = read_data_prop_inert(vm, val, atom)?;
    if !prop.is_string() {
        return None;
    }
    let ptr = prop.as_ptr()?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    // Avoid copying multi-megabyte guest strings just to truncate them to `max_len`.
    let code_units = hdr.extra as usize;
    if code_units > max_len.saturating_mul(2) + 64 {
        return Some(format!("[String length={code_units} truncated]"));
    }
    let s = unsafe { heap_string_to_rust(&vm.heap, ptr) };
    if s.len() > max_len {
        let mut cut = max_len;
        while cut > 0 && !s.is_char_boundary(cut) {
            cut -= 1;
        }
        Some(format!("{}... [truncated]", &s[..cut]))
    } else {
        Some(s)
    }
}

impl Vm {
    /// Capture current raw JS frames (outermost -> innermost) safely even on a corrupt OOM heap.
    pub(crate) fn capture_frames_resolved(&self, max_frames: usize) -> Vec<ResolvedFrame> {
        let mut raw: Vec<RawFrame> = Vec::with_capacity(16);
        self.capture_raw_stack(&mut raw);
        let start = raw.len().saturating_sub(max_frames);
        raw[start..].iter().map(|&r| self.resolve_frame(r)).collect()
    }

    /// Record immutable throw-site frames (capped at 64 innermost frames) tied to `exc`.
    pub(crate) fn capture_throw_frames(&mut self, exc: Value) {
        let mut raw = Vec::with_capacity(16);
        self.capture_raw_stack(&mut raw);
        const MAX_THROW_FRAMES: usize = 64;
        if raw.len() > MAX_THROW_FRAMES {
            raw.drain(..raw.len() - MAX_THROW_FRAMES);
        }
        self.roots.last_throw_exc = exc;
        self.last_throw_frames = raw;
    }

    /// Record structured `StopContext` right before unwinding a budget or OOM failure.
    pub(crate) fn record_stop_context(&mut self, reason: StopReason) {
        let frames = self.capture_frames_resolved(32);
        self.last_stop_context = Some(StopContext {
            reason,
            frames,
            fuel_spent: self.live_fuel_spent(),
            heap_charged_bytes: self.heap.charged_bytes(),
            max_heap_bytes: self.heap.max_heap_bytes,
            heap_corrupt: self.heap.is_corrupt(),
        });
    }

    /// Classify the current OOM source from VM/heap state.
    pub(crate) fn classify_oom_source(&self) -> OomSource {
        if self.heap.is_corrupt() {
            OomSource::CorruptGc
        } else if self.roots.atoms.is_oom() {
            OomSource::AtomTable
        } else if !self.heap.is_oom_latched()
            && self.roots.cap_table.live_count() >= self.roots.cap_table.max_caps()
        {
            OomSource::CapTable
        } else {
            OomSource::Heap
        }
    }

    /// Classify the current budget stop reason from VM flags.
    pub(crate) fn classify_budget_stop_reason(&self) -> StopReason {
        if self.interrupted_abort {
            StopReason::Interrupted
        } else if self.timed_out {
            StopReason::DeadlineExceeded
        } else if self.overdraw_exceeded {
            StopReason::NestedOverdraw
        } else {
            StopReason::OutOfFuel
        }
    }

    /// Most recent abnormal termination context (`OutOfFuel`, `DeadlineExceeded`, `Interrupted`, `Oom`).
    #[inline]
    pub fn last_stop_context(&self) -> Option<&StopContext> {
        self.last_stop_context.as_ref()
    }

    /// Clear any recorded stop context and throw-site frames (does not alter interrupt abort latch).
    pub fn clear_diagnostics(&mut self) {
        self.last_stop_context = None;
        self.last_throw_frames.clear();
        self.roots.last_throw_exc = Value::UNDEFINED;
        self.last_pause_reason = None;
    }

    /// Build a structured [`ThrownReport`] for `exc` without invoking guest JS code.
    pub fn inspect_thrown(&self, exc: Value) -> ThrownReport {
        let vm_frames: Vec<ResolvedFrame> = if !self.last_throw_frames.is_empty()
            && self.roots.last_throw_exc.raw() == exc.raw()
        {
                self.last_throw_frames
                    .iter()
                    .map(|&r| self.resolve_frame(r))
                    .collect()
            } else {
                Vec::new()
            };
        if self.heap.is_corrupt() {
            return ThrownReport {
                summary: "[unavailable: corrupt heap]".to_owned(),
                name: None,
                message: None,
                code: None,
                cap_reason: None,
                cap_name: None,
                cap_denied_branded: false,
                guest_stack: None,
                vm_frames,
            };
        }
        let cap_denied_branded = exc
            .as_ptr()
            .filter(|_| exc.is_object())
            .is_some_and(|ptr| {
                let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
                hdr.kind() == Some(CellKind::Object) && (hdr.meta & FLAG_CAP_DENIED) != 0
            });
        let name = read_inert_str_prop(self, exc, "name", 256);
        let message = read_inert_str_prop(self, exc, "message", 4096);
        let code = read_inert_str_prop(self, exc, "code", 128);
        let cap_reason = if cap_denied_branded {
            read_inert_str_prop(self, exc, "reason", 128)
        } else {
            None
        };
        let cap_name = if cap_denied_branded {
            read_inert_str_prop(self, exc, "cap", 256)
        } else {
            None
        };
        let guest_stack = read_inert_str_prop(self, exc, "stack", 16_384);

        let summary = match (name.as_deref(), message.as_deref()) {
            (Some(n), Some(m)) if !n.is_empty() && !m.is_empty() => format!("{n}: {m}"),
            (Some(n), _) if !n.is_empty() => n.to_owned(),
            _ => format_inspect(self, exc, &InspectFormatOptions::console()),
        };

        ThrownReport {
            summary,
            name,
            message,
            code,
            cap_reason,
            cap_name,
            cap_denied_branded,
            guest_stack,
            vm_frames,
        }
    }

    /// Format the current `pending_exception` as a structured [`ThrownReport`].
    pub fn inspect_pending_exception(&self) -> ThrownReport {
        self.inspect_thrown(self.roots.pending_exception)
    }

    /// Record a newly rejected `Promise` with zero attached reactions (bounded to prevent OOM).
    pub(crate) fn record_unhandled_rejection(&mut self, promise: HeapPtr32) {
        if self.heap.is_corrupt() {
            return;
        }
        unsafe {
            let cell = self.heap.ptr_to_raw(promise) as *mut PromiseCell;
            (*cell).header.meta |= FLAG_PROMISE_UNHANDLED;
        }
        if self.roots.unhandled_rejections.len() < MAX_TRACKED_UNHANDLED_REJECTIONS {
            self.roots.unhandled_rejections.push(promise);
        } else {
            self.unhandled_rejections_overflow =
                self.unhandled_rejections_overflow.saturating_add(1);
        }
    }

    /// Clear unhandled-rejection status when a reaction is attached to an already-rejected `Promise`.
    pub(crate) fn clear_unhandled_rejection(&mut self, promise: HeapPtr32) {
        if self.heap.is_corrupt() {
            return;
        }
        let was_unhandled = unsafe {
            let cell = self.heap.ptr_to_raw(promise) as *mut PromiseCell;
            let flagged = ((*cell).header.meta & FLAG_PROMISE_UNHANDLED) != 0;
            if flagged {
                (*cell).header.meta &= !FLAG_PROMISE_UNHANDLED;
            }
            flagged
        };
        if was_unhandled {
            let prev_len = self.roots.unhandled_rejections.len();
            self.roots.unhandled_rejections.retain(|&p| p != promise);
            if self.roots.unhandled_rejections.len() == prev_len {
                self.unhandled_rejections_overflow =
                    self.unhandled_rejections_overflow.saturating_sub(1);
            }
        }
    }

    /// Drain all currently unhandled rejected Promise *reason* values plus any overflow count.
    pub fn take_unhandled_rejections(&mut self) -> (Vec<Value>, usize) {
        let overflow = self.unhandled_rejections_overflow;
        self.unhandled_rejections_overflow = 0;
        let ptrs = core::mem::take(&mut self.roots.unhandled_rejections);
        if self.heap.is_corrupt() {
            return (Vec::new(), overflow);
        }
        let mut reasons = Vec::with_capacity(ptrs.len());
        for p in ptrs {
            if p.is_null() {
                continue;
            }
            let raw = self.heap.ptr_to_raw(p);
            let hdr = unsafe { *(raw as *const CellHeader) };
            if hdr.kind() == Some(CellKind::Promise)
                && (hdr.meta & FLAG_PROMISE_UNHANDLED) != 0
            {
                let pr = unsafe { &mut *(raw as *mut PromiseCell) };
                pr.header.meta &= !FLAG_PROMISE_UNHANDLED;
                reasons.push(self.unpack_small_value(pr.result));
            }
        }
        (reasons, overflow)
    }

    /// Walk the live realm (`globalThis`, active profiles, limits) to produce a truthful
    /// self-description for agents and harnesses (`ibex3 --describe --json`).
    pub fn describe_realm(&self) -> RealmDescription {
        let mut globals = Vec::new();
        let g = self.roots.intrinsics.global_obj;
        if !g.is_null() && !self.heap.is_corrupt() {
            let g_shape = unsafe {
                (*(self.heap.ptr_to_raw(g) as *const ObjectCell))
                    .header
                    .extra
            };
            for (atom, _) in self.shapes.own_keys_in_order(g_shape) {
                if (atom as usize) < self.roots.atoms.cells.len()
                    && !self.roots.atoms.is_hidden_atom(atom)
                {
                    globals.push(self.roots.atoms.get_str(atom).to_owned());
                }
            }
            globals.sort();
        }
        let bits = self.runtime_profile().bits();
        let mut runtime_profiles = Vec::new();
        if bits != 0 {
            for part in ibex_bc::format_profile_bits(bits).split(',') {
                let trimmed = part.trim();
                if !trimmed.is_empty() && trimmed != "none" {
                    runtime_profiles.push(trimmed.to_owned());
                }
            }
        }
        RealmDescription {
            globals,
            runtime_profiles,
            locked_down: self.locked_down,
            allow_eval: self.allow_eval,
            max_heap_bytes: self.heap.max_heap_bytes,
            fuel_remaining: self.fuel_remaining(),
            max_caps: self.max_caps(),
            intl_enabled: cfg!(feature = "intl"),
        }
    }
}

#[cfg(test)]
mod llp_0016_vm_tests {
    use super::*;
    use crate::typed_array::{
        AB_OP_RESIZE, AB_OP_TRANSFER, AB_OP_TRANSFER_FIXED, alloc_array_buffer,
        builtin_array_buffer_proto_op,
    };
    use ibex_heap::{ArrayBufferCell, FLAG_HOST_ARENA};

    #[test]
    fn format_with_stack_prefers_immutable_vm_frames_over_spoofed_guest_stack() {
        let report = ThrownReport {
            summary: "Error: boom\n    at injected (fake.js:99:1)".into(),
            name: Some("Error".into()),
            message: Some("boom".into()),
            code: None,
            cap_reason: None,
            cap_name: None,
            cap_denied_branded: false,
            guest_stack: Some("Error: fake\n    at spoofed (evil.js:1:1)".into()),
            vm_frames: vec![ResolvedFrame {
                mod_id: 0,
                fn_id: 0,
                pc: 0,
                fn_name: "realFn".into(),
                source_file: "snippet.ts".into(),
                line: 4,
                col: 7,
            }],
        };
        let rendered = report.format_with_stack();
        assert!(rendered.contains("realFn (snippet.ts:4:7)"), "{rendered}");
        assert!(!rendered.contains("spoofed"), "guest_stack leaked: {rendered}");
        assert!(!rendered.contains("evil.js"), "guest_stack leaked: {rendered}");

        // When vm_frames is empty, guest_stack is labeled untrusted.
        let fallback = ThrownReport {
            vm_frames: Vec::new(),
            ..report
        };
        let fb_str = fallback.format_with_stack();
        assert!(fb_str.starts_with("[untrusted guest stack]\n"), "{fb_str}");
    }

    #[test]
    fn flag_host_arena_array_buffer_rejects_transfer_resize_and_detach() {
        let mut vm = Vm::new(crate::VmConfig::default()).expect("vm");
        let ab_ptr = alloc_array_buffer(&mut vm, 16).expect("alloc ab");
        unsafe {
            let ab = vm.heap.ptr_to_raw(ab_ptr) as *mut ArrayBufferCell;
            (*ab).header.meta |= FLAG_HOST_ARENA;
        }
        let r_ab = vm.push_root(Value::from_object(ab_ptr));
        let ab_val = vm.root_at(r_ab);
        assert!(builtin_array_buffer_proto_op(&mut vm, AB_OP_TRANSFER, ab_val, &[]).is_err());
        let ab_val = vm.root_at(r_ab);
        assert!(
            builtin_array_buffer_proto_op(&mut vm, AB_OP_TRANSFER_FIXED, ab_val, &[]).is_err()
        );
        let ab_val = vm.root_at(r_ab);
        assert!(
            builtin_array_buffer_proto_op(
                &mut vm,
                AB_OP_RESIZE,
                ab_val,
                &[Value::from_f64(8.0)]
            )
            .is_err()
        );
        let ab_val = vm.root_at(r_ab);
        assert!(vm.detach_array_buffer(ab_val).is_err());
        // Backing EPT entry must remain live (never detached).
        let live_ptr = vm.root_at(r_ab).as_ptr().unwrap();
        let still_live = unsafe {
            let ab = &*(vm.heap.ptr_to_raw(live_ptr) as *const ArrayBufferCell);
            vm.heap
                .ept
                .is_live(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER)
        };
        vm.pop_roots(r_ab);
        assert!(still_live, "FLAG_HOST_ARENA buffer must remain attached");
    }
}
