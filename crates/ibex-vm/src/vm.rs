//! Core `Vm`, `VmRoots`, `Intrinsics`, module loading, lazy function verification,
//! and GC-synchronized allocation & execution entrypoints.
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — exact root tracing
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — lazy per-function verify_function

use crate::abi::{
    ByValEntry, CallFrame, DISPATCH_BUDGET, DISPATCH_OK, DISPATCH_OOM, DISPATCH_THROW,
    DISPATCH_VERIFY_ERR, Pic4, VmState,
};
use crate::builtins::BuiltinId;
pub use crate::callbacks::{BoundCallback, IterKind, MajorCallbackGc};
use crate::cap_table::CapTable;
use crate::collections::SymbolTable;
use crate::host::{AbortHookTable, HostEnv, HostRootSlot};
use crate::intrinsics::init_intrinsics;
pub use crate::modules_rt::LoadedModule;
use crate::object;
use crate::regexp::RegExpCache;
use crate::shape::ShapeTable;
use crate::string::{
    AtomTable, alloc_ascii_owned, alloc_ascii_string, alloc_rust_string, alloc_utf16_raw_bytes,
    alloc_utf16_string,
};
use ibex_heap::{
    BoxedDoubleCell, CellHeader, CellKind, ClosureCell, DEFAULT_MAX_HEAP_BYTES, Heap, OutOfMemory,
    RootVisitor, SlotVisitor,
};
use ibex_value::{HeapPtr32, HostCap, SmallValue, Value};
use std::collections::VecDeque;

pub const DEFAULT_REG_STACK_LEN: usize = 65_536;
pub const DEFAULT_MAX_FRAMES: usize = 4_096;
pub const DEFAULT_FUEL_SLICE: u32 = 16_384;
pub const DEFAULT_NESTED_OVERDRAW_CAP: u64 = 65_536;

/// All intrinsic GC object roots held by a realm.
#[derive(Copy, Clone, Debug, Default)]
pub struct Intrinsics {
    pub global_obj: HeapPtr32,
    pub object_proto: HeapPtr32,
    pub array_proto: HeapPtr32,
    pub function_proto: HeapPtr32,
    pub string_proto: HeapPtr32,
    pub number_proto: HeapPtr32,
    pub boolean_proto: HeapPtr32,
    pub error_proto: HeapPtr32,
    pub type_error_proto: HeapPtr32,
    pub range_error_proto: HeapPtr32,
    pub reference_error_proto: HeapPtr32,
    pub syntax_error_proto: HeapPtr32,
    pub array_buffer_proto: HeapPtr32,
    pub uint8_array_proto: HeapPtr32,
    pub int32_array_proto: HeapPtr32,
    pub float64_array_proto: HeapPtr32,
    pub regexp_proto: HeapPtr32,
    pub promise_proto: HeapPtr32,
    pub map_proto: HeapPtr32,
    pub set_proto: HeapPtr32,
    pub weakmap_proto: HeapPtr32,
    pub weakset_proto: HeapPtr32,
    pub weakref_proto: HeapPtr32,
    pub symbol_proto: HeapPtr32,
    pub bigint_proto: HeapPtr32,
    pub date_proto: HeapPtr32,
    pub object_ctor: HeapPtr32,
    pub array_ctor: HeapPtr32,
    pub function_ctor: HeapPtr32,
    pub string_ctor: HeapPtr32,
    pub number_ctor: HeapPtr32,
    pub boolean_ctor: HeapPtr32,
    pub error_ctor: HeapPtr32,
    pub type_error_ctor: HeapPtr32,
    pub range_error_ctor: HeapPtr32,
    pub reference_error_ctor: HeapPtr32,
    pub syntax_error_ctor: HeapPtr32,
    pub math_obj: HeapPtr32,
    pub json_obj: HeapPtr32,
    pub date_obj: HeapPtr32,
    pub console_obj: HeapPtr32,
    pub array_buffer_ctor: HeapPtr32,
    pub uint8_array_ctor: HeapPtr32,
    pub int32_array_ctor: HeapPtr32,
    pub float64_array_ctor: HeapPtr32,
    pub regexp_ctor: HeapPtr32,
    pub promise_ctor: HeapPtr32,
    pub map_ctor: HeapPtr32,
    pub set_ctor: HeapPtr32,
    pub weakmap_ctor: HeapPtr32,
    pub weakset_ctor: HeapPtr32,
    pub weakref_ctor: HeapPtr32,
    pub symbol_ctor: HeapPtr32,
    pub bigint_ctor: HeapPtr32,
    pub proxy_ctor: HeapPtr32,
    pub reflect_obj: HeapPtr32,
    pub typeof_strs: [HeapPtr32; 8],
}

impl Intrinsics {
    fn all_ptrs_mut(&mut self) -> [&mut HeapPtr32; 56] {
        [
            &mut self.global_obj,
            &mut self.object_proto,
            &mut self.array_proto,
            &mut self.function_proto,
            &mut self.string_proto,
            &mut self.number_proto,
            &mut self.boolean_proto,
            &mut self.error_proto,
            &mut self.type_error_proto,
            &mut self.range_error_proto,
            &mut self.reference_error_proto,
            &mut self.syntax_error_proto,
            &mut self.array_buffer_proto,
            &mut self.uint8_array_proto,
            &mut self.int32_array_proto,
            &mut self.float64_array_proto,
            &mut self.regexp_proto,
            &mut self.promise_proto,
            &mut self.map_proto,
            &mut self.set_proto,
            &mut self.weakmap_proto,
            &mut self.weakset_proto,
            &mut self.weakref_proto,
            &mut self.symbol_proto,
            &mut self.bigint_proto,
            &mut self.date_proto,
            &mut self.object_ctor,
            &mut self.array_ctor,
            &mut self.function_ctor,
            &mut self.string_ctor,
            &mut self.number_ctor,
            &mut self.boolean_ctor,
            &mut self.error_ctor,
            &mut self.type_error_ctor,
            &mut self.range_error_ctor,
            &mut self.reference_error_ctor,
            &mut self.syntax_error_ctor,
            &mut self.math_obj,
            &mut self.json_obj,
            &mut self.date_obj,
            &mut self.console_obj,
            &mut self.array_buffer_ctor,
            &mut self.uint8_array_ctor,
            &mut self.int32_array_ctor,
            &mut self.float64_array_ctor,
            &mut self.regexp_ctor,
            &mut self.promise_ctor,
            &mut self.map_ctor,
            &mut self.set_ctor,
            &mut self.weakmap_ctor,
            &mut self.weakset_ctor,
            &mut self.weakref_ctor,
            &mut self.symbol_ctor,
            &mut self.bigint_ctor,
            &mut self.proxy_ctor,
            &mut self.reflect_obj,
        ]
    }

    pub fn to_u32_vec(&self) -> Vec<u32> {
        let mut copy = *self;
        let mut out = Vec::with_capacity(64);
        for p in copy.all_ptrs_mut() {
            out.push(p.offset());
        }
        for s in self.typeof_strs {
            out.push(s.offset());
        }
        out
    }

    pub fn from_u32_slice(slice: &[u32]) -> Option<Self> {
        if slice.len() != 64 {
            return None;
        }
        let mut intr = Self::default();
        for (dst, &v) in intr.all_ptrs_mut().into_iter().zip(slice.iter()) {
            *dst = HeapPtr32::try_new(v)?;
        }
        for (i, &v) in slice[56..64].iter().enumerate() {
            intr.typeof_strs[i] = HeapPtr32::try_new(v)?;
        }
        Some(intr)
    }

    pub(crate) fn visit(&mut self, v: &mut dyn SlotVisitor) {
        for ptr in self.all_ptrs_mut() {
            v.visit_ptr(ptr);
        }
        for s in &mut self.typeof_strs {
            v.visit_ptr(s);
        }
    }
}

/// Pre-interned common property atoms for O(1) builtin and VM access.
#[derive(Copy, Clone, Debug, Default)]
pub struct WellKnownAtoms {
    pub length: u32,
    pub prototype: u32,
    pub constructor: u32,
    pub name: u32,
    pub message: u32,
    pub stack: u32,
    pub to_string: u32,
    pub value_of: u32,
    pub byte_length: u32,
    pub byte_offset: u32,
    pub buffer: u32,
    pub proto_key: u32,
}

impl WellKnownAtoms {
    pub fn intern_all(atoms: &mut AtomTable) -> Self {
        Self {
            length: atoms.intern("length"),
            prototype: atoms.intern("prototype"),
            constructor: atoms.intern("constructor"),
            name: atoms.intern("name"),
            message: atoms.intern("message"),
            stack: atoms.intern("stack"),
            to_string: atoms.intern("toString"),
            value_of: atoms.intern("valueOf"),
            byte_length: atoms.intern("byteLength"),
            byte_offset: atoms.intern("byteOffset"),
            buffer: atoms.intern("buffer"),
            proto_key: atoms.intern("__proto__"),
        }
    }
}

/// Queued FIFO microtask job (traced by GC via `VmRoots`).
#[derive(Copy, Clone, Debug)]
pub struct MicrotaskJob {
    pub callback: Value,
    pub arg: Value,
    pub child: HeapPtr32,
    pub is_reject: bool,
}

/// All GC roots owned by a `Vm`, separated from `Heap` for borrow-clean GC tracing.
pub struct VmRoots {
    pub reg_stack: Box<[Value]>,
    pub frames: Box<[CallFrame]>,
    pub active_frames: usize,
    pub handles: Vec<Value>,
    pub intrinsics: Intrinsics,
    pub atoms: AtomTable,
    pub mod_strings: Vec<Vec<HeapPtr32>>,
    pub obj_tmpl_slots: Vec<Vec<Box<[SmallValue]>>>,
    pub pending_exception: Value,
    pub microtasks: VecDeque<MicrotaskJob>,
    pub bound_callbacks: Vec<BoundCallback>,
    pub promise_settled: Vec<bool>,
    pub combinator_remaining: Vec<u32>,
    pub(crate) settled_pins: Vec<u32>,
    pub(crate) counter_pins: Vec<u32>,
    pub(crate) callback_gc: MajorCallbackGc,
    pub proto_root_shapes: Vec<(HeapPtr32, u32)>,
    pub host_roots: Vec<HostRootSlot>,
    pub host_root_free: Vec<u32>,
    pub live_host_roots: usize,
    pub cap_table: CapTable,
    pub empty_str: HeapPtr32,
    pub ascii_chars: Box<[HeapPtr32; 128]>,
    pub iter_proto: HeapPtr32,
    /// GC-traced, template-relocated, snapshot-persisted internal Web Core realm bridge slots.
    ///
    /// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — web_slots realm bridges
    pub web_slots: [Value; 4],
    /// Private atom storing `(signal_id, aborted)` metadata on `AbortSignal` instances (`0` = uninstalled).
    pub abort_signal_atom: u32,
}

impl RootVisitor for VmRoots {
    fn visit_roots(&mut self, v: &mut dyn SlotVisitor) {
        // 1. Visit active call frames and the contiguous live prefix of reg_stack.
        let mut reg_high_water = 0usize;
        let base_addr = self.reg_stack.as_ptr() as usize;
        for f in &mut self.frames[..self.active_frames] {
            v.visit_value(&mut f.closure);
            v.visit_value(&mut f.this_val);
            if !f.regs.is_null() {
                let start = (f.regs as usize - base_addr) / core::mem::size_of::<Value>();
                let end = start + (f.num_regs as usize);
                if end > reg_high_water {
                    reg_high_water = end;
                }
            }
        }
        let limit = reg_high_water.min(self.reg_stack.len());
        for slot in &mut self.reg_stack[..limit] {
            v.visit_value(slot);
        }
        // 2. Rust-side temporary GC handles.
        for h in &mut self.handles {
            v.visit_value(h);
        }
        // 3. Realm intrinsics.
        self.intrinsics.visit(v);
        // 4. Cached atom string cells and single-char ASCII string singletons.
        for c in &mut self.atoms.cells {
            v.visit_ptr(c);
        }
        v.visit_ptr(&mut self.empty_str);
        v.visit_ptr(&mut self.iter_proto);
        for c in self.ascii_chars.iter_mut() {
            v.visit_ptr(c);
        }
        // 5. Lazily materialized module string cells across all loaded modules.
        for ms in &mut self.mod_strings {
            for s in ms {
                v.visit_ptr(s);
            }
        }
        // 6. Pre-materialized object template slots across all loaded modules.
        for mod_tmpls in &mut self.obj_tmpl_slots {
            for tmpl in mod_tmpls {
                for sv in tmpl.iter_mut() {
                    v.visit_small_value(sv);
                }
            }
        }
        // 7. Pending exception.
        v.visit_value(&mut self.pending_exception);
        // 8. Queued microtasks.
        for job in &mut self.microtasks {
            v.visit_value(&mut job.callback);
            v.visit_value(&mut job.arg);
            v.visit_ptr(&mut job.child);
        }
        // 9. Bound native callbacks: visited on minor GC to evacuate nursery captures;
        //    during major GC, tracing and retention are driven strictly by live NativeFnCells!
        if !self.callback_gc.active {
            for cb in &mut self.bound_callbacks {
                cb.visit_slots(v);
            }
        }
        for (p, _) in &mut self.proto_root_shapes {
            v.visit_ptr(p);
        }
        // 10. Persistent Tier-3 HostRoot / HostPromise handles.
        for slot in &mut self.host_roots {
            if slot.live {
                v.visit_value(&mut slot.value);
            }
        }
        // 11. Internal Web Core realm bridge slots.
        for slot in &mut self.web_slots {
            v.visit_value(slot);
        }
    }

    fn begin_major_gc(&mut self) {
        self.cap_table.begin_gc_mark();
        self.callback_gc.begin(
            &mut self.bound_callbacks,
            &mut self.promise_settled,
            &mut self.combinator_remaining,
            &mut self.settled_pins,
            &mut self.counter_pins,
        );
    }

    fn on_live_native_fn(
        &mut self,
        builtin_id: u32,
        bound_cap: &mut u32,
        visitor: &mut dyn SlotVisitor,
    ) {
        self.callback_gc
            .on_live_native_fn(builtin_id, bound_cap, visitor);
    }

    fn on_live_host_cap(&mut self, slot: u32, aux: u16) {
        self.cap_table.mark_live(slot, aux);
    }

    fn finish_major_gc(&mut self, commit: bool) {
        if commit {
            self.cap_table.sweep_unmarked();
        }
        self.callback_gc.finish(
            commit,
            &mut self.bound_callbacks,
            &mut self.promise_settled,
            &mut self.combinator_remaining,
        );
    }
}

#[derive(Debug, Clone)]
pub enum VmError {
    Verify(String),
    Thrown(String),
    OutOfMemory,
    BudgetExceeded,
    Internal(String),
}

impl core::fmt::Display for VmError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Verify(s) => write!(f, "verify error: {s}"),
            Self::Thrown(s) => write!(f, "uncaught exception: {s}"),
            Self::OutOfMemory => write!(f, "out of memory"),
            Self::BudgetExceeded => write!(f, "execution budget exceeded"),
            Self::Internal(s) => write!(f, "internal error: {s}"),
        }
    }
}

impl std::error::Error for VmError {}

pub type HostCapFn = Box<dyn FnMut(&mut Vm, HostCap, &[Value]) -> Result<Value, Value>>;
pub type PrintSinkFn = Box<dyn FnMut(&str)>;
pub type EvalCompilerFn = Box<dyn FnMut(&mut Vm, &str) -> Result<Value, Value>>;

/// Outcome of a stepped/resumable execution (`run_module_stepped` / `resume_with_fuel`).
#[derive(Copy, Clone, Debug)]
pub enum RunOutcome {
    Completed(Value),
    OutOfFuel,
}

pub struct VmConfig {
    pub max_heap_bytes: usize,
    pub fuel_budget: u64,
    pub nested_overdraw_cap: u64,
    pub lockdown: bool,
    pub allow_eval: bool,
    pub host_env: HostEnv,
}

impl Default for VmConfig {
    fn default() -> Self {
        Self {
            max_heap_bytes: DEFAULT_MAX_HEAP_BYTES,
            fuel_budget: u64::MAX,
            nested_overdraw_cap: DEFAULT_NESTED_OVERDRAW_CAP,
            lockdown: true,
            allow_eval: false,
            host_env: HostEnv::default(),
        }
    }
}

unsafe extern "C" {
    pub(crate) fn ibex_dispatch_enter(
        state: *mut VmState,
        ip: *const u8,
        regs: *mut u64,
        cage: *mut u8,
        ics: *mut Pic4,
        budget: u32,
    ) -> i32;
}

pub struct Vm {
    pub heap: Heap,
    pub roots: VmRoots,
    pub shapes: ShapeTable,
    pub wk: WellKnownAtoms,
    pub regexps: RegExpCache,
    pub symbols: SymbolTable,
    pub state: Box<VmState>,
    pub by_val_get: Box<[ByValEntry; 64]>,
    pub by_val_put: Box<[ByValEntry; 64]>,
    pub modules: Vec<LoadedModule>,
    pub active_module: u32,
    pub host_cap_handler: Option<HostCapFn>,
    pub(crate) runtime_profile: crate::modules_rt::RuntimeProfile,
    pub(crate) capability_resolver: Option<Box<dyn crate::modules_rt::CapabilityResolver>>,
    pub eval_compiler: Option<EvalCompilerFn>,
    /// Optional opt-in profiler sink (LLP 0005.004); `None` by default with zero hot-path overhead.
    pub profiler: Option<Box<dyn crate::inspect_hooks::ProfilerSink>>,
    pub locked_down: bool,
    pub allow_eval: bool,
    pub host_env: HostEnv,
    #[cfg(feature = "intl")]
    pub(crate) intl_state: crate::intl_bridge::IntlState,
    pub start_instant: std::time::Instant,
    pub(crate) system_origin_ms: Option<f64>,
    pub(crate) last_perf_now_ms: f64,
    pub abort_hooks: std::sync::Arc<AbortHookTable>,
    pub rng_state: u64,
    pub(crate) entropy_draws: u64,
    pub(crate) deadline: Option<std::time::Instant>,
    pub(crate) timed_out: bool,
    pub print_sink: Option<PrintSinkFn>,
    pub slow_get_by_id_cnt: u64,
    pub slow_put_by_id_cnt: u64,
    pub slow_new_obj_cnt: u64,
    pub slow_call_cnt: u64,
    pub slow_budget_cnt: u64,
    pub pause_pending: bool,
    pub nested_overdraw_used: u64,
    pub nested_overdraw_cap: u64,
    pub(crate) nested_rust_depth: u32,
    pub(crate) overdraw_slice_active: bool,
    pub(crate) overdraw_exceeded: bool,
    pub(crate) restore_unlimited_after_drain: bool,
    pub(crate) null_proto_root_shape: u32,
    pub(crate) iter_obj_shape: u32,
    pub(crate) iter_result_shape: u32,
    pub(crate) match_props_shape: u32,
    pub(crate) fast_array_iter_epoch: u32,
    pub(crate) construct_targets: Vec<(usize, usize)>,
    pub(crate) prelude_cap_invoked: bool,
    pub(crate) fast_array_iter_ok: bool,
    pub(crate) regexp_test_epoch: u32,
    pub(crate) regexp_test_ok: bool,
    pub(crate) regexp_lit_cache: Box<[(u32, u32, u32, u32); 64]>,
    pub(crate) regexp_lit_cache_gc: u64,
    pub(crate) last_template_id: u64,
    pub(crate) regexp_scratch: Option<crate::regexp_exec::ExecScratch>,
}

impl Vm {
    /// Allocate an uninitialized VM shell (used by `snapshot::restore_snapshot`).
    pub fn new_empty(cfg: VmConfig) -> Result<Self, VmError> {
        let heap = Heap::new(cfg.max_heap_bytes)
            .map_err(|e| VmError::Internal(e.to_owned()))?;
        let mut reg_stack = vec![Value(0); DEFAULT_REG_STACK_LEN].into_boxed_slice();
        let mut frames = vec![CallFrame::zeroed(); DEFAULT_MAX_FRAMES].into_boxed_slice();
        let cage_base = heap.cage_base();
        let nursery_start = heap.nursery_start;
        let nursery_end = heap.nursery_end;
        let nursery_ptr = heap.nursery_ptr;
        let gc_stress = if heap.gc_stress { 1 } else { 0 };

        let mut by_val_get = Box::new([ByValEntry::default(); 64]);
        let mut by_val_put = Box::new([ByValEntry::default(); 64]);
        let ascii_chars = Box::new([HeapPtr32::NULL; 128]);
        let ascii_chars_ptr = ascii_chars.as_ptr();

        let state = Box::new(VmState {
            vm_ptr: core::ptr::null_mut(),
            cage_base,
            nursery_ptr,
            nursery_start,
            nursery_end,
            nursery_size: nursery_end - nursery_start,
            fp: frames.as_mut_ptr(),
            frames_base: frames.as_mut_ptr(),
            frames_end: unsafe { frames.as_mut_ptr().add(frames.len()) },
            entry_fp: frames.as_mut_ptr(),
            reg_stack_base: reg_stack.as_mut_ptr() as *mut u64,
            reg_stack_end: unsafe { (reg_stack.as_mut_ptr() as *mut u64).add(reg_stack.len()) },
            funcs: core::ptr::null_mut(),
            num_funcs: 0,
            proto_epoch: 1,
            obj_tmpls: core::ptr::null_mut(),
            num_obj_tmpls: 0,
            empty_shape_id: 1,
            global_obj: HeapPtr32::NULL,
            object_proto: HeapPtr32::NULL,
            array_proto: HeapPtr32::NULL,
            function_proto: HeapPtr32::NULL,
            exception: Value::UNDEFINED,
            return_val: Value::UNDEFINED,
            status: DISPATCH_OK,
            fuel_remaining: cfg.fuel_budget.min(u32::MAX as u64) as u32,
            gc_stress,
            pad0: 0,
            cur_ip: core::ptr::null(),
            consts: core::ptr::null(),
            typeof_strs: [HeapPtr32::NULL; 8],
            fuel_remaining_u64: cfg.fuel_budget,
            fuel_spent: 0,
            fuel_slice_granted: 0,
            fuel_budget_left: 0,
            paused_regs: core::ptr::null_mut(),
            paused_ics: core::ptr::null_mut(),
            mod_strings: core::ptr::null(),
            num_mod_strings: 0,
            pad1: 0,
            by_val_get: by_val_get.as_mut_ptr(),
            by_val_put: by_val_put.as_mut_ptr(),
            arr_tmpls: core::ptr::null_mut(),
            num_arr_tmpls: 0,
            aot_depth: 0,
            cur_module_id: 0,
            ascii_chars: ascii_chars_ptr,
            map_proto: HeapPtr32::NULL,
            set_proto: HeapPtr32::NULL,
            regexp_proto: HeapPtr32::NULL,
        });

        let mut atoms = AtomTable::with_capacity(0);
        atoms.set_limit(heap.max_heap_bytes);
        let wk = WellKnownAtoms::default();

        Ok(Self {
            heap,
            roots: VmRoots {
                reg_stack,
                frames,
                active_frames: 0,
                handles: Vec::with_capacity(64),
                intrinsics: Intrinsics::default(),
                atoms,
                mod_strings: Vec::new(),
                obj_tmpl_slots: Vec::new(),
                pending_exception: Value::UNDEFINED,
                microtasks: VecDeque::new(),
                bound_callbacks: Vec::new(),
                promise_settled: Vec::new(),
                combinator_remaining: Vec::new(),
                settled_pins: Vec::new(),
                counter_pins: Vec::new(),
                callback_gc: MajorCallbackGc::default(),
                proto_root_shapes: Vec::new(),
                host_roots: Vec::new(),
                host_root_free: Vec::new(),
                live_host_roots: 0,
                cap_table: CapTable::new(),
                empty_str: HeapPtr32::NULL,
                ascii_chars,
                iter_proto: HeapPtr32::NULL,
                web_slots: [Value::UNDEFINED; 4],
                abort_signal_atom: 0,
            },
            shapes: ShapeTable {
                shapes: Vec::new(),
                proto_epoch: 1,
                frozen_empty_shape: 0,
                mutation_epoch: 0,
                approx_bytes: 0,
                charged_bytes: 0,
            },
            wk,
            regexps: RegExpCache::default(),
            symbols: SymbolTable::default(),
            state,
            by_val_get,
            by_val_put,
            modules: Vec::new(),
            active_module: 0,
            host_cap_handler: None,
            runtime_profile: crate::modules_rt::RuntimeProfile::default(),
            capability_resolver: None,
            eval_compiler: None,
            profiler: None,
            locked_down: false,
            allow_eval: cfg.allow_eval,
            host_env: cfg.host_env,
            #[cfg(feature = "intl")]
            intl_state: crate::intl_bridge::IntlState::default(),
            start_instant: std::time::Instant::now(),
            system_origin_ms: None,
            last_perf_now_ms: 0.0,
            abort_hooks: std::sync::Arc::new(AbortHookTable::default()),
            rng_state: 0x9e37_79b9_7f4a_7c15,
            entropy_draws: 0,
            deadline: None,
            timed_out: false,
            print_sink: None,
            slow_get_by_id_cnt: 0,
            slow_put_by_id_cnt: 0,
            slow_new_obj_cnt: 0,
            slow_call_cnt: 0,
            slow_budget_cnt: 0,
            pause_pending: false,
            nested_overdraw_used: 0,
            nested_overdraw_cap: cfg.nested_overdraw_cap,
            nested_rust_depth: 0,
            overdraw_slice_active: false,
            overdraw_exceeded: false,
            restore_unlimited_after_drain: false,
            null_proto_root_shape: 0,
            iter_obj_shape: 0,
            iter_result_shape: 0,
            match_props_shape: 0,
            fast_array_iter_epoch: 0,
            construct_targets: Vec::new(),
            prelude_cap_invoked: false,
            fast_array_iter_ok: false,
            regexp_test_epoch: 0,
            regexp_test_ok: false,
            regexp_lit_cache: Box::new([(0, 0, 0, 0); 64]),
            regexp_lit_cache_gc: u64::MAX,
            last_template_id: 0,
            regexp_scratch: Some(crate::regexp_exec::ExecScratch::default()),
        })
    }

    pub fn new(cfg: VmConfig) -> Result<Self, VmError> {
        let lockdown = cfg.lockdown;
        let mut vm = Self::new_empty(cfg)?;
        vm.roots.atoms = AtomTable::new();
        vm.roots.atoms.set_limit(vm.heap.max_heap_bytes);
        vm.wk = WellKnownAtoms::intern_all(&mut vm.roots.atoms);
        vm.shapes = ShapeTable::new();
        init_intrinsics(&mut vm).map_err(|_| VmError::OutOfMemory)?;
        if lockdown {
            vm.lockdown_intrinsics();
        } else {
            let op = vm.roots.intrinsics.object_proto;
            object::mark_as_prototype_chain(&mut vm, op);
        }
        vm.sync_atom_aux_bytes().map_err(|_| VmError::OutOfMemory)?;
        vm.sync_state_from_heap();
        Ok(vm)
    }

    pub fn register_bound_callback(&mut self, cb: BoundCallback) -> u32 {
        let id = self.roots.bound_callbacks.len() as u32;
        self.roots.bound_callbacks.push(cb);
        id
    }

    /// Register `cb` and bind it onto an already-allocated `NativeFnCell` with zero intervening allocations.
    pub fn attach_bound_callback(&mut self, nf_ptr: HeapPtr32, cb: BoundCallback) -> u32 {
        let id = self.register_bound_callback(cb);
        unsafe {
            let nf = self.heap.ptr_to_raw(nf_ptr) as *mut ibex_heap::NativeFnCell;
            (*nf).bound_cap = id;
        }
        id
    }

    pub(crate) fn pin_promise_settled(&mut self, initial: bool) -> usize {
        let id = self.roots.promise_settled.len() as u32;
        self.roots.promise_settled.push(initial);
        let pin = self.roots.settled_pins.len();
        self.roots.settled_pins.push(id);
        pin
    }

    #[inline]
    pub(crate) fn pinned_settled(&self, pin: usize) -> u32 {
        self.roots.settled_pins[pin]
    }

    #[inline]
    pub(crate) fn unpin_settled(&mut self, pin: usize) {
        self.roots.settled_pins.truncate(pin);
    }

    pub(crate) fn pin_combinator_remaining(&mut self, count: u32) -> usize {
        let id = self.roots.combinator_remaining.len() as u32;
        self.roots.combinator_remaining.push(count);
        let pin = self.roots.counter_pins.len();
        self.roots.counter_pins.push(id);
        pin
    }

    #[inline]
    pub(crate) fn pinned_counter(&self, pin: usize) -> u32 {
        self.roots.counter_pins[pin]
    }

    #[inline]
    pub(crate) fn unpin_counter(&mut self, pin: usize) {
        self.roots.counter_pins.truncate(pin);
    }

    pub fn drain_microtasks(&mut self) -> Result<(), VmError> {
        crate::promise::drain_microtasks(self)
    }

    #[inline(always)]
    pub fn push_root(&mut self, v: Value) -> usize {
        let idx = self.roots.handles.len();
        self.roots.handles.push(v);
        idx
    }

    #[inline(always)]
    pub fn root_at(&self, idx: usize) -> Value {
        self.roots.handles[idx]
    }

    #[inline(always)]
    pub fn set_root(&mut self, idx: usize, v: Value) {
        self.roots.handles[idx] = v;
    }

    #[inline(always)]
    pub fn pop_roots(&mut self, saved_len: usize) {
        self.roots.handles.truncate(saved_len);
    }

    #[inline(always)]
    pub fn sync_heap_from_state(&mut self) {
        self.heap.nursery_ptr = self.state.nursery_ptr;
        if self.state.fp >= self.state.frames_base {
            let depth = (self.state.fp as usize - self.state.frames_base as usize)
                / core::mem::size_of::<CallFrame>();
            if self.roots.active_frames > 0 || depth > 0 {
                self.roots.active_frames = (depth + 1).min(self.roots.frames.len());
            }
        }
    }

    /// Update only `proto_epoch` and invalidate `ByVal` caches without touching `nursery_ptr`
    /// (prevents non-allocating epoch bumps like `Object.freeze` from rewinding C's bump cursor!).
    #[inline(always)]
    pub fn sync_epoch_and_caches(&mut self) {
        if self.state.proto_epoch != self.shapes.proto_epoch {
            self.by_val_get.fill(ByValEntry::default());
            self.by_val_put.fill(ByValEntry::default());
            self.state.proto_epoch = self.shapes.proto_epoch;
        }
    }

    #[inline(always)]
    pub fn sync_state_from_heap(&mut self) {
        self.state.nursery_ptr = self.heap.nursery_ptr;
        let rem = self.heap.max_heap_bytes.saturating_sub(self.heap.charged_bytes());
        self.state.nursery_end = self.heap.nursery_end.min(self.heap.nursery_ptr.saturating_add(rem.min(u32::MAX as usize) as u32));
        self.state.cage_base = self.heap.cage_base();
        self.state.global_obj = self.roots.intrinsics.global_obj;
        self.state.object_proto = self.roots.intrinsics.object_proto;
        self.state.array_proto = self.roots.intrinsics.array_proto;
        self.state.function_proto = self.roots.intrinsics.function_proto;
        self.state.map_proto = self.roots.intrinsics.map_proto;
        self.state.set_proto = self.roots.intrinsics.set_proto;
        self.state.regexp_proto = self.roots.intrinsics.regexp_proto;
        self.sync_epoch_and_caches();
        self.state.typeof_strs = self.roots.intrinsics.typeof_strs;
        if let Some(ms) = self.roots.mod_strings.get(self.active_module as usize) {
            self.state.mod_strings = ms.as_ptr();
            self.state.num_mod_strings = ms.len() as u32;
        } else {
            self.state.mod_strings = core::ptr::null();
            self.state.num_mod_strings = 0;
        }
    }

    /// GC-safe external payload allocation synchronized with `VmState` (syncs `fp` and `nursery_ptr`!).
    pub fn alloc_external_gc(&mut self, data: Box<[u8]>) -> Result<(u32, *const u8), OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let res = self.heap.alloc_external_gc(data, &mut self.roots).inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok((res.0, res.1 as *const u8))
    }

    /// Fallible, cap-checked atom interning charged to `Heap::charge_aux`.
    #[inline]
    pub fn try_intern_atom(&mut self, s: &str) -> Result<u32, OutOfMemory> {
        self.roots.atoms.try_intern(&mut self.heap, s)
    }

    /// Charge any pending `AtomTable`, `ShapeTable`, and `SymbolTable` growth to `Heap::charge_aux`, latching `DISPATCH_OOM` on failure.
    #[inline]
    pub(crate) fn sync_atom_aux_bytes(&mut self) -> Result<(), OutOfMemory> {
        self.roots.atoms.sync_to_heap(&mut self.heap).inspect_err(|_| {
            self.state.status = DISPATCH_OOM;
        })?;
        self.shapes.sync_to_heap(&mut self.heap).inspect_err(|_| {
            self.state.status = DISPATCH_OOM;
        })?;
        self.symbols.sync_to_heap(&mut self.heap).inspect_err(|_| {
            self.state.status = DISPATCH_OOM;
        })
    }

    /// GC-safe allocation synchronized with `VmState`.
    pub fn alloc_gc(&mut self, size: usize) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        self.sync_atom_aux_bytes()?;
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = self.heap.alloc_gc(size, &mut self.roots).inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            // Invalidate any prototype-holder PIC entries whose HeapPtr32 moved during GC.
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    /// Pack a 64-bit `Value` into a 32-bit `SmallValue`, allocating a `BoxedDouble` if needed.
    #[inline]
    pub fn pack_small_value(&mut self, v: Value) -> Result<SmallValue, OutOfMemory> {
        match SmallValue::try_pack_inline(v) {
            Ok(sv) => Ok(sv),
            Err(n) => {
                let ptr = self.alloc_gc(core::mem::size_of::<BoxedDoubleCell>())?;
                unsafe {
                    let cell = self.heap.ptr_to_raw(ptr) as *mut BoxedDoubleCell;
                    (*cell).header = CellHeader::new(CellKind::BoxedDouble, 0, 0, 0);
                    (*cell).value = if n.is_nan() {
                        f64::from_bits(ibex_value::CANONICAL_NAN_BITS)
                    } else {
                        n
                    };
                }
                Ok(SmallValue::from_boxed_double(ptr))
            }
        }
    }

    /// Unpack a 32-bit `SmallValue` into a 64-bit `Value`.
    #[inline(always)]
    pub fn unpack_small_value(&self, sv: SmallValue) -> Value {
        match sv.unpack_inline() {
            Ok(v) => v,
            Err(ptr) => unsafe {
                let cell = &*(self.heap.ptr_to_raw(ptr) as *const BoxedDoubleCell);
                Value(cell.value.to_bits())
            },
        }
    }

    pub fn alloc_str(&mut self, s: &str) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_rust_string(&mut self.heap, s, &mut self.roots).inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    pub fn alloc_ascii(&mut self, bytes: &[u8]) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_ascii_string(&mut self.heap, bytes, &mut self.roots).inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    /// Fast nursery-first ASCII string allocation with deferred hash (`hash = 0`),
    /// avoiding per-byte FNV-1a hashing in `JSON.parse` / `JSON.stringify` / `concat`.
    #[inline]
    pub fn alloc_ascii_fast(&mut self, bytes: &[u8]) -> Result<HeapPtr32, OutOfMemory> {
        let len = bytes.len();
        if !self.heap.gc_stress && !self.heap.is_poisoned() && len <= ibex_heap::LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
            let sz = ibex_heap::string_inline_size(len) as u32;
            let next = self.state.nursery_ptr.wrapping_add(sz);
            if next <= self.state.nursery_end {
                let off = self.state.nursery_ptr;
                self.state.nursery_ptr = next;
                self.heap.nursery_ptr = next;
                let ptr = HeapPtr32::new(off);
                unsafe {
                    let raw = self.state.cage_base.add(off as usize);
                    let cell = raw as *mut ibex_heap::StringInlineCell;
                    (*cell).header = CellHeader::new(CellKind::StringInline, 0, 0, len as u32);
                    (*cell).hash = 0;
                    (*cell).byte_len = len as u32;
                    core::ptr::copy_nonoverlapping(
                        bytes.as_ptr(),
                        raw.add(core::mem::size_of::<ibex_heap::StringInlineCell>()),
                        len,
                    );
                }
                return Ok(ptr);
            }
        }
        self.alloc_ascii(bytes)
    }

    pub fn alloc_ascii_owned(&mut self, bytes: Vec<u8>) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_ascii_owned(&mut self.heap, bytes, &mut self.roots).inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    pub fn alloc_utf16_raw(&mut self, raw_bytes: Vec<u8>) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_utf16_raw_bytes(&mut self.heap, raw_bytes, &mut self.roots).inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    pub fn alloc_utf16(&mut self, units: &[u16]) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_utf16_string(&mut self.heap, units, &mut self.roots).inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    /// Complete shared intrinsic-graph hardening (`immutable_prototype` + frozen intrinsics,
    /// leaving `globalThis` extensible while making all intrinsic global bindings non-writable /
    /// non-configurable).
    ///
    /// @ref LLP 0001#5-capability-security-invariants-phase-1 — complete shared intrinsic-graph hardening
    /// @ref LLP 0006.005#1-zero-ambient-authority--hardened-primordials-native-lockdown — native lockdown
    pub fn lockdown_intrinsics(&mut self) {
        self.lockdown_intrinsics_with_options(false);
    }

    /// Harden all intrinsics, methods, and `console` (`FLAG_FROZEN | FLAG_IMMUTABLE_PROTO`),
    /// mark all intrinsic bindings on `globalThis` as `writable: false, configurable: false`,
    /// and optionally freeze `globalThis` itself when `freeze_global_this == true` (for
    /// multi-package `JsSession`s).
    pub fn lockdown_intrinsics_with_options(&mut self, freeze_global_this: bool) {
        let protos = [
            self.roots.intrinsics.object_proto,
            self.roots.intrinsics.array_proto,
            self.roots.intrinsics.function_proto,
            self.roots.intrinsics.string_proto,
            self.roots.intrinsics.number_proto,
            self.roots.intrinsics.boolean_proto,
            self.roots.intrinsics.error_proto,
            self.roots.intrinsics.type_error_proto,
            self.roots.intrinsics.range_error_proto,
            self.roots.intrinsics.reference_error_proto,
            self.roots.intrinsics.syntax_error_proto,
            self.roots.intrinsics.array_buffer_proto,
            self.roots.intrinsics.uint8_array_proto,
            self.roots.intrinsics.int32_array_proto,
            self.roots.intrinsics.float64_array_proto,
            self.roots.intrinsics.math_obj,
            self.roots.intrinsics.json_obj,
            self.roots.intrinsics.date_obj,
            self.roots.intrinsics.console_obj,
            self.roots.intrinsics.object_ctor,
            self.roots.intrinsics.array_ctor,
            self.roots.intrinsics.function_ctor,
            self.roots.intrinsics.string_ctor,
            self.roots.intrinsics.number_ctor,
            self.roots.intrinsics.boolean_ctor,
            self.roots.intrinsics.error_ctor,
            self.roots.intrinsics.type_error_ctor,
            self.roots.intrinsics.range_error_ctor,
            self.roots.intrinsics.reference_error_ctor,
            self.roots.intrinsics.syntax_error_ctor,
            self.roots.intrinsics.array_buffer_ctor,
            self.roots.intrinsics.uint8_array_ctor,
            self.roots.intrinsics.int32_array_ctor,
            self.roots.intrinsics.float64_array_ctor,
            self.roots.intrinsics.regexp_proto,
            self.roots.intrinsics.promise_proto,
            self.roots.intrinsics.map_proto,
            self.roots.intrinsics.set_proto,
            self.roots.intrinsics.weakmap_proto,
            self.roots.intrinsics.weakset_proto,
            self.roots.intrinsics.weakref_proto,
            self.roots.intrinsics.symbol_proto,
            self.roots.intrinsics.bigint_proto,
            self.roots.intrinsics.date_proto,
            self.roots.intrinsics.regexp_ctor,
            self.roots.intrinsics.promise_ctor,
            self.roots.intrinsics.map_ctor,
            self.roots.intrinsics.set_ctor,
            self.roots.intrinsics.weakmap_ctor,
            self.roots.intrinsics.weakset_ctor,
            self.roots.intrinsics.weakref_ctor,
            self.roots.intrinsics.symbol_ctor,
            self.roots.intrinsics.bigint_ctor,
            self.roots.intrinsics.proxy_ctor,
            self.roots.intrinsics.reflect_obj,
        ];
        for ptr in protos {
            if !ptr.is_null() {
                object::freeze_intrinsic(self, ptr);
            }
        }
        #[cfg(feature = "intl")]
        crate::intl_bridge::lockdown_intl_intrinsics(self);

        // Freeze all intrinsic callables/objects installed on globalThis, then harden globalThis bindings.
        let g = self.roots.intrinsics.global_obj;
        if !g.is_null() {
            let g_shape = unsafe { (*(self.heap.ptr_to_raw(g) as *const ibex_heap::ObjectCell)).header.extra };
            for (_, desc) in self.shapes.own_keys_in_order(g_shape) {
                if (desc.attrs & crate::shape::PROP_ACCESSOR) != 0 { continue; }
                let v = object::read_own_slot(self, g, desc.slot);
                if v.is_object() && let Some(child) = v.as_ptr() && child != g {
                    object::freeze_intrinsic(self, child);
                }
            }
            if freeze_global_this {
                object::freeze_intrinsic(self, g);
            } else {
                let new_g_shape = self.shapes.derive_with_attrs_cleared(
                    g_shape,
                    0,
                    crate::shape::PROP_WRITABLE | crate::shape::PROP_CONFIGURABLE,
                );
                unsafe {
                    let obj = self.heap.ptr_to_raw(g) as *mut ibex_heap::ObjectCell;
                    (*obj).header.extra = new_g_shape;
                    (*obj).header.meta |= ibex_heap::FLAG_IMMUTABLE_PROTO;
                }
            }
        }
        self.shapes.bump_proto_epoch();
        self.locked_down = true;
        self.sync_state_from_heap();
    }

    /// Read deterministic realm host environment (clock, default locale, time zone offset).
    #[inline]
    pub fn host_env(&self) -> &HostEnv {
        &self.host_env
    }

    /// Mutably borrow the realm host environment (e.g., to advance a fixed replay clock).
    #[inline]
    pub fn host_env_mut(&mut self) -> &mut HostEnv {
        &mut self.host_env
    }

    /// Read current UTC epoch milliseconds from the realm's `HostEnv::clock`.
    #[inline]
    pub fn now_ms(&self) -> i64 {
        self.host_env.clock.now_ms()
    }

    /// Read always-on separate minor/major GC pause telemetry from this realm's heap.
    ///
    /// @ref LLP 0005.005#3-deterministic-weakref--always-on-minormajor-gc-pause-telemetry — Vm::heap_stats()
    #[inline]
    pub fn heap_stats(&self) -> ibex_heap::HeapStats {
        self.heap.stats()
    }

    #[cfg(feature = "intl")]
    pub fn intl_cache_len(&self) -> (usize, usize) {
        self.intl_state.cache_len()
    }

    /// Explicit deterministic between-turn `WeakRef` clearing checkpoint:
    /// runs a compacting major GC treating `WeakRef` target slots as weak after the strong +
    /// ephemeron fixpoint, clears unmarked targets to `undefined`, and rewrites surviving targets
    /// to their evacuated addresses. Returns the number of cleared `WeakRef` cells.
    ///
    /// Refuses execution if a JS frame is currently active or fuel-paused.
    ///
    /// @ref LLP 0005.005#3-deterministic-weakref--always-on-minormajor-gc-pause-telemetry — Vm::clear_weak_refs()
    pub fn clear_weak_refs(&mut self) -> Result<usize, VmError> {
        if self.is_module_paused_or_active()
            || self.state.pad0 != crate::fuel::TURN_IDLE
            || !self.roots.microtasks.is_empty()
        {
            return Err(VmError::Internal(
                "cannot clear WeakRefs while JS execution or microtasks are pending".into(),
            ));
        }
        self.sync_heap_from_state();
        let cleared = self
            .heap
            .collect_major_clearing_weak_refs(&mut self.roots)
            .map_err(|_| VmError::OutOfMemory)?;
        self.shapes.bump_proto_epoch();
        self.sync_state_from_heap();
        Ok(cleared)
    }

    /// Expose a global property on `globalThis` (used by host/tests to inject a `HostCap` or API).
    pub fn set_global(&mut self, name: &str, val: Value) -> Result<(), VmError> {
        let atom = self.roots.atoms.intern(name);
        let g = self.roots.intrinsics.global_obj;
        object::put_own_prop_unchecked(self, g, atom, val).map_err(|_| VmError::OutOfMemory)
    }

    pub fn get_global(&mut self, name: &str) -> Value {
        let Some(atom) = self.roots.atoms.lookup(name) else {
            return Value::UNDEFINED;
        };
        let g = self.roots.intrinsics.global_obj;
        object::get_prop_by_atom(self, Value::from_object(g), atom)
    }

    /// Load and execute an `.ibc` module's entry function, returning its result `Value`.
    pub fn run_module(&mut self, ibc_bytes: Vec<u8>) -> Result<Value, VmError> {
        match self.run_module_stepped(ibc_bytes)? {
            RunOutcome::Completed(v) => Ok(v),
            RunOutcome::OutOfFuel => Err(VmError::BudgetExceeded),
        }
    }

    /// Invoke any callable JS `Value` via `[[Call]]` (rejecting class constructors).
    #[inline]
    pub fn call_value(&mut self, callee: Value, this_val: Value, args: &[Value]) -> Result<Value, Value> {
        self.call_value_inner(callee, this_val, args, false)
    }
    /// Invoke a constructor (`new` / `super()`) preserving `this_val` and allowing class constructors.
    #[inline]
    pub fn construct_closure(&mut self, callee: Value, this_val: Value, args: &[Value]) -> Result<Value, Value> {
        self.call_value_inner(callee, this_val, args, true)
    }
    fn call_value_inner(&mut self, callee: Value, this_val: Value, args: &[Value], allow_class_ctor: bool) -> Result<Value, Value> {
        if !callee.is_object() { return Err(self.make_type_error("value is not a function")); }
        let saved = self.push_root(callee);
        self.push_root(this_val);
        let arg_base = self.roots.handles.len();
        for &a in args { self.push_root(a); }
        let ptr = self.root_at(saved).as_ptr().unwrap();
        let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
        let n = args.len();
        let mut stack_args = [Value::UNDEFINED; 8];
        let heap_args: Vec<Value>;
        let live_args: &[Value] = if n <= 8 {
            for (i, slot) in stack_args.iter_mut().enumerate().take(n) { *slot = self.root_at(arg_base + i); }
            &stack_args[..n]
        } else {
            heap_args = (0..n).map(|i| self.root_at(arg_base + i)).collect();
            &heap_args
        };
        let res = match hdr.kind() {
            Some(CellKind::Closure) => {
                let (fn_id, mod_id) = unsafe {
                    let cl = &*(self.heap.ptr_to_raw(ptr) as *const ClosureCell);
                    (cl.header.extra, cl.module_id)
                };
                if !allow_class_ctor
                    && let Some(m) = self.modules.get(mod_id as usize)
                    && let Some(fm) = m.func_metas.get(fn_id as usize)
                    && (fm.flags & ibex_bc::FUNC_FLAG_CLASS_CTOR) != 0
                {
                    self.pop_roots(saved);
                    return Err(self.make_type_error("Class constructor cannot be invoked without 'new'"));
                }
                let code_ptr = match self.ensure_verified_in(mod_id, fn_id) {
                    Ok(p) => p,
                    Err(e) => {
                        self.pop_roots(saved);
                        return Err(self.make_type_error(&e.to_string()));
                    }
                };
                let live_callee = self.root_at(saved);
                let live_this = self.root_at(saved + 1);
                match self.enter_closure_in(mod_id, fn_id, code_ptr, live_callee, live_this, live_args)
                {
                    Ok(v) => Ok(v),
                    Err(VmError::Thrown(_)) => Err(self.roots.pending_exception),
                    Err(VmError::BudgetExceeded) => {
                        self.state.status = DISPATCH_BUDGET;
                        Err(Value::UNDEFINED)
                    }
                    Err(VmError::OutOfMemory) => {
                        self.state.status = DISPATCH_OOM;
                        Err(Value::UNDEFINED)
                    }
                    Err(e) => Err(self.make_type_error(&e.to_string())),
                }
            }
            Some(CellKind::NativeFn) => {
                let (extra, aux, bound_cap, name_str) = unsafe {
                    let nf = &*(self.heap.ptr_to_raw(ptr) as *const ibex_heap::NativeFnCell);
                    (nf.header.extra, nf.header.aux(), nf.bound_cap, nf.name_str)
                };
                let bid = BuiltinId::from_u32(extra);
                if allow_class_ctor {
                    let live_this = self.root_at(saved + 1);
                    crate::object_es2024::construct_native_builtin(self, bid, aux, name_str, live_this, live_args, bound_cap)
                } else if bid.requires_new() {
                    Err(self.make_type_error("Class constructor cannot be invoked without 'new'"))
                } else {
                    let live_this = self.root_at(saved + 1);
                    self.dispatch_native(bid, aux, name_str, live_this, live_args, bound_cap)
                }
            }
            Some(CellKind::Proxy) => {
                let live_this = self.root_at(saved + 1);
                crate::collections::proxy_apply(self, ptr, live_this, live_args)
            }
            _ => Err(self.make_type_error("value is not a function")),
        };
        self.pop_roots(saved);
        res
    }

    fn enter_closure_in(
        &mut self,
        mod_id: u32,
        fn_id: u32,
        code_ptr: *const u8,
        closure_val: Value,
        this_val: Value,
        args: &[Value],
    ) -> Result<Value, VmError> {
        match self.enter_closure_inner(mod_id, fn_id, code_ptr, closure_val, this_val, args, false)?
        {
            RunOutcome::Completed(v) => Ok(v),
            RunOutcome::OutOfFuel => Err(VmError::BudgetExceeded),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn enter_closure_inner(
        &mut self,
        mod_id: u32,
        fn_id: u32,
        code_ptr: *const u8,
        closure_val: Value,
        this_val: Value,
        args: &[Value],
        allow_pause: bool,
    ) -> Result<RunOutcome, VmError> {
        if self.heap.is_poisoned() {
            return Err(VmError::OutOfMemory);
        }
        let (num_regs, ics_ptr, aot_fn) = {
            let m = self
                .modules
                .get(mod_id as usize)
                .ok_or_else(|| VmError::Internal(format!("module #{mod_id} not loaded")))?;
            let fm = &m.funcs[fn_id as usize];
            (fm.num_regs as usize, fm.ics, fm.aot_fn)
        };

        self.sync_heap_from_state();

        let prev_active = self.roots.active_frames;
        let prev_entry_fp = self.state.entry_fp;
        let prev_fp = self.state.fp;
        let prev_cur_ip = self.state.cur_ip;
        let prev_mod = self.active_module;
        let reg_offset = if prev_active == 0 {
            0
        } else {
            let top = &self.roots.frames[prev_active - 1];
            let base_addr = self.roots.reg_stack.as_ptr() as usize;
            ((top.regs as usize - base_addr) / core::mem::size_of::<Value>())
                + (top.num_regs as usize)
        };
        let frame_regs = num_regs.max(args.len());
        if frame_regs > u16::MAX as usize
            || reg_offset + frame_regs > self.roots.reg_stack.len()
            || prev_active >= self.roots.frames.len()
        {
            let err = self.make_range_error("Maximum call stack size exceeded");
            self.roots.pending_exception = err;
            return Err(VmError::Thrown("RangeError: Maximum call stack size exceeded".into()));
        }

        // Preserve all incoming arguments (including rest args beyond num_regs) and clear tail slots.
        self.roots.reg_stack[reg_offset..reg_offset + args.len()].copy_from_slice(args);
        for r in &mut self.roots.reg_stack[reg_offset + args.len()..reg_offset + frame_regs] {
            *r = Value::UNDEFINED;
        }

        let regs_ptr = unsafe { self.roots.reg_stack.as_mut_ptr().add(reg_offset) as *mut u64 };
        let frame_ptr = unsafe { self.roots.frames.as_mut_ptr().add(prev_active) };
        let saved_caller_ip = if prev_active > 0 && !prev_cur_ip.is_null() {
            unsafe { prev_cur_ip.add(1) }
        } else {
            core::ptr::null()
        };
        unsafe {
            *frame_ptr = CallFrame {
                saved_ip: saved_caller_ip,
                saved_regs: core::ptr::null_mut(),
                saved_ics: core::ptr::null_mut(),
                regs: regs_ptr,
                closure: closure_val,
                this_val,
                fn_id,
                num_regs: frame_regs as u16,
                dst_reg: 0,
                call_len: 0,
                argc: args.len() as u32,
                pad: 0,
            };
        }
        if self.profiler.is_some() {
            let kind = if prev_active > 0 {
                crate::inspect_hooks::JsBoundaryKind::ReentrantEnter
            } else {
                crate::inspect_hooks::JsBoundaryKind::TopLevelEnter
            };
            self.notify_profiler_js_boundary(kind);
        }
        self.roots.active_frames = prev_active + 1;
        self.state.fp = frame_ptr;
        self.state.entry_fp = frame_ptr;
        self.state.cur_ip = code_ptr;
        self.state.status = DISPATCH_OK;
        self.state.vm_ptr = (self as *mut Vm) as *mut core::ffi::c_void;
        self.activate_module(mod_id);
        self.sync_state_from_heap();

        if prev_active > 0 {
            self.settle_fuel_slice();
            self.nested_rust_depth += 1;
        }
        let mut budget = self.take_fuel_slice();
        if budget == 0 && self.nested_rust_depth > 0 {
            budget = self.take_overdraw_slice();
        }
        if budget == 0 {
            if allow_pause && prev_active == 0 && !self.overdraw_exceeded && !self.timed_out {
                self.state.cur_ip = code_ptr;
                self.state.paused_regs = regs_ptr;
                self.state.paused_ics = ics_ptr;
                return Ok(RunOutcome::OutOfFuel);
            }
            if prev_active > 0 {
                self.nested_rust_depth -= 1;
            }
            self.roots.active_frames = prev_active;
            self.state.entry_fp = prev_entry_fp;
            self.state.fp = prev_fp;
            self.state.cur_ip = prev_cur_ip;
            self.activate_module(prev_mod);
            if self.overdraw_exceeded {
                self.state.status = DISPATCH_BUDGET;
            } else if prev_active > 0 && self.take_fuel_slice() == 0 {
                if self.nested_rust_depth > 0 {
                    let _ = self.take_overdraw_slice();
                } else {
                    self.install_unwind_sentinel_slice();
                }
            }
            return Err(VmError::BudgetExceeded);
        }

        let state_ptr: *mut VmState = &mut *self.state;
        let cage_ptr = self.state.cage_base;
        let status = if let Some(aot) = aot_fn {
            if self.state.aot_depth >= crate::abi::AOT_MAX_DEPTH {
                let err = self.make_range_error("Maximum call stack size exceeded");
                self.state.exception = err;
                self.state.status = DISPATCH_THROW;
                DISPATCH_THROW
            } else {
                self.state.aot_depth += 1;
                let mut ret_raw = Value::UNDEFINED.raw();
                let st = unsafe { aot(state_ptr, frame_ptr, &mut ret_raw) };
                self.state.aot_depth -= 1;
                if st == DISPATCH_OK {
                    self.state.return_val = Value(ret_raw);
                }
                st
            }
        } else {
            unsafe { ibex_dispatch_enter(state_ptr, code_ptr, regs_ptr, cage_ptr, ics_ptr, budget) }
        };
        self.settle_fuel_slice();
        self.sync_heap_from_state();
        if self.profiler.is_some() {
            self.notify_profiler_js_boundary(crate::inspect_hooks::JsBoundaryKind::FrameExit);
        }
        if prev_active > 0 {
            self.nested_rust_depth -= 1;
        }

        if status == DISPATCH_BUDGET && allow_pause && prev_active == 0 && !self.overdraw_exceeded && !self.timed_out {
            self.pause_pending = false;
            return Ok(RunOutcome::OutOfFuel);
        }

        self.roots.active_frames = prev_active;
        self.state.entry_fp = prev_entry_fp;
        self.state.fp = prev_fp;
        self.state.cur_ip = prev_cur_ip;
        self.activate_module(prev_mod);
        if prev_active > 0 {
            if status == DISPATCH_BUDGET || self.overdraw_exceeded {
                self.state.status = DISPATCH_BUDGET;
            } else if self.take_fuel_slice() == 0 {
                if self.nested_rust_depth > 0 {
                    let _ = self.take_overdraw_slice();
                } else {
                    self.install_unwind_sentinel_slice();
                }
            }
        }

        match status {
            DISPATCH_OK => Ok(RunOutcome::Completed(self.state.return_val)),
            DISPATCH_THROW => {
                let exc = self.state.exception;
                self.roots.pending_exception = exc;
                let msg = self.format_value(exc);
                Err(VmError::Thrown(msg))
            }
            DISPATCH_OOM => Err(VmError::OutOfMemory),
            DISPATCH_BUDGET => {
                if prev_active == 0 {
                    self.overdraw_exceeded = false;
                    self.pause_pending = false;
                }
                Err(VmError::BudgetExceeded)
            }
            DISPATCH_VERIFY_ERR => Err(VmError::Verify("bytecode verification failed".into())),
            other => Err(VmError::Internal(format!("unexpected dispatch status {other}"))),
        }
    }
}
