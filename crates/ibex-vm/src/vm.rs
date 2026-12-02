//! Core `Vm`, `VmRoots`, `Intrinsics`, module loading, lazy function verification,
//! and GC-synchronized allocation & execution entrypoints.
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — exact root tracing
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — lazy per-function verify_function

use crate::abi::{
    ArrTmplEntry, ByValEntry, CallFrame, DISPATCH_BUDGET, DISPATCH_OK, DISPATCH_OOM,
    DISPATCH_THROW, DISPATCH_VERIFY_ERR, FuncExecMeta, ObjTmplEntry, Pic4, VmState,
};
use crate::builtins::BuiltinId;
use crate::collections::SymbolTable;
use crate::intrinsics::init_intrinsics;
use crate::object;
use crate::regexp::RegExpCache;
use crate::shape::ShapeTable;
use crate::string::{
    AtomTable, alloc_ascii_owned, alloc_ascii_string, alloc_rust_string, alloc_utf16_raw_bytes,
    alloc_utf16_string, heap_string_to_rust,
};
use std::collections::VecDeque;
use ibex_bc::{
    ExceptionHandler, FunctionMeta, LiteralConst, verify_function, verify_module_header,
};
use ibex_heap::{
    BoxedDoubleCell, CellHeader, CellKind, DEFAULT_MAX_HEAP_BYTES, Heap, OutOfMemory, RootVisitor,
    SlotVisitor,
};
use ibex_value::{HeapPtr32, HostCap, SmallValue, Value};

pub const DEFAULT_REG_STACK_LEN: usize = 65_536;
pub const DEFAULT_MAX_FRAMES: usize = 4_096;
pub const DEFAULT_FUEL_SLICE: u32 = 16_384;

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
    pub symbol_ctor: HeapPtr32,
    pub bigint_ctor: HeapPtr32,
    pub proxy_ctor: HeapPtr32,
    pub reflect_obj: HeapPtr32,
    pub typeof_strs: [HeapPtr32; 8],
}

impl Intrinsics {
    fn all_ptrs_mut(&mut self) -> [&mut HeapPtr32; 54] {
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
            &mut self.symbol_ctor,
            &mut self.bigint_ctor,
            &mut self.proxy_ctor,
            &mut self.reflect_obj,
        ]
    }

    pub fn to_u32_vec(&self) -> Vec<u32> {
        let mut copy = *self;
        let mut out = Vec::with_capacity(62);
        for p in copy.all_ptrs_mut() {
            out.push(p.0);
        }
        for s in self.typeof_strs {
            out.push(s.0);
        }
        out
    }

    pub fn from_u32_slice(slice: &[u32]) -> Option<Self> {
        if slice.len() != 62 {
            return None;
        }
        let mut intr = Self::default();
        for (dst, &v) in intr.all_ptrs_mut().into_iter().zip(slice.iter()) {
            *dst = HeapPtr32::new(v);
        }
        for (i, &v) in slice[54..62].iter().enumerate() {
            intr.typeof_strs[i] = HeapPtr32::new(v);
        }
        Some(intr)
    }

    fn visit(&mut self, v: &mut dyn SlotVisitor) {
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

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum IterKind {
    ArrayValues,
    ArrayKeys,
    ArrayEntries,
    StringChars,
    MapKeys,
    MapValues,
    MapEntries,
    SetValues,
    SetEntries,
}

/// GC-traced state for internal native callbacks (`Promise` resolvers, `Function.bind`,
/// `Proxy.revocable`, and built-in iterators).
#[derive(Clone, Debug)]
pub enum BoundCallback {
    PromiseResolve {
        promise: HeapPtr32,
        settled_id: u32,
    },
    PromiseReject {
        promise: HeapPtr32,
        settled_id: u32,
    },
    PromiseFinally {
        on_finally: Value,
        is_reject: bool,
    },
    PromiseCombStep {
        kind: u8,
        is_reject: bool,
        index: u32,
        out_promise: HeapPtr32,
        results_arr: HeapPtr32,
        counter_id: u32,
        settled_id: u32,
    },
    BoundFn {
        target: Value,
        this_arg: Value,
        preset_args: Vec<Value>,
    },
    ProxyRevoke {
        proxy: HeapPtr32,
    },
    IteratorNext {
        kind: IterKind,
        target: Value,
        index: u32,
    },
}

/// All GC roots owned by a `Vm`, separated from `Heap` for borrow-clean GC tracing.
pub struct VmRoots {
    pub reg_stack: Box<[Value]>,
    pub frames: Box<[CallFrame]>,
    pub active_frames: usize,
    pub handles: Vec<Value>,
    pub intrinsics: Intrinsics,
    pub atoms: AtomTable,
    pub mod_strings: Vec<HeapPtr32>,
    pub obj_tmpl_slots: Vec<Box<[SmallValue]>>,
    pub pending_exception: Value,
    pub microtasks: VecDeque<MicrotaskJob>,
    pub bound_callbacks: Vec<BoundCallback>,
    pub promise_settled: Vec<bool>,
    pub combinator_remaining: Vec<u32>,
    pub proto_root_shapes: Vec<(HeapPtr32, u32)>,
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
        // 4. Cached atom string cells.
        for c in &mut self.atoms.cells {
            v.visit_ptr(c);
        }
        // 5. Lazily materialized module string cells.
        for s in &mut self.mod_strings {
            v.visit_ptr(s);
        }
        // 6. Pre-materialized object template slots.
        for tmpl in &mut self.obj_tmpl_slots {
            for sv in tmpl.iter_mut() {
                v.visit_small_value(sv);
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
        // 9. Bound native callbacks (Promise resolvers, bind, Proxy revoke, iterators).
        for cb in &mut self.bound_callbacks {
            match cb {
                BoundCallback::PromiseResolve { promise, .. }
                | BoundCallback::PromiseReject { promise, .. } => v.visit_ptr(promise),
                BoundCallback::PromiseFinally { on_finally, .. } => v.visit_value(on_finally),
                BoundCallback::PromiseCombStep {
                    out_promise,
                    results_arr,
                    ..
                } => {
                    v.visit_ptr(out_promise);
                    v.visit_ptr(results_arr);
                }
                BoundCallback::BoundFn {
                    target,
                    this_arg,
                    preset_args,
                } => {
                    v.visit_value(target);
                    v.visit_value(this_arg);
                    for a in preset_args {
                        v.visit_value(a);
                    }
                }
                BoundCallback::ProxyRevoke { proxy } => v.visit_ptr(proxy),
                BoundCallback::IteratorNext { target, .. } => v.visit_value(target),
            }
        }
        for (p, _) in &mut self.proto_root_shapes { v.visit_ptr(p); }
    }
}

/// Loaded `.ibc` module with lazy per-function verification state and mutable PICs.
pub struct LoadedModule {
    pub bytes: Box<[u8]>,
    pub funcs: Box<[FuncExecMeta]>,
    pub func_metas: Vec<FunctionMeta>,
    pub ics_storage: Vec<Box<[Pic4]>>,
    pub consts: Box<[f64]>,
    pub mod_str_atoms: Vec<u32>,
    pub obj_tmpls: Box<[ObjTmplEntry]>,
    pub arr_tmpls: Box<[ArrTmplEntry]>,
    pub arr_tmpl_doubles: Vec<Box<[f64]>>,
    pub verified: Vec<bool>,
    pub entry_func: u32,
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
    pub lockdown: bool,
    pub allow_eval: bool,
}

impl Default for VmConfig {
    fn default() -> Self {
        Self {
            max_heap_bytes: DEFAULT_MAX_HEAP_BYTES,
            fuel_budget: u64::MAX,
            lockdown: true,
            allow_eval: false,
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
    pub module: Option<LoadedModule>,
    pub host_cap_handler: Option<HostCapFn>,
    pub eval_compiler: Option<EvalCompilerFn>,
    pub locked_down: bool,
    pub allow_eval: bool,
    pub start_instant: std::time::Instant,
    pub rng_state: u64,
    pub print_sink: Option<PrintSinkFn>,
    pub slow_get_by_id_cnt: u64,
    pub slow_put_by_id_cnt: u64,
    pub slow_new_obj_cnt: u64,
    pub slow_call_cnt: u64,
    pub slow_budget_cnt: u64,
    pub(crate) null_proto_root_shape: u32,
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
        });

        let atoms = AtomTable {
            names: Vec::new(),
            by_name: std::collections::HashMap::new(),
            cells: Vec::new(),
        };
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
                proto_root_shapes: Vec::new(),
            },
            shapes: ShapeTable {
                shapes: Vec::new(),
                proto_epoch: 1,
                frozen_empty_shape: 0,
            },
            wk,
            regexps: RegExpCache::default(),
            symbols: SymbolTable::default(),
            state,
            by_val_get,
            by_val_put,
            module: None,
            host_cap_handler: None,
            eval_compiler: None,
            locked_down: false,
            allow_eval: cfg.allow_eval,
            start_instant: std::time::Instant::now(),
            rng_state: 0x9e37_79b9_7f4a_7c15,
            print_sink: None,
            slow_get_by_id_cnt: 0,
            slow_put_by_id_cnt: 0,
            slow_new_obj_cnt: 0,
            slow_call_cnt: 0,
            slow_budget_cnt: 0,
            null_proto_root_shape: 0,
        })
    }

    pub fn new(cfg: VmConfig) -> Result<Self, VmError> {
        let lockdown = cfg.lockdown;
        let mut vm = Self::new_empty(cfg)?;
        vm.roots.atoms = AtomTable::new();
        vm.wk = WellKnownAtoms::intern_all(&mut vm.roots.atoms);
        vm.shapes = ShapeTable::new();
        init_intrinsics(&mut vm).map_err(|_| VmError::OutOfMemory)?;
        if lockdown {
            vm.lockdown_intrinsics();
        } else {
            let op = vm.roots.intrinsics.object_proto;
            object::mark_as_prototype_chain(&mut vm, op);
        }
        vm.sync_state_from_heap();
        Ok(vm)
    }

    pub fn register_bound_callback(&mut self, cb: BoundCallback) -> u32 {
        let id = self.roots.bound_callbacks.len() as u32;
        self.roots.bound_callbacks.push(cb);
        id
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
        self.state.cage_base = self.heap.cage_base();
        self.state.global_obj = self.roots.intrinsics.global_obj;
        self.state.object_proto = self.roots.intrinsics.object_proto;
        self.state.array_proto = self.roots.intrinsics.array_proto;
        self.state.function_proto = self.roots.intrinsics.function_proto;
        self.sync_epoch_and_caches();
        self.state.typeof_strs = self.roots.intrinsics.typeof_strs;
        self.state.mod_strings = self.roots.mod_strings.as_ptr();
        self.state.num_mod_strings = self.roots.mod_strings.len() as u32;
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

    /// GC-safe allocation synchronized with `VmState`.
    pub fn alloc_gc(&mut self, size: usize) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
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

    /// Complete shared intrinsic-graph hardening (`immutable_prototype` + frozen intrinsics).
    ///
    /// @ref LLP 0001#5-capability-security-invariants-phase-1 — complete shared intrinsic-graph hardening
    pub fn lockdown_intrinsics(&mut self) {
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
            self.roots.intrinsics.symbol_proto,
            self.roots.intrinsics.bigint_proto,
            self.roots.intrinsics.date_proto,
            self.roots.intrinsics.regexp_ctor,
            self.roots.intrinsics.promise_ctor,
            self.roots.intrinsics.map_ctor,
            self.roots.intrinsics.set_ctor,
            self.roots.intrinsics.weakmap_ctor,
            self.roots.intrinsics.weakset_ctor,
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
        self.shapes.bump_proto_epoch();
        self.locked_down = true;
        self.sync_state_from_heap();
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

    /// Stage 1 load: O(1) header verification + lazy function metadata table (zero eager verify or string interning!).
    pub fn load_module(&mut self, ibc_bytes: Vec<u8>) -> Result<(), VmError> {
        if self.heap.is_poisoned() {
            return Err(VmError::OutOfMemory);
        }
        let bytes = ibc_bytes.into_boxed_slice();
        let view = verify_module_header(&bytes).map_err(|e| VmError::Verify(e.to_string()))?;
        let nf = view.header.num_functions as usize;
        let ns = view.header.num_strings as usize;
        let nc = view.header.num_consts as usize;
        let no = view.header.num_obj_tmpls as usize;
        let na = view.header.num_arr_tmpls as usize;
        let entry_func = view.header.entry_func;

        let mut consts = Vec::with_capacity(nc);
        for i in 0..nc {
            consts.push(view.const_f64(i as u16).unwrap_or(f64::NAN));
        }
        let consts = consts.into_boxed_slice();
        let consts_ptr = consts.as_ptr();

        let mut func_metas = Vec::with_capacity(nf);
        let mut funcs = Vec::with_capacity(nf);
        let mut ics_storage = Vec::with_capacity(nf);
        for i in 0..nf {
            let meta = view
                .function_meta(i as u32)
                .ok_or_else(|| VmError::Verify(format!("missing meta for fn#{i}")))?;
            let mut ics = vec![Pic4::default(); (meta.num_ics as usize).max(1)].into_boxed_slice();
            let ics_ptr = ics.as_mut_ptr();
            funcs.push(FuncExecMeta {
                code: core::ptr::null(), // verified lazily on first call!
                ics: ics_ptr,
                consts: consts_ptr,
                aot_fn: None,
                num_regs: meta.num_regs,
                num_params: meta.num_params,
                num_upvalues: meta.num_upvalues,
                num_ics: meta.num_ics,
            });
            func_metas.push(meta);
            ics_storage.push(ics);
        }
        let mut funcs = funcs.into_boxed_slice();
        let mut obj_tmpls = vec![ObjTmplEntry::default(); no].into_boxed_slice();
        let mut arr_tmpls = vec![ArrTmplEntry::default(); na].into_boxed_slice();

        self.roots.mod_strings = vec![HeapPtr32::NULL; ns];
        self.roots.obj_tmpl_slots = vec![Vec::new().into_boxed_slice(); no];

        self.state.funcs = funcs.as_mut_ptr();
        self.state.num_funcs = nf as u32;
        self.state.obj_tmpls = obj_tmpls.as_mut_ptr();
        self.state.num_obj_tmpls = no as u32;
        self.state.arr_tmpls = arr_tmpls.as_mut_ptr();
        self.state.num_arr_tmpls = na as u32;
        self.state.consts = consts_ptr;
        self.state.mod_strings = self.roots.mod_strings.as_ptr();
        self.state.num_mod_strings = ns as u32;

        self.module = Some(LoadedModule {
            bytes,
            funcs,
            func_metas,
            ics_storage,
            consts,
            mod_str_atoms: vec![u32::MAX; ns],
            obj_tmpls,
            arr_tmpls,
            arr_tmpl_doubles: vec![Vec::new().into_boxed_slice(); na],
            verified: vec![false; nf],
            entry_func,
        });
        Ok(())
    }

    /// Stage 2 lazy verification on first invocation of `fn_id`.
    pub fn ensure_verified(&mut self, fn_id: u32) -> Result<*const u8, VmError> {
        let m = self
            .module
            .as_mut()
            .ok_or_else(|| VmError::Internal("no module loaded".into()))?;
        let idx = fn_id as usize;
        if idx >= m.funcs.len() {
            return Err(VmError::Verify(format!("fn_id {fn_id} out of bounds")));
        }
        if m.verified[idx] {
            return Ok(m.funcs[idx].code);
        }
        let view = verify_module_header(&m.bytes).map_err(|e| VmError::Verify(e.to_string()))?;
        verify_function(&view, fn_id).map_err(|e| VmError::Verify(e.to_string()))?;
        let code = view
            .function_code(&m.func_metas[idx])
            .ok_or_else(|| VmError::Verify("code out of bounds".into()))?;
        let ptr = code.as_ptr();
        m.funcs[idx].code = ptr;
        m.verified[idx] = true;
        Ok(ptr)
    }

    /// Lazily resolve a module string ID into a realm `AtomId`.
    pub fn resolve_mod_atom(&mut self, mod_str_id: u32) -> u32 {
        let m = self.module.as_mut().expect("module loaded");
        let idx = mod_str_id as usize;
        if m.mod_str_atoms[idx] != u32::MAX {
            return m.mod_str_atoms[idx];
        }
        let view = verify_module_header(&m.bytes).expect("verified header");
        let se = view.string_entry(mod_str_id).expect("verified str id");
        let atom = if !se.is_two_byte {
            let s = core::str::from_utf8(se.raw).unwrap_or("");
            self.roots.atoms.intern(s)
        } else {
            let units: Vec<u16> = se
                .raw
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&c| u16::from_le_bytes(c))
                .collect();
            let s = String::from_utf16_lossy(&units);
            self.roots.atoms.intern(&s)
        };
        m.mod_str_atoms[idx] = atom;
        atom
    }

    /// Lazily materialize a module string ID into a heap string `HeapPtr32` (cached across calls).
    pub fn get_mod_string(&mut self, mod_str_id: u32) -> Result<HeapPtr32, OutOfMemory> {
        let idx = mod_str_id as usize;
        if !self.roots.mod_strings[idx].is_null() {
            return Ok(self.roots.mod_strings[idx]);
        }
        let (raw_copy, is_two_byte) = {
            let m = self.module.as_ref().expect("module loaded");
            let view = verify_module_header(&m.bytes).expect("verified header");
            let se = view.string_entry(mod_str_id).expect("verified str id");
            (se.raw.to_vec(), se.is_two_byte)
        };
        let ptr = if !is_two_byte {
            // Reuse pre-interned `typeof` strings so `typeof x === "string"` hits pointer equality!
            let matched_typeof = match raw_copy.as_slice() {
                b"undefined" => Some(0),
                b"object" => Some(1),
                b"boolean" => Some(2),
                b"number" => Some(3),
                b"string" => Some(4),
                b"symbol" => Some(5),
                b"bigint" => Some(6),
                b"function" => Some(7),
                _ => None,
            };
            if let Some(ti) = matched_typeof
                && !self.roots.intrinsics.typeof_strs[ti].is_null()
            {
                self.roots.intrinsics.typeof_strs[ti]
            } else {
                self.alloc_ascii(&raw_copy)?
            }
        } else {
            let units: Vec<u16> = raw_copy
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&c| u16::from_le_bytes(c))
                .collect();
            self.alloc_utf16(&units)?
        };
        self.roots.mod_strings[idx] = ptr;
        Ok(ptr)
    }

    /// Lazily materialize an object literal template for inline `NewObjectWithBuffer`.
    pub fn ensure_obj_template(&mut self, tmpl_id: u16) -> Result<(), OutOfMemory> {
        let idx = tmpl_id as usize;
        if self.module.as_ref().unwrap().obj_tmpls[idx].ready != 0 {
            return Ok(());
        }
        let entries = {
            let m = self.module.as_ref().unwrap();
            let view = verify_module_header(&m.bytes).expect("verified header");
            view.obj_template(tmpl_id).expect("verified obj tmpl")
        };
        let mut shape_id = self.shapes.root_shape_id();
        let slot_count = entries.len() as u16;
        let inline_cap = slot_count.max(4);
        let alloc_bytes = ibex_heap::object_size(inline_cap) as u32;
        // Pass 1: resolve all property values and keep them rooted across string allocations.
        let saved = self.roots.handles.len();
        for (str_id, lit) in entries {
            let atom = self.resolve_mod_atom(str_id);
            if let Some((next_shape, _slot)) =
                self.shapes.transition_add(shape_id, atom, crate::shape::PROP_DEFAULT)
            {
                shape_id = next_shape;
            }
            let val = match lit {
                LiteralConst::Undefined => Value::UNDEFINED,
                LiteralConst::Null => Value::NULL,
                LiteralConst::Bool(b) => Value::from_bool(b),
                LiteralConst::F64(n) => Value::from_f64(n),
                LiteralConst::Str(sid) => {
                    let sptr = self.get_mod_string(sid)?;
                    Value::from_string(sptr)
                }
            };
            self.push_root(val);
        }
        // Pass 2: install the boxed SmallValue slice in `self.roots.obj_tmpl_slots[idx]` BEFORE
        // packing so GC traces and updates every previously packed SmallValue (including BoxedDoubles)!
        let boxed = vec![SmallValue::EMPTY; inline_cap as usize].into_boxed_slice();
        let slots_ptr = boxed.as_ptr();
        self.roots.obj_tmpl_slots[idx] = boxed;
        for i in 0..(slot_count as usize) {
            let val = self.root_at(saved + i);
            let sv = self.pack_small_value(val)?;
            self.roots.obj_tmpl_slots[idx][i] = sv;
        }
        self.pop_roots(saved);
        let m = self.module.as_mut().unwrap();
        m.obj_tmpls[idx] = ObjTmplEntry {
            slots: slots_ptr,
            shape_id,
            inline_cap,
            slot_count,
            alloc_bytes,
            ready: 1,
        };
        Ok(())
    }

    /// Lazily materialize an all-numeric array literal template for inline `NewArrayWithBuffer`.
    pub fn ensure_arr_template(&mut self, tmpl_id: u16) {
        let idx = tmpl_id as usize;
        if self.module.as_ref().unwrap().arr_tmpls[idx].ready != 0 {
            return;
        }
        let entries = {
            let m = self.module.as_ref().unwrap();
            let view = verify_module_header(&m.bytes).expect("verified header");
            view.arr_template(tmpl_id).expect("verified arr tmpl")
        };
        let m = self.module.as_mut().unwrap();
        if entries.len() <= 16 && entries.iter().all(|e| matches!(e, LiteralConst::F64(_))) {
            let mut doubles = Vec::with_capacity(entries.len());
            for e in entries {
                if let LiteralConst::F64(n) = e {
                    doubles.push(n);
                }
            }
            let elem_count = doubles.len() as u32;
            let cap = elem_count.max(4);
            let da_bytes = ((16u32 + cap * 8u32) + 7u32) & !7u32;
            let boxed = doubles.into_boxed_slice();
            let ptr = boxed.as_ptr();
            m.arr_tmpl_doubles[idx] = boxed;
            m.arr_tmpls[idx] = ArrTmplEntry {
                doubles: ptr,
                elem_count,
                cap,
                da_bytes,
                ready: 1,
            };
        } else {
            m.arr_tmpls[idx].ready = 2;
        }
    }

    /// Load and execute an `.ibc` module's entry function, returning its result `Value`.
    pub fn run_module(&mut self, ibc_bytes: Vec<u8>) -> Result<Value, VmError> {
        match self.run_module_stepped(ibc_bytes)? {
            RunOutcome::Completed(v) => Ok(v),
            RunOutcome::OutOfFuel => Err(VmError::BudgetExceeded),
        }
    }

    /// Invoke any callable JS `Value` (JS closure or native builtin) — supports re-entrant calls from builtins like `Array.prototype.map`!
    pub fn call_value(
        &mut self,
        callee: Value,
        this_val: Value,
        args: &[Value],
    ) -> Result<Value, Value> {
        if !callee.is_object() {
            return Err(self.make_type_error("value is not a function"));
        }
        let ptr = callee.as_ptr().unwrap();
        let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
        match hdr.kind() {
            Some(CellKind::Closure) => {
                let fn_id = hdr.extra;
                let code_ptr = match self.ensure_verified(fn_id) {
                    Ok(p) => p,
                    Err(e) => return Err(self.make_type_error(&e.to_string())),
                };
                match self.enter_closure(fn_id, code_ptr, callee, this_val, args) {
                    Ok(v) => Ok(v),
                    Err(VmError::Thrown(_)) => Err(self.roots.pending_exception),
                    Err(e) => Err(self.make_type_error(&e.to_string())),
                }
            }
            Some(CellKind::NativeFn) => {
                let (extra, bound_cap) = unsafe {
                    let nf = &*(self.heap.ptr_to_raw(ptr) as *const ibex_heap::NativeFnCell);
                    (nf.header.extra, nf.bound_cap)
                };
                let bid = BuiltinId::from_u32(extra);
                crate::builtins::call_builtin(self, bid, this_val, args, bound_cap)
            }
            Some(CellKind::Proxy) => crate::collections::proxy_apply(self, ptr, this_val, args),
            _ => Err(self.make_type_error("value is not a function")),
        }
    }

    fn enter_closure(
        &mut self,
        fn_id: u32,
        code_ptr: *const u8,
        closure_val: Value,
        this_val: Value,
        args: &[Value],
    ) -> Result<Value, VmError> {
        match self.enter_closure_inner(fn_id, code_ptr, closure_val, this_val, args, false)? {
            RunOutcome::Completed(v) => Ok(v),
            RunOutcome::OutOfFuel => Err(VmError::BudgetExceeded),
        }
    }

    pub(crate) fn enter_closure_inner(
        &mut self,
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
            let m = self.module.as_ref().unwrap();
            let fm = &m.funcs[fn_id as usize];
            (fm.num_regs as usize, fm.ics, fm.aot_fn)
        };

        // Sync fp -> active_frames first so re-entrant native calls from depth >= 2
        // (e.g. Function.prototype.call, Array.map, Promise executor, Proxy traps)
        // place the nested frame strictly ABOVE all active C-dispatch frames!
        self.sync_heap_from_state();

        // Compute disjoint register base above any currently active frame (for re-entrant calls!)
        let prev_active = self.roots.active_frames;
        let prev_entry_fp = self.state.entry_fp;
        let prev_fp = self.state.fp;
        let reg_offset = if prev_active == 0 {
            0
        } else {
            let top = &self.roots.frames[prev_active - 1];
            let base_addr = self.roots.reg_stack.as_ptr() as usize;
            ((top.regs as usize - base_addr) / core::mem::size_of::<Value>())
                + (top.num_regs as usize)
        };
        if reg_offset + num_regs > self.roots.reg_stack.len()
            || prev_active >= self.roots.frames.len()
        {
            return Err(VmError::Thrown("RangeError: maximum call stack size exceeded".into()));
        }

        // Copy arguments and clear remaining registers to Undefined.
        let copy_n = args.len().min(num_regs);
        self.roots.reg_stack[reg_offset..reg_offset + copy_n].copy_from_slice(&args[..copy_n]);
        for r in &mut self.roots.reg_stack[reg_offset + copy_n..reg_offset + num_regs] {
            *r = Value::UNDEFINED;
        }

        let regs_ptr = unsafe { self.roots.reg_stack.as_mut_ptr().add(reg_offset) as *mut u64 };
        let frame_ptr = unsafe { self.roots.frames.as_mut_ptr().add(prev_active) };
        unsafe {
            *frame_ptr = CallFrame {
                saved_ip: core::ptr::null(),
                saved_regs: core::ptr::null_mut(),
                saved_ics: core::ptr::null_mut(),
                regs: regs_ptr,
                closure: closure_val,
                this_val,
                fn_id,
                num_regs: num_regs as u16,
                dst_reg: 0,
                is_construct: 0,
            };
        }
        self.roots.active_frames = prev_active + 1;
        self.state.fp = frame_ptr;
        self.state.entry_fp = frame_ptr;
        self.state.status = DISPATCH_OK;
        self.state.vm_ptr = (self as *mut Vm) as *mut core::ffi::c_void;
        self.sync_state_from_heap();

        // For re-entrant JS calls (`prev_active > 0`), settle the outer slice back into
        // `fuel_remaining_u64` before taking the inner slice, then restore an outer slice on exit!
        if prev_active > 0 {
            self.settle_fuel_slice();
        }
        let budget = self.take_fuel_slice();
        if budget == 0 {
            if allow_pause && prev_active == 0 {
                self.state.cur_ip = code_ptr;
                self.state.paused_regs = regs_ptr;
                self.state.paused_ics = ics_ptr;
                return Ok(RunOutcome::OutOfFuel);
            }
            self.roots.active_frames = prev_active;
            self.state.entry_fp = prev_entry_fp;
            self.state.fp = prev_fp;
            if prev_active > 0 {
                let _ = self.take_fuel_slice();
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

        if status == DISPATCH_BUDGET && allow_pause && prev_active == 0 {
            // Keep frames & reg_stack live so `resume_with_fuel` continues seamlessly!
            return Ok(RunOutcome::OutOfFuel);
        }

        self.roots.active_frames = prev_active;
        self.state.entry_fp = prev_entry_fp;
        self.state.fp = prev_fp;
        if prev_active > 0 {
            // Re-grant a slice for the returning outer `ibex_dispatch_enter` frame.
            let _ = self.take_fuel_slice();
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
            DISPATCH_BUDGET => Err(VmError::BudgetExceeded),
            DISPATCH_VERIFY_ERR => Err(VmError::Verify("bytecode verification failed".into())),
            other => Err(VmError::Internal(format!("unexpected dispatch status {other}"))),
        }
    }

    pub fn make_type_error(&mut self, msg: &str) -> Value {
        let proto = self.roots.intrinsics.type_error_proto;
        self.make_error_with_proto(proto, "TypeError", msg)
    }

    pub fn make_range_error(&mut self, msg: &str) -> Value {
        let proto = self.roots.intrinsics.range_error_proto;
        self.make_error_with_proto(proto, "RangeError", msg)
    }

    pub fn make_syntax_error(&mut self, msg: &str) -> Value {
        let proto = self.roots.intrinsics.syntax_error_proto;
        self.make_error_with_proto(proto, "SyntaxError", msg)
    }

    pub fn make_error_with_proto(&mut self, proto: HeapPtr32, name: &str, msg: &str) -> Value {
        let Ok(obj) = object::alloc_object_with_proto(self, proto, 4) else {
            return Value::UNDEFINED;
        };
        let saved = self.push_root(Value::from_object(obj));
        if let Ok(ns) = self.alloc_str(name) {
            let cur_obj = self.root_at(saved).as_ptr().unwrap();
            let _ = object::put_own_prop_unchecked(self, cur_obj, self.wk.name, Value::from_string(ns));
        }
        if let Ok(ms) = self.alloc_str(msg) {
            let cur_obj = self.root_at(saved).as_ptr().unwrap();
            let _ = object::put_own_prop_unchecked(self, cur_obj, self.wk.message, Value::from_string(ms));
        }
        let res = self.root_at(saved);
        self.pop_roots(saved);
        res
    }

    /// Format any JS `Value` to a human-readable string (for exceptions, `print`, `toString`).
    pub fn format_value(&mut self, v: Value) -> String {
        if let Some(n) = v.as_f64() {
            return crate::string::js_f64_to_string(n);
        }
        if v.is_undefined() {
            return "undefined".into();
        }
        if v.is_null() {
            return "null".into();
        }
        if let Some(b) = v.as_bool() {
            return if b { "true" } else { "false" }.into();
        }
        if v.is_string() {
            return unsafe { heap_string_to_rust(self.heap.cage_base(), v.as_ptr().unwrap()) };
        }
        if v.is_bigint() {
            return crate::bigint::bigint_to_string(self, v.as_ptr().unwrap(), 10);
        }
        if let Some(sym) = v.as_symbol() {
            return self.symbols.format_symbol(sym);
        }
        if let Some(cap) = v.as_host_cap() {
            return format!("[HostCap#{}]", cap.0);
        }
        if v.is_object() {
            let ptr = v.as_ptr().unwrap();
            let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
            if hdr.kind() == Some(CellKind::RegExp) {
                let (src_ptr, flags) = unsafe {
                    let c = &*(self.heap.ptr_to_raw(ptr) as *const ibex_heap::RegExpCell);
                    (c.source, c.flags)
                };
                let s = unsafe { heap_string_to_rust(self.heap.cage_base(), src_ptr) };
                return format!("/{}/{}", s, crate::regexp::flags_to_string(flags));
            }
            if hdr.kind() == Some(CellKind::Object) {
                let name = object::get_prop_by_atom(self, v, self.wk.name);
                let msg = object::get_prop_by_atom(self, v, self.wk.message);
                if name.is_string() && msg.is_string() {
                    let ns = unsafe { heap_string_to_rust(self.heap.cage_base(), name.as_ptr().unwrap()) };
                    let ms = unsafe { heap_string_to_rust(self.heap.cage_base(), msg.as_ptr().unwrap()) };
                    return format!("{ns}: {ms}");
                }
            } else if hdr.kind() == Some(CellKind::Array) {
                let len = hdr.extra as usize;
                let mut parts = Vec::with_capacity(len.min(32));
                for i in 0..len {
                    let elem = object::array_get(self, ptr, i);
                    parts.push(if elem.is_undefined() || elem.is_null() { String::new() } else { self.format_value(elem) });
                }
                return parts.join(",");
            }
            return "[object Object]".into();
        }
        "undefined".into()
    }

    pub fn lookup_exception_handler(&self, fn_id: u32, pc: u32) -> Option<ExceptionHandler> {
        let m = self.module.as_ref()?;
        let meta = m.func_metas.get(fn_id as usize)?;
        let view = verify_module_header(&m.bytes).ok()?;
        (0..meta.exc_count)
            .filter_map(|i| view.exception_handler(meta.exc_start + (i as u32)))
            .find(|h| pc >= h.try_start && pc < h.try_end)
    }
}
