//! Core `Vm`, `VmRoots`, `Intrinsics`, module loading, lazy function verification,
//! and GC-synchronized allocation & execution entrypoints.
//!
//! @ref LLP 0001#32-ios-safe-heap-cage-and-stop-the-world-generational-gc — exact root tracing
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — lazy per-function verify_function

use crate::abi::{
    ByValEntry, CallFrame, DISPATCH_BUDGET, DISPATCH_OK, DISPATCH_OOM, DISPATCH_THROW,
    DISPATCH_VERIFY_ERR, Pic4, StateBox, VmState,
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
    pub enumerable: u32,
    pub configurable: u32,
    pub value: u32,
    pub writable: u32,
    pub get: u32,
    pub set: u32,
    pub then: u32,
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
            enumerable: atoms.intern("enumerable"),
            configurable: atoms.intern("configurable"),
            value: atoms.intern("value"),
            writable: atoms.intern("writable"),
            get: atoms.intern("get"),
            set: atoms.intern("set"),
            then: atoms.intern("then"),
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
    pub(crate) last_throw_exc: Value,
    pub microtasks: VecDeque<MicrotaskJob>,
    pub c_microtasks: Box<[crate::abi::CMicrotaskJob; 64]>,
    pub bound_callbacks: Vec<BoundCallback>,
    /// O(1) running host-heap byte footprint of `BoundCallback::BoundFn::preset_args` (`T2` aux budget).
    pub bound_preset_bytes: usize,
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
    /// GC-traced, template-relocated, IBS0-persisted internal `WeakMap` root for unforgeable host slots.
    pub host_slots: HeapPtr32,
    /// GC-traced, template-relocated, snapshot-persisted internal Web Core realm bridge slots.
    ///
    /// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — web_slots realm bridges
    pub web_slots: [Value; 4],
    /// Private atom storing `(signal_id, aborted)` metadata on `AbortSignal` instances (`0` = uninstalled).
    pub abort_signal_atom: u32,
    /// Bounded GC-traced list of rejected `Promise` cells with zero attached handlers.
    ///
    /// @ref LLP 0014.000#23-bounded-deterministic-unhandled-promise-rejection-tracking — bounded unhandled rejections
    pub unhandled_rejections: Vec<HeapPtr32>,
    /// GC-traced realm-side ES2024 tagged-template object cache keyed by `(loaded_mod_id, site_key)`.
    /// Unreachable from JS so packages cannot collide or poison each other's template arrays.
    pub template_cache: std::collections::HashMap<(u32, String), Value>,
}

include!("vm_config.rs");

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
    pub state: StateBox,
    pub by_val_get: Box<[ByValEntry; 4096]>,
    pub by_val_put: Box<[ByValEntry; 4096]>,
    pub mega_get: Box<[crate::abi::MegaGetEntry; 4096]>,
    pub mega_put: Box<[crate::abi::MegaGetEntry; 1024]>,
    pub regexp_ctor_cache: Box<[crate::abi::RegExpCtorEntry; 256]>,
    pub for_in_cache: Box<[crate::abi::ForInCacheEntry; 64]>,
    pub assign_cache: Box<[crate::abi::ObjectAssignEntry; 64]>,
    pub priv_brand_cache: Box<[crate::abi::PrivBrandEntry; 64]>,
    pub(crate) caches_dirty: u16,
    pub obj_to_str_atoms: [u32; 8],
    pub modules: Vec<LoadedModule>,
    pub active_module: u32,
    pub host_cap_handler: Option<HostCapFn>,
    pub(crate) runtime_profile: crate::modules_rt::RuntimeProfile,
    pub(crate) capability_resolver: Option<Box<dyn crate::modules_rt::CapabilityResolver>>,
    pub eval_compiler: Option<EvalCompilerFn>,
    /// Optional opt-in profiler sink (LLP 0005.004); `None` by default with zero hot-path overhead.
    pub profiler: Option<Box<dyn crate::inspect_hooks::ProfilerSink>>,
    pub locked_down: bool,
    /// True while `builtin_host_cap_resolve` has temporarily taken `capability_resolver`.
    /// Prevents re-entrant `load_module_id` from bypassing `verify_module_load`.
    pub(crate) resolver_active: bool,
    pub allow_eval: bool,
    pub host_env: HostEnv,
    #[cfg(feature = "intl")]
    pub(crate) intl_state: crate::intl_bridge::IntlState,
    #[cfg(feature = "shared-memory")]
    pub shared_mem: Option<crate::typed_array_shared::SharedMemSlot>,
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
    pub slow_stats: crate::slow_stats::SlowStats,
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
    pub(crate) for_in_obj_proto_epoch: u32,
    pub(crate) for_in_obj_proto_clean: bool,
    pub(crate) obj_proto_assign_epoch: u32,
    pub(crate) obj_proto_assign_clean: bool,
    pub(crate) obj_proto_desc_epoch: u32,
    pub(crate) obj_proto_desc_clean: bool,
    pub(crate) promise_then_epoch: u32,
    pub(crate) promise_then_slot: u32,
    pub(crate) construct_targets: Vec<(usize, usize)>,
    pub(crate) prelude_cap_invoked: bool,
    pub(crate) fast_array_iter_ok: bool,
    pub(crate) regexp_test_epoch: u32,
    pub(crate) regexp_test_ok: bool,
    pub(crate) regexp_lit_cache: Box<[(u32, u32, u32, u32); 64]>,
    pub(crate) regexp_lit_cache_gc: u64,
    pub(crate) last_template_id: u64,
    pub(crate) regexp_scratch: Option<crate::regexp_exec::ExecScratch>,
    pub(crate) external_natives: Vec<crate::host::ExternalNativeEntry>,
    pub(crate) join: crate::array_generic::JoinState,
    pub(crate) interrupt_handle: Option<crate::interrupt::InterruptHandle>,
    pub(crate) interrupted_abort: bool,
    pub(crate) allow_pause_active: bool,
    pub(crate) last_pause_reason: Option<crate::interrupt::PauseReason>,
    pub(crate) last_throw_frames: Vec<crate::inspect_hooks::RawFrame>,
    pub(crate) last_stop_context: Option<crate::diagnostics::StopContext>,
    pub(crate) unhandled_rejections_overflow: usize,
    pub console_state: crate::console::ConsoleState,
    /// Bytes currently charged to `Heap::aux_bytes` for kernel vectors outside the GC cage (`T2`).
    pub(crate) kernel_aux_charged_bytes: usize,
    pub(crate) bound_fn_fast: crate::callbacks::BoundFnFastTable,
}

impl Vm {
    /// Allocate an uninitialized VM shell (used by `snapshot::restore_snapshot`).
    pub fn new_empty(cfg: VmConfig) -> Result<Self, VmError> {
        let heap = Heap::new_with_hardened_va(cfg.max_heap_bytes, cfg.hardened_va_cage)
            .map_err(|e| VmError::Internal(e.to_owned()))?;
        let mut reg_stack = vec![Value(0); DEFAULT_REG_STACK_LEN].into_boxed_slice();
        let max_frames = cfg.max_frames.clamp(8, DEFAULT_MAX_FRAMES);
        let mut frames = vec![CallFrame::zeroed(); max_frames].into_boxed_slice();
        let cage_base = heap.cage_base();
        let nursery_start = heap.nursery_start;
        let nursery_end = heap.nursery_end;
        let nursery_ptr = heap.nursery_ptr;
        let gc_stress = if heap.gc_stress { 1 } else { 0 };

        let mut by_val_get = Box::new([ByValEntry::default(); 4096]);
        let mut by_val_put = Box::new([ByValEntry::default(); 4096]);
        let mut mega_get = Box::new([crate::abi::MegaGetEntry::default(); 4096]);
        let mut mega_put = Box::new([crate::abi::MegaGetEntry::default(); 1024]);
        let mut regexp_ctor_cache = Box::new([crate::abi::RegExpCtorEntry::default(); 256]);
        let mut for_in_cache = Box::new([crate::abi::ForInCacheEntry::default(); 64]);
        let mut assign_cache = Box::new([crate::abi::ObjectAssignEntry::default(); 64]);
        let mut priv_brand_cache = Box::new([crate::abi::PrivBrandEntry::default(); 64]);
        let mut c_microtasks = Box::new([crate::abi::CMicrotaskJob::default(); 64]);
        let c_mt_cap = if heap.max_heap_bytes >= 256 * 1024 { 64 } else { 0 };
        let ascii_chars = Box::new([HeapPtr32::NULL; 128]);
        let ascii_chars_ptr = ascii_chars.as_ptr();

        let state = StateBox::new(VmState {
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
            dataview_shape_id: 0,
            mega_get: mega_get.as_mut_ptr(),
            ctor_proto_shapes: [0; 4],
            ctor_proto_slots: [0; 4],
            regexp_fast: core::ptr::null(),
            num_regexp_fast: 0,
            fast_array_valid_epoch: 0,
            to_string_tag_clean_epoch: 0,
            iter_obj_shape: 0,
            obj_to_str: [HeapPtr32::NULL; 8],
            iter_result_shape: 0,
            promise_proto: HeapPtr32::NULL,
            priv_brand_cache: priv_brand_cache.as_mut_ptr(),
            iter_protos: [HeapPtr32::NULL; 3],
            array_buffer_proto: HeapPtr32::NULL,
            weakmap_proto: HeapPtr32::NULL,
            empty_str: HeapPtr32::NULL,
            null_proto_shape_id: 0,
            array_push_clean_epoch: 0,
            obj_len_shapes: [0; 4],
            obj_len_slots: [0; 4],
            ept_entries: heap.ept.gc_raw_parts().0,
            arena_ept_entries: heap.ept.arena_raw_parts().0,
            ept_len: heap.ept.gc_raw_parts().1,
            arena_ept_len: heap.ept.arena_raw_parts().1,
            cap_fast_entries: core::ptr::null(),
            num_cap_fast: 0,
            cage_size: u32::try_from(heap.cage_len()).unwrap_or(u32::MAX),
            mega_put: mega_put.as_mut_ptr(),
            regexp_ctor_cache: regexp_ctor_cache.as_mut_ptr(),
            regexp_replace_valid_epoch: 0,
            promise_clean_epoch: 0,
            proxy_get_shapes: [0; 4], proxy_get_slots: [0; 4],
            for_in_cache: for_in_cache.as_mut_ptr(), for_in_clean_epoch: 0,
            args_cache_epoch: 0, args_iter_sv: 0, args_callee_sv: 0,
            args_shapes: [0; 9], set_proto_shape: 0,
            str_append_base: core::ptr::null_mut(), str_append_ext_id: u32::MAX, str_append_ept_handle: 0,
            str_append_used: 0, str_append_cap: 0,
            assign_cache: assign_cache.as_mut_ptr(),
            array_ctor: HeapPtr32::NULL, array_ctor_slot: u32::MAX,
            bound_fn_fast: core::ptr::null(), num_bound_fn_fast: 0, set_add_slot: 0, join_active: 0, pad5: 0,
            c_microtasks: c_microtasks.as_mut_ptr(), c_microtasks_len: 0, c_microtasks_cap: c_mt_cap,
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
                last_throw_exc: Value::UNDEFINED,
                microtasks: VecDeque::new(), c_microtasks,
                bound_callbacks: Vec::new(),
                bound_preset_bytes: 0,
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
                host_slots: HeapPtr32::NULL,
                web_slots: [Value::UNDEFINED; 4],
                abort_signal_atom: 0,
                unhandled_rejections: Vec::new(),
                template_cache: std::collections::HashMap::new(),
            },
            shapes: ShapeTable::empty_for_init(),
            wk,
            regexps: RegExpCache::default(),
            symbols: SymbolTable::default(),
            state,
            by_val_get,
            by_val_put,
            mega_get,
            mega_put,
            regexp_ctor_cache,
            for_in_cache, assign_cache, priv_brand_cache, caches_dirty: 0,
            obj_to_str_atoms: [0; 8],
            modules: Vec::new(),
            active_module: 0,
            host_cap_handler: None,
            runtime_profile: crate::modules_rt::RuntimeProfile::default(),
            capability_resolver: None,
            eval_compiler: None,
            profiler: None,
            locked_down: false,
            resolver_active: false,
            allow_eval: cfg.allow_eval,
            host_env: cfg.host_env,
            #[cfg(feature = "intl")]
            intl_state: crate::intl_bridge::IntlState::default(),
            #[cfg(feature = "shared-memory")]
            shared_mem: None,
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
            slow_stats: crate::slow_stats::SlowStats::from_env(),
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
            for_in_obj_proto_epoch: u32::MAX,
            for_in_obj_proto_clean: false,
            obj_proto_assign_epoch: u32::MAX,
            obj_proto_assign_clean: false,
            obj_proto_desc_epoch: u32::MAX,
            obj_proto_desc_clean: false,
            promise_then_epoch: u32::MAX,
            promise_then_slot: u32::MAX,
            construct_targets: Vec::new(),
            prelude_cap_invoked: false,
            fast_array_iter_ok: false,
            regexp_test_epoch: 0,
            regexp_test_ok: false,
            regexp_lit_cache: Box::new([(0, 0, 0, 0); 64]),
            regexp_lit_cache_gc: u64::MAX,
            last_template_id: 0,
            regexp_scratch: Some(crate::regexp_exec::ExecScratch::default()),
            external_natives: cfg
                .external_natives
                .into_iter()
                .map(|(name, func)| crate::host::ExternalNativeEntry {
                    name: Some(name),
                    func,
                })
                .collect(),
            join: crate::array_generic::JoinState::default(),
            interrupt_handle: None,
            interrupted_abort: false,
            allow_pause_active: false,
            last_pause_reason: None,
            last_throw_frames: Vec::new(),
            last_stop_context: None,
            unhandled_rejections_overflow: 0,
            console_state: crate::console::ConsoleState::default(),
            kernel_aux_charged_bytes: 0,
            bound_fn_fast: crate::callbacks::BoundFnFastTable::default(),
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
            for p in [
                vm.roots.intrinsics.object_proto,
                vm.roots.intrinsics.array_proto,
                vm.roots.intrinsics.string_proto,
                vm.roots.intrinsics.function_proto,
                vm.roots.intrinsics.number_proto,
                vm.roots.intrinsics.boolean_proto,
                vm.roots.intrinsics.map_proto,
                vm.roots.intrinsics.set_proto,
                vm.roots.intrinsics.regexp_proto,
                vm.roots.intrinsics.promise_proto,
                vm.roots.intrinsics.base_iter_proto,
                vm.roots.intrinsics.array_iter_proto,
                vm.roots.intrinsics.string_iter_proto,
                vm.roots.intrinsics.map_iter_proto,
                vm.roots.intrinsics.set_iter_proto,
                vm.roots.intrinsics.regexp_str_iter_proto,
            ] {
                if !p.is_null() {
                    object::mark_as_prototype_chain(&mut vm, p);
                }
            }
        }
        vm.sync_atom_aux_bytes().map_err(|_| VmError::OutOfMemory)?;
        vm.sync_kernel_aux_bytes().map_err(|_| VmError::OutOfMemory)?;
        vm.sync_state_from_heap();
        Ok(vm)
    }

    /// Pre-check whether growing a kernel vector by `extra_bytes` fits inside `max_heap_bytes`.
    /// On violation, latches OOM and `DISPATCH_OOM` (recoverable via `RealmTemplate` reset).
    #[inline]
    pub(crate) fn precheck_aux_growth(&mut self, extra_bytes: usize) -> bool {
        if self.heap.charged_bytes().saturating_add(extra_bytes) > self.heap.max_heap_bytes {
            self.heap.latch_oom();
            self.state.status = DISPATCH_OOM;
            return false;
        }
        true
    }

    pub fn register_bound_callback(&mut self, cb: BoundCallback) -> u32 {
        let preset_bytes = if let BoundCallback::BoundFn { ref preset_args, .. } = cb {
            preset_args
                .capacity()
                .saturating_mul(core::mem::size_of::<Value>())
        } else {
            0
        };
        let id = self.roots.bound_callbacks.len() as u32;
        let will_grow = self.roots.bound_callbacks.len() == self.roots.bound_callbacks.capacity();
        if will_grow {
            let grow_bytes = self
                .roots
                .bound_callbacks
                .capacity()
                .max(8)
                .saturating_mul(core::mem::size_of::<BoundCallback>())
                .saturating_add(preset_bytes);
            self.precheck_aux_growth(grow_bytes);
        } else if preset_bytes > 0 {
            self.precheck_aux_growth(preset_bytes);
        }
        self.roots.bound_preset_bytes = self.roots.bound_preset_bytes.saturating_add(preset_bytes);
        self.roots.bound_callbacks.push(cb);
        self.push_bound_fn_fast();
        if will_grow || preset_bytes > 0 {
            let _ = self.sync_kernel_aux_bytes();
        }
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
        let will_grow = self.roots.promise_settled.len() == self.roots.promise_settled.capacity();
        if will_grow {
            let grow_bytes = self.roots.promise_settled.capacity().max(16);
            self.precheck_aux_growth(grow_bytes);
        }
        self.roots.promise_settled.push(initial);
        let pin = self.roots.settled_pins.len();
        self.roots.settled_pins.push(id);
        if will_grow {
            let _ = self.sync_kernel_aux_bytes();
        }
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
        let will_grow =
            self.roots.combinator_remaining.len() == self.roots.combinator_remaining.capacity();
        if will_grow {
            let grow_bytes = self
                .roots
                .combinator_remaining
                .capacity()
                .max(16)
                .saturating_mul(4);
            self.precheck_aux_growth(grow_bytes);
        }
        self.roots.combinator_remaining.push(count);
        let pin = self.roots.counter_pins.len();
        self.roots.counter_pins.push(id);
        if will_grow {
            let _ = self.sync_kernel_aux_bytes();
        }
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
        let will_grow = idx == self.roots.handles.capacity();
        if will_grow {
            let grow_bytes = self
                .roots
                .handles
                .capacity()
                .max(16)
                .saturating_mul(core::mem::size_of::<Value>());
            self.precheck_aux_growth(grow_bytes);
        }
        self.roots.handles.push(v);
        if will_grow {
            let _ = self.sync_kernel_aux_bytes();
        }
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
        crate::pic_cache::flush_str_append_tip(self);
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
            self.clear_dirty_caches();
            if (self.state.proto_epoch >> 24) != (self.shapes.proto_epoch >> 24) {
                self.invalidate_all_pics();
            }
            self.state.iter_protos = [
                self.roots.intrinsics.array_iter_proto,
                self.roots.intrinsics.map_iter_proto,
                self.roots.intrinsics.set_iter_proto,
            ];
            self.state.proto_epoch = self.shapes.proto_epoch;
        }
    }

    #[inline(always)]
    pub fn sync_state_from_heap(&mut self) {
        self.state.nursery_ptr = self.heap.nursery_ptr;
        if self.heap.is_poisoned() {
            self.state.nursery_end = self.heap.nursery_ptr;
        } else {
            let rem = self.heap.max_heap_bytes.saturating_sub(self.heap.charged_bytes());
            self.state.nursery_end = self.heap.nursery_end.min(
                self.heap.nursery_ptr.saturating_add(rem.min(u32::MAX as usize) as u32),
            );
        }
        self.state.cage_base = self.heap.cage_base();
        self.state.cage_size = u32::try_from(self.heap.cage_len()).unwrap_or(u32::MAX);
        let (ept_entries, ept_len) = self.heap.ept.gc_raw_parts();
        let (arena_ept_entries, arena_ept_len) = self.heap.ept.arena_raw_parts();
        self.state.ept_entries = ept_entries;
        self.state.arena_ept_entries = arena_ept_entries;
        self.state.ept_len = ept_len;
        self.state.arena_ept_len = arena_ept_len;
        self.sync_cap_fast_state();
        self.sync_bound_fn_fast();
        self.state.global_obj = self.roots.intrinsics.global_obj;
        self.state.object_proto = self.roots.intrinsics.object_proto;
        self.state.array_proto = self.roots.intrinsics.array_proto;
        self.state.array_ctor = self.roots.intrinsics.array_ctor;
        self.state.function_proto = self.roots.intrinsics.function_proto;
        self.state.map_proto = self.roots.intrinsics.map_proto;
        self.state.set_proto = self.roots.intrinsics.set_proto;
        self.state.regexp_proto = self.roots.intrinsics.regexp_proto;
        self.state.promise_proto = self.roots.intrinsics.promise_proto;
        self.state.array_buffer_proto = self.roots.intrinsics.array_buffer_proto;
        self.state.weakmap_proto = self.roots.intrinsics.weakmap_proto;
        self.state.iter_protos = [
            self.roots.intrinsics.array_iter_proto,
            self.roots.intrinsics.map_iter_proto,
            self.roots.intrinsics.set_iter_proto,
        ];
        self.state.empty_str = self.roots.empty_str;
        if self.state.status == DISPATCH_THROW {
            self.state.exception = self.roots.pending_exception;
        }
        self.sync_epoch_and_caches();
        self.state.typeof_strs = self.roots.intrinsics.typeof_strs;
        self.state.regexp_fast = self.regexps.fast_table.as_ptr();
        self.state.num_regexp_fast = self.regexps.fast_table.len() as u32;
        self.state.iter_obj_shape = self.iter_obj_shape;
        self.state.iter_result_shape = self.iter_result_shape;
        if self.obj_to_str_atoms[0] != 0 {
            for i in 0..8 {
                let a = self.obj_to_str_atoms[i] as usize;
                self.state.obj_to_str[i] = self.roots.atoms.cells.get(a).copied().unwrap_or(HeapPtr32::NULL);
            }
        }
        if let Some(ms) = self.roots.mod_strings.get(self.active_module as usize) {
            self.state.mod_strings = ms.as_ptr();
            self.state.num_mod_strings = ms.len() as u32;
        } else {
            self.state.mod_strings = core::ptr::null();
            self.state.num_mod_strings = 0;
        }
    }

    /// GC-safe external payload allocation synchronized with `VmState` (syncs `fp` and `nursery_ptr`!).
    ///
    /// @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — returns `(ext_id, ept_handle)`
    pub fn alloc_external_gc(
        &mut self,
        data: Box<[u8]>,
        kind: u32,
    ) -> Result<(u32, u32), OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let res = self
            .heap
            .alloc_external_gc(data, kind, &mut self.roots)
            .inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(res)
    }

    /// Fallible, cap-checked atom interning charged to `Heap::charge_aux`.
    #[inline]
    pub fn try_intern_atom(&mut self, s: &str) -> Result<u32, OutOfMemory> {
        self.roots.atoms.try_intern(&mut self.heap, s)
    }

    #[inline]
    pub(crate) fn cache_ctor_proto_shape(&mut self, cl_ptr: HeapPtr32, proto_atom: u32, root_shape: u32) {
        crate::es2024_wave2::cache_ctor_proto_shape_impl(self, cl_ptr, proto_atom, root_shape);
    }

    /// Return (and cache in GC-traced `roots.atoms.cells`) a pointer-stable heap string for `atom`.
    #[inline]
    pub fn get_atom_str_cell(&mut self, atom: u32) -> Result<HeapPtr32, OutOfMemory> {
        crate::object_fast::get_atom_str_cell_impl(self, atom)
    }

    #[inline]
    pub(crate) fn sync_atom_aux_bytes(&mut self) -> Result<(), OutOfMemory> {
        self.roots.atoms.sync_to_heap(&mut self.heap).inspect_err(|_| { self.state.status = DISPATCH_OOM; })?;
        self.shapes.sync_to_heap(&mut self.heap).inspect_err(|_| { self.state.status = DISPATCH_OOM; })?;
        self.symbols.sync_to_heap(&mut self.heap).inspect_err(|_| { self.state.status = DISPATCH_OOM; })
    }

    /// GC-safe allocation synchronized with `VmState`.
    pub fn alloc_gc(&mut self, size: usize) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        self.sync_atom_aux_bytes()?;
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = self
            .heap
            .alloc_gc(size, &mut self.roots)
            .inspect_err(|_| {
                self.state.nursery_ptr = self.heap.nursery_ptr;
                if self.heap.is_poisoned() {
                    self.state.nursery_end = self.heap.nursery_ptr;
                }
            })?;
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
                // @ref LLP 0007.004#3-serde-seam-hot-path-optimizations-vmrs-viewsrs-serde_bridgers — inline nursery bump-alloc for BoxedDoubleCell
                let sz = core::mem::size_of::<BoxedDoubleCell>();
                let ptr = if !self.heap.gc_stress && !self.heap.is_poisoned()
                    && self.state.nursery_ptr.checked_add(sz as u32).is_some_and(|nx| nx <= self.state.nursery_end)
                {
                    let off = self.state.nursery_ptr;
                    self.state.nursery_ptr = off + sz as u32;
                    self.heap.nursery_ptr = off + sz as u32;
                    HeapPtr32::new(off)
                } else {
                    self.alloc_gc(sz)?
                };
                unsafe {
                    let cell = self.state.cage_base.add(ptr.raw() as usize) as *mut BoxedDoubleCell;
                    (*cell).header = CellHeader::new(CellKind::BoxedDouble, 0, 0, 0);
                    (*cell).value = if n.is_nan() { f64::from_bits(ibex_value::CANONICAL_NAN_BITS) } else { n };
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
                let bits = cell.value.to_bits();
                Value(if bits >= ibex_value::FIRST_TAG_BITS {
                    ibex_value::CANONICAL_NAN_BITS
                } else {
                    bits
                })
            },
        }
    }

    pub fn alloc_str(&mut self, s: &str) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_rust_string(&mut self.heap, s, &mut self.roots)
            .inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    pub fn alloc_ascii(&mut self, bytes: &[u8]) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_ascii_string(&mut self.heap, bytes, &mut self.roots)
            .inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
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
        if !self.heap.gc_stress
            && !self.heap.is_poisoned()
            && len <= ibex_heap::LARGE_PAYLOAD_THRESHOLD.saturating_sub(32)
        {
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
        if bytes.len() <= ibex_heap::LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
            return self.alloc_ascii_fast(&bytes);
        }
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_ascii_owned(&mut self.heap, bytes, &mut self.roots)
            .inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    pub fn alloc_utf16_raw(&mut self, raw_bytes: Vec<u8>) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_utf16_raw_bytes(&mut self.heap, raw_bytes, &mut self.roots)
            .inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
    }

    pub fn alloc_utf16(&mut self, units: &[u16]) -> Result<HeapPtr32, OutOfMemory> {
        self.sync_heap_from_state();
        let prev_gcs = self.heap.minor_gcs + self.heap.major_gcs;
        let ptr = alloc_utf16_string(&mut self.heap, units, &mut self.roots)
            .inspect_err(|_| self.state.nursery_ptr = self.heap.nursery_ptr)?;
        if self.heap.minor_gcs + self.heap.major_gcs != prev_gcs {
            self.shapes.bump_proto_epoch();
        }
        self.sync_state_from_heap();
        Ok(ptr)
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
        let raw = self.host_env.clock.now_ms();
        if matches!(self.host_env.clock, crate::host::HostClock::System)
            && self.host_env.timer_resolution_us >= 1000
        {
            let step_ms = (self.host_env.timer_resolution_us / 1000) as i64;
            if step_ms > 0 {
                return raw.div_euclid(step_ms).saturating_mul(step_ms);
            }
        }
        raw
    }

    /// Read always-on separate minor/major GC pause telemetry from this realm's heap.
    ///
    /// @ref LLP 0005.005#3-deterministic-weakref--always-on-minormajor-gc-pause-telemetry — Vm::heap_stats()
    #[inline]
    pub fn heap_stats(&self) -> ibex_heap::HeapStats {
        self.heap.stats()
    }

    pub fn format_slow_stats_detail(&self) -> String {
        self.slow_stats.format_detail(&self.roots.atoms.names)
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
            || self.state.pad0 != crate::fuel::TURN_IDLE || self.has_pending_microtasks()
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
            RunOutcome::OutOfFuel => {
                if self.last_stop_context.is_none() {
                    let reason = if self.last_pause_reason
                        == Some(crate::interrupt::PauseReason::Interrupt)
                    {
                        crate::diagnostics::StopReason::Interrupted
                    } else {
                        crate::diagnostics::StopReason::OutOfFuel
                    };
                    self.record_stop_context(reason);
                }
                // Non-resumable `run_module`: abandon paused continuation so `active_frames` returns to 0
                // and subsequent `reset_from_template` / `checkpoint` / `eval` calls see a clean VM.
                self.clear_all_microtasks();
                self.clear_paused_turn();
                Err(VmError::BudgetExceeded)
            }
        }
    }

    /// Invoke any callable JS `Value` via `[[Call]]` (rejecting class constructors).
    #[inline]
    pub fn call_value(
        &mut self,
        callee: Value,
        this_val: Value,
        args: &[Value],
    ) -> Result<Value, Value> {
        self.call_value_inner(callee, this_val, args, false)
    }
    /// Invoke a constructor (`new` / `super()`) preserving `this_val` and allowing class constructors.
    #[inline]
    pub fn construct_closure(
        &mut self,
        callee: Value,
        this_val: Value,
        args: &[Value],
    ) -> Result<Value, Value> {
        self.call_value_inner(callee, this_val, args, true)
    }
    fn call_value_inner(
        &mut self,
        callee: Value,
        this_val: Value,
        args: &[Value],
        allow_class_ctor: bool,
    ) -> Result<Value, Value> {
        if !callee.is_object() {
            return Err(self.make_type_error("value is not a function"));
        }
        let saved = self.push_root(callee);
        self.push_root(this_val);
        let arg_base = self.roots.handles.len();
        for &a in args {
            self.push_root(a);
        }
        let ptr = self.root_at(saved).as_ptr().unwrap();
        let hdr = unsafe { *(self.heap.ptr_to_raw(ptr) as *const CellHeader) };
        let n = args.len();
        let mut stack_args = [Value::UNDEFINED; 8];
        let heap_args: Vec<Value>;
        let live_args: &[Value] = if n <= 8 {
            for (i, slot) in stack_args.iter_mut().enumerate().take(n) {
                *slot = self.root_at(arg_base + i);
            }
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
                let fn_flags = self.modules.get(mod_id as usize)
                    .and_then(|m| m.func_metas.get(fn_id as usize))
                    .map_or(0, |fm| fm.flags);
                if !allow_class_ctor && (fn_flags & ibex_bc::FUNC_FLAG_CLASS_CTOR) != 0 {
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
                match self.enter_closure_in(mod_id, fn_id, code_ptr, live_callee, live_this, live_args) {
                    Ok(v) if allow_class_ctor && (fn_flags & ibex_bc::FUNC_FLAG_DERIVED_CTOR) != 0 => {
                        crate::es2024_ops::check_derived_ctor_return(self, v)
                    }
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
                    crate::object_es2024::construct_native_builtin(
                        self, bid, aux, name_str, live_this, live_args, bound_cap,
                    )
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
            Some(CellKind::Object) if !allow_class_ctor && ptr == self.roots.intrinsics.function_proto => Ok(Value::UNDEFINED),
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
        match self.enter_closure_inner(
            mod_id,
            fn_id,
            code_ptr,
            closure_val,
            this_val,
            args,
            false,
        )? {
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
        if self.memory_exhausted() {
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
            return Err(VmError::Thrown(
                "RangeError: Maximum call stack size exceeded".into(),
            ));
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
                mod_id,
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
        if self.active_module != mod_id || self.state.funcs.is_null() {
            self.activate_module(mod_id);
        }
        self.sync_state_from_heap();

        if prev_active > 0 {
            self.settle_fuel_slice();
            self.nested_rust_depth += 1;
        }
        let prev_allow_pause = self.allow_pause_active;
        self.allow_pause_active = allow_pause && prev_active == 0;
        let mut budget = self.take_fuel_slice();
        if budget == 0 && self.nested_rust_depth > 0 {
            budget = self.take_overdraw_slice();
        }
        if budget == 0 {
            self.allow_pause_active = prev_allow_pause;
            if allow_pause
                && prev_active == 0
                && !self.overdraw_exceeded
                && !self.timed_out
                && !self.interrupted_abort
            {
                if self.last_pause_reason.is_none() {
                    self.last_pause_reason = Some(crate::interrupt::PauseReason::OutOfFuel);
                }
                self.state.cur_ip = code_ptr;
                self.state.paused_regs = regs_ptr;
                self.state.paused_ics = ics_ptr;
                return Ok(RunOutcome::OutOfFuel);
            }
            if self.last_stop_context.is_none() {
                let reason = self.classify_budget_stop_reason();
                self.record_stop_context(reason);
            }
            if prev_active > 0 {
                self.nested_rust_depth -= 1;
            }
            self.roots.active_frames = prev_active;
            self.state.entry_fp = prev_entry_fp;
            self.state.fp = prev_fp;
            self.state.cur_ip = prev_cur_ip;
            if self.active_module != prev_mod {
                self.activate_module(prev_mod);
            }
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
                let st = unsafe { self.enter_aot_fn(aot, frame_ptr, &mut ret_raw) };
                self.state.aot_depth -= 1;
                if st == DISPATCH_OK {
                    self.state.return_val = Value(ret_raw);
                }
                st
            }
        } else {
            unsafe { self.enter_c_dispatch(code_ptr, regs_ptr, cage_ptr, ics_ptr, budget) }
        };
        self.allow_pause_active = prev_allow_pause;
        self.settle_fuel_slice();
        self.sync_heap_from_state();
        if self.profiler.is_some() {
            self.notify_profiler_js_boundary(crate::inspect_hooks::JsBoundaryKind::FrameExit);
        }
        if prev_active > 0 {
            self.nested_rust_depth -= 1;
        }

        if status == DISPATCH_BUDGET
            && allow_pause
            && prev_active == 0
            && !self.overdraw_exceeded
            && !self.timed_out
            && !self.interrupted_abort
        {
            if self.last_pause_reason.is_none() {
                self.last_pause_reason = Some(crate::interrupt::PauseReason::OutOfFuel);
            }
            self.pause_pending = false;
            return Ok(RunOutcome::OutOfFuel);
        }

        if status == DISPATCH_THROW
            && (self.last_throw_frames.is_empty()
                || self.roots.last_throw_exc.raw() != self.state.exception.raw())
        {
            let exc = self.state.exception;
            self.capture_throw_frames(exc);
        } else if status == DISPATCH_BUDGET && self.last_stop_context.is_none() {
            let reason = self.classify_budget_stop_reason();
            self.record_stop_context(reason);
        } else if status == DISPATCH_OOM && self.last_stop_context.is_none() {
            let src = self.classify_oom_source();
            self.record_stop_context(crate::diagnostics::StopReason::Oom(src));
        }

        self.roots.active_frames = prev_active;
        self.state.entry_fp = prev_entry_fp;
        self.state.fp = prev_fp;
        self.state.cur_ip = prev_cur_ip;
        if self.active_module != prev_mod {
            self.activate_module(prev_mod);
        }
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
                // Callers that catch it run no guest `toString`; reporters call `report_thrown`.
                Err(VmError::Thrown(String::new()))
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
            other => Err(VmError::Internal(format!(
                "unexpected dispatch status {other}"
            ))),
        }
    }
}
