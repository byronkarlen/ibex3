// VM error, configuration, and callback type definitions (included from `vm.rs`).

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
    pub max_frames: usize,
    pub fuel_budget: u64,
    pub nested_overdraw_cap: u64,
    pub lockdown: bool,
    pub allow_eval: bool,
    pub host_env: HostEnv,
    /// Optional named external native dispatchers pre-registered on the VM (used by IBS0 restore).
    pub external_natives: Vec<(&'static str, crate::ExternalNativeFn)>,
}

impl Default for VmConfig {
    fn default() -> Self {
        Self {
            max_heap_bytes: DEFAULT_MAX_HEAP_BYTES,
            max_frames: DEFAULT_MAX_FRAMES,
            fuel_budget: u64::MAX,
            nested_overdraw_cap: DEFAULT_NESTED_OVERDRAW_CAP,
            lockdown: true,
            allow_eval: false,
            host_env: HostEnv::default(),
            external_natives: Vec::new(),
        }
    }
}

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
        v.visit_ptr(&mut self.host_slots);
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
        // 12. Bounded candidate unhandled rejected Promise pointers.
        for p in &mut self.unhandled_rejections {
            v.visit_ptr(p);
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
