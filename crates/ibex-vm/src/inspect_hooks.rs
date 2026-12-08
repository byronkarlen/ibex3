//! Zero-ABI-change inspection hooks for opt-in profiling and GC-derived heap snapshots.
//!
//! All hooks are strictly off the per-opcode hot path and carry zero dependency on `ibex-inspect`
//! or any JSON serializer, keeping default `ibex3` / iOS release builds minimal.
//!
//! @ref LLP 0005.004#1-zero-abi-change-vm-hooks-cratesibex-vm — Rust-side profiler hooks & GC graph visitor

use crate::builtins::BuiltinId;
use crate::string::heap_string_to_rust;
use crate::vm::{LoadedModule, Vm, VmError};
use ibex_heap::{
    ArrayBufferCell, ArrayCell, BigIntCell, CellHeader, CellKind, ClosureCell, CollectionCell,
    FLAG_EXTERNAL, FLAG_HOST_ARENA, FLAG_WEAK_ENTRIES, NativeFnCell, ObjectCell, PromiseCell,
    ProxyCell, RegExpCell, RootVisitor, SlotVisitor, SmallValueArrayCell, StringExternalCell,
    StringSliceCell, TypedArrayCell, TypedArrayKind, UpvalCell, WeakRefCell, align8, cell_byte_size,
    gc::scan_cell_pointers,
};
use ibex_value::{HeapPtr32, SmallValue, Value};
use std::collections::{HashMap, HashSet, VecDeque};
use std::time::Instant;

/// Raw frame identity captured at a cold profiling boundary (allocation-free `Copy` key).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct RawFrame {
    pub mod_id: u32,
    pub fn_id: u32,
    pub pc: u32,
}

/// Resolved JavaScript frame metadata (`file:line:col` with 1-based line/col, 0 if unavailable).
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct ResolvedFrame {
    pub fn_name: String,
    pub source_file: String,
    pub line: u32,
    pub col: u32,
    pub mod_id: u32,
    pub fn_id: u32,
    pub pc: u32,
}

/// Compact descriptor passed to [`ProfilerSink`] on native/`HostCap` entry and exit,
/// keeping `BuiltinId` debug name formatting out of default `ibex-vm` builds.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct NativeCallee {
    pub builtin_id: BuiltinId,
    pub bound_cap: u32,
    pub name_str: HeapPtr32,
}

/// Cold JS execution boundary reported to [`ProfilerSink`].
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum JsBoundaryKind {
    /// Entry into a top-level JS invocation (`prev_active == 0`) — resets host-gap clock.
    TopLevelEnter,
    /// `ibex_slow_budget` back-edge or call slice refill.
    SliceRefill,
    /// `enter_closure_inner` exit settle (outermost or re-entrant JS closure return).
    FrameExit,
    /// `enter_closure_inner` nested re-entry from Rust/native into JS.
    ReentrantEnter,
}

/// Rust-side profiler sink attached optionally to [`Vm::profiler`] (`None` by default).
pub trait ProfilerSink {
    fn on_js_boundary(&mut self, vm: &Vm, kind: JsBoundaryKind, now: Instant, total_fuel: u64);
    fn on_native_enter(&mut self, vm: &Vm, callee: NativeCallee, now: Instant, total_fuel: u64);
    fn on_native_exit(&mut self, vm: &Vm, callee: NativeCallee, now: Instant, total_fuel: u64);
    fn as_any(&self) -> &dyn core::any::Any;
    fn into_any(self: Box<Self>) -> Box<dyn core::any::Any>;
}

/// Edge classification matching Chrome DevTools `.heapsnapshot` `edge_types`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum HeapEdgeKind {
    Context = 0,
    Element = 1,
    Property = 2,
    Internal = 3,
    Hidden = 4,
    Shortcut = 5,
    Weak = 6,
}

/// Edge label: string property/field name or numeric element index.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HeapEdgeLabel<'a> {
    Name(&'a str),
    Owned(String),
    Index(u32),
}

/// Target node identity in the live heap graph.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum HeapNodeRef {
    /// In-cage GC cell at `HeapPtr32`.
    Cell(HeapPtr32),
    /// Distinct >16 KiB `ExternalPayload` at `ext_id`.
    External(u32),
    /// Active turn-scoped `HostArena` buffer pool.
    HostArena,
}

/// High-level node category matching Chrome DevTools `.heapsnapshot` `node_types`.
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum HeapNodeKind {
    Hidden = 0,
    Array = 1,
    String = 2,
    Object = 3,
    Code = 4,
    Closure = 5,
    RegExp = 6,
    Number = 7,
    Native = 8,
    Synthetic = 9,
    Symbol = 12,
    BigInt = 13,
}

/// Metadata for a live node in the heap snapshot graph.
#[derive(Clone, Debug)]
pub struct HeapNodeInfo {
    pub node_ref: HeapNodeRef,
    pub kind: HeapNodeKind,
    pub name: String,
    pub self_size: usize,
}

/// Root category under `(GC roots)`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub enum RootCategory {
    Globals = 0,
    HostRoots = 1,
    Stack = 2,
    Handles = 3,
    Intrinsics = 4,
    Atoms = 5,
    ModuleStrings = 6,
    Templates = 7,
    Microtasks = 8,
    Other = 9,
}

/// Generic read-only visitor driven directly by `VmRoots::visit_roots` and `Heap::scan_cell_pointers`.
pub trait HeapGraphVisitor {
    fn on_node(&mut self, info: HeapNodeInfo);
    fn on_root_edge(&mut self, category: RootCategory, label: HeapEdgeLabel<'_>, target: HeapNodeRef);
    fn on_edge(
        &mut self,
        from: HeapNodeRef,
        kind: HeapEdgeKind,
        label: HeapEdgeLabel<'_>,
        to: HeapNodeRef,
    );
}

struct ReadOnlyPtrCollector<'a> {
    out: &'a mut Vec<HeapPtr32>,
}

impl SlotVisitor for ReadOnlyPtrCollector<'_> {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32) {
        if !slot.is_null() {
            self.out.push(*slot);
        }
    }
}

impl Vm {
    /// Attach or replace the optional Rust-side profiler sink (`None` detaches).
    pub fn set_profiler(&mut self, sink: Option<Box<dyn ProfilerSink>>) -> Option<Box<dyn ProfilerSink>> {
        core::mem::replace(&mut self.profiler, sink)
    }

    /// Detach and return the active profiler sink, if any.
    pub fn take_profiler(&mut self) -> Option<Box<dyn ProfilerSink>> {
        self.profiler.take()
    }

    /// Read a heap string cell safely as a Rust `String` (for inspection tools).
    pub fn read_heap_string(&self, ptr: HeapPtr32) -> Option<String> {
        if !self.is_valid_cell(ptr) {
            return None;
        }
        let raw = self.heap.ptr_to_raw(ptr);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if matches!(
            hdr.kind(),
            Some(CellKind::StringInline | CellKind::StringExternal | CellKind::StringSlice)
        ) {
            Some(unsafe { heap_string_to_rust(&self.heap, ptr) })
        } else {
            None
        }
    }

    /// Exact cumulative deterministic fuel spent including the currently executing dispatch slice.
    #[inline]
    pub fn live_fuel_spent(&self) -> u64 {
        let left = self.state.fuel_budget_left.min(self.state.fuel_slice_granted);
        let in_flight = (self.state.fuel_slice_granted - left) as u64;
        self.state.fuel_spent.saturating_add(in_flight)
    }

    /// Notify active profiler on `ibex_slow_budget` slice refill (in-flight fuel is exactly 0,
    /// so we pass `self.state.fuel_spent` directly without touching `fuel_budget_left`).
    #[inline]
    pub(crate) fn notify_profiler_slice_refill(&mut self) {
        if let Some(mut sink) = self.profiler.take() {
            let now = Instant::now();
            let fuel = self.state.fuel_spent;
            sink.on_js_boundary(self, JsBoundaryKind::SliceRefill, now, fuel);
            self.profiler = Some(sink);
        }
    }

    /// Notify active profiler at a cold JS boundary (`enter_closure_inner` entry/exit).
    #[inline]
    pub(crate) fn notify_profiler_js_boundary(&mut self, kind: JsBoundaryKind) {
        if let Some(mut sink) = self.profiler.take() {
            let now = Instant::now();
            let fuel = match kind {
                JsBoundaryKind::FrameExit | JsBoundaryKind::SliceRefill => self.state.fuel_spent,
                JsBoundaryKind::TopLevelEnter | JsBoundaryKind::ReentrantEnter => {
                    self.live_fuel_spent()
                }
            };
            sink.on_js_boundary(self, kind, now, fuel);
            self.profiler = Some(sink);
        }
    }

    /// Capture the active JS call stack (outermost -> innermost) into `out` without allocating strings.
    pub fn capture_raw_stack(&self, out: &mut Vec<RawFrame>) {
        out.clear();
        if self.roots.active_frames == 0
            || self.state.fp.is_null()
            || self.state.frames_base.is_null()
            || self.state.fp < self.state.frames_base
            || self.state.fp >= self.state.frames_end
            || self.modules.is_empty()
        {
            return;
        }

        let mut cur_fp = self.state.fp;
        let mut frame_ip = self.state.cur_ip;
        let mut is_innermost = true;
        let mut count = 0usize;
        const MAX_FRAMES: usize = 256;

        loop {
            let frame = unsafe { &*cur_fp };
            let caller_saved_ip = frame.saved_ip;
            let f_mod = frame.module_id();
            let mod_id = if (f_mod as usize) < self.modules.len() {
                f_mod
            } else {
                self.active_module
            };

            if let Some(module) = self.modules.get(mod_id as usize) {
                let pc = resolve_frame_pc(module, frame.fn_id, frame_ip, is_innermost).unwrap_or(0);
                out.push(RawFrame {
                    mod_id,
                    fn_id: frame.fn_id,
                    pc,
                });
                count += 1;
                if count >= MAX_FRAMES {
                    break;
                }
            }

            if cur_fp == self.state.frames_base {
                break;
            }
            cur_fp = unsafe { cur_fp.sub(1) };
            frame_ip = caller_saved_ip;
            is_innermost = false;
        }

        out.reverse();
    }

    /// Export offline PGO shape-cardinality feedback for module 0 from warmed runtime `Pic4` arrays.
    ///
    /// Emits site-level cardinality & kind codes (`1..=8`, never raw `shape_id`s) plus `fn <id>`
    /// lines for all verified functions so `ibex-aot` knows which IC slots were cold (never hit).
    ///
    /// @ref LLP 0023#4-offline-pgo-shape-and-callee-feedback — offline PGO IC feedback export
    pub fn write_pgo_ic_feedback(&self, writer: &mut impl std::io::Write) -> std::io::Result<()> {
        use crate::abi::{
            PIC_ABSENT, PIC_ADD_INLINE, PIC_OWN_INLINE, PIC_OWN_OVERFLOW, PIC_PROTO_INLINE,
        };
        const SYNTH_SHAPE_MIN: u32 = 0x4000_0000;
        let Some(module) = self.modules.first() else {
            return Ok(());
        };
        let hash = crate::aot_rt::fnv1a64(&module.bytes);
        writeln!(writer, "# ibex-pgo-feedback v1")?;
        writeln!(writer, "# hash={hash:016x}")?;
        writeln!(writer, "# fn_count={}", module.funcs.len())?;
        for (fn_id, &is_ver) in module.verified.iter().enumerate() {
            if !is_ver {
                continue;
            }
            writeln!(writer, "fn {fn_id}")?;
            let Some(pics) = module.ics_storage.get(fn_id) else {
                continue;
            };
            for (slot, pic) in pics.iter().enumerate() {
                if slot > u8::MAX as usize {
                    break;
                }
                let mut count = 0u32;
                let mut own_inline = 0u32;
                let mut any_synth = false;
                let mut first_kind = 0u32;
                for e in &pic.entries {
                    if e.shape_id == 0 {
                        continue;
                    }
                    let kd = e.kind_epoch & 0xff;
                    if count == 0 {
                        first_kind = kd;
                    }
                    count += 1;
                    if e.shape_id >= SYNTH_SHAPE_MIN {
                        any_synth = true;
                    } else if kd == PIC_OWN_INLINE {
                        own_inline += 1;
                    }
                }
                if count == 0 {
                    continue;
                }
                let kind_code: u8 = if any_synth {
                    8
                } else if count == 1 {
                    match first_kind {
                        PIC_OWN_INLINE => 1,
                        PIC_PROTO_INLINE => 4,
                        PIC_OWN_OVERFLOW => 5,
                        PIC_ABSENT => 6,
                        PIC_ADD_INLINE => 7,
                        _ => 8,
                    }
                } else if count == 2 && own_inline == 2 {
                    2
                } else if own_inline == count {
                    3
                } else {
                    8
                };
                writeln!(writer, "ic {fn_id} {slot} {kind_code}")?;
            }
        }
        Ok(())
    }

    /// Resolve a [`RawFrame`] into its human-readable function name and `file:line:col` location.
    pub fn resolve_frame(&self, raw: RawFrame) -> ResolvedFrame {
        let Some(module) = self.modules.get(raw.mod_id as usize) else {
            return ResolvedFrame {
                fn_name: "<unknown>".to_owned(),
                source_file: String::new(),
                line: 0,
                col: 0,
                mod_id: raw.mod_id,
                fn_id: raw.fn_id,
                pc: raw.pc,
            };
        };
        let view = Some(module.view());
        let source_file = view
            .as_ref()
            .and_then(|v| v.debug_source_file())
            .unwrap_or_default();
        let raw_name = module
            .func_metas
            .get(raw.fn_id as usize)
            .and_then(|meta| view.as_ref().and_then(|v| v.string_to_rust(meta.name_str)))
            .unwrap_or_default();
        let fn_name = match raw_name.as_str() {
            "<script>" => "<module>".to_owned(),
            "<arrow>" | "" => {
                if raw.fn_id == module.entry_func && raw_name.is_empty() {
                    "<module>".to_owned()
                } else {
                    "<anonymous>".to_owned()
                }
            }
            other => other.to_owned(),
        };
        let (line, col) = view
            .as_ref()
            .and_then(|v| v.lookup_line(raw.fn_id, raw.pc))
            .unwrap_or((0, 0));

        ResolvedFrame {
            fn_name,
            source_file,
            line,
            col,
            mod_id: raw.mod_id,
            fn_id: raw.fn_id,
            pc: raw.pc,
        }
    }

    /// Drive a GC-derived walk of the live heap graph using the collector's own
    /// `VmRoots::visit_roots` and `scan_cell_pointers`.
    ///
    /// When `collect_first` is `true` (default for compacting snapshots), runs `collect_major()`
    /// first so dead garbage is reclaimed and `for_each_live_cell` visits the exact live set.
    ///
    /// @ref LLP 0005.004#3-gc-derived-streaming-heapsnapshot-exporter-cratesibex-inspectsrcheap_snapshotrs — GC-derived heap graph walk
    pub fn visit_heap_graph(
        &mut self,
        collect_first: bool,
        visitor: &mut dyn HeapGraphVisitor,
    ) -> Result<(), VmError> {
        if self.heap.is_corrupt() {
            return Err(VmError::OutOfMemory);
        }
        self.sync_heap_from_state();
        if collect_first {
            let gc_res = self.heap.collect_major(&mut self.roots);
            if gc_res.is_ok() {
                self.reclaim_dead_dict_shapes_after_major();
            }
            self.shapes.bump_proto_epoch();
            self.sync_state_from_heap();
            gc_res.map_err(|_| VmError::OutOfMemory)?;
        }

        // 1. Collect exact GC roots via `VmRoots::visit_roots`, excluding `bound_callbacks`
        //    (just like major GC) because live `NativeFnCell`s already own and emit their
        //    bound-callback capture edges.
        let mut root_ptrs = Vec::with_capacity(256);
        let prev_cb_gc_active = self.roots.callback_gc.active;
        self.roots.callback_gc.active = true;
        {
            let mut rc = ReadOnlyPtrCollector { out: &mut root_ptrs };
            self.roots.visit_roots(&mut rc);
        }
        self.roots.callback_gc.active = prev_cb_gc_active;

        let cage_base = self.heap.cage_base();

        // Collect all cells in the immutable template region `[8, template_ptr)` (matching gc.rs).
        let mut template_cells = Vec::new();
        {
            let mut tscan = 8u32;
            let tlimit = self.heap.template_ptr.min(self.heap.cage_len() as u32);
            while tscan < tlimit {
                let p = unsafe { cage_base.add(tscan as usize) };
                let hdr = unsafe { *(p as *const CellHeader) };
                if hdr.kind().is_none() || hdr.is_forwarded() {
                    break;
                }
                template_cells.push(HeapPtr32::new(tscan));
                let sz = unsafe { cell_byte_size(p) };
                if sz == 0 {
                    break;
                }
                let Some(next) = tscan.checked_add(align8(sz) as u32) else {
                    break;
                };
                tscan = next;
            }
        }

        // 2. Discover exact live cell set (including WeakMap ephemeron fixpoint in BFS mode).
        let mut live_set: HashSet<HeapPtr32> = HashSet::with_capacity(512);
        let mut live_cells: Vec<HeapPtr32> = Vec::with_capacity(512);
        if collect_first {
            self.heap.for_each_live_cell(|ptr, hdr, _raw| {
                if hdr.kind().is_some() && !hdr.is_forwarded() && live_set.insert(ptr) {
                    live_cells.push(ptr);
                }
            });
            for &p in root_ptrs.iter().chain(template_cells.iter()) {
                if self.is_valid_cell(p) && live_set.insert(p) {
                    live_cells.push(p);
                }
            }
        } else {
            let mut queue: VecDeque<HeapPtr32> = VecDeque::new();
            for &p in root_ptrs.iter().chain(template_cells.iter()) {
                if self.is_valid_cell(p) && live_set.insert(p) {
                    live_cells.push(p);
                    queue.push_back(p);
                }
            }
            let mut scratch = Vec::with_capacity(32);
            loop {
                while let Some(cell) = queue.pop_front() {
                    scratch.clear();
                    {
                        let mut sc = ReadOnlyPtrCollector { out: &mut scratch };
                        unsafe { scan_cell_pointers(cage_base, cell, &mut sc) };
                        self.visit_native_bound_captures(cell, &mut sc);
                    }
                    for &t in &scratch {
                        if self.is_valid_cell(t) && live_set.insert(t) {
                            live_cells.push(t);
                            queue.push_back(t);
                        }
                    }
                }
                // Ephemeron fixpoint for live WeakMaps (matching gc.rs:783-875).
                let mut progressed = false;
                let wm_cells: Vec<HeapPtr32> = live_cells
                    .iter()
                    .copied()
                    .filter(|&p| {
                        let raw = self.heap.ptr_to_raw(p);
                        unsafe { (*(raw as *const CellHeader)).kind() == Some(CellKind::WeakMap) }
                    })
                    .collect();
                for wm_ptr in wm_cells {
                    let entries = unsafe { (*(self.heap.ptr_to_raw(wm_ptr) as *const CollectionCell)).entries };
                    if !self.is_valid_cell(entries) || !live_set.contains(&entries) {
                        continue;
                    }
                    let eraw = self.heap.ptr_to_raw(entries);
                    let arr = unsafe { &*(eraw as *const SmallValueArrayCell) };
                    let len = (arr.len.min(arr.header.extra) as usize) & !1;
                    let elems = unsafe {
                        core::slice::from_raw_parts(
                            eraw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                            len,
                        )
                    };
                    for pair in elems.as_chunks::<2>().0 {
                        if let Some(k) = pair[0].as_ptr()
                            && live_set.contains(&k)
                            && let Some(v) = pair[1].as_ptr()
                            && self.is_valid_cell(v)
                            && live_set.insert(v)
                        {
                            live_cells.push(v);
                            queue.push_back(v);
                            progressed = true;
                        }
                    }
                }
                if !progressed {
                    break;
                }
            }
        }
        live_cells.sort_unstable_by_key(|p| p.raw());

        // 3. Build auxiliary semantic maps: overflow owners, WeakMap entries, reachable externals,
        //    ephemeron strong `key -> val` edges, and slab-backed HostArena string detection.
        let mut overflow_owners: HashMap<HeapPtr32, (u32, u16)> = HashMap::new();
        let mut weak_map_entries: HashSet<HeapPtr32> = HashSet::new();
        let mut ephemeron_edges: Vec<(HeapPtr32, HeapPtr32, HeapPtr32)> = Vec::new();
        let mut reachable_externals: HashSet<u32> = HashSet::new();
        let mut has_slab_backed_arena_str = false;

        for &ptr in &live_cells {
            let raw = self.heap.ptr_to_raw(ptr);
            let hdr = unsafe { *(raw as *const CellHeader) };
            match hdr.kind() {
                Some(CellKind::Object) => {
                    let obj = unsafe { &*(raw as *const ObjectCell) };
                    if !obj.overflow.is_null() {
                        overflow_owners.insert(obj.overflow, (hdr.extra, hdr.aux()));
                    }
                }
                Some(CellKind::WeakMap) => {
                    let col = unsafe { &*(raw as *const CollectionCell) };
                    if !col.entries.is_null() && live_set.contains(&col.entries) {
                        weak_map_entries.insert(col.entries);
                        let eraw = self.heap.ptr_to_raw(col.entries);
                        let arr = unsafe { &*(eraw as *const SmallValueArrayCell) };
                        let len = (arr.len.min(arr.header.extra) as usize) & !1;
                        let elems = unsafe {
                            core::slice::from_raw_parts(
                                eraw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                                len,
                            )
                        };
                        for pair in elems.as_chunks::<2>().0 {
                            if let Some(k) = pair[0].as_ptr()
                                && live_set.contains(&k)
                                && let Some(v) = pair[1].as_ptr()
                                && live_set.contains(&v)
                            {
                                ephemeron_edges.push((k, v, ptr));
                            }
                        }
                    }
                }
                Some(CellKind::ArrayBuffer) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                    let cell = unsafe { &*(raw as *const ArrayBufferCell) };
                    reachable_externals.insert(cell.ext_id);
                }
                Some(CellKind::StringExternal) => {
                    let cell = unsafe { &*(raw as *const StringExternalCell) };
                    if (hdr.flags() & FLAG_EXTERNAL) != 0 {
                        reachable_externals.insert(cell.ext_id);
                    } else if (hdr.flags() & FLAG_HOST_ARENA) != 0
                        && let Some((dp, _)) = self
                            .heap
                            .ept
                            .resolve(cell.ept_handle, ibex_heap::EPT_KIND_STRING)
                        && self.heap.is_in_host_arena(dp)
                    {
                        has_slab_backed_arena_str = true;
                    }
                }
                Some(CellKind::BigInt) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                    let cell = unsafe { &*(raw as *const BigIntCell) };
                    reachable_externals.insert(cell.inline_i64 as u32);
                }
                _ => {}
            }
        }

        let host_arena_bytes = self.heap.host_arena_bytes();

        // 4. Emit all live cell nodes.
        for &ptr in &live_cells {
            let raw = self.heap.ptr_to_raw(ptr);
            let hdr = unsafe { *(raw as *const CellHeader) };
            let Some(cell_kind) = hdr.kind() else {
                continue;
            };
            let mut self_size = unsafe { cell_byte_size(raw) };
            let (kind, name) = self.describe_cell(
                ptr,
                cell_kind,
                hdr,
                raw,
                &overflow_owners,
                &mut self_size,
            );
            visitor.on_node(HeapNodeInfo {
                node_ref: HeapNodeRef::Cell(ptr),
                kind,
                name,
                self_size,
            });
        }

        // 5. Emit distinct ExternalPayload nodes (reachable only; zero double-counting).
        let mut live_externals: HashSet<u32> = HashSet::new();
        for (ext_id, ext) in self.heap.externals_ref().iter().enumerate() {
            let id = ext_id as u32;
            if ext.live && (collect_first || reachable_externals.contains(&id)) {
                live_externals.insert(id);
                visitor.on_node(HeapNodeInfo {
                    node_ref: HeapNodeRef::External(id),
                    kind: HeapNodeKind::Native,
                    name: format!("ExternalPayload#{id}"),
                    self_size: ext.data.byte_len(),
                });
            }
        }

        // 6. Emit HostArena node when active (distinguishing unpromoted vs unfreed slabs).
        let emit_host_arena = host_arena_bytes > 0;
        if emit_host_arena {
            let name = if has_slab_backed_arena_str {
                "HostArena"
            } else {
                "HostArena (unfreed slabs)"
            };
            visitor.on_node(HeapNodeInfo {
                node_ref: HeapNodeRef::HostArena,
                kind: HeapNodeKind::Native,
                name: name.to_owned(),
                self_size: host_arena_bytes,
            });
        }

        // 7. Emit categorized GC root edges + template region roots + completeness fallback.
        self.emit_root_edges(
            &root_ptrs,
            &template_cells,
            &live_set,
            emit_host_arena,
            visitor,
        );

        // 8. Emit all cell edges (semantic overlay + weak entries + externals + GC completeness).
        let mut gc_edges = Vec::with_capacity(32);
        let mut emitted_counts: HashMap<HeapPtr32, usize> = HashMap::new();
        for &ptr in &live_cells {
            gc_edges.clear();
            emitted_counts.clear();
            {
                let mut sc = ReadOnlyPtrCollector { out: &mut gc_edges };
                unsafe { scan_cell_pointers(cage_base, ptr, &mut sc) };
            }
            self.emit_cell_edges(
                ptr,
                &live_set,
                &live_externals,
                &overflow_owners,
                &weak_map_entries,
                emit_host_arena,
                &mut emitted_counts,
                visitor,
            );
            let mut seen_gc: HashMap<HeapPtr32, usize> = HashMap::new();
            let mut fallback_idx = 0u32;
            for &target in &gc_edges {
                if !live_set.contains(&target) {
                    continue;
                }
                let seen = seen_gc.entry(target).or_insert(0);
                *seen += 1;
                let already = emitted_counts.get(&target).copied().unwrap_or(0);
                if *seen > already {
                    visitor.on_edge(
                        HeapNodeRef::Cell(ptr),
                        HeapEdgeKind::Internal,
                        HeapEdgeLabel::Owned(format!("gc_slot_{fallback_idx}")),
                        HeapNodeRef::Cell(target),
                    );
                    fallback_idx += 1;
                }
            }
        }

        // 9. Emit V8-style strong ephemeron edges (`live key -> value`) so WeakMap-held values
        //    are properly accounted as retained by their live keys in dominator trees.
        for (key, val, wm_ptr) in ephemeron_edges {
            visitor.on_edge(
                HeapNodeRef::Cell(key),
                HeapEdgeKind::Internal,
                HeapEdgeLabel::Owned(format!("weakmap_value@0x{:x}", wm_ptr.raw())),
                HeapNodeRef::Cell(val),
            );
        }

        Ok(())
    }

    fn is_valid_cell(&self, ptr: HeapPtr32) -> bool {
        if ptr.is_null() || !ptr.is_aligned() || self.heap.is_corrupt() {
            return false;
        }
        let off = ptr.raw() as usize;
        if off.saturating_add(core::mem::size_of::<CellHeader>()) > self.heap.cage_len() {
            return false;
        }
        let raw = self.heap.ptr_to_raw(ptr);
        let hdr = unsafe { *(raw as *const CellHeader) };
        hdr.kind().is_some() && !hdr.is_forwarded()
    }

    fn visit_native_bound_captures(&mut self, cell: HeapPtr32, v: &mut dyn SlotVisitor) {
        let raw = self.heap.ptr_to_raw(cell);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.kind() == Some(CellKind::NativeFn) && hdr.extra == BuiltinId::BoundCallback as u32 {
            let cap = unsafe { (*(raw as *const NativeFnCell)).bound_cap as usize };
            if let Some(cb) = self.roots.bound_callbacks.get_mut(cap) {
                cb.visit_slots(v);
            }
        }
    }

    fn describe_cell(
        &self,
        ptr: HeapPtr32,
        cell_kind: CellKind,
        hdr: CellHeader,
        raw: *const u8,
        overflow_owners: &HashMap<HeapPtr32, (u32, u16)>,
        self_size: &mut usize,
    ) -> (HeapNodeKind, String) {
        match cell_kind {
            CellKind::Object => {
                if ptr == self.roots.intrinsics.global_obj {
                    (HeapNodeKind::Object, "globalThis".to_owned())
                } else {
                    (HeapNodeKind::Object, "Object".to_owned())
                }
            }
            CellKind::Array => (HeapNodeKind::Array, "Array".to_owned()),
            CellKind::StringInline | CellKind::StringSlice => {
                let s = unsafe { heap_string_to_rust(&self.heap, ptr) };
                (HeapNodeKind::String, truncate_label(&s, 64))
            }
            CellKind::StringExternal => {
                let cell = unsafe { &*(raw as *const StringExternalCell) };
                let resolved_ptr = self
                    .heap
                    .ept
                    .resolve(cell.ept_handle, ibex_heap::EPT_KIND_STRING)
                    .map(|(p, _)| p);
                let in_arena = (hdr.flags() & FLAG_HOST_ARENA) != 0
                    && resolved_ptr.is_some_and(|dp| self.heap.is_in_host_arena(dp));
                // Caller-borrowed strings (`intern_borrowed_ascii`) have FLAG_HOST_ARENA set but
                // live outside `Heap::host_arena`, so account their bytes directly on the string.
                if (hdr.flags() & FLAG_HOST_ARENA) != 0 && !in_arena {
                    *self_size = self_size.saturating_add(cell.byte_len as usize);
                }
                let s = if resolved_ptr.is_some() && cell.byte_len <= 128 {
                    unsafe { heap_string_to_rust(&self.heap, ptr) }
                } else if in_arena {
                    format!("(host-arena string len={})", cell.byte_len)
                } else if (hdr.flags() & FLAG_HOST_ARENA) != 0 {
                    format!("(borrowed string len={})", cell.byte_len)
                } else {
                    format!("(external string len={})", cell.byte_len)
                };
                (HeapNodeKind::String, truncate_label(&s, 64))
            }
            CellKind::Closure => {
                let cl = unsafe { &*(raw as *const ClosureCell) };
                let resolved = self.resolve_frame(RawFrame {
                    mod_id: cl.module_id,
                    fn_id: hdr.extra,
                    pc: 0,
                });
                (HeapNodeKind::Closure, resolved.fn_name)
            }
            CellKind::NativeFn => {
                let nf = unsafe { &*(raw as *const NativeFnCell) };
                let name = if !nf.name_str.is_null() {
                    let s = unsafe { heap_string_to_rust(&self.heap, nf.name_str) };
                    if hdr.extra == BuiltinId::InvokeHostCap as u32 {
                        format!("HostCap:{s}")
                    } else if !s.is_empty() {
                        s
                    } else {
                        format!("builtin#{}", hdr.extra)
                    }
                } else if hdr.extra == BuiltinId::InvokeHostCap as u32 {
                    format!("HostCap#{}", nf.bound_cap)
                } else {
                    format!("builtin#{}", hdr.extra)
                };
                (HeapNodeKind::Closure, name)
            }
            CellKind::BoxedDouble => (HeapNodeKind::Number, "number".to_owned()),
            CellKind::SmallValueArray => {
                if (hdr.flags() & FLAG_WEAK_ENTRIES) != 0 {
                    (HeapNodeKind::Array, "WeakEntries".to_owned())
                } else if overflow_owners.contains_key(&ptr) {
                    (HeapNodeKind::Array, "ObjectOverflow".to_owned())
                } else {
                    (HeapNodeKind::Array, "SmallValueArray".to_owned())
                }
            }
            CellKind::DoubleArray => (HeapNodeKind::Array, "DoubleArray".to_owned()),
            CellKind::UpvalCell => (HeapNodeKind::Hidden, "UpvalCell".to_owned()),
            CellKind::ArrayBuffer => (HeapNodeKind::Object, "ArrayBuffer".to_owned()),
            CellKind::TypedArray => {
                let ta_name = match hdr.aux() {
                    x if x == TypedArrayKind::Uint8 as u16 => "Uint8Array",
                    x if x == TypedArrayKind::Int8 as u16 => "Int8Array",
                    x if x == TypedArrayKind::Uint8Clamped as u16 => "Uint8ClampedArray",
                    x if x == TypedArrayKind::Int16 as u16 => "Int16Array",
                    x if x == TypedArrayKind::Uint16 as u16 => "Uint16Array",
                    x if x == TypedArrayKind::Int32 as u16 => "Int32Array",
                    x if x == TypedArrayKind::Uint32 as u16 => "Uint32Array",
                    x if x == TypedArrayKind::Float32 as u16 => "Float32Array",
                    x if x == TypedArrayKind::Float64 as u16 => "Float64Array",
                    x if x == TypedArrayKind::BigInt64 as u16 => "BigInt64Array",
                    x if x == TypedArrayKind::BigUint64 as u16 => "BigUint64Array",
                    _ => "TypedArray",
                };
                (HeapNodeKind::Object, ta_name.to_owned())
            }
            CellKind::DictStorage => (HeapNodeKind::Hidden, "DictStorage".to_owned()),
            CellKind::BigInt => (HeapNodeKind::BigInt, "BigInt".to_owned()),
            CellKind::Promise => (HeapNodeKind::Object, "Promise".to_owned()),
            CellKind::Map => (HeapNodeKind::Object, "Map".to_owned()),
            CellKind::Set => (HeapNodeKind::Object, "Set".to_owned()),
            CellKind::WeakMap => (HeapNodeKind::Object, "WeakMap".to_owned()),
            CellKind::WeakSet => (HeapNodeKind::Object, "WeakSet".to_owned()),
            CellKind::RegExp => {
                let re = unsafe { &*(raw as *const RegExpCell) };
                let pat = if !re.source.is_null() {
                    unsafe { heap_string_to_rust(&self.heap, re.source) }
                } else {
                    String::new()
                };
                (HeapNodeKind::RegExp, truncate_label(&format!("/{pat}/"), 64))
            }
            CellKind::Proxy => (HeapNodeKind::Object, "Proxy".to_owned()),
            CellKind::WeakRef => (HeapNodeKind::Object, "WeakRef".to_owned()),
        }
    }

    fn emit_root_edges(
        &self,
        all_root_ptrs: &[HeapPtr32],
        template_cells: &[HeapPtr32],
        live_set: &HashSet<HeapPtr32>,
        emit_host_arena: bool,
        visitor: &mut dyn HeapGraphVisitor,
    ) {
        let mut emitted: HashSet<HeapPtr32> = HashSet::new();
        let mut emit = |cat: RootCategory, label: HeapEdgeLabel<'_>, ptr: HeapPtr32| {
            if !ptr.is_null() && live_set.contains(&ptr) {
                emitted.insert(ptr);
                visitor.on_root_edge(cat, label, HeapNodeRef::Cell(ptr));
            }
        };

        emit(
            RootCategory::Globals,
            HeapEdgeLabel::Name("globalThis"),
            self.roots.intrinsics.global_obj,
        );

        for (idx, slot) in self.roots.host_roots.iter().enumerate() {
            if slot.live
                && let Some(ptr) = slot.value.as_ptr()
            {
                let label = if slot.is_promise {
                    format!("host_promise[{idx}]")
                } else {
                    format!("host_root[{idx}]")
                };
                emit(RootCategory::HostRoots, HeapEdgeLabel::Owned(label), ptr);
            }
        }

        let mut reg_high_water = 0usize;
        let base_addr = self.roots.reg_stack.as_ptr() as usize;
        for (fi, f) in self.roots.frames[..self.roots.active_frames].iter().enumerate() {
            if let Some(p) = f.closure.as_ptr() {
                emit(RootCategory::Stack, HeapEdgeLabel::Owned(format!("frame[{fi}].closure")), p);
            }
            if let Some(p) = f.this_val.as_ptr() {
                emit(RootCategory::Stack, HeapEdgeLabel::Owned(format!("frame[{fi}].this")), p);
            }
            if !f.regs.is_null() {
                let start = (f.regs as usize - base_addr) / core::mem::size_of::<Value>();
                let end = start + (f.num_regs as usize);
                if end > reg_high_water {
                    reg_high_water = end;
                }
            }
        }
        let limit = reg_high_water.min(self.roots.reg_stack.len());
        for (ri, slot) in self.roots.reg_stack[..limit].iter().enumerate() {
            if let Some(p) = slot.as_ptr() {
                emit(RootCategory::Stack, HeapEdgeLabel::Owned(format!("reg[{ri}]")), p);
            }
        }

        for (hi, h) in self.roots.handles.iter().enumerate() {
            if let Some(p) = h.as_ptr() {
                emit(RootCategory::Handles, HeapEdgeLabel::Owned(format!("handle[{hi}]")), p);
            }
        }

        for (ii, raw_ptr) in self.roots.intrinsics.to_u32_vec().into_iter().enumerate() {
            let p = HeapPtr32::new(raw_ptr);
            if p != self.roots.intrinsics.global_obj {
                emit(RootCategory::Intrinsics, HeapEdgeLabel::Owned(format!("intrinsic[{ii}]")), p);
            }
        }

        for (ai, &p) in self.roots.atoms.cells.iter().enumerate() {
            if !p.is_null() {
                emit(RootCategory::Atoms, HeapEdgeLabel::Owned(format!("atom[{ai}]")), p);
            }
        }

        for (mi, ms) in self.roots.mod_strings.iter().enumerate() {
            for (si, &p) in ms.iter().enumerate() {
                if !p.is_null() {
                    emit(
                        RootCategory::ModuleStrings,
                        HeapEdgeLabel::Owned(format!("mod[{mi}].str[{si}]")),
                        p,
                    );
                }
            }
        }
        for (mi, tmpls) in self.roots.obj_tmpl_slots.iter().enumerate() {
            for (ti, tmpl) in tmpls.iter().enumerate() {
                for (si, sv) in tmpl.iter().enumerate() {
                    if let Some(p) = sv.as_ptr() {
                        emit(
                            RootCategory::Templates,
                            HeapEdgeLabel::Owned(format!("mod[{mi}].tmpl[{ti}][{si}]")),
                            p,
                        );
                    }
                }
            }
        }
        if let Some(p) = self.roots.pending_exception.as_ptr() {
            emit(RootCategory::Other, HeapEdgeLabel::Name("pending_exception"), p);
        }
        for (ji, job) in self.roots.microtasks.iter().enumerate() {
            if let Some(p) = job.callback.as_ptr() {
                emit(RootCategory::Microtasks, HeapEdgeLabel::Owned(format!("job[{ji}].cb")), p);
            }
            if let Some(p) = job.arg.as_ptr() {
                emit(RootCategory::Microtasks, HeapEdgeLabel::Owned(format!("job[{ji}].arg")), p);
            }
            emit(RootCategory::Microtasks, HeapEdgeLabel::Owned(format!("job[{ji}].child")), job.child);
        }
        let c_len = (self.state.c_microtasks_len as usize).min(self.roots.c_microtasks.len());
        for (ci, job) in self.roots.c_microtasks[..c_len].iter().enumerate() {
            if let Some(p) = job.callback.as_ptr() {
                emit(RootCategory::Microtasks, HeapEdgeLabel::Owned(format!("c_job[{ci}].cb")), p);
            }
            if let Some(p) = job.arg.as_ptr() {
                emit(RootCategory::Microtasks, HeapEdgeLabel::Owned(format!("c_job[{ci}].arg")), p);
            }
        }

        drop(emit);

        for (ti, &p) in template_cells.iter().enumerate() {
            if !p.is_null() && live_set.contains(&p) && emitted.insert(p) {
                visitor.on_root_edge(
                    RootCategory::Templates,
                    HeapEdgeLabel::Owned(format!("template_cell[{ti}]")),
                    HeapNodeRef::Cell(p),
                );
            }
        }

        let mut extra_idx = 0u32;
        for &p in all_root_ptrs {
            if !p.is_null() && live_set.contains(&p) && !emitted.contains(&p) {
                emitted.insert(p);
                visitor.on_root_edge(
                    RootCategory::Other,
                    HeapEdgeLabel::Owned(format!("gc_root[{extra_idx}]")),
                    HeapNodeRef::Cell(p),
                );
                extra_idx += 1;
            }
        }

        if emit_host_arena {
            visitor.on_root_edge(
                RootCategory::HostRoots,
                HeapEdgeLabel::Name("host_arena"),
                HeapNodeRef::HostArena,
            );
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_cell_edges(
        &mut self,
        ptr: HeapPtr32,
        live_set: &HashSet<HeapPtr32>,
        live_externals: &HashSet<u32>,
        overflow_owners: &HashMap<HeapPtr32, (u32, u16)>,
        weak_map_entries: &HashSet<HeapPtr32>,
        emit_host_arena: bool,
        emitted_counts: &mut HashMap<HeapPtr32, usize>,
        visitor: &mut dyn HeapGraphVisitor,
    ) {
        let from = HeapNodeRef::Cell(ptr);
        let raw = self.heap.ptr_to_raw(ptr);
        let hdr = unsafe { *(raw as *const CellHeader) };
        let Some(cell_kind) = hdr.kind() else {
            return;
        };

        let mut emit_cell = |kind: HeapEdgeKind, label: HeapEdgeLabel<'_>, target: HeapPtr32| {
            if !target.is_null() && live_set.contains(&target) {
                *emitted_counts.entry(target).or_insert(0) += 1;
                visitor.on_edge(from, kind, label, HeapNodeRef::Cell(target));
            }
        };

        match cell_kind {
            CellKind::BoxedDouble | CellKind::StringInline | CellKind::DoubleArray => {}
            CellKind::StringSlice => {
                let cell = unsafe { &*(raw as *const StringSliceCell) };
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("parent"), cell.parent);
            }
            CellKind::StringExternal => {
                let cell = unsafe { &*(raw as *const StringExternalCell) };
                if (hdr.flags() & FLAG_EXTERNAL) != 0 && live_externals.contains(&cell.ext_id) {
                    visitor.on_edge(
                        from,
                        HeapEdgeKind::Internal,
                        HeapEdgeLabel::Name("backing_store"),
                        HeapNodeRef::External(cell.ext_id),
                    );
                } else if (hdr.flags() & FLAG_HOST_ARENA) != 0
                    && emit_host_arena
                    && let Some((dp, _)) = self
                        .heap
                        .ept
                        .resolve(cell.ept_handle, ibex_heap::EPT_KIND_STRING)
                    && self.heap.is_in_host_arena(dp)
                {
                    visitor.on_edge(
                        from,
                        HeapEdgeKind::Internal,
                        HeapEdgeLabel::Name("host_arena"),
                        HeapNodeRef::HostArena,
                    );
                }
            }
            CellKind::ArrayBuffer => {
                let cell = unsafe { &*(raw as *const ArrayBufferCell) };
                if (hdr.flags() & FLAG_EXTERNAL) != 0 && live_externals.contains(&cell.ext_id) {
                    visitor.on_edge(
                        from,
                        HeapEdgeKind::Internal,
                        HeapEdgeLabel::Name("backing_store"),
                        HeapNodeRef::External(cell.ext_id),
                    );
                }
            }
            CellKind::BigInt => {
                let cell = unsafe { &*(raw as *const BigIntCell) };
                if (hdr.flags() & FLAG_EXTERNAL) != 0 {
                    let ext_id = cell.inline_i64 as u32;
                    if live_externals.contains(&ext_id) {
                        visitor.on_edge(
                            from,
                            HeapEdgeKind::Internal,
                            HeapEdgeLabel::Name("backing_store"),
                            HeapNodeRef::External(ext_id),
                        );
                    }
                }
            }
            CellKind::Object => {
                let obj = unsafe { &*(raw as *const ObjectCell) };
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("overflow"), obj.overflow);
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), obj.proto);

                let shape_id = hdr.extra;
                let inline_cap = hdr.aux() as usize;
                let mut slot_names: HashMap<u32, String> = HashMap::new();
                if (shape_id as usize) < self.shapes.shapes.len() {
                    for (atom_id, desc) in self.shapes.own_keys_in_order(shape_id) {
                        if (atom_id as usize) < self.roots.atoms.names.len() {
                            slot_names.insert(desc.slot, self.roots.atoms.get_str(atom_id).to_owned());
                        }
                    }
                }
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        raw.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue,
                        inline_cap,
                    )
                };
                for (i, sv) in slots.iter().enumerate() {
                    if let Some(target) = sv.as_ptr() {
                        if let Some(name) = slot_names.get(&(i as u32)) {
                            emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name(name), target);
                        } else {
                            emit_cell(
                                HeapEdgeKind::Internal,
                                HeapEdgeLabel::Owned(format!("slot_{i}")),
                                target,
                            );
                        }
                    }
                }
            }
            CellKind::SmallValueArray | CellKind::DictStorage => {
                let arr = unsafe { &*(raw as *const SmallValueArrayCell) };
                let len = arr.len.min(arr.header.extra) as usize;
                let elems = unsafe {
                    core::slice::from_raw_parts(
                        raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                        len,
                    )
                };
                if (hdr.flags() & FLAG_WEAK_ENTRIES) != 0 {
                    let is_weak_map = weak_map_entries.contains(&ptr);
                    for (idx, sv) in elems.iter().enumerate() {
                        if let Some(target) = sv.as_ptr() {
                            let label = if is_weak_map {
                                if idx % 2 == 0 {
                                    format!("weak_key_{}", idx / 2)
                                } else {
                                    format!("weak_val_{}", idx / 2)
                                }
                            } else {
                                format!("weak_entry_{idx}")
                            };
                            emit_cell(HeapEdgeKind::Weak, HeapEdgeLabel::Owned(label), target);
                        }
                    }
                } else if let Some(&(shape_id, inline_cap)) = overflow_owners.get(&ptr) {
                    let inline_cap = inline_cap as u32;
                    let mut slot_names: HashMap<u32, String> = HashMap::new();
                    if (shape_id as usize) < self.shapes.shapes.len() {
                        for (atom_id, desc) in self.shapes.own_keys_in_order(shape_id) {
                            if desc.slot >= inline_cap && (atom_id as usize) < self.roots.atoms.names.len() {
                                slot_names.insert(
                                    desc.slot - inline_cap,
                                    self.roots.atoms.get_str(atom_id).to_owned(),
                                );
                            }
                        }
                    }
                    for (idx, sv) in elems.iter().enumerate() {
                        if let Some(target) = sv.as_ptr() {
                            if let Some(name) = slot_names.get(&(idx as u32)) {
                                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name(name), target);
                            } else {
                                emit_cell(HeapEdgeKind::Element, HeapEdgeLabel::Index(idx as u32), target);
                            }
                        }
                    }
                } else {
                    for (idx, sv) in elems.iter().enumerate() {
                        if let Some(target) = sv.as_ptr() {
                            emit_cell(HeapEdgeKind::Element, HeapEdgeLabel::Index(idx as u32), target);
                        }
                    }
                }
            }
            CellKind::Array => {
                let arr = unsafe { &*(raw as *const ArrayCell) };
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), arr.proto);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("elements"), arr.storage);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("properties"), arr.props);
            }
            CellKind::Closure => {
                let cl = unsafe { &*(raw as *const ClosureCell) };
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), cl.proto);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("properties"), cl.props);
                let n = hdr.aux() as usize;
                let upvals = unsafe {
                    core::slice::from_raw_parts(
                        raw.add(core::mem::size_of::<ClosureCell>()) as *const SmallValue,
                        n,
                    )
                };
                for (i, uv) in upvals.iter().enumerate() {
                    if let Some(target) = uv.as_ptr() {
                        emit_cell(
                            HeapEdgeKind::Context,
                            HeapEdgeLabel::Owned(format!("upval_{i}")),
                            target,
                        );
                    }
                }
            }
            CellKind::UpvalCell => {
                let uv = unsafe { &*(raw as *const UpvalCell) };
                if let Some(target) = uv.value.as_ptr() {
                    emit_cell(HeapEdgeKind::Context, HeapEdgeLabel::Name("value"), target);
                }
            }
            CellKind::NativeFn => {
                let nf = unsafe { &*(raw as *const NativeFnCell) };
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), nf.proto);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("properties"), nf.props);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("name"), nf.name_str);
                if hdr.extra == BuiltinId::BoundCallback as u32 {
                    let cap = nf.bound_cap as usize;
                    let mut captures = Vec::new();
                    if let Some(cb) = self.roots.bound_callbacks.get_mut(cap) {
                        let mut rc = ReadOnlyPtrCollector { out: &mut captures };
                        cb.visit_slots(&mut rc);
                    }
                    for (ci, target) in captures.into_iter().enumerate() {
                        emit_cell(
                            HeapEdgeKind::Internal,
                            HeapEdgeLabel::Owned(format!("bound_capture_{ci}")),
                            target,
                        );
                    }
                }
            }
            CellKind::TypedArray => {
                let ta = unsafe { &*(raw as *const TypedArrayCell) };
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("buffer"), ta.buffer);
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), ta.proto);
            }
            CellKind::Promise => {
                let pr = unsafe { &*(raw as *const PromiseCell) };
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), pr.proto);
                if let Some(target) = pr.result.as_ptr() {
                    emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("result"), target);
                }
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("reactions"), pr.reactions);
            }
            CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet => {
                let col = unsafe { &*(raw as *const CollectionCell) };
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), col.proto);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("entries"), col.entries);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("properties"), col.props);
            }
            CellKind::RegExp => {
                let re = unsafe { &*(raw as *const RegExpCell) };
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), re.proto);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("source"), re.source);
                if let Some(target) = re.last_index.as_ptr() {
                    emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("lastIndex"), target);
                }
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("properties"), re.props);
            }
            CellKind::Proxy => {
                let px = unsafe { &*(raw as *const ProxyCell) };
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("target"), px.target);
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("handler"), px.handler);
            }
            CellKind::WeakRef => {
                let wr = unsafe { &*(raw as *const WeakRefCell) };
                emit_cell(HeapEdgeKind::Property, HeapEdgeLabel::Name("__proto__"), wr.proto);
                if let Some(target) = wr.target.as_ptr() {
                    emit_cell(HeapEdgeKind::Weak, HeapEdgeLabel::Name("target"), target);
                }
                emit_cell(HeapEdgeKind::Internal, HeapEdgeLabel::Name("properties"), wr.props);
            }
        }
    }
}

struct NativeProfileGuard {
    vm: *mut Vm,
    callee: NativeCallee,
}

impl Drop for NativeProfileGuard {
    fn drop(&mut self) {
        let vm = unsafe { &mut *self.vm };
        if let Some(mut sink) = vm.profiler.take() {
            let now = Instant::now();
            let fuel = vm.live_fuel_spent();
            sink.on_native_exit(vm, self.callee, now, fuel);
            vm.profiler = Some(sink);
        }
    }
}

/// Dispatch a native builtin with optional panic-safe entry/exit wall-time and fuel measurement.
/// When `vm.profiler` is `None`, executes a single branch and delegates directly to `call_builtin`.
///
/// @ref LLP 0005.004#2-dual-mode-profiler-cratesibex-inspectsrcprofilerrs — native/HostCap entry-exit profiling
#[inline]
pub(crate) fn call_native_profiled(
    vm: &mut Vm,
    bid: BuiltinId,
    name_str: HeapPtr32,
    this_val: Value,
    args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    if vm.profiler.is_none() {
        return crate::builtins::call_builtin(vm, bid, this_val, args, bound_cap);
    }
    let callee = NativeCallee {
        builtin_id: bid,
        bound_cap,
        name_str,
    };
    if let Some(mut sink) = vm.profiler.take() {
        let now = Instant::now();
        let fuel = vm.live_fuel_spent();
        sink.on_native_enter(vm, callee, now, fuel);
        vm.profiler = Some(sink);
    }
    let _guard = NativeProfileGuard {
        vm: vm as *mut Vm,
        callee,
    };
    crate::builtins::call_builtin(vm, bid, this_val, args, bound_cap)
}

fn resolve_frame_pc(
    module: &LoadedModule,
    fn_id: u32,
    ip: *const u8,
    is_innermost: bool,
) -> Option<u32> {
    let idx = fn_id as usize;
    let fm = module.funcs.get(idx)?;
    let meta = module.func_metas.get(idx)?;
    let code_base = fm.code;
    let code_len = meta.code_len as usize;
    if code_base.is_null() || code_len == 0 {
        return None;
    }
    if ip.is_null() {
        return Some(0);
    }
    let ip_addr = ip as usize;
    let base_addr = code_base as usize;
    if ip_addr < base_addr || ip_addr > base_addr + code_len {
        return Some(0);
    }
    let raw_off = ip_addr - base_addr;
    let pc = if is_innermost {
        raw_off.min(code_len - 1)
    } else {
        raw_off.saturating_sub(1).min(code_len - 1)
    };
    Some(pc as u32)
}

fn truncate_label(s: &str, max_chars: usize) -> String {
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if i >= max_chars {
            out.push_str("...");
            break;
        }
        out.push(ch);
    }
    out
}
