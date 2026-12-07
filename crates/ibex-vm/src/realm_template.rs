//! Immutable locked-down `RealmTemplate` capture and zero-`mmap` in-place `Vm` reset.
//!
//! Captures a compacted intrinsic (or module-warmed) realm once per process and resets pooled
//! `Vm` shells in place via plain `memcpy` without unmapping or remapping `Cage`, `reg_stack`,
//! or `frames` (compatible with any `max_heap_bytes >= tmpl.min_heap_bytes()`).
//!
//! @ref LLP 0006.001#3-native-lockdown--fast-pooled-realmtemplate-reset-replacing-preludejs-shims--per-call-mmap — pooled RealmTemplate reset

use crate::abi::{ArrTmplEntry, ByValEntry, DISPATCH_OK, FuncExecMeta, IbexAotFn, ObjTmplEntry, Pic4};
use crate::builtins::BuiltinId;
use crate::cap_table::{CapCallback, CapSlot, CapTable};
use crate::collections::SymbolTable;
use crate::fuel::TURN_IDLE;
use crate::modules_rt::LoadedModule;
use crate::regexp::RegExpCache;
use crate::shape::ShapeTable;
use crate::string::AtomTable;
use crate::vm::{BoundCallback, Intrinsics, Vm, VmError, WellKnownAtoms};
use ibex_bc::FunctionMeta;
use ibex_heap::{
    CellKind, ClosureCell, NativeFnCell, ObjectCell, PromiseCell, RegExpCell, SlotVisitor,
    SmallValueArrayCell, UpvalCell, WeakRefCell,
};
use ibex_value::{HeapPtr32, SmallValue, SymbolId, Value};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// @ref LLP 0007.013#21-realmtemplate-parallel-content-id-in-place-external-reuse--module-prefix-reuse-realm_templaters-gcrs — 4-way parallel template_content_id
fn template_content_id(
    template_bytes: &[u8],
    old_start: u32,
    old_bytes: &[u8],
    modules: &[ModuleTemplate],
    root_bits: u64,
    atoms_len: usize,
    shape_epoch: u64,
) -> u64 {
    let mut h: u64 = 0x9e37_79b1_85eb_ca87;
    let mut fold = |v: u64| {
        h ^= v.wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
        h = h
            .rotate_left(27)
            .wrapping_mul(0x9e37_79b1_85eb_ca87)
            .wrapping_add(0x85eb_ca77_c2b2_ae63);
    };
    fold(old_start as u64);
    fold(root_bits);
    fold(atoms_len as u64);
    fold(shape_epoch);
    fold(template_bytes.len() as u64);
    fold(crate::snapshot::snapshot_checksum(template_bytes));
    fold(old_bytes.len() as u64);
    fold(crate::snapshot::snapshot_checksum(old_bytes));
    for m in modules {
        fold(m.bytes.len() as u64);
        fold(m.entry_func as u64);
        fold(crate::snapshot::snapshot_checksum(&m.bytes));
    }
    if h == 0 { 1 } else { h }
}

#[derive(Clone)]
struct ModuleTemplate {
    bytes: Arc<[u8]>,
    func_metas: Arc<[FunctionMeta]>,
    consts: Arc<[f64]>,
    header: ibex_bc::IbcHeader,
    mod_str_atoms: Vec<u32>,
    /// `(shape_id, inline_cap, slot_count, alloc_bytes, ready)`
    obj_tmpls_meta: Vec<(u32, u16, u16, u32, u32)>,
    /// `(elem_count, cap, da_bytes, ready)`
    arr_tmpls_meta: Vec<(u32, u32, u32, u32)>,
    arr_tmpl_doubles: Vec<Arc<[f64]>>,
    /// Verified bytecode start byte offset within `bytes` (`None` if not yet verified).
    verified_code_offsets: Vec<Option<usize>>,
    /// Captured AOT function pointers (`Copy + Send + Sync`, pointing into static `.text`).
    ///
    /// @ref LLP 0007.003#21-preserving-funcexecmetaaot_fn-in-realmtemplate — preserve AOT pointers across resets
    aot_fns: Vec<Option<IbexAotFn>>,
    entry_func: u32,
    declared_caps: HashSet<(String, String)>,
    mod_strings: Vec<HeapPtr32>,
    obj_tmpl_slots: Vec<Box<[SmallValue]>>,
}

/// Reusable, immutable snapshot of a compacted intrinsic (or module-warmed) realm for
/// sub-millisecond, zero-`mmap` in-place [`Vm::reset_from_template`].
#[derive(Clone)]
pub struct RealmTemplate {
    id: u64,
    template_bytes: Arc<[u8]>,
    old_start: u32,
    old_bytes: Vec<u8>,
    externals: Vec<Option<Arc<[u8]>>>,
    intrinsics: Intrinsics,
    wk: WellKnownAtoms,
    shapes: ShapeTable,
    atoms: AtomTable,
    symbols_descriptions: Vec<Option<String>>,
    symbols_global_for: HashMap<String, SymbolId>,
    symbols_registered: HashSet<u32>,
    bound_callbacks: Vec<BoundCallback>,
    bound_preset_bytes: usize,
    promise_settled: Vec<bool>,
    combinator_remaining: Vec<u32>,
    proto_root_shapes: Vec<(HeapPtr32, u32)>,
    null_proto_root_shape: u32,
    iter_obj_shape: u32,
    iter_result_shape: u32,
    empty_str: HeapPtr32,
    iter_proto: HeapPtr32,
    host_slots: HeapPtr32,
    ascii_chars: [HeapPtr32; 128],
    web_slots: [Value; 4],
    abort_signal_atom: u32,
    external_natives: Vec<crate::host::ExternalNativeEntry>,
    regexps: RegExpCache,
    modules: Vec<ModuleTemplate>,
    active_module: u32,
    root_value: Value,
    locked_down: bool,
    allow_eval: bool,
    rng_state: u64,
    min_heap_bytes: usize,
    prelude_caps: Vec<CapSlot>,
}

impl RealmTemplate {
    /// Static realm-prelude `CapSlot`s captured in this template that must be rebound on reset.
    #[inline]
    pub fn prelude_caps(&self) -> &[CapSlot] {
        &self.prelude_caps
    }
    /// Minimum `max_heap_bytes` required by a target `Vm` shell to reset from this template.
    #[inline]
    pub fn min_heap_bytes(&self) -> usize {
        self.min_heap_bytes
    }

    #[inline]
    pub fn template_bytes_len(&self) -> usize {
        self.template_bytes.len()
    }

    #[inline]
    pub fn old_bytes_len(&self) -> usize {
        self.old_bytes.len()
    }

    #[inline]
    pub fn is_locked_down(&self) -> bool {
        self.locked_down
    }

    #[inline]
    pub fn module_count(&self) -> usize {
        self.modules.len()
    }

    /// Approximate resident memory of this captured template (used for checkpoint byte caps).
    #[inline]
    pub fn approx_bytes(&self) -> usize {
        let ext_bytes: usize = self
            .externals
            .iter()
            .filter_map(|e| e.as_ref().map(|b| b.len()))
            .sum();
        self.template_bytes
            .len()
            .saturating_add(self.old_bytes.len())
            .saturating_add(ext_bytes)
            .saturating_add(self.atoms.allocated_bytes())
    }
}

// @ref LLP 0014.001#23-realmtemplate-reset-hygiene-fixes-caught-by-panel — compile-time Send + Sync assertion on RealmTemplate
const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<RealmTemplate>();
};

struct RootRelocator {
    src_start: u32,
    src_end: u32,
    dst_start: u32,
}

impl SlotVisitor for RootRelocator {
    #[inline]
    fn visit_ptr(&mut self, slot: &mut HeapPtr32) {
        let raw = slot.raw();
        if raw >= self.src_start && raw < self.src_end {
            *slot = HeapPtr32::new(raw - self.src_start + self.dst_start);
        }
    }
}

fn verify_host_caps(
    vm: &Vm,
    root_value: Value,
    allowed_prelude_caps: &[CapSlot],
) -> Result<(), VmError> {
    if vm.prelude_cap_invoked {
        return Err(VmError::Verify(
            "cannot capture RealmTemplate after a prelude HostCap was invoked during initialization"
                .into(),
        ));
    }
    if root_value.is_host_cap()
        || vm.roots.web_slots.iter().any(|v| v.is_host_cap())
        || vm.roots.template_cache.values().any(|v| v.is_host_cap())
        || vm.roots.bound_callbacks.iter().any(|cb| match cb {
            BoundCallback::PromiseFinally { on_finally, .. } => on_finally.is_host_cap(),
            BoundCallback::BoundFn {
                target,
                this_arg,
                preset_args,
            } => {
                target.is_host_cap()
                    || this_arg.is_host_cap()
                    || preset_args.iter().any(|a| a.is_host_cap())
            }
            BoundCallback::IteratorNext { target, .. } => target.is_host_cap(),
            _ => false,
        })
        || vm.roots.obj_tmpl_slots.iter().any(|mod_slots| {
            mod_slots.iter().any(|boxed| {
                boxed
                    .iter()
                    .any(|sv| sv.unpack_inline().is_ok_and(|v| v.is_host_cap()))
            })
        })
    {
        return Err(VmError::Verify(
            "cannot capture RealmTemplate containing live HostCap values".into(),
        ));
    }
    if allowed_prelude_caps.is_empty() {
        if vm.roots.cap_table.live_count() > 0 {
            return Err(VmError::Verify(
                "cannot capture RealmTemplate containing live HostCap handles".into(),
            ));
        }
    } else {
        let mut seen = HashSet::with_capacity(allowed_prelude_caps.len());
        for &cap in allowed_prelude_caps {
            if !seen.insert(cap.slot) {
                return Err(VmError::Verify(
                    "duplicate prelude CapSlot passed to capture_realm_template_with_prelude_caps"
                        .into(),
                ));
            }
            if !vm.roots.cap_table.is_valid(cap) {
                return Err(VmError::Verify(
                    "prelude CapSlot is not live in CapTable during capture".into(),
                ));
            }
        }
        if vm.roots.cap_table.live_count() > allowed_prelude_caps.len() {
            return Err(VmError::Verify(
                "cannot capture RealmTemplate containing non-prelude live HostCap handles".into(),
            ));
        }
    }
    let mut err: Option<VmError> = None;
    let is_host_cap_sv = |sv: SmallValue| sv.unpack_inline().is_ok_and(|v| v.is_host_cap());
    vm.heap.for_each_live_cell(|_ptr, hdr, p| {
        if err.is_some() {
            return;
        }
        let mut check_sv = |sv: SmallValue| {
            if is_host_cap_sv(sv) {
                err = Some(VmError::Verify(
                    "cannot capture RealmTemplate containing live HostCap values".into(),
                ));
            }
        };
        match hdr.kind().expect("valid cell") {
            CellKind::NativeFn => {
                let nf = unsafe { &*(p as *const NativeFnCell) };
                if nf.header.extra == BuiltinId::InvokeHostCap as u32 {
                    let allowed = allowed_prelude_caps.iter().any(|cap| {
                        nf.bound_cap == cap.slot
                            && nf.header.aux() == CapTable::gen_tag(cap.generation)
                    });
                    if !allowed {
                        err = Some(VmError::Verify(
                            "cannot capture RealmTemplate containing live HostCap handles".into(),
                        ));
                    }
                }
            }
            CellKind::Object => {
                let cap = hdr.aux() as usize;
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        p.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue,
                        cap,
                    )
                };
                for &sv in slots {
                    check_sv(sv);
                }
            }
            CellKind::SmallValueArray | CellKind::DictStorage => {
                let arr = unsafe { &*(p as *const SmallValueArrayCell) };
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        p.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                        arr.len as usize,
                    )
                };
                for &sv in slots {
                    check_sv(sv);
                }
            }
            CellKind::Closure => {
                let n = hdr.aux() as usize;
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        p.add(core::mem::size_of::<ClosureCell>()) as *const SmallValue,
                        n,
                    )
                };
                for &sv in slots {
                    check_sv(sv);
                }
            }
            CellKind::UpvalCell => check_sv(unsafe { (*(p as *const UpvalCell)).value }),
            CellKind::Promise => check_sv(unsafe { (*(p as *const PromiseCell)).result }),
            CellKind::RegExp => check_sv(unsafe { (*(p as *const RegExpCell)).last_index }),
            CellKind::WeakRef => check_sv(unsafe { (*(p as *const WeakRefCell)).target }),
            _ => {}
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    Ok(())
}

impl Vm {
    /// Compact the realm via a clean major GC and capture an immutable [`RealmTemplate`] for
    /// fast zero-`mmap` in-place resets across calls.
    ///
    /// Supports both pure intrinsic realms and module-warmed realms (preserving verified
    /// `.ibc` modules, pre-populated string/template caches, and compiled `RegExp`s while
    /// restoring all mutable JS heap state cleanly on every reset).
    ///
    /// Refuses capture if the VM is poisoned, has active/paused frames, pending microtasks,
    /// live `HostRoot`s, or any live `HostCap`s.
    ///
    /// @ref LLP 0006.001#3-native-lockdown--fast-pooled-realmtemplate-reset-replacing-preludejs-shims--per-call-mmap — Vm::capture_realm_template
    pub fn capture_realm_template(&mut self) -> Result<RealmTemplate, VmError> {
        self.capture_realm_template_with_root(Value::UNDEFINED)
    }

    /// Mint a frozen realm-prelude `HostCap` placeholder before capturing a [`RealmTemplate`].
    ///
    /// Invoking this capability during template initialization throws a `TypeError` and
    /// permanently disqualifies the VM from template capture (LLP 1208 D3). On every
    /// [`Vm::reset_from_template_with_caps`], the caller binds a fresh per-turn `CapCallback`.
    pub fn mint_prelude_cap(&mut self, name: &str) -> Result<(Value, CapSlot), VmError> {
        self.mint_host_cap(
            name,
            Box::new(|vm, _slot, _args| {
                vm.prelude_cap_invoked = true;
                Err(vm.make_type_error(
                    "HostCap cannot be invoked during RealmTemplate initialization",
                ))
            }),
        )
    }

    /// Mint a frozen realm-prelude `HostCap` constructor placeholder (with frozen `.prototype`)
    /// before capturing a [`RealmTemplate`], rebound per session via [`Vm::reset_from_template_with_caps`].
    ///
    /// @ref LLP 0013.000#21-cratesibex-vm-gate-1-approval-hook-frozen-cap_denied--pooled-prelude-ctor-caps — pooled prelude constructor cap
    pub fn mint_prelude_ctor_cap(
        &mut self,
        name: &str,
        proto: Value,
    ) -> Result<(Value, CapSlot), VmError> {
        self.mint_host_ctor_cap(
            name,
            proto,
            Box::new(|vm, _slot, _args| {
                vm.prelude_cap_invoked = true;
                Err(vm.make_type_error(
                    "HostCap constructor cannot be invoked during RealmTemplate initialization",
                ))
            }),
        )
    }

    /// Mint a frozen rebindable `HostCap` placeholder whose slot can be rebound across
    /// quiescent session checkpoints without disqualifying template capture when invoked on
    /// active turns (unlike [`Vm::mint_prelude_cap`], which guards static init-only templates).
    ///
    /// @ref LLP 0014.003#22-rebindable-prelude-capslots-in-ibs0-v10-cratesibex-vmsrcsnapshot_capsrs — rebindable session caps
    pub fn mint_rebindable_cap(
        &mut self,
        name: &str,
        callback: CapCallback,
    ) -> Result<(Value, CapSlot), VmError> {
        self.mint_host_cap(name, callback)
    }

    /// Pre-warm module string cells and atom IDs for all loaded modules before template capture so
    /// handler functions never re-intern atoms or re-allocate string literals after reset.
    ///
    /// @ref LLP 0007.006#2-realmtemplate-module-string--atom-pre-warming-cratesibex-vmsrcrealm_templaters — pre-warm module string & atom caches
    fn prewarm_module_caches(&mut self) -> bool {
        let mut warmed = false;
        let num_mods = self.modules.len();
        for mid in 0..num_mods {
            let str_count = self.modules[mid].mod_str_atoms.len();
            if str_count == 0 || str_count > 4096 {
                continue;
            }
            let mod_bytes = Arc::clone(&self.modules[mid].bytes);
            let header = self.modules[mid].header;
            let view = ibex_bc::ModuleView {
                bytes: &mod_bytes,
                header,
            };
            for idx in 0..str_count {
                let Some(se) = view.string_entry(idx as u32) else {
                    continue;
                };
                if se.raw.len() > 4096 {
                    continue;
                }
                if self.roots.mod_strings[mid][idx].is_null() {
                    if self.get_mod_string_in(mid, idx as u32).is_err() {
                        return warmed;
                    }
                    warmed = true;
                }
                if self.modules[mid].mod_str_atoms[idx] == u32::MAX {
                    if !se.is_two_byte && se.raw.len() <= 128 && se.raw.is_ascii() {
                        if let Ok(s) = core::str::from_utf8(se.raw) {
                            if let Ok(atom) = self.roots.atoms.try_intern(&mut self.heap, s) {
                                self.modules[mid].mod_str_atoms[idx] = atom;
                                warmed = true;
                            } else {
                                return warmed;
                            }
                        }
                    } else if se.is_two_byte && se.raw.len() <= 256 {
                        let units: Vec<u16> = se
                            .raw
                            .as_chunks::<2>()
                            .0
                            .iter()
                            .map(|&c| u16::from_le_bytes(c))
                            .collect();
                        if let Ok(atom) = self.roots.atoms.try_intern_utf16(&mut self.heap, &units) {
                            self.modules[mid].mod_str_atoms[idx] = atom;
                            warmed = true;
                        } else {
                            return warmed;
                        }
                    }
                }
            }
            // @ref LLP 0007.007#3-final-runtime-polish — pre-warm obj_tmpls and arr_tmpls into immutable template snapshot
            let saved_active = self.active_module;
            self.active_module = mid as u32;
            let n_obj = self.modules[mid].obj_tmpls.len().min(512);
            for tid in 0..n_obj {
                if self.modules[mid].obj_tmpls[tid].ready == 0 {
                    if self.ensure_obj_template(tid as u16).is_err() {
                        self.active_module = saved_active;
                        return warmed;
                    }
                    warmed = true;
                }
            }
            let n_arr = self.modules[mid].arr_tmpls.len().min(512);
            for tid in 0..n_arr {
                if self.modules[mid].arr_tmpls[tid].ready == 0 {
                    self.ensure_arr_template(tid as u16);
                    warmed = true;
                }
            }
            self.active_module = saved_active;
        }
        warmed
    }

    /// Construct a fresh [`Vm`] shell and initialize it directly from `tmpl` (used to replace a
    /// terminally `corrupt` OOM shell cleanly, immediately unmapping dirty OOM pages).
    ///
    /// @ref LLP 0014.001#22-splitting-oom_latched-vs-terminal-corrupt--vmfrom_template — Vm::from_template
    pub fn from_template(tmpl: &RealmTemplate, cfg: crate::vm::VmConfig) -> Result<Self, VmError> {
        let mut vm = Self::new_empty(cfg)?;
        vm.reset_from_template(tmpl)?;
        Ok(vm)
    }

    /// Construct a fresh [`Vm`] shell initialized from `tmpl` with rebound prelude capabilities.
    pub fn from_template_with_caps(
        tmpl: &RealmTemplate,
        cfg: crate::vm::VmConfig,
        bindings: Vec<(CapSlot, CapCallback)>,
    ) -> Result<(Self, Value), VmError> {
        let mut vm = Self::new_empty(cfg)?;
        let root = vm.reset_from_template_with_caps(tmpl, bindings)?;
        Ok((vm, root))
    }

    /// Capture an immutable [`RealmTemplate`] alongside one extra rooted `Value` (such as a
    /// module's evaluated export namespace object) returned by [`Vm::reset_from_template_with_root`].
    pub fn capture_realm_template_with_root(
        &mut self,
        root_value: Value,
    ) -> Result<RealmTemplate, VmError> {
        self.capture_realm_template_with_prelude_caps(root_value, &[])
    }

    /// Capture an immutable [`RealmTemplate`] permitting only the declared static realm-prelude
    /// `HostCap` slots (to be rebound on every [`Vm::reset_from_template_with_caps`]).
    pub fn capture_realm_template_with_prelude_caps(
        &mut self,
        root_value: Value,
        prelude_caps: &[CapSlot],
    ) -> Result<RealmTemplate, VmError> {
        if self.heap.is_poisoned() || self.roots.atoms.oom {
            return Err(VmError::OutOfMemory);
        }
        if self.is_module_paused_or_active() || self.state.pad0 != TURN_IDLE {
            return Err(VmError::Internal(
                "cannot capture RealmTemplate while JS execution is active or paused".into(),
            ));
        }
        if self.has_pending_microtasks() {
            return Err(VmError::Internal(
                "cannot capture RealmTemplate with pending microtasks".into(),
            ));
        }
        // Drop any transient throw-site diagnostics so caught errors never pin cells into a template.
        self.clear_diagnostics();
        #[cfg(feature = "shared-memory")]
        if self.heap.shared_atomic_bytes() > 0 || self.shared_mem.is_some() {
            return Err(VmError::Verify(
                "cannot capture RealmTemplate containing live SharedArrayBuffer or shared-memory host state"
                    .into(),
            ));
        }
        if self.roots.live_host_roots > 0 {
            return Err(VmError::Internal(
                "cannot capture RealmTemplate with live HostRoots".into(),
            ));
        }
        if !self.abort_hooks.is_empty() {
            return Err(VmError::Internal(
                "cannot capture RealmTemplate with live AbortSignal host hooks".into(),
            ));
        }
        self.sync_heap_from_state();
        let saved_root = self.push_root(root_value);
        self.heap
            .end_host_arena(&mut self.roots)
            .map_err(|_| VmError::OutOfMemory)?;
        self.heap
            .collect_major(&mut self.roots)
            .map_err(|_| VmError::OutOfMemory)?;
        self.sync_state_from_heap();
        // @ref LLP 0007.006#2-realmtemplate-module-string--atom-pre-warming-cratesibex-vmsrcrealm_templaters — pre-warm module string & atom caches into immutable old_bytes
        if self.prewarm_module_caches() {
            self.sync_heap_from_state();
            self.heap
                .collect_major(&mut self.roots)
                .map_err(|_| VmError::OutOfMemory)?;
        }
        // Always place the compacted snapshot in old semi-space A so every VM with matching
        // nursery geometry (>= 32 MiB) takes the zero-relocation memcpy fast path!
        if self.heap.old_space_snapshot().1 {
            self.heap
                .collect_major(&mut self.roots)
                .map_err(|_| VmError::OutOfMemory)?;
        }
        let relocated_root = self.root_at(saved_root);
        self.pop_roots(saved_root);
        self.shapes.bump_proto_epoch();
        self.sync_state_from_heap();
        verify_host_caps(self, relocated_root, prelude_caps)?;

        let template_bytes: Arc<[u8]> = Arc::from(self.heap.template_snapshot());
        let (old_start, old_in_b, old_slice) = self.heap.old_space_snapshot();
        debug_assert!(!old_in_b);
        let old_bytes = old_slice.to_vec();
        let mut ext_bytes = 0usize;
        let mut externals: Vec<Option<Arc<[u8]>>> = Vec::with_capacity(self.heap.externals_ref().len());
        for e in self.heap.externals_ref() {
            if e.live {
                let Some(slice) = e.data.as_slice() else {
                    return Err(VmError::Verify(
                        "cannot capture RealmTemplate containing live SharedArrayBuffer".into(),
                    ));
                };
                ext_bytes += e.data.byte_len();
                externals.push(Some(Arc::from(slice)));
            } else {
                externals.push(None);
            }
        }
        let min_heap_bytes = template_bytes
            .len()
            .saturating_add(old_bytes.len())
            .saturating_add(ext_bytes)
            .saturating_add(self.roots.atoms.allocated_bytes())
            .saturating_add(self.shapes.approx_bytes)
            .saturating_add(self.symbols.tracked_bytes);

        let modules: Vec<ModuleTemplate> = self
            .modules
            .iter()
            .enumerate()
            .map(|(mid, m)| {
                let base_ptr = m.bytes.as_ptr() as usize;
                let verified_code_offsets = m
                    .funcs
                    .iter()
                    .enumerate()
                    .map(|(fi, f)| {
                        if m.verified[fi] && !f.code.is_null() {
                            Some((f.code as usize) - base_ptr)
                        } else {
                            None
                        }
                    })
                    .collect();
                let obj_tmpls_meta = m
                    .obj_tmpls
                    .iter()
                    .map(|e| {
                        (
                            e.shape_id,
                            e.inline_cap,
                            e.slot_count,
                            e.alloc_bytes,
                            e.ready,
                        )
                    })
                    .collect();
                let arr_tmpls_meta = m
                    .arr_tmpls
                    .iter()
                    .map(|e| (e.elem_count, e.cap, e.da_bytes, e.ready))
                    .collect();
                let aot_fns = m.funcs.iter().map(|f| f.aot_fn).collect();
                ModuleTemplate {
                    bytes: Arc::clone(&m.bytes),
                    header: m.header,
                    func_metas: Arc::clone(&m.func_metas),
                    consts: Arc::clone(&m.consts),
                    mod_str_atoms: m.mod_str_atoms.clone(),
                    obj_tmpls_meta,
                    arr_tmpls_meta,
                    arr_tmpl_doubles: m.arr_tmpl_doubles.clone(),
                    verified_code_offsets,
                    aot_fns,
                    entry_func: m.entry_func,
                    declared_caps: m.declared_caps.clone(),
                    mod_strings: self.roots.mod_strings[mid].clone(),
                    obj_tmpl_slots: self.roots.obj_tmpl_slots[mid].clone(),
                }
            })
            .collect();

        let id = template_content_id(
            &template_bytes,
            old_start,
            &old_bytes,
            &modules,
            root_value.raw(),
            self.roots.atoms.names.len(),
            self.shapes.mutation_epoch,
        );
        let mut captured_shapes = self.shapes.clone();
        captured_shapes.clear_rewind_tracking();
        // Record this VM as already matching `id` so even the very first in-place rollback
        // after capture hits `same_tmpl` (`can_reuse_modules` + O(Δ) shape/atom rewind).
        self.last_template_id = id;
        self.shapes.mark_rewind_base();
        Ok(RealmTemplate {
            id,
            template_bytes,
            old_start,
            old_bytes,
            externals,
            intrinsics: self.roots.intrinsics,
            wk: self.wk,
            shapes: captured_shapes,
            atoms: self.roots.atoms.clone(),
            symbols_descriptions: self.symbols.descriptions.clone(),
            symbols_global_for: self.symbols.global_for.clone(),
            symbols_registered: self.symbols.registered.clone(),
            bound_callbacks: self.roots.bound_callbacks.clone(),
            bound_preset_bytes: self.roots.bound_preset_bytes,
            promise_settled: self.roots.promise_settled.clone(),
            combinator_remaining: self.roots.combinator_remaining.clone(),
            proto_root_shapes: self.roots.proto_root_shapes.clone(),
            null_proto_root_shape: self.null_proto_root_shape,
            iter_obj_shape: self.iter_obj_shape,
            iter_result_shape: self.iter_result_shape,
            empty_str: self.roots.empty_str,
            iter_proto: self.roots.iter_proto,
            host_slots: self.roots.host_slots,
            ascii_chars: *self.roots.ascii_chars,
            web_slots: self.roots.web_slots,
            abort_signal_atom: self.roots.abort_signal_atom,
            external_natives: self.external_natives.clone(),
            regexps: self.regexps.clone(),
            modules,
            active_module: self.active_module,
            root_value: relocated_root,
            locked_down: self.locked_down,
            allow_eval: self.allow_eval,
            rng_state: self.rng_state,
            min_heap_bytes,
            prelude_caps: prelude_caps.to_vec(),
        })
    }

    /// Reset this existing `Vm` shell IN PLACE from `tmpl` without unmapping or remapping
    /// `Cage`, `reg_stack`, or `frames`.
    ///
    /// Compatible with any target VM whose `max_heap_bytes >= tmpl.min_heap_bytes()`.
    /// Refuses reset if this VM's heap was terminally poisoned on a prior OOM or if `tmpl`
    /// declares prelude `HostCap` slots (use [`Vm::reset_from_template_with_caps`] instead).
    ///
    /// @ref LLP 0006.001#3-native-lockdown--fast-pooled-realmtemplate-reset-replacing-preludejs-shims--per-call-mmap — Vm::reset_from_template
    pub fn reset_from_template(&mut self, tmpl: &RealmTemplate) -> Result<(), VmError> {
        self.reset_from_template_with_root(tmpl).map(|_| ())
    }

    /// Reset this `Vm` shell IN PLACE from `tmpl` and return the relocated root `Value`
    /// passed to [`Vm::capture_realm_template_with_root`] (`Value::UNDEFINED` for plain templates).
    pub fn reset_from_template_with_root(
        &mut self,
        tmpl: &RealmTemplate,
    ) -> Result<Value, VmError> {
        if !tmpl.prelude_caps.is_empty() {
            return Err(VmError::Verify(
                "RealmTemplate has prelude HostCap slots; use reset_from_template_with_caps".into(),
            ));
        }
        self.reset_from_template_inner(tmpl)
    }

    /// Reset this `Vm` shell IN PLACE from `tmpl` and rebind every declared prelude `CapSlot`
    /// to a fresh per-turn `CapCallback` (LLP 1208 D3).
    pub fn reset_from_template_with_caps(
        &mut self,
        tmpl: &RealmTemplate,
        bindings: Vec<(CapSlot, CapCallback)>,
    ) -> Result<Value, VmError> {
        if bindings.len() != tmpl.prelude_caps.len() {
            return Err(VmError::Verify(format!(
                "prelude HostCap binding count mismatch: expected {}, got {}",
                tmpl.prelude_caps.len(),
                bindings.len()
            )));
        }
        let max_caps = self.roots.cap_table.max_caps();
        if bindings.len() > max_caps {
            return Err(VmError::OutOfMemory);
        }
        let mut seen_slots = HashSet::with_capacity(bindings.len());
        for &(slot, _) in &bindings {
            if slot.generation == 0
                || slot.generation > 65_535
                || (slot.slot as usize) >= max_caps
                || !tmpl.prelude_caps.contains(&slot)
                || !seen_slots.insert(slot.slot)
            {
                return Err(VmError::Verify(format!(
                    "unexpected, out-of-range, or duplicate prelude CapSlot ({}, gen {})",
                    slot.slot, slot.generation
                )));
            }
        }
        let root_val = self.reset_from_template_inner(tmpl)?;
        for (slot, cb) in bindings {
            if let Err(e) = self.roots.cap_table.bind_prelude_slot(slot, cb) {
                self.roots.cap_table.clear();
                self.sync_cap_fast_state();
                return Err(e);
            }
        }
        self.sync_cap_fast_state();
        Ok(root_val)
    }

    fn reset_from_template_inner(&mut self, tmpl: &RealmTemplate) -> Result<Value, VmError> {
        if self.heap.is_corrupt() || self.heap.max_heap_bytes < tmpl.min_heap_bytes() {
            return Err(VmError::OutOfMemory);
        }
        if self.roots.active_frames > 0 || self.nested_rust_depth > 0 {
            return Err(VmError::Internal(
                "cannot reset RealmTemplate while JS frames are active".into(),
            ));
        }
        let was_oom = self.heap.is_oom_latched();
        self.heap
            .restore_template_regions(
                &tmpl.template_bytes,
                tmpl.old_start,
                &tmpl.old_bytes,
                &tmpl.externals,
            )
            .map_err(|_| VmError::OutOfMemory)?;

        let dst_old_start = self.heap.old_start_for(false);
        let same_tmpl = !was_oom && self.last_template_id == tmpl.id;
        let shapes_unchanged = same_tmpl
            && self.shapes.mutation_epoch == tmpl.shapes.mutation_epoch
            && self.shapes.proto_epoch == tmpl.shapes.proto_epoch;

        self.roots.intrinsics = tmpl.intrinsics;
        self.wk = tmpl.wk;
        let mut shapes_rewound = false;
        if shapes_unchanged {
            self.shapes.mark_rewind_base();
        } else if same_tmpl && self.shapes.can_rewind_to(&tmpl.shapes) {
            self.shapes.rewind_to(&tmpl.shapes);
            shapes_rewound = true;
        } else {
            self.shapes = tmpl.shapes.clone();
            self.shapes.mark_rewind_base();
        }
        self.shapes.charged_bytes = 0;
        if same_tmpl && self.roots.atoms.names.len() >= tmpl.atoms.names.len() {
            self.roots.atoms.rewind_to(&tmpl.atoms);
        } else {
            self.roots.atoms = tmpl.atoms.clone();
            self.roots.atoms.charged_bytes = 0;
            self.roots.atoms.oom = false;
        }
        self.roots.atoms.set_limit(self.heap.max_heap_bytes);

        if !(same_tmpl
            && self.symbols.descriptions.len() == tmpl.symbols_descriptions.len()
            && self.symbols.global_for.len() == tmpl.symbols_global_for.len())
        {
            self.symbols = SymbolTable::from_parts(
                tmpl.symbols_descriptions.clone(),
                tmpl.symbols_global_for.clone(),
                tmpl.symbols_registered.clone(),
            );
        } else {
            self.symbols.tracked_bytes = 0;
            self.symbols.charged_bytes = 0;
        }
        self.roots.bound_callbacks.clone_from(&tmpl.bound_callbacks);
        self.invalidate_bound_fn_fast();
        self.roots.bound_preset_bytes = tmpl.bound_preset_bytes;
        self.roots.promise_settled.clone_from(&tmpl.promise_settled);
        self.roots
            .combinator_remaining
            .clone_from(&tmpl.combinator_remaining);
        self.roots
            .proto_root_shapes
            .clone_from(&tmpl.proto_root_shapes);
        self.null_proto_root_shape = tmpl.null_proto_root_shape;
        self.iter_obj_shape = tmpl.iter_obj_shape;
        self.iter_result_shape = tmpl.iter_result_shape;
        self.match_props_shape = 0;
        self.fast_array_iter_epoch = 0;
        self.construct_targets.clear();
        self.join.clear();
        self.prelude_cap_invoked = false;
        self.fast_array_iter_ok = false;
        self.regexp_test_epoch = 0;
        self.regexp_test_ok = false;
        self.regexp_lit_cache_gc = u64::MAX;
        self.roots.empty_str = tmpl.empty_str;
        self.roots.iter_proto = tmpl.iter_proto;
        self.roots.host_slots = tmpl.host_slots;
        *self.roots.ascii_chars = tmpl.ascii_chars;
        self.roots.web_slots = tmpl.web_slots;
        self.roots.template_cache.clear();
        self.roots.abort_signal_atom = tmpl.abort_signal_atom;
        if !(same_tmpl && self.external_natives.len() == tmpl.external_natives.len()) {
            self.external_natives.clone_from(&tmpl.external_natives);
        }

        if !(same_tmpl && self.regexps.programs.len() == tmpl.regexps.programs.len()) {
            self.regexps = tmpl.regexps.clone();
        }

        // Restore or reuse loaded modules (preserving Arc-backed bytecode & verified code ptrs!).
        // Also reuse base modules when extra post-checkpoint snippet modules were appended.
        let can_reuse_modules = same_tmpl
            && self.modules.len() >= tmpl.modules.len()
            && self.modules[..tmpl.modules.len()]
                .iter()
                .zip(tmpl.modules.iter())
                .all(|(cur, tm)| Arc::ptr_eq(&cur.bytes, &tm.bytes));

        if can_reuse_modules {
            if self.modules.len() > tmpl.modules.len() {
                self.modules.truncate(tmpl.modules.len());
                self.roots.mod_strings.truncate(tmpl.modules.len());
                self.roots.obj_tmpl_slots.truncate(tmpl.modules.len());
            }
            let keep_ics =
                shapes_unchanged && !self.ephemeral_pic_dirty && dst_old_start == tmpl.old_start;
            let prune_ics = !keep_ics
                && (shapes_unchanged || shapes_rewound)
                && dst_old_start == tmpl.old_start;
            let base_shapes = tmpl.shapes.len() as u32;
            let tmpl_end = tmpl.template_bytes.len() as u32;
            let old_start = tmpl.old_start;
            let old_end = old_start.saturating_add(tmpl.old_bytes.len() as u32);
            for (mid, tm) in tmpl.modules.iter().enumerate() {
                let m = &mut self.modules[mid];
                // Keep any functions verified during earlier turns on the same immutable Arc<[u8]>;
                // selectively prune reclaimed-shape PICs on O(Δ) rewind so SYNTH_SHAPE_* and
                // template-shape PICs stay hot across resets!
                //
                // @ref LLP 0007.004#22-selective-pic-pruning-on-shapetablerewind_to-cratesibex-vmsrcrealm_templaters — preserve template & synth PICs
                // @ref LLP 0007.014#22-unverified-function-pic-skip-in-realmtemplatereset-realm_templaters — skip unverified functions whose PICs are guaranteed empty
                if prune_ics {
                    for (fi, slice) in m.ics_storage.iter_mut().enumerate() {
                        if !m.verified[fi] {
                            continue;
                        }
                        for pic in slice.iter_mut() {
                            for e in &mut pic.entries {
                                let sh = e.shape_id;
                                if sh != 0 {
                                    let kind = e.kind_epoch & 0xff;
                                    let reclaimed_recv = sh >= base_shapes && sh < 0xFFFF_FF00;
                                    let reclaimed_add = (kind == crate::abi::PIC_ADD_INLINE
                                        || kind == crate::abi::PIC_ADD_OVERFLOW)
                                        && e.aux_u32 >= base_shapes;
                                    let non_snapshot_holder = matches!(
                                        kind,
                                        crate::abi::PIC_PROTO_INLINE
                                            | crate::abi::PIC_PROTO_OVERFLOW
                                            | crate::abi::PIC_PROTO_GETTER
                                            | crate::abi::PIC_PROTO_SETTER
                                    ) && !((e.aux_u32 >= 8 && e.aux_u32 < tmpl_end)
                                        || (e.aux_u32 >= old_start && e.aux_u32 < old_end));
                                    if reclaimed_recv || reclaimed_add || non_snapshot_holder {
                                        *e = crate::abi::PicEntry::default();
                                    }
                                }
                            }
                        }
                    }
                } else if !keep_ics {
                    for (fi, slice) in m.ics_storage.iter_mut().enumerate() {
                        if !m.verified[fi] {
                            continue;
                        }
                        slice.fill(Pic4::default());
                    }
                }
                for (fi, &aot_fn) in tm.aot_fns.iter().enumerate() {
                    if aot_fn.is_some() {
                        m.funcs[fi].aot_fn = aot_fn;
                    }
                }
                m.mod_str_atoms.copy_from_slice(&tm.mod_str_atoms);
                self.roots.mod_strings[mid].copy_from_slice(&tm.mod_strings);
                for (oid, slots) in tm.obj_tmpl_slots.iter().enumerate() {
                    let (shape_id, inline_cap, slot_count, alloc_bytes, ready) =
                        tm.obj_tmpls_meta[oid];
                    if self.roots.obj_tmpl_slots[mid][oid].len() == slots.len() {
                        self.roots.obj_tmpl_slots[mid][oid].copy_from_slice(slots);
                    } else {
                        self.roots.obj_tmpl_slots[mid][oid] = slots.clone();
                    }
                    let slots_ptr = self.roots.obj_tmpl_slots[mid][oid].as_ptr();
                    m.obj_tmpls[oid] = ObjTmplEntry {
                        slots: slots_ptr,
                        shape_id,
                        inline_cap,
                        slot_count,
                        alloc_bytes,
                        ready,
                    };
                }
            }
        } else {
            self.modules.clear();
            self.roots.mod_strings.clear();
            self.roots.obj_tmpl_slots.clear();
            for tm in &tmpl.modules {
                let nf = tm.func_metas.len();
                let base_ptr = tm.bytes.as_ptr();
                let consts_ptr = tm.consts.as_ptr();
                let mut funcs = Vec::with_capacity(nf);
                let mut ics_storage = Vec::with_capacity(nf);
                let mut verified = Vec::with_capacity(nf);
                for i in 0..nf {
                    let meta = tm.func_metas[i];
                    let (code, is_ver) = match tm.verified_code_offsets[i] {
                        Some(off) => (unsafe { base_ptr.add(off) }, true),
                        None => (core::ptr::null(), false),
                    };
                    let (ics, ics_ptr) = if is_ver || tm.aot_fns[i].is_some() {
                        let mut b = vec![Pic4::default(); (meta.num_ics as usize).max(1)].into_boxed_slice();
                        let p = b.as_mut_ptr();
                        (b, p)
                    } else {
                        (Box::default(), core::ptr::null_mut())
                    };
                    funcs.push(FuncExecMeta {
                        code,
                        ics: ics_ptr,
                        consts: consts_ptr,
                        aot_fn: tm.aot_fns[i],
                        num_regs: meta.num_regs,
                        num_params: meta.num_params,
                        num_upvalues: meta.num_upvalues,
                        num_ics: meta.num_ics,
                        flags: meta.flags,
                        pad0: 0,
                        pad1: 0,
                    });
                    ics_storage.push(ics);
                    verified.push(is_ver);
                }
                let obj_slots = tm.obj_tmpl_slots.clone();
                let obj_tmpls: Box<[ObjTmplEntry]> = tm
                    .obj_tmpls_meta
                    .iter()
                    .enumerate()
                    .map(
                        |(oid, &(shape_id, inline_cap, slot_count, alloc_bytes, ready))| {
                            ObjTmplEntry {
                                slots: if ready != 0 {
                                    obj_slots[oid].as_ptr()
                                } else {
                                    core::ptr::null()
                                },
                                shape_id,
                                inline_cap,
                                slot_count,
                                alloc_bytes,
                                ready,
                            }
                        },
                    )
                    .collect::<Vec<_>>()
                    .into_boxed_slice();
                let arr_doubles = tm.arr_tmpl_doubles.clone();
                let arr_tmpls: Box<[ArrTmplEntry]> = tm
                    .arr_tmpls_meta
                    .iter()
                    .enumerate()
                    .map(|(aid, &(elem_count, cap, da_bytes, ready))| ArrTmplEntry {
                        doubles: if ready == 1 {
                            arr_doubles[aid].as_ptr()
                        } else {
                            core::ptr::null()
                        },
                        elem_count,
                        cap,
                        da_bytes,
                        ready,
                    })
                    .collect::<Vec<_>>()
                    .into_boxed_slice();
                self.roots.mod_strings.push(tm.mod_strings.clone());
                self.roots.obj_tmpl_slots.push(obj_slots);
                self.modules.push(LoadedModule {
                    bytes: Arc::clone(&tm.bytes),
                    header: tm.header,
                    funcs: funcs.into_boxed_slice(),
                    func_metas: Arc::clone(&tm.func_metas),
                    ics_storage,
                    consts: Arc::clone(&tm.consts),
                    mod_str_atoms: tm.mod_str_atoms.clone(),
                    obj_tmpls,
                    arr_tmpls,
                    arr_tmpl_doubles: arr_doubles,
                    verify_cache: ibex_bc::VerifyCache::new(verified.len()),
                    verified,
                    preverified: false,
                    entry_func: tm.entry_func,
                    declared_caps: tm.declared_caps.clone(),
                });
            }
        }

        let mut root_value = tmpl.root_value;
        if dst_old_start != tmpl.old_start {
            let mut reloc = RootRelocator {
                src_start: tmpl.old_start,
                src_end: tmpl.old_start + tmpl.old_bytes.len() as u32,
                dst_start: dst_old_start,
            };
            self.roots.intrinsics.visit(&mut reloc);
            for cell in &mut self.roots.atoms.cells {
                reloc.visit_ptr(cell);
            }
            reloc.visit_ptr(&mut self.roots.empty_str);
            reloc.visit_ptr(&mut self.roots.iter_proto);
            reloc.visit_ptr(&mut self.roots.host_slots);
            for cell in self.roots.ascii_chars.iter_mut() {
                reloc.visit_ptr(cell);
            }
            for (p, _) in &mut self.roots.proto_root_shapes {
                reloc.visit_ptr(p);
            }
            for cb in &mut self.roots.bound_callbacks {
                cb.visit_slots(&mut reloc);
            }
            self.invalidate_bound_fn_fast();
            for ws in &mut self.roots.web_slots {
                reloc.visit_value(ws);
            }
            for ms in &mut self.roots.mod_strings {
                for p in ms {
                    reloc.visit_ptr(p);
                }
            }
            for mod_slots in &mut self.roots.obj_tmpl_slots {
                for boxed in mod_slots {
                    for sv in boxed.iter_mut() {
                        reloc.visit_small_value(sv);
                    }
                }
            }
            reloc.visit_value(&mut root_value);
        }

        // Exhaustive compile-time-checked reset of every field in `Vm` and `VmRoots` so adding any
        // new VM state causes a compile error until reset explicitly resets or preserves it.
        //
        // @ref LLP 0015#6-phased-execution-plan — exhaustive Vm reset destructure
        {
            let Vm {
                heap: _heap_restored,
                roots,
                shapes: _shapes_restored,
                wk: _wk_restored,
                regexps: _regexps_restored,
                symbols: _symbols_restored,
                state: _state_reset_below,
                by_val_get,
                by_val_put,
                mega_get,
                mega_put,
                regexp_ctor_cache,
                for_in_cache,
                assign_cache,
                rest_cache,
                gen_proto_cache,
                priv_brand_cache,
                caches_dirty,
                has_nursery_pic_holders,
                obj_to_str_atoms,
                modules: _modules_restored,
                active_module: _active_module_reset_below,
                host_cap_handler: _host_preserved_cap,
                runtime_profile: _host_preserved_profile,
                capability_resolver: _host_preserved_resolver,
                eval_compiler: _host_preserved_eval,
                profiler: _host_preserved_profiler,
                locked_down,
                resolver_active,
                allow_eval,
                host_env: _host_preserved_env,
                #[cfg(feature = "intl")]
                intl_state,
                #[cfg(feature = "shared-memory")]
                shared_mem,
                start_instant,
                system_origin_ms,
                last_perf_now_ms,
                abort_hooks,
                rng_state,
                entropy_draws,
                deadline,
                timed_out,
                print_sink: _host_preserved_print,
                slow_get_by_id_cnt,
                slow_put_by_id_cnt,
                slow_new_obj_cnt,
                slow_call_cnt,
                slow_budget_cnt,
                slow_stats: _host_preserved_slow_stats,
                pause_pending,
                nested_overdraw_used,
                nested_overdraw_cap: _host_preserved_overdraw_cap,
                nested_rust_depth,
                overdraw_slice_active,
                overdraw_exceeded,
                restore_unlimited_after_drain,
                null_proto_root_shape: _null_proto_restored,
                iter_obj_shape: _iter_obj_restored,
                iter_result_shape: _iter_res_restored,
                match_props_shape: _match_props_reset,
                fast_array_iter_epoch: _fast_arr_epoch_reset,
                for_in_obj_proto_epoch,
                for_in_obj_proto_clean,
                obj_proto_assign_epoch,
                obj_proto_assign_clean,
                obj_proto_desc_epoch,
                obj_proto_desc_clean,
                promise_then_epoch,
                promise_then_slot,
                construct_targets: _construct_targets_cleared,
                prelude_cap_invoked: _prelude_cap_reset,
                fast_array_iter_ok: _fast_arr_ok_reset,
                regexp_test_epoch: _re_test_epoch_reset,
                regexp_test_ok: _re_test_ok_reset,
                regexp_lit_cache,
                regexp_lit_cache_gc,
                last_template_id,
                regexp_scratch,
                external_natives: _ext_natives_restored,
                join: _join_cleared,
                interrupt_handle: _host_preserved_interrupt,
                interrupted_abort,
                allow_pause_active,
                last_pause_reason,
                last_throw_frames,
                last_stop_context,
                unhandled_rejections_overflow,
                console_state,
                kernel_aux_charged_bytes,
                bound_fn_fast: _bound_fn_fast_invalidated,
                ephemeral_pic_dirty,
            } = self;

            let crate::vm::VmRoots {
                reg_stack: _reg_stack_reused,
                frames: _frames_reused,
                active_frames,
                handles,
                intrinsics: _intrinsics_restored,
                atoms: _atoms_restored,
                mod_strings: _mod_strings_restored,
                obj_tmpl_slots: _obj_tmpl_slots_restored,
                pending_exception,
                microtasks,
                c_microtasks,
                bound_callbacks: _bound_cbs_restored,
                bound_preset_bytes: _bound_preset_restored,
                promise_settled: _promise_settled_restored,
                combinator_remaining: _comb_rem_restored,
                settled_pins,
                counter_pins,
                callback_gc,
                proto_root_shapes: _proto_roots_restored,
                host_roots,
                host_root_free,
                live_host_roots,
                cap_table,
                empty_str: _empty_str_restored,
                ascii_chars: _ascii_chars_restored,
                iter_proto: _iter_proto_restored,
                host_slots: _host_slots_restored,
                web_slots: _web_slots_restored,
                abort_signal_atom: _abort_atom_restored,
                unhandled_rejections,
                last_throw_exc,
                template_cache: _template_cache_cleared,
            } = roots;

            *active_frames = 0;
            handles.clear();
            if handles.capacity() > 256 {
                handles.shrink_to(64);
            }
            *pending_exception = Value::UNDEFINED;
            microtasks.clear();
            if microtasks.capacity() > 256 {
                microtasks.shrink_to(64);
            }
            c_microtasks.fill(crate::abi::CMicrotaskJob::default());
            self.state.c_microtasks_len = 0;
            unhandled_rejections.clear();
            *unhandled_rejections_overflow = 0;
            console_state.clear();
            *interrupted_abort = false;
            *allow_pause_active = false;
            *ephemeral_pic_dirty = false;
            *last_pause_reason = None;
            last_throw_frames.clear();
            *last_throw_exc = Value::UNDEFINED;
            *last_stop_context = None;
            settled_pins.clear();
            counter_pins.clear();
            *callback_gc = crate::callbacks::MajorCallbackGc::default();
            #[cfg(feature = "shared-memory")]
            {
                *shared_mem = None;
            }
            host_roots.clear();
            host_root_free.clear();
            *live_host_roots = 0;
            cap_table.clear();

            if std::sync::Arc::strong_count(abort_hooks) != 1 || !abort_hooks.is_pristine() {
                let preserved_ext = abort_hooks.clone_host_ext();
                *abort_hooks =
                    std::sync::Arc::new(crate::host::AbortHookTable::with_host_ext(preserved_ext));
            }
            *start_instant = std::time::Instant::now();
            *system_origin_ms = None;
            *last_perf_now_ms = 0.0;
            // @ref LLP 0007.003#23-dirty-tracked-cache-clearing-on-reset — clear only touched cache tables
            let dirty = *caches_dirty;
            if dirty != 0 {
                if (dirty & 1) != 0 {
                    by_val_get.fill(ByValEntry::default());
                }
                if (dirty & 2) != 0 {
                    by_val_put.fill(ByValEntry::default());
                }
                if (dirty & 4) != 0 {
                    mega_get.fill(crate::abi::MegaGetEntry::default());
                }
                if (dirty & 8) != 0 {
                    priv_brand_cache.fill(crate::abi::PrivBrandEntry::default());
                }
                if (dirty & 16) != 0 {
                    mega_put.fill(crate::abi::MegaGetEntry::default());
                }
                if (dirty & 32) != 0 {
                    regexp_ctor_cache.fill(crate::abi::RegExpCtorEntry::default());
                }
                if (dirty & 128) != 0 {
                    for_in_cache.fill(crate::abi::ForInCacheEntry::default());
                }
                if (dirty & 256) != 0 {
                    assign_cache.fill(crate::abi::ObjectAssignEntry::default());
                }
                if (dirty & 512) != 0 { rest_cache.fill(crate::abi::ObjectRestEntry::default()); }
                if (dirty & 1024) != 0 { gen_proto_cache.fill(crate::abi::GenProtoEntry::default()); }
                *caches_dirty = 0;
            }
            has_nursery_pic_holders.set(false); self.state.nursery_epoch_refs = 0;
            *obj_to_str_atoms = [0; 8];
            *locked_down = tmpl.locked_down;
            *resolver_active = false;
            *allow_eval = tmpl.allow_eval;
            *rng_state = tmpl.rng_state;
            *entropy_draws = 0;
            *deadline = None;
            *timed_out = false;
            *slow_get_by_id_cnt = 0;
            *slow_put_by_id_cnt = 0;
            *slow_new_obj_cnt = 0;
            *slow_call_cnt = 0;
            *slow_budget_cnt = 0;
            *pause_pending = false;
            *nested_overdraw_used = 0;
            *nested_rust_depth = 0;
            *overdraw_slice_active = false;
            *overdraw_exceeded = false;
            *restore_unlimited_after_drain = false;
            *for_in_obj_proto_epoch = u32::MAX;
            *for_in_obj_proto_clean = false;
            *obj_proto_assign_epoch = u32::MAX;
            *obj_proto_assign_clean = false;
            *obj_proto_desc_epoch = u32::MAX;
            *obj_proto_desc_clean = false;
            *promise_then_epoch = u32::MAX;
            *promise_then_slot = u32::MAX;
            regexp_lit_cache.fill((0, 0, 0, 0));
            *regexp_lit_cache_gc = u64::MAX;
            match regexp_scratch.as_mut() {
                Some(s) => s.reset_for_reuse(),
                None => *regexp_scratch = Some(crate::regexp_exec::ExecScratch::default()),
            }
            *last_template_id = tmpl.id;
            *kernel_aux_charged_bytes = 0;
            #[cfg(feature = "intl")]
            {
                *intl_state = crate::intl_bridge::IntlState::default();
            }
        }

        // Charge AtomTable, ShapeTable, SymbolTable, and kernel vector footprints to Heap::aux_bytes.
        self.sync_atom_aux_bytes()
            .map_err(|_| VmError::OutOfMemory)?;
        self.sync_kernel_aux_bytes()
            .map_err(|_| VmError::OutOfMemory)?;

        self.state.dataview_shape_id = 0;
        self.state.iter_protos = [HeapPtr32::NULL; 3];
        self.state.null_proto_shape_id = 0;
        self.state.obj_len_shapes = [0; 4];
        self.state.proxy_get_shapes = [0; 4];
        self.state.proxy_set_shapes = [0; 4];
        self.state.regexp_replace_valid_epoch = 0;
        self.state.promise_clean_epoch = 0;
        self.state.set_proto_shape = 0;
        self.state.for_in_clean_epoch = 0;
        self.state.args_cache_epoch = 0;
        self.state.args_shapes = [0; 9];
        self.state.str_append_ext_id = u32::MAX;
        self.state.str_append_base = core::ptr::null_mut();
        self.state.obj_len_slots = [0; 4];
        self.state.ctor_proto_shapes = [0; 4];
        self.state.ctor_proto_slots = [0; 4];
        self.state.fast_array_valid_epoch = 0;
        self.state.to_string_tag_clean_epoch = 0;
        self.state.array_push_clean_epoch = 0;
        self.state.array_ctor_slot = u32::MAX;
        self.state.obj_to_str = [HeapPtr32::NULL; 8];
        self.state.regexp_fast = self.regexps.fast_table.as_ptr();
        self.state.num_regexp_fast = self.regexps.fast_table.len() as u32;

        self.state.fp = self.state.frames_base;
        self.state.entry_fp = self.state.frames_base;
        self.state.cur_ip = core::ptr::null();
        self.state.paused_regs = core::ptr::null_mut();
        self.state.paused_ics = core::ptr::null_mut();
        self.state.exception = Value::UNDEFINED;
        self.state.return_val = Value::UNDEFINED;
        self.state.status = DISPATCH_OK;
        self.state.pad0 = TURN_IDLE;
        self.state.pad1 = 0;
        self.state.aot_depth = 0;
        self.state.fuel_spent = 0;
        self.state.fuel_slice_granted = 0;
        self.state.fuel_budget_left = 0;
        self.state.fuel_remaining_u64 = u64::MAX;
        self.state.fuel_remaining = u32::MAX;
        if !self.modules.is_empty() {
            self.activate_module(tmpl.active_module);
        } else {
            self.active_module = 0;
            self.state.cur_module_id = 0;
            self.state.funcs = core::ptr::null_mut();
            self.state.num_funcs = 0;
            self.state.consts = core::ptr::null();
            self.state.mod_strings = core::ptr::null();
            self.state.num_mod_strings = 0;
            self.state.obj_tmpls = core::ptr::null_mut();
            self.state.num_obj_tmpls = 0;
            self.state.arr_tmpls = core::ptr::null_mut();
            self.state.num_arr_tmpls = 0;
        }
        self.sync_state_from_heap();
        Ok(root_value)
    }

    /// Clear only the dynamic caches dirtied since the last clear (`LLP 0007.003` §2.3).
    #[inline]
    pub(crate) fn clear_dirty_caches(&mut self) {
        let dirty = self.caches_dirty;
        if dirty != 0 {
            if (dirty & 1) != 0 {
                self.by_val_get.fill(ByValEntry::default());
            }
            if (dirty & 2) != 0 {
                self.by_val_put.fill(ByValEntry::default());
            }
            if (dirty & 4) != 0 {
                self.mega_get.fill(crate::abi::MegaGetEntry::default());
            }
            if (dirty & 8) != 0 {
                self.priv_brand_cache.fill(crate::abi::PrivBrandEntry::default());
            }
            if (dirty & 16) != 0 {
                self.mega_put.fill(crate::abi::MegaGetEntry::default());
            }
            if (dirty & 32) != 0 {
                self.regexp_ctor_cache.fill(crate::abi::RegExpCtorEntry::default());
            }
            if (dirty & 64) != 0 {
                self.state.proxy_get_shapes = [0; 4];
                self.state.proxy_set_shapes = [0; 4];
            }
            if (dirty & 128) != 0 {
                self.for_in_cache.fill(crate::abi::ForInCacheEntry::default());
            }
            if (dirty & 256) != 0 {
                self.assign_cache.fill(crate::abi::ObjectAssignEntry::default());
            }
            if (dirty & 512) != 0 { self.rest_cache.fill(crate::abi::ObjectRestEntry::default()); }
            if (dirty & 1024) != 0 { self.gen_proto_cache.fill(crate::abi::GenProtoEntry::default()); }
            self.caches_dirty = 0;
        }
        self.has_nursery_pic_holders.set(false); self.state.nursery_epoch_refs = 0;
    }
}
