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
pub(super) struct ModuleTemplate {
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

pub(super) struct RootRelocator {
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

pub(super) fn verify_host_caps(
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
        self.reclaim_dead_dict_shapes_after_major();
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

}

#[path = "realm_template_reset.rs"]
mod realm_template_reset;
