//! Multi-module runtime storage (`LoadedModule`), lazy function verification,
//! per-module string/template caches, and module activation for `Vm`.
//!
//! Each `ClosureCell` records its defining `module_id` so loading additional modules
//! (sequentially, after snapshot restore, or via opt-in `eval`/`Function`) never
//! overwrites or aliases existing closures' function or constant tables.

use crate::abi::{ArrTmplEntry, FuncExecMeta, ObjTmplEntry, Pic4};
use crate::object::{
    alloc_object_with_proto, alloc_typed_array, put_own_prop_unchecked, typed_array_set,
};
use crate::vm::{Vm, VmError};
use ibex_bc::{
    ExceptionHandler, FunctionMeta, IbcHeader, LiteralConst, ModuleView, VerifyCache,
    format_profile_bits, verify_function_cached, verify_module_header,
};
use ibex_heap::{CellHeader, CellKind, OutOfMemory, TypedArrayKind};
use ibex_value::{HeapPtr32, SmallValue, Value};
use std::collections::HashSet;
use std::sync::Arc;

/// Bitmask of native runtime profiles enabled on a `Vm` instance (`LLP 0006.004`).
///
/// Checked eagerly at `.ibc` load time against `CapManifest::required_profiles`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub struct RuntimeProfile(pub u32);

impl RuntimeProfile {
    /// Core ES2024 profile only (zero optional native profile flags).
    pub const CORE: Self = Self(0);

    /// Default profile derived from compile-time crate features.
    pub fn from_compiled_features() -> Self {
        #[cfg(feature = "intl")]
        {
            Self(ibex_bc::PROFILE_INTL)
        }
        #[cfg(not(feature = "intl"))]
        {
            Self::CORE
        }
    }

    #[inline]
    pub const fn new(bits: u32) -> Self {
        Self(bits)
    }

    #[inline]
    pub const fn with(self, flag: u32) -> Self {
        Self(self.0 | flag)
    }

    #[inline]
    pub const fn has(self, flags: u32) -> bool {
        (self.0 & flags) == flags
    }

    #[inline]
    pub const fn bits(self) -> u32 {
        self.0
    }
}

impl Default for RuntimeProfile {
    fn default() -> Self {
        Self::from_compiled_features()
    }
}

/// Host-supplied capability policy & binding resolver for virtual `exact:*` imports and
/// per-package lexical capability injections (`LLP 0006.005`, `LLP 0013`).
pub trait CapabilityResolver {
    /// Load-time fail-closed check run BEFORE any bytecode executes.
    fn allows(&self, package_id: &str, cap_spec: &str) -> bool;

    /// Gate 1 whole-module verification run in [`Vm::load_module_id`] BEFORE any bytecode
    /// executes, receiving the raw `.ibc` bytes and optional verified [`ibex_bc::CapManifest`].
    ///
    /// Hosts can enforce external signed `artifact_approval_digest` verification here with zero
    /// `.ibc` format changes. The default implementation checks each declared `(pkg, cap)` via
    /// [`Self::allows`].
    ///
    /// @ref LLP 0013.000#21-cratesibex-vm-gate-1-approval-hook-frozen-cap_denied--pooled-prelude-ctor-caps — Gate 1 whole-module load approval hook
    fn verify_module_load(
        &self,
        _ibc_bytes: &[u8],
        manifest: Option<&ibex_bc::CapManifest>,
    ) -> Result<(), String> {
        if let Some(m) = manifest {
            for (pkg, cap) in &m.capabilities {
                if !self.allows(pkg, cap) {
                    return Err(format!("capability {cap:?} denied for package {pkg:?}"));
                }
            }
        }
        Ok(())
    }

    /// Runtime binding minting invoked by `BuiltinId::HostCapResolve(package_id, cap_spec)`.
    fn resolve(&mut self, vm: &mut Vm, package_id: &str, cap_spec: &str) -> Result<Value, Value>;
}

type ModuleVerifyFn = Box<dyn Fn(&[u8], Option<&ibex_bc::CapManifest>) -> Result<(), String>>;

/// Closure-backed [`CapabilityResolver`] convenience adapter.
pub struct FnCapabilityResolver<A, R> {
    allow_fn: A,
    resolve_fn: R,
    verify_fn: Option<ModuleVerifyFn>,
}

impl<A, R> FnCapabilityResolver<A, R>
where
    A: Fn(&str, &str) -> bool,
    R: FnMut(&mut Vm, &str, &str) -> Result<Value, Value>,
{
    pub fn new(allow_fn: A, resolve_fn: R) -> Self {
        Self {
            allow_fn,
            resolve_fn,
            verify_fn: None,
        }
    }

    /// Attach a custom Gate 1 whole-module verifier (e.g., signed `artifact_approval_digest` check)
    /// executed by [`CapabilityResolver::verify_module_load`] before any bytecode runs.
    pub fn with_module_verifier(
        mut self,
        verify_fn: impl Fn(&[u8], Option<&ibex_bc::CapManifest>) -> Result<(), String> + 'static,
    ) -> Self {
        self.verify_fn = Some(Box::new(verify_fn));
        self
    }
}

impl<A, R> CapabilityResolver for FnCapabilityResolver<A, R>
where
    A: Fn(&str, &str) -> bool,
    R: FnMut(&mut Vm, &str, &str) -> Result<Value, Value>,
{
    fn allows(&self, package_id: &str, cap_spec: &str) -> bool {
        (self.allow_fn)(package_id, cap_spec)
    }

    fn verify_module_load(
        &self,
        ibc_bytes: &[u8],
        manifest: Option<&ibex_bc::CapManifest>,
    ) -> Result<(), String> {
        if let Some(vf) = &self.verify_fn {
            vf(ibc_bytes, manifest)?;
        }
        if let Some(m) = manifest {
            for (pkg, cap) in &m.capabilities {
                if !self.allows(pkg, cap) {
                    return Err(format!("capability {cap:?} denied for package {pkg:?}"));
                }
            }
        }
        Ok(())
    }

    fn resolve(&mut self, vm: &mut Vm, package_id: &str, cap_spec: &str) -> Result<Value, Value> {
        (self.resolve_fn)(vm, package_id, cap_spec)
    }
}

/// Loaded `.ibc` module with lazy per-function verification state and mutable PICs.
pub struct LoadedModule {
    pub bytes: Arc<[u8]>,
    pub header: IbcHeader,
    pub funcs: Box<[FuncExecMeta]>,
    pub func_metas: Arc<[FunctionMeta]>,
    pub ics_storage: Vec<Box<[Pic4]>>,
    pub consts: Arc<[f64]>,
    pub mod_str_atoms: Vec<u32>,
    pub obj_tmpls: Box<[ObjTmplEntry]>,
    pub arr_tmpls: Box<[ArrTmplEntry]>,
    pub arr_tmpl_doubles: Vec<Arc<[f64]>>,
    pub verified: Vec<bool>,
    pub verify_cache: VerifyCache,
    /// True only when an AOT standalone binary has passed compile-time whole-module
    /// `verify_function_cached` + startup `fnv1a64` content-hash authentication.
    pub preverified: bool,
    pub entry_func: u32,
    /// `(package_id, cap_spec)` pairs declared in this module's verified `.ibc` `CapManifest`.
    /// Checked by `BuiltinId::HostCapResolve` (`405`) so crafted bytecode cannot resolve undeclared caps.
    ///
    /// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — manifest-bound HostCapResolve
    pub declared_caps: HashSet<(String, String)>,
}

impl LoadedModule {
    /// O(1) view over an already header-verified module (avoids O(N) re-verification on every lookup).
    #[inline]
    pub fn view(&self) -> ModuleView<'_> {
        ModuleView {
            bytes: &self.bytes,
            header: self.header,
        }
    }
}

impl Vm {
    #[inline]
    pub fn current_module(&self) -> Option<&LoadedModule> {
        self.modules.get(self.active_module as usize)
    }

    #[inline]
    pub fn current_module_mut(&mut self) -> Option<&mut LoadedModule> {
        self.modules.get_mut(self.active_module as usize)
    }

    /// Bind `VmState` execution pointers to module `mod_id`.
    pub fn activate_module(&mut self, mod_id: u32) {
        self.active_module = mod_id;
        self.state.cur_module_id = mod_id;
        let idx = mod_id as usize;
        if let Some(m) = self.modules.get_mut(idx) {
            self.state.funcs = m.funcs.as_mut_ptr();
            self.state.num_funcs = m.funcs.len() as u32;
            self.state.obj_tmpls = m.obj_tmpls.as_mut_ptr();
            self.state.num_obj_tmpls = m.obj_tmpls.len() as u32;
            self.state.arr_tmpls = m.arr_tmpls.as_mut_ptr();
            self.state.num_arr_tmpls = m.arr_tmpls.len() as u32;
            self.state.consts = m.consts.as_ptr();
            if let Some(ms) = self.roots.mod_strings.get(idx) {
                self.state.mod_strings = ms.as_ptr();
                self.state.num_mod_strings = ms.len() as u32;
            } else {
                self.state.mod_strings = core::ptr::null();
                self.state.num_mod_strings = 0;
            }
        } else {
            self.state.funcs = core::ptr::null_mut();
            self.state.num_funcs = 0;
            self.state.obj_tmpls = core::ptr::null_mut();
            self.state.num_obj_tmpls = 0;
            self.state.arr_tmpls = core::ptr::null_mut();
            self.state.num_arr_tmpls = 0;
            self.state.consts = core::ptr::null();
            self.state.mod_strings = core::ptr::null();
            self.state.num_mod_strings = 0;
        }
    }

    /// Configure the native runtime profile enforced when loading `.ibc` modules.
    ///
    /// @ref LLP 0006.004#6-ota-safe-only-pay-for-what-you-use-versioned-native-profiles--ibc-requires — native runtime profile check
    pub fn set_runtime_profile(&mut self, profile: RuntimeProfile) {
        self.runtime_profile = profile;
    }

    /// Return the currently configured native runtime profile for this `Vm`.
    pub fn runtime_profile(&self) -> RuntimeProfile {
        self.runtime_profile
    }

    /// Install a per-package capability resolver checked at `.ibc` load time and invoked by
    /// `BuiltinId::HostCapResolve` (`405`).
    ///
    /// @ref LLP 0006.005#3-unforgeable-attenuated-revocable-hostcap--generational-captable — per-package capability resolver
    pub fn set_cap_resolver(&mut self, resolver: Box<dyn CapabilityResolver>) {
        self.capability_resolver = Some(resolver);
    }

    /// Remove any installed capability resolver from this `Vm`.
    pub fn clear_cap_resolver(&mut self) {
        self.capability_resolver = None;
    }

    /// Stage 1 load: O(1) header verification + append to module table, preserving all
    /// previously loaded modules and their live closures.
    pub fn load_module(&mut self, ibc_bytes: Vec<u8>) -> Result<(), VmError> {
        self.load_module_id(ibc_bytes).map(|_| ())
    }

    /// Append a new `.ibc` module, activate it, and return its stable `module_id`.
    pub fn load_module_id(&mut self, ibc_bytes: Vec<u8>) -> Result<u32, VmError> {
        if self.heap.is_poisoned() {
            return Err(VmError::OutOfMemory);
        }
        if self.resolver_active {
            return Err(VmError::Verify(
                "cannot load module re-entrantly during CapabilityResolver::resolve".into(),
            ));
        }
        let bytes: Arc<[u8]> = Arc::from(ibc_bytes.into_boxed_slice());
        let view = verify_module_header(&bytes).map_err(|e| VmError::Verify(e.to_string()))?;
        let manifest = view.cap_manifest();
        let mut declared_caps = HashSet::new();
        if let Some(m) = manifest.as_ref() {
            let profile = self.runtime_profile();
            let missing = m.required_profiles & !profile.bits();
            if missing != 0 {
                return Err(VmError::Verify(format!(
                    "module requires missing runtime profile(s) [{}] (VM profile: [{}])",
                    format_profile_bits(missing),
                    format_profile_bits(profile.bits()),
                )));
            }
            for (pkg, cap) in &m.capabilities {
                declared_caps.insert((pkg.clone(), cap.clone()));
            }
        }
        if let Some(resolver) = self.capability_resolver.as_deref() {
            resolver
                .verify_module_load(&bytes, manifest.as_ref())
                .map_err(VmError::Verify)?;
        } else if let Some(m) = manifest.as_ref()
            && !m.capabilities.is_empty()
        {
            let (pkg, cap) = &m.capabilities[0];
            return Err(VmError::Verify(format!(
                "module requires capability {cap:?} for package {pkg:?} but no capability resolver is installed"
            )));
        }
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
        let consts: Arc<[f64]> = Arc::from(consts.into_boxed_slice());
        let consts_ptr = consts.as_ptr();

        let mut func_metas = Vec::with_capacity(nf);
        let mut funcs = Vec::with_capacity(nf);
        let mut ics_storage = Vec::with_capacity(nf);
        let mut distinct_pkgs: HashSet<String> = declared_caps.iter().map(|(p, _)| p.clone()).collect();
        for i in 0..nf {
            let meta = view
                .function_meta(i as u32)
                .ok_or_else(|| VmError::Verify(format!("missing meta for fn#{i}")))?;
            if meta.package_str != u32::MAX
                && let Some(p) = view.string_to_rust(meta.package_str)
            {
                distinct_pkgs.insert(p);
            }
            funcs.push(FuncExecMeta {
                code: core::ptr::null(),
                ics: core::ptr::null_mut(),
                consts: consts_ptr,
                aot_fn: None,
                num_regs: meta.num_regs,
                num_params: meta.num_params,
                num_upvalues: meta.num_upvalues,
                num_ics: meta.num_ics,
                flags: meta.flags,
                pad0: 0,
                pad1: 0,
            });
            func_metas.push(meta);
            ics_storage.push(Box::default());
        }
        // Multi-package capability bundles MUST run on a frozen `globalThis` so ungranted packages
        // cannot communicate via ambient `globalThis` properties or shadow globals seen by granted packages.
        if distinct_pkgs.len() > 1 && !declared_caps.is_empty() {
            let g = self.roots.intrinsics.global_obj;
            let g_frozen = !g.is_null() && unsafe {
                let hdr = *(self.heap.ptr_to_raw(g) as *const CellHeader);
                hdr.is_frozen_cell() || self.shapes.is_frozen(hdr.extra)
            };
            if !g_frozen {
                return Err(VmError::Verify(
                    "multi-package bundle requires frozen globalThis (call lockdown_intrinsics_with_options(true))"
                        .into(),
                ));
            }
        }
        let funcs = funcs.into_boxed_slice();
        let func_metas: Arc<[FunctionMeta]> = Arc::from(func_metas.into_boxed_slice());
        let obj_tmpls = vec![ObjTmplEntry::default(); no].into_boxed_slice();
        let arr_tmpls = vec![ArrTmplEntry::default(); na].into_boxed_slice();

        let mod_id = self.modules.len() as u32;
        self.roots.mod_strings.push(vec![HeapPtr32::NULL; ns]);
        self.roots
            .obj_tmpl_slots
            .push(vec![Vec::new().into_boxed_slice(); no]);
        let empty_doubles: Arc<[f64]> = Arc::from([]);
        let header = view.header;
        self.modules.push(LoadedModule {
            bytes,
            header,
            funcs,
            func_metas,
            ics_storage,
            consts,
            mod_str_atoms: vec![u32::MAX; ns],
            obj_tmpls,
            arr_tmpls,
            arr_tmpl_doubles: vec![empty_doubles; na],
            verified: vec![false; nf],
            verify_cache: VerifyCache::new(nf),
            preverified: false,
            entry_func,
            declared_caps,
        });
        self.activate_module(mod_id);
        Ok(mod_id)
    }

    /// Eagerly verify all functions across every currently loaded module (useful before
    /// capturing a module-warmed `RealmTemplate` so subsequent resets skip verification).
    pub fn verify_all_modules(&mut self) -> Result<(), VmError> {
        let num_mods = self.modules.len();
        for mid in 0..num_mods {
            let nf = self.modules[mid].funcs.len();
            for fn_id in 0..nf {
                self.ensure_verified_in(mid as u32, fn_id as u32)?;
            }
        }
        Ok(())
    }

    /// Stage 2 lazy verification on first invocation of `fn_id` in the active module.
    pub fn ensure_verified(&mut self, fn_id: u32) -> Result<*const u8, VmError> {
        self.ensure_verified_in(self.active_module, fn_id)
    }

    /// Stage 2 lazy verification on first invocation of `(mod_id, fn_id)`.
    pub fn ensure_verified_in(&mut self, mod_id: u32, fn_id: u32) -> Result<*const u8, VmError> {
        let m = self
            .modules
            .get_mut(mod_id as usize)
            .ok_or_else(|| VmError::Internal(format!("module #{mod_id} not loaded")))?;
        let idx = fn_id as usize;
        if idx >= m.funcs.len() {
            return Err(VmError::Verify(format!("fn_id {fn_id} out of bounds")));
        }
        if m.verified[idx] {
            return Ok(m.funcs[idx].code);
        }
        let view = ModuleView {
            bytes: &m.bytes,
            header: m.header,
        };
        if !m.preverified {
            verify_function_cached(&view, fn_id, &mut m.verify_cache)
                .map_err(|e| VmError::Verify(e.to_string()))?;
        }
        let code = view
            .function_code(&m.func_metas[idx])
            .ok_or_else(|| VmError::Verify("code out of bounds".into()))?;
        let ptr = code.as_ptr();
        if m.ics_storage[idx].is_empty() {
            let mut ics = vec![Pic4::default(); (m.func_metas[idx].num_ics as usize).max(1)].into_boxed_slice();
            m.funcs[idx].ics = ics.as_mut_ptr();
            m.ics_storage[idx] = ics;
        }
        m.funcs[idx].code = ptr;
        m.verified[idx] = true;
        Ok(ptr)
    }

    /// Populate `fm->code` and `fm->ics` for a compile-time-verified, hash-authenticated AOT function
    /// without re-running full CFG bytecode verification at standalone binary startup.
    pub(crate) fn bind_preverified_aot_func(
        &mut self,
        fn_id: u32,
        aot_fn: crate::abi::IbexAotFn,
    ) -> Result<(), String> {
        let m = self
            .current_module_mut()
            .ok_or_else(|| "no active module".to_owned())?;
        let idx = fn_id as usize;
        if idx >= m.funcs.len() {
            return Err(format!("fn_id {fn_id} out of bounds"));
        }
        let view = ModuleView {
            bytes: &m.bytes,
            header: m.header,
        };
        let code = view
            .function_code(&m.func_metas[idx])
            .ok_or_else(|| format!("fn#{fn_id} code out of bounds"))?;
        if m.ics_storage[idx].is_empty() {
            let mut ics = vec![Pic4::default(); (m.func_metas[idx].num_ics as usize).max(1)].into_boxed_slice();
            m.funcs[idx].ics = ics.as_mut_ptr();
            m.ics_storage[idx] = ics;
        }
        m.funcs[idx].code = code.as_ptr();
        m.funcs[idx].aot_fn = Some(aot_fn);
        m.verified[idx] = true;
        Ok(())
    }

    /// Lazily resolve a module string ID in the active module into a realm `AtomId`.
    /// Returns `None` on `AtomTable` OOM without caching live atom `0` (`"length"`).
    pub fn resolve_mod_atom(&mut self, mod_str_id: u32) -> Option<u32> {
        let mid = self.active_module as usize;
        let idx = mod_str_id as usize;
        if self.modules[mid].mod_str_atoms[idx] != u32::MAX {
            return Some(self.modules[mid].mod_str_atoms[idx]);
        }
        let (bytes, start, end, is_two_byte) = {
            let m = &self.modules[mid];
            let view = m.view();
            let se = view.string_entry(mod_str_id).expect("verified str id");
            let off = se.raw.as_ptr() as usize - m.bytes.as_ptr() as usize;
            (Arc::clone(&m.bytes), off, off + se.raw.len(), se.is_two_byte)
        };
        let raw_slice = &bytes[start..end];
        let atom = if !is_two_byte {
            let s = core::str::from_utf8(raw_slice).unwrap_or("");
            self.roots.atoms.try_intern(&mut self.heap, s).ok()?
        } else {
            let units: Vec<u16> = raw_slice
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&c| u16::from_le_bytes(c))
                .collect();
            self.roots.atoms.try_intern_utf16(&mut self.heap, &units).ok()?
        };
        self.modules[mid].mod_str_atoms[idx] = atom;
        Some(atom)
    }

    /// Lazily materialize a module string ID in the active module into a heap string `HeapPtr32`.
    pub fn get_mod_string(&mut self, mod_str_id: u32) -> Result<HeapPtr32, OutOfMemory> {
        self.get_mod_string_in(self.active_module as usize, mod_str_id)
    }

    /// Lazily materialize a module string ID in `mod_id` into a heap string `HeapPtr32`.
    pub fn get_mod_string_in(&mut self, mid: usize, mod_str_id: u32) -> Result<HeapPtr32, OutOfMemory> {
        let idx = mod_str_id as usize;
        if !self.roots.mod_strings[mid][idx].is_null() {
            return Ok(self.roots.mod_strings[mid][idx]);
        }
        let (bytes, start, end, is_two_byte) = {
            let m = &self.modules[mid];
            let view = m.view();
            let se = view.string_entry(mod_str_id).expect("verified str id");
            let off = se.raw.as_ptr() as usize - m.bytes.as_ptr() as usize;
            (Arc::clone(&m.bytes), off, off + se.raw.len(), se.is_two_byte)
        };
        let raw_slice = &bytes[start..end];
        let ptr = if !is_two_byte {
            let matched_typeof = match raw_slice {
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
                self.alloc_ascii(raw_slice)?
            }
        } else {
            let units: Vec<u16> = raw_slice
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&c| u16::from_le_bytes(c))
                .collect();
            self.alloc_utf16(&units)?
        };
        self.roots.mod_strings[mid][idx] = ptr;
        Ok(ptr)
    }

    /// Lazily materialize an object literal template for inline `NewObjectWithBuffer`.
    pub fn ensure_obj_template(&mut self, tmpl_id: u16) -> Result<(), OutOfMemory> {
        let mid = self.active_module as usize;
        let idx = tmpl_id as usize;
        if self.modules[mid].obj_tmpls[idx].ready != 0 {
            return Ok(());
        }
        let entries = {
            let m = &self.modules[mid];
            m.view().obj_template(tmpl_id).expect("verified obj tmpl")
        };
        let mut shape_id = self.shapes.root_shape_id();
        let slot_count = entries.len() as u16;
        let inline_cap = slot_count.max(4);
        let alloc_bytes = ibex_heap::object_size(inline_cap) as u32;
        let saved = self.roots.handles.len();
        for (str_id, lit) in entries {
            let Some(atom) = self.resolve_mod_atom(str_id) else {
                self.pop_roots(saved);
                return Err(OutOfMemory);
            };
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
        let boxed = vec![SmallValue::EMPTY; inline_cap as usize].into_boxed_slice();
        let slots_ptr = boxed.as_ptr();
        self.roots.obj_tmpl_slots[mid][idx] = boxed;
        for i in 0..(slot_count as usize) {
            let val = self.root_at(saved + i);
            let sv = self.pack_small_value(val)?;
            self.roots.obj_tmpl_slots[mid][idx][i] = sv;
        }
        self.pop_roots(saved);
        self.modules[mid].obj_tmpls[idx] = ObjTmplEntry {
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
        let mid = self.active_module as usize;
        let idx = tmpl_id as usize;
        if self.modules[mid].arr_tmpls[idx].ready != 0 {
            return;
        }
        let entries = {
            let m = &self.modules[mid];
            m.view().arr_template(tmpl_id).expect("verified arr tmpl")
        };
        let m = &mut self.modules[mid];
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
            let boxed: Arc<[f64]> = Arc::from(doubles.into_boxed_slice());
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

    pub fn lookup_exception_handler(&self, fn_id: u32, pc: u32) -> Option<ExceptionHandler> {
        self.lookup_exception_handler_in(self.active_module, fn_id, pc)
    }

    pub fn lookup_exception_handler_in(
        &self,
        mod_id: u32,
        fn_id: u32,
        pc: u32,
    ) -> Option<ExceptionHandler> {
        let m = self.modules.get(mod_id as usize)?;
        let view = m.view();
        view.function_handlers(fn_id)?
            .into_iter()
            .find(|h| pc >= h.try_start && pc < h.try_end)
    }
}

// =============================================================================
// Internal OCap `#private`, `HostCapResolve`, and Binary Asset Builtins (400..=406)
// =============================================================================

fn read_brand_atom(vm: &Vm, brand: Value) -> Option<(HeapPtr32, u32)> {
    let p = brand.as_ptr().filter(|_| brand.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) {
        return None;
    }
    let atom = crate::object::read_own_slot(vm, p, 0).as_f64()? as u32;
    if !vm.roots.atoms.is_private_atom(atom) {
        return None;
    }
    // Verify slot 0's shape property key IS `atom` itself — impossible for JS or crafted bytecode
    // to forge because private atoms are never returned by public atom interning.
    let desc = vm.shapes.lookup(hdr.extra, atom)?;
    (desc.slot == 0).then_some((p, atom))
}

fn brand_target_use_inline_slot(vm: &Vm, target: Value) -> Option<HeapPtr32> {
    let ptr = target.as_ptr().filter(|_| target.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() == Some(CellKind::Object)
        && !hdr.is_frozen_cell()
        && !vm.shapes.is_frozen(hdr.extra)
        && !vm.shapes.is_non_extensible(hdr.extra)
    {
        Some(ptr)
    } else {
        None
    }
}

fn read_brand_record(vm: &Vm, brand_ptr: HeapPtr32, atom: u32, target: Value) -> Option<Value> {
    if let Some(ptr) = target.as_ptr().filter(|_| target.is_object()) {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
        if hdr.kind() == Some(CellKind::Object)
            && let Some(desc) = vm.shapes.lookup(hdr.extra, atom)
        {
            return Some(crate::object::read_own_slot(vm, ptr, desc.slot));
        }
    }
    let wm = crate::object::read_own_slot(vm, brand_ptr, 1);
    let wm_ptr = wm.as_ptr().filter(|_| wm.is_object())?;
    vm.subsystems
        .collections
        .and_then(|h| (h.map_get)(vm, wm_ptr, target))
}

/// Builtin 400 (`PrivateBrandNew`): allocate an O(1) unforgeable private-atom brand object
/// (slot 0 = private atom ID, slot 1 = lazy `WeakMap` fallback for non-`ObjectCell`/frozen targets).
///
/// @ref LLP 0006.005#phase-0-prerequisites-two-live-lockdown-gaps-in-ibex3-fix-first — internal #private brand allocation
/// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — O(1) unforgeable private brand slots
pub(crate) fn builtin_private_brand_new(vm: &mut Vm) -> Result<Value, Value> {
    let Some(atom) = vm.roots.atoms.try_alloc_private_atom() else {
        vm.state.status = crate::abi::DISPATCH_OOM;
        return Err(Value::UNDEFINED);
    };
    let Some(a1) = vm.roots.atoms.try_alloc_private_atom() else {
        vm.state.status = crate::abi::DISPATCH_OOM;
        return Err(Value::UNDEFINED);
    };
    if vm.sync_atom_aux_bytes().is_err() {
        vm.state.status = crate::abi::DISPATCH_OOM;
        return Err(Value::UNDEFINED);
    }
    let obj = alloc_object_with_proto(vm, HeapPtr32::NULL, 2)
        .map_err(|_| vm.make_range_error("out of memory"))?;
    let mut scope = vm.root_scope();
    let h_obj = scope.root(Value::from_object(obj));
    let p = scope.get_ptr(h_obj);
    put_own_prop_unchecked(scope.vm(), p, atom, Value::from_f64(atom as f64))
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let p = scope.get_ptr(h_obj);
    put_own_prop_unchecked(scope.vm(), p, a1, Value::NULL)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    Ok(scope.get(h_obj))
}

/// Builtin 401 (`PrivateBrandInit(brand, target)`): attach a null-prototype private record to
/// `target`, throwing a genuine internal `TypeError` on non-object or duplicate initialization.
pub(crate) fn builtin_private_brand_init(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let brand = args.first().copied().unwrap_or(Value::UNDEFINED);
    let target = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let Some((brand_ptr, atom)) = read_brand_atom(vm, brand) else {
        return Err(vm.make_type_error("Invalid private brand storage"));
    };
    if !target.is_object() {
        return Err(vm.make_type_error("Cannot initialize private fields on a non-object"));
    }
    if read_brand_record(vm, brand_ptr, atom, target).is_some() {
        return Err(vm.make_type_error("Cannot initialize private fields twice on the same object"));
    }
    let mut scope = vm.root_scope();
    let h_brand = scope.root(brand);
    let h_target = scope.root(target);
    let rec = alloc_object_with_proto(scope.vm(), HeapPtr32::NULL, 4)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_rec = scope.root(Value::from_object(rec));
    let t_live = scope.get(h_target);
    let r_live = scope.get(h_rec);
    if let Some(t_ptr) = brand_target_use_inline_slot(scope.vm(), t_live) {
        put_own_prop_unchecked(scope.vm(), t_ptr, atom, r_live)
            .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    } else {
        let Some(ch) = scope.vm().subsystems.collections else {
            return Err(scope.vm().make_type_error("Collections subsystem not linked"));
        };
        let b_ptr = scope.get_ptr(h_brand);
        let mut wm = crate::object::read_own_slot(scope.vm(), b_ptr, 1);
        if !wm.is_object() {
            wm = (ch.alloc_weakmap)(scope.vm())?;
            let h_wm = scope.root(wm);
            let b_ptr2 = scope.get_ptr(h_brand);
            let wm_live = scope.get(h_wm);
            crate::object::write_own_slot(scope.vm(), b_ptr2, 1, wm_live)
                .map_err(|_| scope.vm().make_range_error("out of memory"))?;
            wm = scope.get(h_wm);
        }
        let wm_ptr = wm.as_ptr().unwrap();
        let t_live = scope.get(h_target);
        let r_live = scope.get(h_rec);
        (ch.map_set)(scope.vm(), wm_ptr, t_live, r_live, true)
            .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    }
    Ok(scope.get(h_rec))
}

/// Builtin 402 (`PrivateBrandGet(brand, target)`): fetch `target`'s private record or throw a
/// genuine internal `TypeError`.
pub(crate) fn builtin_private_brand_get(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let brand = args.first().copied().unwrap_or(Value::UNDEFINED);
    let target = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let Some((brand_ptr, atom)) = read_brand_atom(vm, brand) else {
        return Err(vm.make_type_error("Invalid private brand storage"));
    };
    if !target.is_object() {
        return Err(vm.make_type_error(
            "Cannot read private member from an object whose class did not declare it",
        ));
    }
    if let Some(val) = read_brand_record(vm, brand_ptr, atom, target) {
        if let Some(t_ptr) = target.as_ptr() {
            let b_hdr = unsafe { *(vm.heap.ptr_to_raw(brand_ptr) as *const CellHeader) };
            let t_hdr = unsafe { *(vm.heap.ptr_to_raw(t_ptr) as *const CellHeader) };
            if t_hdr.kind() == Some(CellKind::Object)
                && let Some(desc) = vm.shapes.lookup(t_hdr.extra, atom)
                && desc.slot < t_hdr.aux() as u32
            {
                let bs = b_hdr.extra;
                let ts = t_hdr.extra;
                let h = ((bs.wrapping_mul(2654435761)) ^ (ts.wrapping_mul(40503))) & 63;
                vm.caches_dirty |= 8;
                vm.caches.priv_brand_cache[h as usize] = crate::abi::PrivBrandEntry {
                    brand_shape: bs,
                    target_shape: ts,
                    slot: desc.slot,
                    pad: 0,
                };
            }
        }
        Ok(val)
    } else {
        Err(vm.make_type_error(
            "Cannot read private member from an object whose class did not declare it",
        ))
    }
}

/// Builtin 403 (`PrivateBrandHas(brand, target)`): check `#field in target` without touching
/// `globalThis.WeakMap` or `globalThis.TypeError`.
pub(crate) fn builtin_private_brand_has(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let brand = args.first().copied().unwrap_or(Value::UNDEFINED);
    let target = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let Some((brand_ptr, atom)) = read_brand_atom(vm, brand) else {
        return Err(vm.make_type_error("Invalid private brand storage"));
    };
    if !target.is_object() {
        return Err(vm.make_type_error("Right-hand side of 'in' is not an object"));
    }
    Ok(Value::from_bool(
        read_brand_record(vm, brand_ptr, atom, target).is_some(),
    ))
}

fn call_super_impl(
    vm: &mut Vm,
    base: Value,
    this_val: Value,
    call_args: &[Value],
) -> Result<Value, Value> {
    if !crate::es2024_ops::is_constructor(vm, base) {
        return Err(vm.make_type_error("Super constructor is not a constructor"));
    }
    let is_native_base = base.as_ptr().filter(|_| base.is_object()).is_some_and(|p| {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const ibex_heap::CellHeader) };
        hdr.kind() == Some(ibex_heap::CellKind::NativeFn)
    });
    if is_native_base {
        let extra = unsafe {
            (*(vm.heap.ptr_to_raw(base.as_ptr().unwrap()) as *const ibex_heap::CellHeader)).extra
        };
        let bid = crate::builtin_ids::BuiltinId::from_u32(extra);
        if matches!(
            bid,
            crate::builtin_ids::BuiltinId::BigIntCtor | crate::builtin_ids::BuiltinId::SymbolCtor
        ) {
            return Err(vm.make_type_error("Super constructor cannot be invoked with 'new'"));
        }
    }
    let r_this = vm.push_root(this_val);
    let caller_nt = {
        let nt = crate::es2024_ops::resolve_new_target(vm);
        (!nt.is_undefined()).then_some(nt)
    };
    let pushed_nt = if let Some(nt) = caller_nt {
        let r_nt = vm.push_root(nt);
        let expected_fp = unsafe { vm.state.fp.add(1) as usize };
        vm.construct_targets.push((expected_fp, r_nt));
        true
    } else {
        false
    };
    let ret = vm.construct_closure(base, this_val, call_args);
    if pushed_nt {
        vm.construct_targets.pop();
    }
    let ret = ret.inspect_err(|_| {
        vm.pop_roots(r_this);
    })?;
    let this_live = vm.root_at(r_this);
    vm.pop_roots(r_this);
    // When subclassing a built-in (`class Sub extends Array/Error/Map/Set/RegExp/Date/TypedArray`),
    // apply `newTarget.prototype` (carried on pre-allocated `this_val`) to the returned exotic object.
    if is_native_base && ret.is_object() && this_live.is_object() && ret != this_live {
        let sub_proto = crate::object::prototype_of(vm, this_live);
        if !sub_proto.is_null() {
            let r_ret = vm.push_root(ret);
            let _ = crate::object::set_prototype_of(vm, r_ret_ptr(vm, r_ret), sub_proto);
            let out = vm.root_at(r_ret);
            vm.pop_roots(r_ret);
            return Ok(out);
        }
    }
    Ok(ret)
}

#[inline]
fn r_ret_ptr(vm: &Vm, handle: usize) -> ibex_value::HeapPtr32 {
    vm.root_at(handle).as_ptr().unwrap()
}

/// Builtin 412 (`CallSuper(base, this_val, ...args)`): invoke base class constructor preserving `this_val`.
///
/// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — this-preserving super()
pub(crate) fn builtin_call_super(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let base = args.first().copied().unwrap_or(Value::UNDEFINED);
    let this_val = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    // Sentinel `CallSuper(obj, undefined)` returns `Object.getPrototypeOf(obj)` without touching `globalThis.Object`.
    if args.len() == 2 && this_val.is_undefined() {
        let p = crate::es2024_ops::prototype_of(vm, base);
        return Ok(if p.is_null() {
            Value::NULL
        } else {
            Value::from_object(p)
        });
    }
    // Sentinel `CallSuper(base, null)` validates ES2024 §15.7.14 class heritage and returns `protoParent`.
    if args.len() == 2 && this_val.is_null() {
        if base.is_null() {
            return Ok(Value::NULL);
        }
        if !crate::es2024_ops::is_constructor(vm, base) {
            return Err(vm.make_type_error("Class extends value is not a constructor or null"));
        }
        let p = crate::object::get_prop_result(vm, base, vm.wk.prototype, None)?;
        if !p.is_object() && !p.is_null() {
            return Err(
                vm.make_type_error("Class extends value does not have valid prototype property"),
            );
        }
        return Ok(p);
    }
    let call_args = if args.len() > 2 { &args[2..] } else { &[] };
    call_super_impl(vm, base, this_val, call_args)
}

/// Builtin 413 (`CallSuperSpread(base, this_val, args_arr)`): invoke base class constructor with array args.
pub(crate) fn builtin_call_super_spread(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let base = args.first().copied().unwrap_or(Value::UNDEFINED);
    let this_val = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let arr = args.get(2).copied().unwrap_or(Value::UNDEFINED);
    let mut scope = vm.root_scope();
    let h_base = scope.root(base);
    let h_this = scope.root(this_val);
    let h_arr = scope.root(arr);
    let mut elems = Vec::new();
    if let Some(arr_ptr) = scope.get(h_arr).as_ptr().filter(|_| scope.get(h_arr).is_object()) {
        let hdr = unsafe { *(scope.vm_ref().heap.ptr_to_raw(arr_ptr) as *const CellHeader) };
        if hdr.kind() != Some(CellKind::Array) {
            return Err(scope.vm().make_type_error("CallSuperSpread requires an Array"));
        }
        let len = crate::array::array_len(scope.vm_ref(), arr_ptr);
        elems.reserve(len.min(256));
        for i in 0..len {
            let a = scope.get_ptr(h_arr);
            elems.push(crate::array::array_get(scope.vm_ref(), a, i));
        }
    }
    let b = scope.get(h_base);
    let t = scope.get(h_this);
    call_super_impl(scope.vm(), b, t, &elems)
}

/// Builtin 414 (`CallArgc()`): return the true argument count passed to the current JS call frame.
pub(crate) fn builtin_call_argc(vm: &Vm) -> Result<Value, Value> {
    let argc = if !vm.state.fp.is_null() && vm.state.fp >= vm.state.frames_base {
        unsafe { (*vm.state.fp).argc }
    } else {
        0
    };
    Ok(Value::from_f64(argc as f64))
}

/// Builtin 415 (`CallSuperForward(base, this_val)`): forward exact `argc` registers from an
/// implicit derived class constructor to `base`, preserving `this_val` and exact argument count.
pub(crate) fn builtin_call_super_forward(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let base = args.first().copied().unwrap_or(Value::UNDEFINED);
    let this_val = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let mut fwd = Vec::new();
    if !vm.state.fp.is_null() && vm.state.fp >= vm.state.frames_base {
        unsafe {
            let f = &*vm.state.fp;
            let count = (f.argc as usize).min(f.num_regs as usize);
            if !f.regs.is_null() && count > 0 {
                let slice = core::slice::from_raw_parts(f.regs as *const Value, count);
                if slice.iter().any(|v| v.is_cell()) {
                    return Err(vm.make_type_error("invalid call frame argument"));
                }
                fwd.extend_from_slice(slice);
            }
        }
    }
    call_super_impl(vm, base, this_val, &fwd)
}

/// Builtin 404 (`InternalThrowTypeError(msg)`): throw a genuine `TypeError` without `globalThis.TypeError`.
pub(crate) fn builtin_internal_throw_type_error(
    vm: &mut Vm,
    args: &[Value],
) -> Result<Value, Value> {
    let msg = args
        .first()
        .copied()
        .map(|v| vm.format_value(v))
        .unwrap_or_else(|| "TypeError".to_string());
    Err(vm.make_type_error(&msg))
}

/// Builtin 405 (`HostCapResolve(pkg_id, cap_spec)`): resolve a per-package virtual capability
/// binding through the VM's installed [`CapabilityResolver`].
///
/// @ref LLP 0006.005#2-compile-time-lexical-capability-binding--package-import-policy — per-package HostCapResolve
/// @ref LLP 0013#5-concrete-ibex3-gaps-closed-under-this-rfc — manifest-bound HostCapResolve
pub(crate) fn builtin_host_cap_resolve(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let pkg_id = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
    let cap_spec = vm.format_value(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let caller_mod = vm.state.cur_module_id as usize;
    let declared = vm
        .modules
        .get(caller_mod)
        .is_some_and(|m| m.declared_caps.contains(&(pkg_id.clone(), cap_spec.clone())));
    if !declared {
        return Err(vm.make_type_error(&format!(
            "undeclared capability {cap_spec:?} for package {pkg_id:?} in module CapManifest"
        )));
    }
    // Runtime defense-in-depth: enforce that calling frame's attributed `FunctionMeta::package_str`
    // matches `pkg_id` (mirroring the `.ibc` verifier check).
    if !vm.state.fp.is_null()
        && vm.state.fp >= vm.state.frames_base
        && let Some(m) = vm.modules.get(caller_mod)
    {
        let fn_id = unsafe { (*vm.state.fp).fn_id } as usize;
        if let Some(meta) = m.func_metas.get(fn_id)
            && meta.package_str != u32::MAX
        {
            let expected = verify_module_header(&m.bytes)
                .ok()
                .and_then(|v| v.string_to_rust(meta.package_str));
            if expected.as_deref() != Some(pkg_id.as_str()) {
                return Err(vm.make_type_error(&format!(
                    "HostCapResolve package {pkg_id:?} does not match calling function package {expected:?}"
                )));
            }
        }
    }
    let Some(mut resolver) = vm.capability_resolver.take() else {
        return Err(vm.make_type_error(&format!(
            "no capability resolver installed for package {pkg_id:?} capability {cap_spec:?}"
        )));
    };
    vm.resolver_active = true;
    let res = resolver.resolve(vm, &pkg_id, &cap_spec);
    vm.resolver_active = false;
    if vm.capability_resolver.is_none() {
        vm.capability_resolver = Some(resolver);
    }
    res
}

/// Builtin 406 (`InternalBytesFromHex(hex_str)`): materialize a compile-time `ModuleFormat::Bytes`
/// asset into a fresh `Uint8Array` without touching `globalThis.Uint8Array`.
pub(crate) fn builtin_internal_bytes_from_hex(
    vm: &mut Vm,
    args: &[Value],
) -> Result<Value, Value> {
    let hex = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
    let raw = hex.as_bytes();
    if !raw.len().is_multiple_of(2) {
        return Err(vm.make_type_error("invalid binary asset hex encoding"));
    }
    let len = raw.len() / 2;
    let ta = alloc_typed_array(vm, TypedArrayKind::Uint8, len)
        .map_err(|_| vm.make_range_error("out of memory"))?;
    for i in 0..len {
        let hi = hex_nibble(raw[i * 2])
            .ok_or_else(|| vm.make_type_error("invalid binary asset hex digit"))?;
        let lo = hex_nibble(raw[i * 2 + 1])
            .ok_or_else(|| vm.make_type_error("invalid binary asset hex digit"))?;
        typed_array_set(vm, ta, i, Value::from_f64(((hi << 4) | lo) as f64));
    }
    Ok(Value::from_object(ta))
}

fn hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Throw the ES2024 ReferenceError/TypeError when a fast-path derived constructor returns a non-object.
///
/// # Safety
/// `state` must point to the active `VmState` belonging to a live `Vm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_derived_ctor_bad_ret(
    state: *mut crate::abi::VmState,
    ret_raw: u64,
) {
    let vm = unsafe { &mut *((*state).vm_ptr as *mut Vm) };
    if let Err(exc) = crate::es2024_ops::check_derived_ctor_return(vm, Value(ret_raw)) {
        vm.roots.pending_exception = exc;
        vm.state.exception = exc;
        vm.state.status = crate::abi::DISPATCH_THROW;
    }
}

#[inline]
fn format_i16_key(n: i16, buf: &mut [u8; 8]) -> &str {
    let neg = n < 0;
    let mut v = n.unsigned_abs();
    let mut pos = 8usize;
    loop {
        pos -= 1;
        buf[pos] = b'0' + (v % 10) as u8;
        v /= 10;
        if v == 0 {
            break;
        }
    }
    if neg {
        pos -= 1;
        buf[pos] = b'-';
    }
    unsafe { core::str::from_utf8_unchecked(&buf[pos..]) }
}

#[inline]
fn extract_exact_i16(key: Value) -> Option<i16> {
    let f = key.as_f64()?;
    if (-32768.0..=32767.0).contains(&f) {
        let i = f as i16;
        if (i as f64) == f {
            return Some(i);
        }
    }
    None
}

/// Fast zero-String-alloc integer-key `GetByVal` for `ObjectCell` (any `i16`) and `ArrayCell`
/// (negative `i16`), populating `vm.by_val_get` with sentinel raw key `0x8000_0000 | (i as u16)`.
pub(crate) fn fast_get_by_val_i16(
    vm: &mut Vm,
    obj: Value,
    ptr: HeapPtr32,
    hdr: CellHeader,
    key: Value,
) -> Option<u64> {
    let i = extract_exact_i16(key)?;
    let kind = hdr.kind()?;
    if kind != CellKind::Object && !(kind == CellKind::Array && i < 0) {
        return None;
    }
    let mut buf = [0u8; 8];
    let atom = vm.roots.atoms.intern(format_i16_key(i, &mut buf));
    if vm.roots.atoms.is_oom() || vm.sync_atom_aux_bytes().is_err() {
        vm.state.status = crate::abi::DISPATCH_OOM;
        return Some(Value::UNDEFINED.raw());
    }
    let raw_key = if i >= 0 { 0x8000_0000u32 | (i as u32) } else { 0xFFFF_0000u32 | (i as u16 as u32) };
    if kind == CellKind::Object {
        let (sh, epoch_before) = (hdr.extra, vm.shapes.proto_epoch);
        let mut tmp = crate::abi::Pic4::default();
        let res = crate::object::get_prop_with_ic(vm, obj, atom, Some(&mut tmp));
        if vm.shapes.proto_epoch == epoch_before {
            if vm.shapes.is_dict(sh) {
                if let Some(d) = vm.shapes.lookup(sh, atom)
                    && (d.attrs & crate::shape::PROP_ACCESSOR) == 0
                    && d.slot <= 0x00ff_ffff
                {
                    crate::pic_cache::record_by_val_get_raw(
                        vm, sh, raw_key, (crate::abi::PIC_OWN_INLINE << 24) | d.slot, 0,
                    );
                }
            } else {
                let e = tmp.entries[0];
                let k = e.kind_epoch & 0xff;
                if e.shape_id == sh {
                    if k == crate::abi::PIC_OWN_INLINE || k == crate::abi::PIC_OWN_OVERFLOW {
                        let sl = if k == crate::abi::PIC_OWN_INLINE { e.slot } else { e.aux_u32.wrapping_add(e.slot) };
                        if sl <= 0x00ff_ffff {
                            crate::pic_cache::record_by_val_get_raw(
                                vm, sh, raw_key, (crate::abi::PIC_OWN_INLINE << 24) | sl, 0,
                            );
                        }
                    } else if k == crate::abi::PIC_PROTO_INLINE && e.slot <= 0x00ff_ffff && e.aux_u32 != 0 {
                        crate::pic_cache::record_by_val_get_raw(
                            vm, sh, raw_key, (crate::abi::PIC_PROTO_INLINE << 24) | e.slot, e.aux_u32,
                        );
                    } else if k == crate::abi::PIC_ABSENT {
                        crate::pic_cache::record_by_val_get_raw(vm, sh, raw_key, crate::abi::PIC_ABSENT << 24, 0);
                    }
                }
            }
        }
        return Some(res.raw());
    }
    crate::pic_cache::refresh_array_push_clean_epoch(vm);
    let props = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::ArrayCell)).props };
    if !props.is_null() {
        let psh = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell)).header.extra };
        if let Some(d) = vm.shapes.lookup(psh, atom)
            && (d.attrs & crate::shape::PROP_ACCESSOR) == 0
            && d.slot <= 0x00ff_ffff
        {
            let v = crate::object::read_own_slot(vm, props, d.slot);
            crate::pic_cache::record_by_val_get_raw(
                vm, psh, raw_key, (crate::abi::PIC_OWN_INLINE << 24) | d.slot, 0,
            );
            return Some(v.raw());
        }
    }
    Some(crate::object::get_prop_by_atom(vm, obj, atom).raw())
}

#[inline]
fn record_by_val_put_raw(vm: &mut Vm, sh: u32, key_raw: u32, slot_kind: u32, new_shape_id: u32) {
    // @ref LLP 0007.023#22-mapset-subclass-symbol-mega_get-recording--by_val_put-4k-mask-fix-pic_cachers-modules_rtrs — 4K 2-way mask alignment
    let base = ((sh.wrapping_mul(2654435761) ^ (((key_raw >> 3) ^ key_raw).wrapping_mul(40503))) & 4094) as usize;
    let entry = crate::abi::ByValEntry { shape_id: sh, key_str: key_raw, slot_kind, new_shape_id };
    vm.caches_dirty |= 2;
    let e0 = vm.caches.by_val_put[base];
    if e0.shape_id == 0 || (e0.shape_id == sh && e0.key_str == key_raw) {
        vm.caches.by_val_put[base] = entry;
    } else if vm.caches.by_val_put[base + 1].shape_id == 0
        || (vm.caches.by_val_put[base + 1].shape_id == sh && vm.caches.by_val_put[base + 1].key_str == key_raw)
    {
        vm.caches.by_val_put[base + 1] = entry;
    } else {
        vm.caches.by_val_put[base + 1] = e0;
        vm.caches.by_val_put[base] = entry;
    }
}

/// Fast zero-String-alloc integer-key `PutByVal` for `ObjectCell` (any `i16`) and `ArrayCell`
/// (negative `i16`), populating `vm.by_val_put` with disjoint sentinel raw keys
/// (`0x8000_0000 | i` for `i >= 0`, `0xFFFF_0000 | (i as u16)` for `i < 0`).
pub(crate) fn fast_put_by_val_i16(
    vm: &mut Vm,
    obj: Value,
    hdr: CellHeader,
    key: Value,
    val: Value,
) -> Option<i32> {
    let i = extract_exact_i16(key)?;
    let kind = hdr.kind()?;
    if kind != CellKind::Object && !(kind == CellKind::Array && i < 0) {
        return None;
    }
    let mut buf = [0u8; 8];
    let atom = vm.roots.atoms.intern(format_i16_key(i, &mut buf));
    if vm.roots.atoms.is_oom() || vm.sync_atom_aux_bytes().is_err() {
        vm.state.status = crate::abi::DISPATCH_OOM;
        return Some(1);
    }
    let raw_key = if i >= 0 { 0x8000_0000u32 | (i as u32) } else { 0xFFFF_0000u32 | (i as u16 as u32) };
    let epoch_before = vm.shapes.proto_epoch;
    if kind == CellKind::Object {
        let sh = hdr.extra;
        let mut tmp = crate::abi::Pic4::default();
        return Some(match crate::object::put_prop_with_ic(vm, obj, atom, val, Some(&mut tmp)) {
            Ok(()) => {
                if vm.shapes.proto_epoch == epoch_before {
                    if vm.shapes.is_dict(sh) {
                        if !vm.shapes.is_frozen(sh)
                            && !vm.shapes.is_proto(sh)
                            && let Some(d) = vm.shapes.lookup(sh, atom)
                            && (d.attrs & crate::shape::PROP_ACCESSOR) == 0
                            && (d.attrs & crate::shape::PROP_WRITABLE) != 0
                            && d.slot <= 0x007f_ffff
                        {
                            record_by_val_put_raw(
                                vm, sh, raw_key, (crate::abi::PIC_OWN_INLINE << 24) | d.slot, 0,
                            );
                        }
                    } else {
                        let e = tmp.entries[0];
                        let k = e.kind_epoch & 0xff;
                        if e.shape_id == sh {
                            if k == crate::abi::PIC_OWN_INLINE || k == crate::abi::PIC_OWN_OVERFLOW {
                                let real_slot = if k == crate::abi::PIC_OWN_INLINE {
                                    e.slot
                                } else {
                                    e.aux_u32.wrapping_add(e.slot)
                                };
                                if real_slot <= 0x007f_ffff {
                                    record_by_val_put_raw(
                                        vm, sh, raw_key, (crate::abi::PIC_OWN_INLINE << 24) | real_slot, 0,
                                    );
                                }
                            } else if (k == crate::abi::PIC_ADD_INLINE || k == crate::abi::PIC_ADD_OVERFLOW)
                                && e.slot <= 0x007f_ffff
                            {
                                record_by_val_put_raw(
                                    vm, sh, raw_key, (k << 24) | e.slot, e.aux_u32,
                                );
                            }
                        }
                    }
                }
                0
            }
            Err(exc) => {
                if vm.state.status != crate::abi::DISPATCH_OOM {
                    vm.roots.pending_exception = exc;
                    vm.state.exception = exc;
                    vm.state.status = crate::abi::DISPATCH_THROW;
                }
                1
            }
        });
    }
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let res = crate::object::put_prop_with_ic(scope.vm(), obj, atom, val, None);
    let obj_live = scope.get(h_obj);
    let vm = scope.vm();
    Some(match res {
        Ok(()) => {
            if vm.shapes.proto_epoch == epoch_before
                && let Some(ap) = obj_live.as_ptr()
            {
                let ah = unsafe { *(vm.heap.ptr_to_raw(ap) as *const CellHeader) };
                let props = unsafe { (*(vm.heap.ptr_to_raw(ap) as *const ibex_heap::ArrayCell)).props };
                if !ah.is_frozen_cell() && !props.is_null() {
                    let ph = unsafe { (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell)).header };
                    let psh = ph.extra;
                    if !ph.is_frozen_cell()
                        && !vm.shapes.is_frozen(psh)
                        && !vm.shapes.is_proto(psh)
                        && let Some(d) = vm.shapes.lookup(psh, atom)
                        && (d.attrs & crate::shape::PROP_ACCESSOR) == 0
                        && (d.attrs & crate::shape::PROP_WRITABLE) != 0
                        && d.slot <= 0x007f_ffff
                    {
                        record_by_val_put_raw(
                            vm, psh, raw_key, (crate::abi::PIC_OWN_INLINE << 24) | d.slot, 0,
                        );
                    }
                }
            }
            0
        }
        Err(exc) => {
            if vm.state.status != crate::abi::DISPATCH_OOM {
                vm.roots.pending_exception = exc;
                vm.state.exception = exc;
                vm.state.status = crate::abi::DISPATCH_THROW;
            }
            1
        }
    })
}
