//! Multi-module runtime storage (`LoadedModule`), lazy function verification,
//! per-module string/template caches, and module activation for `Vm`.
//!
//! Each `ClosureCell` records its defining `module_id` so loading additional modules
//! (sequentially, after snapshot restore, or via opt-in `eval`/`Function`) never
//! overwrites or aliases existing closures' function or constant tables.

use crate::abi::{ArrTmplEntry, FuncExecMeta, ObjTmplEntry, Pic4};
use crate::object::{alloc_object_with_proto, alloc_typed_array, typed_array_set};
use crate::vm::{Vm, VmError};
use ibex_bc::{
    ExceptionHandler, FunctionMeta, LiteralConst, format_profile_bits, verify_function,
    verify_module_header,
};
use ibex_heap::{CellHeader, CellKind, OutOfMemory, TypedArrayKind};
use ibex_value::{HeapPtr32, SmallValue, Value};
use std::cell::RefCell;
use std::collections::HashMap;
use std::time::Instant;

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
/// per-package lexical capability injections (`LLP 0006.005`).
pub trait CapabilityResolver {
    /// Load-time fail-closed check run BEFORE any bytecode executes.
    fn allows(&self, package_id: &str, cap_spec: &str) -> bool;

    /// Runtime binding minting invoked by `BuiltinId::HostCapResolve(package_id, cap_spec)`.
    fn resolve(&mut self, vm: &mut Vm, package_id: &str, cap_spec: &str) -> Result<Value, Value>;
}

/// Closure-backed [`CapabilityResolver`] convenience adapter.
pub struct FnCapabilityResolver<A, R> {
    allow_fn: A,
    resolve_fn: R,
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
        }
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

    fn resolve(&mut self, vm: &mut Vm, package_id: &str, cap_spec: &str) -> Result<Value, Value> {
        (self.resolve_fn)(vm, package_id, cap_spec)
    }
}

#[derive(Copy, Clone, Eq, PartialEq)]
struct VmIdentity {
    state_addr: usize,
    start_instant: Instant,
    cage_base: usize,
}

struct VmCapState {
    identity: VmIdentity,
    profile: RuntimeProfile,
    resolver: Option<Box<dyn CapabilityResolver>>,
}

thread_local! {
    static VM_CAP_STATES: RefCell<HashMap<usize, VmCapState>> = RefCell::new(HashMap::new());
}

fn vm_identity(vm: &Vm) -> VmIdentity {
    VmIdentity {
        state_addr: (&*vm.state as *const crate::abi::VmState) as usize,
        start_instant: vm.start_instant,
        cage_base: vm.heap.cage_base() as usize,
    }
}

fn with_vm_cap_state<R>(vm: &Vm, f: impl FnOnce(Option<&VmCapState>) -> R) -> R {
    let id = vm_identity(vm);
    VM_CAP_STATES.with(|cell| {
        let mut map = cell.borrow_mut();
        if let Some(entry) = map.get(&id.state_addr)
            && entry.identity != id
        {
            map.remove(&id.state_addr);
        }
        f(map.get(&id.state_addr))
    })
}

fn with_vm_cap_state_mut<R>(vm: &Vm, f: impl FnOnce(&mut VmCapState) -> R) -> R {
    let id = vm_identity(vm);
    VM_CAP_STATES.with(|cell| {
        let mut map = cell.borrow_mut();
        if let Some(entry) = map.get(&id.state_addr)
            && entry.identity != id
        {
            map.remove(&id.state_addr);
        }
        let entry = map.entry(id.state_addr).or_insert_with(|| VmCapState {
            identity: id,
            profile: RuntimeProfile::default(),
            resolver: None,
        });
        f(entry)
    })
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
        with_vm_cap_state_mut(self, |s| s.profile = profile);
    }

    /// Return the currently configured native runtime profile for this `Vm`.
    pub fn runtime_profile(&self) -> RuntimeProfile {
        with_vm_cap_state(self, |s| s.map_or_else(RuntimeProfile::default, |e| e.profile))
    }

    /// Install a per-package capability resolver checked at `.ibc` load time and invoked by
    /// `BuiltinId::HostCapResolve` (`405`).
    ///
    /// @ref LLP 0006.005#3-unforgeable-attenuated-revocable-hostcap--generational-captable — per-package capability resolver
    pub fn set_cap_resolver(&mut self, resolver: Box<dyn CapabilityResolver>) {
        with_vm_cap_state_mut(self, |s| s.resolver = Some(resolver));
    }

    /// Remove any installed capability resolver from this `Vm`.
    pub fn clear_cap_resolver(&mut self) {
        with_vm_cap_state_mut(self, |s| s.resolver = None);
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
        let bytes = ibc_bytes.into_boxed_slice();
        let view = verify_module_header(&bytes).map_err(|e| VmError::Verify(e.to_string()))?;
        if let Some(manifest) = view.cap_manifest() {
            let profile = self.runtime_profile();
            let missing = manifest.required_profiles & !profile.bits();
            if missing != 0 {
                return Err(VmError::Verify(format!(
                    "module requires missing runtime profile(s) [{}] (VM profile: [{}])",
                    format_profile_bits(missing),
                    format_profile_bits(profile.bits()),
                )));
            }
            if !manifest.capabilities.is_empty() {
                with_vm_cap_state(self, |state| {
                    let resolver = state.and_then(|s| s.resolver.as_deref()).ok_or_else(|| {
                        let (pkg, cap) = &manifest.capabilities[0];
                        VmError::Verify(format!(
                            "module requires capability {cap:?} for package {pkg:?} but no capability resolver is installed"
                        ))
                    })?;
                    for (pkg, cap) in &manifest.capabilities {
                        if !resolver.allows(pkg, cap) {
                            return Err(VmError::Verify(format!(
                                "capability {cap:?} denied for package {pkg:?}"
                            )));
                        }
                    }
                    Ok(())
                })?;
            }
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
                code: core::ptr::null(),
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
        let funcs = funcs.into_boxed_slice();
        let obj_tmpls = vec![ObjTmplEntry::default(); no].into_boxed_slice();
        let arr_tmpls = vec![ArrTmplEntry::default(); na].into_boxed_slice();

        let mod_id = self.modules.len() as u32;
        self.roots.mod_strings.push(vec![HeapPtr32::NULL; ns]);
        self.roots
            .obj_tmpl_slots
            .push(vec![Vec::new().into_boxed_slice(); no]);
        self.modules.push(LoadedModule {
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
        self.activate_module(mod_id);
        Ok(mod_id)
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

    /// Lazily resolve a module string ID in the active module into a realm `AtomId`.
    pub fn resolve_mod_atom(&mut self, mod_str_id: u32) -> u32 {
        let mid = self.active_module as usize;
        let idx = mod_str_id as usize;
        if self.modules[mid].mod_str_atoms[idx] != u32::MAX {
            return self.modules[mid].mod_str_atoms[idx];
        }
        let (raw_copy, is_two_byte) = {
            let m = &self.modules[mid];
            let view = verify_module_header(&m.bytes).expect("verified header");
            let se = view.string_entry(mod_str_id).expect("verified str id");
            (se.raw.to_vec(), se.is_two_byte)
        };
        let atom = if !is_two_byte {
            let s = core::str::from_utf8(&raw_copy).unwrap_or("");
            self.roots.atoms.intern(s)
        } else {
            let units: Vec<u16> = raw_copy
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&c| u16::from_le_bytes(c))
                .collect();
            let s = String::from_utf16_lossy(&units);
            self.roots.atoms.intern(&s)
        };
        self.modules[mid].mod_str_atoms[idx] = atom;
        atom
    }

    /// Lazily materialize a module string ID in the active module into a heap string `HeapPtr32`.
    pub fn get_mod_string(&mut self, mod_str_id: u32) -> Result<HeapPtr32, OutOfMemory> {
        let mid = self.active_module as usize;
        let idx = mod_str_id as usize;
        if !self.roots.mod_strings[mid][idx].is_null() {
            return Ok(self.roots.mod_strings[mid][idx]);
        }
        let (raw_copy, is_two_byte) = {
            let m = &self.modules[mid];
            let view = verify_module_header(&m.bytes).expect("verified header");
            let se = view.string_entry(mod_str_id).expect("verified str id");
            (se.raw.to_vec(), se.is_two_byte)
        };
        let ptr = if !is_two_byte {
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
            let view = verify_module_header(&m.bytes).expect("verified header");
            view.obj_template(tmpl_id).expect("verified obj tmpl")
        };
        let mut shape_id = self.shapes.root_shape_id();
        let slot_count = entries.len() as u16;
        let inline_cap = slot_count.max(4);
        let alloc_bytes = ibex_heap::object_size(inline_cap) as u32;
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
            let view = verify_module_header(&m.bytes).expect("verified header");
            view.arr_template(tmpl_id).expect("verified arr tmpl")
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
        let meta = m.func_metas.get(fn_id as usize)?;
        let view = verify_module_header(&m.bytes).ok()?;
        (0..meta.exc_count)
            .filter_map(|i| view.exception_handler(meta.exc_start + (i as u32)))
            .find(|h| pc >= h.try_start && pc < h.try_end)
    }
}

// =============================================================================
// Internal OCap `#private`, `HostCapResolve`, and Binary Asset Builtins (400..=406)
// =============================================================================

fn check_brand_weakmap(vm: &Vm, val: Value) -> Option<HeapPtr32> {
    let p = val.as_ptr().filter(|_| val.is_object())?;
    let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
    (hdr.kind() == Some(CellKind::WeakMap)).then_some(p)
}

/// Builtin 400 (`PrivateBrandNew`): allocate an internal `WeakMap` brand unreachable from `globalThis`.
///
/// @ref LLP 0006.005#phase-0-prerequisites-two-live-lockdown-gaps-in-ibex3-fix-first — internal #private brand allocation
pub(crate) fn builtin_private_brand_new(vm: &mut Vm) -> Result<Value, Value> {
    crate::collections::builtin_weakmap_ctor(vm, &[])
}

/// Builtin 401 (`PrivateBrandInit(brand, target)`): attach a null-prototype private record to
/// `target`, throwing a genuine internal `TypeError` on non-object or duplicate initialization.
pub(crate) fn builtin_private_brand_init(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let brand = args.first().copied().unwrap_or(Value::UNDEFINED);
    let target = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let Some(brand_ptr) = check_brand_weakmap(vm, brand) else {
        return Err(vm.make_type_error("Invalid private brand storage"));
    };
    if !target.is_object() {
        return Err(vm.make_type_error("Cannot initialize private fields on a non-object"));
    }
    if crate::collections::map_get(vm, brand_ptr, target).is_some() {
        return Err(vm.make_type_error("Cannot initialize private fields twice on the same object"));
    }
    let mut scope = vm.root_scope();
    let h_brand = scope.root(brand);
    let h_target = scope.root(target);
    let rec = alloc_object_with_proto(scope.vm(), HeapPtr32::NULL, 4)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    let h_rec = scope.root(Value::from_object(rec));
    let b_live = scope.get_ptr(h_brand);
    let t_live = scope.get(h_target);
    let r_live = scope.get(h_rec);
    crate::collections::map_set(scope.vm(), b_live, t_live, r_live, true)
        .map_err(|_| scope.vm().make_range_error("out of memory"))?;
    Ok(scope.get(h_rec))
}

/// Builtin 402 (`PrivateBrandGet(brand, target)`): fetch `target`'s private record or throw a
/// genuine internal `TypeError`.
pub(crate) fn builtin_private_brand_get(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let brand = args.first().copied().unwrap_or(Value::UNDEFINED);
    let target = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let Some(brand_ptr) = check_brand_weakmap(vm, brand) else {
        return Err(vm.make_type_error("Invalid private brand storage"));
    };
    if !target.is_object() {
        return Err(vm.make_type_error(
            "Cannot read private member from an object whose class did not declare it",
        ));
    }
    crate::collections::map_get(vm, brand_ptr, target).ok_or_else(|| {
        vm.make_type_error(
            "Cannot read private member from an object whose class did not declare it",
        )
    })
}

/// Builtin 403 (`PrivateBrandHas(brand, target)`): check `#field in target` without touching
/// `globalThis.WeakMap` or `globalThis.TypeError`.
pub(crate) fn builtin_private_brand_has(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let brand = args.first().copied().unwrap_or(Value::UNDEFINED);
    let target = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    let Some(brand_ptr) = check_brand_weakmap(vm, brand) else {
        return Err(vm.make_type_error("Invalid private brand storage"));
    };
    if !target.is_object() {
        return Err(vm.make_type_error("Right-hand side of 'in' is not an object"));
    }
    Ok(Value::from_bool(
        crate::collections::map_get(vm, brand_ptr, target).is_some(),
    ))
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
pub(crate) fn builtin_host_cap_resolve(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let pkg_id = vm.format_value(args.first().copied().unwrap_or(Value::UNDEFINED));
    let cap_spec = vm.format_value(args.get(1).copied().unwrap_or(Value::UNDEFINED));
    let id = vm_identity(vm);
    let maybe_resolver = VM_CAP_STATES.with(|cell| {
        let mut map = cell.borrow_mut();
        if let Some(entry) = map.get_mut(&id.state_addr)
            && entry.identity == id
        {
            entry.resolver.take()
        } else {
            None
        }
    });
    let Some(mut resolver) = maybe_resolver else {
        return Err(vm.make_type_error(&format!(
            "no capability resolver installed for package {pkg_id:?} capability {cap_spec:?}"
        )));
    };
    let res = resolver.resolve(vm, &pkg_id, &cap_spec);
    VM_CAP_STATES.with(|cell| {
        let mut map = cell.borrow_mut();
        if let Some(entry) = map.get_mut(&id.state_addr)
            && entry.identity == id
        {
            entry.resolver = Some(resolver);
        }
    });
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
