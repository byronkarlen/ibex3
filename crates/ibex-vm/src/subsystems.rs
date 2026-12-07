//! Optional ES2024 subsystem hook tables for sound link-time dead-stripping (`--aot-size`).
//!
//! `Vm::new(cfg)` populates [`SubsystemHooks::all()`] so `ibex3`, `ibex`, `ibex-seam`, and default
//! `--aot` always link full ES2024. Under `ibex3c --aot-size`, `ibex-aot` statically analyzes the
//! `.ibc` module and passes non-null hooks only for subsystems the module can reach (falling back to
//! all hooks whenever dynamic reflection such as `globalThis`/`eval`/`Function` is present), letting
//! `ld -dead_strip` / `--gc-sections` drop unused subsystems from a single `libibex_aot_rt.a`.

use crate::abi::Pic4;
use crate::builtins::BuiltinId;
use crate::object::{
    alloc_native_fn, alloc_object_with_proto, get_prop_result, put_own_prop_unchecked,
};
use crate::promise::DrainStepOutcome;
use crate::subsystems_init::{
    COLLECTIONS_HOOKS, DATE_HOOKS, JSON_HOOKS, PROMISE_HOOKS, REGEXP_HOOKS, TYPED_ARRAY_HOOKS,
    URI_CLONE_HOOKS,
};
use crate::vm::{Vm, VmConfig, VmError};
use ibex_heap::{CellHeader, CellKind, OutOfMemory, TypedArrayCell, TypedArrayKind};
use ibex_value::{HeapPtr32, Value};

// ---------------------------------------------------------------------------
// Small shared helpers kept in core so optional subsystems stay leaf modules
// ---------------------------------------------------------------------------

/// Canonical alphabetically sorted JS RegExp flag string (`dgimsuy`).
pub fn flags_to_string(flags: u32) -> String {
    let mut out = String::with_capacity(7);
    if (flags & crate::regexp::FLAG_D) != 0 {
        out.push('d');
    }
    if (flags & crate::regexp::FLAG_G) != 0 {
        out.push('g');
    }
    if (flags & crate::regexp::FLAG_I) != 0 {
        out.push('i');
    }
    if (flags & crate::regexp::FLAG_M) != 0 {
        out.push('m');
    }
    if (flags & crate::regexp::FLAG_S) != 0 {
        out.push('s');
    }
    if (flags & crate::regexp::FLAG_U) != 0 {
        out.push('u');
    }
    if (flags & crate::regexp::FLAG_Y) != 0 {
        out.push('y');
    }
    out
}

#[inline]
pub fn is_regexp_cell(vm: &Vm, val: Value) -> bool {
    if !val.is_object() {
        return false;
    }
    let Some(ptr) = val.as_ptr() else {
        return false;
    };
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    hdr.kind() == Some(CellKind::RegExp)
}

/// ES2024 §7.3.23 `SpeciesConstructor(O, defaultConstructor)`.
pub fn species_constructor(
    vm: &mut Vm,
    obj: Value,
    default_ctor: Value,
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_obj = scope.root(obj);
    let h_def = scope.root(default_ctor);
    let a_ctor = scope.vm().roots.atoms.intern("constructor");
    let c = get_prop_result(scope.vm(), obj, a_ctor, None)?;
    if c.is_undefined() {
        return Ok(scope.get(h_def));
    }
    if !c.is_object() {
        return Err(scope
            .vm()
            .make_type_error("Object constructor is not an object"));
    }
    let _ = scope.get(h_obj);
    let a_spec = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(crate::collections::SYM_SPECIES);
    let s = get_prop_result(scope.vm(), c, a_spec, None)?;
    if s.is_undefined() || s.is_null() {
        return Ok(scope.get(h_def));
    }
    if !crate::es2024_ops::is_constructor(scope.vm_ref(), s) {
        return Err(scope.vm().make_type_error("Species is not a constructor"));
    }
    Ok(s)
}

pub(crate) fn define_getter(
    vm: &mut Vm,
    proto: HeapPtr32,
    name: &str,
    getter_id: BuiltinId,
) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(proto));
    let fn_name = if let Some(sym) = crate::collections::parse_symbol_prop_key(name) {
        match vm.symbols.description(sym) {
            Some(d) => format!("get [{d}]"),
            None => "get ".to_string(),
        }
    } else {
        format!("get {name}")
    };
    let getter = alloc_native_fn(vm, getter_id as u32, &fn_name, 0)?;
    let r_get = vm.push_root(Value::from_object(getter));
    let op = vm.roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(vm, op, 4)?;
    let r_desc = vm.push_root(Value::from_object(desc));
    let a_get = vm.roots.atoms.intern("get");
    let a_enum = vm.roots.atoms.intern("enumerable");
    let a_conf = vm.roots.atoms.intern("configurable");
    let d_live = vm.root_at(r_desc).as_ptr().unwrap();
    let g_live = vm.root_at(r_get);
    put_own_prop_unchecked(vm, d_live, a_get, g_live)?;
    let d_live = vm.root_at(r_desc).as_ptr().unwrap();
    put_own_prop_unchecked(vm, d_live, a_enum, Value::FALSE)?;
    let d_live = vm.root_at(r_desc).as_ptr().unwrap();
    put_own_prop_unchecked(vm, d_live, a_conf, Value::TRUE)?;
    let key_v = if let Some(sym) = crate::collections::parse_symbol_prop_key(name) {
        Value::from_symbol(sym)
    } else {
        let s = vm.alloc_str(name)?;
        Value::from_string(s)
    };
    let p_live = vm.root_at(saved);
    let d_live = vm.root_at(r_desc);
    let _ = crate::descriptor::builtin_define_property(vm, p_live, key_v, d_live);
    vm.pop_roots(saved);
    Ok(())
}

/// `[[Get]]` on `PromiseCell`: checks own `props` before walking `proto`.
pub fn promise_get_prop(
    vm: &mut Vm,
    receiver: Value,
    ptr: HeapPtr32,
    atom: u32,
    pic: Option<&mut Pic4>,
) -> Result<Value, Value> {
    let (props, proto) = unsafe {
        let p = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::PromiseCell);
        (p.props, p.proto)
    };
    if !props.is_null() {
        let ps = unsafe {
            (*(vm.heap.ptr_to_raw(props) as *const ibex_heap::ObjectCell))
                .header
                .extra
        };
        if let Some(desc) = vm.shapes.lookup(ps, atom) {
            return crate::descriptor::read_own_prop_value(vm, receiver, props, desc);
        }
    }
    let synth = if props.is_null() && !proto.is_null() && proto == vm.roots.intrinsics.promise_proto {
        crate::abi::SYNTH_SHAPE_PROMISE
    } else {
        0
    };
    crate::object::lookup_proto_chain(
        vm,
        receiver,
        proto,
        atom,
        if synth != 0 { pic } else { None },
        synth,
    )
}

/// `[[Set]]` on `PromiseCell`: stores own properties in `PromiseCell.props`.
pub fn promise_put_prop(vm: &mut Vm, ptr: HeapPtr32, atom: u32, val: Value) -> Result<(), Value> {
    let mut scope = vm.root_scope();
    let h_p = scope.root(Value::from_object(ptr));
    let h_val = scope.root(val);
    let props = crate::object::ensure_aux_props(scope.vm(), ptr)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    if props.is_null() {
        return Err(scope.vm().make_type_error("Cannot mutate frozen Promise"));
    }
    let _ = scope.get(h_p);
    let vv = scope.get(h_val);
    crate::object::put_prop_with_ic(scope.vm(), Value::from_object(props), atom, vv, None)
}

/// Record `PIC_DATAVIEW_BYTE_LEN` when `slot_val` is `DataView.prototype.byteLength` getter.
#[inline]
pub fn try_record_dataview_byte_len_pic(
    vm: &Vm,
    receiver_shape: u32,
    slot_val: Value,
    pic: Option<&mut Pic4>,
) {
    if receiver_shape == 0 || receiver_shape != vm.state.dataview_shape_id {
        return;
    }
    let Some(p) = pic else { return };
    let (getter, _) = crate::descriptor::read_accessor_pair(vm, slot_val);
    let Some(gp) = getter.as_ptr().filter(|_| getter.is_object()) else {
        return;
    };
    let ghdr = unsafe { *(vm.heap.ptr_to_raw(gp) as *const CellHeader) };
    if ghdr.kind() == Some(CellKind::NativeFn)
        && ghdr.extra == BuiltinId::DataViewGetByteLength as u32
    {
        let entry = crate::abi::PicEntry {
            shape_id: receiver_shape,
            aux_u32: 0,
            slot: 0,
            kind_epoch: crate::abi::PicEntry::pack_kind_epoch(
                crate::abi::PIC_DATAVIEW_BYTE_LEN,
                vm.shapes.proto_epoch,
            ),
        };
        for e in &mut p.entries {
            if e.shape_id == entry.shape_id || e.shape_id == 0 {
                *e = entry;
                return;
            }
        }
    }
}

#[inline]
pub fn typed_array_kind_from_u16(aux: u16) -> Option<TypedArrayKind> {
    match aux {
        0 => Some(TypedArrayKind::Uint8),
        1 => Some(TypedArrayKind::Int8),
        2 => Some(TypedArrayKind::Uint8Clamped),
        3 => Some(TypedArrayKind::Int16),
        4 => Some(TypedArrayKind::Uint16),
        5 => Some(TypedArrayKind::Int32),
        6 => Some(TypedArrayKind::Uint32),
        7 => Some(TypedArrayKind::Float32),
        8 => Some(TypedArrayKind::Float64),
        9 => Some(TypedArrayKind::BigInt64),
        10 => Some(TypedArrayKind::BigUint64),
        _ => None,
    }
}

#[inline]
pub const fn typed_array_elem_size(kind: TypedArrayKind) -> usize {
    match kind {
        TypedArrayKind::Uint8 | TypedArrayKind::Int8 | TypedArrayKind::Uint8Clamped => 1,
        TypedArrayKind::Int16 | TypedArrayKind::Uint16 => 2,
        TypedArrayKind::Int32 | TypedArrayKind::Uint32 | TypedArrayKind::Float32 => 4,
        TypedArrayKind::Float64 | TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64 => 8,
    }
}

#[inline]
pub const fn is_bigint_ta_kind(kind: TypedArrayKind) -> bool {
    matches!(kind, TypedArrayKind::BigInt64 | TypedArrayKind::BigUint64)
}

pub fn canonical_numeric_index_string(s: &str) -> Option<f64> {
    if s == "-0" {
        return Some(-0.0);
    }
    if s.is_empty() {
        return None;
    }
    let first = s.as_bytes()[0];
    if !first.is_ascii_digit() && first != b'-' && first != b'N' && first != b'I' {
        return None;
    }
    let n = crate::string::js_str_to_f64(s);
    if crate::string::js_f64_to_string(n) == s {
        Some(n)
    } else {
        None
    }
}

// ---------------------------------------------------------------------------
// Subsystem vtable definitions (C-ABI layout for ibex_aot_main_trimmed)
// ---------------------------------------------------------------------------

pub type BuiltinDispatchFn = fn(&mut Vm, BuiltinId, Value, &[Value], u32) -> Result<Value, Value>;
pub type PropGetFn = fn(&mut Vm, Value, HeapPtr32, u32, Option<&mut Pic4>) -> Result<Value, Value>;
pub type BoundCallbackHookFn = fn(&mut Vm, u32, &[Value]) -> Option<Result<Value, Value>>;

#[repr(C)]
#[derive(Copy, Clone)]
pub struct JsonHooks {
    pub init: fn(&mut Vm) -> Result<(), OutOfMemory>,
    pub call_builtin: fn(&mut Vm, BuiltinId, &[Value]) -> Result<Value, Value>,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct DateHooks {
    pub init: fn(&mut Vm) -> Result<(), OutOfMemory>,
    pub call_builtin: fn(&mut Vm, BuiltinId, Value, &[Value]) -> Result<Value, Value>,
    pub construct: fn(&mut Vm, &[Value]) -> Result<Value, Value>,
    pub format_iso: fn(f64) -> Option<String>,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct RegExpHooks {
    pub init: fn(&mut Vm) -> Result<(), OutOfMemory>,
    pub call_builtin: BuiltinDispatchFn,
    pub ctor_slow: fn(&mut Vm, Value, Value, bool) -> Result<Value, Value>,
    pub get_prop: fn(&mut Vm, HeapPtr32, u32) -> Option<Value>,
    pub put_prop: fn(&mut Vm, HeapPtr32, u32, Value) -> Result<(), Value>,
    pub define_own_prop: fn(&mut Vm, HeapPtr32, u32, Value, Value) -> Result<(), Value>,
    pub is_plain_fast_replace: fn(&mut Vm, Value) -> bool,
    pub string_split: fn(&mut Vm, Value, Value, Value) -> Result<Value, Value>,
    pub string_replace: fn(&mut Vm, Value, Value, Value, bool) -> Result<Value, Value>,
    pub alloc_regexp: fn(&mut Vm, &str, &str) -> Result<Value, Value>,
    pub new_regexp: fn(&mut Vm, Value, Value) -> Result<Value, Value>,
    pub new_and_test: fn(&mut Vm, Value, Value, Value) -> Result<Value, Value>,
    pub ensure_iter_proto: fn(&mut Vm) -> Result<(), OutOfMemory>,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct TypedArrayHooks {
    pub init: fn(&mut Vm) -> Result<(), OutOfMemory>,
    pub call_builtin: BuiltinDispatchFn,
    pub get_prop: PropGetFn,
    pub put_prop: fn(&mut Vm, HeapPtr32, u32, Value) -> Result<(), Value>,
    pub delete_prop: fn(&mut Vm, HeapPtr32, u32) -> bool,
    pub get_val: fn(&mut Vm, HeapPtr32, usize) -> Result<Value, Value>,
    pub set_val: fn(&mut Vm, HeapPtr32, usize, Value) -> Result<(), Value>,
    pub has_prop_numeric: fn(&Vm, HeapPtr32, u32) -> Option<bool>,
    pub define_own_prop: fn(&mut Vm, HeapPtr32, Value, Value) -> Result<bool, Value>,
    pub get_own_prop_desc: fn(&mut Vm, HeapPtr32, Value) -> Result<Value, Value>,
    pub valid_index: fn(&Vm, HeapPtr32, f64) -> Option<usize>,
    pub effective_len: fn(&Vm, &TypedArrayCell) -> usize,
    pub effective_byte_len: fn(&Vm, &TypedArrayCell) -> usize,
    pub is_detached: fn(&Vm, &TypedArrayCell) -> bool,
    pub resolve_bytes_ro: fn(&Vm, &TypedArrayCell, usize, usize) -> Option<*const u8>,
    pub get_f64: fn(&Vm, HeapPtr32, usize) -> f64,
    pub is_dataview: fn(&Vm, Value) -> bool,
    pub clone_ta: fn(&mut Vm, Value, HeapPtr32, u16) -> Result<Value, Value>,
    pub clone_dataview: fn(&mut Vm, Value) -> Result<Option<Value>, Value>,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct CollectionsHooks {
    pub init: fn(&mut Vm) -> Result<(), OutOfMemory>,
    pub call_builtin: BuiltinDispatchFn,
    pub map_get: fn(&Vm, HeapPtr32, Value) -> Option<Value>,
    pub map_set: fn(&mut Vm, HeapPtr32, Value, Value, bool) -> Result<(), OutOfMemory>,
    pub alloc_weakmap: fn(&mut Vm) -> Result<Value, Value>,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct PromiseHooks {
    pub init: fn(&mut Vm) -> Result<(), OutOfMemory>,
    pub call_builtin: BuiltinDispatchFn,
    pub drain_microtasks: fn(&mut Vm) -> Result<(), VmError>,
    pub drain_stepped: fn(&mut Vm, bool) -> Result<DrainStepOutcome, VmError>,
    pub resolve_promise: fn(&mut Vm, HeapPtr32, Value) -> Result<(), OutOfMemory>,
    pub reject_promise: fn(&mut Vm, HeapPtr32, Value) -> Result<(), OutOfMemory>,
    pub try_invoke_finally_cb: BoundCallbackHookFn,
    pub invoke_bound_promise_cb: BoundCallbackHookFn,
    pub make_rejected: fn(&mut Vm, Value) -> Result<Value, Value>,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct UriCloneHooks {
    pub init: fn(&mut Vm) -> Result<(), OutOfMemory>,
    pub call_builtin: fn(&mut Vm, BuiltinId, &[Value]) -> Result<Value, Value>,
}

/// Optional ES2024 subsystem hook table passed to [`Vm::new_with_subsystems`].
#[repr(C)]
#[derive(Copy, Clone, Default)]
pub struct SubsystemHooks {
    pub json: Option<&'static JsonHooks>,
    pub date: Option<&'static DateHooks>,
    pub regexp: Option<&'static RegExpHooks>,
    pub typed_array: Option<&'static TypedArrayHooks>,
    pub collections: Option<&'static CollectionsHooks>,
    pub promise: Option<&'static PromiseHooks>,
    pub uri_clone: Option<&'static UriCloneHooks>,
}

impl SubsystemHooks {
    /// Full ES2024 runtime (default for `Vm::new`, `ibex3`, `ibex`, `ibex-seam`).
    pub const fn all() -> Self {
        Self {
            json: Some(&JSON_HOOKS),
            date: Some(&DATE_HOOKS),
            regexp: Some(&REGEXP_HOOKS),
            typed_array: Some(&TYPED_ARRAY_HOOKS),
            collections: Some(&COLLECTIONS_HOOKS),
            promise: Some(&PROMISE_HOOKS),
            uri_clone: Some(&URI_CLONE_HOOKS),
        }
    }

    /// Minimal core ES2024 runtime with all optional subsystems omitted.
    pub const fn none() -> Self {
        Self {
            json: None,
            date: None,
            regexp: None,
            typed_array: None,
            collections: None,
            promise: None,
            uri_clone: None,
        }
    }
}

impl Vm {
    /// Initialize a new VM with an explicit optional-subsystem hook table (used by
    /// `ibex_aot_main_trimmed` so `ld -dead_strip` can omit unreachable ES2024 subsystems).
    pub fn new_with_subsystems(
        cfg: VmConfig,
        subsystems: SubsystemHooks,
    ) -> Result<Self, VmError> {
        let lockdown = cfg.lockdown;
        let mut vm = Self::new_empty_with_subsystems(cfg, subsystems)?;
        vm.init_after_empty(lockdown)?;
        Ok(vm)
    }

    #[inline]
    pub(crate) fn ta_get_val(&mut self, ptr: HeapPtr32, idx: usize) -> Result<Value, Value> {
        match self.subsystems.typed_array {
            Some(h) => (h.get_val)(self, ptr, idx),
            None => Err(self.make_type_error("TypedArray subsystem not linked")),
        }
    }

    #[inline]
    pub(crate) fn ta_set_val(&mut self, ptr: HeapPtr32, idx: usize, val: Value) -> Result<(), Value> {
        match self.subsystems.typed_array {
            Some(h) => (h.set_val)(self, ptr, idx, val),
            None => Err(self.make_type_error("TypedArray subsystem not linked")),
        }
    }

    #[inline]
    pub(crate) fn ta_valid_index(&self, ptr: HeapPtr32, idx: f64) -> Option<usize> {
        self.subsystems
            .typed_array
            .and_then(|h| (h.valid_index)(self, ptr, idx))
    }

    #[inline]
    pub(crate) fn construct_regexp_hook(&mut self, p: Value, f: Value) -> Result<Value, Value> {
        match self.subsystems.regexp {
            Some(h) => (h.ctor_slow)(self, p, f, true),
            None => Err(self.make_type_error("RegExp subsystem not linked")),
        }
    }

    #[inline]
    pub(crate) fn construct_date_hook(&mut self, args: &[Value]) -> Result<Value, Value> {
        match self.subsystems.date {
            Some(h) => (h.construct)(self, args),
            None => Err(self.make_type_error("Date subsystem not linked")),
        }
    }

    pub fn drain_microtasks(&mut self) -> Result<(), VmError> {
        match self.subsystems.promise {
            Some(h) => (h.drain_microtasks)(self),
            None => Ok(()),
        }
    }
}
