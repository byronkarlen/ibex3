//! Reachability-graph shared intrinsic lockdown and PIC invalidation (`LLP 0006.005`, `LLP 0013.000`).
//!
//! Walks own properties, accessor getters/setters, auxiliary `props`, AND `[[Prototype]]` edges
//! across every reachable cell so hidden ancestor prototypes (`%TypedArray%`, `%TypedArray%.prototype`,
//! `%AsyncIteratorPrototype%`, `%IteratorPrototype%`, `%RegExpStringIteratorPrototype%`) can never
//! escape hardening, and clears all module PICs / `by_val_*` caches post-lockdown.
//!
//! @ref LLP 0006.005#1-zero-ambient-authority--hardened-primordials-native-lockdown — reachability-graph native lockdown

use crate::abi::Pic4;
use crate::object::read_own_slot;
use crate::shape::PROP_ACCESSOR;
use crate::vm::Vm;
use ibex_heap::{
    ArrayBufferCell, ArrayCell, CellHeader, CellKind, ClosureCell, CollectionCell,
    FLAG_FROZEN, FLAG_IMMUTABLE_PROTO, NativeFnCell, ObjectCell, PromiseCell, RegExpCell,
    TypedArrayCell,
};
use ibex_value::{HeapPtr32, Value};
use std::collections::HashSet;

/// Recursively freeze an intrinsic object/function and every object reachable from its own
/// properties, accessors, auxiliary `props`, and `[[Prototype]]` chain (excluding `globalThis`
/// unless `globalThis` itself is passed as `ptr`).
pub fn freeze_intrinsic(vm: &mut Vm, ptr: HeapPtr32) {
    let mut visited = HashSet::new();
    freeze_intrinsic_visited(vm, ptr, &mut visited);
    vm.invalidate_all_pics();
}

fn freeze_intrinsic_visited(vm: &mut Vm, ptr: HeapPtr32, visited: &mut HashSet<u32>) {
    if ptr.is_null() || !visited.insert(ptr.raw()) {
        return;
    }
    let raw = vm.heap.ptr_to_raw(ptr);
    let hdr = unsafe { *(raw as *const CellHeader) };
    unsafe {
        (*(raw as *mut CellHeader)).meta |= FLAG_FROZEN | FLAG_IMMUTABLE_PROTO;
    }
    let global_obj = vm.roots.intrinsics.global_obj;
    let visit_child = |vm: &mut Vm, child: HeapPtr32, visited: &mut HashSet<u32>| {
        if !child.is_null() && child != global_obj {
            let ch = unsafe { *(vm.heap.ptr_to_raw(child) as *const CellHeader) };
            if matches!(
                ch.kind(),
                Some(
                    CellKind::Object
                        | CellKind::NativeFn
                        | CellKind::Closure
                        | CellKind::Array
                        | CellKind::TypedArray
                        | CellKind::ArrayBuffer
                        | CellKind::Promise
                        | CellKind::Map
                        | CellKind::Set
                        | CellKind::WeakMap
                        | CellKind::WeakSet
                        | CellKind::RegExp
                )
            ) {
                freeze_intrinsic_visited(vm, child, visited);
            }
        }
    };

    match hdr.kind() {
        Some(CellKind::Object) => {
            let proto = unsafe { (*(vm.heap.ptr_to_raw(ptr) as *const ObjectCell)).proto };
            let new_shape = vm.shapes.freeze_intrinsic_shape(hdr.extra);
            unsafe {
                (*(vm.heap.ptr_to_raw(ptr) as *mut ObjectCell)).header.extra = new_shape;
            }
            visit_child(vm, proto, visited);
            let keys = vm.shapes.own_keys_in_order(new_shape);
            for (_, desc) in keys {
                let v = read_own_slot(vm, ptr, desc.slot);
                if (desc.attrs & PROP_ACCESSOR) != 0 {
                    let (g, s) = crate::descriptor::read_accessor_pair(vm, v);
                    for a in [g, s] {
                        if a.is_object()
                            && let Some(c) = a.as_ptr()
                        {
                            visit_child(vm, c, visited);
                        }
                    }
                    continue;
                }
                if v.is_object()
                    && let Some(child) = v.as_ptr()
                {
                    visit_child(vm, child, visited);
                }
            }
        }
        Some(CellKind::NativeFn) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const NativeFnCell);
                (c.proto, c.props)
            };
            visit_child(vm, proto, visited);
            visit_child(vm, props, visited);
        }
        Some(CellKind::Closure) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const ClosureCell);
                (c.proto, c.props)
            };
            visit_child(vm, proto, visited);
            visit_child(vm, props, visited);
        }
        Some(CellKind::Array) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const ArrayCell);
                (c.proto, c.props)
            };
            visit_child(vm, proto, visited);
            visit_child(vm, props, visited);
        }
        Some(CellKind::TypedArray) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell);
                (c.proto, c.props)
            };
            visit_child(vm, proto, visited);
            visit_child(vm, props, visited);
        }
        Some(CellKind::ArrayBuffer) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const ArrayBufferCell);
                (c.proto, c.props)
            };
            visit_child(vm, proto, visited);
            visit_child(vm, props, visited);
        }
        Some(CellKind::Promise) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const PromiseCell);
                (c.proto, c.props)
            };
            visit_child(vm, proto, visited);
            visit_child(vm, props, visited);
        }
        Some(CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const CollectionCell);
                (c.proto, c.props)
            };
            visit_child(vm, proto, visited);
            visit_child(vm, props, visited);
        }
        Some(CellKind::RegExp) => {
            let (proto, props) = unsafe {
                let c = &*(vm.heap.ptr_to_raw(ptr) as *const RegExpCell);
                (c.proto, c.props)
            };
            visit_child(vm, proto, visited);
            visit_child(vm, props, visited);
        }
        _ => {}
    }
}

/// Builtin 570 (`HardenExportGraph(val)`): transitively freeze an exported module graph
/// (`PackagePolicy::strict()`) — walking exported values, class constructors, `.prototype`
/// objects, methods, arrays, and nested objects — while stopping in O(1) at already-frozen
/// shared intrinsics and never mutating shared mutable shapes in place.
///
/// @ref LLP 0013.000#26-pass-2-security-hardening--defense-in-depth — transitive export hardening
pub(crate) fn builtin_harden_export_graph(
    vm: &mut Vm,
    args: &[Value],
) -> Result<Value, Value> {
    let root_val = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !root_val.is_object() {
        return Ok(root_val);
    }
    let saved = vm.roots.handles.len();
    let r_root = vm.push_root(root_val);

    // 1. If `root_val` is an ES module namespace (or has own getters), evaluate its own
    //    enumerable bindings first so live ESM export getters yield the actual exported objects.
    //    We collect all resulting object values as GC roots before performing the pure freeze walk.
    let mut work_roots: Vec<usize> = Vec::new();
    let root_ptr = vm.root_at(r_root).as_ptr().unwrap();
    let root_hdr = unsafe { *(vm.heap.ptr_to_raw(root_ptr) as *const CellHeader) };
    if root_hdr.kind() == Some(CellKind::Object) {
        let keys = vm.shapes.own_keys_in_order(root_hdr.extra);
        let has_accessor = keys.iter().any(|(_, d)| (d.attrs & PROP_ACCESSOR) != 0);
        if has_accessor {
            for (atom, desc) in keys {
                let rp = vm.root_at(r_root).as_ptr().unwrap();
                let v = if (desc.attrs & PROP_ACCESSOR) != 0 {
                    match crate::object::get_prop_result(vm, Value::from_object(rp), atom, None) {
                        Ok(v) => v,
                        Err(_) => continue, // Uninitialized cyclic/TDZ export; skip cleanly.
                    }
                } else {
                    read_own_slot(vm, rp, desc.slot)
                };
                if v.is_object() {
                    work_roots.push(vm.push_root(v));
                }
            }
        }
    }
    work_roots.push(r_root);

    // 2. Pure non-allocating iterative reachability walk: freezes every reachable non-frozen
    //    object/function/prototype via `descriptor::freeze_object` (fresh frozen shapes — never
    //    mutating shared mutable shapes in place) and stops in O(1) at already-frozen cells.
    let global_obj = vm.roots.intrinsics.global_obj;
    let mut visited: HashSet<u32> = HashSet::new();
    let mut to_freeze: Vec<HeapPtr32> = Vec::new();
    let mut stack: Vec<HeapPtr32> = work_roots
        .into_iter()
        .filter_map(|r| vm.root_at(r).as_ptr())
        .collect();

    let push_if_obj = |v: Value, stack: &mut Vec<HeapPtr32>| {
        if v.is_object()
            && let Some(p) = v.as_ptr()
            && !p.is_null()
            && p != global_obj
        {
            stack.push(p);
        }
    };

    while let Some(ptr) = stack.pop() {
        if ptr.is_null() || ptr == global_obj || !visited.insert(ptr.raw()) {
            continue;
        }
        let raw = vm.heap.ptr_to_raw(ptr);
        let hdr = unsafe { *(raw as *const CellHeader) };
        if hdr.is_frozen_cell() {
            continue;
        }
        match hdr.kind() {
            Some(CellKind::Object) => {
                let proto = unsafe { (*(raw as *const ObjectCell)).proto };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                let keys = vm.shapes.own_keys_in_order(hdr.extra);
                for (_, desc) in keys {
                    let v = read_own_slot(vm, ptr, desc.slot);
                    if (desc.attrs & PROP_ACCESSOR) != 0 {
                        let (g, s) = crate::descriptor::read_accessor_pair(vm, v);
                        push_if_obj(g, &mut stack);
                        push_if_obj(s, &mut stack);
                    } else {
                        push_if_obj(v, &mut stack);
                    }
                }
            }
            Some(CellKind::Closure) => {
                let (proto, props) = unsafe {
                    let c = &*(raw as *const ClosureCell);
                    (c.proto, c.props)
                };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                if !props.is_null() && props != global_obj {
                    stack.push(props);
                }
            }
            Some(CellKind::NativeFn) => {
                let (proto, props) = unsafe {
                    let c = &*(raw as *const NativeFnCell);
                    (c.proto, c.props)
                };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                if !props.is_null() && props != global_obj {
                    stack.push(props);
                }
            }
            Some(CellKind::Array) => {
                let (proto, storage, props, ek) = unsafe {
                    let c = &*(raw as *const ArrayCell);
                    (c.proto, c.storage, c.props, c.header.aux())
                };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                if !props.is_null() && props != global_obj {
                    stack.push(props);
                }
                // Walk only actually allocated dense SmallValueArray elements (never sparse gaps).
                if ek != 0 && !storage.is_null() {
                    let st_raw = vm.heap.ptr_to_raw(storage);
                    let sva_len = unsafe { (*(st_raw as *const ibex_heap::SmallValueArrayCell)).len as usize };
                    for i in 0..sva_len {
                        let sv = unsafe {
                            *(st_raw.add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                                as *const ibex_value::SmallValue)
                                .add(i)
                        };
                        if sv != ibex_value::SmallValue::EMPTY {
                            let elem = vm.unpack_small_value(sv);
                            push_if_obj(elem, &mut stack);
                        }
                    }
                }
            }
            Some(CellKind::TypedArray) => {
                let (proto, props) = unsafe {
                    let c = &*(raw as *const TypedArrayCell);
                    (c.proto, c.props)
                };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                if !props.is_null() && props != global_obj {
                    stack.push(props);
                }
            }
            Some(CellKind::ArrayBuffer) => {
                let (proto, props) = unsafe {
                    let c = &*(raw as *const ArrayBufferCell);
                    (c.proto, c.props)
                };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                if !props.is_null() && props != global_obj {
                    stack.push(props);
                }
            }
            Some(CellKind::Promise) => {
                let (proto, props) = unsafe {
                    let c = &*(raw as *const PromiseCell);
                    (c.proto, c.props)
                };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                if !props.is_null() && props != global_obj {
                    stack.push(props);
                }
            }
            Some(CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet) => {
                let (proto, props) = unsafe {
                    let c = &*(raw as *const CollectionCell);
                    (c.proto, c.props)
                };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                if !props.is_null() && props != global_obj {
                    stack.push(props);
                }
            }
            Some(CellKind::RegExp) => {
                let (proto, props) = unsafe {
                    let c = &*(raw as *const RegExpCell);
                    (c.proto, c.props)
                };
                if !proto.is_null() && proto != global_obj {
                    stack.push(proto);
                }
                if !props.is_null() && props != global_obj {
                    stack.push(props);
                }
            }
            _ => continue,
        }
        to_freeze.push(ptr);
    }

    for ptr in to_freeze {
        crate::descriptor::freeze_object(vm, ptr);
        unsafe {
            (*(vm.heap.ptr_to_raw(ptr) as *mut CellHeader)).meta |= FLAG_IMMUTABLE_PROTO;
        }
    }

    let out = vm.root_at(r_root);
    vm.pop_roots(saved);
    Ok(out)
}

impl Vm {
    /// Clear every inline PIC and `ByVal` cache across all loaded modules.
    ///
    /// Called during lockdown (after in-place `freeze_intrinsic_shape`) so no pre-warmed
    /// `PIC_OWN_INLINE` / `PIC_OWN_OVERFLOW` / `by_val_put` entry can bypass frozen attributes.
    pub fn invalidate_all_pics(&mut self) {
        for m in &mut self.modules {
            for fn_ics in &mut m.ics_storage {
                fn_ics.fill(Pic4::default());
            }
        }
        self.clear_dirty_caches();
        self.state.ctor_proto_shapes = [0; 4];
        self.state.ctor_proto_slots = [0; 4];
        self.state.proxy_get_shapes = [0; 4];
        self.state.proxy_get_slots = [0; 4];
        self.state.proxy_set_shapes = [0; 4];
        self.state.proxy_set_slots = [0; 4];
        self.state.regexp_replace_valid_epoch = 0;
        self.state.promise_clean_epoch = 0;
        self.state.set_proto_shape = 0;
        self.state.map_proto_shape = 0;
        self.state.for_in_clean_epoch = 0;
        self.state.args_cache_epoch = 0;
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

    /// Harden all intrinsics, hidden ancestor prototypes, methods, and `console`
    /// (`FLAG_FROZEN | FLAG_IMMUTABLE_PROTO`), mark all intrinsic bindings on `globalThis` as
    /// `writable: false, configurable: false`, invalidate all PICs, and optionally freeze
    /// `globalThis` itself when `freeze_global_this == true` (for multi-package `JsSession`s).
    pub fn lockdown_intrinsics_with_options(&mut self, freeze_global_this: bool) {
        let mut visited = HashSet::new();
        let g = self.roots.intrinsics.global_obj;
        let all_intr: Vec<HeapPtr32> = self
            .roots
            .intrinsics
            .all_ptrs()
            .into_iter()
            .filter(|p| !p.is_null() && *p != g)
            .collect();
        for ptr in all_intr {
            freeze_intrinsic_visited(self, ptr, &mut visited);
        }
        let iter_proto = self.roots.iter_proto;
        if !iter_proto.is_null() {
            freeze_intrinsic_visited(self, iter_proto, &mut visited);
        }
        #[cfg(feature = "intl")]
        crate::intl_bridge::lockdown_intl_intrinsics(self);

        // Freeze all intrinsic callables/objects installed on globalThis, then harden globalThis bindings.
        if !g.is_null() {
            let g_shape =
                unsafe { (*(self.heap.ptr_to_raw(g) as *const ObjectCell)).header.extra };
            for (_, desc) in self.shapes.own_keys_in_order(g_shape) {
                let v = read_own_slot(self, g, desc.slot);
                if (desc.attrs & PROP_ACCESSOR) != 0 {
                    let (gf, sf) = crate::descriptor::read_accessor_pair(self, v);
                    for a in [gf, sf] {
                        if a.is_object()
                            && let Some(c) = a.as_ptr()
                            && c != g
                        {
                            freeze_intrinsic_visited(self, c, &mut visited);
                        }
                    }
                    continue;
                }
                if v.is_object()
                    && let Some(child) = v.as_ptr()
                    && child != g
                {
                    freeze_intrinsic_visited(self, child, &mut visited);
                }
            }
            if freeze_global_this {
                freeze_intrinsic_visited(self, g, &mut visited);
            } else {
                let new_g_shape = self.shapes.derive_with_attrs_cleared(
                    g_shape,
                    0,
                    crate::shape::PROP_WRITABLE | crate::shape::PROP_CONFIGURABLE,
                );
                unsafe {
                    let obj = self.heap.ptr_to_raw(g) as *mut ObjectCell;
                    (*obj).header.extra = new_g_shape;
                    (*obj).header.meta |= FLAG_IMMUTABLE_PROTO;
                }
            }
        }
        self.invalidate_all_pics();
        self.shapes.bump_proto_epoch();
        self.locked_down = true;
        self.sync_state_from_heap();
    }

    /// Re-verify and enforce intrinsic lockdown after restoring a snapshot that claimed
    /// `locked_down = true`: freezes every cell reachable from all intrinsic roots, enforces
    /// `FLAG_IMMUTABLE_PROTO` on `globalThis`, and locks down intrinsic bindings on `globalThis`
    /// without clobbering mutable user-defined globals captured in checkpoints/forks.
    pub fn harden_restored_intrinsics(&mut self) {
        let mut visited = HashSet::new();
        let g = self.roots.intrinsics.global_obj;
        let mut all_intr: Vec<HeapPtr32> = self
            .roots
            .intrinsics
            .all_ptrs()
            .into_iter()
            .filter(|p| !p.is_null() && *p != g)
            .collect();
        for p in self.roots.intrinsics.extra_ta_protos {
            if !p.is_null() && p != g {
                all_intr.push(p);
            }
        }
        for p in self.roots.intrinsics.extra_ta_ctors {
            if !p.is_null() && p != g {
                all_intr.push(p);
            }
        }
        for ptr in all_intr {
            freeze_intrinsic_visited(self, ptr, &mut visited);
        }
        let iter_proto = self.roots.iter_proto;
        if !iter_proto.is_null() {
            freeze_intrinsic_visited(self, iter_proto, &mut visited);
        }
        #[cfg(feature = "intl")]
        crate::intl_bridge::lockdown_intl_intrinsics(self);

        if !g.is_null() {
            let mut g_shape =
                unsafe { (*(self.heap.ptr_to_raw(g) as *const ObjectCell)).header.extra };
            let keys = self.shapes.own_keys_in_order(g_shape);
            for (atom, desc) in keys {
                if (desc.attrs & PROP_ACCESSOR) != 0 {
                    continue;
                }
                let v = read_own_slot(self, g, desc.slot);
                let is_intr_val = v.is_object()
                    && v.as_ptr().is_some_and(|p| {
                        visited.contains(&p.raw())
                            || unsafe { (*(self.heap.ptr_to_raw(p) as *const CellHeader)).kind() }
                                == Some(CellKind::NativeFn)
                    });
                if is_intr_val {
                    if let Some(p) = v.as_ptr()
                        && p != g
                    {
                        freeze_intrinsic_visited(self, p, &mut visited);
                    }
                    let cleared = desc.attrs
                        & !(crate::shape::PROP_WRITABLE | crate::shape::PROP_CONFIGURABLE);
                    if cleared != desc.attrs {
                        g_shape = self.shapes.derive_with_updated_attr(g_shape, atom, cleared, 0);
                    }
                }
            }
            unsafe {
                let obj = self.heap.ptr_to_raw(g) as *mut ObjectCell;
                (*obj).header.extra = g_shape;
                (*obj).header.meta |= FLAG_IMMUTABLE_PROTO;
            }
        }
        self.invalidate_all_pics();
        self.shapes.bump_proto_epoch();
        self.locked_down = true;
        self.sync_state_from_heap();
    }
}
