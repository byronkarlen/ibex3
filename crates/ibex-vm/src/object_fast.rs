//! Fast paths for heavy runtime object & promise builtins:
//! - Cached per-`proto_epoch` cleanliness predicates (`Object.prototype`, `Promise.prototype.then`)
//! - `ShapeEnumCache`-backed `Object.keys` / `Object.values` / `Object.entries`
//! - Shape-cloning & cached-key `Object.assign`
//! - Direct own-slot `Object.defineProperty` descriptor parsing

use crate::array::{array_dense_indices, array_get, array_push};
use crate::builtins::BuiltinId;
use crate::descriptor::{ParsedDesc, order_own_prop_keys, parse_array_index_str, read_own_prop_value};
use crate::object::{alloc_array, put_prop_with_ic, read_own_slot};
use crate::proxy::is_callable;
use crate::shape::{PROP_ACCESSOR, PROP_ENUMERABLE};
use crate::string::{heap_string_to_rust, heap_strings_equal, js_str_to_f64, value_to_bool};
use crate::typed_array::typed_array_get;
use crate::vm::Vm;
use ibex_heap::{
    ArrayCell, CellHeader, CellKind, ClosureCell, ElementsKind, NativeFnCell, ObjectCell,
    SmallValueArrayCell, sv_array_size,
};
use ibex_value::{HeapPtr32, SmallValue, Value};

/// Cached per-`proto_epoch` check: `Object.prototype` has `proto == null`, no accessors, and
/// either override-safe `immutable_proto` lockdown OR all own properties writable.
#[inline]
pub(crate) fn is_obj_proto_assign_clean(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    if vm.obj_proto_assign_epoch == ep {
        return vm.obj_proto_assign_clean;
    }
    let op = vm.roots.intrinsics.object_proto;
    let clean = !op.is_null()
        && unsafe {
            let cell = &*(vm.heap.ptr_to_raw(op) as *const ObjectCell);
            let sh = cell.header.extra;
            cell.proto.is_null()
                && !vm.shapes.has_accessor(sh)
                && (cell.header.has_immutable_proto()
                    || vm.shapes.is_immutable_proto(sh)
                    || vm.shapes.all_own_props_writable(sh))
        };
    vm.obj_proto_assign_epoch = ep;
    vm.obj_proto_assign_clean = clean;
    clean
}

/// Cached per-`proto_epoch` check: `Object.prototype` has `proto == null` and none of the 6
/// `Object.defineProperty` descriptor keys (`enumerable`, `configurable`, `value`, `writable`, `get`, `set`).
#[inline]
pub(crate) fn is_obj_proto_desc_clean(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    if vm.obj_proto_desc_epoch == ep {
        return vm.obj_proto_desc_clean;
    }
    let op = vm.roots.intrinsics.object_proto;
    let clean = !op.is_null()
        && unsafe {
            let cell = &*(vm.heap.ptr_to_raw(op) as *const ObjectCell);
            let sh = cell.header.extra;
            cell.proto.is_null()
                && vm.shapes.lookup(sh, vm.wk.enumerable).is_none()
                && vm.shapes.lookup(sh, vm.wk.configurable).is_none()
                && vm.shapes.lookup(sh, vm.wk.value).is_none()
                && vm.shapes.lookup(sh, vm.wk.writable).is_none()
                && vm.shapes.lookup(sh, vm.wk.get).is_none()
                && vm.shapes.lookup(sh, vm.wk.set).is_none()
        };
    vm.obj_proto_desc_epoch = ep;
    vm.obj_proto_desc_clean = clean;
    clean
}

/// Cached per-`proto_epoch` check: `Promise.prototype.then` is the unmodified native `PromiseThen`
/// (live-verified via `read_own_slot` so direct assignment `Promise.prototype.then = fn` is caught).
#[inline]
pub(crate) fn is_promise_then_clean(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    let pp = vm.roots.intrinsics.promise_proto;
    if pp.is_null() {
        return false;
    }
    let slot = if vm.promise_then_epoch == ep {
        vm.promise_then_slot
    } else {
        let psh = unsafe { (*(vm.heap.ptr_to_raw(pp) as *const ObjectCell)).header.extra };
        let sl = match vm.shapes.lookup(psh, vm.wk.then) {
            Some(d) if (d.attrs & PROP_ACCESSOR) == 0 => d.slot,
            _ => u32::MAX,
        };
        vm.promise_then_epoch = ep;
        vm.promise_then_slot = sl;
        sl
    };
    if slot == u32::MAX {
        return false;
    }
    let v = read_own_slot(vm, pp, slot);
    v.is_object()
        && unsafe {
            let hdr = *(vm.heap.ptr_to_raw(v.as_ptr().unwrap()) as *const CellHeader);
            hdr.kind() == Some(CellKind::NativeFn) && hdr.extra == BuiltinId::PromiseThen as u32
        }
}

/// Cached per-`proto_epoch` check: `RegExp.prototype` has unmodified `exec`, `[Symbol.replace]`,
/// `flags`, and all standard flag getters, and neither `RegExp.prototype` nor `Object.prototype`
/// defines `unicodeSets`.
///
/// @ref LLP 0007.008#4-per-proto_epoch-clean-regexpprototype-fast-paths-shapers-object_fastrs-string_es2024rs-builtins_extrars — cached RegExp.prototype cleanliness guard
#[inline]
pub(crate) fn is_regexp_proto_clean(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    if vm.shapes.regexp_proto_clean.0 == ep {
        return vm.shapes.regexp_proto_clean.1;
    }
    let clean = check_regexp_proto_clean_slow(vm);
    vm.shapes.regexp_proto_clean = (ep, clean);
    clean
}

#[cold]
fn check_regexp_proto_clean_slow(vm: &mut Vm) -> bool {
    let rp = vm.roots.intrinsics.regexp_proto;
    let op = vm.roots.intrinsics.object_proto;
    if rp.is_null() || op.is_null() {
        return false;
    }
    let (rsh, rproto, osh, oproto) = unsafe {
        let rc = &*(vm.heap.ptr_to_raw(rp) as *const ObjectCell);
        let oc = &*(vm.heap.ptr_to_raw(op) as *const ObjectCell);
        (rc.header.extra, rc.proto, oc.header.extra, oc.proto)
    };
    if rproto != op || !oproto.is_null() {
        return false;
    }
    let is_nf = |vm: &Vm, v: Value, bid: BuiltinId| -> bool {
        v.is_object()
            && unsafe {
                let h = *(vm.heap.ptr_to_raw(v.as_ptr().unwrap()) as *const CellHeader);
                h.kind() == Some(CellKind::NativeFn) && h.extra == bid as u32
            }
    };
    let a_exec = vm.roots.atoms.intern("exec");
    let a_sym_rep = vm.roots.atoms.intern_symbol(crate::collections::SYM_REPLACE);
    let a_sym_mat = vm.roots.atoms.intern_symbol(crate::collections::SYM_MATCH);
    let a_sym_spl = vm.roots.atoms.intern_symbol(crate::collections::SYM_SPLIT);
    let a_sym_sea = vm.roots.atoms.intern_symbol(crate::symbol::SYM_SEARCH);
    for (atom, bid) in [
        (a_exec, BuiltinId::RegExpExec),
        (a_sym_rep, BuiltinId::RegExpSymbolReplace),
        (a_sym_mat, BuiltinId::RegExpSymbolMatch),
        (a_sym_spl, BuiltinId::RegExpSymbolSplit),
        (a_sym_sea, BuiltinId::RegExpSymbolSearch),
    ] {
        let Some(d) = vm.shapes.lookup(rsh, atom) else { return false };
        if (d.attrs & PROP_ACCESSOR) != 0 || !is_nf(vm, read_own_slot(vm, rp, d.slot), bid) {
            return false;
        }
    }
    let a_ctor = vm.roots.atoms.intern("constructor");
    let Some(cd) = vm.shapes.lookup(rsh, a_ctor) else { return false };
    if (cd.attrs & PROP_ACCESSOR) != 0 {
        return false;
    }
    let ctor_v = read_own_slot(vm, rp, cd.slot);
    if ctor_v != Value::from_object(vm.roots.intrinsics.regexp_ctor) {
        return false;
    }
    let a_sp = vm.roots.atoms.intern_symbol(crate::collections::SYM_SPECIES);
    let sp = crate::object::get_prop_by_atom(vm, ctor_v, a_sp);
    if sp != ctor_v && !sp.is_undefined() {
        return false;
    }
    for (name, bid) in [
        ("flags", BuiltinId::RegExpFlagsGetter),
        ("hasIndices", BuiltinId::RegExpHasIndicesGetter),
        ("global", BuiltinId::RegExpGlobalGetter),
        ("ignoreCase", BuiltinId::RegExpIgnoreCaseGetter),
        ("multiline", BuiltinId::RegExpMultilineGetter),
        ("dotAll", BuiltinId::RegExpDotAllGetter),
        ("unicode", BuiltinId::RegExpUnicodeGetter),
        ("sticky", BuiltinId::RegExpStickyGetter),
    ] {
        let a = vm.roots.atoms.intern(name);
        let Some(d) = vm.shapes.lookup(rsh, a) else { return false };
        if (d.attrs & PROP_ACCESSOR) == 0 {
            return false;
        }
        let (getter, _) = crate::descriptor::read_accessor_pair(vm, read_own_slot(vm, rp, d.slot));
        if !is_nf(vm, getter, bid) {
            return false;
        }
    }
    let a_usets = vm.roots.atoms.intern("unicodeSets");
    vm.shapes.lookup(rsh, a_usets).is_none() && vm.shapes.lookup(osh, a_usets).is_none()
}

/// Sound ES2024 check: `Promise.prototype.constructor`, `Promise.prototype.then`, and
/// `Array.prototype[Symbol.iterator]` are unmodified (cached per `proto_epoch`), AND
/// `Promise.resolve` and `Promise[Symbol.species]` on `Promise` itself are verified live
/// (since `Promise` is a constructor, not a prototype, so mutating `Promise.resolve` does
/// not bump `proto_epoch`).
///
/// @ref LLP 0007.010#3-fast-promiseresolve-promiseall-and-o1-enqueue_microtask-aux_budgetrs-shapers-object_fastrs-promise_es2024rs — sound cached Promise combinator cleanliness guard
#[inline]
pub(crate) fn is_promise_combinator_clean(vm: &mut Vm) -> bool {
    let ep = vm.shapes.proto_epoch;
    let pc = vm.roots.intrinsics.promise_ctor;
    if pc.is_null() {
        return false;
    }
    let pc_props = unsafe {
        let h = *(vm.heap.ptr_to_raw(pc) as *const CellHeader);
        if h.kind() != Some(CellKind::NativeFn) {
            return false;
        }
        (*(vm.heap.ptr_to_raw(pc) as *const ibex_heap::NativeFnCell)).props
    };
    if pc_props.is_null() {
        return false;
    }
    let pcsh = unsafe { (*(vm.heap.ptr_to_raw(pc_props) as *const ObjectCell)).header.extra };
    let (cached_ep, proto_ok, cached_pcsh, res_slot, spec_slot, pp_ctor_slot) = vm.shapes.promise_comb_clean;
    let (res_sl, spec_sl, ctor_sl) = if cached_ep == ep && cached_pcsh == pcsh && pcsh != 0 {
        if !proto_ok {
            return false;
        }
        (res_slot, spec_slot, pp_ctor_slot)
    } else {
        match check_promise_comb_clean_slow(vm, ep, pc_props, pcsh) {
            Some((r, s, c)) => (r, s, c),
            None => return false,
        }
    };
    if !is_promise_then_clean(vm) {
        return false;
    }
    let pp = vm.roots.intrinsics.promise_proto;
    if pp.is_null() || read_own_slot(vm, pp, ctor_sl) != Value::from_object(pc) {
        return false;
    }
    // Live slot-value verification (2 loads, zero SipHash, catches `Promise.resolve = fn` & species overrides).
    let is_nf = |vm: &Vm, v: Value, bid: BuiltinId| -> bool {
        v.is_object()
            && unsafe {
                let h = *(vm.heap.ptr_to_raw(v.as_ptr().unwrap()) as *const CellHeader);
                h.kind() == Some(CellKind::NativeFn) && h.extra == bid as u32
            }
    };
    if !is_nf(vm, read_own_slot(vm, pc_props, res_sl), BuiltinId::PromiseResolve) {
        return false;
    }
    let (getter, _) = crate::descriptor::read_accessor_pair(vm, read_own_slot(vm, pc_props, spec_sl));
    let ok = is_nf(vm, getter, BuiltinId::ReturnThisSpecies);
    if ok {
        vm.state.promise_clean_epoch = ep;
    }
    ok
}

#[cold]
fn check_promise_comb_clean_slow(
    vm: &mut Vm,
    ep: u32,
    pc_props: HeapPtr32,
    pcsh: u32,
) -> Option<(u32, u32, u32)> {
    let mut proto_ok = is_promise_then_clean(vm) && crate::iter_ops::check_array_iterator_unmodified(vm);
    let pp = vm.roots.intrinsics.promise_proto;
    let ap = vm.roots.intrinsics.array_proto;
    let mut pp_ctor_slot = u32::MAX;
    if proto_ok && !pp.is_null() && !ap.is_null() {
        let ppsh = unsafe { (*(vm.heap.ptr_to_raw(pp) as *const ObjectCell)).header.extra };
        let a_ctor = vm.roots.atoms.intern("constructor");
        let a_then = vm.roots.atoms.intern("then");
        if let Some(dc) = vm.shapes.lookup(ppsh, a_ctor)
            && (dc.attrs & PROP_ACCESSOR) == 0
            && !crate::object::has_prop_by_atom(vm, Value::from_object(ap), a_then)
        {
            pp_ctor_slot = dc.slot;
        } else {
            proto_ok = false;
        }
    } else {
        proto_ok = false;
    }
    if !proto_ok || pcsh == 0 {
        vm.shapes.promise_comb_clean = (ep, false, pcsh, 0, 0, u32::MAX);
        return None;
    }
    let a_res = vm.roots.atoms.intern("resolve");
    let a_spec = vm.roots.atoms.intern_symbol(crate::collections::SYM_SPECIES);
    let (Some(dr), Some(ds)) = (vm.shapes.lookup(pcsh, a_res), vm.shapes.lookup(pcsh, a_spec)) else {
        vm.shapes.promise_comb_clean = (ep, false, pcsh, 0, 0, u32::MAX);
        return None;
    };
    if (dr.attrs & PROP_ACCESSOR) != 0 || (ds.attrs & PROP_ACCESSOR) == 0 {
        vm.shapes.promise_comb_clean = (ep, false, pcsh, 0, 0, u32::MAX);
        return None;
    }
    let _ = pc_props;
    vm.shapes.promise_comb_clean = (ep, true, pcsh, dr.slot, ds.slot, pp_ctor_slot);
    Some((dr.slot, ds.slot, pp_ctor_slot))
}

/// Direct own-slot descriptor parser for plain non-accessor descriptor objects with clean `Object.prototype`.
pub(crate) fn try_fast_parse_descriptor(
    vm: &mut Vm,
    desc_root: usize,
) -> Result<Option<ParsedDesc>, Value> {
    let desc_v = vm.root_at(desc_root);
    if !desc_v.is_object() {
        return Ok(None);
    }
    let dp = desc_v.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(dp) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) || vm.shapes.has_accessor(hdr.extra) {
        return Ok(None);
    }
    let proto = unsafe { (*(vm.heap.ptr_to_raw(dp) as *const ObjectCell)).proto };
    if (proto != vm.roots.intrinsics.object_proto && !proto.is_null())
        || !is_obj_proto_desc_clean(vm)
    {
        return Ok(None);
    }
    let sh = hdr.extra;
    let cage = vm.heap.cage_base();
    let (has_enumerable, enumerable) = match vm.shapes.lookup(sh, vm.wk.enumerable) {
        Some(d) => (true, unsafe { value_to_bool(cage, read_own_slot(vm, dp, d.slot)) }),
        None => (false, false),
    };
    let (has_configurable, configurable) = match vm.shapes.lookup(sh, vm.wk.configurable) {
        Some(d) => (true, unsafe { value_to_bool(cage, read_own_slot(vm, dp, d.slot)) }),
        None => (false, false),
    };
    let (has_value, value) = match vm.shapes.lookup(sh, vm.wk.value) {
        Some(d) => (true, read_own_slot(vm, dp, d.slot)),
        None => (false, Value::UNDEFINED),
    };
    let (has_writable, writable) = match vm.shapes.lookup(sh, vm.wk.writable) {
        Some(d) => (true, unsafe { value_to_bool(cage, read_own_slot(vm, dp, d.slot)) }),
        None => (false, false),
    };
    let (has_get, get) = match vm.shapes.lookup(sh, vm.wk.get) {
        Some(d) => {
            let g = read_own_slot(vm, dp, d.slot);
            if !g.is_undefined() && !is_callable(vm, g) {
                return Err(vm.make_type_error("Getter must be a function"));
            }
            (true, g)
        }
        None => (false, Value::UNDEFINED),
    };
    let (has_set, set) = match vm.shapes.lookup(sh, vm.wk.set) {
        Some(d) => {
            let s = read_own_slot(vm, dp, d.slot);
            if !s.is_undefined() && !is_callable(vm, s) {
                return Err(vm.make_type_error("Setter must be a function"));
            }
            (true, s)
        }
        None => (false, Value::UNDEFINED),
    };
    let pd = ParsedDesc {
        has_value,
        value,
        has_writable,
        writable,
        has_enumerable,
        enumerable,
        has_configurable,
        configurable,
        has_get,
        get,
        has_set,
        set,
    };
    if pd.is_accessor() && pd.is_data() {
        return Err(vm.make_type_error(
            "Invalid property descriptor. Cannot both specify accessors and a value or writable attribute",
        ));
    }
    Ok(Some(pd))
}

#[inline(always)]
unsafe fn read_own_slot_sv(cage: *const u8, obj_ptr: HeapPtr32, icap: u32, slot: u32) -> SmallValue {
    unsafe {
        let raw = cage.add(obj_ptr.raw() as usize);
        if slot < icap {
            *(raw.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue).add(slot as usize)
        } else {
            let ov = (*(raw as *const ObjectCell)).overflow;
            if ov.is_null() {
                SmallValue::UNDEFINED
            } else {
                let ov_raw = cage.add(ov.raw() as usize);
                let ov_cell = &*(ov_raw as *const SmallValueArrayCell);
                let ov_idx = slot - icap;
                if ov_idx < ov_cell.len && ov_idx < ov_cell.header.extra {
                    *(ov_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                        .add(ov_idx as usize)
                } else {
                    SmallValue::UNDEFINED
                }
            }
        }
    }
}

pub(crate) fn ensure_enum_cache_charged(vm: &mut Vm, shape_id: u32) -> Result<(), Value> {
    if vm.shapes.get(shape_id).enum_cache.is_none() {
        let est = core::mem::size_of::<crate::shape::ShapeEnumCache>()
            .saturating_add((vm.shapes.get(shape_id).prop_count as usize).saturating_mul(8));
        if vm.heap.charged_bytes().saturating_add(est) > vm.heap.max_heap_bytes {
            vm.heap.poison();
            vm.state.status = crate::abi::DISPATCH_OOM;
            return Err(vm.make_range_error("Out of memory"));
        }
        let _ = vm.shapes.get_or_build_enum_cache(shape_id, &vm.roots.atoms);
        if vm.shapes.sync_to_heap(&mut vm.heap).is_err() {
            vm.heap.poison();
            vm.state.status = crate::abi::DISPATCH_OOM;
            return Err(vm.make_range_error("Out of memory"));
        }
    }
    Ok(())
}

/// Fast `ShapeEnumCache`-backed `Object.keys` (`0`) / `Object.values` (`1`) / `Object.entries` (`2`)
/// for plain non-dictionary `ObjectCell`s without accessors or boxed primitives.
pub(crate) fn fast_object_keys_values_entries(
    vm: &mut Vm,
    obj_root: usize,
    mode: u8,
) -> Result<Option<Value>, Value> {
    let obj_ptr = vm.root_at(obj_root).as_ptr().unwrap();
    let cur_sh = unsafe { (*(vm.heap.ptr_to_raw(obj_ptr) as *const ObjectCell)).header.extra };
    if vm.shapes.is_dict(cur_sh) || (mode != 0 && vm.shapes.has_accessor(cur_sh)) {
        return Ok(None);
    }
    ensure_enum_cache_charged(vm, cur_sh)?;
    let (n, has_boxed) = {
        let cache = vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap();
        (cache.str_keys.len(), cache.has_boxed_prim)
    };
    if n > 32 && vm.charge_runtime_fuel((n / 32) as u64).is_err() {
        return Err(Value::UNDEFINED);
    }
    if has_boxed {
        return Ok(None);
    }
    if n == 0 {
        let arr = alloc_array(vm, 0, ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        if !vm.shapes.is_dict(cur_sh) {
            vm.caches_dirty |= 128;
            vm.caches.for_in_cache[(cur_sh & 63) as usize] = crate::abi::ForInCacheEntry {
                shape_id: cur_sh,
                count: 0,
                keys: [0; 16],
            };
        }
        return Ok(Some(Value::from_object(arr)));
    }
    if mode == 0 {
        for i in 0..n {
            let atom = vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys[i].0;
            if vm.roots.atoms.cells[atom as usize].is_null() {
                vm.get_atom_str_cell(atom)
                    .map_err(|_| vm.make_range_error("oom"))?;
            }
        }
        let arr = alloc_array(vm, n, ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        let storage = unsafe {
            let ac = vm.heap.ptr_to_raw(arr) as *mut ArrayCell;
            (*ac).header.extra = n as u32;
            let st = (*ac).storage;
            let sv_cell = vm.heap.ptr_to_raw(st) as *mut SmallValueArrayCell;
            (*sv_cell).len = n as u32;
            let dst = (sv_cell as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue;
            let str_keys = &vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys;
            for (i, &(atom, _)) in str_keys.iter().enumerate() {
                *dst.add(i) = SmallValue::from_string(vm.roots.atoms.cells[atom as usize]);
            }
            st
        };
        if !vm.heap.is_nursery(storage) {
            let str_keys = &vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys;
            for &(atom, _) in str_keys.iter() {
                let sv = SmallValue::from_string(vm.roots.atoms.cells[atom as usize]);
                vm.heap.write_barrier_sv(storage, sv);
            }
        }
        if n <= 16 && !vm.shapes.is_dict(cur_sh) {
            let mut keys_arr = [0u32; 16];
            let str_keys = &vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys;
            for (i, &(atom, _)) in str_keys.iter().enumerate() {
                keys_arr[i] = SmallValue::from_string(vm.roots.atoms.cells[atom as usize]).0;
            }
            vm.caches_dirty |= 128;
            vm.caches.for_in_cache[(cur_sh & 63) as usize] = crate::abi::ForInCacheEntry {
                shape_id: cur_sh,
                count: n as u32,
                keys: keys_arr,
            };
        }
        return Ok(Some(Value::from_object(arr)));
    }
    if mode == 1 {
        let arr = alloc_array(vm, n, ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("out of memory"))?;
        let obj_live = vm.root_at(obj_root).as_ptr().unwrap();
        let storage = unsafe {
            let cage = vm.heap.cage_base();
            let icap = (*(cage.add(obj_live.raw() as usize) as *const CellHeader)).aux() as u32;
            let ac = vm.heap.ptr_to_raw(arr) as *mut ArrayCell;
            (*ac).header.extra = n as u32;
            let st = (*ac).storage;
            let sv_cell = vm.heap.ptr_to_raw(st) as *mut SmallValueArrayCell;
            (*sv_cell).len = n as u32;
            let dst = (sv_cell as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue;
            let str_keys = &vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys;
            for (i, &(_, slot)) in str_keys.iter().enumerate() {
                let sv = read_own_slot_sv(cage, obj_live, icap, slot);
                *dst.add(i) = if sv == SmallValue::EMPTY {
                    SmallValue::UNDEFINED
                } else {
                    sv
                };
            }
            st
        };
        if !vm.heap.is_nursery(storage) {
            for i in 0..n {
                let sv = unsafe {
                    let sv_cell = vm.heap.ptr_to_raw(storage);
                    *(sv_cell.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue)
                        .add(i)
                };
                vm.heap.write_barrier_sv(storage, sv);
            }
        }
        return Ok(Some(Value::from_object(arr)));
    }
    // mode == 2 (`Object.entries`)
    for i in 0..n {
        let atom = vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys[i].0;
        if vm.roots.atoms.cells[atom as usize].is_null() {
            vm.get_atom_str_cell(atom)
                .map_err(|_| vm.make_range_error("oom"))?;
        }
    }
    let arr = alloc_array(vm, n, ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("out of memory"))?;
    let arr_r = vm.push_root(Value::from_object(arr));
    for i in 0..n {
        let (atom, slot) = vm.shapes.get(cur_sh).enum_cache.as_ref().unwrap().str_keys[i];
        let pair = alloc_array(vm, 2, ElementsKind::PackedValues).map_err(|_| {
            vm.pop_roots(arr_r);
            vm.make_range_error("out of memory")
        })?;
        let obj_live = vm.root_at(obj_root).as_ptr().unwrap();
        let arr_live = vm.root_at(arr_r).as_ptr().unwrap();
        let (pair_st, outer_st, sv_key, sv_val) = unsafe {
            let cage = vm.heap.cage_base();
            let icap = (*(cage.add(obj_live.raw() as usize) as *const CellHeader)).aux() as u32;
            let raw_sv = read_own_slot_sv(cage, obj_live, icap, slot);
            let sv_val = if raw_sv == SmallValue::EMPTY {
                SmallValue::UNDEFINED
            } else {
                raw_sv
            };
            let sv_key = SmallValue::from_string(vm.roots.atoms.cells[atom as usize]);
            let pac = vm.heap.ptr_to_raw(pair) as *mut ArrayCell;
            (*pac).header.extra = 2;
            let pst = (*pac).storage;
            let psv = vm.heap.ptr_to_raw(pst) as *mut SmallValueArrayCell;
            (*psv).len = 2;
            let pdst = (psv as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue;
            *pdst = sv_key;
            *pdst.add(1) = sv_val;

            let oac = vm.heap.ptr_to_raw(arr_live) as *mut ArrayCell;
            (*oac).header.extra = (i + 1) as u32;
            let ost = (*oac).storage;
            let osv = vm.heap.ptr_to_raw(ost) as *mut SmallValueArrayCell;
            (*osv).len = (i + 1) as u32;
            let odst = (osv as *mut u8).add(core::mem::size_of::<SmallValueArrayCell>())
                as *mut SmallValue;
            *odst.add(i) = SmallValue::from_object(pair);
            (pst, ost, sv_key, sv_val)
        };
        vm.heap.write_barrier_sv(pair_st, sv_key);
        vm.heap.write_barrier_sv(pair_st, sv_val);
        vm.heap
            .write_barrier_sv(outer_st, SmallValue::from_object(pair));
    }
    let res = vm.root_at(arr_r);
    vm.pop_roots(arr_r);
    Ok(Some(res))
}


#[path = "object_fast_ops.rs"]
mod object_fast_ops;
pub(crate) use object_fast_ops::{
    FastOwnProp, check_proxy_get_fast, check_proxy_set_fast, fast_object_assign_object,
    fast_own_prop_desc, try_fast_tag_arguments_obj,
};
pub use object_fast_ops::{
    builtin_object_keys_values_entries, js_abstract_eq, js_strict_eq, value_to_array_index,
    value_to_number,
};
pub(crate) use crate::pic_cache::*;
