//! JS runtime bindings for `RegExp` cells, `RegExp.prototype.{exec,test,toString}`,
//! and `String.prototype.{match,matchAll,search,replace,replaceAll,split}` RegExp support.
//!
//! @ref LLP 0003#2-pure-rust-regexp-engine-cratesibex-vmsrcregexprs — RegExp JS runtime

use crate::abi::DISPATCH_BUDGET;
use crate::object::{
    alloc_array, alloc_object_with_proto, array_push, put_own_prop_unchecked, value_to_number,
};
use crate::regexp::{
    CaptureSlots, CompiledRegExp, FLAG_D, FLAG_G, FLAG_U, FLAG_Y, MAX_BACKTRACK_STEPS,
    RegExpError, RegExpInput, RegExpMatch, flags_to_string, parse_flags,
};
use crate::regexp_exec::FlatMatches;
use crate::string::{heap_string_to_rust, string_parts};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind, OutOfMemory, RegExpCell};
use ibex_value::{HeapPtr32, SmallValue, Value};
use std::sync::Arc;

/// Allocate a `RegExpCell` for `(source, flags)` using the realm's compiled RegExp cache.
pub fn alloc_regexp(vm: &mut Vm, source: &str, flags_str: &str) -> Result<Value, Value> {
    let flags = parse_flags(flags_str).map_err(|e| vm.make_syntax_error(&e))?;
    let canonical_source = if source.is_empty() { "(?:)" } else { source };
    let (compiled_id, _) = vm
        .regexps
        .compile_or_get(canonical_source, flags)
        .map_err(|e| vm.make_syntax_error(&e))?;
    vm.state.regexp_fast = vm.regexps.fast_table.as_ptr();
    vm.state.num_regexp_fast = vm.regexps.fast_table.len() as u32;
    vm.sync_kernel_aux_bytes()
        .map_err(|_| vm.make_range_error("Out of memory"))?;

    let saved = vm.roots.handles.len();
    let src_ptr = vm
        .alloc_str(canonical_source)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    vm.push_root(Value::from_string(src_ptr));
    let ptr = vm
        .alloc_gc(core::mem::size_of::<RegExpCell>())
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let src_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);

    let proto = vm.roots.intrinsics.regexp_proto;
    unsafe {
        let cell = vm.heap.ptr_to_raw(ptr) as *mut RegExpCell;
        (*cell).header = CellHeader::new(CellKind::RegExp, 0, 0, compiled_id);
        (*cell).proto = proto;
        (*cell).source = src_live;
        (*cell).flags = flags;
        (*cell).last_index = SmallValue::from_smi(0).unwrap();
        (*cell).props = HeapPtr32::NULL;
        (*cell).pad = 0;
    }
    Ok(Value::from_object(ptr))
}

#[inline]
pub fn is_regexp(vm: &Vm, val: Value) -> bool {
    if let Some(p) = val.as_ptr()
        && val.is_object()
    {
        let hdr = unsafe { *(vm.heap.ptr_to_raw(p) as *const CellHeader) };
        return hdr.kind() == Some(CellKind::RegExp);
    }
    false
}

/// Read the own `lastIndex` property of a `RegExpCell` (all other RegExp properties
/// such as `flags`, `source`, `global`, etc. are ES2024 accessors on `RegExp.prototype`).
pub fn get_regexp_prop(vm: &mut Vm, re_ptr: HeapPtr32, atom: u32) -> Option<Value> {
    if vm.roots.atoms.get_str(atom) == "lastIndex" {
        let last_idx_sv = unsafe { (*(vm.heap.ptr_to_raw(re_ptr) as *const RegExpCell)).last_index };
        return Some(vm.unpack_small_value(last_idx_sv));
    }
    None
}

/// Write `lastIndex` on a `RegExpCell` (stored as `SmallValue` with write barrier!).
pub fn set_regexp_last_index(vm: &mut Vm, re_ptr: HeapPtr32, val: Value) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(re_ptr));
    let sv = vm.pack_small_value(val)?;
    let re_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    unsafe {
        let cell = vm.heap.ptr_to_raw(re_live) as *mut RegExpCell;
        (*cell).last_index = sv;
    }
    vm.heap.write_barrier_sv(re_live, sv);
    Ok(())
}

fn get_compiled(vm: &Vm, re_ptr: HeapPtr32) -> Arc<CompiledRegExp> {
    let id = unsafe { (*(vm.heap.ptr_to_raw(re_ptr) as *const RegExpCell)).header.extra };
    vm.regexps
        .get(id)
        .expect("compiled RegExp must exist in cache")
        .clone()
}

pub(crate) fn slice_heap_string(vm: &mut Vm, str_ptr: HeapPtr32, start: usize, end: usize) -> Result<Value, Value> {
    let (is_two_byte, s, e, len) = unsafe {
        let (_, tb, l, _) = string_parts(&vm.heap, str_ptr);
        let len = l as usize;
        let s = start.min(len);
        let e = end.min(len).max(s);
        (tb, s, e, len)
    };
    if s == 0 && e == len {
        return Ok(Value::from_string(str_ptr));
    }
    let slice_units = e - s;
    if slice_units == 0 {
        let ep = vm.get_empty_str().map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::from_string(ep));
    }
    if !is_two_byte && slice_units == 1 {
        let ch = unsafe {
            let (src_raw, _, _, _) = string_parts(&vm.heap, str_ptr);
            src_raw[s]
        };
        if ch < 128 && !vm.roots.ascii_chars[ch as usize].is_null() {
            return Ok(Value::from_string(vm.roots.ascii_chars[ch as usize]));
        }
    }
    if !is_two_byte && slice_units <= ibex_heap::LARGE_PAYLOAD_THRESHOLD.saturating_sub(32) {
        let saved = vm.push_root(Value::from_string(str_ptr));
        let dst_ptr = vm.alloc_gc(ibex_heap::string_inline_size(slice_units)).map_err(|_| {
            vm.pop_roots(saved);
            vm.make_range_error("Out of memory")
        })?;
        let src_live = vm.root_at(saved).as_ptr().unwrap();
        vm.pop_roots(saved);
        unsafe {
            let (src_raw, _, _, _) = string_parts(&vm.heap, src_live);
            let dst_raw = vm.heap.ptr_to_raw(dst_ptr);
            let cell = dst_raw as *mut ibex_heap::StringInlineCell;
            (*cell).header = CellHeader::new(CellKind::StringInline, 0, 0, slice_units as u32);
            (*cell).hash = 0;
            (*cell).byte_len = slice_units as u32;
            core::ptr::copy_nonoverlapping(
                src_raw.as_ptr().add(s),
                dst_raw.add(core::mem::size_of::<ibex_heap::StringInlineCell>()),
                slice_units,
            );
        }
        return Ok(Value::from_string(dst_ptr));
    }
    let slice_bytes = unsafe {
        let (r, tb, _, _) = string_parts(&vm.heap, str_ptr);
        if !tb { r[s..e].to_vec() } else { r[s * 2..e * 2].to_vec() }
    };
    let ptr = if !is_two_byte {
        vm.alloc_ascii_fast(&slice_bytes)
    } else {
        vm.alloc_utf16_raw(slice_bytes)
    }
    .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(ptr))
}

#[inline]
fn finish_regexp_builtin(vm: &Vm, res: Result<Value, Value>) -> Result<Value, Value> {
    if vm.state.status == DISPATCH_BUDGET && vm.roots.active_frames > 0 {
        Ok(Value::UNDEFINED)
    } else {
        res
    }
}

fn exec_compiled_on_str(
    vm: &mut Vm,
    compiled: &CompiledRegExp,
    str_ptr: HeapPtr32,
    start_index: usize,
) -> Result<Option<RegExpMatch>, Value> {
    let avail = vm.available_fuel();
    let host_bounded = avail != u64::MAX && avail <= MAX_BACKTRACK_STEPS as u64;
    let step_budget = if avail == u64::MAX {
        MAX_BACKTRACK_STEPS
    } else {
        avail.min(MAX_BACKTRACK_STEPS as u64) as usize
    };
    let mut scratch = vm.regexp_scratch.take().unwrap_or_default();
    let (res, steps_used) = {
        let (raw, is_two_byte) = unsafe {
            let (r, tb, _, _) = string_parts(&vm.heap, str_ptr);
            (r, tb)
        };
        let input = if is_two_byte {
            RegExpInput::Utf16(raw)
        } else {
            RegExpInput::Latin1(raw)
        };
        compiled.exec_at_budgeted_with_scratch(input, start_index, step_budget, &mut scratch)
    };
    vm.regexp_scratch = Some(scratch);
    let host_exhausted = matches!(res, Err(RegExpError::BudgetExceeded)) && host_bounded;
    let charge = if host_exhausted {
        (steps_used as u64).saturating_add(1)
    } else {
        steps_used as u64
    };
    if vm.charge_runtime_fuel(charge).is_err() || host_exhausted {
        if host_exhausted && vm.nested_rust_depth > 0 {
            vm.overdraw_exceeded = true;
        }
        vm.mark_budget_exceeded();
        return Err(vm.make_range_error("execution budget exceeded"));
    }
    match res {
        Ok(m) => Ok(m),
        Err(RegExpError::Syntax(s)) => Err(vm.make_syntax_error(&s)),
        Err(RegExpError::BudgetExceeded | RegExpError::StackOverflow) => {
            Err(vm.make_range_error("RegExp execution budget exceeded"))
        }
    }
}

fn exec_all_flat_on_str(
    vm: &mut Vm,
    compiled: &CompiledRegExp,
    str_ptr: HeapPtr32,
    global: bool,
) -> Result<FlatMatches, Value> {
    let avail = vm.available_fuel();
    let host_bounded = avail != u64::MAX && avail <= MAX_BACKTRACK_STEPS as u64;
    let step_budget = if avail == u64::MAX {
        MAX_BACKTRACK_STEPS
    } else {
        avail.min(MAX_BACKTRACK_STEPS as u64) as usize
    };
    let mut scratch = vm.regexp_scratch.take().unwrap_or_default();
    let (res, steps_used) = {
        let (raw, is_two_byte) = unsafe {
            let (r, tb, _, _) = string_parts(&vm.heap, str_ptr);
            (r, tb)
        };
        let input = if is_two_byte {
            RegExpInput::Utf16(raw)
        } else {
            RegExpInput::Latin1(raw)
        };
        compiled.exec_all_flat_budgeted_with_scratch(input, global, step_budget, &mut scratch)
    };
    vm.regexp_scratch = Some(scratch);
    let host_exhausted = matches!(res, Err(RegExpError::BudgetExceeded)) && host_bounded;
    let charge = if host_exhausted {
        (steps_used as u64).saturating_add(1)
    } else {
        steps_used as u64
    };
    if vm.charge_runtime_fuel(charge).is_err() || host_exhausted {
        if host_exhausted && vm.nested_rust_depth > 0 {
            vm.overdraw_exceeded = true;
        }
        vm.mark_budget_exceeded();
        return Err(vm.make_range_error("execution budget exceeded"));
    }
    match res {
        Ok(flat) => Ok(flat),
        Err(RegExpError::Syntax(s)) => Err(vm.make_syntax_error(&s)),
        Err(RegExpError::BudgetExceeded | RegExpError::StackOverflow) => {
            Err(vm.make_range_error("RegExp execution budget exceeded"))
        }
    }
}

fn build_match_array(
    vm: &mut Vm,
    compiled_id: u32,
    str_ptr: HeapPtr32,
    m: &RegExpMatch,
) -> Result<Value, Value> {
    let (cflags, has_named) = {
        let c = vm.regexps.get(compiled_id).unwrap();
        (c.flags, !c.named_groups.is_empty())
    };
    if (cflags & FLAG_D) == 0
        && !has_named
        && let Some(v) = crate::regexp_es2024::try_build_match_array_nursery(vm, str_ptr, m)
    {
        return Ok(v);
    }

    let saved = vm.roots.handles.len();
    vm.push_root(Value::from_string(str_ptr));

    let arr = alloc_array(vm, m.captures.len(), ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    vm.push_root(Value::from_object(arr));

    for (i, cap) in m.captures.iter().enumerate() {
        let s_live = vm.root_at(saved).as_ptr().unwrap();
        let val = match cap {
            Some((s, e)) => slice_heap_string(vm, s_live, *s, *e)?,
            None => Value::UNDEFINED,
        };
        let sv = if let Some(sp) = val.as_ptr() {
            SmallValue::from_string(sp)
        } else {
            SmallValue::UNDEFINED
        };
        let arr_live = vm.root_at(saved + 1).as_ptr().unwrap();
        let st = unsafe {
            let ac = vm.heap.ptr_to_raw(arr_live) as *mut ibex_heap::ArrayCell;
            let st = (*ac).storage;
            let sv_cell = vm.heap.ptr_to_raw(st) as *mut ibex_heap::SmallValueArrayCell;
            let dst = (sv_cell as *mut u8).add(core::mem::size_of::<ibex_heap::SmallValueArrayCell>())
                as *mut SmallValue;
            *dst.add(i) = sv;
            (*sv_cell).len = (i + 1) as u32;
            (*ac).header.extra = (i + 1) as u32;
            st
        };
        if !vm.heap.is_nursery(st) {
            vm.heap.write_barrier_sv(st, sv);
        }
    }
    let groups_val = if !has_named {
        Value::UNDEFINED
    } else {
        let compiled = vm.regexps.get(compiled_id).unwrap().clone();
        let gobj = alloc_object_with_proto(vm, HeapPtr32::NULL, compiled.named_groups.len().min(16) as u16)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let g_slot = vm.push_root(Value::from_object(gobj));
        for (gname, gidx) in &compiled.named_groups {
            let s_cur = vm.root_at(saved).as_ptr().unwrap();
            let gval = match m.captures.get(*gidx).copied().flatten() {
                Some((s, e)) => slice_heap_string(vm, s_cur, s, e)?,
                None => Value::UNDEFINED,
            };
            let g_live = vm.root_at(g_slot).as_ptr().unwrap();
            let ga = vm.roots.atoms.intern(gname);
            put_own_prop_unchecked(vm, g_live, ga, gval)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
        }
        vm.root_at(g_slot)
    };
    let s_live = vm.root_at(saved).as_ptr().unwrap();
    let props_obj = crate::iter_ops::alloc_match_props_obj(vm, m.start, s_live, groups_val)?;
    let p_root = vm.push_root(Value::from_object(props_obj));

    if (cflags & FLAG_D) != 0 {
        let ind_arr = alloc_array(vm, m.captures.len(), ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let ind_root = vm.push_root(Value::from_object(ind_arr));
        for cap in m.captures.iter() {
            let entry = match cap {
                Some((s, e)) => {
                    let pair = alloc_array(vm, 2, ElementsKind::PackedDouble)
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                    let pr = vm.push_root(Value::from_object(pair));
                    array_push(vm, vm.root_at(pr).as_ptr().unwrap(), Value::from_f64(*s as f64))
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                    array_push(vm, vm.root_at(pr).as_ptr().unwrap(), Value::from_f64(*e as f64))
                        .map_err(|_| vm.make_range_error("Out of memory"))?;
                    let v = vm.root_at(pr);
                    vm.pop_roots(pr);
                    v
                }
                None => Value::UNDEFINED,
            };
            array_push(vm, vm.root_at(ind_root).as_ptr().unwrap(), entry)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
        }
        // ES2024 §22.2.7.2 MakeMatchIndicesIndexPairArray: set `indices.groups`
        let ind_groups = if !has_named {
            Value::UNDEFINED
        } else {
            let compiled = vm.regexps.get(compiled_id).unwrap().clone();
            let ig = alloc_object_with_proto(vm, HeapPtr32::NULL, compiled.named_groups.len().min(16) as u16)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let ig_slot = vm.push_root(Value::from_object(ig));
            for (gname, gidx) in &compiled.named_groups {
                let gv = match m.captures.get(*gidx).copied().flatten() {
                    Some((s, e)) => {
                        let pair = alloc_array(vm, 2, ElementsKind::PackedDouble)
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        let pr = vm.push_root(Value::from_object(pair));
                        array_push(vm, vm.root_at(pr).as_ptr().unwrap(), Value::from_f64(s as f64))
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        array_push(vm, vm.root_at(pr).as_ptr().unwrap(), Value::from_f64(e as f64))
                            .map_err(|_| vm.make_range_error("Out of memory"))?;
                        let v = vm.root_at(pr);
                        vm.pop_roots(pr);
                        v
                    }
                    None => Value::UNDEFINED,
                };
                let ga = vm.roots.atoms.intern(gname);
                let ig_live = vm.root_at(ig_slot).as_ptr().unwrap();
                put_own_prop_unchecked(vm, ig_live, ga, gv)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            let out_ig = vm.root_at(ig_slot);
            vm.pop_roots(ig_slot);
            out_ig
        };
        let ig_r = vm.push_root(ind_groups);
        let a_groups = vm.roots.atoms.intern("groups");
        let ind_ptr = vm.root_at(ind_root).as_ptr().unwrap();
        let ind_props = crate::object::ensure_aux_props(vm, ind_ptr)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        if !ind_props.is_null() {
            put_own_prop_unchecked(vm, ind_props, a_groups, vm.root_at(ig_r))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
        }
        vm.pop_roots(ig_r);

        let ind_atom = vm.roots.atoms.intern("indices");
        let p_live = vm.root_at(p_root).as_ptr().unwrap();
        let ind_val = vm.root_at(ind_root);
        put_own_prop_unchecked(vm, p_live, ind_atom, ind_val)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    }

    let arr_final = vm.root_at(saved + 1).as_ptr().unwrap();
    let p_final = vm.root_at(p_root).as_ptr().unwrap();
    unsafe {
        let ac = vm.heap.ptr_to_raw(arr_final) as *mut ibex_heap::ArrayCell;
        (*ac).props = p_final;
    }
    vm.heap.write_barrier_ptr(arr_final, p_final);
    vm.pop_roots(saved);
    Ok(Value::from_object(arr_final))
}

fn to_length(vm: &mut Vm, val: Value) -> usize {
    let n = value_to_number(vm, val);
    if n.is_nan() || n <= 0.0 {
        0
    } else if n.is_infinite() {
        usize::MAX
    } else {
        (n.trunc() as u64).min(usize::MAX as u64) as usize
    }
}

/// Builtin `new RegExp(pattern, flags)` / `RegExp(pattern, flags)`.
pub fn builtin_regexp_ctor(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let p = args.first().copied().unwrap_or(Value::UNDEFINED);
    let f = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    // Zero-alloc fast path for RegExp literals (`new RegExp(asciiStr, asciiFlags)`):
    // direct-mapped 64-entry pointer cache skips flag parsing, hashing, and string re-alloc.
    if p.is_string() && (f.is_undefined() || f.is_string()) {
        let p_ptr = p.as_ptr().unwrap();
        let f_ptr = if f.is_string() { f.as_ptr().unwrap() } else { HeapPtr32::NULL };
        if let Some((compiled_id, flags)) = crate::iter_ops::resolve_regexp_lit_cached(vm, p_ptr, f_ptr)? {
            let saved = vm.push_root(p);
            let f_root = vm.push_root(f);
            let ptr = vm
                .alloc_gc(core::mem::size_of::<RegExpCell>())
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let src_live = vm.root_at(saved).as_ptr().unwrap();
            let f_live = vm.root_at(f_root);
            let f_live_ptr = if f_live.is_string() { f_live.as_ptr().unwrap() } else { HeapPtr32::NULL };
            vm.pop_roots(saved);
            crate::object_fast::record_regexp_ctor_cache(vm, src_live, f_live_ptr, src_live, compiled_id, flags);
            let proto = vm.roots.intrinsics.regexp_proto;
            unsafe {
                let cell = vm.heap.ptr_to_raw(ptr) as *mut RegExpCell;
                (*cell).header = CellHeader::new(CellKind::RegExp, 0, 0, compiled_id);
                (*cell).proto = proto;
                (*cell).source = src_live;
                (*cell).flags = flags;
                (*cell).last_index = SmallValue::from_smi(0).unwrap();
                (*cell).props = HeapPtr32::NULL;
                (*cell).pad = 0;
            }
            return Ok(Value::from_object(ptr));
        }
    }
    crate::regexp_es2024::builtin_regexp_ctor_slow(vm, p, f, false)
}

/// Core `RegExpBuiltinExec`: updates `lastIndex` per ECMA-262 §22.2.5.2.2 (zero `Arc::clone`).
pub fn regexp_builtin_exec(
    vm: &mut Vm,
    re_ptr: HeapPtr32,
    str_ptr: HeapPtr32,
) -> Result<Option<(u32, RegExpMatch)>, Value> {
    let saved = vm.roots.handles.len();
    vm.push_root(Value::from_object(re_ptr));
    vm.push_root(Value::from_string(str_ptr));

    let (compiled_id, cflags, props_null, sv) = unsafe {
        let cell = &*(vm.heap.ptr_to_raw(re_ptr) as *const RegExpCell);
        (cell.header.extra, cell.flags, cell.props.is_null(), cell.last_index)
    };
    let global_or_sticky = (cflags & (FLAG_G | FLAG_Y)) != 0;
    let last_idx = if props_null && let Some(smi) = sv.as_smi() {
        if global_or_sticky {
            smi.max(0) as usize
        } else {
            0
        }
    } else {
        let a_li = vm.roots.atoms.intern("lastIndex");
        let re_v = vm.root_at(saved);
        let li_v = crate::object::get_prop_result(vm, re_v, a_li, None)
            .inspect_err(|_| vm.pop_roots(saved))?;
        let li_n = crate::coerce::to_number(vm, li_v).inspect_err(|_| vm.pop_roots(saved))?;
        let li = if li_n.is_nan() || li_n <= 0.0 {
            0usize
        } else if li_n.is_infinite() {
            usize::MAX
        } else {
            (li_n.trunc() as u64).min(usize::MAX as u64) as usize
        };
        if global_or_sticky { li } else { 0 }
    };

    let s_live = vm.root_at(saved + 1).as_ptr().unwrap();
    let compiled_ptr = Arc::as_ptr(vm.regexps.get(compiled_id).unwrap());
    let res = exec_compiled_on_str(vm, unsafe { &*compiled_ptr }, s_live, last_idx)
        .inspect_err(|_| vm.pop_roots(saved))?;
    let re_live = vm.root_at(saved).as_ptr().unwrap();
    let write_li = |vm: &mut Vm, re_p: HeapPtr32, new_li: f64| -> Result<(), Value> {
        let (p_null, frozen) = unsafe {
            let c = &*(vm.heap.ptr_to_raw(re_p) as *const RegExpCell);
            (c.props.is_null(), c.header.is_frozen_cell())
        };
        if frozen {
            return Err(vm.make_type_error("Cannot assign to read only property 'lastIndex'"));
        }
        if p_null {
            set_regexp_last_index(vm, re_p, Value::from_f64(new_li))
                .map_err(|_| vm.make_range_error("Out of memory"))
        } else {
            let a_li = vm.roots.atoms.intern("lastIndex");
            crate::object::put_prop_with_ic(vm, Value::from_object(re_p), a_li, Value::from_f64(new_li), None)
        }
    };

    match res {
        Some(m) => {
            if global_or_sticky {
                write_li(vm, re_live, m.end as f64).inspect_err(|_| vm.pop_roots(saved))?;
            }
            vm.pop_roots(saved);
            Ok(Some((compiled_id, m)))
        }
        None => {
            if global_or_sticky {
                write_li(vm, re_live, 0.0).inspect_err(|_| vm.pop_roots(saved))?;
            }
            vm.pop_roots(saved);
            Ok(None)
        }
    }
}

/// `RegExp.prototype.exec(str)`
pub fn builtin_regexp_exec(vm: &mut Vm, this: Value, args: &[Value]) -> Result<Value, Value> {
    if !is_regexp(vm, this) {
        return Err(vm.make_type_error("RegExp.prototype.exec called on non-RegExp"));
    }
    let saved = vm.push_root(this);
    let s = args.first().copied().unwrap_or(Value::UNDEFINED);
    let str_ptr = match ensure_str_ptr(vm, s) {
        Ok(p) => p,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    vm.push_root(Value::from_string(str_ptr));
    let re_live = vm.root_at(saved).as_ptr().unwrap();
    let str_live = vm.root_at(saved + 1).as_ptr().unwrap();
    let result = match regexp_builtin_exec(vm, re_live, str_live) {
        Ok(Some((cid, m))) => {
            let s2 = vm.root_at(saved + 1).as_ptr().unwrap();
            build_match_array(vm, cid, s2, &m)
        }
        Ok(None) => Ok(Value::NULL),
        Err(e) => Err(e),
    };
    vm.pop_roots(saved);
    finish_regexp_builtin(vm, result)
}

/// `RegExp.prototype.test(str)` — zero-allocation path reusing `vm.regexp_scratch` (zero `Arc::clone`).
pub fn builtin_regexp_test(vm: &mut Vm, this: Value, args: &[Value]) -> Result<Value, Value> {
    if !this.is_object() {
        return Err(vm.make_type_error("RegExp.prototype.test called on non-object"));
    }
    // ES2024 §22.2.6.13: coerce `string = ToString(S)` BEFORE resolving `RegExpExec(R, string)`
    // so mutations to `this.exec`, `this.lastIndex`, or `RegExp.prototype` during coercion are observed.
    let saved = vm.push_root(this);
    let s = args.first().copied().unwrap_or(Value::UNDEFINED);
    let str_ptr = match ensure_str_ptr(vm, s) {
        Ok(p) => p,
        Err(e) => {
            vm.pop_roots(saved);
            return Err(e);
        }
    };
    vm.push_root(Value::from_string(str_ptr));
    let t_live = vm.root_at(saved);
    let fast = is_regexp(vm, t_live)
        && {
            let p = t_live.as_ptr().unwrap();
            let c = unsafe { &*(vm.heap.ptr_to_raw(p) as *const RegExpCell) };
            !c.header.is_frozen_cell()
                && c.props.is_null()
                && c.last_index.as_smi().is_some()
                && c.proto == vm.roots.intrinsics.regexp_proto
        }
        && crate::regexp_es2024::refresh_regexp_proto_clean_epoch(vm);
    if !fast {
        let t_live = vm.root_at(saved);
        let s_live = vm.root_at(saved + 1);
        let m = crate::regexp_es2024::regexp_exec(vm, t_live, s_live)
            .inspect_err(|_| vm.pop_roots(saved))?;
        vm.pop_roots(saved);
        return Ok(Value::from_bool(!m.is_null()));
    }
    let re_ptr = vm.root_at(saved).as_ptr().unwrap();
    let str_live = vm.root_at(saved + 1).as_ptr().unwrap();
    let (compiled_id, cflags) = unsafe {
        let cell = &*(vm.heap.ptr_to_raw(re_ptr) as *const RegExpCell);
        (cell.header.extra, cell.flags)
    };
    let global_or_sticky = (cflags & (FLAG_G | FLAG_Y)) != 0;
    let last_idx = if global_or_sticky {
        let sv = unsafe { (*(vm.heap.ptr_to_raw(re_ptr) as *const RegExpCell)).last_index };
        let v = vm.unpack_small_value(sv);
        to_length(vm, v)
    } else {
        0
    };
    let avail = vm.available_fuel();
    let host_bounded = avail != u64::MAX && avail <= MAX_BACKTRACK_STEPS as u64;
    let step_budget = if avail == u64::MAX {
        MAX_BACKTRACK_STEPS
    } else {
        avail.min(MAX_BACKTRACK_STEPS as u64) as usize
    };
    let compiled_ptr = Arc::as_ptr(vm.regexps.get(compiled_id).unwrap());
    let mut scratch = vm.regexp_scratch.take().unwrap_or_default();
    let (res, steps_used) = {
        let (raw, is_two_byte) = unsafe {
            let (r, tb, _, _) = string_parts(&vm.heap, str_live);
            (r, tb)
        };
        let input = if is_two_byte {
            RegExpInput::Utf16(raw)
        } else {
            RegExpInput::Latin1(raw)
        };
        unsafe { (*compiled_ptr).test_at_budgeted_with_scratch(input, last_idx, step_budget, &mut scratch) }
    };
    vm.regexp_scratch = Some(scratch);
    let host_exhausted = matches!(res, Err(RegExpError::BudgetExceeded)) && host_bounded;
    let charge = if host_exhausted {
        (steps_used as u64).saturating_add(1)
    } else {
        steps_used as u64
    };
    if vm.charge_runtime_fuel(charge).is_err() || host_exhausted {
        if host_exhausted && vm.nested_rust_depth > 0 {
            vm.overdraw_exceeded = true;
        }
        vm.mark_budget_exceeded();
        vm.pop_roots(saved);
        let e = vm.make_range_error("execution budget exceeded");
        return finish_regexp_builtin(vm, Err(e));
    }
    let re_live = vm.root_at(saved).as_ptr().unwrap();
    let out = match res {
        Ok(Some(end)) => {
            if global_or_sticky && set_regexp_last_index(vm, re_live, Value::from_f64(end as f64)).is_err() {
                Err(vm.make_range_error("Out of memory"))
            } else {
                Ok(Value::TRUE)
            }
        }
        Ok(None) => {
            if global_or_sticky && set_regexp_last_index(vm, re_live, Value::from_f64(0.0)).is_err() {
                Err(vm.make_range_error("Out of memory"))
            } else {
                Ok(Value::FALSE)
            }
        }
        Err(RegExpError::Syntax(s)) => Err(vm.make_syntax_error(&s)),
        Err(RegExpError::BudgetExceeded | RegExpError::StackOverflow) => {
            Err(vm.make_range_error("RegExp execution budget exceeded"))
        }
    };
    vm.pop_roots(saved);
    finish_regexp_builtin(vm, out)
}

/// `RegExp.prototype.toString()`
pub fn builtin_regexp_to_string(vm: &mut Vm, this: Value) -> Result<Value, Value> {
    if !is_regexp(vm, this) {
        return Err(vm.make_type_error("RegExp.prototype.toString called on non-RegExp"));
    }
    let ptr = this.as_ptr().unwrap();
    let (src_ptr, flags) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(ptr) as *const RegExpCell);
        (c.source, c.flags)
    };
    let s = unsafe { heap_string_to_rust(&vm.heap, src_ptr) };
    let out = format!("/{}/{}", s, flags_to_string(flags));
    let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(p))
}

fn ensure_str_ptr(vm: &mut Vm, val: Value) -> Result<HeapPtr32, Value> {
    if val.is_string() {
        Ok(val.as_ptr().unwrap())
    } else {
        let s = crate::coerce::to_string_val(vm, val)?;
        vm.alloc_str(&s).map_err(|_| vm.make_range_error("Out of memory"))
    }
}

fn advance_str_index(vm: &Vm, str_ptr: HeapPtr32, idx: usize, unicode: bool) -> usize {
    let (raw, tb) = unsafe {
        let (r, tb, _, _) = string_parts(&vm.heap, str_ptr);
        (r, tb)
    };
    let inp = if tb {
        RegExpInput::Utf16(raw)
    } else {
        RegExpInput::Latin1(raw)
    };
    inp.advance_index(idx, unicode)
}

/// `String.prototype.match(regexp)`
pub fn string_match_regexp(vm: &mut Vm, this: Value, arg: Value) -> Result<Value, Value> {
    let saved = vm.roots.handles.len();
    vm.push_root(arg);
    let str_ptr = ensure_str_ptr(vm, this)?;
    let arg_live = vm.root_at(saved);
    vm.set_root(saved, Value::from_string(str_ptr));
    let re_val = if is_regexp(vm, arg_live) {
        arg_live
    } else {
        let pat = if arg_live.is_undefined() {
            String::new()
        } else {
            vm.format_value(arg_live)
        };
        alloc_regexp(vm, &pat, "")?
    };
    vm.push_root(re_val);

    let re_ptr = vm.root_at(saved + 1).as_ptr().unwrap();
    let rflags = unsafe { (*(vm.heap.ptr_to_raw(re_ptr) as *const RegExpCell)).flags };
    if (rflags & FLAG_G) == 0 {
        let s_live = vm.root_at(saved).as_ptr().unwrap();
        let res = match regexp_builtin_exec(vm, re_ptr, s_live) {
            Ok(Some((cid, m))) => {
                let s2 = vm.root_at(saved).as_ptr().unwrap();
                build_match_array(vm, cid, s2, &m)
            }
            Ok(None) => Ok(Value::NULL),
            Err(e) => Err(e),
        };
        vm.pop_roots(saved);
        return finish_regexp_builtin(vm, res);
    }
    let compiled = get_compiled(vm, re_ptr);

    // Global match: collect all match spans in one zero-alloc pass under VM fuel.
    let s_live = vm.root_at(saved).as_ptr().unwrap();
    let flat = match exec_all_flat_on_str(vm, &compiled, s_live, true) {
        Ok(f) => f,
        Err(e) => {
            vm.pop_roots(saved);
            return finish_regexp_builtin(vm, Err(e));
        }
    };
    let re_live = vm.root_at(saved + 1).as_ptr().unwrap();
    if unsafe { (*(vm.heap.ptr_to_raw(re_live) as *const RegExpCell)).header.is_frozen_cell() } {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("Cannot assign to read only property 'lastIndex'"));
    }
    set_regexp_last_index(vm, re_live, Value::from_f64(0.0))
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    if flat.is_empty() {
        vm.pop_roots(saved);
        return Ok(Value::NULL);
    }
    let arr = alloc_array(vm, flat.len(), ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let arr_root = vm.push_root(Value::from_object(arr));
    for mi in 0..flat.len() {
        let (s, e) = flat.match_span(mi);
        let s_live = vm.root_at(saved).as_ptr().unwrap();
        let sub = slice_heap_string(vm, s_live, s, e)?;
        array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), sub)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    }
    let out = vm.root_at(arr_root);
    vm.pop_roots(saved);
    Ok(out)
}

/// `String.prototype.matchAll(regexp)` — returns a lazy `RegExpStringIterator` with `.next()`
/// and `[Symbol.iterator]()`, producing one match per step with terminal exhausted state.
pub fn string_match_all_regexp(vm: &mut Vm, this: Value, arg: Value) -> Result<Value, Value> {
    crate::regexp_es2024::builtin_string_match_all(vm, this, arg)
}

/// `String.prototype.search(regexp)`
pub fn string_search_regexp(vm: &mut Vm, this: Value, arg: Value) -> Result<Value, Value> {
    let saved = vm.roots.handles.len();
    vm.push_root(arg);
    let str_ptr = ensure_str_ptr(vm, this)?;
    let arg_live = vm.root_at(saved);
    vm.set_root(saved, Value::from_string(str_ptr));
    let re_val = if is_regexp(vm, arg_live) {
        arg_live
    } else {
        let pat = if arg_live.is_undefined() {
            String::new()
        } else {
            vm.format_value(arg_live)
        };
        alloc_regexp(vm, &pat, "")?
    };
    vm.push_root(re_val);

    let re_ptr = vm.root_at(saved + 1).as_ptr().unwrap();
    let compiled = get_compiled(vm, re_ptr);
    let s_live = vm.root_at(saved).as_ptr().unwrap();
    let res = exec_compiled_on_str(vm, &compiled, s_live, 0).map(|opt| {
        Value::from_f64(match opt {
            Some(m) => m.start as f64,
            None => -1.0,
        })
    });
    vm.pop_roots(saved);
    finish_regexp_builtin(vm, res)
}

fn expand_replacement(
    template: &str,
    full_str: &str,
    compiled: &CompiledRegExp,
    m: &RegExpMatch,
    unit_to_byte: &[usize],
) -> String {
    let mut out = String::with_capacity(template.len() + 16);
    let bytes = template.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'$' || i + 1 >= bytes.len() {
            let ch = template[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
            continue;
        }
        match bytes[i + 1] {
            b'$' => {
                out.push('$');
                i += 2;
            }
            b'&' => {
                out.push_str(&full_str[unit_to_byte[m.start]..unit_to_byte[m.end]]);
                i += 2;
            }
            b'`' => {
                out.push_str(&full_str[..unit_to_byte[m.start]]);
                i += 2;
            }
            b'\'' => {
                out.push_str(&full_str[unit_to_byte[m.end]..]);
                i += 2;
            }
            b'<' => {
                if !compiled.named_groups.is_empty()
                    && let Some(rel) = template[i + 2..].find('>')
                {
                    let gname = &template[i + 2..i + 2 + rel];
                    if let Some(&(_, gidx)) = compiled.named_groups.iter().find(|(n, _)| n == gname)
                        && let Some((s, e)) = m.captures.get(gidx).copied().flatten()
                    {
                        out.push_str(&full_str[unit_to_byte[s]..unit_to_byte[e]]);
                    }
                    i += 2 + rel + 1;
                } else {
                    out.push('$');
                    i += 1;
                }
            }
            b'0'..=b'9' => {
                let d1 = (bytes[i + 1] - b'0') as usize;
                let (idx, adv) = if i + 2 < bytes.len() && bytes[i + 2].is_ascii_digit() {
                    let d2 = d1 * 10 + (bytes[i + 2] - b'0') as usize;
                    if d2 >= 1 && d2 < m.captures.len() {
                        (d2, 3)
                    } else if d1 >= 1 && d1 < m.captures.len() {
                        (d1, 2)
                    } else {
                        (0, 2)
                    }
                } else if d1 >= 1 && d1 < m.captures.len() {
                    (d1, 2)
                } else {
                    (0, 2)
                };
                if idx > 0 {
                    if let Some((s, e)) = m.captures[idx] {
                        out.push_str(&full_str[unit_to_byte[s]..unit_to_byte[e]]);
                    }
                } else {
                    out.push_str(&template[i..i + adv]);
                }
                i += adv;
            }
            _ => {
                out.push('$');
                i += 1;
            }
        }
    }
    out
}

fn build_unit_to_byte(s: &str) -> Vec<usize> {
    let mut map = Vec::with_capacity(s.len() + 1);
    for (byte_idx, ch) in s.char_indices() {
        for _ in 0..ch.len_utf16() {
            map.push(byte_idx);
        }
    }
    map.push(s.len());
    map
}

use crate::proxy::is_callable;

/// `String.prototype.replace(regexp, replacer)` (also used by `replaceAll`).
pub fn string_replace_regexp(
    vm: &mut Vm,
    this: Value,
    re_val: Value,
    replacer: Value,
    require_global: bool,
) -> Result<Value, Value> {
    let saved = vm.roots.handles.len();
    vm.push_root(Value::UNDEFINED); // placeholder for str_ptr
    vm.push_root(re_val);
    vm.push_root(replacer);
    let str_ptr = ensure_str_ptr(vm, this)?;
    vm.set_root(saved, Value::from_string(str_ptr));

    let re_ptr = vm.root_at(saved + 1).as_ptr().unwrap();
    let compiled = get_compiled(vm, re_ptr);
    let global = (compiled.flags & FLAG_G) != 0;
    if require_global && !global {
        vm.pop_roots(saved);
        return Err(vm.make_type_error("String.prototype.replaceAll called with a non-global RegExp"));
    }
    let sticky = (compiled.flags & FLAG_Y) != 0;
    let flat = if !global && sticky {
        let start_sv = unsafe { (*(vm.heap.ptr_to_raw(re_ptr) as *const RegExpCell)).last_index };
        let start_pos = to_length(vm, vm.unpack_small_value(start_sv));
        let s_live = vm.root_at(saved).as_ptr().unwrap();
        let m_opt = match exec_compiled_on_str(vm, &compiled, s_live, start_pos) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return finish_regexp_builtin(vm, Err(e));
            }
        };
        let re_live = vm.root_at(saved + 1).as_ptr().unwrap();
        if unsafe { (*(vm.heap.ptr_to_raw(re_live) as *const RegExpCell)).header.is_frozen_cell() } {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("Cannot assign to read only property 'lastIndex'"));
        }
        let new_li = m_opt.as_ref().map_or(0, |m| m.end);
        set_regexp_last_index(vm, re_live, Value::from_f64(new_li as f64))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let mut caps = Vec::new();
        if let Some(m) = m_opt {
            for &cap in m.captures.iter() {
                match cap {
                    Some((s, e)) => {
                        caps.push(s);
                        caps.push(e);
                    }
                    None => {
                        caps.push(usize::MAX);
                        caps.push(usize::MAX);
                    }
                }
            }
        }
        FlatMatches {
            num_captures: compiled.num_captures,
            caps,
        }
    } else {
        let s_live = vm.root_at(saved).as_ptr().unwrap();
        match exec_all_flat_on_str(vm, &compiled, s_live, global) {
            Ok(f) => f,
            Err(e) => {
                vm.pop_roots(saved);
                return finish_regexp_builtin(vm, Err(e));
            }
        }
    };
    if global {
        let re_live = vm.root_at(saved + 1).as_ptr().unwrap();
        if unsafe { (*(vm.heap.ptr_to_raw(re_live) as *const RegExpCell)).header.is_frozen_cell() } {
            vm.pop_roots(saved);
            return Err(vm.make_type_error("Cannot assign to read only property 'lastIndex'"));
        }
        set_regexp_last_index(vm, re_live, Value::from_f64(0.0))
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    }
    if flat.is_empty() {
        let orig = vm.root_at(saved);
        vm.pop_roots(saved);
        return Ok(orig);
    }

    let repl_is_fn = is_callable(vm, vm.root_at(saved + 2));
    let repl_str = if repl_is_fn {
        String::new()
    } else {
        vm.format_value(vm.root_at(saved + 2))
    };

    // Zero-copy Latin-1 and UTF-16 fast paths (no UTF-8 conversion, no unit_to_byte, no per-match String!)
    if !repl_is_fn && repl_str.is_ascii() {
        let s_live = vm.root_at(saved).as_ptr().unwrap();
        let (is_two_byte, out_buf) = {
            let (raw, tb, _, _) = unsafe { string_parts(&vm.heap, s_live) };
            let rbytes = repl_str.as_bytes();
            let n_matches = flat.len();
            if !tb {
                let mut out = Vec::with_capacity(raw.len() + n_matches * rbytes.len());
                let mut last_end = 0usize;
                for mi in 0..n_matches {
                    let (ms, me) = flat.match_span(mi);
                    out.extend_from_slice(&raw[last_end..ms]);
                    expand_replacement_latin1_flat(rbytes, raw, &compiled, &flat, mi, &mut out);
                    last_end = me;
                }
                out.extend_from_slice(&raw[last_end..]);
                (false, out)
            } else {
                let mut out = Vec::with_capacity(raw.len() + n_matches * rbytes.len() * 2);
                let mut last_end = 0usize;
                for mi in 0..n_matches {
                    let (ms, me) = flat.match_span(mi);
                    out.extend_from_slice(&raw[last_end * 2..ms * 2]);
                    expand_replacement_utf16_flat(rbytes, raw, &compiled, &flat, mi, &mut out);
                    last_end = me;
                }
                out.extend_from_slice(&raw[last_end * 2..]);
                (true, out)
            }
        };
        let p = if !is_two_byte {
            vm.alloc_ascii_fast(&out_buf)
        } else {
            vm.alloc_utf16_raw(out_buf)
        }
        .map_err(|_| vm.make_range_error("Out of memory"))?;
        vm.pop_roots(saved);
        return Ok(Value::from_string(p));
    }

    let full_str = unsafe { heap_string_to_rust(&vm.heap, vm.root_at(saved).as_ptr().unwrap()) };
    let u2b = build_unit_to_byte(&full_str);

    let mut out = String::with_capacity(full_str.len() + 32);
    let mut last_end = 0usize;
    for mi in 0..flat.len() {
        let (ms, me) = flat.match_span(mi);
        out.push_str(&full_str[u2b[last_end]..u2b[ms]]);
        let captures = CaptureSlots::from_iter_exact((0..flat.num_captures).map(|g| flat.capture(mi, g)));
        let m = RegExpMatch {
            start: ms,
            end: me,
            captures,
        };
        if repl_is_fn {
            let arg_base = vm.roots.handles.len();
            for cap in m.captures.iter() {
                let s_live = vm.root_at(saved).as_ptr().unwrap();
                let v = match cap {
                    Some((s, e)) => slice_heap_string(vm, s_live, *s, *e)?,
                    None => Value::UNDEFINED,
                };
                vm.push_root(v);
            }
            let n_args = m.captures.len() + 2;
            let cb = vm.root_at(saved + 2);
            let res = if n_args <= 16 {
                let mut stack_args = [Value::UNDEFINED; 16];
                for (ci, slot) in stack_args.iter_mut().enumerate().take(m.captures.len()) {
                    *slot = vm.root_at(arg_base + ci);
                }
                stack_args[m.captures.len()] = Value::from_f64(m.start as f64);
                stack_args[m.captures.len() + 1] = vm.root_at(saved);
                vm.call_value(cb, Value::UNDEFINED, &stack_args[..n_args])
            } else {
                let mut call_args = Vec::with_capacity(n_args);
                for ci in 0..m.captures.len() {
                    call_args.push(vm.root_at(arg_base + ci));
                }
                call_args.push(Value::from_f64(m.start as f64));
                call_args.push(vm.root_at(saved));
                vm.call_value(cb, Value::UNDEFINED, &call_args)
            };
            vm.pop_roots(arg_base);
            let res = match res {
                Ok(v) => v,
                Err(e) => {
                    vm.pop_roots(saved);
                    return finish_regexp_builtin(vm, Err(e));
                }
            };
            let res_str = if res.is_string() {
                unsafe { heap_string_to_rust(&vm.heap, res.as_ptr().unwrap()) }
            } else {
                match crate::coerce::to_string_val(vm, res) {
                    Ok(s) => s,
                    Err(e) => {
                        vm.pop_roots(saved);
                        return Err(e);
                    }
                }
            };
            out.push_str(&res_str);
        } else {
            out.push_str(&expand_replacement(&repl_str, &full_str, &compiled, &m, &u2b));
        }
        last_end = me;
    }
    out.push_str(&full_str[u2b[last_end]..]);
    let p = vm.alloc_str(&out).map_err(|_| vm.make_range_error("Out of memory"))?;
    vm.pop_roots(saved);
    Ok(Value::from_string(p))
}

fn expand_replacement_latin1_flat(
    template: &[u8],
    full: &[u8],
    compiled: &CompiledRegExp,
    flat: &FlatMatches,
    mi: usize,
    out: &mut Vec<u8>,
) {
    let (ms, me) = flat.match_span(mi);
    let ncaps = flat.num_captures;
    let mut i = 0;
    while i < template.len() {
        if template[i] != b'$' || i + 1 >= template.len() {
            let start = i;
            i += 1;
            while i < template.len() && template[i] != b'$' {
                i += 1;
            }
            out.extend_from_slice(&template[start..i]);
            continue;
        }
        match template[i + 1] {
            b'$' => {
                out.push(b'$');
                i += 2;
            }
            b'&' => {
                out.extend_from_slice(&full[ms..me]);
                i += 2;
            }
            b'`' => {
                out.extend_from_slice(&full[..ms]);
                i += 2;
            }
            b'\'' => {
                out.extend_from_slice(&full[me..]);
                i += 2;
            }
            b'<' => {
                if !compiled.named_groups.is_empty()
                    && let Some(rel) = template[i + 2..].iter().position(|&b| b == b'>')
                {
                    if let Ok(gname) = core::str::from_utf8(&template[i + 2..i + 2 + rel])
                        && let Some(&(_, gidx)) = compiled.named_groups.iter().find(|(n, _)| n == gname)
                        && let Some((s, e)) = flat.capture(mi, gidx)
                    {
                        out.extend_from_slice(&full[s..e]);
                    }
                    i += 2 + rel + 1;
                } else {
                    out.push(b'$');
                    i += 1;
                }
            }
            b'0'..=b'9' => {
                let d1 = (template[i + 1] - b'0') as usize;
                let (idx, adv) = if i + 2 < template.len() && template[i + 2].is_ascii_digit() {
                    let d2 = d1 * 10 + (template[i + 2] - b'0') as usize;
                    if d2 >= 1 && d2 < ncaps {
                        (d2, 3)
                    } else if d1 >= 1 && d1 < ncaps {
                        (d1, 2)
                    } else {
                        (0, 2)
                    }
                } else if d1 >= 1 && d1 < ncaps {
                    (d1, 2)
                } else {
                    (0, 2)
                };
                if idx > 0 {
                    if let Some((s, e)) = flat.capture(mi, idx) {
                        out.extend_from_slice(&full[s..e]);
                    }
                } else {
                    out.extend_from_slice(&template[i..i + adv]);
                }
                i += adv;
            }
            _ => {
                out.push(b'$');
                i += 1;
            }
        }
    }
}

#[inline]
fn push_ascii_as_utf16_le(out: &mut Vec<u8>, bytes: &[u8]) {
    let base = out.len();
    out.reserve(bytes.len() * 2);
    unsafe {
        let dst = out.as_mut_ptr().add(base);
        for (k, &b) in bytes.iter().enumerate() {
            *dst.add(k * 2) = b;
            *dst.add(k * 2 + 1) = 0;
        }
        out.set_len(base + bytes.len() * 2);
    }
}

fn expand_replacement_utf16_flat(
    template: &[u8],
    full_le: &[u8],
    compiled: &CompiledRegExp,
    flat: &FlatMatches,
    mi: usize,
    out: &mut Vec<u8>,
) {
    let (ms, me) = flat.match_span(mi);
    let ncaps = flat.num_captures;
    let mut i = 0;
    while i < template.len() {
        if template[i] != b'$' || i + 1 >= template.len() {
            let start = i;
            i += 1;
            while i < template.len() && template[i] != b'$' {
                i += 1;
            }
            push_ascii_as_utf16_le(out, &template[start..i]);
            continue;
        }
        match template[i + 1] {
            b'$' => {
                out.extend_from_slice(&[b'$', 0]);
                i += 2;
            }
            b'&' => {
                out.extend_from_slice(&full_le[ms * 2..me * 2]);
                i += 2;
            }
            b'`' => {
                out.extend_from_slice(&full_le[..ms * 2]);
                i += 2;
            }
            b'\'' => {
                out.extend_from_slice(&full_le[me * 2..]);
                i += 2;
            }
            b'<' => {
                if !compiled.named_groups.is_empty()
                    && let Some(rel) = template[i + 2..].iter().position(|&b| b == b'>')
                {
                    if let Ok(gname) = core::str::from_utf8(&template[i + 2..i + 2 + rel])
                        && let Some(&(_, gidx)) = compiled.named_groups.iter().find(|(n, _)| n == gname)
                        && let Some((s, e)) = flat.capture(mi, gidx)
                    {
                        out.extend_from_slice(&full_le[s * 2..e * 2]);
                    }
                    i += 2 + rel + 1;
                } else {
                    out.extend_from_slice(&[b'$', 0]);
                    i += 1;
                }
            }
            b'0'..=b'9' => {
                let d1 = (template[i + 1] - b'0') as usize;
                let (idx, adv) = if i + 2 < template.len() && template[i + 2].is_ascii_digit() {
                    let d2 = d1 * 10 + (template[i + 2] - b'0') as usize;
                    if d2 >= 1 && d2 < ncaps {
                        (d2, 3)
                    } else if d1 >= 1 && d1 < ncaps {
                        (d1, 2)
                    } else {
                        (0, 2)
                    }
                } else if d1 >= 1 && d1 < ncaps {
                    (d1, 2)
                } else {
                    (0, 2)
                };
                if idx > 0 {
                    if let Some((s, e)) = flat.capture(mi, idx) {
                        out.extend_from_slice(&full_le[s * 2..e * 2]);
                    }
                } else {
                    push_ascii_as_utf16_le(out, &template[i..i + adv]);
                }
                i += adv;
            }
            _ => {
                out.extend_from_slice(&[b'$', 0]);
                i += 1;
            }
        }
    }
}

/// `String.prototype.split(regexp, limit)`
pub fn string_split_regexp(
    vm: &mut Vm,
    this: Value,
    re_val: Value,
    limit_val: Value,
) -> Result<Value, Value> {
    let saved = vm.roots.handles.len();
    vm.push_root(Value::UNDEFINED);
    vm.push_root(re_val);
    vm.push_root(limit_val);
    let str_ptr = ensure_str_ptr(vm, this)?;
    vm.set_root(saved, Value::from_string(str_ptr));
    let limit_live = vm.root_at(saved + 2);

    let limit = if limit_live.is_undefined() {
        u32::MAX as usize
    } else {
        (value_to_number(vm, limit_live) as i64).max(0) as usize
    };
    let arr = alloc_array(vm, 4, ElementsKind::PackedValues)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let arr_root = vm.push_root(Value::from_object(arr));
    if limit == 0 {
        let out = vm.root_at(arr_root);
        vm.pop_roots(saved);
        return Ok(out);
    }

    let re_ptr = vm.root_at(saved + 1).as_ptr().unwrap();
    let compiled = get_compiled(vm, re_ptr);
    let unicode = (compiled.flags & FLAG_U) != 0;
    let str_len = unsafe { string_parts(&vm.heap, vm.root_at(saved).as_ptr().unwrap()).2 as usize };
    if str_len == 0 {
        let s_live = vm.root_at(saved).as_ptr().unwrap();
        let hit = match exec_compiled_on_str(vm, &compiled, s_live, 0) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return finish_regexp_builtin(vm, Err(e));
            }
        };
        if hit.is_none() {
            let empty_s = vm.root_at(saved);
            array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), empty_s)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
        }
        let out = vm.root_at(arr_root);
        vm.pop_roots(saved);
        return Ok(out);
    }

    if crate::regexp_dfa::try_fast_split_latin1(vm, saved, arr_root, &compiled, limit)? {
        let out = vm.root_at(arr_root);
        vm.pop_roots(saved);
        return Ok(out);
    }

    let mut count = 0usize;
    let mut last_end = 0usize;
    let mut pos = 0usize;
    while pos < str_len && count < limit {
        let s_live = vm.root_at(saved).as_ptr().unwrap();
        let Some(m) = (match exec_compiled_on_str(vm, &compiled, s_live, pos) {
            Ok(v) => v,
            Err(e) => {
                vm.pop_roots(saved);
                return finish_regexp_builtin(vm, Err(e));
            }
        }) else {
            break;
        };
        if m.start >= str_len {
            break;
        }
        if m.end == last_end && m.start == m.end {
            pos = advance_str_index(vm, s_live, pos, unicode);
            continue;
        }
        let part = slice_heap_string(vm, vm.root_at(saved).as_ptr().unwrap(), last_end, m.start)?;
        array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), part)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        count += 1;
        if count >= limit {
            break;
        }
        for cap in m.captures.iter().skip(1) {
            let v = match cap {
                Some((cs, ce)) => slice_heap_string(vm, vm.root_at(saved).as_ptr().unwrap(), *cs, *ce)?,
                None => Value::UNDEFINED,
            };
            array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), v)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            count += 1;
            if count >= limit {
                break;
            }
        }
        last_end = m.end;
        pos = if m.start == m.end {
            advance_str_index(vm, vm.root_at(saved).as_ptr().unwrap(), m.end, unicode)
        } else {
            m.end
        };
    }
    if count < limit {
        let tail = slice_heap_string(vm, vm.root_at(saved).as_ptr().unwrap(), last_end, str_len)?;
        array_push(vm, vm.root_at(arr_root).as_ptr().unwrap(), tail)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
    }
    let out = vm.root_at(arr_root);
    vm.pop_roots(saved);
    Ok(out)
}
