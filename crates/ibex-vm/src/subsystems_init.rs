//! Initialization and builtin dispatch tables for optional link-time ES2024 subsystems.
//!
//! Separated from [`crate::subsystems`] so each file stays concise and every optional subsystem
//! (`JSON`, `Date`, `RegExp`, `TypedArray`/`DataView`, `Collections`, `Promise`, `URI/Clone`)
//! cleanly dead-strips under `ld -dead_strip` / `--gc-sections` when unreferenced.

use crate::builtins::BuiltinId;
use crate::intrinsics::{def_method, def_non_enum_val, def_prop_attrs};
use crate::object::{alloc_array_buffer, alloc_native_fn, alloc_object_with_proto, get_prop_result};
use crate::string::heap_string_to_rust;
use crate::subsystems::{
    CollectionsHooks, DateHooks, JsonHooks, PromiseHooks, RegExpHooks, TypedArrayHooks,
    UriCloneHooks, define_getter, typed_array_kind_from_u16,
};
use crate::vm::{BoundCallback, Vm};
use ibex_heap::{CellHeader, CellKind, OutOfMemory, TypedArrayCell, TypedArrayKind};
use ibex_value::{HeapPtr32, Value};

// ---------------------------------------------------------------------------
// 1. JSON subsystem
// ---------------------------------------------------------------------------

#[inline(never)]
fn parse_inline_ascii_json(vm: &mut Vm, ptr: HeapPtr32) -> Result<Value, Value> {
    let (raw_ptr, byte_len) = unsafe {
        let base = vm.heap.ptr_to_raw(ptr);
        let cell = &*(base as *const ibex_heap::StringInlineCell);
        (
            base.add(core::mem::size_of::<ibex_heap::StringInlineCell>()),
            cell.byte_len as usize,
        )
    };
    if byte_len <= 4096 {
        let mut stack_buf = core::mem::MaybeUninit::<[u8; 4096]>::uninit();
        let bytes = unsafe {
            let dst = stack_buf.as_mut_ptr() as *mut u8;
            core::ptr::copy_nonoverlapping(raw_ptr, dst, byte_len);
            core::slice::from_raw_parts(dst, byte_len)
        };
        if crate::simd::is_ascii_simd(bytes) {
            crate::json::json_parse_bytes(vm, bytes)
        } else {
            let s: String = bytes.iter().map(|&b| b as char).collect();
            crate::json::json_parse_bytes(vm, s.as_bytes())
        }
    } else {
        let mut owned = vec![0u8; byte_len];
        unsafe {
            core::ptr::copy_nonoverlapping(raw_ptr, owned.as_mut_ptr(), byte_len);
        }
        if crate::simd::is_ascii_simd(&owned) {
            crate::json::json_parse_bytes(vm, &owned)
        } else {
            let s: String = owned.iter().map(|&b| b as char).collect();
            crate::json::json_parse_bytes(vm, s.as_bytes())
        }
    }
}

fn init_json_subsys(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.json_obj = alloc_object_with_proto(vm, op, 4)?;
    def_method(vm, vm.roots.intrinsics.json_obj, "parse", BuiltinId::JsonParse)?;
    def_method(
        vm,
        vm.roots.intrinsics.json_obj,
        "stringify",
        BuiltinId::JsonStringify,
    )?;
    let json_tag = vm.alloc_ascii(b"JSON")?;
    let sym_tag_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_STRING_TAG);
    let jo = vm.roots.intrinsics.json_obj;
    def_prop_attrs(vm, jo, &sym_tag_k, Value::from_string(json_tag), false, false, true)?;
    let v = Value::from_object(vm.roots.intrinsics.json_obj);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "JSON", v)
}

fn call_json_subsys(vm: &mut Vm, id: BuiltinId, args: &[Value]) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let arg1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match id {
        BuiltinId::JsonParse => {
            let r_rev = vm.push_root(arg1);
            let src_val = if arg0.is_string() {
                arg0
            } else {
                let prim = if arg0.is_object() {
                    crate::coerce::to_primitive(vm, arg0, crate::coerce::PrimHint::String)
                        .inspect_err(|_| vm.pop_roots(r_rev))?
                } else {
                    arg0
                };
                if prim.is_symbol() {
                    vm.pop_roots(r_rev);
                    return Err(vm.make_type_error("Cannot convert a Symbol value to a string"));
                }
                prim
            };
            let parsed = if src_val.is_string() {
                let ptr = src_val.as_ptr().unwrap();
                let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                if hdr.kind() == Some(CellKind::StringExternal)
                    && (hdr.flags() & (ibex_heap::FLAG_TWO_BYTE | ibex_heap::FLAG_HOST_ARENA)) == 0
                {
                    let r_s = vm.push_root(src_val);
                    let (ept_handle, byte_len) = unsafe {
                        let s = &*(vm.heap.ptr_to_raw(ptr) as *const ibex_heap::StringExternalCell);
                        (s.ept_handle, s.byte_len as usize)
                    };
                    let (data_ptr, copy_len) = vm
                        .heap
                        .ept
                        .resolve(ept_handle, ibex_heap::EPT_KIND_STRING)
                        .map(|(p, l)| (p, byte_len.min(l)))
                        .unwrap_or((core::ptr::NonNull::dangling().as_ptr(), 0));
                    let bytes = unsafe { core::slice::from_raw_parts(data_ptr, copy_len) };
                    let res = if crate::simd::is_ascii_simd(bytes) {
                        crate::json::json_parse_bytes(vm, bytes)
                    } else {
                        let s: String = bytes.iter().map(|&b| b as char).collect();
                        crate::json::json_parse_bytes(vm, s.as_bytes())
                    };
                    vm.pop_roots(r_s);
                    res
                } else if hdr.kind() == Some(CellKind::StringInline)
                    && (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) == 0
                {
                    parse_inline_ascii_json(vm, ptr)
                } else if (hdr.flags() & ibex_heap::FLAG_TWO_BYTE) != 0 {
                    let units = unsafe { crate::string::heap_string_to_utf16_units(&vm.heap, ptr) };
                    if crate::string::has_unpaired_surrogate(&units) {
                        crate::json::json_parse_utf16(vm, &units)
                    } else {
                        let s = unsafe { heap_string_to_rust(&vm.heap, ptr) };
                        crate::json::json_parse(vm, &s)
                    }
                } else {
                    let s = unsafe { heap_string_to_rust(&vm.heap, ptr) };
                    crate::json::json_parse(vm, &s)
                }
            } else {
                let s = vm.format_value(src_val);
                crate::json::json_parse(vm, &s)
            };
            let rev_live = vm.root_at(r_rev);
            vm.pop_roots(r_rev);
            let val = parsed?;
            if rev_live.is_undefined() {
                Ok(val)
            } else {
                crate::json::json_parse_with_reviver(vm, val, rev_live)
            }
        }
        BuiltinId::JsonStringify => {
            let arg2 = args.get(2).copied().unwrap_or(Value::UNDEFINED);
            crate::json::json_stringify_full(vm, arg0, arg1, arg2)
        }
        _ => Err(vm.make_type_error("unsupported JSON builtin")),
    }
}

pub static JSON_HOOKS: JsonHooks = JsonHooks {
    init: init_json_subsys,
    call_builtin: call_json_subsys,
};

// ---------------------------------------------------------------------------
// 2. Date subsystem
// ---------------------------------------------------------------------------

fn init_date_subsys(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.date_proto = alloc_object_with_proto(vm, op, 8)?;
    for (n, id) in [
        ("getTime", BuiltinId::DateGetTime),
        ("valueOf", BuiltinId::DateGetTime),
        ("getUTCFullYear", BuiltinId::DateGetUtcFullYear),
        ("getUTCMonth", BuiltinId::DateGetUtcMonth),
        ("getUTCDate", BuiltinId::DateGetUtcDate),
        ("getUTCDay", BuiltinId::DateGetUtcDay),
        ("getUTCHours", BuiltinId::DateGetUtcHours),
        ("getUTCMinutes", BuiltinId::DateGetUtcMinutes),
        ("getUTCSeconds", BuiltinId::DateGetUtcSeconds),
        ("getUTCMilliseconds", BuiltinId::DateGetUtcMilliseconds),
        ("getFullYear", BuiltinId::DateGetFullYear),
        ("getMonth", BuiltinId::DateGetMonth),
        ("getDate", BuiltinId::DateGetDate),
        ("getDay", BuiltinId::DateGetDay),
        ("getHours", BuiltinId::DateGetHours),
        ("getMinutes", BuiltinId::DateGetMinutes),
        ("getSeconds", BuiltinId::DateGetSeconds),
        ("getMilliseconds", BuiltinId::DateGetMilliseconds),
        ("getTimezoneOffset", BuiltinId::DateGetTimezoneOffset),
        ("setTime", BuiltinId::DateSetTime),
        ("setUTCMilliseconds", BuiltinId::DateSetUtcMilliseconds),
        ("setUTCSeconds", BuiltinId::DateSetUtcSeconds),
        ("setUTCMinutes", BuiltinId::DateSetUtcMinutes),
        ("setUTCHours", BuiltinId::DateSetUtcHours),
        ("setUTCDate", BuiltinId::DateSetUtcDate),
        ("setUTCMonth", BuiltinId::DateSetUtcMonth),
        ("setUTCFullYear", BuiltinId::DateSetUtcFullYear),
        ("setMilliseconds", BuiltinId::DateSetMilliseconds),
        ("setSeconds", BuiltinId::DateSetSeconds),
        ("setMinutes", BuiltinId::DateSetMinutes),
        ("setHours", BuiltinId::DateSetHours),
        ("setDate", BuiltinId::DateSetDate),
        ("setMonth", BuiltinId::DateSetMonth),
        ("setFullYear", BuiltinId::DateSetFullYear),
        ("toISOString", BuiltinId::DateToISOString),
        ("toUTCString", BuiltinId::DateToUtcString),
        ("toDateString", BuiltinId::DateToDateString),
        ("toTimeString", BuiltinId::DateToTimeString),
        ("toString", BuiltinId::DateToString),
        ("toJSON", BuiltinId::DateToJson),
        ("toLocaleString", BuiltinId::DateToLocaleString),
        ("toLocaleDateString", BuiltinId::DateToLocaleDateString),
        ("toLocaleTimeString", BuiltinId::DateToLocaleTimeString),
    ] {
        def_method(vm, vm.roots.intrinsics.date_proto, n, id)?;
    }
    let sym_toprim_k =
        crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_PRIMITIVE);
    let fn_dtp = alloc_native_fn(
        vm,
        BuiltinId::DateToPrimitive as u32,
        "[Symbol.toPrimitive]",
        0,
    )?;
    let dp = vm.roots.intrinsics.date_proto;
    def_prop_attrs(vm, dp, &sym_toprim_k, Value::from_object(fn_dtp), false, false, true)?;
    vm.roots.intrinsics.date_obj = alloc_native_fn(vm, BuiltinId::DateCtor as u32, "Date", 0)?;
    let dp = vm.roots.intrinsics.date_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.date_obj, "prototype", Value::from_object(dp), false, false, false)?;
    let dobj = vm.roots.intrinsics.date_obj;
    def_non_enum_val(vm, dp, "constructor", Value::from_object(dobj))?;
    def_method(vm, vm.roots.intrinsics.date_obj, "now", BuiltinId::DateNow)?;
    def_method(vm, vm.roots.intrinsics.date_obj, "UTC", BuiltinId::DateUtc)?;
    def_method(vm, vm.roots.intrinsics.date_obj, "parse", BuiltinId::DateParse)?;
    let v = Value::from_object(vm.roots.intrinsics.date_obj);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Date", v)
}

fn call_date_subsys(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    if id == BuiltinId::DateToPrimitive {
        let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
        return crate::es2024_wave::builtin_date_to_primitive(vm, this, arg0);
    }
    crate::date::dispatch_date_and_locale(vm, id, this, args)
}

pub static DATE_HOOKS: DateHooks = DateHooks {
    init: init_date_subsys,
    call_builtin: call_date_subsys,
    construct: crate::date::construct_date_obj,
    format_iso: crate::date::format_iso_string,
};

// ---------------------------------------------------------------------------
// 3. RegExp subsystem
// ---------------------------------------------------------------------------

fn init_regexp_subsys(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.regexp_proto = alloc_object_with_proto(vm, op, 8)?;
    def_method(vm, vm.roots.intrinsics.regexp_proto, "exec", BuiltinId::RegExpExec)?;
    def_method(vm, vm.roots.intrinsics.regexp_proto, "test", BuiltinId::RegExpTest)?;
    def_method(vm, vm.roots.intrinsics.regexp_proto, "toString", BuiltinId::RegExpToString)?;
    let sym_match_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_MATCH);
    let sym_match_all_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_MATCH_ALL);
    let sym_replace_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_REPLACE);
    let sym_search_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_SEARCH);
    let sym_split_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_SPLIT);
    let sym_species_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_SPECIES);
    for (sym_k, name, bid) in [
        (&sym_match_k, "[Symbol.match]", BuiltinId::RegExpSymbolMatch),
        (&sym_match_all_k, "[Symbol.matchAll]", BuiltinId::RegExpSymbolMatchAll),
        (&sym_replace_k, "[Symbol.replace]", BuiltinId::RegExpSymbolReplace),
        (&sym_search_k, "[Symbol.search]", BuiltinId::RegExpSymbolSearch),
        (&sym_split_k, "[Symbol.split]", BuiltinId::RegExpSymbolSplit),
    ] {
        let f = alloc_native_fn(vm, bid as u32, name, 0)?;
        def_non_enum_val(vm, vm.roots.intrinsics.regexp_proto, sym_k, Value::from_object(f))?;
    }
    define_getter(vm, vm.roots.intrinsics.regexp_proto, "flags", BuiltinId::RegExpFlagsGetter)?;
    for (n, id) in [
        ("source", BuiltinId::RegExpSourceGetter),
        ("global", BuiltinId::RegExpGlobalGetter),
        ("ignoreCase", BuiltinId::RegExpIgnoreCaseGetter),
        ("multiline", BuiltinId::RegExpMultilineGetter),
        ("dotAll", BuiltinId::RegExpDotAllGetter),
        ("sticky", BuiltinId::RegExpStickyGetter),
        ("unicode", BuiltinId::RegExpUnicodeGetter),
        ("hasIndices", BuiltinId::RegExpHasIndicesGetter),
    ] {
        define_getter(vm, vm.roots.intrinsics.regexp_proto, n, id)?;
    }
    vm.roots.intrinsics.regexp_ctor =
        alloc_native_fn(vm, BuiltinId::RegExpCtor as u32, "RegExp", 0)?;
    let rp = vm.roots.intrinsics.regexp_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.regexp_ctor, "prototype", Value::from_object(rp), false, false, false)?;
    let rc = vm.roots.intrinsics.regexp_ctor;
    def_non_enum_val(vm, rp, "constructor", Value::from_object(rc))?;
    define_getter(vm, vm.roots.intrinsics.regexp_ctor, &sym_species_k, BuiltinId::ReturnThisSpecies)?;
    let v = Value::from_object(vm.roots.intrinsics.regexp_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "RegExp", v)?;
    let _ = crate::regexp_es2024::ensure_regexp_string_iter_proto(vm).map_err(|_| OutOfMemory)?;
    Ok(())
}

fn call_regexp_subsys(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let arg1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match id {
        BuiltinId::RegExpLitTest => crate::iter_ops::builtin_regexp_lit_test(vm, args),
        BuiltinId::RegExpCtor => crate::regexp_js::builtin_regexp_ctor(vm, args),
        BuiltinId::RegExpExec => crate::regexp_js::builtin_regexp_exec(vm, this, args),
        BuiltinId::RegExpTest => crate::regexp_js::builtin_regexp_test(vm, this, args),
        BuiltinId::RegExpToString => crate::regexp_js::builtin_regexp_to_string(vm, this),
        BuiltinId::StringMatch => crate::regexp_es2024::builtin_string_match(vm, this, arg0),
        BuiltinId::StringMatchAll => {
            if bound_cap == 1 {
                crate::regexp_es2024::builtin_regexp_string_iter_next(vm, this)
            } else {
                crate::regexp_es2024::builtin_string_match_all(vm, this, arg0)
            }
        }
        BuiltinId::StringSearch => crate::regexp_es2024::builtin_string_search(vm, this, arg0),
        BuiltinId::RegExpSymbolMatch => crate::regexp_es2024::builtin_regexp_symbol_match(vm, this, arg0),
        BuiltinId::RegExpSymbolMatchAll => crate::regexp_es2024::builtin_regexp_symbol_match_all(vm, this, arg0),
        BuiltinId::RegExpSymbolReplace => crate::regexp_es2024::builtin_regexp_symbol_replace(vm, this, arg0, arg1),
        BuiltinId::RegExpSymbolSearch => crate::regexp_es2024::builtin_regexp_symbol_search(vm, this, arg0),
        BuiltinId::RegExpSymbolSplit => crate::regexp_es2024::builtin_regexp_symbol_split(vm, this, arg0, arg1),
        BuiltinId::RegExpStringIterNext => crate::regexp_es2024::builtin_regexp_string_iter_next(vm, this),
        BuiltinId::RegExpSourceGetter => crate::es2024_wave::builtin_regexp_source_getter(vm, this),
        BuiltinId::RegExpGlobalGetter => crate::es2024_wave::builtin_regexp_flag_getter(vm, this, crate::regexp::FLAG_G),
        BuiltinId::RegExpIgnoreCaseGetter => crate::es2024_wave::builtin_regexp_flag_getter(vm, this, crate::regexp::FLAG_I),
        BuiltinId::RegExpMultilineGetter => crate::es2024_wave::builtin_regexp_flag_getter(vm, this, crate::regexp::FLAG_M),
        BuiltinId::RegExpDotAllGetter => crate::es2024_wave::builtin_regexp_flag_getter(vm, this, crate::regexp::FLAG_S),
        BuiltinId::RegExpStickyGetter => crate::es2024_wave::builtin_regexp_flag_getter(vm, this, crate::regexp::FLAG_Y),
        BuiltinId::RegExpUnicodeGetter => crate::es2024_wave::builtin_regexp_flag_getter(vm, this, crate::regexp::FLAG_U),
        BuiltinId::RegExpHasIndicesGetter => crate::es2024_wave::builtin_regexp_flag_getter(vm, this, crate::regexp::FLAG_D),
        _ => Err(vm.make_type_error("unsupported RegExp builtin")),
    }
}

fn regexp_new_op(vm: &mut Vm, pat: Value, flg: Value) -> Result<Value, Value> {
    crate::regexp_js::builtin_regexp_ctor(vm, &[pat, flg])
}

fn regexp_new_and_test(vm: &mut Vm, pat: Value, flg: Value, inp: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_inp = scope.root(inp);
    let re = crate::regexp_js::builtin_regexp_ctor(scope.vm(), &[pat, flg])?;
    let inp_live = scope.get(h_inp);
    crate::regexp_js::builtin_regexp_test(scope.vm(), re, &[inp_live])
}

fn regexp_ensure_iter_proto(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let _ = crate::regexp_es2024::ensure_regexp_string_iter_proto(vm).map_err(|_| OutOfMemory)?;
    Ok(())
}

pub static REGEXP_HOOKS: RegExpHooks = RegExpHooks {
    init: init_regexp_subsys,
    call_builtin: call_regexp_subsys,
    ctor_slow: crate::regexp_es2024::builtin_regexp_ctor_slow,
    get_prop: crate::regexp_js::get_regexp_prop,
    put_prop: crate::typed_array_es2024::regexp_put_prop,
    define_own_prop: crate::typed_array_es2024::regexp_define_own_prop,
    is_plain_fast_replace: crate::regexp_es2024::is_plain_fast_regexp_replace,
    string_split: crate::regexp_es2024::builtin_string_split,
    string_replace: crate::regexp_js::string_replace_regexp,
    alloc_regexp: crate::regexp_js::alloc_regexp,
    new_regexp: regexp_new_op,
    new_and_test: regexp_new_and_test,
    ensure_iter_proto: regexp_ensure_iter_proto,
};

// ---------------------------------------------------------------------------
// 4. TypedArray + ArrayBuffer + DataView subsystem
// ---------------------------------------------------------------------------

fn init_typed_array_subsys(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.array_buffer_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.uint8_array_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.int32_array_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.float64_array_proto = alloc_object_with_proto(vm, op, 4)?;

    let sym_species_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_SPECIES);
    let sym_tag_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_STRING_TAG);
    let iter_sym_key = crate::collections::symbol_to_prop_key(crate::collections::SYM_ITERATOR);

    let op = vm.roots.intrinsics.object_proto;
    let ta_proto = alloc_object_with_proto(vm, op, 44)?;
    let r_ta_proto = vm.push_root(Value::from_object(ta_proto));
    let ta_ctor = alloc_native_fn(vm, BuiltinId::TypedArrayCtor as u32, "TypedArray", 0)?;
    let r_ta_ctor = vm.push_root(Value::from_object(ta_ctor));
    def_prop_attrs(vm, vm.root_at(r_ta_ctor).as_ptr().unwrap(), "prototype", vm.root_at(r_ta_proto), false, false, false)?;
    def_non_enum_val(vm, vm.root_at(r_ta_proto).as_ptr().unwrap(), "constructor", vm.root_at(r_ta_ctor))?;
    define_getter(vm, vm.root_at(r_ta_ctor).as_ptr().unwrap(), &sym_species_k, BuiltinId::ReturnThisSpecies)?;
    def_method(vm, vm.root_at(r_ta_ctor).as_ptr().unwrap(), "from", BuiltinId::TypedArrayFrom)?;
    def_method(vm, vm.root_at(r_ta_ctor).as_ptr().unwrap(), "of", BuiltinId::TypedArrayOf)?;
    for (n, id) in [
        ("fill", BuiltinId::TypedArrayFill),
        ("subarray", BuiltinId::TypedArraySubarray),
        ("set", BuiltinId::TypedArraySet),
        ("slice", BuiltinId::TypedArraySlice),
        ("toSorted", BuiltinId::TypedArrayToSorted),
        ("toReversed", BuiltinId::TypedArrayToReversed),
        ("with", BuiltinId::TypedArrayWith),
        ("at", BuiltinId::TypedArrayAt),
        ("indexOf", BuiltinId::TypedArrayIndexOf),
        ("lastIndexOf", BuiltinId::TypedArrayLastIndexOf),
        ("includes", BuiltinId::TypedArrayIncludes),
        ("join", BuiltinId::TypedArrayJoin),
        ("toLocaleString", BuiltinId::TypedArrayToLocaleString),
        ("copyWithin", BuiltinId::TypedArrayCopyWithin),
        ("reverse", BuiltinId::TypedArrayReverse),
        ("sort", BuiltinId::TypedArraySort),
        ("forEach", BuiltinId::TypedArrayForEach),
        ("map", BuiltinId::TypedArrayMap),
        ("filter", BuiltinId::TypedArrayFilter),
        ("every", BuiltinId::TypedArrayEvery),
        ("some", BuiltinId::TypedArraySome),
        ("find", BuiltinId::TypedArrayFind),
        ("findIndex", BuiltinId::TypedArrayFindIndex),
        ("findLast", BuiltinId::TypedArrayFindLast),
        ("findLastIndex", BuiltinId::TypedArrayFindLastIndex),
        ("reduce", BuiltinId::TypedArrayReduce),
        ("reduceRight", BuiltinId::TypedArrayReduceRight),
        ("values", BuiltinId::TypedArrayValues),
        ("keys", BuiltinId::TypedArrayKeys),
        ("entries", BuiltinId::TypedArrayEntries),
    ] {
        def_method(vm, vm.root_at(r_ta_proto).as_ptr().unwrap(), n, id)?;
    }
    let a_vals = vm.roots.atoms.intern("values");
    let ta_vals = crate::object::get_prop_by_atom(vm, vm.root_at(r_ta_proto), a_vals);
    let r_vals = vm.push_root(ta_vals);
    def_non_enum_val(vm, vm.root_at(r_ta_proto).as_ptr().unwrap(), &iter_sym_key, vm.root_at(r_vals))?;
    vm.pop_roots(r_vals);
    let a_tostr = vm.roots.atoms.intern("toString");
    let arr_tostr = crate::object::get_prop_by_atom(
        vm,
        Value::from_object(vm.roots.intrinsics.array_proto),
        a_tostr,
    );
    let r_tostr = vm.push_root(arr_tostr);
    def_non_enum_val(vm, vm.root_at(r_ta_proto).as_ptr().unwrap(), "toString", vm.root_at(r_tostr))?;
    vm.pop_roots(r_tostr);
    for (n, id) in [
        ("buffer", BuiltinId::TypedArrayBufferGetter),
        ("byteLength", BuiltinId::TypedArrayByteLengthGetter),
        ("byteOffset", BuiltinId::TypedArrayByteOffsetGetter),
        ("length", BuiltinId::TypedArrayLengthGetter),
        (sym_tag_k.as_str(), BuiltinId::TypedArrayToStringTag),
    ] {
        define_getter(vm, vm.root_at(r_ta_proto).as_ptr().unwrap(), n, id)?;
    }
    for p in [
        vm.roots.intrinsics.uint8_array_proto,
        vm.roots.intrinsics.int32_array_proto,
        vm.roots.intrinsics.float64_array_proto,
    ] {
        let _ = crate::object::set_prototype_of(vm, p, vm.root_at(r_ta_proto).as_ptr().unwrap());
    }

    vm.roots.intrinsics.array_buffer_ctor =
        alloc_native_fn(vm, BuiltinId::ArrayBufferCtor as u32, "ArrayBuffer", 0)?;
    let (abc, abp) = (vm.roots.intrinsics.array_buffer_ctor, vm.roots.intrinsics.array_buffer_proto);
    def_prop_attrs(vm, abc, "prototype", Value::from_object(abp), false, false, false)?;
    let (abc, abp) = (vm.roots.intrinsics.array_buffer_ctor, vm.roots.intrinsics.array_buffer_proto);
    def_non_enum_val(vm, abp, "constructor", Value::from_object(abc))?;
    let abp = vm.roots.intrinsics.array_buffer_proto;
    def_method(vm, abp, "slice", BuiltinId::ArrayBufferSlice)?;
    for (n, op) in [
        ("resize", crate::typed_array::AB_OP_RESIZE),
        ("transfer", crate::typed_array::AB_OP_TRANSFER),
        ("transferToFixedLength", crate::typed_array::AB_OP_TRANSFER_FIXED),
    ] {
        let f = alloc_native_fn(vm, BuiltinId::ArrayBufferProtoOp as u32, n, op)?;
        let abp = vm.roots.intrinsics.array_buffer_proto;
        def_non_enum_val(vm, abp, n, Value::from_object(f))?;
    }
    let abp = vm.roots.intrinsics.array_buffer_proto;
    define_getter(vm, abp, "byteLength", BuiltinId::ArrayBufferByteLengthGetter)?;
    for (n, op) in [
        ("detached", crate::typed_array::AB_OP_DETACHED),
        ("resizable", crate::typed_array::AB_OP_RESIZABLE),
        ("maxByteLength", crate::typed_array::AB_OP_MAX_BYTE_LENGTH),
    ] {
        let g = alloc_native_fn(vm, BuiltinId::ArrayBufferProtoOp as u32, &format!("get {n}"), op)?;
        let pair = crate::descriptor::alloc_accessor_pair(vm, Value::from_object(g), Value::UNDEFINED)?;
        let atom = vm.roots.atoms.intern(n);
        let abp = vm.roots.intrinsics.array_buffer_proto;
        crate::object::put_own_prop_with_attrs(vm, abp, atom, pair, crate::shape::PROP_ACCESSOR | crate::shape::PROP_CONFIGURABLE)?;
    }
    let abc = vm.roots.intrinsics.array_buffer_ctor;
    define_getter(vm, abc, &sym_species_k, BuiltinId::ReturnThisSpecies)?;
    def_method(vm, vm.roots.intrinsics.array_buffer_ctor, "isView", BuiltinId::ArrayBufferIsView)?;

    for (name, bid, bpe, is_u8, is_i32) in [
        ("Uint8Array", BuiltinId::Uint8ArrayCtor, 1.0f64, true, false),
        ("Int32Array", BuiltinId::Int32ArrayCtor, 4.0, false, true),
        ("Float64Array", BuiltinId::Float64ArrayCtor, 8.0, false, false),
    ] {
        let c = alloc_native_fn(vm, bid as u32, name, 0)?;
        let p = if is_u8 {
            vm.roots.intrinsics.uint8_array_ctor = c;
            vm.roots.intrinsics.uint8_array_proto
        } else if is_i32 {
            vm.roots.intrinsics.int32_array_ctor = c;
            vm.roots.intrinsics.int32_array_proto
        } else {
            vm.roots.intrinsics.float64_array_ctor = c;
            vm.roots.intrinsics.float64_array_proto
        };
        let _ = crate::object::set_prototype_of(vm, c, vm.root_at(r_ta_ctor).as_ptr().unwrap());
        def_prop_attrs(vm, c, "prototype", Value::from_object(p), false, false, false)?;
        let c = if is_u8 { vm.roots.intrinsics.uint8_array_ctor } else if is_i32 { vm.roots.intrinsics.int32_array_ctor } else { vm.roots.intrinsics.float64_array_ctor };
        let p = if is_u8 { vm.roots.intrinsics.uint8_array_proto } else if is_i32 { vm.roots.intrinsics.int32_array_proto } else { vm.roots.intrinsics.float64_array_proto };
        def_non_enum_val(vm, p, "constructor", Value::from_object(c))?;
        let c = if is_u8 { vm.roots.intrinsics.uint8_array_ctor } else if is_i32 { vm.roots.intrinsics.int32_array_ctor } else { vm.roots.intrinsics.float64_array_ctor };
        def_prop_attrs(vm, c, "BYTES_PER_ELEMENT", Value::from_f64(bpe), false, false, false)?;
        let p = if is_u8 { vm.roots.intrinsics.uint8_array_proto } else if is_i32 { vm.roots.intrinsics.int32_array_proto } else { vm.roots.intrinsics.float64_array_proto };
        def_prop_attrs(vm, p, "BYTES_PER_ELEMENT", Value::from_f64(bpe), false, false, false)?;
        let c = if is_u8 { vm.roots.intrinsics.uint8_array_ctor } else if is_i32 { vm.roots.intrinsics.int32_array_ctor } else { vm.roots.intrinsics.float64_array_ctor };
        def_non_enum_val(vm, vm.roots.intrinsics.global_obj, name, Value::from_object(c))?;
    }
    let v = Value::from_object(vm.roots.intrinsics.array_buffer_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "ArrayBuffer", v)?;

    for (ta_slot, (n, id, bpe)) in [
        ("Int8Array", BuiltinId::Int8ArrayCtor, 1.0f64),
        ("Uint8ClampedArray", BuiltinId::Uint8ClampedArrayCtor, 1.0),
        ("Int16Array", BuiltinId::Int16ArrayCtor, 2.0),
        ("Uint16Array", BuiltinId::Uint16ArrayCtor, 2.0),
        ("Uint32Array", BuiltinId::Uint32ArrayCtor, 4.0),
        ("Float32Array", BuiltinId::Float32ArrayCtor, 4.0),
        ("BigInt64Array", BuiltinId::BigInt64ArrayCtor, 8.0),
        ("BigUint64Array", BuiltinId::BigUint64ArrayCtor, 8.0),
    ]
    .into_iter()
    .enumerate()
    {
        let ctor = alloc_native_fn(vm, id as u32, n, 0)?;
        let saved = vm.push_root(Value::from_object(ctor));
        let _ = crate::object::set_prototype_of(vm, ctor, vm.root_at(r_ta_ctor).as_ptr().unwrap());
        let tap = vm.root_at(r_ta_proto).as_ptr().unwrap();
        let proto = alloc_object_with_proto(vm, tap, 4)?;
        let r_proto = vm.push_root(Value::from_object(proto));
        let c_live = vm.root_at(saved).as_ptr().unwrap();
        let p_live = vm.root_at(r_proto).as_ptr().unwrap();
        def_prop_attrs(vm, c_live, "prototype", Value::from_object(p_live), false, false, false)?;
        let c_live = vm.root_at(saved);
        let p_live = vm.root_at(r_proto).as_ptr().unwrap();
        def_non_enum_val(vm, p_live, "constructor", c_live)?;
        let p_live = vm.root_at(r_proto).as_ptr().unwrap();
        def_prop_attrs(vm, p_live, "BYTES_PER_ELEMENT", Value::from_f64(bpe), false, false, false)?;
        let c_live = vm.root_at(saved).as_ptr().unwrap();
        def_prop_attrs(vm, c_live, "BYTES_PER_ELEMENT", Value::from_f64(bpe), false, false, false)?;
        vm.roots.intrinsics.extra_ta_protos[ta_slot] = vm.root_at(r_proto).as_ptr().unwrap();
        vm.roots.intrinsics.extra_ta_ctors[ta_slot] = vm.root_at(saved).as_ptr().unwrap();
        let c_live = vm.root_at(saved);
        vm.pop_roots(saved);
        def_non_enum_val(vm, vm.roots.intrinsics.global_obj, n, c_live)?;
    }
    vm.pop_roots(r_ta_proto);
    crate::dataview::init_dataview_intrinsics(vm)?;
    Ok(())
}

fn call_typed_array_subsys(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    let arg0 = args.first().copied().unwrap_or(Value::UNDEFINED);
    let arg1 = args.get(1).copied().unwrap_or(Value::UNDEFINED);
    match id {
        BuiltinId::ArrayBufferCtor => {
            let mut scope = vm.root_scope();
            let h_a1 = scope.root(arg1);
            let byte_len =
                crate::typed_array::parse_ta_index(scope.vm(), arg0, "Invalid array buffer length")?;
            let opts = scope.get(h_a1);
            if opts.is_object() {
                let a_max = scope.vm().roots.atoms.intern("maxByteLength");
                let max_v = get_prop_result(scope.vm(), opts, a_max, None)?;
                if !max_v.is_undefined() {
                    let max_len = crate::typed_array::parse_ta_index(
                        scope.vm(),
                        max_v,
                        "Invalid maxByteLength",
                    )?;
                    if byte_len > max_len {
                        return Err(scope
                            .vm()
                            .make_range_error("ArrayBuffer byteLength exceeds maxByteLength"));
                    }
                    let ab = crate::typed_array::alloc_resizable_array_buffer(
                        scope.vm(),
                        byte_len,
                        max_len,
                    )
                    .map_err(|_| scope.vm().make_range_error("oom"))?;
                    return Ok(Value::from_object(ab));
                }
            }
            let ab = alloc_array_buffer(scope.vm(), byte_len)
                .map_err(|_| scope.vm().make_range_error("oom"))?;
            Ok(Value::from_object(ab))
        }
        BuiltinId::ArrayBufferProtoOp => {
            crate::typed_array::builtin_array_buffer_proto_op(vm, bound_cap, this, args)
        }
        BuiltinId::ArrayBufferSlice => {
            crate::typed_array::builtin_array_buffer_slice(vm, this, args)
        }
        BuiltinId::ArrayBufferByteLengthGetter => {
            crate::es2024_wave::builtin_ab_byte_length_getter(vm, this)
        }
        BuiltinId::Uint8ArrayCtor | BuiltinId::Int32ArrayCtor | BuiltinId::Float64ArrayCtor => {
            let kind = match id {
                BuiltinId::Int32ArrayCtor => TypedArrayKind::Int32,
                BuiltinId::Float64ArrayCtor => TypedArrayKind::Float64,
                _ => TypedArrayKind::Uint8,
            };
            crate::typed_array::alloc_ta_from_arg(vm, kind, args)
        }
        BuiltinId::Int8ArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Int8, args),
        BuiltinId::Uint8ClampedArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Uint8Clamped, args),
        BuiltinId::Int16ArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Int16, args),
        BuiltinId::Uint16ArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Uint16, args),
        BuiltinId::Uint32ArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Uint32, args),
        BuiltinId::Float32ArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::Float32, args),
        BuiltinId::BigInt64ArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::BigInt64, args),
        BuiltinId::BigUint64ArrayCtor => crate::typed_array::alloc_ta_from_arg(vm, TypedArrayKind::BigUint64, args),
        BuiltinId::TypedArrayFill => crate::typed_array::builtin_typed_array_fill(vm, this, args),
        BuiltinId::TypedArraySubarray => crate::typed_array::builtin_typed_array_subarray(vm, this, args),
        BuiltinId::TypedArraySet => crate::typed_array::builtin_typed_array_set(vm, this, args),
        BuiltinId::TypedArrayFrom => crate::typed_array_es2024::builtin_typed_array_from_es2024(vm, this, args),
        BuiltinId::TypedArrayOf => crate::typed_array_es2024::builtin_typed_array_of_es2024(vm, this, args),
        BuiltinId::TypedArrayToSorted => crate::typed_array::builtin_typed_array_to_sorted(vm, this, args),
        BuiltinId::TypedArrayToReversed => crate::typed_array::builtin_typed_array_to_reversed(vm, this),
        BuiltinId::TypedArrayWith => crate::typed_array::builtin_typed_array_with(vm, this, args),
        BuiltinId::TypedArraySlice => crate::typed_array::builtin_typed_array_slice(vm, this, args),
        BuiltinId::TypedArrayToLocaleString => crate::typed_array_es2024::builtin_typed_array_to_locale_string(vm, this, args),
        BuiltinId::TypedArrayAt
        | BuiltinId::TypedArrayIndexOf
        | BuiltinId::TypedArrayLastIndexOf
        | BuiltinId::TypedArrayIncludes
        | BuiltinId::TypedArrayJoin
        | BuiltinId::TypedArrayCopyWithin
        | BuiltinId::TypedArrayReverse
        | BuiltinId::TypedArraySort
        | BuiltinId::TypedArrayForEach
        | BuiltinId::TypedArrayMap
        | BuiltinId::TypedArrayFilter
        | BuiltinId::TypedArrayEvery
        | BuiltinId::TypedArraySome
        | BuiltinId::TypedArrayFind
        | BuiltinId::TypedArrayFindIndex
        | BuiltinId::TypedArrayFindLast
        | BuiltinId::TypedArrayFindLastIndex
        | BuiltinId::TypedArrayReduce
        | BuiltinId::TypedArrayReduceRight => crate::typed_array_methods::dispatch(vm, id, this, args),
        BuiltinId::TypedArrayValues => {
            let _ = crate::typed_array::require_typed_array(vm, this, "values")?;
            crate::iter_ops::make_iterator_obj(vm, crate::vm::IterKind::ArrayValues, this)
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::TypedArrayKeys => {
            let _ = crate::typed_array::require_typed_array(vm, this, "keys")?;
            crate::iter_ops::make_iterator_obj(vm, crate::vm::IterKind::ArrayKeys, this)
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::TypedArrayEntries => {
            let _ = crate::typed_array::require_typed_array(vm, this, "entries")?;
            crate::iter_ops::make_iterator_obj(vm, crate::vm::IterKind::ArrayEntries, this)
                .map_err(|_| vm.make_range_error("Out of memory"))
        }
        BuiltinId::DataViewCtor
        | BuiltinId::DataViewGetBuffer
        | BuiltinId::DataViewGetByteLength
        | BuiltinId::DataViewGetByteOffset
        | BuiltinId::DataViewGetInt8
        | BuiltinId::DataViewGetUint8
        | BuiltinId::DataViewGetInt16
        | BuiltinId::DataViewGetUint16
        | BuiltinId::DataViewGetInt32
        | BuiltinId::DataViewGetUint32
        | BuiltinId::DataViewGetFloat32
        | BuiltinId::DataViewGetFloat64
        | BuiltinId::DataViewGetBigInt64
        | BuiltinId::DataViewGetBigUint64
        | BuiltinId::DataViewSetInt8
        | BuiltinId::DataViewSetUint8
        | BuiltinId::DataViewSetInt16
        | BuiltinId::DataViewSetUint16
        | BuiltinId::DataViewSetInt32
        | BuiltinId::DataViewSetUint32
        | BuiltinId::DataViewSetFloat32
        | BuiltinId::DataViewSetFloat64
        | BuiltinId::DataViewSetBigInt64
        | BuiltinId::DataViewSetBigUint64 => crate::dataview::dispatch_dataview(vm, id, this, args),
        _ => Err(vm.make_type_error("unsupported TypedArray/DataView builtin")),
    }
}

fn clone_typed_array_subsys(vm: &mut Vm, val: Value, ptr: HeapPtr32, aux: u16) -> Result<Value, Value> {
    let Some(kind) = typed_array_kind_from_u16(aux) else {
        return Err(vm.make_type_error("Cannot clone TypedArray"));
    };
    let ta = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const TypedArrayCell) };
    if crate::typed_array::is_typed_array_detached(vm, ta) {
        return Err(vm.make_type_error("Cannot clone detached TypedArray"));
    }
    let elem_len = crate::typed_array::typed_array_effective_len(vm, ta);
    let byte_off = ta.byte_offset as usize;
    let byte_len = ta.byte_len as usize;
    #[cfg(feature = "shared-memory")]
    if vm.heap.ept.is_shared_buffer(ta.ept_handle) {
        let src_ab = ta.buffer;
        let new_ab = crate::typed_array_shared::structured_clone_shared_ab(vm, src_ab)?;
        let new_ta = crate::typed_array::alloc_typed_array_view(vm, kind, new_ab, byte_off, elem_len)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        return Ok(Value::from_object(new_ta));
    }
    let _ = val;
    let Some(bytes) = (unsafe {
        vm.heap
            .ept
            .resolve_subslice(ta.ept_handle, ibex_heap::EPT_KIND_BUFFER, byte_off, byte_len)
            .map(|s| s.to_vec())
    }) else {
        return Err(vm.make_type_error("Cannot clone detached TypedArray"));
    };
    let new_ta = crate::typed_array::alloc_typed_array(vm, kind, elem_len)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    if byte_len > 0 {
        let dst_h = unsafe {
            (*(vm.heap.ptr_to_raw(new_ta) as *const TypedArrayCell)).ept_handle
        };
        if let Some(dst) = unsafe {
            vm.heap
                .ept
                .resolve_subslice_mut(dst_h, ibex_heap::EPT_KIND_BUFFER, 0, byte_len)
        } {
            dst.copy_from_slice(&bytes);
        }
    }
    Ok(Value::from_object(new_ta))
}

fn clone_dataview_subsys(vm: &mut Vm, val: Value) -> Result<Option<Value>, Value> {
    let Some((ab_ptr, off, len)) = crate::dataview::try_dataview_parts(vm, val) else {
        return Ok(None);
    };
    #[cfg(feature = "shared-memory")]
    if crate::typed_array_shared::is_ab_shared_atomic(vm, ab_ptr) {
        let new_ab = crate::typed_array_shared::structured_clone_shared_ab(vm, ab_ptr)?;
        let r_ab = vm.push_root(Value::from_object(new_ab));
        let ab_live = vm.root_at(r_ab).as_ptr().unwrap();
        let dv = crate::dataview::alloc_dataview(vm, ab_live, off, len).map_err(|_| {
            vm.pop_roots(r_ab);
            vm.make_range_error("Out of memory")
        })?;
        vm.pop_roots(r_ab);
        return Ok(Some(Value::from_object(dv)));
    }
    let ab = unsafe { &*(vm.heap.ptr_to_raw(ab_ptr) as *const ibex_heap::ArrayBufferCell) };
    let Some(bytes) = (unsafe {
        vm.heap
            .ept
            .resolve_subslice(ab.ept_handle, ibex_heap::EPT_KIND_BUFFER, off, len)
            .map(|s| s.to_vec())
    }) else {
        return Err(vm.make_type_error("Cannot clone detached DataView"));
    };
    let new_ab = alloc_array_buffer(vm, len).map_err(|_| vm.make_range_error("Out of memory"))?;
    if len > 0 {
        let dst_h = unsafe {
            (*(vm.heap.ptr_to_raw(new_ab) as *const ibex_heap::ArrayBufferCell)).ept_handle
        };
        if let Some(dst) = unsafe {
            vm.heap
                .ept
                .resolve_subslice_mut(dst_h, ibex_heap::EPT_KIND_BUFFER, 0, len)
        } {
            dst.copy_from_slice(&bytes);
        }
    }
    let r_ab = vm.push_root(Value::from_object(new_ab));
    let ab_live = vm.root_at(r_ab).as_ptr().unwrap();
    let dv = crate::dataview::alloc_dataview(vm, ab_live, 0, len).map_err(|_| {
        vm.pop_roots(r_ab);
        vm.make_range_error("Out of memory")
    })?;
    vm.pop_roots(r_ab);
    Ok(Some(Value::from_object(dv)))
}

pub static TYPED_ARRAY_HOOKS: TypedArrayHooks = TypedArrayHooks {
    init: init_typed_array_subsys,
    call_builtin: call_typed_array_subsys,
    get_prop: crate::typed_array_es2024::ta_get_prop,
    put_prop: crate::typed_array_es2024::ta_put_prop,
    delete_prop: crate::typed_array_es2024::ta_delete_prop,
    get_val: crate::typed_array::typed_array_get_val,
    set_val: crate::typed_array::typed_array_set_val,
    has_prop_numeric: crate::typed_array_es2024::ta_has_prop_numeric,
    define_own_prop: crate::typed_array_es2024::ta_define_own_prop,
    get_own_prop_desc: crate::typed_array_es2024::ta_get_own_prop_desc,
    valid_index: crate::typed_array_es2024::valid_ta_index,
    effective_len: crate::typed_array::typed_array_effective_len,
    effective_byte_len: crate::typed_array::typed_array_effective_byte_len,
    is_detached: crate::typed_array::is_typed_array_detached,
    resolve_bytes_ro: crate::typed_array::ta_resolve_bytes_ro,
    get_f64: crate::typed_array::typed_array_get_f64,
    is_dataview: crate::dataview::is_dataview,
    clone_ta: clone_typed_array_subsys,
    clone_dataview: clone_dataview_subsys,
};

// ---------------------------------------------------------------------------
// 5. Collections subsystem (Map / Set / WeakMap / WeakSet / WeakRef)
// ---------------------------------------------------------------------------

fn init_collections_subsys(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.map_proto = alloc_object_with_proto(vm, op, 12)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.set_proto = alloc_object_with_proto(vm, op, 12)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.weakmap_proto = alloc_object_with_proto(vm, op, 8)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.weakset_proto = alloc_object_with_proto(vm, op, 8)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.weakref_proto = alloc_object_with_proto(vm, op, 4)?;

    let iter_sym_key = crate::collections::symbol_to_prop_key(crate::collections::SYM_ITERATOR);
    let sym_species_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_SPECIES);

    for (n, id) in [
        ("get", BuiltinId::MapGet),
        ("set", BuiltinId::MapSet),
        ("has", BuiltinId::MapHas),
        ("delete", BuiltinId::MapDelete),
        ("clear", BuiltinId::MapClear),
        ("forEach", BuiltinId::MapForEach),
        ("keys", BuiltinId::MapKeys),
        ("values", BuiltinId::MapValues),
        ("entries", BuiltinId::MapEntries),
    ] {
        def_method(vm, vm.roots.intrinsics.map_proto, n, id)?;
    }
    let a_entries = vm.roots.atoms.intern("entries");
    let map_entries =
        crate::object::get_prop_by_atom(vm, Value::from_object(vm.roots.intrinsics.map_proto), a_entries);
    let mp = vm.roots.intrinsics.map_proto;
    def_non_enum_val(vm, mp, &iter_sym_key, map_entries)?;
    define_getter(vm, vm.roots.intrinsics.map_proto, "size", BuiltinId::MapSizeGetter)?;
    vm.roots.intrinsics.map_ctor = alloc_native_fn(vm, BuiltinId::MapCtor as u32, "Map", 0)?;
    let mp = vm.roots.intrinsics.map_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.map_ctor, "prototype", Value::from_object(mp), false, false, false)?;
    def_method(vm, vm.roots.intrinsics.map_ctor, "groupBy", BuiltinId::MapGroupBy)?;
    define_getter(vm, vm.roots.intrinsics.map_ctor, &sym_species_k, BuiltinId::ReturnThisSpecies)?;

    for (n, id) in [
        ("add", BuiltinId::SetAdd),
        ("has", BuiltinId::SetHas),
        ("delete", BuiltinId::SetDelete),
        ("clear", BuiltinId::SetClear),
        ("forEach", BuiltinId::SetForEach),
        ("values", BuiltinId::SetValues),
        ("entries", BuiltinId::SetEntries),
    ] {
        def_method(vm, vm.roots.intrinsics.set_proto, n, id)?;
    }
    let a_vals = vm.roots.atoms.intern("values");
    let set_vals =
        crate::object::get_prop_by_atom(vm, Value::from_object(vm.roots.intrinsics.set_proto), a_vals);
    let r_sv = vm.push_root(set_vals);
    let sp = vm.roots.intrinsics.set_proto;
    def_non_enum_val(vm, sp, "keys", vm.root_at(r_sv))?;
    let sp = vm.roots.intrinsics.set_proto;
    def_non_enum_val(vm, sp, &iter_sym_key, vm.root_at(r_sv))?;
    vm.pop_roots(r_sv);
    define_getter(vm, vm.roots.intrinsics.set_proto, "size", BuiltinId::SetSizeGetter)?;
    vm.roots.intrinsics.set_ctor = alloc_native_fn(vm, BuiltinId::SetCtor as u32, "Set", 0)?;
    let setp = vm.roots.intrinsics.set_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.set_ctor, "prototype", Value::from_object(setp), false, false, false)?;
    define_getter(vm, vm.roots.intrinsics.set_ctor, &sym_species_k, BuiltinId::ReturnThisSpecies)?;

    for (n, id) in [
        ("get", BuiltinId::WeakMapGet),
        ("set", BuiltinId::WeakMapSet),
        ("has", BuiltinId::WeakMapHas),
        ("delete", BuiltinId::WeakMapDelete),
    ] {
        def_method(vm, vm.roots.intrinsics.weakmap_proto, n, id)?;
    }
    vm.roots.intrinsics.weakmap_ctor = alloc_native_fn(vm, BuiltinId::WeakMapCtor as u32, "WeakMap", 0)?;
    let wmp = vm.roots.intrinsics.weakmap_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.weakmap_ctor, "prototype", Value::from_object(wmp), false, false, false)?;

    for (n, id) in [
        ("add", BuiltinId::WeakSetAdd),
        ("has", BuiltinId::WeakSetHas),
        ("delete", BuiltinId::WeakSetDelete),
    ] {
        def_method(vm, vm.roots.intrinsics.weakset_proto, n, id)?;
    }
    vm.roots.intrinsics.weakset_ctor = alloc_native_fn(vm, BuiltinId::WeakSetCtor as u32, "WeakSet", 0)?;
    let wsp = vm.roots.intrinsics.weakset_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.weakset_ctor, "prototype", Value::from_object(wsp), false, false, false)?;

    def_method(vm, vm.roots.intrinsics.weakref_proto, "deref", BuiltinId::WeakRefDeref)?;
    vm.roots.intrinsics.weakref_ctor = alloc_native_fn(vm, BuiltinId::WeakRefCtor as u32, "WeakRef", 0)?;
    let wrp = vm.roots.intrinsics.weakref_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.weakref_ctor, "prototype", Value::from_object(wrp), false, false, false)?;

    for (name, c) in [
        ("Map", vm.roots.intrinsics.map_ctor),
        ("Set", vm.roots.intrinsics.set_ctor),
        ("WeakMap", vm.roots.intrinsics.weakmap_ctor),
        ("WeakSet", vm.roots.intrinsics.weakset_ctor),
        ("WeakRef", vm.roots.intrinsics.weakref_ctor),
    ] {
        def_non_enum_val(vm, vm.roots.intrinsics.global_obj, name, Value::from_object(c))?;
    }
    Ok(())
}

fn call_collections_subsys(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
    _bound_cap: u32,
) -> Result<Value, Value> {
    match id {
        BuiltinId::MapCtor => crate::collections::builtin_map_ctor(vm, args),
        BuiltinId::MapGet => crate::collections::builtin_map_method(vm, this, args, 0),
        BuiltinId::MapSet => crate::collections::builtin_map_method(vm, this, args, 1),
        BuiltinId::MapHas => crate::collections::builtin_map_method(vm, this, args, 2),
        BuiltinId::MapDelete => crate::collections::builtin_map_method(vm, this, args, 3),
        BuiltinId::MapClear => crate::collections::builtin_map_method(vm, this, args, 4),
        BuiltinId::MapForEach => crate::collections::builtin_map_method(vm, this, args, 5),
        BuiltinId::MapKeys => crate::collections::builtin_map_method(vm, this, args, 6),
        BuiltinId::MapValues => crate::collections::builtin_map_method(vm, this, args, 7),
        BuiltinId::MapEntries => crate::collections::builtin_map_method(vm, this, args, 8),
        BuiltinId::MapGroupBy => crate::es2024_wave::builtin_map_group_by(vm, args),
        BuiltinId::MapSizeGetter => {
            crate::es2024_wave::builtin_collection_size_getter(vm, this, CellKind::Map)
        }
        BuiltinId::SetCtor => crate::collections::builtin_set_ctor(vm, args),
        BuiltinId::SetAdd => crate::collections::builtin_set_method(vm, this, args, 0),
        BuiltinId::SetHas => crate::collections::builtin_set_method(vm, this, args, 1),
        BuiltinId::SetDelete => crate::collections::builtin_set_method(vm, this, args, 2),
        BuiltinId::SetClear => crate::collections::builtin_set_method(vm, this, args, 3),
        BuiltinId::SetForEach => crate::collections::builtin_set_method(vm, this, args, 4),
        BuiltinId::SetValues => crate::collections::builtin_set_method(vm, this, args, 5),
        BuiltinId::SetEntries => crate::collections::builtin_set_method(vm, this, args, 6),
        BuiltinId::SetSizeGetter => {
            crate::es2024_wave::builtin_collection_size_getter(vm, this, CellKind::Set)
        }
        BuiltinId::WeakMapCtor => crate::collections::builtin_weakmap_ctor(vm, args),
        BuiltinId::WeakMapGet => crate::collections::builtin_weakmap_method(vm, this, args, 0),
        BuiltinId::WeakMapSet => crate::collections::builtin_weakmap_method(vm, this, args, 1),
        BuiltinId::WeakMapHas => crate::collections::builtin_weakmap_method(vm, this, args, 2),
        BuiltinId::WeakMapDelete => crate::collections::builtin_weakmap_method(vm, this, args, 3),
        BuiltinId::WeakSetCtor => crate::collections::builtin_weakset_ctor(vm, args),
        BuiltinId::WeakSetAdd => crate::collections::builtin_weakset_method(vm, this, args, 0),
        BuiltinId::WeakSetHas => crate::collections::builtin_weakset_method(vm, this, args, 1),
        BuiltinId::WeakSetDelete => crate::collections::builtin_weakset_method(vm, this, args, 2),
        BuiltinId::WeakRefCtor => crate::weakref::builtin_weakref_ctor(vm, args),
        BuiltinId::WeakRefDeref => crate::weakref::builtin_weakref_deref(vm, this),
        _ => Err(vm.make_type_error("unsupported Collections builtin")),
    }
}

fn alloc_weakmap_subsys(vm: &mut Vm) -> Result<Value, Value> {
    crate::collections::builtin_weakmap_ctor(vm, &[])
}

pub static COLLECTIONS_HOOKS: CollectionsHooks = CollectionsHooks {
    init: init_collections_subsys,
    call_builtin: call_collections_subsys,
    map_get: crate::collections::map_get,
    map_set: crate::collections::map_set,
    alloc_weakmap: alloc_weakmap_subsys,
};

// ---------------------------------------------------------------------------
// 6. Promise subsystem (Promise + queueMicrotask + microtask draining)
// ---------------------------------------------------------------------------

fn init_promise_subsys(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.promise_proto = alloc_object_with_proto(vm, op, 4)?;
    def_method(vm, vm.roots.intrinsics.promise_proto, "then", BuiltinId::PromiseThen)?;
    def_method(vm, vm.roots.intrinsics.promise_proto, "catch", BuiltinId::PromiseCatch)?;
    def_method(vm, vm.roots.intrinsics.promise_proto, "finally", BuiltinId::PromiseFinally)?;
    vm.roots.intrinsics.promise_ctor = alloc_native_fn(vm, BuiltinId::PromiseCtor as u32, "Promise", 0)?;
    let pp = vm.roots.intrinsics.promise_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.promise_ctor, "prototype", Value::from_object(pp), false, false, false)?;
    for (n, id) in [
        ("resolve", BuiltinId::PromiseResolve),
        ("reject", BuiltinId::PromiseReject),
        ("all", BuiltinId::PromiseAll),
        ("race", BuiltinId::PromiseRace),
        ("allSettled", BuiltinId::PromiseAllSettled),
        ("any", BuiltinId::PromiseAny),
        ("withResolvers", BuiltinId::PromiseWithResolvers),
    ] {
        def_method(vm, vm.roots.intrinsics.promise_ctor, n, id)?;
    }
    let sym_species_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_SPECIES);
    define_getter(vm, vm.roots.intrinsics.promise_ctor, &sym_species_k, BuiltinId::ReturnThisSpecies)?;
    let v = Value::from_object(vm.roots.intrinsics.promise_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Promise", v)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "queueMicrotask", BuiltinId::QueueMicrotask)
}

fn call_promise_subsys(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
    bound_cap: u32,
) -> Result<Value, Value> {
    match id {
        BuiltinId::PromiseCtor => crate::promise::builtin_promise_ctor(vm, args),
        BuiltinId::PromiseResolve => {
            if bound_cap == 1 {
                crate::promise::invoke_resolve_thenable_job(vm, this, args)
            } else {
                crate::promise_es2024::builtin_promise_resolve_es2024(vm, this, args)
            }
        }
        BuiltinId::PromiseReject => crate::promise_es2024::builtin_promise_reject_es2024(vm, this, args),
        BuiltinId::PromiseAll => crate::promise_es2024::builtin_promise_combinator_es2024(vm, this, 0, args),
        BuiltinId::PromiseRace => crate::promise_es2024::builtin_promise_combinator_es2024(vm, this, 1, args),
        BuiltinId::PromiseAllSettled => crate::promise_es2024::builtin_promise_combinator_es2024(vm, this, 2, args),
        BuiltinId::PromiseAny => crate::promise_es2024::builtin_promise_combinator_es2024(vm, this, 3, args),
        BuiltinId::PromiseWithResolvers => crate::promise_es2024::builtin_promise_with_resolvers_es2024(vm, this),
        BuiltinId::PromiseThen => crate::promise_es2024::builtin_promise_then_es2024(vm, this, args),
        BuiltinId::PromiseCatch => crate::promise_es2024::builtin_promise_catch_es2024(vm, this, args),
        BuiltinId::PromiseFinally => {
            if bound_cap != 0 {
                crate::promise::builtin_promise_finally(vm, this, args, bound_cap)
            } else {
                crate::promise_es2024::builtin_promise_finally_es2024(vm, this, args)
            }
        }
        BuiltinId::QueueMicrotask => crate::promise::builtin_queue_microtask(vm, args),
        BuiltinId::PromiseCapExecutor => crate::promise_es2024::builtin_promise_cap_executor(vm, this, args),
        BuiltinId::PromiseFinallyHandler => crate::promise_es2024::builtin_promise_finally_handler(vm, args),
        BuiltinId::PromiseCombCallback => crate::promise_es2024::builtin_promise_comb_callback(vm, this, args),
        BuiltinId::AwaitPromiseThen => crate::promise_es2024::builtin_await_promise_then(vm, args),
        BuiltinId::AsyncFromSyncFulfill => {
            crate::promise_es2024::builtin_async_from_sync_fulfill(vm, args, bound_cap)
        }
        _ => Err(vm.make_type_error("unsupported Promise builtin")),
    }
}

fn reject_promise_subsys(vm: &mut Vm, p: HeapPtr32, reason: Value) -> Result<(), OutOfMemory> {
    crate::promise::settle_promise(vm, p, crate::promise::PROMISE_REJECTED, reason)
}

fn make_rejected_promise_subsys(vm: &mut Vm, err: Value) -> Result<Value, Value> {
    crate::promise::builtin_promise_reject(vm, &[err])
}

fn invoke_bound_promise_cb_subsys(
    vm: &mut Vm,
    cb_id: u32,
    args: &[Value],
) -> Option<Result<Value, Value>> {
    // @ref LLP 0007.018#25-async-promise-resolver-fast-path-promise_es2024rs-promisers-builtinsrs-dispatch_fast_w16c — zero-clone fast dispatch for PromiseResolve/PromiseReject
    match vm.roots.bound_callbacks.get(cb_id as usize)? {
        BoundCallback::PromiseResolve { promise, settled_id } => {
            let (promise, settled_id) = (*promise, *settled_id);
            let p_hdr = unsafe { *(vm.heap.ptr_to_raw(promise) as *const CellHeader) };
            if vm.roots.promise_settled[settled_id as usize]
                || p_hdr.aux() != crate::promise::PROMISE_PENDING
            {
                return Some(Ok(Value::UNDEFINED));
            }
            vm.roots.promise_settled[settled_id as usize] = true;
            unsafe {
                (*(vm.heap.ptr_to_raw(promise) as *mut CellHeader)).meta |= 0x2000;
            }
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            return Some(
                crate::promise::resolve_promise(vm, promise, val)
                    .map(|()| Value::UNDEFINED)
                    .map_err(|_| vm.make_range_error("Out of memory")),
            );
        }
        BoundCallback::PromiseReject { promise, settled_id } => {
            let (promise, settled_id) = (*promise, *settled_id);
            let p_hdr = unsafe { *(vm.heap.ptr_to_raw(promise) as *const CellHeader) };
            if vm.roots.promise_settled[settled_id as usize]
                || p_hdr.aux() != crate::promise::PROMISE_PENDING
            {
                return Some(Ok(Value::UNDEFINED));
            }
            vm.roots.promise_settled[settled_id as usize] = true;
            unsafe {
                (*(vm.heap.ptr_to_raw(promise) as *mut CellHeader)).meta |= 0x2000;
            }
            let reason = args.first().copied().unwrap_or(Value::UNDEFINED);
            return Some(
                crate::promise::settle_promise(vm, promise, crate::promise::PROMISE_REJECTED, reason)
                    .map(|()| Value::UNDEFINED)
                    .map_err(|_| vm.make_range_error("Out of memory")),
            );
        }
        _ => {}
    }
    let cb = vm.roots.bound_callbacks.get(cb_id as usize)?.clone();
    match cb {
        BoundCallback::PromiseFinally { on_finally, is_reject } => {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            let saved = vm.push_root(val);
            let call_res = vm.call_value(on_finally, Value::UNDEFINED, &[]);
            let orig = vm.root_at(saved);
            vm.pop_roots(saved);
            Some(match call_res {
                Err(e) => Err(e),
                Ok(_) if is_reject => Err(orig),
                Ok(_) => Ok(orig),
            })
        }
        BoundCallback::PromiseCombStep {
            kind,
            is_reject,
            index,
            out_promise,
            results_arr,
            counter_id,
            settled_id,
        } => {
            let val = args.first().copied().unwrap_or(Value::UNDEFINED);
            Some(crate::promise::invoke_comb_step(
                vm,
                kind,
                is_reject,
                index,
                out_promise,
                results_arr,
                counter_id,
                settled_id,
                val,
            ))
        }
        _ => None,
    }
}

pub static PROMISE_HOOKS: PromiseHooks = PromiseHooks {
    init: init_promise_subsys,
    call_builtin: call_promise_subsys,
    drain_microtasks: crate::promise::drain_microtasks,
    drain_stepped: crate::promise::drain_microtasks_stepped,
    resolve_promise: crate::promise::resolve_promise,
    reject_promise: reject_promise_subsys,
    try_invoke_finally_cb: crate::promise::try_invoke_promise_finally_cb,
    invoke_bound_promise_cb: invoke_bound_promise_cb_subsys,
    make_rejected: make_rejected_promise_subsys,
};

// ---------------------------------------------------------------------------
// 7. URI encoding & structuredClone subsystem
// ---------------------------------------------------------------------------

fn init_uri_clone_subsys(vm: &mut Vm) -> Result<(), OutOfMemory> {
    for (n, id) in [
        ("encodeURI", BuiltinId::EncodeURI),
        ("decodeURI", BuiltinId::DecodeURI),
        ("encodeURIComponent", BuiltinId::EncodeURIComponent),
        ("decodeURIComponent", BuiltinId::DecodeURIComponent),
        ("structuredClone", BuiltinId::StructuredClone),
    ] {
        def_method(vm, vm.roots.intrinsics.global_obj, n, id)?;
    }
    Ok(())
}

pub static URI_CLONE_HOOKS: UriCloneHooks = UriCloneHooks {
    init: init_uri_clone_subsys,
    call_builtin: crate::builtins_extra::dispatch_uri_or_clone,
};
