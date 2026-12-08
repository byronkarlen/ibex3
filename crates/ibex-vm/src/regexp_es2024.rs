//! ES2024 generic `RegExp.prototype[Symbol.{match, matchAll, replace, search, split}]`,
//! `%RegExpStringIteratorPrototype%`, `SpeciesConstructor`, and `String.prototype.{match,
//! matchAll, search, split}` Symbol dispatch.

use crate::array::{alloc_array, array_push};
use crate::builtins::BuiltinId;
use crate::coerce::{to_number, to_string_val};
use crate::collections::{
    SYM_MATCH, SYM_MATCH_ALL, SYM_SEARCH, SYM_SPECIES, SYM_SPLIT, SYM_TO_STRING_TAG, same_value,
    symbol_to_prop_key,
};
use crate::object::{
    alloc_native_fn, alloc_object_with_proto, get_prop_by_atom, get_prop_result,
    put_own_prop_unchecked, put_prop_with_ic, to_int32,
};
use crate::string::value_to_bool;
use crate::string_es2024::{
    alloc_utf16_units, is_regexp_es2024, require_coercible_str, value_to_utf16_units,
};
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind, ElementsKind, RegExpCell};
use ibex_value::{HeapPtr32, Value};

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
        .intern_symbol(SYM_SPECIES);
    let s = get_prop_result(scope.vm(), c, a_spec, None)?;
    if s.is_undefined() || s.is_null() {
        return Ok(scope.get(h_def));
    }
    if !crate::es2024_ops::is_constructor(scope.vm_ref(), s) {
        return Err(scope.vm().make_type_error("Species is not a constructor"));
    }
    Ok(s)
}

#[inline]
fn to_length_val(vm: &mut Vm, val: Value) -> Result<u64, Value> {
    let n = to_number(vm, val)?;
    if n.is_nan() || n <= 0.0 {
        Ok(0)
    } else if n.is_infinite() {
        Ok(crate::array_generic::MAX_SAFE_INT)
    } else {
        Ok((n.trunc() as u64).min(crate::array_generic::MAX_SAFE_INT))
    }
}

/// ES2024 §22.2.7.2 `AdvanceStringIndex(S, index, unicode)`.
#[inline]
fn advance_u16_index(units: &[u16], index: usize, unicode: bool) -> usize {
    if !unicode || index + 1 >= units.len() {
        return index.saturating_add(1);
    }
    let first = units[index];
    if (0xD800..=0xDBFF).contains(&first) {
        let second = units[index + 1];
        if (0xDC00..=0xDFFF).contains(&second) {
            return index + 2;
        }
    }
    index + 1
}

/// ES2024 §22.2.7.1 `RegExpExec(R, S)`.
pub fn regexp_exec(vm: &mut Vm, rx: Value, s_val: Value) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_rx = scope.root(rx);
    let h_s = scope.root(s_val);
    let a_exec = scope.vm().roots.atoms.intern("exec");
    let exec_fn = get_prop_result(scope.vm(), rx, a_exec, None)?;
    if crate::proxy::is_callable(scope.vm_ref(), exec_fn) {
        let rx_live = scope.get(h_rx);
        let s_live = scope.get(h_s);
        let res = scope.vm().call_value(exec_fn, rx_live, &[s_live])?;
        if !res.is_object() && !res.is_null() {
            return Err(scope
                .vm()
                .make_type_error("RegExp exec method must return an object or null"));
        }
        return Ok(res);
    }
    let rx_live = scope.get(h_rx);
    if !crate::regexp_js::is_regexp(scope.vm_ref(), rx_live) {
        return Err(scope
            .vm()
            .make_type_error("RegExpExec called on incompatible receiver"));
    }
    let s_live = scope.get(h_s);
    crate::regexp_js::builtin_regexp_exec(scope.vm(), rx_live, &[s_live])
}

#[inline]
pub(crate) fn refresh_regexp_proto_clean_epoch(vm: &mut Vm) -> bool {
    if vm.state.regexp_replace_valid_epoch == vm.shapes.proto_epoch {
        return true;
    }
    if !crate::object_fast::is_regexp_proto_clean(vm) {
        return false;
    }
    let proto = vm.roots.intrinsics.regexp_proto;
    let rp = Value::from_object(proto);
    let a_test = vm.roots.atoms.intern("test");
    let v = get_prop_by_atom(vm, rp, a_test);
    let test_ok = v.is_object() && unsafe {
        let h = *(vm.heap.ptr_to_raw(v.as_ptr().unwrap()) as *const CellHeader);
        h.kind() == Some(CellKind::NativeFn) && h.extra == BuiltinId::RegExpTest as u32
    };
    if test_ok {
        vm.state.regexp_replace_valid_epoch = vm.shapes.proto_epoch;
        true
    } else {
        false
    }
}

#[inline]
pub(crate) fn is_plain_fast_regexp_replace(vm: &mut Vm, rx: Value) -> bool {
    if !crate::regexp_js::is_regexp(vm, rx) {
        return false;
    }
    let ptr = rx.as_ptr().unwrap();
    let (proto, props, cid, flags, last_index, frozen) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(ptr) as *const RegExpCell);
        (c.proto, c.props, c.header.extra, c.flags, c.last_index, c.header.is_frozen_cell())
    };
    if frozen
        || proto != vm.roots.intrinsics.regexp_proto
        || !props.is_null()
        || ((flags & crate::regexp::FLAG_Y) != 0 && last_index.as_smi().is_none())
    {
        return false;
    }
    if vm.regexps.get(cid).is_none_or(|c| !c.named_groups.is_empty()) {
        return false;
    }
    refresh_regexp_proto_clean_epoch(vm)
}

/// Fast-path check: true when `rx` is a native `RegExpCell` with unmodified `prototype`, `flags`,
/// `exec`, and no auxiliary own properties overriding them.
#[inline]
fn is_plain_fast_regexp(vm: &mut Vm, rx: Value) -> bool {
    if !crate::regexp_js::is_regexp(vm, rx) {
        return false;
    }
    let ptr = rx.as_ptr().unwrap();
    let (proto, props, frozen) = unsafe {
        let c = &*(vm.heap.ptr_to_raw(ptr) as *const RegExpCell);
        (c.proto, c.props, c.header.is_frozen_cell())
    };
    if frozen || proto != vm.roots.intrinsics.regexp_proto || !props.is_null() {
        return false;
    }
    let rp = Value::from_object(proto);
    let a_exec = vm.roots.atoms.intern("exec");
    let exec_fn = get_prop_by_atom(vm, rp, a_exec);
    if !exec_fn.is_object() {
        return false;
    }
    let ep = exec_fn.as_ptr().unwrap();
    let eh = unsafe { *(vm.heap.ptr_to_raw(ep) as *const CellHeader) };
    eh.kind() == Some(CellKind::NativeFn) && eh.extra == BuiltinId::RegExpExec as u32
}

/// ES2024 §22.2.6.8 `RegExp.prototype[Symbol.match](string)`.
pub fn builtin_regexp_symbol_match(vm: &mut Vm, rx: Value, arg: Value) -> Result<Value, Value> {
    if !rx.is_object() {
        return Err(vm.make_type_error("RegExp.prototype[Symbol.match] requires an object"));
    }
    let mut scope = vm.root_scope();
    let h_rx = scope.root(rx);
    let h_arg = scope.root(arg);
    let s_str = if arg.is_string() {
        arg
    } else {
        let u = value_to_utf16_units(scope.vm(), arg)?;
        let sp = alloc_utf16_units(scope.vm(), &u)?;
        Value::from_string(sp)
    };
    let h_s = scope.root(s_str);
    let _ = scope.get(h_arg);

    let rx_live = scope.get(h_rx);
    let a_flags = scope.vm().roots.atoms.intern("flags");
    let flags_v = get_prop_result(scope.vm(), rx_live, a_flags, None)?;
    let flags_s = to_string_val(scope.vm(), flags_v)?;
    if !flags_s.contains('g') {
        let rx_live = scope.get(h_rx);
        let s_live = scope.get(h_s);
        return regexp_exec(scope.vm(), rx_live, s_live);
    }

    let full_unicode = flags_s.contains('u') || flags_s.contains('v');
    let a_li = scope.vm().roots.atoms.intern("lastIndex");
    let rx_live = scope.get(h_rx);
    put_prop_with_ic(scope.vm(), rx_live, a_li, Value::from_f64(0.0), None)?;

    let s_live = scope.get(h_s);
    let su = value_to_utf16_units(scope.vm(), s_live)?;
    let out = alloc_array(scope.vm(), 4, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out));
    let mut n = 0usize;
    loop {
        if (n & 1023) == 1023 {
            scope.vm().charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
        }
        let rx_live = scope.get(h_rx);
        let s_live = scope.get(h_s);
        let res = regexp_exec(scope.vm(), rx_live, s_live)?;
        if res.is_null() {
            if n == 0 {
                return Ok(Value::NULL);
            }
            return Ok(scope.get(h_out));
        }
        let h_res = scope.root(res);
        let a0 = scope.vm().roots.atoms.intern("0");
        let m0 = get_prop_result(scope.vm(), res, a0, None)?;
        let m_u = value_to_utf16_units(scope.vm(), m0)?;
        let m_empty = m_u.is_empty();
        let m_sp = alloc_utf16_units(scope.vm(), &m_u)?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, Value::from_string(m_sp))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        let _ = scope.get(h_res);
        if m_empty {
            let rx_live = scope.get(h_rx);
            let li_v = get_prop_result(scope.vm(), rx_live, a_li, None)?;
            let this_idx = to_length_val(scope.vm(), li_v)? as usize;
            let next_idx = advance_u16_index(&su, this_idx, full_unicode);
            let rx_live = scope.get(h_rx);
            put_prop_with_ic(scope.vm(), rx_live, a_li, Value::from_f64(next_idx as f64), None)?;
        }
        n += 1;
    }
}

/// ES2024 §22.2.6.11 `RegExp.prototype[Symbol.search](string)`.
pub fn builtin_regexp_symbol_search(vm: &mut Vm, rx: Value, arg: Value) -> Result<Value, Value> {
    if !rx.is_object() {
        return Err(vm.make_type_error("RegExp.prototype[Symbol.search] requires an object"));
    }
    let mut scope = vm.root_scope();
    let h_rx = scope.root(rx);
    let s_str = if arg.is_string() {
        arg
    } else {
        let u = value_to_utf16_units(scope.vm(), arg)?;
        let sp = alloc_utf16_units(scope.vm(), &u)?;
        Value::from_string(sp)
    };
    let h_s = scope.root(s_str);

    let a_li = scope.vm().roots.atoms.intern("lastIndex");
    let rx_live = scope.get(h_rx);
    let prev_li = get_prop_result(scope.vm(), rx_live, a_li, None)?;
    let h_prev = scope.root(prev_li);
    if !same_value(scope.vm_ref(), prev_li, Value::from_f64(0.0)) {
        let rx_live = scope.get(h_rx);
        put_prop_with_ic(scope.vm(), rx_live, a_li, Value::from_f64(0.0), None)?;
    }
    let rx_live = scope.get(h_rx);
    let s_live = scope.get(h_s);
    let res = regexp_exec(scope.vm(), rx_live, s_live)?;
    let h_res = scope.root(res);
    let rx_live = scope.get(h_rx);
    let cur_li = get_prop_result(scope.vm(), rx_live, a_li, None)?;
    let prev_live = scope.get(h_prev);
    if !same_value(scope.vm_ref(), cur_li, prev_live) {
        let rx_live = scope.get(h_rx);
        put_prop_with_ic(scope.vm(), rx_live, a_li, prev_live, None)?;
    }
    let res_live = scope.get(h_res);
    if res_live.is_null() {
        return Ok(Value::from_f64(-1.0));
    }
    let a_idx = scope.vm().roots.atoms.intern("index");
    get_prop_result(scope.vm(), res_live, a_idx, None)
}

/// ES2024 §22.1.3.18.1 `GetSubstitution(matched, str, position, captures, namedCaptures, replacement)`.
fn get_substitution_regexp(
    vm: &mut Vm,
    matched: &[u16],
    full: &[u16],
    position: usize,
    captures: &[Option<Vec<u16>>],
    named_captures: Value,
    repl: &[u16],
) -> Result<Vec<u16>, Value> {
    let mut scope = vm.root_scope();
    let h_nc = scope.root(named_captures);
    let mut out = Vec::with_capacity(repl.len());
    let mut i = 0usize;
    let tail_pos = (position + matched.len()).min(full.len());
    while i < repl.len() {
        if repl[i] == b'$' as u16 && i + 1 < repl.len() {
            let next = repl[i + 1];
            if next == b'$' as u16 {
                out.push(b'$' as u16);
                i += 2;
                continue;
            } else if next == b'&' as u16 {
                out.extend_from_slice(matched);
                i += 2;
                continue;
            } else if next == b'`' as u16 {
                out.extend_from_slice(&full[..position]);
                i += 2;
                continue;
            } else if next == b'\'' as u16 {
                out.extend_from_slice(&full[tail_pos..]);
                i += 2;
                continue;
            } else if (b'0' as u16..=b'9' as u16).contains(&next) {
                let d1 = (next - b'0' as u16) as usize;
                let mut two_digit = None;
                if i + 2 < repl.len()
                    && (b'0' as u16..=b'9' as u16).contains(&repl[i + 2])
                {
                    let d2 = (repl[i + 2] - b'0' as u16) as usize;
                    let nn = d1 * 10 + d2;
                    if nn >= 1 && nn <= captures.len() {
                        two_digit = Some(nn);
                    }
                }
                if let Some(nn) = two_digit {
                    if let Some(cap) = &captures[nn - 1] {
                        out.extend_from_slice(cap);
                    }
                    i += 3;
                    continue;
                } else if d1 >= 1 && d1 <= captures.len() {
                    if let Some(cap) = &captures[d1 - 1] {
                        out.extend_from_slice(cap);
                    }
                    i += 2;
                    continue;
                }
            } else if next == b'<' as u16
                && !scope.get(h_nc).is_undefined()
                && let Some(close) = repl[i + 2..].iter().position(|&u| u == b'>' as u16)
            {
                let name_u = &repl[i + 2..i + 2 + close];
                let name = String::from_utf16_lossy(name_u);
                let atom = scope.vm().roots.atoms.intern(&name);
                let nc = scope.get(h_nc);
                let cap_v = get_prop_result(scope.vm(), nc, atom, None)?;
                if !cap_v.is_undefined() {
                    let cu = value_to_utf16_units(scope.vm(), cap_v)?;
                    out.extend_from_slice(&cu);
                }
                i = i + 2 + close + 1;
                continue;
            }
        }
        out.push(repl[i]);
        i += 1;
    }
    Ok(out)
}

/// ES2024 §22.2.6.10 `RegExp.prototype[Symbol.replace](string, replaceValue)`.
pub fn builtin_regexp_symbol_replace(
    vm: &mut Vm,
    rx: Value,
    arg_s: Value,
    arg_repl: Value,
) -> Result<Value, Value> {
    if !rx.is_object() {
        return Err(vm.make_type_error("RegExp.prototype[Symbol.replace] requires an object"));
    }
    let mut scope = vm.root_scope();
    let h_rx = scope.root(rx);
    let h_repl = scope.root(arg_repl);
    let s_str = if arg_s.is_string() {
        arg_s
    } else {
        let u = value_to_utf16_units(scope.vm(), arg_s)?;
        let sp = alloc_utf16_units(scope.vm(), &u)?;
        Value::from_string(sp)
    };
    let h_s = scope.root(s_str);
    let su = value_to_utf16_units(scope.vm(), s_str)?;

    let repl_v = scope.get(h_repl);
    let fn_repl = crate::proxy::is_callable(scope.vm_ref(), repl_v);
    let repl_u = if fn_repl {
        Vec::new()
    } else {
        value_to_utf16_units(scope.vm(), repl_v)?
    };

    let rx_live = scope.get(h_rx);
    let a_flags = scope.vm().roots.atoms.intern("flags");
    let flags_v = get_prop_result(scope.vm(), rx_live, a_flags, None)?;
    let flags_s = to_string_val(scope.vm(), flags_v)?;
    let global = flags_s.contains('g');
    let full_unicode = flags_s.contains('u') || flags_s.contains('v');
    let a_li = scope.vm().roots.atoms.intern("lastIndex");

    if global {
        let rx_live = scope.get(h_rx);
        put_prop_with_ic(scope.vm(), rx_live, a_li, Value::from_f64(0.0), None)?;
    }

    let mut results = Vec::new();
    let mut steps = 0usize;
    loop {
        if (steps & 1023) == 1023 {
            scope.vm().charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
        }
        steps += 1;
        let rx_live = scope.get(h_rx);
        let s_live = scope.get(h_s);
        let res = regexp_exec(scope.vm(), rx_live, s_live)?;
        if res.is_null() {
            break;
        }
        let h_res = scope.root(res);
        results.push(h_res);
        if !global {
            break;
        }
        let a0 = scope.vm().roots.atoms.intern("0");
        let m0 = get_prop_result(scope.vm(), res, a0, None)?;
        let m_u = value_to_utf16_units(scope.vm(), m0)?;
        if m_u.is_empty() {
            let rx_live = scope.get(h_rx);
            let li_v = get_prop_result(scope.vm(), rx_live, a_li, None)?;
            let this_idx = to_length_val(scope.vm(), li_v)? as usize;
            let next_idx = advance_u16_index(&su, this_idx, full_unicode);
            let rx_live = scope.get(h_rx);
            put_prop_with_ic(scope.vm(), rx_live, a_li, Value::from_f64(next_idx as f64), None)?;
        }
    }

    let mut accumulated: Vec<u16> = Vec::with_capacity(su.len());
    let mut next_src_pos = 0usize;
    let a0 = scope.vm().roots.atoms.intern("0");
    let a_idx = scope.vm().roots.atoms.intern("index");
    let a_groups = scope.vm().roots.atoms.intern("groups");

    for h_res in results {
        let res = scope.get(h_res);
        let n_caps_len = crate::array_generic::to_length(scope.vm(), res)?;
        let n_captures = n_caps_len.saturating_sub(1).min(1000) as usize;
        let res = scope.get(h_res);
        let m0_v = get_prop_result(scope.vm(), res, a0, None)?;
        let matched_u = value_to_utf16_units(scope.vm(), m0_v)?;
        let res = scope.get(h_res);
        let pos_v = get_prop_result(scope.vm(), res, a_idx, None)?;
        let pos_f = crate::string_es2024::to_integer_or_inf(scope.vm(), pos_v)?;
        let position = if pos_f <= 0.0 {
            0usize
        } else if pos_f >= su.len() as f64 {
            su.len()
        } else {
            pos_f as usize
        };

        let mut captures: Vec<Option<Vec<u16>>> = Vec::with_capacity(n_captures);
        for n in 1..=n_captures {
            let res = scope.get(h_res);
            let an = scope.vm().roots.atoms.intern(&n.to_string());
            let cv = get_prop_result(scope.vm(), res, an, None)?;
            if cv.is_undefined() {
                captures.push(None);
            } else {
                captures.push(Some(value_to_utf16_units(scope.vm(), cv)?));
            }
        }
        let res = scope.get(h_res);
        let named_caps = get_prop_result(scope.vm(), res, a_groups, None)?;
        let h_nc = scope.root(named_caps);

        let replacement = if fn_repl {
            let mut call_args = Vec::with_capacity(n_captures + 4);
            let m_sp = alloc_utf16_units(scope.vm(), &matched_u)?;
            let mut arg_handles = vec![scope.root(Value::from_string(m_sp))];
            for cap in &captures {
                let cv = match cap {
                    Some(cu) => Value::from_string(alloc_utf16_units(scope.vm(), cu)?),
                    None => Value::UNDEFINED,
                };
                arg_handles.push(scope.root(cv));
            }
            arg_handles.push(scope.root(Value::from_f64(position as f64)));
            arg_handles.push(h_s);
            let nc_live = scope.get(h_nc);
            if !nc_live.is_undefined() {
                arg_handles.push(h_nc);
            }
            for ah in arg_handles {
                call_args.push(scope.get(ah));
            }
            let rfn = scope.get(h_repl);
            let rep_res = scope.vm().call_value(rfn, Value::UNDEFINED, &call_args)?;
            value_to_utf16_units(scope.vm(), rep_res)?
        } else {
            let nc_live = scope.get(h_nc);
            let nc_obj = if nc_live.is_undefined() {
                Value::UNDEFINED
            } else {
                crate::es2024_ops::to_object(scope.vm(), nc_live)?
            };
            get_substitution_regexp(
                scope.vm(),
                &matched_u,
                &su,
                position,
                &captures,
                nc_obj,
                &repl_u,
            )?
        };

        if position >= next_src_pos {
            accumulated.extend_from_slice(&su[next_src_pos..position]);
            accumulated.extend_from_slice(&replacement);
            next_src_pos = (position + matched_u.len()).min(su.len());
        }
    }

    if next_src_pos < su.len() {
        accumulated.extend_from_slice(&su[next_src_pos..]);
    }
    let sp = alloc_utf16_units(scope.vm(), &accumulated)?;
    Ok(Value::from_string(sp))
}

/// True when `rx` is a plain RegExp whose constructor & `RegExp[Symbol.species]` are unmodified,
/// permitting 1-pass Latin-1 splitting without constructing a temporary sticky splitter clone.
fn is_plain_fast_regexp_for_split(vm: &mut Vm, rx: Value) -> Option<HeapPtr32> {
    if !is_plain_fast_regexp_replace(vm, rx) {
        return None;
    }
    let re_ptr = rx.as_ptr()?;
    let rp = vm.roots.intrinsics.regexp_proto;
    let rctor = vm.roots.intrinsics.regexp_ctor;
    if rp.is_null() || rctor.is_null() {
        return None;
    }
    let rp_sh = unsafe { (*(vm.heap.ptr_to_raw(rp) as *const CellHeader)).extra };
    let cd = vm.shapes.lookup(rp_sh, vm.wk.constructor)?;
    if (cd.attrs & crate::shape::PROP_ACCESSOR) != 0
        || crate::object::read_own_slot(vm, rp, cd.slot) != Value::from_object(rctor)
    {
        return None;
    }
    let ctor_props = unsafe { (*(vm.heap.ptr_to_raw(rctor) as *const ibex_heap::NativeFnCell)).props };
    if !ctor_props.is_null()
        && let Some(&a_spec) = vm.roots.atoms.by_symbol.get(&crate::collections::SYM_SPECIES)
    {
        let cpsh = unsafe { (*(vm.heap.ptr_to_raw(ctor_props) as *const ibex_heap::ObjectCell)).header.extra };
        if let Some(sd) = vm.shapes.lookup(cpsh, a_spec) {
            if (sd.attrs & crate::shape::PROP_ACCESSOR) == 0 {
                return None;
            }
            let sv = crate::object::read_own_slot(vm, ctor_props, sd.slot);
            let (getter, _) = crate::descriptor::read_accessor_pair(vm, sv);
            if !getter.is_object() {
                return None;
            }
            let gh = unsafe { *(vm.heap.ptr_to_raw(getter.as_ptr().unwrap()) as *const CellHeader) };
            if gh.kind() != Some(CellKind::NativeFn)
                || gh.extra != BuiltinId::ReturnThisSpecies as u32
            {
                return None;
            }
        }
    }
    Some(re_ptr)
}

/// ES2024 §22.2.6.13 `RegExp.prototype[Symbol.split](string, limit)`.
pub fn builtin_regexp_symbol_split(
    vm: &mut Vm,
    rx: Value,
    arg_s: Value,
    arg_lim: Value,
) -> Result<Value, Value> {
    if !rx.is_object() {
        return Err(vm.make_type_error("RegExp.prototype[Symbol.split] requires an object"));
    }
    if arg_s.is_string()
        && (arg_lim.is_undefined()
            || arg_lim
                .as_f64()
                .is_some_and(|n| n.is_finite() && n >= 0.0 && n <= u32::MAX as f64 && n.trunc() == n))
        && let Some(re_ptr) = is_plain_fast_regexp_for_split(vm, rx)
    {
        let limit = arg_lim.as_f64().map_or(u32::MAX as usize, |n| n as u32 as usize);
        if limit == 0 {
            let empty = alloc_array(vm, 0, ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            return Ok(Value::from_object(empty));
        }
        let cid = unsafe { (*(vm.heap.ptr_to_raw(re_ptr) as *const RegExpCell)).header.extra };
        let compiled = vm.regexps.get(cid).unwrap().clone();
        let saved = vm.push_root(arg_s);
        let arr = alloc_array(vm, 4, ElementsKind::PackedValues)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let arr_root = vm.push_root(Value::from_object(arr));
        match crate::regexp_dfa::try_fast_split_latin1(vm, saved, arr_root, &compiled, limit) {
            Ok(true) => {
                let out = vm.root_at(arr_root);
                vm.pop_roots(saved);
                return Ok(out);
            }
            Ok(false) => vm.pop_roots(saved),
            Err(e) => {
                vm.pop_roots(saved);
                return Err(e);
            }
        }
    }
    let mut scope = vm.root_scope();
    let h_rx = scope.root(rx);
    let h_lim = scope.root(arg_lim);
    let s_str = if arg_s.is_string() {
        arg_s
    } else {
        let u = value_to_utf16_units(scope.vm(), arg_s)?;
        let sp = alloc_utf16_units(scope.vm(), &u)?;
        Value::from_string(sp)
    };
    let h_s = scope.root(s_str);

    let re_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.regexp_ctor);
    let rx_live = scope.get(h_rx);
    let c = species_constructor(scope.vm(), rx_live, re_ctor)?;
    let h_c = scope.root(c);

    let rx_live = scope.get(h_rx);
    let a_flags = scope.vm().roots.atoms.intern("flags");
    let flags_v = get_prop_result(scope.vm(), rx_live, a_flags, None)?;
    let flags_s = to_string_val(scope.vm(), flags_v)?;
    let unicode_matching = flags_s.contains('u') || flags_s.contains('v');
    let new_flags = if flags_s.contains('y') {
        flags_s
    } else {
        format!("{flags_s}y")
    };
    let nf_sp = scope
        .vm()
        .alloc_str(&new_flags)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_nf = scope.root(Value::from_string(nf_sp));

    let c_live = scope.get(h_c);
    let rx_live = scope.get(h_rx);
    let nf_live = scope.get(h_nf);
    let splitter = crate::es2024_wave2::construct_value(scope.vm(), c_live, &[rx_live, nf_live])?;
    let h_splitter = scope.root(splitter);

    let out = alloc_array(scope.vm(), 4, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out));

    let lim_arg = scope.get(h_lim);
    let lim: u32 = if lim_arg.is_undefined() {
        u32::MAX
    } else {
        to_int32(to_number(scope.vm(), lim_arg)?) as u32
    };
    if lim == 0 {
        return Ok(scope.get(h_out));
    }

    let s_live = scope.get(h_s);
    let su = value_to_utf16_units(scope.vm(), s_live)?;
    let size = su.len();
    if size == 0 {
        let sp_live = scope.get(h_splitter);
        let s_live = scope.get(h_s);
        let z = regexp_exec(scope.vm(), sp_live, s_live)?;
        if !z.is_null() {
            return Ok(scope.get(h_out));
        }
        let o = scope.get_ptr(h_out);
        let s_live = scope.get(h_s);
        array_push(scope.vm(), o, s_live)
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        return Ok(scope.get(h_out));
    }

    let a_li = scope.vm().roots.atoms.intern("lastIndex");
    let mut p = 0usize;
    let mut q = 0usize;
    let mut length_a: u32 = 0;
    let mut steps = 0usize;
    while q < size {
        if (steps & 1023) == 1023 {
            scope.vm().charge_runtime_fuel(1024).map_err(|_| Value::UNDEFINED)?;
        }
        steps += 1;
        let sp_live = scope.get(h_splitter);
        put_prop_with_ic(scope.vm(), sp_live, a_li, Value::from_f64(q as f64), None)?;
        let sp_live = scope.get(h_splitter);
        let s_live = scope.get(h_s);
        let z = regexp_exec(scope.vm(), sp_live, s_live)?;
        if z.is_null() {
            q = advance_u16_index(&su, q, unicode_matching);
            continue;
        }
        let h_z = scope.root(z);
        let sp_live = scope.get(h_splitter);
        let li_v = get_prop_result(scope.vm(), sp_live, a_li, None)?;
        let e = (to_length_val(scope.vm(), li_v)? as usize).min(size);
        if e == p {
            q = advance_u16_index(&su, q, unicode_matching);
            continue;
        }
        let t_sp = alloc_utf16_units(scope.vm(), &su[p..q])?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, Value::from_string(t_sp))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        length_a += 1;
        if length_a == lim {
            return Ok(scope.get(h_out));
        }
        p = e;
        let z_live = scope.get(h_z);
        let num_caps = crate::array_generic::to_length(scope.vm(), z_live)?
            .saturating_sub(1)
            .min(1000) as usize;
        for i in 1..=num_caps {
            let z_live = scope.get(h_z);
            let ai = scope.vm().roots.atoms.intern(&i.to_string());
            let next_cap = get_prop_result(scope.vm(), z_live, ai, None)?;
            let o = scope.get_ptr(h_out);
            array_push(scope.vm(), o, next_cap)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            length_a += 1;
            if length_a == lim {
                return Ok(scope.get(h_out));
            }
        }
        q = p;
    }

    let tail_sp = alloc_utf16_units(scope.vm(), &su[p..size])?;
    let o = scope.get_ptr(h_out);
    array_push(scope.vm(), o, Value::from_string(tail_sp))
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_out))
}

/// Obtain `%RegExpStringIteratorPrototype%` inheriting from `%IteratorPrototype%`
/// (eagerly initialized in `init_intrinsics`, stored on `vm.roots.intrinsics`).
pub fn ensure_regexp_string_iter_proto(vm: &mut Vm) -> Result<HeapPtr32, Value> {
    if !vm.roots.intrinsics.regexp_str_iter_proto.is_null() {
        return Ok(vm.roots.intrinsics.regexp_str_iter_proto);
    }
    let iter_proto = crate::iter_ops::ensure_base_iterator_proto(vm)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let mut scope = vm.root_scope();
    let proto = alloc_object_with_proto(scope.vm(), iter_proto, 4)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_proto = scope.root(Value::from_object(proto));
    let next_fn = alloc_native_fn(
        scope.vm(),
        BuiltinId::RegExpStringIterNext as u32,
        "next",
        0,
    )
    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_next = scope.root(Value::from_object(next_fn));
    let p_ptr = scope.get_ptr(h_proto);
    let nv = scope.get(h_next);
    crate::es2024_wave::def_attrs_oom(scope.vm(), p_ptr, "next", nv, true, false, true)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let tag_s = scope
        .vm()
        .alloc_ascii(b"RegExp String Iterator")
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let tag_k = symbol_to_prop_key(SYM_TO_STRING_TAG);
    let p_ptr = scope.get_ptr(h_proto);
    crate::es2024_wave::def_attrs_oom(
        scope.vm(),
        p_ptr,
        &tag_k,
        Value::from_string(tag_s),
        false,
        false,
        true,
    )
    .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let out = scope.get_ptr(h_proto);
    crate::object::mark_as_prototype_chain(scope.vm(), out);
    if scope.vm_ref().locked_down {
        crate::object::freeze_intrinsic(scope.vm(), out);
    }
    scope.vm().roots.intrinsics.regexp_str_iter_proto = out;
    Ok(out)
}

/// ES2024 §22.2.6.9 `RegExp.prototype[Symbol.matchAll](string)`.
pub fn builtin_regexp_symbol_match_all(vm: &mut Vm, rx: Value, arg_s: Value) -> Result<Value, Value> {
    if !rx.is_object() {
        return Err(vm.make_type_error("RegExp.prototype[Symbol.matchAll] requires an object"));
    }
    let mut scope = vm.root_scope();
    let h_rx = scope.root(rx);
    let s_str = if arg_s.is_string() {
        arg_s
    } else {
        let u = value_to_utf16_units(scope.vm(), arg_s)?;
        let sp = alloc_utf16_units(scope.vm(), &u)?;
        Value::from_string(sp)
    };
    let h_s = scope.root(s_str);

    let re_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.regexp_ctor);
    let rx_live = scope.get(h_rx);
    let c = species_constructor(scope.vm(), rx_live, re_ctor)?;
    let h_c = scope.root(c);

    let rx_live = scope.get(h_rx);
    let a_flags = scope.vm().roots.atoms.intern("flags");
    let flags_v = get_prop_result(scope.vm(), rx_live, a_flags, None)?;
    let flags_s = to_string_val(scope.vm(), flags_v)?;
    let global = flags_s.contains('g');
    let full_unicode = flags_s.contains('u') || flags_s.contains('v');
    let f_sp = scope
        .vm()
        .alloc_str(&flags_s)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_f = scope.root(Value::from_string(f_sp));

    let c_live = scope.get(h_c);
    let rx_live = scope.get(h_rx);
    let f_live = scope.get(h_f);
    let matcher = crate::es2024_wave2::construct_value(scope.vm(), c_live, &[rx_live, f_live])?;
    let h_matcher = scope.root(matcher);

    let a_li = scope.vm().roots.atoms.intern("lastIndex");
    let rx_live = scope.get(h_rx);
    let li_v = get_prop_result(scope.vm(), rx_live, a_li, None)?;
    let last_index = to_length_val(scope.vm(), li_v)?;
    let m_live = scope.get(h_matcher);
    put_prop_with_ic(scope.vm(), m_live, a_li, Value::from_f64(last_index as f64), None)?;

    let iter_proto = ensure_regexp_string_iter_proto(scope.vm())?;
    let iter_obj = alloc_object_with_proto(scope.vm(), iter_proto, 6)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_iter = scope.root(Value::from_object(iter_obj));

    let a_re = scope.vm().roots.atoms.intern_internal("\0@ma_re");
    let a_str = scope.vm().roots.atoms.intern_internal("\0@ma_str");
    let a_g = scope.vm().roots.atoms.intern_internal("\0@ma_global");
    let a_u = scope.vm().roots.atoms.intern_internal("\0@ma_unicode");
    let a_done = scope.vm().roots.atoms.intern_internal("\0@ma_done");
    let ip = scope.get_ptr(h_iter);
    let mv = scope.get(h_matcher);
    put_own_prop_unchecked(scope.vm(), ip, a_re, mv)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ip = scope.get_ptr(h_iter);
    let sv = scope.get(h_s);
    put_own_prop_unchecked(scope.vm(), ip, a_str, sv)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ip = scope.get_ptr(h_iter);
    put_own_prop_unchecked(scope.vm(), ip, a_g, Value::from_bool(global))
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ip = scope.get_ptr(h_iter);
    put_own_prop_unchecked(scope.vm(), ip, a_u, Value::from_bool(full_unicode))
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let ip = scope.get_ptr(h_iter);
    put_own_prop_unchecked(scope.vm(), ip, a_done, Value::FALSE)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;

    Ok(scope.get(h_iter))
}

fn make_iter_res(vm: &mut Vm, value: Value, done: bool) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_v = scope.root(value);
    let op = scope.vm_ref().roots.intrinsics.object_proto;
    let obj = alloc_object_with_proto(scope.vm(), op, 2)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_o = scope.root(Value::from_object(obj));
    let a_val = scope.vm().roots.atoms.intern("value");
    let a_done = scope.vm().roots.atoms.intern("done");
    let op_ptr = scope.get_ptr(h_o);
    let vv = scope.get(h_v);
    put_own_prop_unchecked(scope.vm(), op_ptr, a_val, vv)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let op_ptr = scope.get_ptr(h_o);
    put_own_prop_unchecked(scope.vm(), op_ptr, a_done, Value::from_bool(done))
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    Ok(scope.get(h_o))
}

/// ES2024 §22.2.9.2.1 `%RegExpStringIteratorPrototype%.next()`.
pub fn builtin_regexp_string_iter_next(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    if !this_val.is_object() {
        return Err(vm.make_type_error("RegExpStringIterator.prototype.next requires an object"));
    }
    let a_done = vm.roots.atoms.intern_internal("\0@ma_done");
    let ptr = this_val.as_ptr().unwrap();
    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
    if hdr.kind() != Some(CellKind::Object) || vm.shapes.lookup(hdr.extra, a_done).is_none() {
        return Err(
            vm.make_type_error("RegExpStringIterator.prototype.next requires a RegExpStringIterator"),
        );
    }
    let done_val = get_prop_by_atom(vm, this_val, a_done);
    if done_val == Value::TRUE {
        return make_iter_res(vm, Value::UNDEFINED, true);
    }

    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let a_re = scope.vm().roots.atoms.intern_internal("\0@ma_re");
    let a_str = scope.vm().roots.atoms.intern_internal("\0@ma_str");
    let a_g = scope.vm().roots.atoms.intern_internal("\0@ma_global");
    let a_u = scope.vm().roots.atoms.intern_internal("\0@ma_unicode");
    let rx = get_prop_by_atom(scope.vm(), this_val, a_re);
    let s_val = get_prop_by_atom(scope.vm(), this_val, a_str);
    let global = get_prop_by_atom(scope.vm(), this_val, a_g) == Value::TRUE;
    let full_unicode = get_prop_by_atom(scope.vm(), this_val, a_u) == Value::TRUE;
    let h_rx = scope.root(rx);
    let h_s = scope.root(s_val);

    let m = regexp_exec(scope.vm(), rx, s_val)?;
    if m.is_null() {
        let tv = scope.get(h_this);
        put_prop_with_ic(scope.vm(), tv, a_done, Value::TRUE, None)?;
        return make_iter_res(scope.vm(), Value::UNDEFINED, true);
    }
    let h_m = scope.root(m);
    if !global {
        let tv = scope.get(h_this);
        put_prop_with_ic(scope.vm(), tv, a_done, Value::TRUE, None)?;
        let mv = scope.get(h_m);
        return make_iter_res(scope.vm(), mv, false);
    }

    let a0 = scope.vm().roots.atoms.intern("0");
    let m0 = get_prop_result(scope.vm(), m, a0, None)?;
    let m_u = value_to_utf16_units(scope.vm(), m0)?;
    if m_u.is_empty() {
        let a_li = scope.vm().roots.atoms.intern("lastIndex");
        let rx_live = scope.get(h_rx);
        let li_v = get_prop_result(scope.vm(), rx_live, a_li, None)?;
        let this_idx = to_length_val(scope.vm(), li_v)? as usize;
        let s_live = scope.get(h_s);
        let su = value_to_utf16_units(scope.vm(), s_live)?;
        let next_idx = advance_u16_index(&su, this_idx, full_unicode);
        let rx_live = scope.get(h_rx);
        put_prop_with_ic(scope.vm(), rx_live, a_li, Value::from_f64(next_idx as f64), None)?;
    }
    let mv = scope.get(h_m);
    make_iter_res(scope.vm(), mv, false)
}

/// ES2024 §22.1.3.12 `String.prototype.match(regexp)`.
pub fn builtin_string_match(vm: &mut Vm, this_val: Value, arg: Value) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "match")?;
    if this_val.is_string() && is_plain_fast_regexp(vm, arg) {
        let _ = refresh_regexp_proto_clean_epoch(vm);
        return crate::regexp_js::string_match_regexp(vm, this_val, arg);
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_arg = scope.root(arg);
    if arg.is_object() {
        let a_sym = scope.vm().roots.atoms.intern_symbol(SYM_MATCH);
        let matcher = get_prop_result(scope.vm(), arg, a_sym, None)?;
        if !matcher.is_undefined() && !matcher.is_null() {
            if !crate::proxy::is_callable(scope.vm_ref(), matcher) {
                return Err(scope.vm().make_type_error("Symbol.match is not callable"));
            }
            let a = scope.get(h_arg);
            let t = scope.get(h_this);
            return scope.vm().call_value(matcher, a, &[t]);
        }
    }
    let t = scope.get(h_this);
    let s_u = value_to_utf16_units(scope.vm(), t)?;
    let s_sp = alloc_utf16_units(scope.vm(), &s_u)?;
    let h_s = scope.root(Value::from_string(s_sp));
    let a = scope.get(h_arg);
    let rx = crate::regexp_js::builtin_regexp_ctor(scope.vm(), &[a])?;
    let h_rx = scope.root(rx);
    let a_sym = scope.vm().roots.atoms.intern_symbol(SYM_MATCH);
    let m_fn = get_prop_result(scope.vm(), rx, a_sym, None)?;
    let rx_live = scope.get(h_rx);
    let s_live = scope.get(h_s);
    scope.vm().call_value(m_fn, rx_live, &[s_live])
}

/// ES2024 §22.1.3.13 `String.prototype.matchAll(regexp)`.
pub fn builtin_string_match_all(vm: &mut Vm, this_val: Value, arg: Value) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "matchAll")?;
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_arg = scope.root(arg);
    if arg.is_object() {
        if is_regexp_es2024(scope.vm(), arg)? {
            let a = scope.get(h_arg);
            let a_flags = scope.vm().roots.atoms.intern("flags");
            let flags_v = get_prop_result(scope.vm(), a, a_flags, None)?;
            if flags_v.is_null() || flags_v.is_undefined() {
                return Err(scope
                    .vm()
                    .make_type_error("String.prototype.matchAll called with a non-global RegExp"));
            }
            let flags_s = to_string_val(scope.vm(), flags_v)?;
            if !flags_s.contains('g') {
                return Err(scope
                    .vm()
                    .make_type_error("String.prototype.matchAll called with a non-global RegExp"));
            }
        }
        let a = scope.get(h_arg);
        let a_sym = scope
            .vm()
            .roots
            .atoms
            .intern_symbol(SYM_MATCH_ALL);
        let matcher = get_prop_result(scope.vm(), a, a_sym, None)?;
        if !matcher.is_undefined() && !matcher.is_null() {
            if !crate::proxy::is_callable(scope.vm_ref(), matcher) {
                return Err(scope.vm().make_type_error("Symbol.matchAll is not callable"));
            }
            let a = scope.get(h_arg);
            let t = scope.get(h_this);
            return scope.vm().call_value(matcher, a, &[t]);
        }
    }
    let t = scope.get(h_this);
    let s_u = value_to_utf16_units(scope.vm(), t)?;
    let s_sp = alloc_utf16_units(scope.vm(), &s_u)?;
    let h_s = scope.root(Value::from_string(s_sp));
    let g_sp = scope
        .vm()
        .alloc_ascii(b"g")
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let a = scope.get(h_arg);
    let rx = crate::regexp_js::builtin_regexp_ctor(scope.vm(), &[a, Value::from_string(g_sp)])?;
    let h_rx = scope.root(rx);
    let a_sym = scope
        .vm()
        .roots
        .atoms
        .intern_symbol(SYM_MATCH_ALL);
    let m_fn = get_prop_result(scope.vm(), rx, a_sym, None)?;
    let rx_live = scope.get(h_rx);
    let s_live = scope.get(h_s);
    scope.vm().call_value(m_fn, rx_live, &[s_live])
}

/// ES2024 §22.1.3.20 `String.prototype.search(regexp)`.
pub fn builtin_string_search(vm: &mut Vm, this_val: Value, arg: Value) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "search")?;
    let _ = crate::object_fast::is_regexp_proto_clean(vm);
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_arg = scope.root(arg);
    if arg.is_object() {
        let a_sym = scope.vm().roots.atoms.intern_symbol(SYM_SEARCH);
        let searcher = get_prop_result(scope.vm(), arg, a_sym, None)?;
        if !searcher.is_undefined() && !searcher.is_null() {
            if !crate::proxy::is_callable(scope.vm_ref(), searcher) {
                return Err(scope.vm().make_type_error("Symbol.search is not callable"));
            }
            let a = scope.get(h_arg);
            let t = scope.get(h_this);
            return scope.vm().call_value(searcher, a, &[t]);
        }
    }
    let t = scope.get(h_this);
    let s_u = value_to_utf16_units(scope.vm(), t)?;
    let s_sp = alloc_utf16_units(scope.vm(), &s_u)?;
    let h_s = scope.root(Value::from_string(s_sp));
    let a = scope.get(h_arg);
    let rx = crate::regexp_js::builtin_regexp_ctor(scope.vm(), &[a])?;
    let h_rx = scope.root(rx);
    let a_sym = scope.vm().roots.atoms.intern_symbol(SYM_SEARCH);
    let s_fn = get_prop_result(scope.vm(), rx, a_sym, None)?;
    let rx_live = scope.get(h_rx);
    let s_live = scope.get(h_s);
    scope.vm().call_value(s_fn, rx_live, &[s_live])
}

/// ES2024 §22.1.3.22 `String.prototype.split(separator, limit)`.
pub fn builtin_string_split(
    vm: &mut Vm,
    this_val: Value,
    sep_arg: Value,
    lim_arg: Value,
) -> Result<Value, Value> {
    require_coercible_str(vm, this_val, "split")?;
    if this_val.is_string()
        && (lim_arg.is_undefined() || lim_arg.is_number())
        && is_plain_fast_regexp(vm, sep_arg)
    {
        let rp = Value::from_object(vm.roots.intrinsics.regexp_proto);
        let a_sym = vm.roots.atoms.intern_symbol(SYM_SPLIT);
        let s_fn = get_prop_by_atom(vm, rp, a_sym);
        let split_builtin = s_fn.is_object() && {
            let h = unsafe { *(vm.heap.ptr_to_raw(s_fn.as_ptr().unwrap()) as *const CellHeader) };
            h.kind() == Some(CellKind::NativeFn) && h.extra == BuiltinId::RegExpSymbolSplit as u32
        };
        let a_ctor = vm.roots.atoms.intern("constructor");
        let ctor_v = get_prop_by_atom(vm, rp, a_ctor);
        let species_ok = if split_builtin && ctor_v.is_object() {
            let a_sp = vm.roots.atoms.intern_symbol(SYM_SPECIES);
            let sp = get_prop_by_atom(vm, ctor_v, a_sp);
            sp == ctor_v || sp.is_undefined()
        } else { false };
        if species_ok {
            let _ = refresh_regexp_proto_clean_epoch(vm);
            return crate::regexp_js::string_split_regexp(vm, this_val, sep_arg, lim_arg);
        }
    }
    let mut scope = vm.root_scope();
    let h_this = scope.root(this_val);
    let h_sep = scope.root(sep_arg);
    let h_lim = scope.root(lim_arg);
    if sep_arg.is_object() {
        let a_sym = scope.vm().roots.atoms.intern_symbol(SYM_SPLIT);
        let splitter = get_prop_result(scope.vm(), sep_arg, a_sym, None)?;
        if !splitter.is_undefined() && !splitter.is_null() {
            if !crate::proxy::is_callable(scope.vm_ref(), splitter) {
                return Err(scope.vm().make_type_error("Symbol.split is not callable"));
            }
            let sep = scope.get(h_sep);
            let t = scope.get(h_this);
            let lim = scope.get(h_lim);
            return scope.vm().call_value(splitter, sep, &[t, lim]);
        }
    }
    let t = scope.get(h_this);
    let su = value_to_utf16_units(scope.vm(), t)?;
    let lim_v = scope.get(h_lim);
    let limit: usize = if lim_v.is_undefined() {
        u32::MAX as usize
    } else {
        (to_int32(to_number(scope.vm(), lim_v)?) as u32) as usize
    };
    let sep_v = scope.get(h_sep);
    let sep_is_undef = sep_v.is_undefined();
    let sep_u = if sep_is_undef {
        Vec::new()
    } else {
        value_to_utf16_units(scope.vm(), sep_v)?
    };
    let out = alloc_array(scope.vm(), 4, ElementsKind::PackedValues)
        .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    let h_out = scope.root(Value::from_object(out));
    if limit == 0 {
        return Ok(scope.get(h_out));
    }
    if sep_is_undef {
        let sp = alloc_utf16_units(scope.vm(), &su)?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, Value::from_string(sp))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        return Ok(scope.get(h_out));
    }
    if sep_u.is_empty() {
        for &u in su.iter().take(limit) {
            let sp = alloc_utf16_units(scope.vm(), &[u])?;
            let o = scope.get_ptr(h_out);
            array_push(scope.vm(), o, Value::from_string(sp))
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        }
        return Ok(scope.get(h_out));
    }
    let mut start = 0usize;
    let mut count = 0usize;
    while count < limit {
        let Some(pos) = crate::string::find_u16_index_of(&su, &sep_u, start) else {
            break;
        };
        let sp = alloc_utf16_units(scope.vm(), &su[start..pos])?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, Value::from_string(sp))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
        count += 1;
        start = pos + sep_u.len();
    }
    if count < limit {
        let sp = alloc_utf16_units(scope.vm(), &su[start..])?;
        let o = scope.get_ptr(h_out);
        array_push(scope.vm(), o, Value::from_string(sp))
            .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
    }
    Ok(scope.get(h_out))
}

/// ES2024 §22.2.3.1 slow path for `RegExp(pattern, flags)` supporting RegExp-like objects
/// (`[Symbol.match]` truthy), overridden `flags`, and fallible `ToString`.
pub fn builtin_regexp_ctor_slow(
    vm: &mut Vm,
    p: Value,
    f: Value,
    is_new: bool,
) -> Result<Value, Value> {
    let mut scope = vm.root_scope();
    let h_p = scope.root(p);
    let h_f = scope.root(f);
    let p_is_re = is_regexp_es2024(scope.vm(), p)?;
    if !is_new && p_is_re && scope.get(h_f).is_undefined() {
        let p_live = scope.get(h_p);
        let a_ctor = scope.vm().roots.atoms.intern("constructor");
        let p_ctor = get_prop_result(scope.vm(), p_live, a_ctor, None)?;
        let re_ctor = Value::from_object(scope.vm_ref().roots.intrinsics.regexp_ctor);
        if p_ctor == re_ctor {
            return Ok(scope.get(h_p));
        }
    }
    let p_live = scope.get(h_p);
    let (src_v, flags_v) = if crate::regexp_js::is_regexp(scope.vm_ref(), p_live) {
        let ptr = p_live.as_ptr().unwrap();
        let (src_ptr, flags) = unsafe {
            let c = &*(scope.vm_ref().heap.ptr_to_raw(ptr) as *const RegExpCell);
            (c.source, c.flags)
        };
        let fs = crate::regexp::flags_to_string(flags);
        let f_live = scope.get(h_f);
        let fv = if f_live.is_undefined() {
            let sp = scope
                .vm()
                .alloc_str(&fs)
                .map_err(|_| scope.vm().make_range_error("Out of memory"))?;
            Value::from_string(sp)
        } else {
            f_live
        };
        (Value::from_string(src_ptr), fv)
    } else if p_is_re {
        let a_src = scope.vm().roots.atoms.intern("source");
        let sv = get_prop_result(scope.vm(), p_live, a_src, None)?;
        let h_sv = scope.root(sv);
        let f_live = scope.get(h_f);
        let fv = if f_live.is_undefined() {
            let p_live = scope.get(h_p);
            let a_fl = scope.vm().roots.atoms.intern("flags");
            get_prop_result(scope.vm(), p_live, a_fl, None)?
        } else {
            f_live
        };
        (scope.get(h_sv), fv)
    } else {
        (p_live, scope.get(h_f))
    };
    let h_sv = scope.root(src_v);
    let h_fv = scope.root(flags_v);
    let sv = scope.get(h_sv);
    let source = if sv.is_undefined() {
        String::new()
    } else {
        to_string_val(scope.vm(), sv)?
    };
    let fv = scope.get(h_fv);
    let flags_str = if fv.is_undefined() {
        String::new()
    } else {
        to_string_val(scope.vm(), fv)?
    };
    crate::regexp_js::alloc_regexp(scope.vm(), &source, &flags_str)
}

/// Single-bump nursery fast path for Latin-1 non-`d`, non-named-group RegExp match arrays.
pub(crate) fn try_build_match_array_nursery(
    vm: &mut Vm,
    str_ptr: ibex_value::HeapPtr32,
    m: &crate::regexp::RegExpMatch,
) -> Option<Value> {
    use ibex_heap::{ArrayCell, CellHeader, CellKind, ElementsKind, ObjectCell, SmallValueArrayCell, StringInlineCell};
    use ibex_value::{HeapPtr32, SmallValue};
    if vm.heap.gc_stress || vm.heap.is_poisoned() || vm.match_props_shape == 0 || vm.roots.empty_str.is_null() {
        return None;
    }
    let idx_sv = SmallValue::from_smi(i32::try_from(m.start).ok()?)?;
    let (src_ptr_raw, is_two_byte, str_len) = unsafe {
        let (raw, tb, l, _) = crate::string::string_parts(&vm.heap, str_ptr);
        (raw.as_ptr(), tb, l as usize)
    };
    if is_two_byte {
        return None;
    }
    let n = m.captures.len();
    let cap = n.max(4);
    let sva_sz = ibex_heap::sv_array_size(cap as u32);
    let arr_sz = ibex_heap::align8(core::mem::size_of::<ArrayCell>());
    let props_sz = ibex_heap::align8(ibex_heap::object_size(4));
    let mut str_bytes = 0usize;
    for cap_opt in m.captures.iter() {
        if let Some((s0, e0)) = *cap_opt {
            let s = s0.min(str_len);
            let e = e0.min(str_len).max(s);
            let ulen = e - s;
            if ulen == 0 || (s == 0 && e == str_len) {
                continue;
            }
            if ulen == 1 {
                let ch = unsafe { *src_ptr_raw.add(s) };
                if ch < 128 && !vm.roots.ascii_chars[ch as usize].is_null() {
                    continue;
                }
            }
            if ulen > 4096 {
                return None;
            }
            str_bytes += ibex_heap::string_inline_size(ulen);
        }
    }
    let total = sva_sz + arr_sz + props_sz + str_bytes;
    let base_off = vm.state.nursery_ptr;
    let next = base_off.checked_add(u32::try_from(total).ok()?)?;
    if !vm.can_nursery_bump() || next > vm.state.nursery_end {
        return None;
    }
    vm.heap.nursery_ptr = next;
    vm.state.nursery_ptr = next;
    let sva_off = base_off;
    let arr_off = sva_off + sva_sz as u32;
    let props_off = arr_off + arr_sz as u32;
    let mut cur_str_off = props_off + props_sz as u32;
    let cage = vm.heap.cage_base();
    unsafe {
        let sva_raw = cage.add(sva_off as usize);
        let sv_cell = sva_raw as *mut SmallValueArrayCell;
        (*sv_cell).header = CellHeader::new(CellKind::SmallValueArray, 0, 0, cap as u32);
        (*sv_cell).len = n as u32;
        (*sv_cell).pad = 0;
        let dst = sva_raw.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue;
        for (i, cap_opt) in m.captures.iter().enumerate() {
            let sv = match *cap_opt {
                None => SmallValue::UNDEFINED,
                Some((s0, e0)) => {
                    let s = s0.min(str_len);
                    let e = e0.min(str_len).max(s);
                    let ulen = e - s;
                    if ulen == 0 {
                        SmallValue::from_string(vm.roots.empty_str)
                    } else if s == 0 && e == str_len {
                        SmallValue::from_string(str_ptr)
                    } else if ulen == 1 && {
                        let ch = *src_ptr_raw.add(s);
                        ch < 128 && !vm.roots.ascii_chars[ch as usize].is_null()
                    } {
                        let ch = *src_ptr_raw.add(s);
                        SmallValue::from_string(vm.roots.ascii_chars[ch as usize])
                    } else {
                        let sp = HeapPtr32::new_unchecked(cur_str_off);
                        let sraw = cage.add(cur_str_off as usize);
                        let sc = sraw as *mut StringInlineCell;
                        (*sc).header = CellHeader::new(CellKind::StringInline, 0, 0, ulen as u32);
                        (*sc).hash = 0;
                        (*sc).byte_len = ulen as u32;
                        core::ptr::copy_nonoverlapping(
                            src_ptr_raw.add(s),
                            sraw.add(core::mem::size_of::<StringInlineCell>()),
                            ulen,
                        );
                        cur_str_off += ibex_heap::string_inline_size(ulen) as u32;
                        SmallValue::from_string(sp)
                    }
                }
            };
            *dst.add(i) = sv;
        }
        for i in n..cap {
            *dst.add(i) = SmallValue::EMPTY;
        }
        let props_ptr = HeapPtr32::new_unchecked(props_off);
        let props_raw = cage.add(props_off as usize) as *mut ObjectCell;
        (*props_raw).header = CellHeader::new(CellKind::Object, 0, 4, vm.match_props_shape);
        (*props_raw).overflow = HeapPtr32::NULL;
        (*props_raw).proto = HeapPtr32::NULL;
        let slots = crate::object::object_inline_slots_mut(cage, props_ptr);
        slots[0] = idx_sv;
        slots[1] = SmallValue::from_string(str_ptr);
        slots[2] = SmallValue::UNDEFINED;
        slots[3] = SmallValue::EMPTY;
        let arr_ptr = HeapPtr32::new_unchecked(arr_off);
        let ac = cage.add(arr_off as usize) as *mut ArrayCell;
        (*ac).header = CellHeader::new(CellKind::Array, 0, ElementsKind::PackedValues as u16, n as u32);
        (*ac).proto = vm.roots.intrinsics.array_proto;
        (*ac).storage = HeapPtr32::new_unchecked(sva_off);
        (*ac).props = props_ptr;
        (*ac).shape_id = vm.state.empty_shape_id;
        Some(Value::from_object(arr_ptr))
    }
}

#[allow(dead_code)]
fn _keep(_: unsafe fn(*const u8, Value) -> bool) {
    let _ = value_to_bool;
}
