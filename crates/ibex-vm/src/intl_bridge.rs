//! Opt-in `Intl` realm bridge (`--features intl`), wiring pure-Rust `ibex-intl` (`icu4x`)
//! into `ibex-vm` with deterministic `HostEnv` default locale and time zone.
//!
//! @ref LLP 0005.005#2-deterministic-hostenv-complete-date-unicode-p-and-opt-in-icu4x-intl — opt-in pure-Rust icu4x Intl bridge

use crate::array::{alloc_array, array_push};
use crate::builtins::BuiltinId;
use crate::date::read_index;
use crate::object::{
    alloc_native_fn, alloc_object_with_proto, get_prop_by_atom, put_own_prop_unchecked,
    value_to_number,
};
use crate::vm::Vm;
use ibex_heap::OutOfMemory;
use ibex_intl::{
    DateTimeFormatOptions, DateTimeFormatter, NumberFormatOptions, NumberFormatter, NumberStyle,
    StyleLength, get_canonical_locales,
};
use ibex_value::{HeapPtr32, Value};

#[derive(Default)]
pub struct IntlState {
    pub number_formatters: Vec<NumberFormatter>,
    pub datetime_formatters: Vec<DateTimeFormatter>,
}

#[derive(Copy, Clone, Debug)]
pub(crate) enum LocaleDateMode {
    DateTime,
    DateOnly,
    TimeOnly,
}

fn def_method(vm: &mut Vm, target: HeapPtr32, name: &str, id: BuiltinId) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(target));
    let fn_ptr = alloc_native_fn(vm, id as u32, name, 0)?;
    let atom = vm.roots.atoms.intern(name);
    let t_live = vm.root_at(saved).as_ptr().unwrap();
    vm.pop_roots(saved);
    put_own_prop_unchecked(vm, t_live, atom, Value::from_object(fn_ptr))
}

fn def_val(vm: &mut Vm, target: HeapPtr32, name: &str, val: Value) -> Result<(), OutOfMemory> {
    let atom = vm.roots.atoms.intern(name);
    put_own_prop_unchecked(vm, target, atom, val)
}

/// Register `globalThis.Intl` (`getCanonicalLocales`, `NumberFormat`, `DateTimeFormat`).
pub fn init_intl_intrinsics(vm: &mut Vm) -> Result<(), OutOfMemory> {
    let op = vm.roots.intrinsics.object_proto;
    let intl_obj = alloc_object_with_proto(vm, op, 6)?;
    let r_intl = vm.push_root(Value::from_object(intl_obj));

    let op = vm.roots.intrinsics.object_proto;
    let nf_proto = alloc_object_with_proto(vm, op, 4)?;
    let r_nfp = vm.push_root(Value::from_object(nf_proto));
    def_method(vm, vm.root_at(r_nfp).as_ptr().unwrap(), "format", BuiltinId::IntlNumberFormatFormat)?;
    def_method(
        vm,
        vm.root_at(r_nfp).as_ptr().unwrap(),
        "resolvedOptions",
        BuiltinId::IntlNumberFormatResolvedOptions,
    )?;
    let nf_ctor = alloc_native_fn(vm, BuiltinId::IntlNumberFormatCtor as u32, "NumberFormat", 0)?;
    let r_nfc = vm.push_root(Value::from_object(nf_ctor));
    let nfp_v = vm.root_at(r_nfp);
    def_val(vm, vm.root_at(r_nfc).as_ptr().unwrap(), "prototype", nfp_v)?;
    let nfc_v = vm.root_at(r_nfc);
    def_val(vm, vm.root_at(r_nfp).as_ptr().unwrap(), "constructor", nfc_v)?;

    let op = vm.roots.intrinsics.object_proto;
    let dtf_proto = alloc_object_with_proto(vm, op, 4)?;
    let r_dtfp = vm.push_root(Value::from_object(dtf_proto));
    def_method(
        vm,
        vm.root_at(r_dtfp).as_ptr().unwrap(),
        "format",
        BuiltinId::IntlDateTimeFormatFormat,
    )?;
    def_method(
        vm,
        vm.root_at(r_dtfp).as_ptr().unwrap(),
        "resolvedOptions",
        BuiltinId::IntlDateTimeFormatResolvedOptions,
    )?;
    let dtf_ctor =
        alloc_native_fn(vm, BuiltinId::IntlDateTimeFormatCtor as u32, "DateTimeFormat", 0)?;
    let r_dtfc = vm.push_root(Value::from_object(dtf_ctor));
    let dtfp_v = vm.root_at(r_dtfp);
    def_val(vm, vm.root_at(r_dtfc).as_ptr().unwrap(), "prototype", dtfp_v)?;
    let dtfc_v = vm.root_at(r_dtfc);
    def_val(vm, vm.root_at(r_dtfp).as_ptr().unwrap(), "constructor", dtfc_v)?;

    let intl_ptr = vm.root_at(r_intl).as_ptr().unwrap();
    def_method(vm, intl_ptr, "getCanonicalLocales", BuiltinId::IntlGetCanonicalLocales)?;
    let nfc_v = vm.root_at(r_nfc);
    def_val(vm, vm.root_at(r_intl).as_ptr().unwrap(), "NumberFormat", nfc_v)?;
    let dtfc_v = vm.root_at(r_dtfc);
    def_val(vm, vm.root_at(r_intl).as_ptr().unwrap(), "DateTimeFormat", dtfc_v)?;

    let intl_v = vm.root_at(r_intl);
    let g = vm.roots.intrinsics.global_obj;
    def_val(vm, g, "Intl", intl_v)?;

    vm.pop_roots(r_intl);
    Ok(())
}

/// Freeze `Intl` and its prototypes/constructors during `lockdown_intrinsics`.
pub fn lockdown_intl_intrinsics(vm: &mut Vm) {
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_intl = vm.roots.atoms.intern("Intl");
    let intl_v = get_prop_by_atom(vm, g, a_intl);
    let Some(intl_p) = intl_v.as_ptr().filter(|_| intl_v.is_object()) else {
        return;
    };
    let a_nf = vm.roots.atoms.intern("NumberFormat");
    let a_dtf = vm.roots.atoms.intern("DateTimeFormat");
    let a_proto = vm.wk.prototype;
    let nf_v = get_prop_by_atom(vm, intl_v, a_nf);
    let dtf_v = get_prop_by_atom(vm, intl_v, a_dtf);
    let nfp_v = if nf_v.is_object() {
        get_prop_by_atom(vm, nf_v, a_proto)
    } else {
        Value::UNDEFINED
    };
    let dtfp_v = if dtf_v.is_object() {
        get_prop_by_atom(vm, dtf_v, a_proto)
    } else {
        Value::UNDEFINED
    };
    for v in [Value::from_object(intl_p), nf_v, nfp_v, dtf_v, dtfp_v] {
        if let Some(p) = v.as_ptr().filter(|_| v.is_object()) {
            crate::object::freeze_intrinsic(vm, p);
        }
    }
}

fn extract_locale_list(vm: &mut Vm, arg: Option<Value>) -> Result<Vec<String>, Value> {
    let Some(v) = arg else {
        return Ok(Vec::new());
    };
    if v.is_undefined() {
        return Ok(Vec::new());
    }
    if v.is_string() {
        return Ok(vec![vm.format_value(v)]);
    }
    if !v.is_object() {
        return Err(vm.make_type_error("Locales argument must be a string or array of strings"));
    }
    let a_len = vm.wk.length;
    let len_v = get_prop_by_atom(vm, v, a_len);
    let len = value_to_number(vm, len_v).max(0.0) as usize;
    let mut out = Vec::with_capacity(len.min(32));
    for i in 0..len {
        let elem = read_index(vm, v, i);
        if !elem.is_string() {
            return Err(vm.make_type_error("Language ID should be string or object"));
        }
        out.push(vm.format_value(elem));
    }
    Ok(out)
}

fn opt_str_prop(vm: &mut Vm, opts: Value, name: &str) -> Option<String> {
    if !opts.is_object() {
        return None;
    }
    let atom = vm.roots.atoms.intern(name);
    let v = get_prop_by_atom(vm, opts, atom);
    if v.is_undefined() {
        None
    } else {
        Some(vm.format_value(v))
    }
}

fn opt_bool_prop(vm: &mut Vm, opts: Value, name: &str) -> Option<bool> {
    if !opts.is_object() {
        return None;
    }
    let atom = vm.roots.atoms.intern(name);
    let v = get_prop_by_atom(vm, opts, atom);
    if v.is_undefined() {
        None
    } else if v.is_bool() {
        Some(v == Value::TRUE)
    } else if v.is_null() {
        Some(false)
    } else if let Some(n) = v.as_f64() {
        Some(n != 0.0 && !n.is_nan())
    } else if v.is_string() {
        Some(!vm.format_value(v).is_empty())
    } else {
        Some(true)
    }
}

fn opt_u8_prop(vm: &mut Vm, opts: Value, name: &str) -> Result<Option<u8>, Value> {
    if !opts.is_object() {
        return Ok(None);
    }
    let atom = vm.roots.atoms.intern(name);
    let v = get_prop_by_atom(vm, opts, atom);
    if v.is_undefined() {
        return Ok(None);
    }
    let n = value_to_number(vm, v);
    if !n.is_finite() || !(0.0..=20.0).contains(&n) {
        return Err(vm.make_range_error(&format!("{name} value is out of range")));
    }
    Ok(Some(n.floor() as u8))
}

fn parse_nf_options(vm: &mut Vm, opts_val: Option<Value>) -> Result<NumberFormatOptions, Value> {
    let Some(opts) = opts_val else {
        return Ok(NumberFormatOptions::default());
    };
    if opts.is_undefined() {
        return Ok(NumberFormatOptions::default());
    }
    if !opts.is_object() {
        return Err(vm.make_type_error("Intl.NumberFormat options must be an object"));
    }
    let style = match opt_str_prop(vm, opts, "style").as_deref() {
        None | Some("decimal") => NumberStyle::Decimal,
        Some("currency") => NumberStyle::Currency,
        Some("percent") => NumberStyle::Percent,
        Some(other) => {
            return Err(vm.make_range_error(&format!(
                "Value {other:?} out of range for Intl.NumberFormat options property style"
            )));
        }
    };
    let currency = opt_str_prop(vm, opts, "currency");
    let use_grouping = opt_bool_prop(vm, opts, "useGrouping");
    let minimum_fraction_digits = opt_u8_prop(vm, opts, "minimumFractionDigits")?;
    let maximum_fraction_digits = opt_u8_prop(vm, opts, "maximumFractionDigits")?;
    Ok(NumberFormatOptions {
        style,
        currency,
        use_grouping,
        minimum_fraction_digits,
        maximum_fraction_digits,
    })
}

fn parse_dtf_options(vm: &mut Vm, opts_val: Option<Value>) -> Result<DateTimeFormatOptions, Value> {
    let Some(opts) = opts_val else {
        return Ok(DateTimeFormatOptions::default());
    };
    if opts.is_undefined() {
        return Ok(DateTimeFormatOptions::default());
    }
    if !opts.is_object() {
        return Err(vm.make_type_error("Intl.DateTimeFormat options must be an object"));
    }
    let date_style = match opt_str_prop(vm, opts, "dateStyle") {
        Some(s) => Some(StyleLength::parse(&s).map_err(|e| vm.make_range_error(&e))?),
        None => None,
    };
    let time_style = match opt_str_prop(vm, opts, "timeStyle") {
        Some(s) => Some(StyleLength::parse(&s).map_err(|e| vm.make_range_error(&e))?),
        None => None,
    };
    Ok(DateTimeFormatOptions {
        date_style,
        time_style,
        year: opt_str_prop(vm, opts, "year"),
        month: opt_str_prop(vm, opts, "month"),
        day: opt_str_prop(vm, opts, "day"),
        hour: opt_str_prop(vm, opts, "hour"),
        minute: opt_str_prop(vm, opts, "minute"),
        second: opt_str_prop(vm, opts, "second"),
        time_zone: opt_str_prop(vm, opts, "timeZone"),
    })
}

fn lookup_intl_proto(vm: &mut Vm, ctor_name: &str) -> HeapPtr32 {
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_intl = vm.roots.atoms.intern("Intl");
    let intl = get_prop_by_atom(vm, g, a_intl);
    if intl.is_object() {
        let a_ctor = vm.roots.atoms.intern(ctor_name);
        let ctor = get_prop_by_atom(vm, intl, a_ctor);
        if ctor.is_object() {
            let proto = get_prop_by_atom(vm, ctor, vm.wk.prototype);
            if let Some(p) = proto.as_ptr().filter(|_| proto.is_object()) {
                return p;
            }
        }
    }
    vm.roots.intrinsics.object_proto
}

pub(crate) fn format_number_locale(
    vm: &mut Vm,
    num: f64,
    args: &[Value],
) -> Result<Value, Value> {
    let locales = extract_locale_list(vm, args.first().copied())?;
    let opts = parse_nf_options(vm, args.get(1).copied())?;
    let nf = NumberFormatter::try_new(&locales, &vm.host_env.default_locale, opts)
        .map_err(|e| vm.make_range_error(&e))?;
    let out = nf.format(num);
    let p = vm
        .alloc_str(&out)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(p))
}

pub(crate) fn format_date_locale(
    vm: &mut Vm,
    ms: f64,
    args: &[Value],
    mode: LocaleDateMode,
) -> Result<Value, Value> {
    let locales = extract_locale_list(vm, args.first().copied())?;
    let mut opts = parse_dtf_options(vm, args.get(1).copied())?;
    let has_any = opts.date_style.is_some()
        || opts.time_style.is_some()
        || opts.year.is_some()
        || opts.month.is_some()
        || opts.day.is_some()
        || opts.hour.is_some()
        || opts.minute.is_some()
        || opts.second.is_some();
    if !has_any {
        match mode {
            LocaleDateMode::DateTime => {
                opts.date_style = Some(StyleLength::Short);
                opts.time_style = Some(StyleLength::Medium);
            }
            LocaleDateMode::DateOnly => {
                opts.date_style = Some(StyleLength::Short);
            }
            LocaleDateMode::TimeOnly => {
                opts.time_style = Some(StyleLength::Medium);
            }
        }
    }
    let dtf = DateTimeFormatter::try_new(
        &locales,
        &vm.host_env.default_locale,
        vm.host_env.tz_offset_minutes,
        opts,
    )
    .map_err(|e| vm.make_range_error(&e))?;
    let out = dtf.format(ms).map_err(|e| vm.make_range_error(&e))?;
    let p = vm
        .alloc_str(&out)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(p))
}

fn put_str_prop(vm: &mut Vm, obj_root: usize, key: &str, val: &str) -> Result<(), Value> {
    let s = vm
        .alloc_str(val)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let atom = vm.roots.atoms.intern(key);
    let ptr = vm.root_at(obj_root).as_ptr().unwrap();
    put_own_prop_unchecked(vm, ptr, atom, Value::from_string(s))
        .map_err(|_| vm.make_range_error("Out of memory"))
}

pub(crate) fn dispatch_intl(
    vm: &mut Vm,
    id: BuiltinId,
    this: Value,
    args: &[Value],
) -> Result<Value, Value> {
    match id {
        BuiltinId::IntlGetCanonicalLocales => {
            let req = extract_locale_list(vm, args.first().copied())?;
            let canonical = get_canonical_locales(&req).map_err(|e| vm.make_range_error(&e))?;
            let arr = alloc_array(vm, canonical.len().max(4), ibex_heap::ElementsKind::PackedValues)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r_arr = vm.push_root(Value::from_object(arr));
            for tag in &canonical {
                let s = vm
                    .alloc_str(tag)
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
                let arr_live = vm.root_at(r_arr).as_ptr().unwrap();
                array_push(vm, arr_live, Value::from_string(s))
                    .map_err(|_| vm.make_range_error("Out of memory"))?;
            }
            let out = vm.root_at(r_arr);
            vm.pop_roots(r_arr);
            Ok(out)
        }
        BuiltinId::IntlNumberFormatCtor => {
            let locales = extract_locale_list(vm, args.first().copied())?;
            let opts = parse_nf_options(vm, args.get(1).copied())?;
            let nf = NumberFormatter::try_new(&locales, &vm.host_env.default_locale, opts)
                .map_err(|e| vm.make_range_error(&e))?;
            let idx = vm.intl_state.number_formatters.len();
            vm.intl_state.number_formatters.push(nf);
            let proto = lookup_intl_proto(vm, "NumberFormat");
            let obj = alloc_object_with_proto(vm, proto, 2)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r = vm.push_root(Value::from_object(obj));
            let a_id = vm.roots.atoms.intern("\0@intl_nf_id");
            put_own_prop_unchecked(
                vm,
                vm.root_at(r).as_ptr().unwrap(),
                a_id,
                Value::from_f64(idx as f64),
            )
            .map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(r);
            vm.pop_roots(r);
            Ok(out)
        }
        BuiltinId::IntlNumberFormatFormat => {
            let a_id = vm.roots.atoms.intern("\0@intl_nf_id");
            let id_v = get_prop_by_atom(vm, this, a_id);
            let Some(idx) = id_v.as_f64().map(|n| n as usize) else {
                return Err(vm.make_type_error("this is not an Intl.NumberFormat object"));
            };
            let val = value_to_number(vm, args.first().copied().unwrap_or(Value::UNDEFINED));
            let Some(nf) = vm.intl_state.number_formatters.get(idx) else {
                return Err(vm.make_type_error("invalid Intl.NumberFormat handle"));
            };
            let s = nf.format(val);
            let p = vm
                .alloc_str(&s)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::IntlNumberFormatResolvedOptions => {
            let a_id = vm.roots.atoms.intern("\0@intl_nf_id");
            let id_v = get_prop_by_atom(vm, this, a_id);
            let Some(idx) = id_v.as_f64().map(|n| n as usize) else {
                return Err(vm.make_type_error("this is not an Intl.NumberFormat object"));
            };
            let Some(res) = vm
                .intl_state
                .number_formatters
                .get(idx)
                .map(|nf| nf.resolved_options().clone())
            else {
                return Err(vm.make_type_error("invalid Intl.NumberFormat handle"));
            };
            let op = vm.roots.intrinsics.object_proto;
            let obj = alloc_object_with_proto(vm, op, 8)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r = vm.push_root(Value::from_object(obj));
            put_str_prop(vm, r, "locale", &res.locale)?;
            put_str_prop(vm, r, "style", res.style.as_str())?;
            if let Some(ref cur) = res.currency {
                put_str_prop(vm, r, "currency", cur)?;
            }
            let a_ug = vm.roots.atoms.intern("useGrouping");
            put_own_prop_unchecked(
                vm,
                vm.root_at(r).as_ptr().unwrap(),
                a_ug,
                Value::from_bool(res.use_grouping),
            )
            .map_err(|_| vm.make_range_error("Out of memory"))?;
            let a_min = vm.roots.atoms.intern("minimumFractionDigits");
            put_own_prop_unchecked(
                vm,
                vm.root_at(r).as_ptr().unwrap(),
                a_min,
                Value::from_f64(res.minimum_fraction_digits as f64),
            )
            .map_err(|_| vm.make_range_error("Out of memory"))?;
            let a_max = vm.roots.atoms.intern("maximumFractionDigits");
            put_own_prop_unchecked(
                vm,
                vm.root_at(r).as_ptr().unwrap(),
                a_max,
                Value::from_f64(res.maximum_fraction_digits as f64),
            )
            .map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(r);
            vm.pop_roots(r);
            Ok(out)
        }
        BuiltinId::IntlDateTimeFormatCtor => {
            let locales = extract_locale_list(vm, args.first().copied())?;
            let opts = parse_dtf_options(vm, args.get(1).copied())?;
            let dtf = DateTimeFormatter::try_new(
                &locales,
                &vm.host_env.default_locale,
                vm.host_env.tz_offset_minutes,
                opts,
            )
            .map_err(|e| vm.make_range_error(&e))?;
            let idx = vm.intl_state.datetime_formatters.len();
            vm.intl_state.datetime_formatters.push(dtf);
            let proto = lookup_intl_proto(vm, "DateTimeFormat");
            let obj = alloc_object_with_proto(vm, proto, 2)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r = vm.push_root(Value::from_object(obj));
            let a_id = vm.roots.atoms.intern("\0@intl_dtf_id");
            put_own_prop_unchecked(
                vm,
                vm.root_at(r).as_ptr().unwrap(),
                a_id,
                Value::from_f64(idx as f64),
            )
            .map_err(|_| vm.make_range_error("Out of memory"))?;
            let out = vm.root_at(r);
            vm.pop_roots(r);
            Ok(out)
        }
        BuiltinId::IntlDateTimeFormatFormat => {
            let a_id = vm.roots.atoms.intern("\0@intl_dtf_id");
            let id_v = get_prop_by_atom(vm, this, a_id);
            let Some(idx) = id_v.as_f64().map(|n| n as usize) else {
                return Err(vm.make_type_error("this is not an Intl.DateTimeFormat object"));
            };
            let ms = match args.first().copied() {
                None => vm.host_env.clock.now_ms() as f64,
                Some(v) if v.is_undefined() => vm.host_env.clock.now_ms() as f64,
                Some(v) if v.is_object() => {
                    let a_ms = vm.roots.atoms.intern("\0@date_ms");
                    let d = get_prop_by_atom(vm, v, a_ms);
                    if d.is_number() {
                        d.as_f64().unwrap_or(f64::NAN)
                    } else {
                        value_to_number(vm, v)
                    }
                }
                Some(v) => value_to_number(vm, v),
            };
            let Some(dtf) = vm.intl_state.datetime_formatters.get(idx) else {
                return Err(vm.make_type_error("invalid Intl.DateTimeFormat handle"));
            };
            let s = dtf.format(ms).map_err(|e| vm.make_range_error(&e))?;
            let p = vm
                .alloc_str(&s)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(p))
        }
        BuiltinId::IntlDateTimeFormatResolvedOptions => {
            let a_id = vm.roots.atoms.intern("\0@intl_dtf_id");
            let id_v = get_prop_by_atom(vm, this, a_id);
            let Some(idx) = id_v.as_f64().map(|n| n as usize) else {
                return Err(vm.make_type_error("this is not an Intl.DateTimeFormat object"));
            };
            let Some(res) = vm
                .intl_state
                .datetime_formatters
                .get(idx)
                .map(|dtf| dtf.resolved_options().clone())
            else {
                return Err(vm.make_type_error("invalid Intl.DateTimeFormat handle"));
            };
            let op = vm.roots.intrinsics.object_proto;
            let obj = alloc_object_with_proto(vm, op, 10)
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            let r = vm.push_root(Value::from_object(obj));
            put_str_prop(vm, r, "locale", &res.locale)?;
            put_str_prop(vm, r, "calendar", &res.calendar)?;
            put_str_prop(vm, r, "timeZone", &res.time_zone)?;
            if let Some(ds) = res.date_style {
                put_str_prop(vm, r, "dateStyle", ds.as_str())?;
            }
            if let Some(ts) = res.time_style {
                put_str_prop(vm, r, "timeStyle", ts.as_str())?;
            }
            for (k, v) in [
                ("year", &res.year),
                ("month", &res.month),
                ("day", &res.day),
                ("hour", &res.hour),
                ("minute", &res.minute),
                ("second", &res.second),
            ] {
                if let Some(s) = v {
                    put_str_prop(vm, r, k, s)?;
                }
            }
            let out = vm.root_at(r);
            vm.pop_roots(r);
            Ok(out)
        }
        _ => Err(vm.make_type_error("unsupported Intl builtin")),
    }
}
