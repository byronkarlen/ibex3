//! Realm intrinsic graph bootstrap (GC-stress-safe: always reads live roots from `vm.roots.intrinsics`).
//!
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — capability-free globalThis & intrinsic graph

use crate::builtins::BuiltinId;
use crate::object::{alloc_native_fn, alloc_object_with_proto, put_own_prop_unchecked};
use crate::subsystems::define_getter;
use crate::vm::Vm;
use ibex_heap::OutOfMemory;
use ibex_value::{HeapPtr32, Value};

pub(crate) fn def_method(vm: &mut Vm, target: HeapPtr32, name: &str, id: BuiltinId) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(target));
    let fn_name_owned;
    let fn_name = if let Some(sid) = crate::collections::parse_symbol_prop_key(name) {
        fn_name_owned = match vm.symbols.description(sid) {
            Some(d) => format!("[{d}]"),
            None => String::new(),
        };
        fn_name_owned.as_str()
    } else {
        name
    };
    let fn_ptr = alloc_native_fn(vm, id as u32, fn_name, 0)?;
    let r_fn = vm.push_root(Value::from_object(fn_ptr));
    let t_live = vm.root_at(saved).as_ptr().unwrap();
    let f_live = vm.root_at(r_fn);
    let res = def_non_enum_val(vm, t_live, name, f_live);
    vm.pop_roots(saved);
    res
}

fn def_val(vm: &mut Vm, target: HeapPtr32, name: &str, val: Value) -> Result<(), OutOfMemory> {
    let atom = vm.roots.atoms.intern(name);
    put_own_prop_unchecked(vm, target, atom, val)
}

pub(crate) fn def_non_enum_val(vm: &mut Vm, target: HeapPtr32, name: &str, val: Value) -> Result<(), OutOfMemory> {
    def_prop_attrs(vm, target, name, val, true, false, true)
}

pub(crate) fn def_prop_attrs(
    vm: &mut Vm,
    target: HeapPtr32,
    name: &str,
    val: Value,
    writable: bool,
    enumerable: bool,
    configurable: bool,
) -> Result<(), OutOfMemory> {
    let saved = vm.push_root(Value::from_object(target));
    let r_val = vm.push_root(val);
    let op = vm.roots.intrinsics.object_proto;
    let desc = alloc_object_with_proto(vm, op, 4)?;
    let r_desc = vm.push_root(Value::from_object(desc));
    let a_val = vm.roots.atoms.intern("value");
    let a_w = vm.roots.atoms.intern("writable");
    let a_e = vm.roots.atoms.intern("enumerable");
    let a_c = vm.roots.atoms.intern("configurable");
    let v_live = vm.root_at(r_val);
    put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_val, v_live)?;
    put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_w, Value::from_bool(writable))?;
    put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_e, Value::from_bool(enumerable))?;
    put_own_prop_unchecked(vm, vm.root_at(r_desc).as_ptr().unwrap(), a_c, Value::from_bool(configurable))?;
    let key_v = if let Some(sym) = crate::collections::parse_symbol_prop_key(name) {
        Value::from_symbol(sym)
    } else {
        Value::from_string(vm.alloc_ascii(name.as_bytes())?)
    };
    let t_live = vm.root_at(saved);
    let d_live = vm.root_at(r_desc);
    let _ = crate::descriptor::builtin_define_property(vm, t_live, key_v, d_live);
    vm.pop_roots(saved);
    Ok(())
}

/// Bootstrap all realm prototypes, constructors, and capability-free `globalThis`.
pub fn init_intrinsics(vm: &mut Vm) -> Result<(), OutOfMemory> {
    vm.roots.empty_str = vm.alloc_ascii(b"")?;
    vm.roots.intrinsics.object_proto = alloc_object_with_proto(vm, HeapPtr32::NULL, 8)?;

    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.function_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.array_proto = alloc_object_with_proto(vm, op, 24)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.string_proto = alloc_object_with_proto(vm, op, 16)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.number_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.boolean_proto = alloc_object_with_proto(vm, op, 4)?;

    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.error_proto = alloc_object_with_proto(vm, op, 4)?;
    let ep = vm.roots.intrinsics.error_proto;
    vm.roots.intrinsics.type_error_proto = alloc_object_with_proto(vm, ep, 4)?;
    let ep = vm.roots.intrinsics.error_proto;
    vm.roots.intrinsics.range_error_proto = alloc_object_with_proto(vm, ep, 4)?;
    let ep = vm.roots.intrinsics.error_proto;
    vm.roots.intrinsics.reference_error_proto = alloc_object_with_proto(vm, ep, 4)?;
    let ep = vm.roots.intrinsics.error_proto;
    vm.roots.intrinsics.syntax_error_proto = alloc_object_with_proto(vm, ep, 4)?;

    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.symbol_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.bigint_proto = alloc_object_with_proto(vm, op, 4)?;

    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.global_obj = alloc_object_with_proto(vm, op, 64)?;

    // Object.prototype & Object
    def_method(vm, vm.roots.intrinsics.object_proto, "hasOwnProperty", BuiltinId::ObjectProtoHasOwn)?;
    def_method(
        vm,
        vm.roots.intrinsics.object_proto,
        "propertyIsEnumerable",
        BuiltinId::ObjectProtoPropertyIsEnumerable,
    )?;
    def_method(vm, vm.roots.intrinsics.object_proto, "isPrototypeOf", BuiltinId::ObjectProtoIsPrototypeOf)?;
    def_method(vm, vm.roots.intrinsics.object_proto, "toLocaleString", BuiltinId::ObjectProtoToLocaleString)?;
    def_method(vm, vm.roots.intrinsics.object_proto, "toString", BuiltinId::ObjectProtoToString)?;
    def_method(vm, vm.roots.intrinsics.object_proto, "valueOf", BuiltinId::ObjectProtoValueOf)?;
    vm.roots.intrinsics.object_ctor = alloc_native_fn(vm, BuiltinId::ObjectCtor as u32, "Object", 0)?;
    let op = vm.roots.intrinsics.object_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.object_ctor, "prototype", Value::from_object(op), false, false, false)?;
    for (n, id) in [
        ("keys", BuiltinId::ObjectKeys),
        ("values", BuiltinId::ObjectValues),
        ("entries", BuiltinId::ObjectEntries),
        ("assign", BuiltinId::ObjectAssign),
        ("create", BuiltinId::ObjectCreate),
        ("freeze", BuiltinId::ObjectFreeze),
        ("isFrozen", BuiltinId::ObjectIsFrozen),
        ("getPrototypeOf", BuiltinId::ObjectGetProto),
        ("setPrototypeOf", BuiltinId::ObjectSetProto),
        ("hasOwn", BuiltinId::ObjectHasOwn),
        ("is", BuiltinId::ObjectIs),
        ("defineProperty", BuiltinId::ObjectDefineProp),
        ("defineProperties", BuiltinId::ObjectDefineProps),
        ("getOwnPropertyDescriptor", BuiltinId::ObjectGetOwnPropDesc),
        ("getOwnPropertyDescriptors", BuiltinId::ObjectGetOwnPropDescs),
        ("getOwnPropertyNames", BuiltinId::ObjectGetOwnPropNames),
        ("getOwnPropertySymbols", BuiltinId::ObjectGetOwnPropSymbols),
        ("fromEntries", BuiltinId::ObjectFromEntries),
        ("seal", BuiltinId::ObjectSeal),
        ("isSealed", BuiltinId::ObjectIsSealed),
        ("preventExtensions", BuiltinId::ObjectPreventExtensions),
        ("isExtensible", BuiltinId::ObjectIsExtensible),
        ("groupBy", BuiltinId::ObjectGroupBy),
    ] {
        def_method(vm, vm.roots.intrinsics.object_ctor, n, id)?;
    }

    // Function.prototype & Function
    def_method(vm, vm.roots.intrinsics.function_proto, "call", BuiltinId::FunctionCall)?;
    def_method(vm, vm.roots.intrinsics.function_proto, "apply", BuiltinId::FunctionApply)?;
    def_method(vm, vm.roots.intrinsics.function_proto, "bind", BuiltinId::FunctionBind)?;
    def_method(vm, vm.roots.intrinsics.function_proto, "toString", BuiltinId::FunctionToString)?;
    {
        let fp = vm.roots.intrinsics.function_proto;
        def_prop_attrs(vm, fp, "length", Value::from_f64(0.0), false, false, true)?;
        let empty_s = vm.alloc_ascii(b"")?;
        let fp = vm.roots.intrinsics.function_proto;
        def_prop_attrs(vm, fp, "name", Value::from_string(empty_s), false, false, true)?;
        // ES2024 10.2.4.1 %ThrowTypeError% accessors for Function.prototype.{caller,arguments}
        let throw_fn = alloc_native_fn(vm, BuiltinId::ThrowTypeErrorAccessor as u32, "", 0)?;
        let r_tf = vm.push_root(Value::from_object(throw_fn));
        let _ = crate::object_es2024::set_integrity_level(vm, vm.root_at(r_tf), true);
        for prop in ["caller", "arguments"] {
            let op = vm.roots.intrinsics.object_proto;
            let desc = alloc_object_with_proto(vm, op, 4)?;
            let r_d = vm.push_root(Value::from_object(desc));
            let a_g = vm.roots.atoms.intern("get");
            let a_s = vm.roots.atoms.intern("set");
            let a_e = vm.roots.atoms.intern("enumerable");
            let a_c = vm.roots.atoms.intern("configurable");
            let tf_v = vm.root_at(r_tf);
            put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_g, tf_v)?;
            let tf_v = vm.root_at(r_tf);
            put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_s, tf_v)?;
            put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_e, Value::FALSE)?;
            put_own_prop_unchecked(vm, vm.root_at(r_d).as_ptr().unwrap(), a_c, Value::TRUE)?;
            let k = vm.alloc_ascii(prop.as_bytes())?;
            let fp_v = Value::from_object(vm.roots.intrinsics.function_proto);
            let d_v = vm.root_at(r_d);
            let _ = crate::descriptor::builtin_define_property(vm, fp_v, Value::from_string(k), d_v);
            vm.pop_roots(r_d);
        }
        vm.pop_roots(r_tf);
        // ES2024 %GeneratorPrototype% and %GeneratorFunction%.prototype
        let op = vm.roots.intrinsics.object_proto;
        let gen_proto = alloc_object_with_proto(vm, op, 8)?;
        let r_gp = vm.push_root(Value::from_object(gen_proto));
        for m in ["next", "return", "throw"] {
            let f = alloc_native_fn(vm, BuiltinId::GeneratorProtoMethod as u32, m, 0)?;
            def_prop_attrs(vm, vm.root_at(r_gp).as_ptr().unwrap(), m, Value::from_object(f), true, false, true)?;
        }
        let gen_tag = vm.alloc_ascii(b"Generator")?;
        let sym_tag_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_STRING_TAG);
        def_prop_attrs(vm, vm.root_at(r_gp).as_ptr().unwrap(), &sym_tag_k, Value::from_string(gen_tag), false, false, true)?;
        let fp = vm.roots.intrinsics.function_proto;
        let gen_fn_proto = alloc_object_with_proto(vm, fp, 4)?;
        let r_gfp = vm.push_root(Value::from_object(gen_fn_proto));
        def_prop_attrs(vm, vm.root_at(r_gfp).as_ptr().unwrap(), "prototype", vm.root_at(r_gp), false, false, true)?;
        def_prop_attrs(vm, vm.root_at(r_gp).as_ptr().unwrap(), "constructor", vm.root_at(r_gfp), false, false, true)?;
        let gfp_tag = vm.alloc_ascii(b"GeneratorFunction")?;
        def_prop_attrs(vm, vm.root_at(r_gfp).as_ptr().unwrap(), &sym_tag_k, Value::from_string(gfp_tag), false, false, true)?;
        let gen_fn_ctor = alloc_native_fn(vm, BuiltinId::FunctionCtor as u32, "GeneratorFunction", 0)?;
        let r_gfc = vm.push_root(Value::from_object(gen_fn_ctor));
        def_prop_attrs(vm, vm.root_at(r_gfc).as_ptr().unwrap(), "prototype", vm.root_at(r_gfp), false, false, false)?;
        def_prop_attrs(vm, vm.root_at(r_gfp).as_ptr().unwrap(), "constructor", vm.root_at(r_gfc), false, false, true)?;
        let a_gfp = vm.roots.atoms.intern_internal(crate::es2024_ops::GEN_FN_PROTO_KEY);
        let fp = vm.roots.intrinsics.function_proto;
        put_own_prop_unchecked(vm, fp, a_gfp, vm.root_at(r_gfp))?;
        vm.pop_roots(r_gp);
    }
    vm.roots.intrinsics.function_ctor =
        alloc_native_fn(vm, BuiltinId::FunctionCtor as u32, "Function", 0)?;
    let fp = vm.roots.intrinsics.function_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.function_ctor, "prototype", Value::from_object(fp), false, false, false)?;

    // Array.prototype & Array
    for (n, id) in [
        ("push", BuiltinId::ArrayPush),
        ("pop", BuiltinId::ArrayPop),
        ("shift", BuiltinId::ArrayShift),
        ("slice", BuiltinId::ArraySlice),
        ("join", BuiltinId::ArrayJoin),
        ("indexOf", BuiltinId::ArrayIndexOf),
        ("lastIndexOf", BuiltinId::ArrayLastIndexOf),
        ("includes", BuiltinId::ArrayIncludes),
        ("map", BuiltinId::ArrayMap),
        ("filter", BuiltinId::ArrayFilter),
        ("reduce", BuiltinId::ArrayReduce),
        ("forEach", BuiltinId::ArrayForEach),
        ("some", BuiltinId::ArraySome),
        ("every", BuiltinId::ArrayEvery),
        ("find", BuiltinId::ArrayFind),
        ("concat", BuiltinId::ArrayConcat),
        ("reverse", BuiltinId::ArrayReverse),
        ("fill", BuiltinId::ArrayFill),
        ("sort", BuiltinId::ArraySort),
        ("unshift", BuiltinId::ArrayUnshift),
        ("splice", BuiltinId::ArraySplice),
        ("flat", BuiltinId::ArrayFlat),
        ("flatMap", BuiltinId::ArrayFlatMap),
        ("findIndex", BuiltinId::ArrayFindIndex),
        ("findLast", BuiltinId::ArrayFindLast),
        ("findLastIndex", BuiltinId::ArrayFindLastIndex),
        ("at", BuiltinId::ArrayAt),
        ("toReversed", BuiltinId::ArrayToReversed),
        ("toSorted", BuiltinId::ArrayToSorted),
        ("toSpliced", BuiltinId::ArrayToSpliced),
        ("with", BuiltinId::ArrayWith),
        ("reduceRight", BuiltinId::ArrayReduceRight),
        ("values", BuiltinId::ArrayValues),
        ("keys", BuiltinId::ArrayKeys),
        ("entries", BuiltinId::ArrayEntries),
        ("copyWithin", BuiltinId::ArrayCopyWithin),
        ("toString", BuiltinId::ArrayToString),
        ("toLocaleString", BuiltinId::ArrayToLocaleString),
    ] {
        def_method(vm, vm.roots.intrinsics.array_proto, n, id)?;
    }
    def_prop_attrs(vm, vm.roots.intrinsics.array_proto, "length", Value::from_f64(0.0), true, false, false)?;
    let iter_sym_key = crate::collections::symbol_to_prop_key(crate::collections::SYM_ITERATOR);
    let a_vals = vm.roots.atoms.intern("values");
    let arr_vals = crate::object::get_prop_by_atom(vm, Value::from_object(vm.roots.intrinsics.array_proto), a_vals);
    let ap = vm.roots.intrinsics.array_proto;
    def_non_enum_val(vm, ap, &iter_sym_key, arr_vals)?;
    vm.roots.intrinsics.array_ctor = alloc_native_fn(vm, BuiltinId::ArrayCtor as u32, "Array", 0)?;
    let ap = vm.roots.intrinsics.array_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.array_ctor, "prototype", Value::from_object(ap), false, false, false)?;
    def_method(vm, vm.roots.intrinsics.array_ctor, "isArray", BuiltinId::ArrayIsArray)?;
    def_method(vm, vm.roots.intrinsics.array_ctor, "from", BuiltinId::ArrayFrom)?;
    def_method(vm, vm.roots.intrinsics.array_ctor, "of", BuiltinId::ArrayOf)?;

    // String.prototype & String
    for (n, id) in [
        ("slice", BuiltinId::StringSlice),
        ("substring", BuiltinId::StringSubstring),
        ("substr", BuiltinId::StringSubstr),
        ("indexOf", BuiltinId::StringIndexOf),
        ("lastIndexOf", BuiltinId::StringLastIndexOf),
        ("includes", BuiltinId::StringIncludes),
        ("startsWith", BuiltinId::StringStartsWith),
        ("endsWith", BuiltinId::StringEndsWith),
        ("split", BuiltinId::StringSplit),
        ("trim", BuiltinId::StringTrim),
        ("trimStart", BuiltinId::StringTrimStart),
        ("trimEnd", BuiltinId::StringTrimEnd),
        ("padStart", BuiltinId::StringPadStart),
        ("padEnd", BuiltinId::StringPadEnd),
        ("toLowerCase", BuiltinId::StringToLower),
        ("toUpperCase", BuiltinId::StringToUpper),
        ("toLocaleLowerCase", BuiltinId::StringToLower),
        ("toLocaleUpperCase", BuiltinId::StringToUpper),
        ("charAt", BuiltinId::StringCharAt),
        ("charCodeAt", BuiltinId::StringCharCodeAt),
        ("codePointAt", BuiltinId::StringCodePointAt),
        ("at", BuiltinId::StringAt),
        ("repeat", BuiltinId::StringRepeat),
        ("replace", BuiltinId::StringReplace),
        ("replaceAll", BuiltinId::StringReplaceAll),
        ("concat", BuiltinId::StringConcat),
        ("match", BuiltinId::StringMatch),
        ("matchAll", BuiltinId::StringMatchAll),
        ("search", BuiltinId::StringSearch),
        ("toString", BuiltinId::StringValueOf),
        ("valueOf", BuiltinId::StringValueOf),
        ("localeCompare", BuiltinId::StringLocaleCompare),
        ("isWellFormed", BuiltinId::StringIsWellFormed),
        ("toWellFormed", BuiltinId::StringToWellFormed),
    ] {
        def_method(vm, vm.roots.intrinsics.string_proto, n, id)?;
    }
    def_method(vm, vm.roots.intrinsics.string_proto, &iter_sym_key, BuiltinId::StringIterator)?;
    let sp = vm.roots.intrinsics.string_proto;
    def_prop_attrs(vm, sp, "length", Value::from_f64(0.0), false, false, false)?;
    vm.roots.intrinsics.string_ctor = alloc_native_fn(vm, BuiltinId::StringCtor as u32, "String", 0)?;
    let sp = vm.roots.intrinsics.string_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.string_ctor, "prototype", Value::from_object(sp), false, false, false)?;
    def_method(vm, vm.roots.intrinsics.string_ctor, "fromCharCode", BuiltinId::StringFromCharCode)?;
    def_method(vm, vm.roots.intrinsics.string_ctor, "fromCodePoint", BuiltinId::StringFromCodePoint)?;
    def_method(vm, vm.roots.intrinsics.string_ctor, "raw", BuiltinId::StringRaw)?;

    // Number & Boolean
    def_method(vm, vm.roots.intrinsics.number_proto, "toFixed", BuiltinId::NumberToFixed)?;
    def_method(vm, vm.roots.intrinsics.number_proto, "toExponential", BuiltinId::NumberToExponential)?;
    def_method(vm, vm.roots.intrinsics.number_proto, "toPrecision", BuiltinId::NumberToPrecision)?;
    def_method(vm, vm.roots.intrinsics.number_proto, "toString", BuiltinId::NumberToString)?;
    def_method(vm, vm.roots.intrinsics.number_proto, "valueOf", BuiltinId::NumberValueOf)?;
    def_method(vm, vm.roots.intrinsics.number_proto, "toLocaleString", BuiltinId::NumberToLocaleString)?;
    vm.roots.intrinsics.number_ctor = alloc_native_fn(vm, BuiltinId::NumberCtor as u32, "Number", 0)?;
    let np = vm.roots.intrinsics.number_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.number_ctor, "prototype", Value::from_object(np), false, false, false)?;
    def_method(vm, vm.roots.intrinsics.number_ctor, "isNaN", BuiltinId::NumberIsNaN)?;
    def_method(vm, vm.roots.intrinsics.number_ctor, "isFinite", BuiltinId::NumberIsFinite)?;
    def_method(vm, vm.roots.intrinsics.number_ctor, "isInteger", BuiltinId::NumberIsInteger)?;
    def_method(vm, vm.roots.intrinsics.number_ctor, "isSafeInteger", BuiltinId::NumberIsSafeInteger)?;
    for (n, v) in [
        ("MAX_SAFE_INTEGER", Value::from_f64(9_007_199_254_740_991.0)),
        ("MIN_SAFE_INTEGER", Value::from_f64(-9_007_199_254_740_991.0)),
        ("EPSILON", Value::from_f64(f64::EPSILON)),
        ("MAX_VALUE", Value::from_f64(f64::MAX)),
        ("MIN_VALUE", Value::from_f64(f64::from_bits(1))),
        ("NaN", Value::NAN),
        ("POSITIVE_INFINITY", Value::from_f64(f64::INFINITY)),
        ("NEGATIVE_INFINITY", Value::from_f64(f64::NEG_INFINITY)),
    ] {
        def_prop_attrs(vm, vm.roots.intrinsics.number_ctor, n, v, false, false, false)?;
    }

    def_method(vm, vm.roots.intrinsics.boolean_proto, "toString", BuiltinId::BooleanToString)?;
    def_method(vm, vm.roots.intrinsics.boolean_proto, "valueOf", BuiltinId::BooleanValueOf)?;
    vm.roots.intrinsics.boolean_ctor =
        alloc_native_fn(vm, BuiltinId::BooleanCtor as u32, "Boolean", 0)?;
    let bp = vm.roots.intrinsics.boolean_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.boolean_ctor, "prototype", Value::from_object(bp), false, false, false)?;

    // Math
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.math_obj = alloc_object_with_proto(vm, op, 20)?;
    for (n, id) in [
        ("abs", BuiltinId::MathAbs),
        ("floor", BuiltinId::MathFloor),
        ("ceil", BuiltinId::MathCeil),
        ("round", BuiltinId::MathRound),
        ("trunc", BuiltinId::MathTrunc),
        ("min", BuiltinId::MathMin),
        ("max", BuiltinId::MathMax),
        ("sqrt", BuiltinId::MathSqrt),
        ("pow", BuiltinId::MathPow),
        ("sin", BuiltinId::MathSin),
        ("cos", BuiltinId::MathCos),
        ("log", BuiltinId::MathLog),
        ("exp", BuiltinId::MathExp),
        ("imul", BuiltinId::MathImul),
        ("clz32", BuiltinId::MathClz32),
        ("random", BuiltinId::MathRandom),
        ("tan", BuiltinId::MathTan),
        ("asin", BuiltinId::MathAsin),
        ("acos", BuiltinId::MathAcos),
        ("atan", BuiltinId::MathAtan),
        ("atan2", BuiltinId::MathAtan2),
        ("log2", BuiltinId::MathLog2),
        ("log10", BuiltinId::MathLog10),
        ("cbrt", BuiltinId::MathCbrt),
        ("sign", BuiltinId::MathSign),
        ("hypot", BuiltinId::MathHypot),
        ("acosh", BuiltinId::MathAcosh),
        ("asinh", BuiltinId::MathAsinh),
        ("atanh", BuiltinId::MathAtanh),
        ("cosh", BuiltinId::MathCosh),
        ("expm1", BuiltinId::MathExpm1),
        ("fround", BuiltinId::MathFround),
        ("log1p", BuiltinId::MathLog1p),
        ("sinh", BuiltinId::MathSinh),
        ("tanh", BuiltinId::MathTanh),
    ] {
        def_method(vm, vm.roots.intrinsics.math_obj, n, id)?;
    }
    for (n, v) in [
        ("PI", core::f64::consts::PI),
        ("E", core::f64::consts::E),
        ("LN2", core::f64::consts::LN_2),
        ("LN10", core::f64::consts::LN_10),
        ("LOG10E", core::f64::consts::LOG10_E),
        ("LOG2E", core::f64::consts::LOG2_E),
        ("SQRT1_2", core::f64::consts::FRAC_1_SQRT_2),
        ("SQRT2", core::f64::consts::SQRT_2),
    ] {
        def_prop_attrs(vm, vm.roots.intrinsics.math_obj, n, Value::from_f64(v), false, false, false)?;
    }

    let sym_species_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_SPECIES);
    let sym_toprim_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_PRIMITIVE);
    let sym_tag_k = crate::collections::symbol_to_prop_key(crate::collections::SYM_TO_STRING_TAG);
    define_getter(vm, vm.roots.intrinsics.array_ctor, &sym_species_k, BuiltinId::ReturnThisSpecies)?;
    // @ref LLP 0007.016#24-c--dense-rust-fast-paths-for-arrayprototypeslice--arrayprototypeshift-dispatch_fast_extrac-array_genericrs-pic_cachers-intrinsicsrs — mark Array ctor props IS_PROTO so Symbol.species mutation bumps proto_epoch
    let ac_props = unsafe { (*(vm.heap.ptr_to_raw(vm.roots.intrinsics.array_ctor) as *const ibex_heap::NativeFnCell)).props };
    if !ac_props.is_null() { crate::object::mark_as_prototype_chain(vm, ac_props); }

    // Optional link-time ES2024 subsystems (dead-stripped under `--aot-size` when unreferenced)
    if let Some(h) = vm.subsystems.json {
        (h.init)(vm)?;
    }
    if let Some(h) = vm.subsystems.date {
        (h.init)(vm)?;
    }
    if let Some(h) = vm.subsystems.regexp {
        (h.init)(vm)?;
    }
    if let Some(h) = vm.subsystems.promise {
        (h.init)(vm)?;
    }
    if let Some(h) = vm.subsystems.collections {
        (h.init)(vm)?;
    }

    // Symbol
    def_method(vm, vm.roots.intrinsics.symbol_proto, "toString", BuiltinId::SymbolToString)?;
    def_method(vm, vm.roots.intrinsics.symbol_proto, "valueOf", BuiltinId::SymbolValueOf)?;
    define_getter(vm, vm.roots.intrinsics.symbol_proto, "description", BuiltinId::SymbolDescriptionGetter)?;
    let fn_toprim = alloc_native_fn(vm, BuiltinId::SymbolToPrimitiveFn as u32, "[Symbol.toPrimitive]", 0)?;
    def_prop_attrs(vm, vm.roots.intrinsics.symbol_proto, &sym_toprim_k, Value::from_object(fn_toprim), false, false, true)?;
    let sym_tag_s = vm.alloc_ascii(b"Symbol")?;
    def_prop_attrs(vm, vm.roots.intrinsics.symbol_proto, &sym_tag_k, Value::from_string(sym_tag_s), false, false, true)?;
    vm.roots.intrinsics.symbol_ctor = alloc_native_fn(vm, BuiltinId::SymbolCtor as u32, "Symbol", 0)?;
    let symp = vm.roots.intrinsics.symbol_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.symbol_ctor, "prototype", Value::from_object(symp), false, false, false)?;
    def_method(vm, vm.roots.intrinsics.symbol_ctor, "for", BuiltinId::SymbolFor)?;
    def_method(vm, vm.roots.intrinsics.symbol_ctor, "keyFor", BuiltinId::SymbolKeyFor)?;
    for (n, sym) in [
        ("iterator", crate::collections::SYM_ITERATOR),
        ("asyncIterator", crate::collections::SYM_ASYNC_ITERATOR),
        ("toStringTag", crate::collections::SYM_TO_STRING_TAG),
        ("toPrimitive", crate::collections::SYM_TO_PRIMITIVE),
        ("hasInstance", crate::collections::SYM_HAS_INSTANCE),
        ("species", crate::collections::SYM_SPECIES),
        ("isConcatSpreadable", crate::collections::SYM_IS_CONCAT_SPREADABLE),
        ("match", crate::collections::SYM_MATCH),
        ("matchAll", crate::collections::SYM_MATCH_ALL),
        ("replace", crate::collections::SYM_REPLACE),
        ("search", crate::collections::SYM_SEARCH),
        ("split", crate::collections::SYM_SPLIT),
        ("unscopables", crate::collections::SYM_UNSCOPABLES),
        ("dispose", crate::collections::SYM_DISPOSE),
    ] {
        def_prop_attrs(vm, vm.roots.intrinsics.symbol_ctor, n, Value::from_symbol(sym), false, false, false)?;
    }

    // BigInt
    def_method(vm, vm.roots.intrinsics.bigint_proto, "toString", BuiltinId::BigIntToString)?;
    def_method(vm, vm.roots.intrinsics.bigint_proto, "valueOf", BuiltinId::BigIntValueOf)?;
    def_method(vm, vm.roots.intrinsics.bigint_proto, "toLocaleString", BuiltinId::BigIntToLocaleString)?;
    let bi_tag_s = vm.alloc_ascii(b"BigInt")?;
    def_prop_attrs(vm, vm.roots.intrinsics.bigint_proto, &sym_tag_k, Value::from_string(bi_tag_s), false, false, true)?;
    vm.roots.intrinsics.bigint_ctor = alloc_native_fn(vm, BuiltinId::BigIntCtor as u32, "BigInt", 0)?;
    let bip = vm.roots.intrinsics.bigint_proto;
    def_prop_attrs(vm, vm.roots.intrinsics.bigint_ctor, "prototype", Value::from_object(bip), false, false, false)?;
    def_method(vm, vm.roots.intrinsics.bigint_ctor, "asIntN", BuiltinId::BigIntAsIntN)?;
    def_method(vm, vm.roots.intrinsics.bigint_ctor, "asUintN", BuiltinId::BigIntAsUintN)?;

    // Proxy & Reflect
    vm.roots.intrinsics.proxy_ctor = alloc_native_fn(vm, BuiltinId::ProxyCtor as u32, "Proxy", 0)?;
    def_method(vm, vm.roots.intrinsics.proxy_ctor, "revocable", BuiltinId::ProxyRevocable)?;

    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.reflect_obj = alloc_object_with_proto(vm, op, 16)?;
    for (n, id) in [
        ("get", BuiltinId::ReflectGet),
        ("set", BuiltinId::ReflectSet),
        ("has", BuiltinId::ReflectHas),
        ("deleteProperty", BuiltinId::ReflectDelete),
        ("apply", BuiltinId::ReflectApply),
        ("getPrototypeOf", BuiltinId::ReflectGetProto),
        ("setPrototypeOf", BuiltinId::ReflectSetPrototypeOf),
        ("ownKeys", BuiltinId::ReflectOwnKeys),
        ("construct", BuiltinId::ReflectConstruct),
        ("defineProperty", BuiltinId::ReflectDefineProperty),
        ("getOwnPropertyDescriptor", BuiltinId::ReflectGetOwnPropertyDescriptor),
        ("isExtensible", BuiltinId::ReflectIsExtensible),
        ("preventExtensions", BuiltinId::ReflectPreventExtensions),
    ] {
        def_method(vm, vm.roots.intrinsics.reflect_obj, n, id)?;
    }

    // Errors
    let err_name = vm.alloc_ascii(b"Error")?;
    let ep = vm.roots.intrinsics.error_proto;
    def_non_enum_val(vm, ep, "name", Value::from_string(err_name))?;
    let empty_str = vm.alloc_ascii(b"")?;
    let ep = vm.roots.intrinsics.error_proto;
    def_non_enum_val(vm, ep, "message", Value::from_string(empty_str))?;
    let empty_stack = vm.alloc_ascii(b"")?;
    let ep = vm.roots.intrinsics.error_proto;
    def_non_enum_val(vm, ep, "stack", Value::from_string(empty_stack))?;
    let ep = vm.roots.intrinsics.error_proto;
    def_method(vm, ep, "toString", BuiltinId::ErrorToString)?;
    for (name, id, proto_field) in [
        ("Error", BuiltinId::ErrorCtor, 0),
        ("TypeError", BuiltinId::TypeErrorCtor, 1),
        ("RangeError", BuiltinId::RangeErrorCtor, 2),
        ("ReferenceError", BuiltinId::ReferenceErrorCtor, 3),
        ("SyntaxError", BuiltinId::SyntaxErrorCtor, 4),
    ] {
        let ctor = alloc_native_fn(vm, id as u32, name, 0)?;
        match proto_field {
            0 => {
                vm.roots.intrinsics.error_ctor = ctor;
                def_method(vm, ctor, "captureStackTrace", BuiltinId::ErrorCaptureStackTrace)?;
            }
            1 => vm.roots.intrinsics.type_error_ctor = ctor,
            2 => vm.roots.intrinsics.range_error_ctor = ctor,
            3 => vm.roots.intrinsics.reference_error_ctor = ctor,
            _ => vm.roots.intrinsics.syntax_error_ctor = ctor,
        }
        if proto_field != 0 {
            let sub_name = vm.alloc_ascii(name.as_bytes())?;
            let proto = match proto_field {
                1 => vm.roots.intrinsics.type_error_proto,
                2 => vm.roots.intrinsics.range_error_proto,
                3 => vm.roots.intrinsics.reference_error_proto,
                _ => vm.roots.intrinsics.syntax_error_proto,
            };
            def_non_enum_val(vm, proto, "name", Value::from_string(sub_name))?;
            let empty_msg = vm.alloc_ascii(b"")?;
            let proto = match proto_field {
                1 => vm.roots.intrinsics.type_error_proto,
                2 => vm.roots.intrinsics.range_error_proto,
                3 => vm.roots.intrinsics.reference_error_proto,
                _ => vm.roots.intrinsics.syntax_error_proto,
            };
            def_non_enum_val(vm, proto, "message", Value::from_string(empty_msg))?;
        }
        let (ctor_live, proto_live) = match proto_field {
            0 => (vm.roots.intrinsics.error_ctor, vm.roots.intrinsics.error_proto),
            1 => (vm.roots.intrinsics.type_error_ctor, vm.roots.intrinsics.type_error_proto),
            2 => (vm.roots.intrinsics.range_error_ctor, vm.roots.intrinsics.range_error_proto),
            3 => (vm.roots.intrinsics.reference_error_ctor, vm.roots.intrinsics.reference_error_proto),
            _ => (vm.roots.intrinsics.syntax_error_ctor, vm.roots.intrinsics.syntax_error_proto),
        };
        if proto_field != 0 {
            let _ = crate::object::set_prototype_of(vm, ctor_live, vm.roots.intrinsics.error_ctor);
        }
        def_prop_attrs(vm, ctor_live, "prototype", Value::from_object(proto_live), false, false, false)?;
    }
    // EvalError, URIError, AggregateError (subclasses of Error / Error.prototype)
    for (name, id) in [
        ("EvalError", BuiltinId::EvalErrorCtor),
        ("URIError", BuiltinId::URIErrorCtor),
        ("AggregateError", BuiltinId::AggregateErrorCtor),
    ] {
        let ep = vm.roots.intrinsics.error_proto;
        let sub_proto = alloc_object_with_proto(vm, ep, 4)?;
        let r_sp = vm.push_root(Value::from_object(sub_proto));
        let sub_name = vm.alloc_ascii(name.as_bytes())?;
        def_non_enum_val(vm, vm.root_at(r_sp).as_ptr().unwrap(), "name", Value::from_string(sub_name))?;
        let empty = vm.alloc_ascii(b"")?;
        def_non_enum_val(vm, vm.root_at(r_sp).as_ptr().unwrap(), "message", Value::from_string(empty))?;
        let ctor = alloc_native_fn(vm, id as u32, name, 0)?;
        let r_ctor = vm.push_root(Value::from_object(ctor));
        let _ = crate::object::set_prototype_of(vm, vm.root_at(r_ctor).as_ptr().unwrap(), vm.roots.intrinsics.error_ctor);
        let sp_val = vm.root_at(r_sp);
        def_prop_attrs(vm, vm.root_at(r_ctor).as_ptr().unwrap(), "prototype", sp_val, false, false, false)?;
        let ctor_val = vm.root_at(r_ctor);
        def_non_enum_val(vm, vm.root_at(r_sp).as_ptr().unwrap(), "constructor", ctor_val)?;
        let ctor_val = vm.root_at(r_ctor);
        def_non_enum_val(vm, vm.roots.intrinsics.global_obj, name, ctor_val)?;
        vm.pop_roots(r_sp);
    }

    // Optional TypedArray / ArrayBuffer / DataView subsystem
    if let Some(h) = vm.subsystems.typed_array {
        (h.init)(vm)?;
    }

    // console (bound_cap selects ConsoleLevel / method tag; see crate::console)
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.console_obj = alloc_object_with_proto(vm, op, 16)?;
    let c = vm.roots.intrinsics.console_obj;
    crate::console::install_console_methods(vm, c)?;

    // Wire globalThis (capability-free: no fs, net, process, require, eval!)
    let gv = Value::from_object(vm.roots.intrinsics.global_obj);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "globalThis", gv)?;
    def_prop_attrs(vm, vm.roots.intrinsics.global_obj, "undefined", Value::UNDEFINED, false, false, false)?;
    def_prop_attrs(vm, vm.roots.intrinsics.global_obj, "NaN", Value::NAN, false, false, false)?;
    def_prop_attrs(vm, vm.roots.intrinsics.global_obj, "Infinity", Value::from_f64(f64::INFINITY), false, false, false)?;
    let v = Value::from_object(vm.roots.intrinsics.object_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Object", v)?;
    let v = Value::from_object(vm.roots.intrinsics.function_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Function", v)?;
    let v = Value::from_object(vm.roots.intrinsics.array_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Array", v)?;
    let v = Value::from_object(vm.roots.intrinsics.string_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "String", v)?;
    let v = Value::from_object(vm.roots.intrinsics.number_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Number", v)?;
    let v = Value::from_object(vm.roots.intrinsics.boolean_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Boolean", v)?;
    let v = Value::from_object(vm.roots.intrinsics.math_obj);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Math", v)?;
    let v = Value::from_object(vm.roots.intrinsics.error_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Error", v)?;
    let v = Value::from_object(vm.roots.intrinsics.type_error_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "TypeError", v)?;
    let v = Value::from_object(vm.roots.intrinsics.range_error_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "RangeError", v)?;
    let v = Value::from_object(vm.roots.intrinsics.reference_error_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "ReferenceError", v)?;
    let v = Value::from_object(vm.roots.intrinsics.syntax_error_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "SyntaxError", v)?;
    let v = Value::from_object(vm.roots.intrinsics.symbol_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Symbol", v)?;
    let v = Value::from_object(vm.roots.intrinsics.bigint_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "BigInt", v)?;
    let v = Value::from_object(vm.roots.intrinsics.proxy_ctor);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Proxy", v)?;
    let v = Value::from_object(vm.roots.intrinsics.reflect_obj);
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "Reflect", v)?;
    if let Some(h) = vm.subsystems.uri_clone {
        (h.init)(vm)?;
    }
    def_method(vm, vm.roots.intrinsics.global_obj, "eval", BuiltinId::Eval)?;
    let v = Value::from_object(vm.roots.intrinsics.console_obj);
    def_val(vm, vm.roots.intrinsics.global_obj, "console", v)?;
    let print_fn = alloc_native_fn(
        vm,
        BuiltinId::Print as u32,
        "print",
        crate::console::PRINT_RAW_TAG,
    )?;
    def_non_enum_val(vm, vm.roots.intrinsics.global_obj, "print", Value::from_object(print_fn))?;
    def_method(vm, vm.roots.intrinsics.global_obj, "__ibex_now_ms", BuiltinId::NowMs)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "parseInt", BuiltinId::ParseInt)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "parseFloat", BuiltinId::ParseFloat)?;
    let a_pi = vm.roots.atoms.intern("parseInt");
    let pi_fn = crate::object::get_prop_by_atom(vm, Value::from_object(vm.roots.intrinsics.global_obj), a_pi);
    def_non_enum_val(vm, vm.roots.intrinsics.number_ctor, "parseInt", pi_fn)?;
    let a_pf = vm.roots.atoms.intern("parseFloat");
    let pf_fn = crate::object::get_prop_by_atom(vm, Value::from_object(vm.roots.intrinsics.global_obj), a_pf);
    def_non_enum_val(vm, vm.roots.intrinsics.number_ctor, "parseFloat", pf_fn)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "isNaN", BuiltinId::GlobalIsNaN)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "isFinite", BuiltinId::GlobalIsFinite)?;

    crate::es2024_wave::init_wave_intrinsics(vm)?;
    crate::iter_ops::init_iterator_intrinsics(vm)?;

    // Wire non-enumerable `*.prototype.constructor` links per ES2024 (skipping omitted optional subsystems).
    for i in 0..25usize {
        let (p, c) = match i {
            0 => (vm.roots.intrinsics.object_proto, vm.roots.intrinsics.object_ctor),
            1 => (vm.roots.intrinsics.function_proto, vm.roots.intrinsics.function_ctor),
            2 => (vm.roots.intrinsics.array_proto, vm.roots.intrinsics.array_ctor),
            3 => (vm.roots.intrinsics.string_proto, vm.roots.intrinsics.string_ctor),
            4 => (vm.roots.intrinsics.number_proto, vm.roots.intrinsics.number_ctor),
            5 => (vm.roots.intrinsics.boolean_proto, vm.roots.intrinsics.boolean_ctor),
            6 => (vm.roots.intrinsics.date_proto, vm.roots.intrinsics.date_obj),
            7 => (vm.roots.intrinsics.regexp_proto, vm.roots.intrinsics.regexp_ctor),
            8 => (vm.roots.intrinsics.promise_proto, vm.roots.intrinsics.promise_ctor),
            9 => (vm.roots.intrinsics.map_proto, vm.roots.intrinsics.map_ctor),
            10 => (vm.roots.intrinsics.set_proto, vm.roots.intrinsics.set_ctor),
            11 => (vm.roots.intrinsics.weakmap_proto, vm.roots.intrinsics.weakmap_ctor),
            12 => (vm.roots.intrinsics.weakset_proto, vm.roots.intrinsics.weakset_ctor),
            13 => (vm.roots.intrinsics.weakref_proto, vm.roots.intrinsics.weakref_ctor),
            14 => (vm.roots.intrinsics.symbol_proto, vm.roots.intrinsics.symbol_ctor),
            15 => (vm.roots.intrinsics.bigint_proto, vm.roots.intrinsics.bigint_ctor),
            16 => (vm.roots.intrinsics.error_proto, vm.roots.intrinsics.error_ctor),
            17 => (vm.roots.intrinsics.type_error_proto, vm.roots.intrinsics.type_error_ctor),
            18 => (vm.roots.intrinsics.range_error_proto, vm.roots.intrinsics.range_error_ctor),
            19 => (vm.roots.intrinsics.reference_error_proto, vm.roots.intrinsics.reference_error_ctor),
            20 => (vm.roots.intrinsics.syntax_error_proto, vm.roots.intrinsics.syntax_error_ctor),
            21 => (vm.roots.intrinsics.array_buffer_proto, vm.roots.intrinsics.array_buffer_ctor),
            22 => (vm.roots.intrinsics.uint8_array_proto, vm.roots.intrinsics.uint8_array_ctor),
            23 => (vm.roots.intrinsics.int32_array_proto, vm.roots.intrinsics.int32_array_ctor),
            _ => (vm.roots.intrinsics.float64_array_proto, vm.roots.intrinsics.float64_array_ctor),
        };
        if !p.is_null() && !c.is_null() {
            def_non_enum_val(vm, p, "constructor", Value::from_object(c))?;
        }
    }

    #[cfg(feature = "intl")]
    crate::intl_bridge::init_intl_intrinsics(vm)?;
    #[cfg(feature = "web-apis")]
    crate::web_apis::init_web_api_intrinsics(vm)?;

    // Pre-intern the 8 static `typeof` strings for zero-alloc inline `TypeOf`
    for (i, name) in [
        "undefined",
        "object",
        "boolean",
        "number",
        "string",
        "symbol",
        "bigint",
        "function",
    ]
    .into_iter()
    .enumerate()
    {
        vm.roots.intrinsics.typeof_strs[i] = vm.alloc_ascii(name.as_bytes())?;
    }
    Ok(())
}

/// Dispatch small ES2024 prototype / meta-property builtins (`Boolean.prototype.toString`,
/// `Function.prototype.toString`, and `new.target`).
pub(crate) fn dispatch_proto_misc(
    vm: &mut Vm,
    id: BuiltinId,
    this_val: Value,
) -> Result<Value, Value> {
    match id {
        BuiltinId::BooleanToString => {
            let unboxed = crate::es2024_ops::unbox_primitive(vm, this_val).unwrap_or(this_val);
            let b = unboxed
                .as_bool()
                .ok_or_else(|| vm.make_type_error("Boolean.prototype.toString requires a boolean"))?;
            let s = vm
                .alloc_ascii(if b { b"true" } else { b"false" })
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(s))
        }
        BuiltinId::FunctionToString => {
            if !crate::proxy::is_callable(vm, this_val) {
                return Err(vm.make_type_error("Function.prototype.toString requires a function"));
            }
            let a_name = vm.wk.name;
            let nv = crate::object::get_prop_by_atom(vm, this_val, a_name);
            let name = if nv.is_string() {
                let raw = unsafe { crate::string::heap_string_to_rust(&vm.heap, nv.as_ptr().unwrap()) };
                if raw == "<anonymous>" || raw == "<arrow>" || raw == "<class>" || raw.starts_with('#') {
                    String::new()
                } else {
                    raw
                }
            } else {
                String::new()
            };
            let s = vm
                .alloc_str(&format!("function {name}() {{ [native code] }}"))
                .map_err(|_| vm.make_range_error("Out of memory"))?;
            Ok(Value::from_string(s))
        }
        BuiltinId::GetNewTarget => Ok(crate::es2024_ops::resolve_new_target(vm)),
        _ => Ok(Value::UNDEFINED),
    }
}
