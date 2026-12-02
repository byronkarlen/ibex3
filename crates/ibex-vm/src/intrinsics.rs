//! Realm intrinsic graph bootstrap (GC-stress-safe: always reads live roots from `vm.roots.intrinsics`).
//!
//! @ref LLP 0001#5-capability-security-invariants-phase-1 — capability-free globalThis & intrinsic graph

use crate::builtins::BuiltinId;
use crate::object::{alloc_native_fn, alloc_object_with_proto, put_own_prop_unchecked};
use crate::vm::Vm;
use ibex_heap::OutOfMemory;
use ibex_value::{HeapPtr32, Value};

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

/// Bootstrap all realm prototypes, constructors, and capability-free `globalThis`.
pub fn init_intrinsics(vm: &mut Vm) -> Result<(), OutOfMemory> {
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
    vm.roots.intrinsics.array_buffer_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.uint8_array_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.int32_array_proto = alloc_object_with_proto(vm, op, 4)?;
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.float64_array_proto = alloc_object_with_proto(vm, op, 4)?;

    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.global_obj = alloc_object_with_proto(vm, op, 32)?;

    // Object.prototype & Object
    def_method(vm, vm.roots.intrinsics.object_proto, "hasOwnProperty", BuiltinId::ObjectProtoHasOwn)?;
    def_method(vm, vm.roots.intrinsics.object_proto, "toString", BuiltinId::ObjectProtoToString)?;
    vm.roots.intrinsics.object_ctor = alloc_native_fn(vm, BuiltinId::ObjectCtor as u32, "Object", 0)?;
    let op = vm.roots.intrinsics.object_proto;
    def_val(vm, vm.roots.intrinsics.object_ctor, "prototype", Value::from_object(op))?;
    for (n, id) in [
        ("keys", BuiltinId::ObjectKeys),
        ("values", BuiltinId::ObjectValues),
        ("entries", BuiltinId::ObjectEntries),
        ("assign", BuiltinId::ObjectAssign),
        ("create", BuiltinId::ObjectCreate),
        ("freeze", BuiltinId::ObjectFreeze),
        ("isFrozen", BuiltinId::ObjectIsFrozen),
        ("getPrototypeOf", BuiltinId::ObjectGetProto),
        ("hasOwn", BuiltinId::ObjectHasOwn),
    ] {
        def_method(vm, vm.roots.intrinsics.object_ctor, n, id)?;
    }

    // Function.prototype & Function
    def_method(vm, vm.roots.intrinsics.function_proto, "call", BuiltinId::FunctionCall)?;
    def_method(vm, vm.roots.intrinsics.function_proto, "apply", BuiltinId::FunctionApply)?;
    vm.roots.intrinsics.function_ctor =
        alloc_native_fn(vm, BuiltinId::FunctionCtor as u32, "Function", 0)?;
    let fp = vm.roots.intrinsics.function_proto;
    def_val(vm, vm.roots.intrinsics.function_ctor, "prototype", Value::from_object(fp))?;

    // Array.prototype & Array
    for (n, id) in [
        ("push", BuiltinId::ArrayPush),
        ("pop", BuiltinId::ArrayPop),
        ("shift", BuiltinId::ArrayShift),
        ("slice", BuiltinId::ArraySlice),
        ("join", BuiltinId::ArrayJoin),
        ("indexOf", BuiltinId::ArrayIndexOf),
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
    ] {
        def_method(vm, vm.roots.intrinsics.array_proto, n, id)?;
    }
    vm.roots.intrinsics.array_ctor = alloc_native_fn(vm, BuiltinId::ArrayCtor as u32, "Array", 0)?;
    let ap = vm.roots.intrinsics.array_proto;
    def_val(vm, vm.roots.intrinsics.array_ctor, "prototype", Value::from_object(ap))?;
    def_method(vm, vm.roots.intrinsics.array_ctor, "isArray", BuiltinId::ArrayIsArray)?;
    def_method(vm, vm.roots.intrinsics.array_ctor, "from", BuiltinId::ArrayFrom)?;

    // String.prototype & String
    for (n, id) in [
        ("slice", BuiltinId::StringSlice),
        ("substring", BuiltinId::StringSubstring),
        ("indexOf", BuiltinId::StringIndexOf),
        ("includes", BuiltinId::StringIncludes),
        ("startsWith", BuiltinId::StringStartsWith),
        ("endsWith", BuiltinId::StringEndsWith),
        ("split", BuiltinId::StringSplit),
        ("trim", BuiltinId::StringTrim),
        ("toLowerCase", BuiltinId::StringToLower),
        ("toUpperCase", BuiltinId::StringToUpper),
        ("charAt", BuiltinId::StringCharAt),
        ("charCodeAt", BuiltinId::StringCharCodeAt),
        ("repeat", BuiltinId::StringRepeat),
        ("replace", BuiltinId::StringReplace),
    ] {
        def_method(vm, vm.roots.intrinsics.string_proto, n, id)?;
    }
    vm.roots.intrinsics.string_ctor = alloc_native_fn(vm, BuiltinId::StringCtor as u32, "String", 0)?;
    let sp = vm.roots.intrinsics.string_proto;
    def_val(vm, vm.roots.intrinsics.string_ctor, "prototype", Value::from_object(sp))?;
    def_method(vm, vm.roots.intrinsics.string_ctor, "fromCharCode", BuiltinId::StringFromCharCode)?;

    // Number & Boolean
    def_method(vm, vm.roots.intrinsics.number_proto, "toFixed", BuiltinId::NumberToFixed)?;
    def_method(vm, vm.roots.intrinsics.number_proto, "toString", BuiltinId::NumberToString)?;
    vm.roots.intrinsics.number_ctor = alloc_native_fn(vm, BuiltinId::NumberCtor as u32, "Number", 0)?;
    let np = vm.roots.intrinsics.number_proto;
    def_val(vm, vm.roots.intrinsics.number_ctor, "prototype", Value::from_object(np))?;
    def_method(vm, vm.roots.intrinsics.number_ctor, "isNaN", BuiltinId::NumberIsNaN)?;
    def_method(vm, vm.roots.intrinsics.number_ctor, "isFinite", BuiltinId::NumberIsFinite)?;
    def_method(vm, vm.roots.intrinsics.number_ctor, "isInteger", BuiltinId::NumberIsInteger)?;
    def_val(vm, vm.roots.intrinsics.number_ctor, "MAX_SAFE_INTEGER", Value::from_f64(9_007_199_254_740_991.0))?;
    def_val(vm, vm.roots.intrinsics.number_ctor, "MIN_SAFE_INTEGER", Value::from_f64(-9_007_199_254_740_991.0))?;
    def_val(vm, vm.roots.intrinsics.number_ctor, "NaN", Value::NAN)?;
    def_val(vm, vm.roots.intrinsics.number_ctor, "POSITIVE_INFINITY", Value::from_f64(f64::INFINITY))?;
    def_val(vm, vm.roots.intrinsics.number_ctor, "NEGATIVE_INFINITY", Value::from_f64(f64::NEG_INFINITY))?;

    vm.roots.intrinsics.boolean_ctor =
        alloc_native_fn(vm, BuiltinId::BooleanCtor as u32, "Boolean", 0)?;
    let bp = vm.roots.intrinsics.boolean_proto;
    def_val(vm, vm.roots.intrinsics.boolean_ctor, "prototype", Value::from_object(bp))?;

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
    ] {
        def_method(vm, vm.roots.intrinsics.math_obj, n, id)?;
    }
    def_val(vm, vm.roots.intrinsics.math_obj, "PI", Value::from_f64(core::f64::consts::PI))?;
    def_val(vm, vm.roots.intrinsics.math_obj, "E", Value::from_f64(core::f64::consts::E))?;

    // JSON
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.json_obj = alloc_object_with_proto(vm, op, 4)?;
    def_method(vm, vm.roots.intrinsics.json_obj, "parse", BuiltinId::JsonParse)?;
    def_method(vm, vm.roots.intrinsics.json_obj, "stringify", BuiltinId::JsonStringify)?;

    // Date
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.date_obj = alloc_object_with_proto(vm, op, 4)?;
    def_method(vm, vm.roots.intrinsics.date_obj, "now", BuiltinId::DateNow)?;

    // Errors
    for (name, id, proto_field) in [
        ("Error", BuiltinId::ErrorCtor, 0),
        ("TypeError", BuiltinId::TypeErrorCtor, 1),
        ("RangeError", BuiltinId::RangeErrorCtor, 2),
        ("ReferenceError", BuiltinId::ReferenceErrorCtor, 3),
        ("SyntaxError", BuiltinId::SyntaxErrorCtor, 4),
    ] {
        let ctor = alloc_native_fn(vm, id as u32, name, 0)?;
        let proto = match proto_field {
            0 => {
                vm.roots.intrinsics.error_ctor = ctor;
                vm.roots.intrinsics.error_proto
            }
            1 => {
                vm.roots.intrinsics.type_error_ctor = ctor;
                vm.roots.intrinsics.type_error_proto
            }
            2 => {
                vm.roots.intrinsics.range_error_ctor = ctor;
                vm.roots.intrinsics.range_error_proto
            }
            3 => {
                vm.roots.intrinsics.reference_error_ctor = ctor;
                vm.roots.intrinsics.reference_error_proto
            }
            _ => {
                vm.roots.intrinsics.syntax_error_ctor = ctor;
                vm.roots.intrinsics.syntax_error_proto
            }
        };
        def_val(vm, ctor, "prototype", Value::from_object(proto))?;
    }

    // TypedArrays & ArrayBuffer
    for idx in 0..3 {
        for (n, id) in [
            ("fill", BuiltinId::TypedArrayFill),
            ("subarray", BuiltinId::TypedArraySubarray),
            ("set", BuiltinId::TypedArraySet),
        ] {
            let p = match idx {
                0 => vm.roots.intrinsics.uint8_array_proto,
                1 => vm.roots.intrinsics.int32_array_proto,
                _ => vm.roots.intrinsics.float64_array_proto,
            };
            def_method(vm, p, n, id)?;
        }
    }
    vm.roots.intrinsics.array_buffer_ctor =
        alloc_native_fn(vm, BuiltinId::ArrayBufferCtor as u32, "ArrayBuffer", 0)?;
    let abp = vm.roots.intrinsics.array_buffer_proto;
    def_val(vm, vm.roots.intrinsics.array_buffer_ctor, "prototype", Value::from_object(abp))?;

    vm.roots.intrinsics.uint8_array_ctor =
        alloc_native_fn(vm, BuiltinId::Uint8ArrayCtor as u32, "Uint8Array", 0)?;
    let u8p = vm.roots.intrinsics.uint8_array_proto;
    def_val(vm, vm.roots.intrinsics.uint8_array_ctor, "prototype", Value::from_object(u8p))?;

    vm.roots.intrinsics.int32_array_ctor =
        alloc_native_fn(vm, BuiltinId::Int32ArrayCtor as u32, "Int32Array", 0)?;
    let i32p = vm.roots.intrinsics.int32_array_proto;
    def_val(vm, vm.roots.intrinsics.int32_array_ctor, "prototype", Value::from_object(i32p))?;

    vm.roots.intrinsics.float64_array_ctor =
        alloc_native_fn(vm, BuiltinId::Float64ArrayCtor as u32, "Float64Array", 0)?;
    let f64p = vm.roots.intrinsics.float64_array_proto;
    def_val(vm, vm.roots.intrinsics.float64_array_ctor, "prototype", Value::from_object(f64p))?;

    // console
    let op = vm.roots.intrinsics.object_proto;
    vm.roots.intrinsics.console_obj = alloc_object_with_proto(vm, op, 4)?;
    def_method(vm, vm.roots.intrinsics.console_obj, "log", BuiltinId::Print)?;

    // Wire globalThis (capability-free: no fs, net, process, require, eval!)
    let gv = Value::from_object(vm.roots.intrinsics.global_obj);
    def_val(vm, vm.roots.intrinsics.global_obj, "globalThis", gv)?;
    def_val(vm, vm.roots.intrinsics.global_obj, "undefined", Value::UNDEFINED)?;
    def_val(vm, vm.roots.intrinsics.global_obj, "NaN", Value::NAN)?;
    def_val(vm, vm.roots.intrinsics.global_obj, "Infinity", Value::from_f64(f64::INFINITY))?;
    let v = Value::from_object(vm.roots.intrinsics.object_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Object", v)?;
    let v = Value::from_object(vm.roots.intrinsics.function_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Function", v)?;
    let v = Value::from_object(vm.roots.intrinsics.array_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Array", v)?;
    let v = Value::from_object(vm.roots.intrinsics.string_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "String", v)?;
    let v = Value::from_object(vm.roots.intrinsics.number_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Number", v)?;
    let v = Value::from_object(vm.roots.intrinsics.boolean_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Boolean", v)?;
    let v = Value::from_object(vm.roots.intrinsics.math_obj);
    def_val(vm, vm.roots.intrinsics.global_obj, "Math", v)?;
    let v = Value::from_object(vm.roots.intrinsics.json_obj);
    def_val(vm, vm.roots.intrinsics.global_obj, "JSON", v)?;
    let v = Value::from_object(vm.roots.intrinsics.date_obj);
    def_val(vm, vm.roots.intrinsics.global_obj, "Date", v)?;
    let v = Value::from_object(vm.roots.intrinsics.error_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Error", v)?;
    let v = Value::from_object(vm.roots.intrinsics.type_error_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "TypeError", v)?;
    let v = Value::from_object(vm.roots.intrinsics.range_error_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "RangeError", v)?;
    let v = Value::from_object(vm.roots.intrinsics.reference_error_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "ReferenceError", v)?;
    let v = Value::from_object(vm.roots.intrinsics.syntax_error_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "SyntaxError", v)?;
    let v = Value::from_object(vm.roots.intrinsics.array_buffer_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "ArrayBuffer", v)?;
    let v = Value::from_object(vm.roots.intrinsics.uint8_array_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Uint8Array", v)?;
    let v = Value::from_object(vm.roots.intrinsics.int32_array_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Int32Array", v)?;
    let v = Value::from_object(vm.roots.intrinsics.float64_array_ctor);
    def_val(vm, vm.roots.intrinsics.global_obj, "Float64Array", v)?;
    let v = Value::from_object(vm.roots.intrinsics.console_obj);
    def_val(vm, vm.roots.intrinsics.global_obj, "console", v)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "print", BuiltinId::Print)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "__ibex_now_ms", BuiltinId::NowMs)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "parseInt", BuiltinId::ParseInt)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "parseFloat", BuiltinId::ParseFloat)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "isNaN", BuiltinId::GlobalIsNaN)?;
    def_method(vm, vm.roots.intrinsics.global_obj, "isFinite", BuiltinId::GlobalIsFinite)?;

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
