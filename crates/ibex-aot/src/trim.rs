//! Sound static `.ibc` subsystem reachability analysis for link-time dead-stripping (`--aot-size`).
//!
//! Scans the `.ibc` string pool, function flags, and opcodes to determine which optional ES2024
//! subsystems (`JSON`, `Date`, `RegExp`, `TypedArray`/`DataView`, `Collections`, `Promise`,
//! `URI/structuredClone`) the module can reach. Whenever dynamic reflection (`globalThis`, `eval`,
//! `Function`, `Reflect`, `Proxy`, `structuredClone`) is present, conservatively enables **all**
//! subsystems so ES2024 semantics are never violated.

use ibex_bc::format::ModuleView;
use ibex_bc::{DecodedOp, FUNC_FLAG_ASYNC, decode_all};

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub struct RequiredSubsystems {
    pub json: bool,
    pub date: bool,
    pub regexp: bool,
    pub typed_array: bool,
    pub collections: bool,
    pub promise: bool,
    pub uri_clone: bool,
}

impl RequiredSubsystems {
    pub const fn all() -> Self {
        Self {
            json: true,
            date: true,
            regexp: true,
            typed_array: true,
            collections: true,
            promise: true,
            uri_clone: true,
        }
    }

    pub const fn none() -> Self {
        Self {
            json: false,
            date: false,
            regexp: false,
            typed_array: false,
            collections: false,
            promise: false,
            uri_clone: false,
        }
    }
}

const DYNAMIC_ESCAPE_STRINGS: &[&str] = &[
    "globalThis",
    "eval",
    "Function",
    "Reflect",
    "Proxy",
    "structuredClone",
];

const REGEXP_TRIGGER_STRINGS: &[&str] = &[
    "RegExp",
    "match",
    "matchAll",
    "search",
    "replace",
    "replaceAll",
    "split",
];

const TYPED_ARRAY_TRIGGER_STRINGS: &[&str] = &[
    "ArrayBuffer",
    "SharedArrayBuffer",
    "DataView",
    "TypedArray",
    "Int8Array",
    "Uint8Array",
    "Uint8ClampedArray",
    "Int16Array",
    "Uint16Array",
    "Int32Array",
    "Uint32Array",
    "Float16Array",
    "Float32Array",
    "Float64Array",
    "BigInt64Array",
    "BigUint64Array",
];

const COLLECTIONS_TRIGGER_STRINGS: &[&str] = &[
    "Map",
    "Set",
    "WeakMap",
    "WeakSet",
    "WeakRef",
    "FinalizationRegistry",
];

const PROMISE_TRIGGER_STRINGS: &[&str] = &["Promise", "queueMicrotask"];

const URI_CLONE_TRIGGER_STRINGS: &[&str] = &[
    "encodeURI",
    "decodeURI",
    "encodeURIComponent",
    "decodeURIComponent",
    "structuredClone",
];

/// Conservatively compute which optional ES2024 subsystems an `.ibc` module can reach.
pub fn analyze_required_subsystems(view: &ModuleView<'_>) -> RequiredSubsystems {
    let mut req = RequiredSubsystems::none();

    for sid in 0..view.header.num_strings {
        let Some(entry) = view.string_entry(sid) else {
            continue;
        };
        if entry.is_two_byte {
            continue;
        }
        let Ok(s) = core::str::from_utf8(entry.raw) else {
            continue;
        };
        if DYNAMIC_ESCAPE_STRINGS.contains(&s) {
            return RequiredSubsystems::all();
        }
        if s == "JSON" {
            req.json = true;
        }
        if s == "Date" {
            req.date = true;
        }
        if REGEXP_TRIGGER_STRINGS.contains(&s) {
            req.regexp = true;
        }
        if TYPED_ARRAY_TRIGGER_STRINGS.contains(&s) {
            req.typed_array = true;
        }
        if COLLECTIONS_TRIGGER_STRINGS.contains(&s) {
            req.collections = true;
        }
        if PROMISE_TRIGGER_STRINGS.contains(&s) {
            req.promise = true;
        }
        if URI_CLONE_TRIGGER_STRINGS.contains(&s) {
            req.uri_clone = true;
        }
    }

    // Scan function flags & decoded opcodes for async functions and compiler-emitted builtins.
    for fid in 0..view.header.num_functions {
        let Some(meta) = view.function_meta(fid) else {
            return RequiredSubsystems::all();
        };
        if (meta.flags & FUNC_FLAG_ASYNC) != 0 {
            req.promise = true;
        }
        let Some(code) = view.function_code(&meta) else {
            return RequiredSubsystems::all();
        };
        let Ok(insts) = decode_all(code) else {
            return RequiredSubsystems::all();
        };
        let mut has_global_or_this = false;
        let mut has_dynamic_lookup = false;
        for inst in insts {
            match inst.op {
                DecodedOp::LoadGlobal(_) | DecodedOp::LoadThis(_) => {
                    has_global_or_this = true;
                }
                DecodedOp::GetByVal { .. } => {
                    has_dynamic_lookup = true;
                }
                DecodedOp::GetById { atom, .. } => {
                    if view
                        .string_entry(u32::from(atom))
                        .is_some_and(|e| !e.is_two_byte && e.raw == b"constructor")
                    {
                        return RequiredSubsystems::all();
                    }
                }
                DecodedOp::CallBuiltin { bid, .. } => match bid {
                    170 | 410 => req.regexp = true,          // RegExpCtor, RegExpLitTest
                    110 => req.json = true,                  // JsonParse
                    315 => req.date = true,                  // DateCtor
                    400..=403 => req.collections = true,     // PrivateBrand* (WeakMap fallback)
                    406 => req.typed_array = true,           // InternalBytesFromHex
                    572 | 573 => req.promise = true,         // AwaitPromiseThen, AsyncFromSyncFulfill
                    _ => {}
                },
                _ => {}
            }
        }
        if has_global_or_this && has_dynamic_lookup {
            return RequiredSubsystems::all();
        }
    }

    req
}

#[cfg(test)]
mod tests {
    use super::*;
    use ibex_bc::{Emitter, FuncBuild, ModuleBuilder, Opcode, verify_module_header};

    fn single_fn_module(strings: &[&str], flags: u16) -> Vec<u8> {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("main");
        for s in strings {
            let _ = mb.intern_string(s);
        }
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 42);
        e.emit_u8(Opcode::Ret, 0);
        mb.add_function(FuncBuild {
            name_str: name,
            num_params: 0,
            num_regs: 1,
            num_upvalues: 0,
            num_ics: 0,
            flags,
            code: e.finish(),
            handlers: vec![],
        });
        mb.finish()
    }

    #[test]
    fn minimal_arithmetic_module_needs_no_optional_subsystems() {
        let bytes = single_fn_module(&["console", "log"], 0);
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(analyze_required_subsystems(&view), RequiredSubsystems::none());
    }

    #[test]
    fn json_and_global_this_trigger_expected_subsystems() {
        let bytes = single_fn_module(&["JSON"], 0);
        let view = verify_module_header(&bytes).unwrap();
        let req = analyze_required_subsystems(&view);
        assert!(
            req.json
                && !req.date
                && !req.regexp
                && !req.typed_array
                && !req.collections
                && !req.promise
                && !req.uri_clone
        );

        let bytes2 = single_fn_module(&["globalThis"], 0);
        let view2 = verify_module_header(&bytes2).unwrap();
        assert_eq!(analyze_required_subsystems(&view2), RequiredSubsystems::all());
    }

    #[test]
    fn wave3_subsystems_trigger_independently() {
        let b_map = single_fn_module(&["Map"], 0);
        let r_map = analyze_required_subsystems(&verify_module_header(&b_map).unwrap());
        assert!(r_map.collections && !r_map.promise && !r_map.uri_clone && !r_map.json);

        let b_async = single_fn_module(&[], FUNC_FLAG_ASYNC);
        let r_async = analyze_required_subsystems(&verify_module_header(&b_async).unwrap());
        assert!(r_async.promise && !r_async.collections && !r_async.uri_clone);

        let b_uri = single_fn_module(&["encodeURIComponent"], 0);
        let r_uri = analyze_required_subsystems(&verify_module_header(&b_uri).unwrap());
        assert!(r_uri.uri_clone && !r_uri.promise && !r_uri.collections);
    }
}
