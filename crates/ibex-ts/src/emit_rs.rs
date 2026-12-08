//! Safe, `no_std`-compatible standalone Rust FFI wrapper emitter (`--emit-rs`), strict TypeScript
//! `.d.ts` caller declaration emitter (`--emit-dts`), and deterministic 64-bit content hashing.
//!
//! Incorporates all `LLP 0020.003` panel resolutions:
//! - Flat `unsafe extern "C"` (Rust edition 2024) returning `u32` (never a Rust `enum`),
//! - `Result<T, TrapError>` with `#[non_exhaustive] pub enum TrapCode` (no `Ok` variant),
//!   preserving `raw_code: u32`, and implementing `core::error::Error + Copy`,
//! - Zero `panic!` on slice lengths > `u32::MAX` (`Err(TrapError { code: TrapCode::Bounds, ... })`),
//! - Empty slices pass `core::ptr::null()` / `core::ptr::null_mut()` and `0u32`,
//! - Validated `pub struct IbxSlab<'a>(&'a [u8])` with private field — automatically `Send + Sync`.
//!
//! @ref LLP 0020.003#61-safe-rust-wrapper-stemrs-no_std-compatible — safe Rust v0.3 FFI

use std::fmt::Write as _;

use crate::emit_c::{CEmitOptions, c_fn_symbol, emit_c};
use crate::emit_js::{JsEmitOptions, emit_js};
use crate::emit_rs_types::{
    emit_dts_v09, emit_rs_brand_types, rust_brand_alias, struct_has_ranged_brand_field,
    struct_needs_rust_raw_shadow,
};
use crate::ir::Module;
use crate::trap::{
    IBX_EMITTER_VERSION, IBX_SEAM_ABI_VERSION, IbxTrapCode, exported_slab_structs,
    module_needs_init_globals, sha256_bytes,
};
use crate::types::{TaKind, Ty};

/// Compute a deterministic 64-bit cryptographic content hash (first 8 bytes LE of SHA-256)
/// over emitted C11, emitted pure Web JS, emitter version, seam ABI version, and trap table.
pub fn module_content_hash(module: &Module) -> u64 {
    module_content_hash_v2(module, "", "", &[])
}

/// Compute the full `LLP 0020.004` 64-bit content hash (first 8 bytes LE of SHA-256)
/// covering canonical source bytes, stem, export signatures, emitted C11, pure Web `<stem>.mjs`,
/// emitter version, seam ABI version, and normative trap table.
pub fn module_content_hash_v2(
    module: &Module,
    stem: &str,
    prefix: &str,
    source_bytes: &[u8],
) -> u64 {
    let c = emit_c(
        module,
        &CEmitOptions {
            emit_main: false,
            symbol_prefix: prefix.to_owned(),
            ..Default::default()
        },
    );
    let js = emit_js(
        module,
        &JsEmitOptions {
            esm_exports: true,
            emit_runner: false,
            ..Default::default()
        },
    );
    let mut payload = Vec::with_capacity(source_bytes.len() + c.len() + js.len() + 512);
    payload.extend_from_slice(b"ibx-hash-v2\0");
    payload.extend_from_slice(IBX_EMITTER_VERSION.as_bytes());
    payload.push(0);
    payload.extend_from_slice(&IBX_SEAM_ABI_VERSION.to_le_bytes());
    payload.extend_from_slice(stem.as_bytes());
    payload.push(0);
    for code in IbxTrapCode::ALL_TRAPS {
        payload.extend_from_slice(&(code as u32).to_le_bytes());
        payload.extend_from_slice(code.c_const_suffix().as_bytes());
        payload.push(0);
    }
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        payload.extend_from_slice(f.name.as_bytes());
        payload.push(0);
        for &pid in &f.params {
            let ty_s = format!("{:?}", f.locals[pid.0 as usize].ty);
            payload.extend_from_slice(ty_s.as_bytes());
            payload.push(b',');
        }
        let ret_s = format!("{:?}", f.ret_ty);
        payload.extend_from_slice(ret_s.as_bytes());
        payload.push(0);
    }
    payload.extend_from_slice(&(source_bytes.len() as u64).to_le_bytes());
    payload.extend_from_slice(source_bytes);
    payload.extend_from_slice(&(c.len() as u64).to_le_bytes());
    payload.extend_from_slice(c.as_bytes());
    payload.extend_from_slice(&(js.len() as u64).to_le_bytes());
    payload.extend_from_slice(js.as_bytes());
    let digest = sha256_bytes(&payload);
    u64::from_le_bytes([
        digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
    ])
}

/// Convert `camelCase` or `PascalCase` into idiomatic Rust `snake_case`.
pub(crate) fn to_snake_case(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 4);
    let mut prev_lower = false;
    for ch in name.chars() {
        if ch.is_ascii_uppercase() {
            if prev_lower {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
            prev_lower = false;
        } else {
            out.push(ch);
            prev_lower = ch.is_ascii_lowercase() || ch.is_ascii_digit();
        }
    }
    match out.as_str() {
        "self" => "self_".to_owned(),
        "Self" => "self_type_".to_owned(),
        "super" => "super_".to_owned(),
        "crate" => "crate_".to_owned(),
        "type" | "match" | "fn" | "let" | "const" | "loop" | "move" | "ref" | "in" | "mod"
        | "as" | "break" | "continue" | "else" | "enum" | "extern" | "false" | "for" | "if"
        | "impl" | "mut" | "pub" | "return" | "static" | "struct" | "trait" | "true" | "unsafe"
        | "use" | "where" | "while" | "async" | "await" | "dyn" | "gen" | "try" | "yield" => {
            format!("r#{out}")
        }
        _ => out,
    }
}

/// Emit a standalone, `no_std`-compatible safe Rust FFI wrapper (`.rs`) matching the flat C11 ABI.
pub fn emit_rs(module: &Module, prefix: &str, link_lib: Option<&str>) -> String {
    let hash = module_content_hash(module);
    let needs_init = module_needs_init_globals(module);
    let mut out = String::with_capacity(4096);
    out.push_str(
        "// Generated by ibex-ts (LLP 0020.003) — safe non-aborting Rust FFI wrapper (`core`-only).\n",
    );
    out.push_str("#![allow(dead_code, clippy::all)]\n\n");
    out.push_str("use core::ffi::{CStr, c_char};\n");
    out.push_str("use core::fmt;\n\n");
    let _ = writeln!(out, "pub const MODULE_CONTENT_HASH: u64 = 0x{hash:016x}u64;");
    let _ = writeln!(
        out,
        "pub const MODULE_CONTENT_HASH_LO: u32 = 0x{:08x}u32;\n",
        (hash & 0xffff_ffff) as u32
    );
    crate::emit_gen_sm::emit_rs_gen_sm_constants(module, &mut out);

    // Emit TrapCode (no Ok variant, #[non_exhaustive]) & TrapError (core::error::Error + Copy).
    out.push_str("#[non_exhaustive]\n#[derive(Copy, Clone, Debug, PartialEq, Eq)]\n#[repr(u32)]\npub enum TrapCode {\n");
    for code in IbxTrapCode::ALL_TRAPS {
        let _ = writeln!(out, "    {} = {},", code.rust_variant(), code as u32);
    }
    out.push_str("}\n\n");

    out.push_str("impl TrapCode {\n    pub const fn from_raw(raw: u32) -> Self {\n        match raw {\n");
    for code in IbxTrapCode::ALL_TRAPS {
        let _ = writeln!(
            out,
            "            {} => Self::{},",
            code as u32,
            code.rust_variant()
        );
    }
    out.push_str("            _ => Self::Other,\n        }\n    }\n}\n\n");

    out.push_str(
        r#"/// Non-aborting trap returned by a compiled Ibex TS C11 kernel.
/// `message` points to a static ASCII literal valid for the lifetime of the loaded library.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct TrapError {
    pub code: TrapCode,
    pub raw_code: u32,
    pub message: &'static str,
}

impl fmt::Display for TrapError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ibex-ts trap ({:?}, raw={}): {}", self.code, self.raw_code, self.message)
    }
}

impl core::error::Error for TrapError {}

fn make_trap(status: u32, msg_ptr: *const c_char) -> TrapError {
    let message = if msg_ptr.is_null() {
        "ibex-ts trap"
    } else {
        unsafe { CStr::from_ptr(msg_ptr) }.to_str().unwrap_or("ibex-ts trap")
    };
    TrapError {
        code: TrapCode::from_raw(status),
        raw_code: status,
        message,
    }
}

"#,
    );

    // Emit first-class #[repr(transparent)] nominal Brand / Ranged wrapper types.
    emit_rs_brand_types(module, &mut out);

    // Emit public POD structs passed or returned by value across exported functions (with a
    // private #[repr(C)] raw shadow whenever any field is `bool` or a branded newtype).
    let mut emitted_pod_structs = Vec::new();
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        let mut sids = Vec::new();
        for &pid in &f.params {
            if let Ty::Struct(sid) = f.locals[pid.0 as usize].ty {
                sids.push(sid);
            }
        }
        if let Ty::Struct(sid) = f.ret_ty {
            sids.push(sid);
        }
        for sid in sids {
            if emitted_pod_structs.contains(&sid) {
                continue;
            }
            emitted_pod_structs.push(sid);
            let s = module.types.struct_def(sid);
            let needs_shadow = struct_needs_rust_raw_shadow(module, sid);
            let has_ranged_brand = struct_has_ranged_brand_field(module, sid);
            if needs_shadow {
                out.push_str("#[repr(C)]\n#[derive(Copy, Clone, Default)]\n");
                let _ = writeln!(out, "struct IbxRaw{} {{", s.name);
                for field in &s.fields {
                    let fty = rust_ffi_ret_ty(module, field.ty);
                    let _ = writeln!(out, "    {}: {fty},", to_snake_case(&field.name));
                }
                out.push_str("}\n\n");
                if has_ranged_brand {
                    out.push_str("#[derive(Copy, Clone, Debug, PartialEq)]\n");
                } else {
                    out.push_str("#[derive(Copy, Clone, Debug, Default, PartialEq)]\n");
                }
            } else {
                out.push_str("#[repr(C)]\n#[derive(Copy, Clone, Debug, Default, PartialEq)]\n");
            }
            let _ = writeln!(out, "pub struct {} {{", s.name);
            for field in &s.fields {
                let fty = rust_brand_alias(module, field.brand)
                    .map(str::to_owned)
                    .unwrap_or_else(|| rust_safe_ret_ty(module, field.ty));
                let _ = writeln!(out, "    pub {}: {fty},", to_snake_case(&field.name));
            }
            out.push_str("}\n\n");
        }
    }

    // Flat extern "C" block returning u32 (never a Rust enum!).
    if let Some(lib) = link_lib {
        let _ = writeln!(out, "#[link(name = \"{lib}\", kind = \"static\")]");
    }
    out.push_str("unsafe extern \"C\" {\n");
    if needs_init {
        let pfx = if prefix.is_empty() { "ibx_" } else { prefix };
        let _ = writeln!(out, "    fn {pfx}init_globals(out_trap_msg: *mut *const c_char) -> u32;");
    }
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        let sym = c_fn_symbol(f, prefix);
        let _ = write!(out, "    fn {sym}(");
        let mut first = true;
        for (idx, &pid) in f.params.iter().enumerate() {
            if !first {
                out.push_str(", ");
            }
            first = false;
            let p = &f.locals[pid.0 as usize];
            let is_written = f.written_params.get(idx).copied().unwrap_or(false);
            match p.ty {
                Ty::Bool => {
                    let _ = write!(out, "p_{idx}: u8");
                }
                Ty::I32 => {
                    let _ = write!(out, "p_{idx}: i32");
                }
                Ty::U32 => {
                    let _ = write!(out, "p_{idx}: u32");
                }
                Ty::I53 | Ty::I64 => {
                    let _ = write!(out, "p_{idx}: i64");
                }
                Ty::U64 => {
                    let _ = write!(out, "p_{idx}: u64");
                }
                Ty::F64 => {
                    let _ = write!(out, "p_{idx}: f64");
                }
                Ty::TypedArray(k) => {
                    let elem = k.rust_elem();
                    let ptr = if is_written {
                        format!("*mut {elem}")
                    } else {
                        format!("*const {elem}")
                    };
                    let _ = write!(out, "p_{idx}_ptr: {ptr}, p_{idx}_len: u32");
                }
                Ty::BytesView | Ty::StrSlice | Ty::SlabView(_) => {
                    let _ = write!(out, "p_{idx}_ptr: *const u8, p_{idx}_len: u32");
                }
                Ty::Struct(_) => {
                    let _ = write!(out, "p_{idx}: {}", rust_ffi_ret_ty(module, p.ty));
                }
                _ => {
                    let _ = write!(out, "p_{idx}: i32");
                }
            }
        }
        if !matches!(f.ret_ty, Ty::Void | Ty::Error) {
            if !first {
                out.push_str(", ");
            }
            first = false;
            let _ = write!(out, "out_result: *mut {}", rust_ffi_ret_ty(module, f.ret_ty));
        }
        if !first {
            out.push_str(", ");
        }
        out.push_str("out_trap_msg: *mut *const c_char) -> u32;\n");
    }
    out.push_str("}\n\n");

    let needs_slab = module
        .functions
        .iter()
        .filter(|f| f.exported)
        .any(|f| {
            f.params
                .iter()
                .any(|&p| matches!(f.locals[p.0 as usize].ty, Ty::SlabView(_)))
        });
    if needs_slab {
        let exp_slabs = exported_slab_structs(module);
        for s in &module.types.structs {
            if exp_slabs.contains(&s.id)
                && let Some(stride) = s.slab_stride
            {
                let raw_snake = to_snake_case(&s.name);
                let const_name = raw_snake.trim_start_matches("r#").to_ascii_uppercase();
                let _ = writeln!(out, "pub const {const_name}_SLAB_STRIDE: u32 = {stride};");
            }
        }
        out.push_str(
            r#"
/// Validated, borrow-checked IBSL v1 slab view (`Send + Sync` automatically via `&'a [u8]`).
#[derive(Copy, Clone, Debug)]
pub struct IbxSlab<'a>(&'a [u8]);

impl<'a> IbxSlab<'a> {
    pub fn as_bytes(&self) -> &'a [u8] {
        self.0
    }
}

/// Validate an 8-byte-aligned IBSL v1 TypedSlab in O(1) (matches C11 `ibx_slab_open`).
pub fn open_ibsl_view(bytes: &[u8], expected_stride: u32) -> Result<IbxSlab<'_>, TrapError> {
    let err = |message: &'static str| TrapError {
        code: TrapCode::Slab,
        raw_code: TrapCode::Slab as u32,
        message,
    };
    if bytes.len() > u32::MAX as usize {
        return Err(err("slab exceeds u32::MAX bytes"));
    }
    if bytes.len() < 64 || &bytes[0..4] != b"IBSL" {
        return Err(err("invalid IBSL magic or length"));
    }
    let ver = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
    let len = u32::from_le_bytes([bytes[24], bytes[25], bytes[26], bytes[27]]);
    let stride = u32::from_le_bytes([bytes[28], bytes[29], bytes[30], bytes[31]]);
    let flags = u32::from_le_bytes([bytes[32], bytes[33], bytes[34], bytes[35]]);
    let dir_off = u32::from_le_bytes([bytes[36], bytes[37], bytes[38], bytes[39]]) as u64;
    let rows_off = u32::from_le_bytes([bytes[40], bytes[41], bytes[42], bytes[43]]) as u64;
    let pool_off = u32::from_le_bytes([bytes[44], bytes[45], bytes[46], bytes[47]]) as u64;
    let pool_len = u32::from_le_bytes([bytes[48], bytes[49], bytes[50], bytes[51]]) as u64;
    let total_bytes = u64::from_le_bytes([
        bytes[56], bytes[57], bytes[58], bytes[59], bytes[60], bytes[61], bytes[62], bytes[63],
    ]);
    if ver != 1 {
        return Err(err("bad slab version"));
    }
    if (flags & 2) != 0 && (flags & 1) == 0 {
        return Err(err("slab uses UTF-16 string offsets without ASCII_ONLY"));
    }
    if stride != expected_stride || (stride & 7) != 0 {
        return Err(err("slab stride mismatch"));
    }
    if (dir_off & 7) != 0 || (rows_off & 7) != 0 || (pool_off & 7) != 0 {
        return Err(err("slab alignment"));
    }
    if (bytes.len() as u64) < total_bytes {
        return Err(err("slab truncated"));
    }
    let dir_end = dir_off + (len as u64) * 24;
    let rows_end = rows_off + (len as u64) * (stride as u64);
    let pool_end = pool_off + pool_len;
    if dir_off < 64 || dir_end > rows_off || rows_end > pool_off || pool_end > bytes.len() as u64 {
        return Err(err("slab bounds"));
    }
    Ok(IbxSlab(bytes))
}

"#,
        );
    }

    // Emit safe Rust `pub fn` wrappers returning `Result<T, TrapError>` (zero panic!).
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        let sym = c_fn_symbol(f, prefix);
        let rs_name = to_snake_case(&f.name);
        let has_ret = !matches!(f.ret_ty, Ty::Void | Ty::Error);
        for &pid in &f.params {
            let p = &f.locals[pid.0 as usize];
            if p.brand.is_none()
                && let Some((lo, hi)) = p.range
            {
                let _ = writeln!(out, "/// Parameter `{}`: `Ranged<{lo}, {hi}>` (enforced at FFI entry).", p.name);
            }
        }
        if f.ret_brand.is_none()
            && let Some((lo, hi)) = f.ret_range
        {
            let _ = writeln!(out, "/// Returns `Ranged<{lo}, {hi}>` (statically verified by Tier 1).");
        }
        let _ = write!(out, "pub fn {rs_name}(");
        for (idx, &pid) in f.params.iter().enumerate() {
            if idx > 0 {
                out.push_str(", ");
            }
            let p = &f.locals[pid.0 as usize];
            let pname = to_snake_case(&p.name);
            let is_written = f.written_params.get(idx).copied().unwrap_or(false);
            let pty = rust_brand_alias(module, p.brand)
                .map(str::to_owned)
                .unwrap_or_else(|| rust_safe_param_ty(module, p.ty, is_written));
            let _ = write!(out, "{pname}: {pty}");
        }
        let safe_ret = rust_brand_alias(module, f.ret_brand)
            .map(str::to_owned)
            .unwrap_or_else(|| rust_safe_ret_ty(module, f.ret_ty));
        let _ = writeln!(out, ") -> Result<{safe_ret}, TrapError> {{");

        let mut call_args = Vec::with_capacity(f.params.len() * 2 + 2);
        for (idx, &pid) in f.params.iter().enumerate() {
            let p = &f.locals[pid.0 as usize];
            let pname = to_snake_case(&p.name);
            let is_written = f.written_params.get(idx).copied().unwrap_or(false);
            match p.ty {
                Ty::Bool => call_args.push(format!("u8::from({pname})")),
                Ty::I32 | Ty::U32 | Ty::I53 | Ty::I64 | Ty::U64 | Ty::F64 => {
                    if p.brand.is_some() {
                        call_args.push(format!("{pname}.0"));
                    } else {
                        call_args.push(pname);
                    }
                }
                Ty::TypedArray(_) => {
                    let _ = writeln!(
                        out,
                        "    let Ok(__ibx_len_{idx}) = u32::try_from({pname}.len()) else {{ return Err(TrapError {{ code: TrapCode::Bounds, raw_code: TrapCode::Bounds as u32, message: \"slice exceeds u32::MAX\" }}); }};"
                    );
                    if is_written {
                        let _ = writeln!(
                            out,
                            "    let __ibx_ptr_{idx} = if __ibx_len_{idx} == 0 {{ core::ptr::null_mut() }} else {{ {pname}.as_mut_ptr() }};"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "    let __ibx_ptr_{idx} = if __ibx_len_{idx} == 0 {{ core::ptr::null() }} else {{ {pname}.as_ptr() }};"
                        );
                    }
                    call_args.push(format!("__ibx_ptr_{idx}"));
                    call_args.push(format!("__ibx_len_{idx}"));
                }
                Ty::BytesView | Ty::StrSlice => {
                    let _ = writeln!(out, "    let __ibx_bytes_{idx}: &[u8] = {pname}.as_ref();");
                    let _ = writeln!(
                        out,
                        "    let Ok(__ibx_len_{idx}) = u32::try_from(__ibx_bytes_{idx}.len()) else {{ return Err(TrapError {{ code: TrapCode::Bounds, raw_code: TrapCode::Bounds as u32, message: \"slice exceeds u32::MAX\" }}); }};"
                    );
                    let _ = writeln!(
                        out,
                        "    let __ibx_ptr_{idx} = if __ibx_len_{idx} == 0 {{ core::ptr::null() }} else {{ __ibx_bytes_{idx}.as_ptr() }};"
                    );
                    call_args.push(format!("__ibx_ptr_{idx}"));
                    call_args.push(format!("__ibx_len_{idx}"));
                }
                Ty::SlabView(_) => {
                    let _ = writeln!(out, "    let __ibx_bytes_{idx}: &[u8] = {pname}.as_ref();");
                    let _ = writeln!(
                        out,
                        "    let Ok(__ibx_len_{idx}) = u32::try_from(__ibx_bytes_{idx}.len()) else {{ return Err(TrapError {{ code: TrapCode::Slab, raw_code: TrapCode::Slab as u32, message: \"slab exceeds u32::MAX\" }}); }};"
                    );
                    let _ = writeln!(
                        out,
                        "    let __ibx_ptr_{idx} = if __ibx_len_{idx} == 0 {{ core::ptr::null() }} else {{ __ibx_bytes_{idx}.as_ptr() }};"
                    );
                    call_args.push(format!("__ibx_ptr_{idx}"));
                    call_args.push(format!("__ibx_len_{idx}"));
                }
                Ty::Struct(sid) => {
                    let s = module.types.struct_def(sid);
                    if struct_needs_rust_raw_shadow(module, sid) {
                        let _ = writeln!(out, "    let __ibx_raw_{idx} = IbxRaw{} {{", s.name);
                        for field in &s.fields {
                            let fname = to_snake_case(&field.name);
                            if field.ty == Ty::Bool {
                                let _ = writeln!(out, "        {fname}: u8::from({pname}.{fname}),");
                            } else if field.brand.is_some() {
                                let _ = writeln!(out, "        {fname}: {pname}.{fname}.0,");
                            } else {
                                let _ = writeln!(out, "        {fname}: {pname}.{fname},");
                            }
                        }
                        out.push_str("    };\n");
                        call_args.push(format!("__ibx_raw_{idx}"));
                    } else {
                        call_args.push(pname);
                    }
                }
                _ => call_args.push(pname),
            }
        }
        if has_ret {
            let rty = rust_ffi_ret_ty(module, f.ret_ty);
            if matches!(f.ret_ty, Ty::Struct(_)) {
                let _ = writeln!(out, "    let mut __ibx_out_res: {rty} = {rty}::default();");
            } else {
                let zero = if f.ret_ty == Ty::F64 { "0.0" } else { "0" };
                let _ = writeln!(out, "    let mut __ibx_out_res: {rty} = {zero};");
            }
            call_args.push("&mut __ibx_out_res".to_owned());
        }
        out.push_str("    let mut __ibx_trap_msg: *const c_char = core::ptr::null();\n");
        call_args.push("&mut __ibx_trap_msg".to_owned());
        let _ = writeln!(
            out,
            "    let __ibx_st = unsafe {{ {sym}({}) }};",
            call_args.join(", ")
        );
        out.push_str("    if __ibx_st != 0 {\n        return Err(make_trap(__ibx_st, __ibx_trap_msg));\n    }\n");
        match f.ret_ty {
            Ty::Void | Ty::Error => out.push_str("    Ok(())\n"),
            Ty::Bool => out.push_str("    Ok(__ibx_out_res != 0)\n"),
            Ty::Struct(sid) if struct_needs_rust_raw_shadow(module, sid) => {
                let s = module.types.struct_def(sid);
                let _ = writeln!(out, "    Ok({} {{", s.name);
                for field in &s.fields {
                    let fname = to_snake_case(&field.name);
                    if field.ty == Ty::Bool {
                        let _ = writeln!(out, "        {fname}: __ibx_out_res.{fname} != 0,");
                    } else if let Some(alias) = rust_brand_alias(module, field.brand) {
                        let _ = writeln!(out, "        {fname}: {alias}(__ibx_out_res.{fname}),");
                    } else {
                        let _ = writeln!(out, "        {fname}: __ibx_out_res.{fname},");
                    }
                }
                out.push_str("    })\n");
            }
            _ => {
                if let Some(alias) = rust_brand_alias(module, f.ret_brand) {
                    let _ = writeln!(out, "    Ok({alias}(__ibx_out_res))");
                } else {
                    out.push_str("    Ok(__ibx_out_res)\n");
                }
            }
        }
        out.push_str("}\n\n");
        emit_rs_max_out_helpers(f, &mut out);
    }
    crate::emit_view_bundle::emit_rs_bundle_structs_and_wrappers(
        module,
        rust_safe_param_ty,
        rust_safe_ret_ty,
        rust_brand_alias,
        &mut out,
    );
    if needs_slab {
        out.push_str("impl AsRef<[u8]> for IbxSlab<'_> {\n    fn as_ref(&self) -> &[u8] {\n        self.0\n    }\n}\n");
    }
    out
}

fn emit_rs_max_out_helpers(f: &crate::ir::Function, out: &mut String) {
    use crate::ir::MaxOutTerm;
    let base = to_snake_case(&f.name);
    for spec in &f.max_out_specs {
        let helper = if f.max_out_specs.len() == 1 {
            format!("{base}_max_out")
        } else {
            format!("{base}_{}_max_out", to_snake_case(&spec.out_param_name))
        };
        let mut params = Vec::with_capacity(spec.terms.len());
        let mut parts = vec![format!("{}u64", spec.constant)];
        for term in &spec.terms {
            match term {
                MaxOutTerm::ParamLen { param_name, coeff, .. } => {
                    let arg = format!("{}_len", to_snake_case(param_name));
                    params.push(format!("{arg}: usize"));
                    if *coeff == 1 {
                        parts.push(format!("({arg} as u64)"));
                    } else {
                        parts.push(format!("{coeff}u64 * ({arg} as u64)"));
                    }
                }
                MaxOutTerm::ParamScalar { param_name, param_ty, coeff, .. } => {
                    let arg = to_snake_case(param_name);
                    let rty = match param_ty {
                        Ty::U32 => "u32",
                        Ty::I53 => "i64",
                        _ => "i32",
                    };
                    params.push(format!("{arg}: {rty}"));
                    let val = if *param_ty == Ty::U32 {
                        format!("({arg} as u64)")
                    } else {
                        format!("(if {arg} > 0 {{ {arg} as u64 }} else {{ 0u64 }})")
                    };
                    if *coeff == 1 {
                        parts.push(val);
                    } else {
                        parts.push(format!("{coeff}u64 * {val}"));
                    }
                }
            }
        }
        let _ = writeln!(
            out,
            "pub const fn {helper}({}) -> u64 {{\n    {}\n}}\n",
            params.join(", "),
            parts.join(" + ")
        );
    }
}

/// Emit standalone strict TypeScript `.d.ts` declarations for JS/TS callers importing the generated `.mjs`.
pub fn emit_dts(module: &Module) -> String {
    emit_dts_v09(module)
}

fn rust_ffi_ret_ty(module: &Module, ty: Ty) -> String {
    match ty {
        Ty::Void | Ty::Error => "()".into(),
        Ty::Bool => "u8".into(),
        Ty::I32 => "i32".into(),
        Ty::U32 => "u32".into(),
        Ty::I53 | Ty::I64 => "i64".into(),
        Ty::U64 => "u64".into(),
        Ty::F64 => "f64".into(),
        Ty::Struct(sid) => {
            let s = module.types.struct_def(sid);
            if struct_needs_rust_raw_shadow(module, sid) {
                format!("IbxRaw{}", s.name)
            } else {
                s.name.clone()
            }
        }
        _ => "()".into(),
    }
}

fn rust_safe_param_ty(module: &Module, ty: Ty, is_written: bool) -> String {
    match ty {
        Ty::Bool => "bool".into(),
        Ty::I32 => "i32".into(),
        Ty::U32 => "u32".into(),
        Ty::I53 | Ty::I64 => "i64".into(),
        Ty::U64 => "u64".into(),
        Ty::F64 => "f64".into(),
        Ty::Struct(sid) => module.types.struct_def(sid).name.clone(),
        Ty::TypedArray(k) => {
            let elem = k.rust_elem();
            if is_written {
                format!("&mut [{elem}]")
            } else {
                format!("&[{elem}]")
            }
        }
        Ty::BytesView | Ty::StrSlice | Ty::SlabView(_) => "impl AsRef<[u8]>".into(),
        _ => "()".into(),
    }
}

fn rust_safe_ret_ty(module: &Module, ty: Ty) -> String {
    match ty {
        Ty::Void | Ty::Error => "()".into(),
        Ty::Bool => "bool".into(),
        Ty::I32 => "i32".into(),
        Ty::U32 => "u32".into(),
        Ty::I53 | Ty::I64 => "i64".into(),
        Ty::U64 => "u64".into(),
        Ty::F64 => "f64".into(),
        Ty::Struct(sid) => module.types.struct_def(sid).name.clone(),
        _ => "()".into(),
    }
}

pub(crate) fn ta_align(k: TaKind) -> u32 {
    k.elem_size()
}
