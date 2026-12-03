//! Static-bundle bootstrap, idempotent lazy `import()` helpers, and canonical module URL helpers.
//!
//! Keeps all statically resolvable lazy `import("./spec")` chunks in the same `.ibc` bundle as
//! unevaluated init functions sharing the exact same cell-backed live-export slots as static deps,
//! preserving lazy per-function verification until first `import()` invocation.
//!
//! @ref LLP 0005.005#1-static-bundle-lazy-import-acyclic-top-level-await-and-importmeta — static-bundle lazy import & acyclic TLA bootstrap

use std::path::Path;

use ibex_bc::{FuncBuild, ModuleBuilder, Opcode};

use crate::{CompileError, Result, debug_info::LineIndex, ir::Ir, pool::Pools};

/// Convert a filesystem path (canonicalized when available) into a canonical `file://` URL
/// matching Node.js's `import.meta.url` format.
pub(crate) fn path_to_file_url(path: &Path) -> String {
    let raw = path.to_string_lossy();
    if raw.starts_with("file://") {
        return raw.into_owned();
    }
    let mut out = String::from("file://");
    if !raw.starts_with('/') {
        out.push('/');
    }
    for byte in raw.bytes() {
        match byte {
            b' ' => out.push_str("%20"),
            b'#' => out.push_str("%23"),
            b'?' => out.push_str("%3F"),
            b'%' => out.push_str("%25"),
            b => out.push(b as char),
        }
    }
    out
}

/// Convert an in-memory `CompileOptions::filename` into a canonical `import.meta.url` specifier.
pub(crate) fn filename_to_url(filename: &str) -> String {
    if filename.starts_with("file://") {
        return filename.to_string();
    }
    path_to_file_url(Path::new(filename))
}

/// Helper function IDs emitted right after fn#0 (and optional fn#1 `ArgsPrepare`).
#[derive(Copy, Clone, Debug)]
pub(crate) struct BundleHelperIds {
    pub run_dep: u16,
    pub import_lazy: u16,
    pub resolve_ns: u16,
}

fn atom_u16(module: &mut ModuleBuilder, name: &str) -> Result<u16> {
    let id = module.intern_string(name);
    u16::try_from(id).map_err(|_| CompileError::new("more than 65536 identifier/property atoms"))
}

fn emit_get_global(
    ir: &mut Ir,
    module: &mut ModuleBuilder,
    num_ics: &mut u16,
    dst: u8,
    name: &str,
) -> Result<()> {
    let atom = atom_u16(module, name)?;
    let ic = *num_ics as u8;
    *num_ics += 1;
    let [a, b] = atom.to_le_bytes();
    ir.emit(Opcode::GetGlobalById, &[dst, a, b, ic]);
    Ok(())
}

fn emit_get_id(
    ir: &mut Ir,
    module: &mut ModuleBuilder,
    num_ics: &mut u16,
    dst: u8,
    obj: u8,
    name: &str,
) -> Result<()> {
    let atom = atom_u16(module, name)?;
    let ic = *num_ics as u8;
    *num_ics += 1;
    let [a, b] = atom.to_le_bytes();
    ir.emit(Opcode::GetById, &[dst, obj, a, b, ic]);
    Ok(())
}

fn emit_int(ir: &mut Ir, module: &mut ModuleBuilder, pools: &mut Pools, dst: u8, n: usize) -> Result<()> {
    if n == 0 {
        ir.emit(Opcode::LoadZero, &[dst]);
    } else if n <= i8::MAX as usize {
        ir.emit(Opcode::LoadI8, &[dst, n as u8]);
    } else {
        let cid = pools.constant(module, n as f64)?;
        let [lo, hi] = cid.to_le_bytes();
        ir.emit(Opcode::LoadConstF64, &[dst, lo, hi]);
    }
    Ok(())
}

/// Emit `fn#0` (`<ibex-module-graph>`):
/// - Allocates `mods_arr = [ns_0, ..., ns_{M-1}, run_dep, import_lazy]` with null-prototype namespaces.
/// - Populates `init_fns = [closure(fn_bases[0]), ...]` WITHOUT invoking them (preserving lazy verification).
/// - Invokes `run_dep(entry_idx)` and returns its result (undefined for sync entry, Promise for async TLA entry).
pub(crate) fn build_bundle_entry(
    module: &mut ModuleBuilder,
    pools: &mut Pools,
    fn_bases: &[u16],
    entry_idx: usize,
    args_prep_fn_id: Option<u16>,
    helpers: BundleHelperIds,
) -> Result<FuncBuild> {
    let mut ir = Ir::default();
    let mut num_ics = 0u16;
    let m = fn_bases.len();

    let mods_arr = 0u8;
    let init_fns = 1u8;
    let states = 2u8;
    let dep_promises = 3u8;
    let import_promises = 4u8;
    let args_state = 5u8;
    let obj_ctor = 6u8;
    let create_fn = 7u8;
    let null_reg = 8u8;
    let tmp = 9u8;
    let run_dep = 10u8;
    let import_lazy = 11u8;
    let call_base = 12u8; // 12, 13, 14 for Object.create(null)

    let [mlo, mhi] = ((m + 2) as u16).to_le_bytes();
    ir.emit(Opcode::NewArray, &[mods_arr, mlo, mhi]);
    let [nlo, nhi] = (m as u16).to_le_bytes();
    ir.emit(Opcode::NewArray, &[init_fns, nlo, nhi]);
    ir.emit(Opcode::NewArray, &[states, nlo, nhi]);
    ir.emit(Opcode::NewArray, &[dep_promises, nlo, nhi]);
    ir.emit(Opcode::NewArray, &[import_promises, nlo, nhi]);

    emit_get_global(&mut ir, module, &mut num_ics, obj_ctor, "Object")?;
    emit_get_id(&mut ir, module, &mut num_ics, create_fn, obj_ctor, "create")?;
    ir.emit(Opcode::LoadNull, &[null_reg]);

    for &base in fn_bases {
        // mods_arr[i] = Object.create(null)
        ir.emit(Opcode::Mov, &[call_base, create_fn]);
        ir.emit(Opcode::Mov, &[call_base + 1, obj_ctor]);
        ir.emit(Opcode::Mov, &[call_base + 2, null_reg]);
        ir.emit(Opcode::Call, &[tmp, call_base, 1]);
        ir.emit(Opcode::ArrayPush, &[mods_arr, tmp]);

        // init_fns[i] = closure(base) (not invoked -> not verified until needed!)
        let [a, b] = base.to_le_bytes();
        ir.emit(Opcode::NewClosure, &[tmp, a, b, 0]);
        ir.emit(Opcode::ArrayPush, &[init_fns, tmp]);

        // states[i] = 0
        ir.emit(Opcode::LoadZero, &[tmp]);
        ir.emit(Opcode::ArrayPush, &[states, tmp]);

        // dep_promises[i] = undefined; import_promises[i] = undefined
        ir.emit(Opcode::LoadUndef, &[tmp]);
        ir.emit(Opcode::ArrayPush, &[dep_promises, tmp]);
        ir.emit(Opcode::ArrayPush, &[import_promises, tmp]);
    }

    if let Some(prep_id) = args_prep_fn_id {
        let [lo, hi] = 3u16.to_le_bytes();
        ir.emit(Opcode::NewArray, &[args_state, lo, hi]);
        ir.emit(Opcode::LoadUndef, &[tmp]);
        ir.emit(Opcode::ArrayPush, &[args_state, tmp]);
        ir.emit(Opcode::ArrayPush, &[args_state, tmp]);
        let [pa, pb] = prep_id.to_le_bytes();
        ir.emit(Opcode::NewClosure, &[tmp, pa, pb, 0]);
        ir.emit(Opcode::ArrayPush, &[args_state, tmp]);
    } else {
        ir.emit(Opcode::LoadUndef, &[args_state]);
    }

    // run_dep = closure(helpers.run_dep, [mods_arr, init_fns, states, dep_promises, args_state])
    let [ra, rb] = helpers.run_dep.to_le_bytes();
    ir.emit(Opcode::NewClosure, &[run_dep, ra, rb, 5]);
    ir.emit(Opcode::SetClosureUpval, &[run_dep, 0, mods_arr]);
    ir.emit(Opcode::SetClosureUpval, &[run_dep, 1, init_fns]);
    ir.emit(Opcode::SetClosureUpval, &[run_dep, 2, states]);
    ir.emit(Opcode::SetClosureUpval, &[run_dep, 3, dep_promises]);
    ir.emit(Opcode::SetClosureUpval, &[run_dep, 4, args_state]);
    ir.emit(Opcode::ArrayPush, &[mods_arr, run_dep]);

    // import_lazy = closure(helpers.import_lazy, [mods_arr, run_dep, import_promises])
    let [ia, ib] = helpers.import_lazy.to_le_bytes();
    ir.emit(Opcode::NewClosure, &[import_lazy, ia, ib, 3]);
    ir.emit(Opcode::SetClosureUpval, &[import_lazy, 0, mods_arr]);
    ir.emit(Opcode::SetClosureUpval, &[import_lazy, 1, run_dep]);
    ir.emit(Opcode::SetClosureUpval, &[import_lazy, 2, import_promises]);
    ir.emit(Opcode::ArrayPush, &[mods_arr, import_lazy]);

    // Evaluate entry module via run_dep(entry_idx) and return its result (undefined or TLA Promise).
    emit_int(&mut ir, module, pools, tmp, entry_idx)?;
    ir.emit(Opcode::Call1, &[null_reg, run_dep, tmp]);
    ir.emit(Opcode::Ret, &[null_reg]);

    let mut max_regs = 15u16;
    let empty = LineIndex::new("");
    let (code, handlers, _) = ir.finish(0, 0, &mut max_regs, &empty)?;
    Ok(FuncBuild {
        name_str: module.intern_string("<ibex-module-graph>"),
        num_regs: max_regs.max(1),
        num_params: 0,
        num_ics,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers,
    })
}

/// Emit `<mod_run_dep>(id)`: idempotently evaluates module `id` once and returns its cached result
/// (`undefined` for sync modules, evaluation `Promise` for async TLA modules).
pub(crate) fn build_run_dep_fn(
    module: &mut ModuleBuilder,
    has_args_state: bool,
) -> Result<FuncBuild> {
    let mut ir = Ir::default();
    let id = 0u8;
    let mods_arr = 1u8;
    let init_fns = 2u8;
    let states = 3u8;
    let dep_promises = 4u8;
    let args_state = 5u8;
    let st = 6u8;
    let zero = 7u8;
    let one = 8u8;
    let init_fn = 9u8;
    let res = 10u8;

    ir.emit(Opcode::GetUpval, &[mods_arr, 0]);
    ir.emit(Opcode::GetUpval, &[init_fns, 1]);
    ir.emit(Opcode::GetUpval, &[states, 2]);
    ir.emit(Opcode::GetUpval, &[dep_promises, 3]);
    ir.emit(Opcode::GetUpval, &[args_state, 4]);

    let do_eval = ir.label();
    ir.emit(Opcode::GetByVal, &[st, states, id]);
    ir.emit(Opcode::LoadZero, &[zero]);
    ir.branch(Opcode::JStrictEq, &[st, zero], do_eval);
    ir.emit(Opcode::GetByVal, &[res, dep_promises, id]);
    ir.emit(Opcode::Ret, &[res]);

    ir.bind(do_eval);
    ir.emit(Opcode::LoadI8, &[one, 1]);
    ir.emit(Opcode::PutByVal, &[states, id, one]);
    ir.emit(Opcode::GetByVal, &[init_fn, init_fns, id]);
    if has_args_state {
        ir.emit(Opcode::Call2, &[res, init_fn, mods_arr, args_state]);
    } else {
        ir.emit(Opcode::Call1, &[res, init_fn, mods_arr]);
    }
    ir.emit(Opcode::PutByVal, &[dep_promises, id, res]);
    ir.emit(Opcode::Ret, &[res]);

    let mut max_regs = 11u16;
    let empty = LineIndex::new("");
    let (code, handlers, _) = ir.finish(1, 1, &mut max_regs, &empty)?;
    Ok(FuncBuild {
        name_str: module.intern_string("<mod_run_dep>"),
        num_regs: max_regs.max(1),
        num_params: 1,
        num_ics: 0,
        num_upvalues: 5,
        flags: 0,
        code,
        handlers,
    })
}

/// Emit `<mod_import_lazy>(id)`: idempotent `import("./spec")` wrapper returning a cached Promise
/// that resolves to `mods_arr[id]` (or rejects cleanly if module init throws or rejects).
pub(crate) fn build_import_lazy_fn(
    module: &mut ModuleBuilder,
    resolve_ns_fn_id: u16,
) -> Result<FuncBuild> {
    let mut ir = Ir::default();
    let mut num_ics = 0u16;

    let id = 0u8;
    let mods_arr = 1u8;
    let run_dep = 2u8;
    let import_promises = 3u8;
    let cached = 4u8;
    let undef = 5u8;
    let out = 6u8;
    let err = 7u8;
    let r = 8u8;
    let p_ctor = 9u8;
    let p_fn = 10u8;
    let resolved = 11u8;
    let cb = 12u8;
    let call_base = 13u8; // 13, 14, 15

    ir.emit(Opcode::GetUpval, &[mods_arr, 0]);
    ir.emit(Opcode::GetUpval, &[run_dep, 1]);
    ir.emit(Opcode::GetUpval, &[import_promises, 2]);

    let not_cached = ir.label();
    ir.emit(Opcode::GetByVal, &[cached, import_promises, id]);
    ir.emit(Opcode::LoadUndef, &[undef]);
    ir.branch(Opcode::JStrictEq, &[cached, undef], not_cached);
    ir.emit(Opcode::Ret, &[cached]);

    ir.bind(not_cached);
    let try_start = ir.label();
    let try_end = ir.label();
    let catch_lbl = ir.label();
    let done_lbl = ir.label();

    ir.bind(try_start);
    ir.emit(Opcode::Call1, &[r, run_dep, id]);
    emit_get_global(&mut ir, module, &mut num_ics, p_ctor, "Promise")?;
    emit_get_id(&mut ir, module, &mut num_ics, p_fn, p_ctor, "resolve")?;
    ir.emit(Opcode::Mov, &[call_base, p_fn]);
    ir.emit(Opcode::Mov, &[call_base + 1, p_ctor]);
    ir.emit(Opcode::Mov, &[call_base + 2, r]);
    ir.emit(Opcode::Call, &[resolved, call_base, 1]);

    let [ra, rb] = resolve_ns_fn_id.to_le_bytes();
    ir.emit(Opcode::NewClosure, &[cb, ra, rb, 2]);
    ir.emit(Opcode::SetClosureUpval, &[cb, 0, mods_arr]);
    ir.emit(Opcode::SetClosureUpval, &[cb, 1, id]);

    emit_get_id(&mut ir, module, &mut num_ics, p_fn, resolved, "then")?;
    ir.emit(Opcode::Mov, &[call_base, p_fn]);
    ir.emit(Opcode::Mov, &[call_base + 1, resolved]);
    ir.emit(Opcode::Mov, &[call_base + 2, cb]);
    ir.emit(Opcode::Call, &[out, call_base, 1]);
    ir.jump(done_lbl);
    ir.bind(try_end);

    ir.bind(catch_lbl);
    emit_get_global(&mut ir, module, &mut num_ics, p_ctor, "Promise")?;
    emit_get_id(&mut ir, module, &mut num_ics, p_fn, p_ctor, "reject")?;
    ir.emit(Opcode::Mov, &[call_base, p_fn]);
    ir.emit(Opcode::Mov, &[call_base + 1, p_ctor]);
    ir.emit(Opcode::Mov, &[call_base + 2, err]);
    ir.emit(Opcode::Call, &[out, call_base, 1]);

    ir.bind(done_lbl);
    ir.emit(Opcode::PutByVal, &[import_promises, id, out]);
    ir.emit(Opcode::Ret, &[out]);

    ir.handler(try_start, try_end, catch_lbl, err);

    let mut max_regs = 16u16;
    let empty = LineIndex::new("");
    let (code, handlers, _) = ir.finish(1, 1, &mut max_regs, &empty)?;
    Ok(FuncBuild {
        name_str: module.intern_string("<mod_import_lazy>"),
        num_regs: max_regs.max(1),
        num_params: 1,
        num_ics,
        num_upvalues: 3,
        flags: 0,
        code,
        handlers,
    })
}

/// Emit `<mod_resolve_ns>()`: returns `mods_arr[id]` from upvalues `[mods_arr, id]`.
pub(crate) fn build_resolve_ns_fn(module: &mut ModuleBuilder) -> Result<FuncBuild> {
    let mut ir = Ir::default();
    ir.emit(Opcode::GetUpval, &[0, 0]); // mods_arr
    ir.emit(Opcode::GetUpval, &[1, 1]); // id
    ir.emit(Opcode::GetByVal, &[2, 0, 1]);
    ir.emit(Opcode::Ret, &[2]);

    let mut max_regs = 3u16;
    let empty = LineIndex::new("");
    let (code, handlers, _) = ir.finish(0, 0, &mut max_regs, &empty)?;
    Ok(FuncBuild {
        name_str: module.intern_string("<mod_resolve_ns>"),
        num_regs: max_regs.max(1),
        num_params: 0,
        num_ics: 0,
        num_upvalues: 2,
        flags: 0,
        code,
        handlers,
    })
}
