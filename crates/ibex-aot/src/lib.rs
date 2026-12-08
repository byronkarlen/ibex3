//! Ahead-of-Time (`.ibc` -> GNU C11 -> native binary) compiler for `ibex3`.
//!
//! Lower verified `.ibc` bytecode modules directly to strict-aliasing-clean GNU C11 sharing
//! `crates/ibex-vm/src/dispatch_abi.h` verbatim, compiled with Clang (`-O3 -ffp-contract=off
//! -fno-fast-math`) and linked against `libibex_aot_rt.a`.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — ibex-aot C11 backend & build pipeline

pub mod analyze;
pub mod dataview_opt;
pub mod direct_call;
pub mod emit;
pub mod emit_ic;
pub mod fast_leaf;
pub mod loop_opt;
pub mod loop_opt_call;
pub mod loop_opt_int;
mod loop_opt_str;
mod loop_opt_typed;
pub mod num_opt;
pub mod pgo_feedback;
pub mod report;
pub mod select;
pub mod ta_opt;
pub mod trim;

pub use pgo_feedback::{IcFeedbackKind, PgoFeedback, load_pgo_feedback, parse_pgo_feedback};
pub use report::{AotFuncReport, AotLoopEntry, AotModuleReport, analyze_module_report};

pub use select::{
    AotTextReport, FnTextEntry, MeasuredObjectText, ProfileFrameKey, SelectionManifest,
    auto_select_manifest, load_selection_manifest, measure_aot_object_text,
    parse_selection_manifest, plan_selective_aot,
};

use ibex_bc::{VerifyCache, verify_function_cached, verify_module_header};
use std::fmt::Write;
use std::fs::OpenOptions;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

/// Embedded `dispatch_abi.h` shared verbatim with `ibex-vm`.
pub const DISPATCH_ABI_H: &str = include_str!("../../ibex-vm/src/dispatch_abi.h");
/// Embedded inline fast-path helpers (`CapFastEntry` + `DataView`) shared verbatim with `ibex-vm`.
pub const DISPATCH_FAST_INLINE_H: &str = include_str!("../../ibex-vm/src/dispatch_fast_inline.h");

/// Current AOT ABI version (lockstep with `ibex_vm::abi::IBEX_AOT_ABI_VERSION`).
pub const IBEX_AOT_ABI_VERSION: u32 = 3;

/// Deterministic 64-bit FNV-1a content hash of an `.ibc` module (lockstep with `ibex_vm::aot_rt::fnv1a64`).
pub fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

#[derive(Clone, Debug)]
pub struct EmitOptions {
    /// Emit standalone `int main(void)` delegating to `ibex_aot_main(...)`.
    pub emit_main: bool,
    /// Embed `dispatch_abi.h` inline so the emitted `.c` file has zero include-path dependencies.
    pub embed_abi_header: bool,
    /// C symbol prefix for generated functions and tables (default: `"ibex_aot"`).
    pub symbol_prefix: String,
    /// Optional function mask: `Some(mask)` compiles only functions with `mask[id] == true`
    /// and emits `NULL` in the dispatch table for the rest (for mixed-mode testing/partial AOT).
    pub compile_mask: Option<Vec<bool>>,
    /// Emit `ibex_aot_main_trimmed` with a statically analyzed `IbexSubsystemHooks` table so
    /// `ld -dead_strip` / `--gc-sections` drops unreachable ES2024 subsystems (`--aot-size`).
    pub trim_subsystems: bool,
    /// Optional offline PGO IC & monomorphic-callee feedback (`--aot-feedback <in.pgo>`, `LLP 0023`).
    pub pgo_feedback: Option<std::sync::Arc<pgo_feedback::PgoFeedback>>,
}

impl Default for EmitOptions {
    fn default() -> Self {
        Self {
            emit_main: true,
            embed_abi_header: true,
            symbol_prefix: "ibex_aot".to_owned(),
            compile_mask: None,
            trim_subsystems: false,
            pgo_feedback: None,
        }
    }
}

struct PreparedModule<'a> {
    view: ibex_bc::ModuleView<'a>,
    hash: u64,
    nf: u32,
    compiled: Vec<bool>,
    analyses: Vec<Option<analyze::FuncAnalysis>>,
    inline_leaves: Vec<u32>,
    dispatch_leaves: Vec<u32>,
    dispatch_leaf_set: std::collections::BTreeSet<u32>,
    compiled_fns: std::collections::BTreeSet<u32>,
    unique_fn_by_name: std::collections::BTreeMap<&'a [u8], u32>,
    num_leaves: Vec<(u32, u16, Option<u64>)>,
    numeric_twins: Vec<Option<direct_call::NumericTwinInfo>>,
}

fn prepare_module<'a>(ibc_bytes: &'a [u8], opts: &EmitOptions) -> Result<PreparedModule<'a>, String> {
    let view = verify_module_header(ibc_bytes).map_err(|e| e.to_string())?;
    let nf = view.header.num_functions;
    let mut verify_cache = VerifyCache::new(nf as usize);
    for id in 0..nf {
        verify_function_cached(&view, id, &mut verify_cache).map_err(|e| e.to_string())?;
    }
    let hash = fnv1a64(ibc_bytes);
    let mut compiled = Vec::with_capacity(nf as usize);
    let mut analyses = Vec::with_capacity(nf as usize);
    let mut fast_leaves = Vec::new();
    let mut num_leaves: Vec<(u32, u16, Option<u64>)> = Vec::new();
    let mut numeric_twins: Vec<Option<direct_call::NumericTwinInfo>> = Vec::with_capacity(nf as usize);
    for id in 0..nf {
        let want_compile = opts
            .compile_mask
            .as_ref()
            .and_then(|m| m.get(id as usize).copied())
            .unwrap_or(true);
        if want_compile {
            let fa = analyze::analyze_function(&view, id)?;
            let fn_name_raw = view
                .string_entry(fa.meta.name_str)
                .filter(|se| !se.is_two_byte)
                .map(|se| se.raw);
            let is_module_glue = matches!(
                fn_name_raw,
                Some(
                    b"<ibex-module-graph>"
                        | b"<mod_run_dep>"
                        | b"<mod_import_lazy>"
                        | b"<mod_resolve_ns>"
                )
            );
            let skip_cold_boilerplate = opts.compile_mask.is_none()
                && ((nf > 16 && is_module_glue)
                    || (nf > 32
                        && !fa.has_loops
                        && (id == view.header.entry_func
                            || matches!(
                                fn_name_raw,
                                Some(
                                    b"<script>"
                                        | b"__toESM"
                                        | b"__commonJS"
                                        | b"__export"
                                        | b"__copyProps"
                                        | b"__reExport"
                                )
                            ))));
            if !skip_cold_boilerplate && analyze::is_aot_eligible(&fa) {
                if fa.is_fast_leaf {
                    fast_leaves.push(id);
                }
                if loop_opt_call::is_pure_numeric_leaf(&fa) {
                    let ib = loop_opt_call::pure_numeric_leaf_int_bound(&view, &fa);
                    num_leaves.push((id, fa.meta.num_params, ib));
                }
                numeric_twins.push(direct_call::analyze_numeric_twin(&fa));
                compiled.push(true);
                analyses.push(Some(fa));
            } else {
                numeric_twins.push(None);
                compiled.push(false);
                analyses.push(None);
            }
        } else {
            numeric_twins.push(None);
            compiled.push(false);
            analyses.push(None);
        }
    }
    let inline_leaves: Vec<u32> = if fast_leaves.len() <= fast_leaf::MAX_INLINE_FAST_LEAVES {
        fast_leaves.clone()
    } else {
        Vec::new()
    };
    let active_fb = opts
        .pgo_feedback
        .as_deref()
        .filter(|fb| fb.matches_hash(hash));
    let dispatch_leaves: Vec<u32> = if fast_leaves.len() <= fast_leaf::MAX_DISPATCH_FAST_LEAVES {
        fast_leaves
    } else {
        let hot_callees = active_fb.map(pgo_feedback::PgoFeedback::hot_callees);
        let mut ranked: Vec<(std::cmp::Reverse<u64>, bool, u32, u32)> = fast_leaves
            .into_iter()
            .map(|id| {
                let fa = analyses[id as usize].as_ref().unwrap();
                let hits = hot_callees
                    .as_ref()
                    .and_then(|m| m.get(&id).copied())
                    .unwrap_or(0);
                (std::cmp::Reverse(hits), !fa.is_pure_leaf, fa.meta.code_len, id)
            })
            .collect();
        ranked.sort_unstable();
        ranked
            .into_iter()
            .take(fast_leaf::MAX_DISPATCH_FAST_LEAVES)
            .map(|(_, _, _, id)| id)
            .collect()
    };
    let dispatch_leaf_set: std::collections::BTreeSet<u32> = dispatch_leaves.iter().copied().collect();
    let compiled_fns: std::collections::BTreeSet<u32> = (0..nf).filter(|&id| compiled[id as usize]).collect();
    let mut name_counts: std::collections::BTreeMap<&'a [u8], u32> = std::collections::BTreeMap::new();
    for id in 0..nf {
        if let Some(meta) = view.function_meta(id)
            && let Some(se) = view.string_entry(meta.name_str)
            && !se.is_two_byte
            && !se.raw.is_empty()
            && se.raw[0] != b'<'
        {
            *name_counts.entry(se.raw).or_insert(0) += 1;
        }
    }
    let mut unique_fn_by_name: std::collections::BTreeMap<&'a [u8], u32> = std::collections::BTreeMap::new();
    for fa in analyses.iter().flatten() {
        if (fa.meta.flags & ibex_bc::FUNC_FLAG_CLASS_CTOR) == 0
            && let Some(se) = view.string_entry(fa.meta.name_str)
            && !se.is_two_byte
            && name_counts.get(se.raw).copied() == Some(1)
        {
            unique_fn_by_name.insert(se.raw, fa.fn_id);
        }
    }
    Ok(PreparedModule {
        view,
        hash,
        nf,
        compiled,
        analyses,
        inline_leaves,
        dispatch_leaves,
        dispatch_leaf_set,
        compiled_fns,
        unique_fn_by_name,
        num_leaves,
        numeric_twins,
    })
}

fn emit_preamble(out: &mut String, prefix: &str, embed_abi_header: bool) {
    if embed_abi_header {
        out.push_str(DISPATCH_ABI_H);
        out.push('\n');
        out.push_str(DISPATCH_FAST_INLINE_H);
        out.push('\n');
    } else {
        out.push_str("#include \"dispatch_abi.h\"\n#include \"dispatch_fast_inline.h\"\n\n");
    }
    // Shared out-of-line helper wrappers used by large/cold functions to prevent
    // `always_inline` expansion from blowing up `.text` size and Clang compile time,
    // plus precise-GC dead-slot clearing for liveness-filtered safepoints.
    // @ref LLP 0005.006#2-liveness-filtered-safepoint-spills-in-ibex-aot — out-of-line helpers & dead-slot clearing
    let _ = writeln!(out, "static __attribute__((noinline, unused)) uint64_t {prefix}_ool_unpack_sv(const uint8_t *cage, uint32_t sv) {{ return unpack_sv(cage, sv); }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) int {prefix}_ool_try_pack_sv(VmState *vm, uint8_t *cage, uint64_t v, uint32_t *out_sv) {{ return try_pack_sv_fast(vm, cage, v, out_sv); }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) uint32_t {prefix}_ool_truthy(VmState *vm, const uint8_t *cage, uint64_t v) {{ return inline_truthy(vm, cage, v); }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) void {prefix}_ool_wb(VmState *vm, uint8_t *cage, uint32_t off, uint32_t sv) {{ check_write_barrier(vm, cage, off, sv); }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) uint64_t {prefix}_ool_get_upval(const uint8_t *cage, const CallFrame *fp, uint32_t idx) {{ uint32_t sv; memcpy(&sv, cage + (uint32_t)fp->closure + 24u + (size_t)idx * 4u, 4); return unpack_sv(cage, sv); }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) uint64_t {prefix}_ool_load_cell(const uint8_t *cage, uint64_t cell) {{ uint32_t sv; memcpy(&sv, cage + (uint32_t)cell + 8u, 4); return unpack_sv(cage, sv); }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) void {prefix}_ool_store_cell(VmState *vm, uint8_t *cage, uint64_t cell, uint32_t sv) {{ uint32_t off = (uint32_t)cell; memcpy(cage + off + 8u, &sv, 4); check_write_barrier(vm, cage, off, sv); }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) void {prefix}_ool_set_cl_upval(VmState *vm, uint8_t *cage, uint64_t cl, uint32_t idx, uint32_t sv) {{ uint32_t off = (uint32_t)cl; memcpy(cage + off + 24u + (size_t)idx * 4u, &sv, 4); check_write_barrier(vm, cage, off, sv); }}");
    // @ref LLP 0007.006#1-aot-inline-leaf-calls-monomorphic-getbyid-and-ctz-dead-register-clearing — CTZ bit-scan dead-register clearing
    let _ = writeln!(out, "static __attribute__((noinline, unused)) void {prefix}_ool_clear_dead64(uint64_t *regs, uint32_t nregs, uint64_t keep) {{ uint64_t mask = (nregs >= 64u) ? ~UINT64_C(0) : ((nregs == 0u) ? UINT64_C(0) : ((UINT64_C(1) << nregs) - UINT64_C(1))); uint64_t c = (~keep) & mask; while (c) {{ regs[(uint32_t)__builtin_ctzll(c)] = ETAG_UNDEFINED; c &= c - UINT64_C(1); }} }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) void {prefix}_ool_clear_dead256(uint64_t *regs, uint32_t nregs, uint64_t m0, uint64_t m1, uint64_t m2, uint64_t m3) {{ uint64_t m[4] = {{ m0, m1, m2, m3 }}; for (uint32_t w = 0; w < 4u; w++) {{ uint32_t base = w * 64u; if (base >= nregs) break; uint32_t rem = nregs - base; uint64_t mask = (rem >= 64u) ? ~UINT64_C(0) : ((UINT64_C(1) << rem) - UINT64_C(1)); uint64_t c = (~m[w]) & mask; while (c) {{ regs[base + (uint32_t)__builtin_ctzll(c)] = ETAG_UNDEFINED; c &= c - UINT64_C(1); }} }} }}");
    let _ = writeln!(out, "static __attribute__((noinline, unused)) void {prefix}_ool_fill_undef(uint64_t *dst, uint32_t from, uint32_t to) {{ fill_undef_regs(dst, from, to); }}\n");
    ta_opt::emit_ta_hoist_helpers(out, prefix);
}

fn emit_leaf_bits_def(out: &mut String, prefix: &str, dispatch_leaves: &[u32], linkage: &str) {
    let max_leaf = dispatch_leaves.iter().copied().max().unwrap_or(0) + 1;
    let nwords = (max_leaf as usize).div_ceil(64);
    let mut words = vec![0u64; nwords];
    for &lid in dispatch_leaves {
        words[(lid as usize) >> 6] |= 1u64 << (lid & 63);
    }
    let _ = write!(out, "{linkage} const uint64_t {prefix}_leaf_bits[{nwords}] = {{");
    for (wi, &w) in words.iter().enumerate() {
        if wi > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "UINT64_C(0x{w:016x})");
    }
    let _ = writeln!(out, "}};");
}

fn emit_module_footer(out: &mut String, ibc_bytes: &[u8], prep: &PreparedModule<'_>, opts: &EmitOptions) {
    let prefix = &opts.symbol_prefix;
    let nf = prep.nf;
    let hash = prep.hash;
    let _ = writeln!(out, "const IbexAotFn {prefix}_fns[{nf}] = {{");
    for id in 0..nf {
        if prep.compiled[id as usize] {
            let _ = writeln!(out, "    {prefix}_fn_{id},");
        } else {
            let _ = writeln!(out, "    NULL,");
        }
    }
    let _ = writeln!(out, "}};\n");
    let _ = writeln!(out, "const uint64_t {prefix}_ibc_hash = UINT64_C(0x{hash:016x});");
    let _ = writeln!(out, "const uint32_t {prefix}_abi_version = {IBEX_AOT_ABI_VERSION}u;");
    let _ = writeln!(out, "const size_t {prefix}_num_fns = {nf}u;\n");
    if opts.emit_main {
        let _ = writeln!(out, "static const uint8_t {prefix}_ibc_bytes[{}] = {{", ibc_bytes.len());
        for chunk in ibc_bytes.chunks(16) {
            out.push_str("    ");
            for &b in chunk {
                let _ = write!(out, "0x{b:02x},");
            }
            out.push('\n');
        }
        let _ = writeln!(out, "}};\n");
        if opts.trim_subsystems {
            let req = trim::analyze_required_subsystems(&prep.view);
            let _ = writeln!(
                out,
                "typedef struct {{ const void *json; const void *date; const void *regexp; const void *typed_array; const void *collections; const void *promise; const void *uri_clone; }} IbexSubsystemHooks;"
            );
            if req.json {
                let _ = writeln!(out, "extern const void *ibex_subsys_json(void);");
            }
            if req.date {
                let _ = writeln!(out, "extern const void *ibex_subsys_date(void);");
            }
            if req.regexp {
                let _ = writeln!(out, "extern const void *ibex_subsys_regexp(void);");
            }
            if req.typed_array {
                let _ = writeln!(out, "extern const void *ibex_subsys_typed_array(void);");
            }
            if req.collections {
                let _ = writeln!(out, "extern const void *ibex_subsys_collections(void);");
            }
            if req.promise {
                let _ = writeln!(out, "extern const void *ibex_subsys_promise(void);");
            }
            if req.uri_clone {
                let _ = writeln!(out, "extern const void *ibex_subsys_uri_clone(void);");
            }
            let _ = writeln!(
                out,
                "extern int32_t ibex_aot_main_trimmed(const uint8_t *ibc_ptr, size_t ibc_len, uint64_t expected_hash, uint32_t abi_version, const IbexAotFn *fns_ptr, size_t num_fns, const IbexSubsystemHooks *hooks);"
            );
            let _ = writeln!(out, "int main(void) {{");
            let _ = writeln!(
                out,
                "    IbexSubsystemHooks hooks = {{ {}, {}, {}, {}, {}, {}, {} }};",
                if req.json { "ibex_subsys_json()" } else { "NULL" },
                if req.date { "ibex_subsys_date()" } else { "NULL" },
                if req.regexp { "ibex_subsys_regexp()" } else { "NULL" },
                if req.typed_array { "ibex_subsys_typed_array()" } else { "NULL" },
                if req.collections { "ibex_subsys_collections()" } else { "NULL" },
                if req.promise { "ibex_subsys_promise()" } else { "NULL" },
                if req.uri_clone { "ibex_subsys_uri_clone()" } else { "NULL" },
            );
            let _ = writeln!(
                out,
                "    return ibex_aot_main_trimmed({prefix}_ibc_bytes, sizeof({prefix}_ibc_bytes), {prefix}_ibc_hash, {prefix}_abi_version, {prefix}_fns, {prefix}_num_fns, &hooks);"
            );
            let _ = writeln!(out, "}}");
        } else {
            let _ = writeln!(out, "int main(void) {{");
            let _ = writeln!(
                out,
                "    return ibex_aot_main({prefix}_ibc_bytes, sizeof({prefix}_ibc_bytes), {prefix}_ibc_hash, {prefix}_abi_version, {prefix}_fns, {prefix}_num_fns);"
            );
            let _ = writeln!(out, "}}");
        }
    }
}

/// Transpile a verified `.ibc` module into a complete standalone GNU C11 translation unit.
pub fn emit_c_module(ibc_bytes: &[u8]) -> Result<String, String> {
    emit_c_module_with_options(ibc_bytes, &EmitOptions::default())
}

/// Transpile a verified `.ibc` module into GNU C11 with custom emission options.
pub fn emit_c_module_with_options(ibc_bytes: &[u8], opts: &EmitOptions) -> Result<String, String> {
    let prep = prepare_module(ibc_bytes, opts)?;
    emit_single_tu(ibc_bytes, &prep, opts)
}

fn emit_single_tu(ibc_bytes: &[u8], prep: &PreparedModule<'_>, opts: &EmitOptions) -> Result<String, String> {
    let prefix = &opts.symbol_prefix;
    let has_dispatch_leaves = !prep.dispatch_leaves.is_empty();
    let mut out = String::with_capacity(ibc_bytes.len() * 16 + 16_384);
    let _ = writeln!(out, "/* Generated by ibex-aot — do not edit */");
    let _ = writeln!(out, "/* .ibc bytes: {}, functions: {}, fnv1a64: 0x{:016x} */", ibc_bytes.len(), prep.nf, prep.hash);
    let _ = writeln!(out, "#ifndef IBEX_AOT_FN_LINK\n#define IBEX_AOT_FN_LINK static\n#endif");
    let _ = writeln!(out, "#ifndef IBEX_AOT_LEAF_LINK\n#define IBEX_AOT_LEAF_LINK static\n#endif");
    let _ = writeln!(out, "#ifndef IBEX_AOT_FL_INLINE\n#define IBEX_AOT_FL_INLINE static __attribute__((always_inline)) inline\n#endif");
    emit_preamble(&mut out, prefix, opts.embed_abi_header);

    for id in 0..prep.nf {
        if prep.compiled[id as usize] {
            let _ = writeln!(out, "static int32_t {prefix}_fn_{id}(VmState *vm, CallFrame *fp, uint64_t *out_ret);");
        }
    }
    if has_dispatch_leaves {
        let max_leaf = prep.dispatch_leaves.iter().copied().max().unwrap_or(0) + 1;
        emit_leaf_bits_def(&mut out, prefix, &prep.dispatch_leaves, "static");
        let _ = writeln!(out, "#define {prefix}_IS_LEAF(fid) ((fid) < {max_leaf}u && (({prefix}_leaf_bits[(fid) >> 6] >> ((fid) & 63u)) & UINT64_C(1)))");
        let _ = writeln!(out, "static int {prefix}_dispatch_fast_leaf(VmState *vm, uint8_t *cage, uint32_t cfid, uint32_t cl_off, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t *out_ret);");
        let _ = writeln!(out, "static int {prefix}_try_fast_leaf_call(VmState *vm, uint8_t *cage, const CallFrame *fp, uint64_t cv, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t *out_ret);");
    }
    if prep.numeric_twins.iter().any(|t| t.is_some()) {
        direct_call::emit_numeric_twin_ctx_typedef(&mut out, prefix);
    }
    for twin in prep.numeric_twins.iter().flatten() {
        direct_call::emit_numeric_twin_decl(&mut out, twin, prefix);
    }
    out.push('\n');
    emit_ic::emit_cold_ic_helpers(&mut out, prefix, has_dispatch_leaves);
    for &(lid, _, ib) in &prep.num_leaves {
        if let Some(fa) = prep.analyses[lid as usize].as_ref() {
            loop_opt_call::emit_pure_numeric_leaf(&mut out, &prep.view, fa, prefix);
            if ib.is_some() {
                loop_opt_call::emit_pure_int_leaf(&mut out, &prep.view, fa, prefix);
            }
        }
    }
    for twin in prep.numeric_twins.iter().flatten() {
        if let Some(fa) = prep.analyses[twin.fn_id as usize].as_ref() {
            direct_call::emit_numeric_twin_fn(&mut out, &prep.view, fa, twin, prefix);
        }
    }
    for &lid in &prep.dispatch_leaves {
        if let Some(fa) = prep.analyses[lid as usize].as_ref() {
            fast_leaf::emit_fast_leaf_helper(&mut out, &prep.view, fa, prefix);
        }
    }
    if has_dispatch_leaves {
        fast_leaf::emit_fast_leaf_dispatcher(&mut out, prefix, &prep.dispatch_leaves);
    }
    let call_hints = emit::ModuleCallHints {
        compiled_fns: &prep.compiled_fns,
        dispatch_leaf_set: &prep.dispatch_leaf_set,
        unique_fn_by_name: &prep.unique_fn_by_name,
        num_leaves: &prep.num_leaves,
        numeric_twins: &prep.numeric_twins,
    };
    let active_fb = opts
        .pgo_feedback
        .as_deref()
        .filter(|fb| fb.matches_hash(prep.hash));
    for fa in prep.analyses.iter().flatten() {
        emit::emit_function(
            &mut out,
            &prep.view,
            fa,
            prefix,
            &prep.inline_leaves,
            has_dispatch_leaves,
            &call_hints,
            active_fb,
        );
    }
    emit_module_footer(&mut out, ibc_bytes, prep, opts);
    Ok(out)
}

#[derive(Clone, Debug, Default)]
pub struct CompileAotOptions {
    /// Path to `libibex_aot_rt.a`. If `None`, searches `IBEX_AOT_RT_LIB` and adjacent build dirs.
    pub rt_lib_path: Option<PathBuf>,
    /// Optional path to keep the generated `.c` source file.
    pub emit_c_path: Option<PathBuf>,
    /// Enable Clang UBSan (`-fsanitize=undefined -fsanitize-trap=undefined`).
    pub ubsan: bool,
    /// Compiler binary (defaults to `clang`).
    pub cc: Option<String>,
    /// Optional target CPU (`-mcpu=<cpu>` on arm64, `-march=<cpu>` on x86-64).
    pub target_cpu: Option<String>,
    /// Optimize standalone AOT binary for size (`-Os`, prefer `release-size` runtime, strip output).
    ///
    /// @ref LLP 0021.003#2-settled-scope-reduced-option-1a — release-size AOT runtime option
    pub optimize_size: bool,
}

/// Prefer `pgo-release/libibex_aot_rt.a` over `release/libibex_aot_rt.a` only when it exists and
/// is at least as fresh (so a newer non-PGO rebuild is never shadowed by a stale PGO archive).
fn pick_fresh_rt_pair(pgo: PathBuf, rel: PathBuf) -> Option<PathBuf> {
    match (pgo.is_file(), rel.is_file()) {
        (true, true) => {
            let pgo_mt = std::fs::metadata(&pgo).and_then(|m| m.modified()).ok();
            let rel_mt = std::fs::metadata(&rel).and_then(|m| m.modified()).ok();
            if pgo_mt >= rel_mt { Some(pgo) } else { Some(rel) }
        }
        (true, false) => Some(pgo),
        (false, true) => Some(rel),
        (false, false) => None,
    }
}

/// Locate `libibex_aot_rt.a` from env var or relative to current executable / workspace target dirs.
pub fn find_aot_rt_lib() -> Option<PathBuf> {
    find_aot_rt_lib_with_size(false)
}

/// Locate `libibex_aot_rt.a`, preferring `release-size` when `optimize_size == true`.
pub fn find_aot_rt_lib_with_size(optimize_size: bool) -> Option<PathBuf> {
    if let Ok(p) = std::env::var("IBEX_AOT_RT_LIB") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    if optimize_size {
        if let Ok(exe) = std::env::current_exe()
            && let Some(dir) = exe.parent()
            && let Some(p1) = dir.parent()
        {
            let c1 = p1.join("release-size/libibex_aot_rt.a");
            if c1.is_file() {
                return Some(c1);
            }
            if let Some(p2) = p1.parent() {
                let c2 = p2.join("release-size/libibex_aot_rt.a");
                if c2.is_file() {
                    return Some(c2);
                }
            }
        }
        let ws = PathBuf::from("target/release-size/libibex_aot_rt.a");
        if ws.is_file() {
            return Some(ws);
        }
    }
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        if let Some(p1) = dir.parent() {
            if let Some(p) = pick_fresh_rt_pair(
                p1.join("pgo-release/libibex_aot_rt.a"),
                p1.join("release/libibex_aot_rt.a"),
            ) {
                return Some(p);
            }
            if let Some(p2) = p1.parent()
                && let Some(p) = pick_fresh_rt_pair(
                    p2.join("pgo-release/libibex_aot_rt.a"),
                    p2.join("release/libibex_aot_rt.a"),
                )
            {
                return Some(p);
            }
        }
        let adj = dir.join("libibex_aot_rt.a");
        if adj.is_file() {
            return Some(adj);
        }
        if let Some(p1) = dir.parent() {
            for c in [p1.join("libibex_aot_rt.a"), p1.join("debug/libibex_aot_rt.a")] {
                if c.is_file() {
                    return Some(c);
                }
            }
            if let Some(p2) = p1.parent() {
                let c = p2.join("debug/libibex_aot_rt.a");
                if c.is_file() {
                    return Some(c);
                }
            }
        }
    }
    if let Some(p) = pick_fresh_rt_pair(
        PathBuf::from("target/pgo-release/libibex_aot_rt.a"),
        PathBuf::from("target/release/libibex_aot_rt.a"),
    ) {
        return Some(p);
    }
    let dbg = PathBuf::from("target/debug/libibex_aot_rt.a");
    dbg.is_file().then_some(dbg)
}

/// Compile an `.ibc` module via GNU C11 + Clang (`-O3 -ffp-contract=off -fno-fast-math`)
/// linked against `libibex_aot_rt.a` into a standalone native executable at `output`.
pub fn compile_aot_binary(
    ibc_bytes: &[u8],
    output: &Path,
    opts: &CompileAotOptions,
) -> Result<(), String> {
    let emit_opts = EmitOptions {
        trim_subsystems: opts.optimize_size,
        ..EmitOptions::default()
    };
    compile_aot_binary_with_emit(ibc_bytes, output, opts, &emit_opts)
}

pub(crate) struct TempFileGuard(Option<PathBuf>);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if let Some(ref p) = self.0 {
            let _ = std::fs::remove_file(p);
        }
    }
}

fn allocate_unique_temp_path(hash: u64, ext: &str) -> Result<PathBuf, String> {
    static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    let dir = std::env::temp_dir();
    for _ in 0..1024 {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = dir.join(format!("ibex_aot_{pid}_{hash:016x}_{seq}.{ext}"));
        if !candidate.exists() {
            return Ok(candidate);
        }
    }
    Err(format!("failed to allocate unique temporary .{ext} file"))
}

fn create_unique_temp_c(hash: u64, c_src: &str) -> Result<(PathBuf, TempFileGuard), String> {
    static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    let dir = std::env::temp_dir();
    for _ in 0..1024 {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = dir.join(format!("ibex_aot_{pid}_{hash:016x}_{seq}.c"));
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(mut f) => {
                let guard = TempFileGuard(Some(candidate.clone()));
                f.write_all(c_src.as_bytes())
                    .map_err(|e| format!("failed to write {}: {e}", candidate.display()))?;
                return Ok((candidate, guard));
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "failed to create temp C source {}: {e}",
                    candidate.display()
                ));
            }
        }
    }
    Err("failed to allocate unique temporary C source file".to_owned())
}

fn configure_cc_common(cmd: &mut Command, opts: &CompileAotOptions) {
    // @ref LLP 0007.024#22--o2-default-aot-optimization-level-cratesibex-aotsrclibrs — -O2 beats -O3 on speed, .text size, and compile time
    // UBSan verification builds compile at -O0 to avoid quadratic RAGreedy/UBSan compile blowup.
    cmd.arg("-std=gnu11")
        .arg(if opts.ubsan {
            "-O0"
        } else if opts.optimize_size {
            "-Os"
        } else {
            "-O2"
        })
        .arg("-ffp-contract=off")
        .arg("-fno-fast-math")
        .arg("-fno-unwind-tables")
        .arg("-fno-asynchronous-unwind-tables")
        .arg("-ffunction-sections")
        .arg("-fdata-sections")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Wno-unused-label")
        .arg("-Wno-unused-variable")
        .arg("-Wno-unused-but-set-variable")
        .arg("-Wno-unused-parameter")
        .arg("-Wno-unused-function");
    if opts.ubsan {
        cmd.arg("-fsanitize=undefined")
            .arg("-fsanitize-trap=undefined");
    }
    if let Some(ref cpu) = opts.target_cpu {
        #[cfg(target_arch = "aarch64")]
        cmd.arg(format!("-mcpu={cpu}"));
        #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
        cmd.arg(format!("-march={cpu}"));
    }
}

/// Compile emitted GNU C11 source to a temporary relocatable `.o` object file (for exact
/// per-function `.text` symbol measurement before linking).
pub(crate) fn compile_c_to_object(
    c_src: &str,
    hash: u64,
    opts: &CompileAotOptions,
) -> Result<(PathBuf, TempFileGuard), String> {
    let (c_path, _c_guard) = create_unique_temp_c(hash, c_src)?;
    let obj_path = allocate_unique_temp_path(hash, "o")?;
    let obj_guard = TempFileGuard(Some(obj_path.clone()));

    let cc = opts.cc.as_deref().unwrap_or("clang");
    let mut cmd = Command::new(cc);
    configure_cc_common(&mut cmd, opts);
    cmd.arg("-c").arg(&c_path).arg("-o").arg(&obj_path);

    let out = cmd
        .output()
        .map_err(|e| format!("failed to invoke `{cc}`: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("`{cc}` failed ({}):\n{stderr}", out.status));
    }
    Ok((obj_path, obj_guard))
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn create_unique_temp_dir(hash: u64) -> Result<TempDirGuard, String> {
    static DIR_SEQ: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    let base = std::env::temp_dir();
    for _ in 0..1024 {
        let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = base.join(format!("ibex_aot_shards_{pid}_{hash:016x}_{seq}"));
        match std::fs::create_dir(&candidate) {
            Ok(()) => return Ok(TempDirGuard(candidate)),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(format!("failed to create temp shard dir {}: {e}", candidate.display())),
        }
    }
    Err("failed to allocate unique temporary shard directory".to_owned())
}

fn compile_aot_sharded(
    ibc_bytes: &[u8],
    prep: &PreparedModule<'_>,
    output: &Path,
    rt_lib: &Path,
    opts: &CompileAotOptions,
    emit_opts: &EmitOptions,
) -> Result<(), String> {
    let prefix = &emit_opts.symbol_prefix;
    let has_dispatch_leaves = !prep.dispatch_leaves.is_empty();
    let dir_guard = create_unique_temp_dir(prep.hash)?;
    let dir = &dir_guard.0;

    // 1. Shared header with ABI + OOL/IC helpers + extern prototypes.
    let mut hdr = String::with_capacity(64 * 1024);
    let _ = writeln!(hdr, "#pragma once");
    let _ = writeln!(hdr, "#define IBEX_AOT_FN_LINK __attribute__((visibility(\"hidden\")))");
    let _ = writeln!(hdr, "#define IBEX_AOT_LEAF_LINK __attribute__((visibility(\"hidden\")))");
    let _ = writeln!(hdr, "#define IBEX_AOT_FL_INLINE static __attribute__((always_inline)) inline");
    emit_preamble(&mut hdr, prefix, emit_opts.embed_abi_header);
    for id in 0..prep.nf {
        if prep.compiled[id as usize] {
            let _ = writeln!(hdr, "extern __attribute__((visibility(\"hidden\"))) int32_t {prefix}_fn_{id}(VmState *vm, CallFrame *fp, uint64_t *out_ret);");
        }
    }
    let inline_set: std::collections::BTreeSet<u32> = prep
        .inline_leaves
        .iter()
        .copied()
        .filter(|&lid| {
            prep.analyses[lid as usize]
                .as_ref()
                .is_some_and(fast_leaf::is_always_inline_leaf)
        })
        .collect();
    if has_dispatch_leaves {
        let max_leaf = prep.dispatch_leaves.iter().copied().max().unwrap_or(0) + 1;
        let nwords = (max_leaf as usize).div_ceil(64);
        let _ = writeln!(hdr, "extern __attribute__((visibility(\"hidden\"))) const uint64_t {prefix}_leaf_bits[{nwords}];");
        let _ = writeln!(hdr, "#define {prefix}_IS_LEAF(fid) ((fid) < {max_leaf}u && (({prefix}_leaf_bits[(fid) >> 6] >> ((fid) & 63u)) & UINT64_C(1)))");
        let _ = writeln!(hdr, "extern __attribute__((visibility(\"hidden\"))) int {prefix}_dispatch_fast_leaf(VmState *vm, uint8_t *cage, uint32_t cfid, uint32_t cl_off, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t *out_ret);");
        let _ = writeln!(hdr, "extern __attribute__((visibility(\"hidden\"))) int {prefix}_try_fast_leaf_call(VmState *vm, uint8_t *cage, const CallFrame *fp, uint64_t cv, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t *out_ret);");
        for &lid in &prep.dispatch_leaves {
            if !inline_set.contains(&lid) {
                let _ = writeln!(hdr, "extern __attribute__((visibility(\"hidden\"))) int {prefix}_fast_leaf_{lid}(VmState *vm, uint8_t *cage, uint32_t cl_off, Pic4 *ics, uint64_t this_v, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t *out_ret);");
            }
        }
    }
    if prep.numeric_twins.iter().any(|t| t.is_some()) {
        direct_call::emit_numeric_twin_ctx_typedef(&mut hdr, prefix);
    }
    emit_ic::emit_cold_ic_helpers(&mut hdr, prefix, has_dispatch_leaves);
    for &(lid, _, ib) in &prep.num_leaves {
        if let Some(fa) = prep.analyses[lid as usize].as_ref() {
            loop_opt_call::emit_pure_numeric_leaf(&mut hdr, &prep.view, fa, prefix);
            if ib.is_some() {
                loop_opt_call::emit_pure_int_leaf(&mut hdr, &prep.view, fa, prefix);
            }
        }
    }
    for &lid in &inline_set {
        if let Some(fa) = prep.analyses[lid as usize].as_ref() {
            fast_leaf::emit_fast_leaf_helper(&mut hdr, &prep.view, fa, prefix);
        }
    }
    std::fs::write(dir.join("ibex_aot_shared.h"), &hdr)
        .map_err(|e| format!("failed to write shared shard header: {e}"))?;

    // 2. Entry/dispatch shard: fast-leaf table + function table + embedded .ibc + main().
    let mut entry_c = String::with_capacity(ibc_bytes.len() * 6 + 8192);
    let _ = writeln!(entry_c, "#include \"ibex_aot_shared.h\"");
    let _ = writeln!(entry_c, "#undef IBEX_AOT_FL_INLINE\n#define IBEX_AOT_FL_INLINE IBEX_AOT_LEAF_LINK __attribute__((unused))\n");
    if has_dispatch_leaves {
        emit_leaf_bits_def(&mut entry_c, prefix, &prep.dispatch_leaves, "IBEX_AOT_LEAF_LINK");
        for &lid in &prep.dispatch_leaves {
            if !inline_set.contains(&lid)
                && let Some(fa) = prep.analyses[lid as usize].as_ref()
            {
                fast_leaf::emit_fast_leaf_helper(&mut entry_c, &prep.view, fa, prefix);
            }
        }
        fast_leaf::emit_fast_leaf_dispatcher(&mut entry_c, prefix, &prep.dispatch_leaves);
    }
    emit_module_footer(&mut entry_c, ibc_bytes, prep, emit_opts);
    let mut shard_files: Vec<(PathBuf, PathBuf)> = Vec::new();
    let entry_c_path = dir.join("shard_entry.c");
    let entry_o_path = dir.join("shard_entry.o");
    std::fs::write(&entry_c_path, &entry_c)
        .map_err(|e| format!("failed to write {}: {e}", entry_c_path.display()))?;
    shard_files.push((entry_c_path, entry_o_path));

    // 3. Partition compiled functions into K contiguous `fn_id` ranges balanced by bytecode size
    //    (preserves class/parser I-cache locality while parallelizing `clang -c`).
    let max_threads = std::thread::available_parallelism().map_or(4, |n| n.get()).clamp(1, 8);
    let n_shards = (prep.compiled_fns.len() / 48).clamp(1, max_threads);
    let ordered_fns: Vec<&analyze::FuncAnalysis> = prep.analyses.iter().flatten().collect();
    let total_weight: u64 = ordered_fns.iter().map(|fa| (fa.meta.code_len as u64).max(16)).sum();
    let target_per_shard = total_weight.div_ceil(n_shards as u64).max(1);
    let mut buckets: Vec<Vec<&analyze::FuncAnalysis>> = vec![Vec::new(); n_shards];
    let mut cur_shard = 0usize;
    let mut cur_weight = 0u64;
    for fa in ordered_fns {
        let w = (fa.meta.code_len as u64).max(16);
        if cur_shard + 1 < n_shards && !buckets[cur_shard].is_empty() && cur_weight + w / 2 > target_per_shard {
            cur_shard += 1;
            cur_weight = 0;
        }
        buckets[cur_shard].push(fa);
        cur_weight += w;
    }
    let call_hints = emit::ModuleCallHints {
        compiled_fns: &prep.compiled_fns,
        dispatch_leaf_set: &prep.dispatch_leaf_set,
        unique_fn_by_name: &prep.unique_fn_by_name,
        num_leaves: &prep.num_leaves,
        numeric_twins: &prep.numeric_twins,
    };
    let active_fb = emit_opts
        .pgo_feedback
        .as_deref()
        .filter(|fb| fb.matches_hash(prep.hash));
    for (si, fns) in buckets.into_iter().enumerate() {
        if fns.is_empty() {
            continue;
        }
        let mut sc = String::with_capacity(64 * 1024);
        let _ = writeln!(sc, "#include \"ibex_aot_shared.h\"\n");
        for fa in &fns {
            if let Some(Some(twin)) = prep.numeric_twins.get(fa.fn_id as usize) {
                direct_call::emit_numeric_twin_decl(&mut sc, twin, prefix);
                direct_call::emit_numeric_twin_fn(&mut sc, &prep.view, fa, twin, prefix);
            }
        }
        for fa in fns {
            emit::emit_function(
                &mut sc,
                &prep.view,
                fa,
                prefix,
                &prep.inline_leaves,
                has_dispatch_leaves,
                &call_hints,
                active_fb,
            );
        }
        let cp = dir.join(format!("shard_{si}.c"));
        let op = dir.join(format!("shard_{si}.o"));
        std::fs::write(&cp, &sc)
            .map_err(|e| format!("failed to write {}: {e}", cp.display()))?;
        shard_files.push((cp, op));
    }

    // 4. Compile all shards concurrently with `clang -c`.
    let cc = opts.cc.as_deref().unwrap_or("clang");
    let first_err: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);
    std::thread::scope(|scope| {
        for (cp, op) in &shard_files {
            let err_ref = &first_err;
            scope.spawn(move || {
                let mut cmd = Command::new(cc);
                configure_cc_common(&mut cmd, opts);
                cmd.arg("-I").arg(dir).arg("-c").arg(cp).arg("-o").arg(op);
                match cmd.output() {
                    Ok(out) if out.status.success() => {}
                    Ok(out) => {
                        let stderr = String::from_utf8_lossy(&out.stderr);
                        let mut g = err_ref.lock().unwrap();
                        if g.is_none() {
                            *g = Some(format!("`{cc}` failed on {} ({}):\n{stderr}", cp.display(), out.status));
                        }
                    }
                    Err(e) => {
                        let mut g = err_ref.lock().unwrap();
                        if g.is_none() {
                            *g = Some(format!("failed to invoke `{cc}`: {e}"));
                        }
                    }
                }
            });
        }
    });
    if let Some(err) = first_err.into_inner().unwrap() {
        return Err(err);
    }

    // 5. Link all shard `.o` files + `libibex_aot_rt.a` into `output` atomically.
    let (tmp_out, mut tmp_guard) = create_unique_sibling_temp(output)?;
    let safe_rt = cc_safe_path(rt_lib);
    let safe_tmp = cc_safe_path(&tmp_out);
    let mut cmd = Command::new(cc);
    if opts.ubsan {
        cmd.arg("-fsanitize=undefined").arg("-fsanitize-trap=undefined");
    }
    for (_, op) in &shard_files {
        cmd.arg(cc_safe_path(op));
    }
    cmd.arg(&safe_rt).arg("-o").arg(&safe_tmp);
    #[cfg(target_os = "linux")]
    {
        cmd.arg("-Wl,--gc-sections");
        if !opts.ubsan {
            cmd.arg("-s");
        }
        cmd.args(["-lm", "-ldl", "-lpthread"]);
    }
    #[cfg(target_os = "macos")]
    {
        cmd.arg("-Wl,-dead_strip");
        cmd.args(["-lm", "-lpthread"]);
    }
    let out = cmd.output().map_err(|e| format!("failed to invoke `{cc}`: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("`{cc}` link failed ({}):\n{stderr}", out.status));
    }
    #[cfg(target_os = "macos")]
    if opts.optimize_size && !opts.ubsan {
        let _ = Command::new("strip").arg("-x").arg(&safe_tmp).status();
    }
    std::fs::rename(&tmp_out, output)
        .map_err(|e| format!("failed to rename AOT binary to {}: {e}", output.display()))?;
    tmp_guard.0 = None;
    Ok(())
}

/// Compile an `.ibc` module to a standalone native executable with custom `EmitOptions`
/// (e.g. `compile_mask` for mixed-mode AOT + interpreted execution).
pub fn compile_aot_binary_with_emit(
    ibc_bytes: &[u8],
    output: &Path,
    opts: &CompileAotOptions,
    emit_opts: &EmitOptions,
) -> Result<(), String> {
    let prep = prepare_module(ibc_bytes, emit_opts)?;
    let rt_lib = opts
        .rt_lib_path
        .clone()
        .or_else(|| find_aot_rt_lib_with_size(opts.optimize_size))
        .ok_or_else(|| {
            "cannot locate libibex_aot_rt.a (build with `cargo build --release -p ibex-aot-rt` or set IBEX_AOT_RT_LIB)".to_owned()
        })?;

    if prep.compiled_fns.len() > 64
        && opts.emit_c_path.is_none()
        && std::thread::available_parallelism().map_or(4, |n| n.get()) > 1
    {
        return compile_aot_sharded(ibc_bytes, &prep, output, &rt_lib, opts, emit_opts);
    }

    let c_src = emit_single_tu(ibc_bytes, &prep, emit_opts)?;
    link_c_with_runtime(&c_src, prep.hash, output, &rt_lib, opts)
}

fn cc_safe_path(p: &Path) -> PathBuf {
    if p.is_relative() {
        let b = p.as_os_str().as_encoded_bytes();
        if b.starts_with(b"-") || b.starts_with(b"@") {
            return PathBuf::from(".").join(p);
        }
    }
    p.to_path_buf()
}

fn create_unique_sibling_temp(output: &Path) -> Result<(PathBuf, TempFileGuard), String> {
    if output.is_dir() {
        return Err(format!("output path {} is a directory", output.display()));
    }
    let file_name = output
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|n| !n.is_empty())
        .ok_or_else(|| format!("invalid output path {}", output.display()))?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    std::fs::create_dir_all(parent)
        .map_err(|e| format!("failed to create {}: {e}", parent.display()))?;
    static OUT_SEQ: AtomicU64 = AtomicU64::new(0);
    let pid = std::process::id();
    for _ in 0..1024 {
        let seq = OUT_SEQ.fetch_add(1, Ordering::Relaxed);
        let candidate = parent.join(format!(".{file_name}.aot.tmp-{pid}-{seq}"));
        match OpenOptions::new().write(true).create_new(true).open(&candidate) {
            Ok(_) => return Ok((candidate.clone(), TempFileGuard(Some(candidate)))),
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(e) => {
                return Err(format!(
                    "failed to create temporary output {}: {e}",
                    candidate.display()
                ));
            }
        }
    }
    Err(format!(
        "failed to allocate unique temporary output next to {}",
        output.display()
    ))
}

/// Link emitted GNU C11 source with a staticlib AOT runtime (`libibex_aot_rt.a` or
/// `libibex_standalone_aot_rt.a`) into `output` atomically (`LLP 0022`).
///
/// @ref LLP 0022#22-in-process-ibex-run-fixed-stub-lookup-and-shared-aot-linker — shared AOT linker
pub fn link_c_with_runtime(
    c_src: &str,
    hash: u64,
    output: &Path,
    rt_lib: &Path,
    opts: &CompileAotOptions,
) -> Result<(), String> {
    let (tmp_out, mut tmp_guard) = create_unique_sibling_temp(output)?;
    let (c_path, _temp_guard) = if let Some(ref p) = opts.emit_c_path {
        std::fs::write(p, c_src)
            .map_err(|e| format!("failed to write {}: {e}", p.display()))?;
        (p.clone(), TempFileGuard(None))
    } else {
        create_unique_temp_c(hash, c_src)?
    };

    let safe_c = cc_safe_path(&c_path);
    let safe_rt = cc_safe_path(rt_lib);
    let safe_tmp = cc_safe_path(&tmp_out);
    let cc = opts.cc.as_deref().unwrap_or("clang");
    let mut cmd = Command::new(cc);
    configure_cc_common(&mut cmd, opts);
    cmd.arg(&safe_c).arg(&safe_rt).arg("-o").arg(&safe_tmp);
    #[cfg(target_os = "linux")]
    {
        cmd.arg("-Wl,--gc-sections");
        if !opts.ubsan {
            cmd.arg("-s");
        }
        cmd.args(["-lm", "-ldl", "-lpthread"]);
    }
    #[cfg(target_os = "macos")]
    {
        cmd.arg("-Wl,-dead_strip");
        cmd.args(["-lm", "-lpthread"]);
    }

    let out = cmd
        .output()
        .map_err(|e| format!("failed to invoke `{cc}`: {e}"))?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!("`{cc}` failed ({}):\n{stderr}", out.status));
    }
    #[cfg(target_os = "macos")]
    if opts.optimize_size && !opts.ubsan {
        let _ = Command::new("strip").arg("-x").arg(&safe_tmp).status();
    }
    std::fs::rename(&tmp_out, output)
        .map_err(|e| format!("failed to rename AOT binary to {}: {e}", output.display()))?;
    tmp_guard.0 = None;
    Ok(())
}

/// Measure per-function `.text` symbol sizes for `candidate_mask` in parallel across CPU cores
/// by partitioning candidates (balanced by bytecode size) into independent shard `.o` compiles.
/// Returns `total_text_bytes = u64::MAX` so callers always verify the final packed set in a single `.o`.
pub(crate) fn measure_candidate_fn_sizes_parallel(
    ibc_bytes: &[u8],
    compile_opts: &CompileAotOptions,
    base_emit: &EmitOptions,
    candidate_mask: &[bool],
    fn_code_lens: &[u64],
) -> Result<select::MeasuredObjectText, String> {
    let mut active: Vec<usize> = candidate_mask
        .iter()
        .enumerate()
        .filter_map(|(i, &b)| b.then_some(i))
        .collect();
    // Sort largest-first and deal snake-style across shards to balance Clang compile time.
    active.sort_by(|&a, &b| fn_code_lens[b].cmp(&fn_code_lens[a]).then_with(|| a.cmp(&b)));
    let max_threads = std::thread::available_parallelism()
        .map_or(2, |n| n.get())
        .clamp(2, 6);
    let n_shards = (active.len() / 8).clamp(2, max_threads);
    let nf = candidate_mask.len();
    let mut shard_masks = vec![vec![false; nf]; n_shards];
    for (idx, &fn_id) in active.iter().enumerate() {
        let round = idx / n_shards;
        let rem = idx % n_shards;
        let shard = if round.is_multiple_of(2) { rem } else { n_shards - 1 - rem };
        shard_masks[shard][fn_id] = true;
    }
    let results: Vec<std::sync::Mutex<Option<Result<select::MeasuredObjectText, String>>>> =
        (0..n_shards).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for (si, mask) in shard_masks.into_iter().enumerate() {
            let slot = &results[si];
            scope.spawn(move || {
                let mut emit = base_emit.clone();
                emit.emit_main = false;
                emit.compile_mask = Some(mask);
                let res = select::measure_aot_object_text(ibc_bytes, compile_opts, &emit);
                *slot.lock().unwrap() = Some(res);
            });
        }
    });
    let mut merged = select::MeasuredObjectText {
        fn_sizes: std::collections::BTreeMap::new(),
        other_text_bytes: 0,
        total_text_bytes: u64::MAX,
    };
    for slot in results {
        let m = slot.into_inner().unwrap().unwrap()?;
        merged.fn_sizes.extend(m.fn_sizes);
    }
    Ok(merged)
}

/// Plan selective AOT (with optional manifest + absolute `__TEXT` KiB cap), compile the
/// final standalone binary, and return the exact measured [`AotTextReport`].
///
/// @ref LLP 0005.006#1-selective-aot-cli-per-function-text-report--absolute-__text-cap — selective AOT build
pub fn compile_selective_aot_binary(
    ibc_bytes: &[u8],
    output: &Path,
    opts: &CompileAotOptions,
    manifest: Option<&SelectionManifest>,
    text_budget_kb: Option<u64>,
) -> Result<AotTextReport, String> {
    let base_emit = EmitOptions {
        trim_subsystems: opts.optimize_size,
        ..EmitOptions::default()
    };
    compile_selective_aot_binary_with_emit(ibc_bytes, output, opts, &base_emit, manifest, text_budget_kb)
}

/// Plan and compile selective AOT with custom base [`EmitOptions`] (e.g. offline PGO feedback).
pub fn compile_selective_aot_binary_with_emit(
    ibc_bytes: &[u8],
    output: &Path,
    opts: &CompileAotOptions,
    base_emit: &EmitOptions,
    manifest: Option<&SelectionManifest>,
    text_budget_kb: Option<u64>,
) -> Result<AotTextReport, String> {
    let report = plan_selective_aot(ibc_bytes, manifest, text_budget_kb, opts, base_emit)?;
    let emit_opts = EmitOptions {
        compile_mask: Some(report.compile_mask.clone()),
        ..base_emit.clone()
    };
    compile_aot_binary_with_emit(ibc_bytes, output, opts, &emit_opts)?;
    Ok(report)
}
