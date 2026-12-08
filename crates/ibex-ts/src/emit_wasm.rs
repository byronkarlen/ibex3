//! Zero-runtime freestanding WebAssembly (`.wasm`) backend (`LLP 0020.012`).
//!
//! Pipeline:
//!   `TypedIR` -> `dead_prune(ExportsOnly)` -> `IBX3101` freestanding fence check
//!   -> freestanding C11 (`#ifdef __wasm32__`) with pointer-normalized POD struct shims
//!      and overflow-safe `maxMemoryPages` linear-memory arena
//!   -> `clang --target=wasm32-unknown-unknown -O3 -nostdlib -fvisibility=hidden ...`
//!   -> `<stem>.wasm` + `<stem>.wasm.mjs` + `<stem>.wasm.d.ts` (zero libc, zero WASI).

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::dead_prune::{PruneRoots, prune_dead_items};
use crate::diag::{Diagnostic, Severity};
use crate::emit_c::{CEmitOptions, c_fn_symbol, c_fueled_fn_symbol, emit_c};
use crate::emit_c_contracts::c_pod_struct_name;
use crate::emit_c_rt::{c_export_ret_ty, c_ta_elem};
use crate::emit_wasm_js::{emit_wasm_dts, emit_wasm_mjs};
use crate::ir::*;
use crate::trap::module_needs_init_globals;
use crate::types::{Ty, TypeArena};

static WASM_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Options controlling `.wasm` emission (`LLP 0020.012`).
#[derive(Clone, Debug)]
pub struct WasmEmitOptions {
    pub contracts: ContractMode,
    /// `None` = auto-enable `-msimd128` iff the pruned module uses portable SIMD (`LLP 0020.013`).
    pub enable_simd: Option<bool>,
    pub symbol_prefix: String,
}

impl Default for WasmEmitOptions {
    fn default() -> Self {
        Self {
            contracts: ContractMode::Boundary,
            enable_simd: None,
            symbol_prefix: String::new(),
        }
    }
}

/// Output artifact paths produced by [`compile_wasm_module`].
#[derive(Clone, Debug)]
pub struct WasmBuildOutput {
    pub wasm_path: PathBuf,
    pub mjs_path: PathBuf,
    pub dts_path: PathBuf,
    pub uses_simd128: bool,
    pub transcendentals: WasmTranscendentals,
}

/// Exact set of non-`bit-exact` `MathOp` transcendentals imported on demand from `"env"`.
#[derive(Copy, Clone, Debug, Default, Eq, PartialEq)]
pub struct WasmTranscendentals {
    pub sin: bool,
    pub cos: bool,
    pub tan: bool,
    pub exp: bool,
    pub log: bool,
    pub pow: bool,
}

impl WasmTranscendentals {
    pub fn any(self) -> bool {
        self.sin || self.cos || self.tan || self.exp || self.log || self.pow
    }
}

/// Stateless `wasm32-unknown-unknown` Clang + `wasm-ld` toolchain descriptor (`LLP 0020.012 §6`).
#[derive(Clone, Debug)]
pub struct WasmToolchain {
    pub clang_path: PathBuf,
}

impl WasmToolchain {
    /// Probe candidate Clang binaries with a tiny freestanding `-nostdlib` compile+link check
    /// (zero process-wide mutable state).
    pub fn probe() -> Option<Self> {
        let mut candidates: Vec<PathBuf> = Vec::new();
        if let Ok(env_p) = std::env::var("IBEX_WASM_CLANG")
            && !env_p.is_empty()
        {
            candidates.push(PathBuf::from(env_p));
        }
        for fixed in [
            "/opt/homebrew/opt/llvm/bin/clang",
            "/usr/local/opt/llvm/bin/clang",
            "/usr/bin/clang",
        ] {
            let p = PathBuf::from(fixed);
            if p.is_file() && !candidates.contains(&p) {
                candidates.push(p);
            }
        }
        let path_clang = PathBuf::from("clang");
        if !candidates.contains(&path_clang) {
            candidates.push(path_clang);
        }

        let seq = WASM_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp_dir = std::env::temp_dir().join(format!("ibx_wasm_probe_{}_{}", std::process::id(), seq));
        let _ = std::fs::create_dir_all(&tmp_dir);
        let probe_c = tmp_dir.join("probe.c");
        let probe_wasm = tmp_dir.join("probe.wasm");
        let _ = std::fs::write(
            &probe_c,
            "#include <stdint.h>\n__attribute__((visibility(\"default\"))) int32_t p(int32_t x) { return x + 1; }\n",
        );

        let mut found = None;
        for cand in candidates {
            let ok = Command::new(&cand)
                .args([
                    "--target=wasm32-unknown-unknown",
                    "-O2",
                    "-nostdlib",
                    "-fvisibility=hidden",
                    "-mbulk-memory",
                    "-Wl,--no-entry",
                    "-Wl,--export-dynamic",
                    "-Wl,--stack-first",
                    "-Wl,-z,stack-size=1048576",
                ])
                .arg(&probe_c)
                .arg("-o")
                .arg(&probe_wasm)
                .output()
                .is_ok_and(|o| o.status.success() && probe_wasm.is_file());
            if ok {
                found = Some(Self { clang_path: cand });
                break;
            }
        }
        let _ = std::fs::remove_dir_all(&tmp_dir);
        found
    }
}

/// Prune `module` strictly to `ExportsOnly` roots and verify all `--target wasm` freestanding
/// fences (`IBX3101`), returning the pruned module ready for Wasm codegen.
pub fn prepare_wasm_module(
    module: &Module,
    opts: &WasmEmitOptions,
) -> Result<Module, Vec<Diagnostic>> {
    let mut pruned = module.clone();
    prune_dead_items(&mut pruned, PruneRoots::ExportsOnly);

    let mut diags: Vec<Diagnostic> = Vec::new();
    let push_err = |diags: &mut Vec<Diagnostic>, msg: String, why: &str, hint: &str| {
        diags.push(Diagnostic {
            code: "IBX3101",
            severity: Severity::Error,
            file: pruned.filename.clone(),
            line: 1,
            col: 1,
            message: msg,
            why: why.to_owned(),
            fix_hint: hint.to_owned(),
            edits: Vec::new(),
            origin: None,
        });
    };

    // 1. Reject runtime-allocating global initializers (which require `calloc` in `ibx_init_globals`).
    for g in &pruned.globals {
        if expr_allocates(&g.init) {
            push_err(
                &mut diags,
                format!("Global `{}` allocates at runtime and is forbidden under `--target wasm`", g.name),
                "Freestanding `--target wasm` compiles with `-nostdlib` and zero heap allocator (`LLP 0020.012 §3`).",
                "Replace with a static constant table (`i32Table`/`f64Table`/`bytes`) or pass a caller-owned `TypedArray`.",
            );
        }
    }

    // 2. Reject any remaining reachable `Stmt::Print` (`<stdio.h>` is unavailable under `-nostdlib`).
    for f in &pruned.functions {
        if stmts_use_print(&f.body) {
            push_err(
                &mut diags,
                format!("Function `{}` calls `print(...)`, which is forbidden under `--target wasm`", f.name),
                "Freestanding `--target wasm` links with `-nostdlib` and has no `<stdio.h>` stdout.",
                "Remove `print(...)` calls from exported kernels (keep debug logging in non-exported runners or JS callers).",
            );
        }
        if stmts_allocate(&f.body) {
            push_err(
                &mut diags,
                format!("Function `{}` allocates heap buffers and is forbidden under `--target wasm`", f.name),
                "Freestanding `--target wasm` kernels must be strictly `no-alloc` (`LLP 0020.012 §3`).",
                "Use caller-owned `TypedArray` parameters or fixed-size stack-promoted scratch arrays (`LLP 0020.014`).",
            );
        }
    }

    // 3. Reject allocating `old(buf)` contract snapshots only when `ContractMode::Check` emits `ensures`.
    // Under `ContractMode::Boundary`, `ensures` are erased and no heap snapshot is allocated (`LLP 0020.025 §5.2`).
    if opts.contracts == ContractMode::Check
        && crate::emit_c_old::module_uses_old_buf_snaps(&pruned)
    {
        push_err(
            &mut diags,
            "`old(buf)` buffer snapshots require heap allocation and are forbidden under `--target wasm` with active contracts".to_owned(),
            "Snapshots of caller buffers in `ensures(...)` use `malloc`/`free`, which are unavailable under `-nostdlib`.",
            "Compile with `--contracts=erase`, or express `ensures(...)` using scalar `old(...)` values.",
        );
    }

    // 4. Reject exported functions taking/returning unions, SIMD, or non-FFI types.
    for f in &pruned.functions {
        if !f.exported {
            continue;
        }
        for &pid in &f.params {
            let ty = f.locals[pid.0 as usize].ty;
            if matches!(ty, Ty::Union(_) | Ty::Simd(_) | Ty::ValueArray(_) | Ty::FixedArray(_, _)) {
                push_err(
                    &mut diags,
                    format!(
                        "Exported function `{}` has unsupported `--target wasm` parameter type `{}`",
                        f.name,
                        ty.display(&pruned.types)
                    ),
                    "Wasm exports accept scalars, `TypedArray`, `BytesView`/`StrSlice`, `SlabView`, and flat scalar POD `Value<T>` structs.",
                    "Pass flat scalars, `TypedArray`s, or scalar POD `Value<T>` structs across the export boundary.",
                );
            }
        }
        if matches!(
            f.ret_ty,
            Ty::Union(_) | Ty::Simd(_) | Ty::ValueArray(_) | Ty::FixedArray(_, _)
        ) {
            push_err(
                &mut diags,
                format!(
                    "Exported function `{}` has unsupported `--target wasm` return type `{}`",
                    f.name,
                    f.ret_ty.display(&pruned.types)
                ),
                "Wasm exports may return `void`, scalars, or flat scalar POD `Value<T>` structs.",
                "Write results into a caller-owned `TypedArray` or return a flat scalar POD struct.",
            );
        }
    }

    if !diags.is_empty() {
        return Err(diags);
    }
    Ok(pruned)
}

/// Scan the pruned module for the exact 6 non-`bit-exact` `MathOp` transcendentals.
pub fn scan_wasm_transcendentals(module: &Module) -> WasmTranscendentals {
    let mut t = WasmTranscendentals::default();
    for g in &module.globals {
        scan_expr_trans(&g.init, &mut t);
    }
    for f in &module.functions {
        scan_stmts_trans(&f.body, &mut t);
    }
    t
}

/// Emit freestanding `#ifdef __wasm32__` C11 source with on-demand transcendental macros,
/// overflow-safe `maxMemoryPages` arena, `ibx_wasm_init_globals`, and pointer-normalized POD shims.
pub fn emit_wasm_c(pruned: &Module, opts: &WasmEmitOptions) -> String {
    let trans = scan_wasm_transcendentals(pruned);
    let mut out = String::with_capacity(pruned.functions.len() * 1024 + 8192);
    out.push_str("#define IBX_C_EXPORT __attribute__((visibility(\"default\")))\n");
    if trans.sin {
        out.push_str("#define IBX_WASM_USE_SIN 1\n");
    }
    if trans.cos {
        out.push_str("#define IBX_WASM_USE_COS 1\n");
    }
    if trans.tan {
        out.push_str("#define IBX_WASM_USE_TAN 1\n");
    }
    if trans.exp {
        out.push_str("#define IBX_WASM_USE_EXP 1\n");
    }
    if trans.log {
        out.push_str("#define IBX_WASM_USE_LOG 1\n");
    }
    if trans.pow {
        out.push_str("#define IBX_WASM_USE_POW 1\n");
    }
    let c_opts = CEmitOptions {
        emit_main: false,
        symbol_prefix: opts.symbol_prefix.clone(),
        fast_build: false,
        ubsan: false,
        contracts: opts.contracts,
    };
    out.push_str(&emit_c(pruned, &c_opts));
    out.push_str(WASM_ARENA_RT_C);

    // Always emit `ibx_wasm_init_globals` (calls `ibx_init_globals` if present, else no-op IBX_OK).
    out.push_str("\nIBX_WASM_EXPORT uint32_t ibx_wasm_init_globals(const char **out_trap_msg) {\n");
    if module_needs_init_globals(pruned) {
        let pfx = &opts.symbol_prefix;
        let _ = writeln!(out, "    return {pfx}ibx_init_globals(out_trap_msg);");
    } else {
        out.push_str("    if (out_trap_msg) { *out_trap_msg = NULL; }\n    return IBX_OK;\n");
    }
    out.push_str("}\n");

    // Emit pointer-normalized `ibx_wasm_<fn>` and `ibx_wasm_fueled_<fn>` shims for any exported
    // function taking POD struct parameters (`LLP 0020.012 §4.2`).
    for f in &pruned.functions {
        if f.exported && fn_has_pod_struct_param(f) {
            emit_wasm_pod_shim(f, &pruned.types, &opts.symbol_prefix, false, &mut out);
            emit_wasm_pod_shim(f, &pruned.types, &opts.symbol_prefix, true, &mut out);
        }
    }
    out
}

/// Compile `module` into `<stem>.wasm`, `<stem>.wasm.mjs`, and `<stem>.wasm.d.ts` (`LLP 0020.012`).
pub fn compile_wasm_module(
    module: &Module,
    out_wasm: &Path,
    opts: &WasmEmitOptions,
) -> Result<WasmBuildOutput, String> {
    let pruned = prepare_wasm_module(module, opts)
        .map_err(|diags| crate::format_diagnostics_human(&diags))?;
    let tc = WasmToolchain::probe().ok_or_else(|| {
        "No freestanding `wasm32-unknown-unknown` Clang + `wasm-ld` toolchain found. Install LLVM (`brew install llvm`) or set `IBEX_WASM_CLANG`.".to_owned()
    })?;
    let uses_simd128 = opts
        .enable_simd
        .unwrap_or_else(|| crate::emit_c_simd::module_uses_simd(&pruned));
    let trans = scan_wasm_transcendentals(&pruned);
    let c_src = emit_wasm_c(&pruned, opts);

    let seq = WASM_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let tmp_c = std::env::temp_dir().join(format!("ibx_wasm_{}_{}.c", std::process::id(), seq));
    std::fs::write(&tmp_c, &c_src).map_err(|e| format!("write temp wasm C: {e}"))?;
    let needs_stack_check = pruned
        .functions
        .iter()
        .any(|f| f.exported && f.req.max_stack_bytes.is_some());
    let su_path = out_wasm.with_extension("su");
    if needs_stack_check {
        let _ = std::fs::remove_file(&su_path);
    }

    let mut cmd = Command::new(&tc.clang_path);
    cmd.args([
        "--target=wasm32-unknown-unknown",
        "-O3",
        "-nostdlib",
        "-fvisibility=hidden",
        "-ffp-contract=off",
        "-fno-fast-math",
        "-fno-math-errno",
        "-mbulk-memory",
    ]);
    if needs_stack_check {
        cmd.arg("-fstack-usage");
    }
    if uses_simd128 {
        cmd.arg("-msimd128");
    }
    cmd.args([
        "-Wl,--no-entry",
        "-Wl,--export-dynamic",
        "-Wl,--stack-first",
        "-Wl,-z,stack-size=1048576",
    ]);
    cmd.arg(&tmp_c).arg("-o").arg(out_wasm);

    let output = cmd
        .output()
        .map_err(|e| format!("failed to invoke `{}`: {e}", tc.clang_path.display()))?;
    let _ = std::fs::remove_file(&tmp_c);
    if !output.status.success() {
        let _ = std::fs::remove_file(&su_path);
        return Err(format!(
            "wasm32 clang link failed:\n{}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    if needs_stack_check {
        let alt_su = tmp_c.with_extension("su");
        let su_text = std::fs::read_to_string(&su_path)
            .or_else(|_| std::fs::read_to_string(&alt_su))
            .map_err(|e| format!("IBX2021: failed to read wasm32 clang -fstack-usage output: {e}"))?;
        let _ = std::fs::remove_file(&su_path);
        let _ = std::fs::remove_file(&alt_su);
        if let Err(err) =
            crate::stack_promote::verify_compiled_stack_usage(&pruned, &su_text, &opts.symbol_prefix)
        {
            let _ = std::fs::remove_file(out_wasm);
            return Err(err);
        }
    }

    let mjs_path = sibling_with_suffix(out_wasm, ".mjs");
    let dts_path = sibling_with_suffix(out_wasm, ".d.ts");
    let mjs = emit_wasm_mjs(&pruned, &opts.symbol_prefix, trans);
    let dts = emit_wasm_dts(&pruned);
    std::fs::write(&mjs_path, mjs)
        .map_err(|e| format!("write {}: {e}", mjs_path.display()))?;
    std::fs::write(&dts_path, dts)
        .map_err(|e| format!("write {}: {e}", dts_path.display()))?;

    Ok(WasmBuildOutput {
        wasm_path: out_wasm.to_path_buf(),
        mjs_path,
        dts_path,
        uses_simd128,
        transcendentals: trans,
    })
}

pub(crate) fn fn_has_pod_struct_param(f: &Function) -> bool {
    f.params
        .iter()
        .any(|&pid| matches!(f.locals[pid.0 as usize].ty, Ty::Struct(_)))
}

pub(crate) fn wasm_export_symbol(f: &Function, prefix: &str, fueled: bool) -> String {
    if fn_has_pod_struct_param(f) {
        let p = prefix.strip_prefix("ibx_").unwrap_or(prefix);
        if fueled {
            format!("ibx_wasm_fueled_{p}{}", f.name)
        } else {
            format!("ibx_wasm_{p}{}", f.name)
        }
    } else if fueled {
        c_fueled_fn_symbol(f, prefix)
    } else {
        c_fn_symbol(f, prefix)
    }
}

fn emit_wasm_pod_shim(
    f: &Function,
    types: &TypeArena,
    prefix: &str,
    fueled: bool,
    out: &mut String,
) {
    let wasm_sym = wasm_export_symbol(f, prefix, fueled);
    let target_sym = if fueled {
        c_fueled_fn_symbol(f, prefix)
    } else {
        c_fn_symbol(f, prefix)
    };
    let _ = write!(out, "\nIBX_WASM_EXPORT uint32_t {wasm_sym}(");
    let mut first = true;
    let mut call_args: Vec<String> = Vec::new();
    let mut null_checks: Vec<String> = Vec::new();
    for (idx, &pid) in f.params.iter().enumerate() {
        if !first {
            out.push_str(", ");
        }
        first = false;
        let p = &f.locals[pid.0 as usize];
        let is_written = f.written_params.get(idx).copied().unwrap_or(false);
        match p.ty {
            Ty::Bool => {
                let _ = write!(out, "uint8_t p_{idx}");
                call_args.push(format!("p_{idx}"));
            }
            Ty::I32 => {
                let _ = write!(out, "int32_t p_{idx}");
                call_args.push(format!("p_{idx}"));
            }
            Ty::U32 => {
                let _ = write!(out, "uint32_t p_{idx}");
                call_args.push(format!("p_{idx}"));
            }
            Ty::I53 | Ty::I64 => {
                let _ = write!(out, "int64_t p_{idx}");
                call_args.push(format!("p_{idx}"));
            }
            Ty::U64 => {
                let _ = write!(out, "uint64_t p_{idx}");
                call_args.push(format!("p_{idx}"));
            }
            Ty::F64 => {
                let _ = write!(out, "double p_{idx}");
                call_args.push(format!("p_{idx}"));
            }
            Ty::TypedArray(k) => {
                let c_elem = c_ta_elem(k);
                let qual = if is_written { "" } else { "const " };
                let _ = write!(out, "{qual}{c_elem} *p_{idx}_ptr, uint32_t p_{idx}_len");
                call_args.push(format!("p_{idx}_ptr"));
                call_args.push(format!("p_{idx}_len"));
            }
            Ty::BytesView | Ty::StrSlice | Ty::SlabView(_) => {
                let _ = write!(out, "const uint8_t *p_{idx}_ptr, uint32_t p_{idx}_len");
                call_args.push(format!("p_{idx}_ptr"));
                call_args.push(format!("p_{idx}_len"));
            }
            Ty::Struct(sid) => {
                let cname = c_pod_struct_name(&types.struct_def(sid).name, prefix);
                let _ = write!(out, "const {cname} *p_{idx}");
                null_checks.push(format!("p_{idx}"));
                call_args.push(format!("*p_{idx}"));
            }
            _ => {
                let _ = write!(out, "int32_t p_{idx}");
                call_args.push(format!("p_{idx}"));
            }
        }
    }
    if fueled {
        if !first {
            out.push_str(", ");
        }
        first = false;
        out.push_str("IbxBudget *ibx_budget");
        call_args.push("ibx_budget".to_owned());
    }
    if !matches!(f.ret_ty, Ty::Void | Ty::Error) {
        if !first {
            out.push_str(", ");
        }
        first = false;
        let rty = c_export_ret_ty(types, f.ret_ty, prefix);
        let _ = write!(out, "{rty} *out_result");
        call_args.push("out_result".to_owned());
    }
    if !first {
        out.push_str(", ");
    }
    out.push_str("const char **out_trap_msg) {\n");
    call_args.push("out_trap_msg".to_owned());
    for nc in null_checks {
        let _ = writeln!(
            out,
            "    if (!{nc}) {{ if (out_trap_msg) {{ *out_trap_msg = \"null struct argument\"; }} return IBX_TRAP_OTHER; }}"
        );
    }
    let _ = writeln!(out, "    return {target_sym}({});", call_args.join(", "));
    out.push_str("}\n");
}

fn sibling_with_suffix(wasm_path: &Path, suffix: &str) -> PathBuf {
    let mut s = wasm_path.as_os_str().to_os_string();
    s.push(suffix);
    PathBuf::from(s)
}

const WASM_ARENA_RT_C: &str = r#"
#ifdef __wasm32__
#define IBX_WASM_EXPORT __attribute__((visibility("default")))
extern unsigned char __heap_base;
static uint32_t ibx_wasm_inited = 0u;
static uint32_t ibx_wasm_max_pages = 4096u;
static uint32_t ibx_wasm_persist_cursor = 0u;
static uint32_t ibx_wasm_scratch_cursor = 0u;
static uint32_t ibx_wasm_init_pages = 0u;

static inline uint32_t ibx_wasm_heap_start(void) {
    uint32_t hb = (uint32_t)(uintptr_t)&__heap_base;
    if (hb < 16u) hb = 16u;
    return (hb + 15u) & ~15u;
}
static inline void ibx_wasm_ensure_init(void) {
    if (!ibx_wasm_inited) {
        ibx_wasm_inited = 1u;
        ibx_wasm_init_pages = (uint32_t)__builtin_wasm_memory_size(0);
        ibx_wasm_persist_cursor = ibx_wasm_heap_start();
        ibx_wasm_scratch_cursor = ibx_wasm_persist_cursor;
    }
}
static inline uint32_t ibx_wasm_ensure_end(uint64_t end_off) {
    if (end_off >= UINT64_C(0x100000000)) return 0u;
    uint32_t cur_pages = (uint32_t)__builtin_wasm_memory_size(0);
    uint64_t cur_bytes = (uint64_t)cur_pages << 16u;
    if (end_off <= cur_bytes) return 1u;
    uint64_t needed_pages64 = (end_off + UINT64_C(65535)) >> 16u;
    if (needed_pages64 > (uint64_t)ibx_wasm_max_pages) return 0u;
    uint32_t needed_pages = (uint32_t)needed_pages64;
    if (needed_pages <= cur_pages) return 1u;
    uint32_t delta = needed_pages - cur_pages;
    if (delta > ibx_wasm_max_pages || cur_pages > ibx_wasm_max_pages - delta) return 0u;
    size_t prev = __builtin_wasm_memory_grow(0, (size_t)delta);
    if (prev == (size_t)-1) return 0u;
    return 1u;
}

IBX_WASM_EXPORT uint32_t ibx_wasm_initial_pages(void) {
    ibx_wasm_ensure_init();
    return ibx_wasm_init_pages;
}
IBX_WASM_EXPORT uint32_t ibx_wasm_set_max_pages(uint32_t pages) {
    ibx_wasm_ensure_init();
    uint32_t cur = (uint32_t)__builtin_wasm_memory_size(0);
    if (pages < cur || pages > 65535u) return 0u;
    ibx_wasm_max_pages = pages;
    return 1u;
}
IBX_WASM_EXPORT uint32_t ibx_wasm_persist_mark(void) {
    ibx_wasm_ensure_init();
    return ibx_wasm_persist_cursor;
}
IBX_WASM_EXPORT void ibx_wasm_persist_free(uint32_t mark) {
    ibx_wasm_ensure_init();
    uint32_t hs = ibx_wasm_heap_start();
    if (mark < hs) mark = hs;
    if (mark > ibx_wasm_persist_cursor) return;
    ibx_wasm_persist_cursor = mark;
    ibx_wasm_scratch_cursor = mark;
}
IBX_WASM_EXPORT uint32_t ibx_wasm_persist_alloc(uint32_t bytes, uint32_t align) {
    ibx_wasm_ensure_init();
    if (align == 0u || (align & (align - 1u)) != 0u) align = 16u;
    uint64_t mask = (uint64_t)align - 1u;
    uint64_t ptr = ((uint64_t)ibx_wasm_persist_cursor + mask) & ~mask;
    uint64_t end = ptr + (uint64_t)bytes;
    if (!ibx_wasm_ensure_end(end)) return 0u;
    ibx_wasm_persist_cursor = (uint32_t)end;
    ibx_wasm_scratch_cursor = ibx_wasm_persist_cursor;
    return (uint32_t)ptr;
}
IBX_WASM_EXPORT uint32_t ibx_wasm_scratch_mark(void) {
    ibx_wasm_ensure_init();
    if (ibx_wasm_scratch_cursor < ibx_wasm_persist_cursor) {
        ibx_wasm_scratch_cursor = ibx_wasm_persist_cursor;
    }
    return ibx_wasm_scratch_cursor;
}
IBX_WASM_EXPORT void ibx_wasm_scratch_reset(uint32_t mark) {
    ibx_wasm_ensure_init();
    if (mark < ibx_wasm_persist_cursor) mark = ibx_wasm_persist_cursor;
    ibx_wasm_scratch_cursor = mark;
}
IBX_WASM_EXPORT uint32_t ibx_wasm_scratch_alloc(uint32_t bytes, uint32_t align) {
    ibx_wasm_ensure_init();
    if (ibx_wasm_scratch_cursor < ibx_wasm_persist_cursor) {
        ibx_wasm_scratch_cursor = ibx_wasm_persist_cursor;
    }
    if (align == 0u || (align & (align - 1u)) != 0u) align = 16u;
    uint64_t mask = (uint64_t)align - 1u;
    uint64_t ptr = ((uint64_t)ibx_wasm_scratch_cursor + mask) & ~mask;
    uint64_t end = ptr + (uint64_t)bytes;
    if (!ibx_wasm_ensure_end(end)) return 0u;
    ibx_wasm_scratch_cursor = (uint32_t)end;
    return (uint32_t)ptr;
}
#endif
"#;

fn stmts_use_print(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Print { .. } => return true,
            Stmt::If { then_body, else_body, .. } => {
                if stmts_use_print(then_body) || stmts_use_print(else_body) {
                    return true;
                }
            }
            Stmt::While { body, .. } => {
                if stmts_use_print(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if stmts_use_print(&cf.body) {
                    return true;
                }
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                if arms.iter().any(|a| stmts_use_print(&a.body)) || stmts_use_print(default_body) {
                    return true;
                }
            }
            Stmt::SwitchInt { arms, default_body, .. }
                if arms.iter().any(|(_, b)| stmts_use_print(b))
                    || stmts_use_print(default_body) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn stmts_allocate(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::ExprStmt { expr: e, .. }
            | Stmt::Fail { code: e, .. }
            | Stmt::Contract { cond: e, .. } => {
                if expr_allocates(e) {
                    return true;
                }
            }
            Stmt::Return { value: Some(e), .. } => {
                if expr_allocates(e) {
                    return true;
                }
            }
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                if expr_allocates(buf) || expr_allocates(index) || expr_allocates(value) {
                    return true;
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                if expr_allocates(cond) || stmts_allocate(then_body) || stmts_allocate(else_body) {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_allocates(cond) || stmts_allocate(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if expr_allocates(&cf.init) || expr_allocates(&cf.limit) || stmts_allocate(&cf.body)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                if arms.iter().any(|a| stmts_allocate(&a.body)) || stmts_allocate(default_body) {
                    return true;
                }
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. }
                if expr_allocates(scrutinee)
                    || arms.iter().any(|(_, b)| stmts_allocate(b))
                    || stmts_allocate(default_body) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

fn expr_allocates(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::NewTypedArray { stack_promoted, .. } => !stack_promoted,
        ExprKind::NewValueArray { .. } | ExprKind::ValueArrayPush { .. } => true,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. } => {
            expr_allocates(left) || expr_allocates(right)
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. } => expr_allocates(arg),
        ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. } => {
            expr_allocates(a) || expr_allocates(b) || expr_allocates(c)
        }
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. } => args.iter().any(expr_allocates),
        _ => false,
    }
}

fn scan_stmts_trans(stmts: &[Stmt], t: &mut WasmTranscendentals) {
    for s in stmts {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::ExprStmt { expr: e, .. }
            | Stmt::Fail { code: e, .. }
            | Stmt::Contract { cond: e, .. } => scan_expr_trans(e, t),
            Stmt::Return { value: Some(e), .. } => scan_expr_trans(e, t),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                scan_expr_trans(buf, t);
                scan_expr_trans(index, t);
                scan_expr_trans(value, t);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                scan_expr_trans(cond, t);
                scan_stmts_trans(then_body, t);
                scan_stmts_trans(else_body, t);
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_trans(cond, t);
                scan_stmts_trans(body, t);
            }
            Stmt::ForCounted(cf) => {
                scan_expr_trans(&cf.init, t);
                scan_expr_trans(&cf.limit, t);
                scan_stmts_trans(&cf.body, t);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    scan_stmts_trans(&a.body, t);
                }
                scan_stmts_trans(default_body, t);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                scan_expr_trans(scrutinee, t);
                for (_, b) in arms {
                    scan_stmts_trans(b, t);
                }
                scan_stmts_trans(default_body, t);
            }
            _ => {}
        }
    }
}

fn scan_expr_trans(e: &Expr, t: &mut WasmTranscendentals) {
    match &e.kind {
        ExprKind::Math { op, args } => {
            match op {
                MathOp::Sin => t.sin = true,
                MathOp::Cos => t.cos = true,
                MathOp::Tan => t.tan = true,
                MathOp::Exp => t.exp = true,
                MathOp::Log => t.log = true,
                MathOp::Pow => t.pow = true,
                _ => {}
            }
            for a in args {
                scan_expr_trans(a, t);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            scan_expr_trans(left, t);
            scan_expr_trans(right, t);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. } => scan_expr_trans(arg, t),
        ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. } => {
            scan_expr_trans(a, t);
            scan_expr_trans(b, t);
            scan_expr_trans(c, t);
        }
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. } => {
            for a in args {
                scan_expr_trans(a, t);
            }
        }
        _ => {}
    }
}
