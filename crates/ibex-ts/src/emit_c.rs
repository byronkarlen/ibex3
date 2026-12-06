//! Strict ISO C11 (`-std=c11 -pedantic-errors`) code generator for Ibex TS (`TypedIR -> C11`).
//!
//! Uses Option A explicit `uint32_t` status propagation (`LLP 0017.003`):
//! - Zero `exit()`, zero `setjmp`/`longjmp`, zero GNU statement expressions, zero global mutable state,
//! - Flat, `const`-correct exported C11 ABI (`emit_flat_export_sig`) with null/overflow/overlap/slab guards,
//! - Codegen-enforced `bounds-eliminated` (`T0`) loops with zero per-iteration checks and `restrict` fast paths,
//! - Compiled with `-ffp-contract=off -fno-fast-math` for IEEE-754 parity.
//!
//! @ref LLP 0017.003#2-non-aborting-trap-abi-explicit-iso-c11-status-propagation — Option A C11 codegen

use std::fmt::Write as _;

use crate::emit_c_expr::{write_c_byte_string, write_const_table_elems};
use crate::emit_c_rt::{
    IBX_KERNEL_H, c_scalar_ty, emit_flat_export_sig, emit_flat_fueled_export_sig,
    emit_standalone_main,
};
use crate::ir::*;
use crate::trap::{IBX_MAX_RECURSION_DEPTH, compute_recursive_fns, module_needs_init_globals};
use crate::types::*;

#[derive(Clone, Debug)]
pub struct CEmitOptions {
    /// Emit standalone `int main(int argc, char **argv)` harness.
    pub emit_main: bool,
    /// Prefix for exported C/Rust/Swift/JNI FFI symbols (default: `""` -> `ibx_` prefix).
    pub symbol_prefix: String,
    /// Enable `-O1` fast compile vs `-O3 -ffp-contract=off -fno-fast-math`.
    pub fast_build: bool,
    /// Enable Clang UBSan/ASan sanitizers.
    pub ubsan: bool,
}

impl Default for CEmitOptions {
    fn default() -> Self {
        Self {
            emit_main: true,
            symbol_prefix: String::new(),
            fast_build: false,
            ubsan: false,
        }
    }
}

/// Emit a complete standalone or embeddable strict ISO C11 translation unit from `TypedIR`.
pub fn emit_c(module: &Module, opts: &CEmitOptions) -> String {
    let recursive_fns = compute_recursive_fns(module);
    let mut out = String::with_capacity(module.functions.len() * 1024 + 8192);
    out.push_str(IBX_KERNEL_H);
    if !opts.emit_main && module_uses_print(module) {
        out.push_str("#include <stdio.h>\n");
    }
    out.push('\n');

    emit_type_defs(module, &mut out);
    emit_globals(module, &mut out);
    emit_fn_prototypes(module, opts, &recursive_fns, &mut out);

    for func in &module.functions {
        let mut fe = FnCEmitter {
            module,
            func,
            opts,
            recursive_fns: &recursive_fns,
            out: &mut out,
            indent: 1,
            ptr_aliases: Vec::new(),
            slab_aliases: Vec::new(),
            tmp_counter: 0,
        };
        fe.emit_impl_fn();
        if func.exported {
            fe.emit_export_wrapper(false);
            if !opts.emit_main {
                fe.emit_export_wrapper(true);
            }
        }
    }

    if opts.emit_main {
        emit_standalone_main(module, opts, &recursive_fns, &mut out);
    }
    out
}

fn module_uses_print(module: &Module) -> bool {
    module.functions.iter().any(|f| stmts_use_print(&f.body))
}

fn stmts_use_print(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Print { .. } => return true,
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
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
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_use_print(&a.body)) || stmts_use_print(default_body) {
                    return true;
                }
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } if arms.iter().any(|(_, b)| stmts_use_print(b)) || stmts_use_print(default_body) => {
                return true;
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn write_c_type(types: &TypeArena, ty: Ty, out: &mut String) {
    match ty {
        Ty::Void | Ty::Error => out.push_str("void"),
        Ty::Bool => out.push_str("uint8_t"),
        Ty::I32 => out.push_str("int32_t"),
        Ty::U32 => out.push_str("uint32_t"),
        Ty::F64 => out.push_str("double"),
        Ty::Struct(id) => {
            out.push_str("IbxS_");
            out.push_str(&types.struct_def(id).name);
        }
        Ty::Union(id) => {
            out.push_str("IbxU_");
            out.push_str(&types.union_def(id).name);
        }
        Ty::TypedArray(k) => out.push_str(k.c_arr_type()),
        Ty::ValueArray(ValueElem::Struct(id)) => {
            out.push_str("IbxVA_");
            out.push_str(&types.struct_def(id).name);
        }
        Ty::ValueArray(ValueElem::Union(id)) => {
            out.push_str("IbxVA_U_");
            out.push_str(&types.union_def(id).name);
        }
        Ty::SlabView(_) => out.push_str("IbxSlabView"),
        Ty::BytesView | Ty::StrSlice => out.push_str("IbxBytesView"),
        Ty::Fn(_) => out.push_str("void"),
    }
}

pub(crate) fn c_type(types: &TypeArena, ty: Ty) -> String {
    let mut s = String::with_capacity(16);
    write_c_type(types, ty, &mut s);
    s
}

fn emit_type_defs(module: &Module, out: &mut String) {
    let mut emitted_s = vec![false; module.types.structs.len()];
    let mut emitted_u = vec![false; module.types.unions.len()];
    let total = emitted_s.len() + emitted_u.len();
    for _ in 0..=total {
        let mut progress = false;
        for (idx, s) in module.types.structs.iter().enumerate() {
            if emitted_s[idx] {
                continue;
            }
            let ready = s.fields.iter().all(|f| match f.ty {
                Ty::Struct(d) => emitted_s[d.0 as usize],
                Ty::Union(d) => emitted_u[d.0 as usize],
                _ => true,
            });
            if ready {
                let _ = writeln!(out, "typedef struct {{");
                if s.fields.is_empty() {
                    let _ = writeln!(out, "    uint8_t dummy;");
                }
                for f in &s.fields {
                    let _ = writeln!(out, "    {} f_{};", c_type(&module.types, f.ty), f.name);
                }
                let _ = writeln!(out, "}} IbxS_{};\n", s.name);
                emitted_s[idx] = true;
                progress = true;
            }
        }
        for (idx, u) in module.types.unions.iter().enumerate() {
            if emitted_u[idx] {
                continue;
            }
            let ready = u.arms.iter().all(|a| emitted_s[a.struct_id.0 as usize]);
            if ready {
                let _ = writeln!(out, "typedef struct {{");
                let _ = writeln!(out, "    int32_t kind;");
                let _ = writeln!(out, "    union {{");
                for a in &u.arms {
                    let arm_s = module.types.struct_def(a.struct_id);
                    let _ = writeln!(out, "        IbxS_{} arm_{};", arm_s.name, a.tag);
                }
                let _ = writeln!(out, "    }} u;");
                let _ = writeln!(out, "}} IbxU_{};\n", u.name);
                emitted_u[idx] = true;
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }

    // ValueArray<T> definitions + non-aborting status-returning helpers (standalone CLI only).
    for s in &module.types.structs {
        let name = &s.name;
        let _ = writeln!(
            out,
            "typedef struct {{ IbxS_{name} *ptr; uint32_t len; uint32_t cap; }} IbxVA_{name};"
        );
        let _ = writeln!(
            out,
            "IBX_INLINE uint32_t ibx_new_va_{name}(int32_t cap, IbxVA_{name} *out, const char **ibx_msg) {{\n    if (cap < 0) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"negative ValueArray cap\");\n    uint32_t c = cap > 0 ? (uint32_t)cap : 0u;\n    if ((uint64_t)c > (uint64_t)SIZE_MAX / sizeof(IbxS_{name})) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    IbxS_{name} *p = c ? (IbxS_{name} *)malloc((size_t)c * sizeof(IbxS_{name})) : NULL;\n    if (c && !p) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    *out = (IbxVA_{name}){{ p, 0u, c }};\n    return IBX_OK;\n}}"
        );
        let _ = writeln!(
            out,
            "IBX_INLINE uint32_t ibx_push_va_{name}(IbxVA_{name} *a, IbxS_{name} v, uint32_t *out, const char **ibx_msg) {{\n    if (a->len >= a->cap) {{\n        if (a->cap > 0x7fffffffu) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        uint32_t nc = a->cap ? a->cap * 2u : 16u;\n        if ((uint64_t)nc > (uint64_t)SIZE_MAX / sizeof(IbxS_{name})) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        IbxS_{name} *np = (IbxS_{name} *)realloc(a->ptr, (size_t)nc * sizeof(IbxS_{name}));\n        if (!np) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        a->ptr = np;\n        a->cap = nc;\n    }}\n    a->ptr[a->len++] = v;\n    *out = a->len;\n    return IBX_OK;\n}}\n"
        );
    }
    for u in &module.types.unions {
        let name = &u.name;
        let _ = writeln!(
            out,
            "typedef struct {{ IbxU_{name} *ptr; uint32_t len; uint32_t cap; }} IbxVA_U_{name};"
        );
        let _ = writeln!(
            out,
            "IBX_INLINE uint32_t ibx_new_va_u_{name}(int32_t cap, IbxVA_U_{name} *out, const char **ibx_msg) {{\n    if (cap < 0) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"negative ValueArray cap\");\n    uint32_t c = cap > 0 ? (uint32_t)cap : 0u;\n    if ((uint64_t)c > (uint64_t)SIZE_MAX / sizeof(IbxU_{name})) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    IbxU_{name} *p = c ? (IbxU_{name} *)malloc((size_t)c * sizeof(IbxU_{name})) : NULL;\n    if (c && !p) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n    *out = (IbxVA_U_{name}){{ p, 0u, c }};\n    return IBX_OK;\n}}"
        );
        let _ = writeln!(
            out,
            "IBX_INLINE uint32_t ibx_push_va_u_{name}(IbxVA_U_{name} *a, IbxU_{name} v, uint32_t *out, const char **ibx_msg) {{\n    if (a->len >= a->cap) {{\n        if (a->cap > 0x7fffffffu) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        uint32_t nc = a->cap ? a->cap * 2u : 16u;\n        if ((uint64_t)nc > (uint64_t)SIZE_MAX / sizeof(IbxU_{name})) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        IbxU_{name} *np = (IbxU_{name} *)realloc(a->ptr, (size_t)nc * sizeof(IbxU_{name}));\n        if (!np) IBX_RET_TRAP(IBX_TRAP_ALLOC, \"oom\");\n        a->ptr = np;\n        a->cap = nc;\n    }}\n    a->ptr[a->len++] = v;\n    *out = a->len;\n    return IBX_OK;\n}}\n"
        );
    }
}

fn emit_globals(module: &Module, out: &mut String) {
    if module.globals.is_empty() {
        return;
    }
    for g in &module.globals {
        match &g.init.kind {
            ExprKind::ConstTable(data) => {
                let kind = data.ta_kind();
                let len = match data {
                    ConstTableData::F64(v) => v.len(),
                    ConstTableData::F32(v) => v.len(),
                    ConstTableData::I32(v) => v.len(),
                    ConstTableData::U32(v) => v.len(),
                    ConstTableData::U8(v) => v.len(),
                };
                let _ = write!(out, "static {} g_{}_data[] = {{ ", kind.c_elem(), g.name);
                write_const_table_elems(data, out);
                let _ = writeln!(out, " }};");
                let _ = writeln!(
                    out,
                    "IBX_CONST {} g_{} = {{ g_{}_data, {}u }};",
                    kind.c_arr_type(),
                    g.name,
                    g.name,
                    len
                );
            }
            ExprKind::BytesLit(bytes) => {
                let _ = write!(out, "IBX_CONST IbxBytesView g_{} = {{ (const uint8_t *)", g.name);
                write_c_byte_string(bytes, out);
                let _ = writeln!(out, ", {}u }};", bytes.len());
            }
            ExprKind::LitI32(v) if g.is_const => {
                if *v == i32::MIN {
                    let _ = writeln!(out, "IBX_CONST int32_t g_{} = (-2147483647 - 1);", g.name);
                } else {
                    let _ = writeln!(out, "IBX_CONST int32_t g_{} = {v};", g.name);
                }
            }
            ExprKind::LitU32(v) if g.is_const => {
                let _ = writeln!(out, "IBX_CONST uint32_t g_{} = {v}u;", g.name);
            }
            ExprKind::LitF64(v) if g.is_const && v.is_finite() => {
                let s = format!("{v:?}");
                if s.contains('.') || s.contains('e') || s.contains('E') {
                    let _ = writeln!(out, "IBX_CONST double g_{} = {s};", g.name);
                } else {
                    let _ = writeln!(out, "IBX_CONST double g_{} = {s}.0;", g.name);
                }
            }
            ExprKind::LitBool(b) if g.is_const => {
                let _ = writeln!(
                    out,
                    "IBX_CONST uint8_t g_{} = {}u;",
                    g.name,
                    if *b { 1 } else { 0 }
                );
            }
            _ => {
                let _ = writeln!(out, "static {} g_{};", c_type(&module.types, g.ty), g.name);
            }
        }
    }
    out.push('\n');
}

pub(crate) fn c_fn_symbol(f: &Function, prefix: &str) -> String {
    if f.exported {
        let p = if prefix.is_empty() { "ibx_" } else { prefix };
        format!("{p}{}", f.name)
    } else {
        format!("ibx_impl_{}_{}", f.id.0, f.name)
    }
}

pub(crate) fn c_fueled_fn_symbol(f: &Function, prefix: &str) -> String {
    let p = prefix.strip_prefix("ibx_").unwrap_or(prefix);
    format!("ibx_fueled_{p}{}", f.name)
}

pub(crate) fn c_impl_symbol(f: &Function) -> String {
    format!("ibx_impl_{}_{}", f.id.0, f.name)
}

fn emit_impl_signature(
    module: &Module,
    f: &Function,
    is_recursive: bool,
    out: &mut String,
) {
    let sym = c_impl_symbol(f);
    let _ = write!(out, "IBX_FN uint32_t {sym}(");
    let mut first = true;
    for &pid in &f.params {
        if !first {
            out.push_str(", ");
        }
        first = false;
        let p = &f.locals[pid.0 as usize];
        write_c_type(&module.types, p.ty, out);
        let _ = write!(out, " l_{}", pid.0);
    }
    if is_recursive {
        if !first {
            out.push_str(", ");
        }
        first = false;
        out.push_str("uint32_t ibx_depth");
    }
    if !first {
        out.push_str(", ");
    }
    out.push_str("IbxBudget *ibx_budget");
    if !matches!(f.ret_ty, Ty::Void | Ty::Error) {
        out.push_str(", ");
        write_c_type(&module.types, f.ret_ty, out);
        out.push_str(" *ibx_out");
    }
    out.push_str(", const char **ibx_msg)");
}

fn emit_fn_prototypes(
    module: &Module,
    opts: &CEmitOptions,
    recursive_fns: &[bool],
    out: &mut String,
) {
    for f in &module.functions {
        let is_rec = recursive_fns.get(f.id.0 as usize).copied().unwrap_or(false);
        emit_impl_signature(module, f, is_rec, out);
        out.push_str(";\n");
    }
    for f in &module.functions {
        if f.exported {
            emit_flat_export_sig(f, &opts.symbol_prefix, false, out);
            out.push_str(";\n");
            if !opts.emit_main {
                emit_flat_fueled_export_sig(f, &opts.symbol_prefix, out);
                out.push_str(";\n");
            }
        }
    }
    out.push('\n');

    if module_needs_init_globals(module) {
        let pfx = if opts.symbol_prefix.is_empty() {
            "ibx_"
        } else {
            &opts.symbol_prefix
        };
        let _ = writeln!(out, "uint32_t {pfx}init_globals(const char **ibx_msg) {{");
        out.push_str("    IbxBudget *ibx_budget = NULL;\n");
        out.push_str("    (void)ibx_budget;\n");
        out.push_str("    (void)ibx_msg;\n");
        let dummy_fn = Function {
            id: FnId(0),
            name: "init_globals".into(),
            sym: SymId(0),
            exported: false,
            params: Vec::new(),
            ret_ty: Ty::Void,
            locals: Vec::new(),
            body: Vec::new(),
            req: CertReq::default(),
            entry_exclusivity_pairs: Vec::new(),
            written_params: Vec::new(),
            span: 0,
        };
        let mut fe = FnCEmitter {
            module,
            func: &dummy_fn,
            opts,
            recursive_fns,
            out,
            indent: 1,
            ptr_aliases: Vec::new(),
            slab_aliases: Vec::new(),
            tmp_counter: 0,
        };
        for g in &module.globals {
            if matches!(
                g.init.kind,
                ExprKind::ConstTable(_)
                    | ExprKind::BytesLit(_)
                    | ExprKind::LitI32(_)
                    | ExprKind::LitU32(_)
                    | ExprKind::LitBool(_)
            ) || matches!(g.init.kind, ExprKind::LitF64(v) if v.is_finite())
            {
                continue;
            }
            let val = fe.eval_expr(&g.init);
            fe.write_indent();
            let _ = writeln!(fe.out, "g_{} = {val};", g.name);
        }
        fe.out.push_str("    return IBX_OK;\n}\n\n");
    }
}

pub(crate) struct FnCEmitter<'a> {
    pub(crate) module: &'a Module,
    pub(crate) func: &'a Function,
    pub(crate) opts: &'a CEmitOptions,
    pub(crate) recursive_fns: &'a [bool],
    pub(crate) out: &'a mut String,
    pub(crate) indent: usize,
    pub(crate) ptr_aliases: Vec<(BufRef, String)>,
    pub(crate) slab_aliases: Vec<(BufRef, String, String, String, String)>,
    pub(crate) tmp_counter: u32,
}

impl<'a> FnCEmitter<'a> {
    pub(crate) fn lookup_ptr_alias(&self, b: BufRef) -> Option<&str> {
        self.ptr_aliases
            .iter()
            .rev()
            .find(|(k, _)| *k == b)
            .map(|(_, v)| v.as_str())
    }

    pub(crate) fn lookup_slab_alias(&self, b: BufRef) -> Option<(&str, &str, &str, &str)> {
        self.slab_aliases
            .iter()
            .rev()
            .find(|(k, _, _, _, _)| *k == b)
            .map(|(_, r, d, p, pl)| (r.as_str(), d.as_str(), p.as_str(), pl.as_str()))
    }

    pub(crate) fn write_indent(&mut self) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
    }

    pub(crate) fn fresh(&mut self, prefix: &str) -> String {
        self.tmp_counter += 1;
        format!("ibx_t_{prefix}_{}", self.tmp_counter)
    }

    pub(crate) fn is_fn_recursive(&self, id: FnId) -> bool {
        self.recursive_fns
            .get(id.0 as usize)
            .copied()
            .unwrap_or(false)
    }

    fn emit_impl_fn(&mut self) {
        let is_rec = self.is_fn_recursive(self.func.id);
        emit_impl_signature(self.module, self.func, is_rec, self.out);
        self.out.push_str(" {\n");
        self.out.push_str("    (void)ibx_budget;\n");
        self.out.push_str("    (void)ibx_msg;\n");
        if is_rec {
            let _ = writeln!(
                self.out,
                "    if (ibx_depth >= {IBX_MAX_RECURSION_DEPTH}u) IBX_RET_TRAP(IBX_TRAP_STACK, \"stack depth exceeded\");"
            );
        }
        // Enforce `&mut` entry exclusivity on internal calls to exported functions too (matches JS!).
        for &(a, b) in &self.func.entry_exclusivity_pairs {
            self.emit_impl_disjoint_guard(a, b);
        }
        self.emit_stmts(&self.func.body);
        if !matches!(self.func.body.last(), Some(Stmt::Return { .. })) {
            self.out.push_str("    return IBX_OK;\n");
        }
        self.out.push_str("}\n\n");
    }

    fn emit_impl_disjoint_guard(&mut self, a: LocalId, b: LocalId) {
        let a_ty = self.func.locals[a.0 as usize].ty;
        let b_ty = self.func.locals[b.0 as usize].ty;
        let ae = format!("l_{}", a.0);
        let be = format!("l_{}", b.0);
        let (ap, ab) = impl_buf_ptr_bytes(a_ty, &ae);
        let (bp, bb) = impl_buf_ptr_bytes(b_ty, &be);
        let st = self.fresh("st");
        let _ = writeln!(
            self.out,
            "    {{ uint32_t {st} = ibx_check_disjoint({ap}, {ab}, {bp}, {bb}, ibx_msg); if ({st} != IBX_OK) return {st}; }}"
        );
        if matches!(b_ty, Ty::SlabView(_)) {
            let _ = writeln!(
                self.out,
                "    {{ uint32_t {st} = ibx_check_disjoint({ap}, {ab}, {be}.dir, (uint64_t){be}.len * 24u, ibx_msg); if ({st} != IBX_OK) return {st}; }}"
            );
            let _ = writeln!(
                self.out,
                "    {{ uint32_t {st} = ibx_check_disjoint({ap}, {ab}, {be}.pool, (uint64_t){be}.pool_len, ibx_msg); if ({st} != IBX_OK) return {st}; }}"
            );
        }
        if matches!(a_ty, Ty::SlabView(_)) {
            let _ = writeln!(
                self.out,
                "    {{ uint32_t {st} = ibx_check_disjoint({ae}.dir, (uint64_t){ae}.len * 24u, {bp}, {bb}, ibx_msg); if ({st} != IBX_OK) return {st}; }}"
            );
            let _ = writeln!(
                self.out,
                "    {{ uint32_t {st} = ibx_check_disjoint({ae}.pool, (uint64_t){ae}.pool_len, {bp}, {bb}, ibx_msg); if ({st} != IBX_OK) return {st}; }}"
            );
        }
    }

    /// Emit the flat public C11 export wrapper (`LLP 0017.003 §2.4`):
    /// validates `out_result`, buffer null/overflow, `SlabView` headers, entry exclusivity
    /// (including `SlabView` full raw range and output-slot disjointness), calls `ibx_impl_*`,
    /// and writes `*out_result` ONLY upon `IBX_OK`.
    fn emit_export_wrapper(&mut self, fueled: bool) {
        let f = self.func;
        if fueled {
            emit_flat_fueled_export_sig(f, &self.opts.symbol_prefix, self.out);
        } else {
            emit_flat_export_sig(f, &self.opts.symbol_prefix, false, self.out);
        }
        self.out.push_str(" {\n");
        let has_ret = !matches!(f.ret_ty, Ty::Void | Ty::Error);
        self.out.push_str("    const char *ibx_err = NULL;\n");
        self.out.push_str("    uint32_t ibx_st = IBX_OK;\n");
        self.out.push_str("    (void)ibx_err;\n");
        self.out.push_str("    (void)ibx_st;\n");
        if fueled {
            self.out.push_str(
                "    if (ibx_budget) { ibx_st = ibx_budget_charge(ibx_budget, 1u, &ibx_err); if (IBX_UNLIKELY(ibx_st != IBX_OK)) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; } }\n",
            );
        }

        if has_ret {
            self.out.push_str("    if (!out_result) {\n");
            self.out.push_str("        if (out_trap_msg) { *out_trap_msg = \"null out_result\"; }\n");
            self.out.push_str("        return IBX_TRAP_OTHER;\n");
            self.out.push_str("    }\n");
            // Ensure out_result and out_trap_msg do not overlap each other (pass NULL msg ptr so *out_result is untouched).
            self.out.push_str("    if (out_trap_msg) {\n");
            self.out.push_str("        ibx_st = ibx_check_disjoint(out_result, sizeof(*out_result), out_trap_msg, sizeof(*out_trap_msg), NULL);\n");
            self.out.push_str("        if (ibx_st != IBX_OK) { return ibx_st; }\n");
            self.out.push_str("    }\n");
        }

        // Validate every buffer parameter & construct internal views/slabs.
        let mut impl_args = Vec::with_capacity(f.params.len() + 3);
        let mut buf_ranges: Vec<(usize, String, u32, bool)> = Vec::new();
        for (idx, &pid) in f.params.iter().enumerate() {
            let p = &f.locals[pid.0 as usize];
            let is_written = f.written_params.get(idx).copied().unwrap_or(false);
            match p.ty {
                Ty::Bool | Ty::I32 | Ty::U32 | Ty::F64 => {
                    impl_args.push(format!("p_{idx}"));
                }
                Ty::TypedArray(k) => {
                    let es = k.elem_size();
                    let cname = k.c_arr_type();
                    let celem = k.c_elem();
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_buf(p_{idx}_ptr, p_{idx}_len, {es}u, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                    let ptr_cast = if is_written {
                        format!("p_{idx}_ptr")
                    } else {
                        format!("({celem} *)(uintptr_t)p_{idx}_ptr")
                    };
                    let _ = writeln!(
                        self.out,
                        "    {cname} a_{idx} = {{ p_{idx}_len == 0u ? NULL : {ptr_cast}, p_{idx}_len }};"
                    );
                    buf_ranges.push((idx, format!("p_{idx}_ptr"), es, is_written));
                    impl_args.push(format!("a_{idx}"));
                }
                Ty::BytesView | Ty::StrSlice => {
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_buf(p_{idx}_ptr, p_{idx}_len, 1u, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                    let _ = writeln!(
                        self.out,
                        "    IbxBytesView a_{idx} = {{ p_{idx}_len == 0u ? NULL : p_{idx}_ptr, p_{idx}_len }};"
                    );
                    buf_ranges.push((idx, format!("p_{idx}_ptr"), 1u32, false));
                    impl_args.push(format!("a_{idx}"));
                }
                Ty::SlabView(sid) => {
                    let stride = self.module.types.struct_def(sid).slab_stride.unwrap_or(8);
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_buf(p_{idx}_ptr, p_{idx}_len, 1u, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                    let _ = writeln!(self.out, "    IbxSlabView a_{idx};");
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_slab_open(p_{idx}_ptr, p_{idx}_len, {stride}u, &a_{idx}, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                    // Full raw byte range [p_ptr, p_ptr + p_len) is checked for overlap against all written buffers!
                    buf_ranges.push((idx, format!("p_{idx}_ptr"), 1u32, false));
                    impl_args.push(format!("a_{idx}"));
                }
                _ => {
                    impl_args.push(format!("p_{idx}"));
                }
            }
        }

        // Check entry exclusivity for every (written, other) buffer pair (including full SlabView byte range)
        // plus output-slot disjointness against every writable buffer.
        for i in 0..buf_ranges.len() {
            let (idx_a, ref ptr_a, es_a, written_a) = buf_ranges[i];
            if written_a {
                // Disjoint from out_trap_msg (check first with NULL msg ptr so we never corrupt caller's trap slot).
                let _ = writeln!(
                    self.out,
                    "    if (out_trap_msg) {{ ibx_st = ibx_check_disjoint({ptr_a}, (uint64_t)p_{idx_a}_len * {es_a}u, out_trap_msg, sizeof(*out_trap_msg), NULL); if (ibx_st != IBX_OK) {{ return ibx_st; }} }}"
                );
                if has_ret {
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_disjoint({ptr_a}, (uint64_t)p_{idx_a}_len * {es_a}u, out_result, sizeof(*out_result), &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                }
                if fueled {
                    let _ = writeln!(
                        self.out,
                        "    if (ibx_budget) {{ ibx_st = ibx_check_disjoint({ptr_a}, (uint64_t)p_{idx_a}_len * {es_a}u, ibx_budget, sizeof(*ibx_budget), &ibx_err); if (ibx_st != IBX_OK) {{ if (out_trap_msg) {{ *out_trap_msg = ibx_err; }} return ibx_st; }} }}"
                    );
                }
            }
            for (idx_b, ptr_b, es_b, written_b) in buf_ranges.iter().skip(i + 1) {
                if written_a || *written_b {
                    let _ = writeln!(
                        self.out,
                        "    ibx_st = ibx_check_disjoint({ptr_a}, (uint64_t)p_{idx_a}_len * {es_a}u, {ptr_b}, (uint64_t)p_{idx_b}_len * {es_b}u, &ibx_err);"
                    );
                    self.out.push_str(
                        "    if (ibx_st != IBX_OK) { if (out_trap_msg) { *out_trap_msg = ibx_err; } return ibx_st; }\n",
                    );
                }
            }
        }

        if self.is_fn_recursive(f.id) {
            impl_args.push("0u".to_owned());
        }
        impl_args.push(if fueled { "ibx_budget" } else { "NULL" }.to_owned());
        if has_ret {
            let rty = c_scalar_ty(f.ret_ty);
            let _ = writeln!(self.out, "    {rty} ibx_res = 0;");
            impl_args.push("&ibx_res".to_owned());
        }
        impl_args.push("&ibx_err".to_owned());

        let impl_sym = c_impl_symbol(f);
        let _ = writeln!(self.out, "    ibx_st = {impl_sym}({});", impl_args.join(", "));
        self.out.push_str("    if (ibx_st != IBX_OK) {\n");
        self.out.push_str("        if (out_trap_msg) { *out_trap_msg = ibx_err; }\n");
        self.out.push_str("        return ibx_st;\n");
        self.out.push_str("    }\n");
        if has_ret {
            self.out.push_str("    *out_result = ibx_res;\n");
        }
        self.out.push_str("    if (out_trap_msg) { *out_trap_msg = NULL; }\n");
        self.out.push_str("    return IBX_OK;\n");
        self.out.push_str("}\n\n");
    }

    pub(crate) fn buf_c_expr(&self, b: BufRef) -> String {
        match b {
            BufRef::Local(l) => format!("l_{}", l.0),
            BufRef::Global(g) => format!("g_{}", self.module.globals[g.0 as usize].name),
        }
    }

    pub(crate) fn buf_ty(&self, b: BufRef) -> Ty {
        match b {
            BufRef::Local(l) => self.func.locals[l.0 as usize].ty,
            BufRef::Global(g) => self.module.globals[g.0 as usize].ty,
        }
    }

    fn emit_stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.emit_stmt(s);
        }
    }

    fn emit_stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let { local, init, .. } => {
                let ty = self.func.locals[local.0 as usize].ty;
                let rhs = self.eval_expr(init);
                self.write_indent();
                write_c_type(&self.module.types, ty, self.out);
                let _ = writeln!(self.out, " l_{} = {rhs};", local.0);
            }
            Stmt::Assign { local, value, .. } => {
                let rhs = self.eval_expr(value);
                self.write_indent();
                let _ = writeln!(self.out, "l_{} = {rhs};", local.0);
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                self.emit_index_assign(buf, index, value, *unchecked);
            }
            Stmt::BinaryWrite {
                kind,
                buf,
                offset,
                value,
                ..
            } => {
                let helper = kind.c_write_helper();
                let b_val = self.eval_expr_for_lhs(buf, &[offset, value]);
                let o_val = self.eval_expr_for_lhs(offset, &[value]);
                let v_val = self.eval_expr(value);
                let o_cast = if offset.ty == Ty::U32 {
                    format!("(int64_t)(uint32_t)({o_val})")
                } else {
                    format!("(int64_t)({o_val})")
                };
                let st = self.fresh("st");
                self.write_indent();
                let _ = writeln!(
                    self.out,
                    "uint32_t {st} = {helper}(({b_val}).ptr, ({b_val}).len, {o_cast}, {v_val}, ibx_msg);"
                );
                self.write_indent();
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({st} != IBX_OK)) return {st};");
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                let c_val = self.eval_expr(cond);
                self.write_indent();
                let _ = writeln!(self.out, "if (({c_val}) != 0) {{");
                self.indent += 1;
                self.emit_stmts(then_body);
                self.indent -= 1;
                if else_body.is_empty() {
                    self.write_indent();
                    self.out.push_str("}\n");
                } else {
                    self.write_indent();
                    self.out.push_str("} else {\n");
                    self.indent += 1;
                    self.emit_stmts(else_body);
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                }
            }
            Stmt::While { cond, body, .. } => {
                if crate::emit_c_expr::expr_may_trap_or_call(cond) {
                    self.write_indent();
                    self.out.push_str("for (;;) {\n");
                    self.indent += 1;
                    self.emit_loop_fuel_tick();
                    let c_val = self.eval_expr(cond);
                    self.write_indent();
                    let _ = writeln!(self.out, "if (({c_val}) == 0) break;");
                    self.emit_stmts(body);
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                } else {
                    let c_val = self.eval_expr(cond);
                    self.write_indent();
                    let _ = writeln!(self.out, "while (({c_val}) != 0) {{");
                    self.indent += 1;
                    self.emit_loop_fuel_tick();
                    self.emit_stmts(body);
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                }
            }
            Stmt::ForCounted(cf) => {
                self.emit_counted_for(cf);
            }
            Stmt::SwitchUnion {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                self.write_indent();
                let _ = writeln!(self.out, "switch (l_{}.kind) {{", scrutinee.0);
                self.indent += 1;
                for arm in arms {
                    self.write_indent();
                    let _ = writeln!(self.out, "case {}: {{", arm.tag);
                    self.indent += 1;
                    self.emit_stmts(&arm.body);
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                }
                if !default_body.is_empty() {
                    self.write_indent();
                    self.out.push_str("default: {\n");
                    self.indent += 1;
                    self.emit_stmts(default_body);
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                let s_val = self.eval_expr(scrutinee);
                self.write_indent();
                let _ = writeln!(self.out, "switch ({s_val}) {{");
                self.indent += 1;
                for (tag, body) in arms {
                    self.write_indent();
                    let _ = writeln!(self.out, "case {tag}: {{");
                    self.indent += 1;
                    self.emit_stmts(body);
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                }
                if !default_body.is_empty() {
                    self.write_indent();
                    self.out.push_str("default: {\n");
                    self.indent += 1;
                    self.emit_stmts(default_body);
                    self.indent -= 1;
                    self.write_indent();
                    self.out.push_str("}\n");
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    let r_val = self.eval_expr(v);
                    self.write_indent();
                    let _ = writeln!(self.out, "*ibx_out = {r_val};");
                }
                self.write_indent();
                self.out.push_str("return IBX_OK;\n");
            }
            Stmt::Break { .. } => {
                self.write_indent();
                self.out.push_str("break;\n");
            }
            Stmt::Continue { .. } => {
                self.write_indent();
                self.out.push_str("continue;\n");
            }
            Stmt::ExprStmt { expr, .. } => {
                let val = self.eval_expr(expr);
                if !val.is_empty() && !matches!(expr.ty, Ty::Void | Ty::Error) {
                    self.write_indent();
                    let _ = writeln!(self.out, "(void)({val});");
                }
            }
            Stmt::Print { args, .. } => {
                let vals: Vec<String> = args.iter().map(|a| self.eval_expr(a)).collect();
                self.write_indent();
                for (idx, (a, v)) in args.iter().zip(vals.iter()).enumerate() {
                    if idx > 0 {
                        self.out.push_str("putchar(' '); ");
                    }
                    match a.ty {
                        Ty::F64 => {
                            let _ = write!(self.out, "printf(\"%.17g\", {v}); ");
                        }
                        Ty::I32 => {
                            let _ = write!(self.out, "printf(\"%d\", {v}); ");
                        }
                        Ty::U32 => {
                            let _ = write!(self.out, "printf(\"%u\", {v}); ");
                        }
                        Ty::Bool => {
                            let _ = write!(self.out, "fputs(({v}) ? \"true\" : \"false\", stdout); ");
                        }
                        _ => {
                            self.out.push_str("fputs(\"[value]\", stdout); ");
                        }
                    }
                }
                self.out.push_str("putchar('\\n');\n");
            }
        }
    }

    fn emit_counted_for(&mut self, cf: &CountedFor) {
        let init_var = self.fresh("init");
        let lim_var = self.fresh("lim");
        let iv_c = c_type(&self.module.types, cf.iv_ty);
        self.write_indent();
        self.out.push_str("{\n");
        self.indent += 1;

        let init_expr = self.eval_expr(&cf.init);
        self.write_indent();
        let _ = writeln!(self.out, "const {iv_c} {init_var} = {init_expr};");

        let lim_expr = self.eval_expr(&cf.limit);
        self.write_indent();
        let _ = writeln!(self.out, "const {iv_c} {lim_var} = {lim_expr};");

        // Emit ONE hoisted pre-loop bounds guard per certified hoisted buffer (matching emit_js.rs identically).
        for (idx, &bref) in cf.cert.hoisted_bufs.iter().enumerate() {
            let max_off = cf.cert.hoisted_max_off.get(idx).copied().unwrap_or(0);
            let be = self.buf_c_expr(bref);
            if cf.step > 0 {
                let need_guard = cf.limit_buf != Some(bref) || cf.inclusive || max_off > 0;
                if need_guard {
                    let extra = (max_off as u64) + u64::from(cf.inclusive);
                    let run_cond = if cf.inclusive {
                        format!("{init_var} <= {lim_var}")
                    } else {
                        format!("{init_var} < {lim_var}")
                    };
                    self.write_indent();
                    if cf.iv_ty == Ty::U32 {
                        let _ = writeln!(
                            self.out,
                            "if ({run_cond} && ((uint64_t){lim_var} + {extra}u) > (uint64_t){be}.len) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"bounds\");"
                        );
                    } else if max_off > 0 {
                        let _ = writeln!(
                            self.out,
                            "if ({run_cond} && ({lim_var} < 0 || ((uint64_t)(uint32_t){lim_var} + {extra}u) > (uint64_t){be}.len || ((uint64_t)(uint32_t){lim_var} + {extra}u) > 2147483647u)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"bounds\");"
                        );
                    } else {
                        let _ = writeln!(
                            self.out,
                            "if ({run_cond} && ({lim_var} < 0 || ((uint64_t)(uint32_t){lim_var} + {extra}u) > (uint64_t){be}.len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"bounds\");"
                        );
                    }
                }
            } else {
                let run_cond = if cf.inclusive {
                    format!("{init_var} >= {lim_var}")
                } else {
                    format!("{init_var} > {lim_var}")
                };
                let extra = 1u64 + (max_off as u64);
                self.write_indent();
                if max_off > 0 {
                    let _ = writeln!(
                        self.out,
                        "if ({run_cond} && ({init_var} < 0 || ((uint64_t)(uint32_t){init_var} + {extra}u) > (uint64_t){be}.len || ((uint64_t)(uint32_t){init_var} + {extra}u) > 2147483647u)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"bounds\");"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "if ({run_cond} && ({init_var} < 0 || ((uint64_t)(uint32_t){init_var} + 1u) > (uint64_t){be}.len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"bounds\");"
                    );
                }
            }
        }

        // Runtime `disjoint-buffers` overlap branch using safe `uintptr_t` byte arithmetic (zero NULL+0 UB!).
        let has_alias_branch =
            !cf.cert.alias_guard_pairs.is_empty() && !cf.cert.restrict_bufs.is_empty();
        if has_alias_branch {
            self.write_indent();
            self.out.push_str("if (");
            for (idx, &(a, b)) in cf.cert.alias_guard_pairs.iter().enumerate() {
                if idx > 0 {
                    self.out.push_str(" && ");
                }
                let ae = self.buf_c_expr(a);
                let be = self.buf_c_expr(b);
                let (as_u, ae_u) = self.buf_uptr_range(a, &ae);
                let (bs_u, be_u) = self.buf_uptr_range(b, &be);
                let _ = write!(
                    self.out,
                    "({ae}.len == 0u || {be}.len == 0u || ({ae_u}) <= ({bs_u}) || ({be_u}) <= ({as_u}))"
                );
            }
            self.out.push_str(") {\n");
            self.indent += 1;
            self.emit_counted_for_inner(cf, &init_var, &lim_var, true);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("} else {\n");
            self.indent += 1;
            self.emit_counted_for_inner(cf, &init_var, &lim_var, false);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
        } else {
            let use_restrict = cf.cert.disjoint_buffers;
            self.emit_counted_for_inner(cf, &init_var, &lim_var, use_restrict);
        }

        self.indent -= 1;
        self.write_indent();
        self.out.push_str("}\n");
    }

    fn buf_uptr_range(&self, b: BufRef, expr: &str) -> (String, String) {
        match self.buf_ty(b) {
            Ty::SlabView(_) => (
                format!("(uintptr_t)({expr}.rows)"),
                format!("((uintptr_t)({expr}.rows) + (uintptr_t)(size_t){expr}.len * (uintptr_t)(size_t){expr}.stride)"),
            ),
            Ty::TypedArray(k) => (
                format!("(uintptr_t)({expr}.ptr)"),
                format!("((uintptr_t)({expr}.ptr) + (uintptr_t)(size_t){expr}.len * {}u)", k.elem_size()),
            ),
            Ty::ValueArray(ValueElem::Struct(sid)) => {
                let sname = &self.module.types.struct_def(sid).name;
                (
                    format!("(uintptr_t)({expr}.ptr)"),
                    format!("((uintptr_t)({expr}.ptr) + (uintptr_t)(size_t){expr}.len * sizeof(IbxS_{sname}))"),
                )
            }
            Ty::ValueArray(ValueElem::Union(uid)) => {
                let uname = &self.module.types.union_def(uid).name;
                (
                    format!("(uintptr_t)({expr}.ptr)"),
                    format!("((uintptr_t)({expr}.ptr) + (uintptr_t)(size_t){expr}.len * sizeof(IbxU_{uname}))"),
                )
            }
            _ => (
                format!("(uintptr_t)({expr}.ptr)"),
                format!("((uintptr_t)({expr}.ptr) + (uintptr_t)(size_t){expr}.len)"),
            ),
        }
    }

    fn emit_counted_for_inner(
        &mut self,
        cf: &CountedFor,
        init_var: &str,
        lim_var: &str,
        use_restrict: bool,
    ) {
        let saved_ptrs_len = self.ptr_aliases.len();
        let saved_slabs_len = self.slab_aliases.len();

        for &bref in &cf.cert.hoisted_bufs {
            let be = self.buf_c_expr(bref);
            let restr = if use_restrict { " restrict" } else { "" };
            match self.buf_ty(bref) {
                Ty::TypedArray(k) => {
                    let pname = self.fresh("p");
                    self.write_indent();
                    let _ = writeln!(self.out, "{} *{restr} {pname} = {be}.ptr;", k.c_elem());
                    self.ptr_aliases.push((bref, pname));
                }
                Ty::ValueArray(ValueElem::Struct(sid)) => {
                    let sname = &self.module.types.struct_def(sid).name;
                    let pname = self.fresh("vp");
                    self.write_indent();
                    let _ = writeln!(self.out, "IbxS_{sname} *{restr} {pname} = {be}.ptr;");
                    self.ptr_aliases.push((bref, pname));
                }
                Ty::ValueArray(ValueElem::Union(uid)) => {
                    let uname = &self.module.types.union_def(uid).name;
                    let pname = self.fresh("up");
                    self.write_indent();
                    let _ = writeln!(self.out, "IbxU_{uname} *{restr} {pname} = {be}.ptr;");
                    self.ptr_aliases.push((bref, pname));
                }
                Ty::BytesView | Ty::StrSlice => {
                    let pname = self.fresh("bp");
                    self.write_indent();
                    let _ = writeln!(self.out, "const uint8_t *{restr} {pname} = {be}.ptr;");
                    self.ptr_aliases.push((bref, pname));
                }
                Ty::SlabView(_) => {
                    let rname = self.fresh("srows");
                    let dname = self.fresh("sdir");
                    let pname = self.fresh("spool");
                    let plname = self.fresh("splen");
                    self.write_indent();
                    let _ = writeln!(self.out, "const uint8_t *{restr} {rname} = {be}.rows;");
                    self.write_indent();
                    let _ = writeln!(self.out, "const uint8_t *{restr} {dname} = {be}.dir;");
                    self.write_indent();
                    let _ = writeln!(self.out, "const uint8_t *{restr} {pname} = {be}.pool;");
                    self.write_indent();
                    let _ = writeln!(self.out, "const uint32_t {plname} = {be}.pool_len;");
                    self.write_indent();
                    let _ = writeln!(self.out, "(void){rname}; (void){dname}; (void){pname}; (void){plname};");
                    self.slab_aliases.push((bref, rname, dname, pname, plname));
                }
                _ => {}
            }
        }

        let leaf_hoistable = cf.cert.bounds_eliminated
            && cf.cert.no_alloc
            && cf.step.abs() == 1
            && !stmts_may_trap_or_break(&cf.body);
        let cmp = if cf.step > 0 {
            if cf.inclusive { "<=" } else { "<" }
        } else if cf.inclusive {
            ">="
        } else {
            ">"
        };
        let iv_c = c_type(&self.module.types, cf.iv_ty);
        if leaf_hoistable {
            let body_ops = count_body_ops(&cf.body).max(1);
            let chunk_iters = (65_536u64 / body_ops).max(1);
            let trip = self.fresh("trip");
            let trip_expr = if cf.step > 0 {
                let inc = u64::from(cf.inclusive);
                format!(
                    "({init_var} {cmp} {lim_var}) ? ((uint64_t)((int64_t){lim_var} - (int64_t){init_var}) + {inc}u) : 0u"
                )
            } else {
                let inc = u64::from(cf.inclusive);
                format!(
                    "({init_var} {cmp} {lim_var}) ? ((uint64_t)((int64_t){init_var} - (int64_t){lim_var}) + {inc}u) : 0u"
                )
            };
            self.write_indent();
            let _ = writeln!(self.out, "if (!ibx_budget || !ibx_budget->refill) {{");
            self.indent += 1;
            self.write_indent();
            let _ = writeln!(self.out, "if (ibx_budget) {{");
            self.indent += 1;
            self.write_indent();
            let _ = writeln!(self.out, "uint64_t {trip} = {trip_expr};");
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if ({trip} > 0u) {{ uint64_t _ibx_cost = ({trip} > (UINT64_MAX / {body_ops}u)) ? UINT64_MAX : ({trip} * {body_ops}u); uint32_t _fst = ibx_budget_charge(ibx_budget, _ibx_cost, ibx_msg); if (IBX_UNLIKELY(_fst != IBX_OK)) return _fst; }}"
            );
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
            if use_restrict && cf.cert.disjoint_buffers {
                self.out.push_str("#ifdef __clang__\n#pragma clang loop vectorize(enable)\n#endif\n");
            }
            self.emit_for_loop_range(cf, &iv_c, init_var, lim_var, cmp, false);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("} else {\n");
            self.indent += 1;
            let cur = self.fresh("cur");
            let rem = self.fresh("rem");
            let ch_c = self.fresh("ch");
            self.write_indent();
            let _ = writeln!(self.out, "uint64_t {rem} = {trip_expr};");
            self.write_indent();
            let _ = writeln!(self.out, "int64_t {cur} = (int64_t){init_var};");
            self.write_indent();
            let _ = writeln!(self.out, "while ({rem} > 0u) {{");
            self.indent += 1;
            self.write_indent();
            let _ = writeln!(
                self.out,
                "uint64_t {ch_c} = {rem} > {chunk_iters}u ? {chunk_iters}u : {rem};"
            );
            self.write_indent();
            let _ = writeln!(
                self.out,
                "uint32_t _fst = ibx_budget_charge(ibx_budget, {ch_c} * {body_ops}u, ibx_msg); if (IBX_UNLIKELY(_fst != IBX_OK)) return _fst;"
            );
            let ci = self.fresh("ci");
            self.write_indent();
            if use_restrict && cf.cert.disjoint_buffers {
                self.out.push_str("#ifdef __clang__\n#pragma clang loop vectorize(enable)\n#endif\n");
                self.write_indent();
            }
            let _ = writeln!(self.out, "for (uint64_t {ci} = 0u; {ci} < {ch_c}; {ci}++) {{");
            self.indent += 1;
            self.write_indent();
            if cf.step > 0 {
                let _ = writeln!(
                    self.out,
                    "{iv_c} l_{} = ({iv_c})({cur} + (int64_t){ci});",
                    cf.iv.0
                );
            } else {
                let _ = writeln!(
                    self.out,
                    "{iv_c} l_{} = ({iv_c})({cur} - (int64_t){ci});",
                    cf.iv.0
                );
            }
            self.emit_stmts(&cf.body);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
            self.write_indent();
            if cf.step > 0 {
                let _ = writeln!(self.out, "{cur} += (int64_t){ch_c};");
            } else {
                let _ = writeln!(self.out, "{cur} -= (int64_t){ch_c};");
            }
            self.write_indent();
            let _ = writeln!(self.out, "{rem} -= {ch_c};");
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
        } else {
            self.emit_for_loop_range(cf, &iv_c, init_var, lim_var, cmp, true);
        }

        self.ptr_aliases.truncate(saved_ptrs_len);
        self.slab_aliases.truncate(saved_slabs_len);
    }

    fn emit_loop_fuel_tick(&mut self) {
        self.write_indent();
        self.out.push_str(
            "if (ibx_budget) { uint32_t _fst = ibx_budget_charge(ibx_budget, 1u, ibx_msg); if (IBX_UNLIKELY(_fst != IBX_OK)) return _fst; }\n",
        );
    }

    fn emit_for_loop_range(
        &mut self,
        cf: &CountedFor,
        iv_c: &str,
        start_expr: &str,
        end_expr: &str,
        cmp: &str,
        per_iter_tick: bool,
    ) {
        self.write_indent();
        if cf.step > 0 {
            let _ = writeln!(
                self.out,
                "for ({iv_c} l_{} = {start_expr}; l_{} {cmp} {end_expr}; l_{} += {}) {{",
                cf.iv.0, cf.iv.0, cf.iv.0, cf.step
            );
        } else {
            let _ = writeln!(
                self.out,
                "for ({iv_c} l_{} = {start_expr}; l_{} {cmp} {end_expr}; l_{} -= {}) {{",
                cf.iv.0, cf.iv.0, cf.iv.0, -cf.step
            );
        }
        self.indent += 1;
        if per_iter_tick {
            self.emit_loop_fuel_tick();
        }
        self.emit_stmts(&cf.body);
        self.indent -= 1;
        self.write_indent();
        self.out.push_str("}\n");
    }

    fn emit_index_assign(&mut self, buf: &Expr, index: &Expr, value: &Expr, unchecked: bool) {
        let bref = match buf.kind {
            ExprKind::Local(l) => Some(BufRef::Local(l)),
            ExprKind::Global(g) => Some(BufRef::Global(g)),
            _ => None,
        };
        if unchecked
            && let Some(br) = bref
            && let Some(pname) = self.lookup_ptr_alias(br).map(str::to_owned)
        {
            let i_val = self.eval_expr_for_lhs(index, &[value]);
            let v_val = self.eval_typed_store_rhs(buf.ty, value);
            self.write_indent();
            let _ = writeln!(self.out, "{pname}[{i_val}] = {v_val};");
            return;
        }
        // Checked dynamic index write (left-to-right: buf, index, value, then bounds check + store).
        let b_val = self.eval_expr_for_lhs(buf, &[index, value]);
        let i_val = self.eval_expr_for_lhs(index, &[value]);
        let v_val = self.eval_typed_store_rhs(buf.ty, value);
        let iv = self.fresh("idx");
        self.write_indent();
        let _ = writeln!(
            self.out,
            "{} {iv} = {i_val};",
            c_type(&self.module.types, index.ty)
        );
        if !unchecked {
            self.write_indent();
            if index.ty == Ty::I32 {
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY({iv} < 0 || (uint32_t){iv} >= ({b_val}).len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
                );
            } else {
                let _ = writeln!(
                    self.out,
                    "if (IBX_UNLIKELY({iv} >= ({b_val}).len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");"
                );
            }
        }
        self.write_indent();
        let _ = writeln!(self.out, "({b_val}).ptr[(uint32_t){iv}] = {v_val};");
    }

    fn eval_typed_store_rhs(&mut self, buf_ty: Ty, value: &Expr) -> String {
        let v = self.eval_expr(value);
        match buf_ty {
            Ty::TypedArray(TaKind::F32) => format!("(float)({v})"),
            Ty::TypedArray(TaKind::I16) => format!("(int16_t)({v})"),
            Ty::TypedArray(TaKind::U16) => format!("(uint16_t)({v})"),
            Ty::TypedArray(TaKind::I8) => format!("(int8_t)({v})"),
            Ty::TypedArray(TaKind::U8) => format!("(uint8_t)({v})"),
            _ => v,
        }
    }
}

fn stmts_may_trap_or_break(stmts: &[Stmt]) -> bool {
    use crate::emit_c_expr::expr_may_trap_or_call;
    for s in stmts {
        match s {
            Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Return { .. }
            | Stmt::Print { .. }
            | Stmt::BinaryWrite { .. } => {
                return true;
            }
            Stmt::Let { init, .. } => {
                if expr_may_trap_or_call(init) {
                    return true;
                }
            }
            Stmt::Assign { value, .. } => {
                if expr_may_trap_or_call(value) {
                    return true;
                }
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if !*unchecked
                    || expr_may_trap_or_call(buf)
                    || expr_may_trap_or_call(index)
                    || expr_may_trap_or_call(value)
                {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_may_trap_or_call(cond)
                    || stmts_may_trap_or_break(then_body)
                    || stmts_may_trap_or_break(else_body)
                {
                    return true;
                }
            }
            Stmt::While { .. } | Stmt::ForCounted(_) | Stmt::SwitchUnion { .. } | Stmt::SwitchInt { .. } => {
                return true;
            }
            Stmt::ExprStmt { expr, .. } => {
                if expr_may_trap_or_call(expr) {
                    return true;
                }
            }
        }
    }
    false
}

fn count_body_ops(stmts: &[Stmt]) -> u64 {
    let mut n = 0u64;
    for s in stmts {
        n = n.saturating_add(1);
        if let Stmt::If {
            then_body,
            else_body,
            ..
        } = s
        {
            n = n.saturating_add(count_body_ops(then_body).max(count_body_ops(else_body)));
        }
    }
    n.max(1)
}

fn impl_buf_ptr_bytes(ty: Ty, expr: &str) -> (String, String) {
    match ty {
        Ty::TypedArray(k) => (
            format!("{expr}.ptr"),
            format!("(uint64_t){expr}.len * {}u", k.elem_size()),
        ),
        Ty::BytesView | Ty::StrSlice => (format!("{expr}.ptr"), format!("(uint64_t){expr}.len")),
        Ty::SlabView(_) => (
            format!("{expr}.rows"),
            format!("(uint64_t){expr}.len * (uint64_t){expr}.stride"),
        ),
        _ => (format!("{expr}.ptr"), "0u".to_owned()),
    }
}
