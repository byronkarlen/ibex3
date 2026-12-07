//! Strict ISO C11 (`-std=c11 -pedantic-errors`) code generator for Ibex TS (`TypedIR -> C11`).
//!
//! Uses Option A explicit `uint32_t` status propagation (`LLP 0020.003`):
//! - Zero `exit()`, zero `setjmp`/`longjmp`, zero GNU statement expressions, zero global mutable state,
//! - Flat, `const`-correct exported C11 ABI (`emit_flat_export_sig`) with null/overflow/overlap/slab guards,
//! - Codegen-enforced `bounds-eliminated` (`T0`) loops with zero per-iteration checks and `restrict` fast paths,
//! - Compiled with `-ffp-contract=off -fno-fast-math` for IEEE-754 parity.
//!
//! @ref LLP 0020.003#2-non-aborting-trap-abi-explicit-iso-c11-status-propagation — Option A C11 codegen

use std::fmt::Write as _;

use crate::emit_c_contracts::{
    c_pod_struct_name, c_pod_union_name, c_pod_va_name, c_pod_va_u_name, emit_globals,
    emit_type_defs,
};
use crate::emit_c_old::{count_body_ops, impl_buf_ptr_bytes, stmts_may_trap_or_break};
use crate::emit_c_rt::{
    IBX_KERNEL_ALLOC_H, IBX_KERNEL_H, c_scalar_ty, emit_flat_export_sig,
    emit_flat_fueled_export_sig, emit_standalone_main,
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
    /// Specification contract execution mode (`Erase` default for release builds).
    pub contracts: ContractMode,
}

impl Default for CEmitOptions {
    fn default() -> Self {
        Self {
            emit_main: true,
            symbol_prefix: String::new(),
            fast_build: false,
            ubsan: false,
            contracts: ContractMode::Erase,
        }
    }
}

/// Emit a complete standalone or embeddable strict ISO C11 translation unit from `TypedIR`.
pub fn emit_c(module: &Module, opts: &CEmitOptions) -> String {
    let recursive_fns = compute_recursive_fns(module);
    let uses_alloc = crate::emit_c_expr::module_uses_alloc(module)
        || (opts.contracts == ContractMode::Check
            && crate::emit_c_old::module_uses_old_buf_snaps(module));
    let mut out = String::with_capacity(module.functions.len() * 1024 + 8192);
    out.push_str(IBX_KERNEL_H);
    if uses_alloc {
        out.push_str(IBX_KERNEL_ALLOC_H);
    }
    let uses_print = module_uses_print(module);
    let uses_print_f64 = module_uses_print_f64(module);
    let (uses_fmt_basic, uses_fmt_f64) = crate::emit_c_f64::module_uses_buf_format(module);
    if opts.emit_main || uses_print {
        out.push_str("#include <stdio.h>\n#include <stdlib.h>\n");
    }
    if uses_fmt_basic {
        out.push_str(crate::emit_c_f64::IBX_BUF_FORMAT_BASIC_H);
    }
    if uses_print_f64 || uses_fmt_f64 {
        out.push_str(crate::emit_c_f64::ibx_fmt_f64_h());
    }
    if uses_print_f64 {
        out.push_str(crate::emit_c_rt::IBX_PRINT_F64_H);
    }
    out.push('\n');

    emit_type_defs(module, &opts.symbol_prefix, uses_alloc, &mut out);
    emit_globals(module, &opts.symbol_prefix, &mut out);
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
            old_snapshots: Vec::new(),
            old_param_snaps: Vec::new(),
            owned_va_ptrs: Vec::new(),
            va_temp_slots: Vec::new(),
            in_old_eval: false,
            cur_result_var: None,
            while_measures: Vec::new(),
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
    module.functions.iter().any(|f| stmts_use_print(&f.body, false))
}

fn module_uses_print_f64(module: &Module) -> bool {
    module.functions.iter().any(|f| stmts_use_print(&f.body, true))
}

fn stmts_use_print(stmts: &[Stmt], f64_only: bool) -> bool {
    for s in stmts {
        match s {
            Stmt::Print { args, .. } if !f64_only || args.iter().any(|a| a.ty == Ty::F64) => {
                return true;
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                if stmts_use_print(then_body, f64_only) || stmts_use_print(else_body, f64_only) {
                    return true;
                }
            }
            Stmt::While { body, .. } => {
                if stmts_use_print(body, f64_only) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if stmts_use_print(&cf.body, f64_only) {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_use_print(&a.body, f64_only))
                    || stmts_use_print(default_body, f64_only)
                {
                    return true;
                }
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } if arms.iter().any(|(_, b)| stmts_use_print(b, f64_only))
                || stmts_use_print(default_body, f64_only) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn write_c_type(types: &TypeArena, ty: Ty, prefix: &str, out: &mut String) {
    match ty {
        Ty::Void | Ty::Error => out.push_str("void"),
        Ty::Bool => out.push_str("uint8_t"),
        Ty::I32 => out.push_str("int32_t"),
        Ty::U32 => out.push_str("uint32_t"),
        Ty::I53 => out.push_str("int64_t"),
        Ty::F64 => out.push_str("double"),
        Ty::Struct(id) => out.push_str(&c_pod_struct_name(&types.struct_def(id).name, prefix)),
        Ty::Union(id) => out.push_str(&c_pod_union_name(&types.union_def(id).name, prefix)),
        Ty::TypedArray(k) => out.push_str(k.c_arr_type()),
        Ty::ValueArray(ValueElem::Struct(id)) => {
            out.push_str(&c_pod_va_name(&types.struct_def(id).name, prefix));
        }
        Ty::ValueArray(ValueElem::Union(id)) => {
            out.push_str(&c_pod_va_u_name(&types.union_def(id).name, prefix));
        }
        Ty::SlabView(_) => out.push_str("IbxSlabView"),
        Ty::BytesView | Ty::StrSlice => out.push_str("IbxBytesView"),
        Ty::Fn(_) => out.push_str("void"),
    }
}

pub(crate) fn c_type(types: &TypeArena, ty: Ty, prefix: &str) -> String {
    let mut s = String::with_capacity(16);
    write_c_type(types, ty, prefix, &mut s);
    s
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

pub(crate) fn emit_impl_signature(
    module: &Module,
    f: &Function,
    prefix: &str,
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
        write_c_type(&module.types, p.ty, prefix, out);
        if matches!(p.ty, Ty::ValueArray(_)) {
            let _ = write!(out, " *l_{}", pid.0);
        } else {
            let _ = write!(out, " l_{}", pid.0);
        }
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
        write_c_type(&module.types, f.ret_ty, prefix, out);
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
        emit_impl_signature(module, f, &opts.symbol_prefix, is_rec, out);
        out.push_str(";\n");
    }
    for f in &module.functions {
        if f.exported {
            emit_flat_export_sig(f, &module.types, &opts.symbol_prefix, false, out);
            out.push_str(";\n");
            if !opts.emit_main {
                emit_flat_fueled_export_sig(f, &module.types, &opts.symbol_prefix, out);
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
            ret_range: None,
            ret_brand: None,
            body_open_brace_end: 0,
            locals: Vec::new(),
            body: Vec::new(),
            req: CertReq::default(),
            entry_exclusivity_pairs: Vec::new(),
            guaranteed_disjoint_pairs: Vec::new(),
            written_params: Vec::new(),
            unchecked_depends_on_requires: false,
            is_monomorph_clone: false,
            is_synthetic_cb: false,
            source_template_sym: None,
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
            old_snapshots: Vec::new(),
            old_param_snaps: Vec::new(),
            owned_va_ptrs: Vec::new(),
            va_temp_slots: Vec::new(),
            in_old_eval: false,
            cur_result_var: None,
            while_measures: Vec::new(),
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
    pub(crate) old_snapshots: Vec<(usize, String)>,
    pub(crate) old_param_snaps: Vec<(LocalId, String)>,
    pub(crate) owned_va_ptrs: Vec<LocalId>,
    pub(crate) va_temp_slots: Vec<(usize, Ty)>,
    pub(crate) in_old_eval: bool,
    pub(crate) cur_result_var: Option<String>,
    pub(crate) while_measures: Vec<(String, String)>,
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
        let mut req_prefix = 0usize;
        while req_prefix < self.func.body.len() {
            match &self.func.body[req_prefix] {
                Stmt::Contract {
                    kind: ContractKind::Requires | ContractKind::Ensures,
                    ..
                } => req_prefix += 1,
                _ => break,
            }
        }
        let targets = if self.opts.contracts == ContractMode::Check {
            crate::emit_c_old::collect_old_snapshot_targets(self.func)
        } else {
            crate::emit_c_old::OldSnapTargets::default()
        };
        let owned_vas: Vec<LocalId> = self
            .func
            .locals
            .iter()
            .enumerate()
            .filter_map(|(idx, l)| {
                (!l.is_param && matches!(l.ty, Ty::ValueArray(_))).then_some(LocalId(idx as u32))
            })
            .collect();
        let va_temps = crate::emit_c_old::collect_unnamed_va_temps(self.func);
        if !targets.is_empty() || !owned_vas.is_empty() || !va_temps.is_empty() {
            self.emit_impl_fn_with_old_snaps(&targets, &owned_vas, &va_temps, req_prefix);
            return;
        }
        let is_rec = self.is_fn_recursive(self.func.id);
        emit_impl_signature(
            self.module,
            self.func,
            &self.opts.symbol_prefix,
            is_rec,
            self.out,
        );
        self.out.push_str(" {\n");
        self.out.push_str("    (void)ibx_budget;\n");
        self.out.push_str("    (void)ibx_msg;\n");
        for &pid in &self.func.params {
            let _ = writeln!(self.out, "    (void)l_{};", pid.0);
        }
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
        // Emit leading `requires(...)` checks BEFORE `old(...)` snapshots so invalid inputs trap
        // on `requires` rather than trapping while evaluating `old(buf[0])`!
        for stmt in &self.func.body[..req_prefix] {
            if let Stmt::Contract {
                kind: ContractKind::Requires,
                cond,
                label,
                ..
            } = stmt
            {
                self.emit_contract_stmt(ContractKind::Requires, cond, label.as_deref());
            }
        }
        self.emit_fn_contract_entry();
        self.emit_stmts(&self.func.body[req_prefix..]);
        if !matches!(self.func.body.last(), Some(Stmt::Return { .. })) {
            self.emit_fn_contract_ensures(None);
            self.out.push_str("    return IBX_OK;\n");
        }
        self.out.push_str("}\n\n");
    }

    pub(crate) fn emit_impl_disjoint_guard(&mut self, a: LocalId, b: LocalId) {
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

    /// Emit the flat public C11 export wrapper (`LLP 0020.003 §2.4`):
    /// validates `out_result`, buffer null/overflow, `SlabView` headers, entry exclusivity
    /// (including `SlabView` full raw range and output-slot disjointness), calls `ibx_impl_*`,
    /// and writes `*out_result` ONLY upon `IBX_OK`.
    fn emit_export_wrapper(&mut self, fueled: bool) {
        let f = self.func;
        if fueled {
            emit_flat_fueled_export_sig(f, &self.module.types, &self.opts.symbol_prefix, self.out);
        } else {
            emit_flat_export_sig(f, &self.module.types, &self.opts.symbol_prefix, false, self.out);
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
                    if let Some(r) = p.range {
                        crate::verify_ranged::emit_c_ranged_check(&format!("p_{idx}"), p.ty, r, self.out);
                    }
                    impl_args.push(format!("p_{idx}"));
                }
                Ty::I53 => {
                    let _ = writeln!(self.out, "    int64_t a_{idx} = 0; ibx_st = ibx_i53_check(p_{idx}, &a_{idx}, &ibx_err); if (ibx_st != IBX_OK) {{ if (out_trap_msg) {{ *out_trap_msg = ibx_err; }} return ibx_st; }}");
                    if let Some(r) = p.range {
                        crate::verify_ranged::emit_c_ranged_check(&format!("a_{idx}"), Ty::I53, r, self.out);
                    }
                    impl_args.push(format!("a_{idx}"));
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
                Ty::Struct(sid) => {
                    let s = self.module.types.struct_def(sid);
                    let needs_san = s
                        .fields
                        .iter()
                        .any(|fld| matches!(fld.ty, Ty::I53 | Ty::Bool));
                    if needs_san {
                        let cname = c_pod_struct_name(&s.name, &self.opts.symbol_prefix);
                        let _ = writeln!(self.out, "    {cname} a_{idx} = p_{idx};");
                        for fld in &s.fields {
                            match fld.ty {
                                Ty::I53 => {
                                    let _ = writeln!(
                                        self.out,
                                        "    ibx_st = ibx_i53_check(p_{idx}.f_{0}, &a_{idx}.f_{0}, &ibx_err); if (ibx_st != IBX_OK) {{ if (out_trap_msg) {{ *out_trap_msg = ibx_err; }} return ibx_st; }}",
                                        fld.name
                                    );
                                }
                                Ty::Bool => {
                                    let _ = writeln!(
                                        self.out,
                                        "    a_{idx}.f_{0} = p_{idx}.f_{0} ? 1u : 0u;",
                                        fld.name
                                    );
                                }
                                _ => {}
                            }
                            if let Some(r) = fld.range {
                                crate::verify_ranged::emit_c_ranged_check(&format!("a_{idx}.f_{}", fld.name), fld.ty, r, self.out);
                            }
                        }
                        impl_args.push(format!("a_{idx}"));
                    } else {
                        for fld in &s.fields {
                            if let Some(r) = fld.range {
                                crate::verify_ranged::emit_c_ranged_check(&format!("p_{idx}.f_{}", fld.name), fld.ty, r, self.out);
                            }
                        }
                        impl_args.push(format!("p_{idx}"));
                    }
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
            if let Ty::Struct(sid) = f.ret_ty {
                let cname = c_pod_struct_name(&self.module.types.struct_def(sid).name, &self.opts.symbol_prefix);
                let _ = writeln!(self.out, "    {cname} ibx_res; memset(&ibx_res, 0, sizeof(ibx_res));");
            } else {
                let rty = c_scalar_ty(f.ret_ty);
                let _ = writeln!(self.out, "    {rty} ibx_res = 0;");
            }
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

    pub(crate) fn allow_unchecked(&self) -> bool {
        !self.func.unchecked_depends_on_requires
            || self.opts.contracts == ContractMode::Check
            || (self.opts.contracts == ContractMode::Boundary && self.func.exported)
    }

    pub(crate) fn buf_c_expr(&self, b: BufRef) -> String {
        match b {
            BufRef::Local(l) => {
                let loc = &self.func.locals[l.0 as usize];
                if (loc.is_param && matches!(loc.ty, Ty::ValueArray(_)))
                    || self.owned_va_ptrs.contains(&l)
                {
                    format!("(*l_{})", l.0)
                } else {
                    format!("l_{}", l.0)
                }
            }
            BufRef::Global(g) => format!("g_{}", self.module.globals[g.0 as usize].name),
        }
    }

    pub(crate) fn buf_ty(&self, b: BufRef) -> Ty {
        match b {
            BufRef::Local(l) => self.func.locals[l.0 as usize].ty,
            BufRef::Global(g) => self.module.globals[g.0 as usize].ty,
        }
    }

    pub(crate) fn emit_stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.emit_stmt(s);
        }
    }

    fn emit_stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Let { local, init, .. } => {
                let ty = self.func.locals[local.0 as usize].ty;
                if self.owned_va_ptrs.contains(local) {
                    self.emit_assign_owned_va(*local, init);
                } else {
                    let rhs = self.eval_expr(init);
                    self.write_indent();
                    write_c_type(&self.module.types, ty, &self.opts.symbol_prefix, self.out);
                    let _ = writeln!(self.out, " l_{} = {rhs};", local.0);
                }
            }
            Stmt::Assign { local, value, .. } => {
                if self.owned_va_ptrs.contains(local) {
                    self.emit_assign_owned_va(*local, value);
                } else {
                    let rhs = self.eval_expr(value);
                    self.write_indent();
                    let _ = writeln!(self.out, "l_{} = {rhs};", local.0);
                }
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                let eff_unchecked = *unchecked && self.allow_unchecked();
                self.emit_index_assign(buf, index, value, eff_unchecked);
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
                let track_dec = self.opts.contracts == ContractMode::Check
                    && body.iter().any(|s| matches!(s, Stmt::Contract { kind: ContractKind::Decreases, .. }));
                if track_dec {
                    let has = self.fresh("dhas");
                    let prev = self.fresh("dprev");
                    self.write_indent();
                    let _ = writeln!(self.out, "uint8_t {has} = 0u; IbxI128 {prev} = {{ 0, 0u }};");
                    self.while_measures.push((has, prev));
                }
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
                if track_dec {
                    self.while_measures.pop();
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
                exhaustive_proved,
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
                } else if *exhaustive_proved {
                    self.write_indent();
                    self.out.push_str(
                        "default: IBX_RET_TRAP(IBX_TRAP_CONTRACT, \"non-exhaustive switch\");\n",
                    );
                }
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            Stmt::Return { value, .. } => self.emit_return_with_contracts(value.as_ref()),
            Stmt::Contract {
                kind, cond, label, ..
            } => self.emit_contract_stmt(*kind, cond, label.as_deref()),
            Stmt::Fail { code, msg, .. } => {
                let cv = self.eval_expr(code);
                let safe_msg: String = msg
                    .as_deref()
                    .unwrap_or("user fail")
                    .chars()
                    .map(|ch| match ch {
                        '"' | '\\' | '\n' | '\r' => ' ',
                        c if c.is_ascii_graphic() || c == ' ' => c,
                        _ => ' ',
                    })
                    .collect();
                self.write_indent();
                let _ = writeln!(self.out, "(void)({cv}); IBX_RET_TRAP(IBX_TRAP_USER, \"{safe_msg}\");");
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
                            let _ = write!(self.out, "ibx_print_f64({v}); ");
                        }
                        Ty::I32 => {
                            let _ = write!(self.out, "printf(\"%d\", {v}); ");
                        }
                        Ty::U32 => {
                            let _ = write!(self.out, "printf(\"%u\", {v}); ");
                        }
                        Ty::I53 => {
                            let _ = write!(self.out, "printf(\"%lld\", (long long)({v})); ");
                        }
                        Ty::Bool => {
                            let _ = write!(self.out, "fputs(({v}) ? \"true\" : \"false\", stdout); ");
                        }
                        Ty::BytesView | Ty::StrSlice => {
                            let _ = write!(
                                self.out,
                                "if (({v}).len > 0u) fwrite(({v}).ptr, 1, (size_t)(({v}).len), stdout); "
                            );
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
        let iv_c = c_type(&self.module.types, cf.iv_ty, &self.opts.symbol_prefix);
        self.write_indent();
        self.out.push_str("{\n");
        self.indent += 1;

        let init_expr = self.eval_expr(&cf.init);
        self.write_indent();
        let _ = writeln!(self.out, "const {iv_c} {init_var} = {init_expr};");

        let lim_expr = self.eval_expr(&cf.limit);
        self.write_indent();
        let _ = writeln!(self.out, "const {iv_c} {lim_var} = {lim_expr};");

        // Emit ONE hoisted pre-loop bounds guard per certified hoisted buffer (matching emit_js.rs identically),
        // skipping guards already proved redundant by Tier 1 relational DBM (`hoisted_guard_proved`).
        for (idx, &bref) in cf.cert.hoisted_bufs.iter().enumerate() {
            if self.allow_unchecked() && cf.cert.hoisted_guard_proved.get(idx).copied().unwrap_or(false) {
                continue;
            }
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
            let use_restrict = cf.cert.bounds_eliminated && self.allow_unchecked();
            self.emit_counted_for_inner(cf, &init_var, &lim_var, use_restrict);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("} else {\n");
            self.indent += 1;
            self.emit_counted_for_inner(cf, &init_var, &lim_var, false);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
        } else {
            // Soundness (C11 §6.7.3.1p4): only qualify hoisted pointers as `restrict` when zero
            // unguarded alias pairs remain, at least one buffer is restrict-eligible, and every
            // access inside the loop is bounds-eliminated.
            let use_restrict = cf.cert.disjoint_buffers
                && cf.cert.alias_guard_pairs.is_empty()
                && !cf.cert.restrict_bufs.is_empty()
                && cf.cert.bounds_eliminated
                && self.allow_unchecked();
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
                let cname = c_pod_struct_name(&self.module.types.struct_def(sid).name, &self.opts.symbol_prefix);
                (
                    format!("(uintptr_t)({expr}.ptr)"),
                    format!("((uintptr_t)({expr}.ptr) + (uintptr_t)(size_t){expr}.len * sizeof({cname}))"),
                )
            }
            Ty::ValueArray(ValueElem::Union(uid)) => {
                let cname = c_pod_union_name(&self.module.types.union_def(uid).name, &self.opts.symbol_prefix);
                (
                    format!("(uintptr_t)({expr}.ptr)"),
                    format!("((uintptr_t)({expr}.ptr) + (uintptr_t)(size_t){expr}.len * sizeof({cname}))"),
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

        if self.allow_unchecked() {
        for &bref in &cf.cert.hoisted_bufs {
            let be = self.buf_c_expr(bref);
            let restr = if use_restrict && cf.cert.restrict_bufs.contains(&bref) {
                " restrict"
            } else {
                ""
            };
            match self.buf_ty(bref) {
                Ty::TypedArray(k) => {
                    let pname = self.fresh("p");
                    self.write_indent();
                    let _ = writeln!(self.out, "{} *{restr} {pname} = {be}.ptr;", k.c_elem());
                    self.ptr_aliases.push((bref, pname));
                }
                Ty::ValueArray(ValueElem::Struct(sid)) => {
                    let cname = c_pod_struct_name(&self.module.types.struct_def(sid).name, &self.opts.symbol_prefix);
                    let pname = self.fresh("vp");
                    self.write_indent();
                    let _ = writeln!(self.out, "{cname} *{restr} {pname} = {be}.ptr;");
                    self.ptr_aliases.push((bref, pname));
                }
                Ty::ValueArray(ValueElem::Union(uid)) => {
                    let cname = c_pod_union_name(&self.module.types.union_def(uid).name, &self.opts.symbol_prefix);
                    let pname = self.fresh("up");
                    self.write_indent();
                    let _ = writeln!(self.out, "{cname} *{restr} {pname} = {be}.ptr;");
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
        }

        let leaf_hoistable = cf.cert.bounds_eliminated
            && cf.cert.no_alloc
            && cf.step.abs() == 1
            && !stmts_may_trap_or_break(&cf.body, self.opts.contracts != ContractMode::Erase);
        let cmp = if cf.step > 0 {
            if cf.inclusive { "<=" } else { "<" }
        } else if cf.inclusive {
            ">="
        } else {
            ">"
        };
        let iv_c = c_type(&self.module.types, cf.iv_ty, &self.opts.symbol_prefix);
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
                    "{iv_c} l_{} = ({iv_c})({cur} + (int64_t){ci}); (void)l_{};",
                    cf.iv.0, cf.iv.0
                );
            } else {
                let _ = writeln!(
                    self.out,
                    "{iv_c} l_{} = ({iv_c})({cur} - (int64_t){ci}); (void)l_{};",
                    cf.iv.0, cf.iv.0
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
        // Widen loop induction counter to `int64_t` so `i <= INT32_MAX` / `i >= INT32_MIN`
        // cannot trigger C11 signed integer overflow UB (LLP 0020.005 G2, Z3-verified).
        let iv64 = self.fresh("iv");
        self.write_indent();
        if cf.step > 0 {
            let _ = writeln!(
                self.out,
                "for (int64_t {iv64} = (int64_t)({start_expr}); {iv64} {cmp} (int64_t)({end_expr}); {iv64} += {}) {{",
                cf.step
            );
        } else {
            let _ = writeln!(
                self.out,
                "for (int64_t {iv64} = (int64_t)({start_expr}); {iv64} {cmp} (int64_t)({end_expr}); {iv64} -= {}) {{",
                -cf.step
            );
        }
        self.indent += 1;
        self.write_indent();
        let _ = writeln!(self.out, "{iv_c} l_{} = ({iv_c}){iv64}; (void)l_{};", cf.iv.0, cf.iv.0);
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
            c_type(&self.module.types, index.ty, &self.opts.symbol_prefix)
        );
        if !unchecked {
            self.write_indent();
            if index.ty == Ty::I32 {
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({iv} < 0 || (uint32_t){iv} >= ({b_val}).len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");");
            } else if index.ty == Ty::I53 {
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({iv} < 0 || (uint64_t){iv} >= (uint64_t)({b_val}).len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");");
            } else {
                let _ = writeln!(self.out, "if (IBX_UNLIKELY({iv} >= ({b_val}).len)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"index out of bounds\");");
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
            Ty::TypedArray(TaKind::U16) => format!("(uint16_t)(uint32_t)({v})"),
            Ty::TypedArray(TaKind::I8) => format!("(int8_t)({v})"),
            Ty::TypedArray(TaKind::U8) => format!("(uint8_t)(uint32_t)({v})"),
            _ => v,
        }
    }
}
