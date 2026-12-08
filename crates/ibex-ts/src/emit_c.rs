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
    c_fixed_array_name, c_pod_struct_name, c_pod_union_name, c_pod_va_name, c_pod_va_u_name,
    emit_globals, emit_type_defs,
};
use crate::emit_c_old::{count_body_ops, impl_buf_ptr_bytes, stmts_may_trap_or_break};
use crate::emit_c_rt::{
    IBX_KERNEL_ALLOC_H, IBX_KERNEL_H, emit_flat_export_sig, emit_flat_fueled_export_sig,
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
    /// Specification contract execution mode (`Boundary` default for production native builds).
    pub contracts: ContractMode,
}

impl Default for CEmitOptions {
    fn default() -> Self {
        Self {
            emit_main: true,
            symbol_prefix: String::new(),
            fast_build: false,
            ubsan: false,
            contracts: ContractMode::Boundary,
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
    if module.functions.iter().any(|f| f.exported && f.req.bit_exact) {
        out.push_str("#define IBX_NEEDS_FP_PIN 1\n");
    }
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
        out.push_str(crate::emit_c_u128::IBX_UMUL128_H);
        out.push_str(crate::emit_c_f64::ibx_fmt_f64_h());
    }
    out.push_str(crate::emit_c_u128::IBX_UMUL128_H);
    out.push_str(crate::emit_c_u128::IBX_I64_RT_H);
    if crate::emit_c_parse_f64::module_uses_parse_f64(module) {
        out.push_str(crate::emit_c_parse_f64::ibx_parse_f64_h());
    }
    if crate::emit_c_simd::module_uses_simd(module) {
        out.push_str(crate::emit_c_simd::IBX_SIMD_H);
    }
    if crate::emit_c_sha256::module_uses_sha256(module) {
        out.push_str(crate::emit_c_sha256::IBX_SHA256_H);
    }
    if uses_print_f64 {
        out.push_str(crate::emit_c_rt::IBX_PRINT_F64_H);
    }
    out.push('\n');

    emit_type_defs(module, &opts.symbol_prefix, uses_alloc, &mut out);
    emit_globals(module, &opts.symbol_prefix, &mut out);
    emit_fn_prototypes(module, opts, &recursive_fns, &mut out);

    for func in &module.functions {
        // Emit dedicated unfueled impl (`ibx_impl_nf_*`) with zero `ibx_budget` overhead,
        // plus fueled impl (`ibx_impl_*`) for library builds with `ibx_fueled_*` exports (`LLP 0020.025 §3.1`).
        // @ref LLP 0020.025#3-pillar-2--dedicated-unfueled-c11-call-graph-sound-binaryreadbinarywrite-hoisting--fp-reduction-vectorize-guard — unfueled C11 call graph
        let mut fe_nf = FnCEmitter {
            module,
            func,
            opts,
            recursive_fns: &recursive_fns,
            fueled_impl: false,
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
        fe_nf.emit_impl_fn();
        if !opts.emit_main {
            let mut fe_f = FnCEmitter {
                module,
                func,
                opts,
                recursive_fns: &recursive_fns,
                fueled_impl: true,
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
            fe_f.emit_impl_fn();
        }
        if func.exported {
            let mut fe_exp = FnCEmitter {
                module,
                func,
                opts,
                recursive_fns: &recursive_fns,
                fueled_impl: false,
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
            fe_exp.emit_export_wrapper(false);
            if !opts.emit_main {
                fe_exp.emit_export_wrapper(true);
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
        Ty::I53 | Ty::I64 => out.push_str("int64_t"),
        Ty::U64 => out.push_str("uint64_t"),
        Ty::F64 => out.push_str("double"),
        Ty::Simd(k) => out.push_str(k.c_type()),
        Ty::Struct(id) => out.push_str(&c_pod_struct_name(&types.struct_def(id).name, prefix)),
        Ty::Union(id) => out.push_str(&c_pod_union_name(&types.union_def(id).name, prefix)),
        Ty::FixedArray(id, _) => out.push_str(&c_fixed_array_name(id, prefix)),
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

pub(crate) fn c_impl_nf_symbol(f: &Function) -> String {
    format!("ibx_impl_nf_{}_{}", f.id.0, f.name)
}

pub(crate) fn emit_impl_signature(
    module: &Module,
    f: &Function,
    prefix: &str,
    is_recursive: bool,
    fueled: bool,
    out: &mut String,
) {
    let sym = if fueled {
        c_impl_symbol(f)
    } else {
        c_impl_nf_symbol(f)
    };
    let noinline = if f.exported && f.req.bit_exact {
        "IBX_NOINLINE "
    } else {
        ""
    };
    let _ = write!(out, "IBX_FN {noinline}uint32_t {sym}(");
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
    if fueled {
        if !first {
            out.push_str(", ");
        }
        first = false;
        out.push_str("IbxBudget *ibx_budget");
    }
    if !matches!(f.ret_ty, Ty::Void | Ty::Error) {
        if !first {
            out.push_str(", ");
        }
        first = false;
        write_c_type(&module.types, f.ret_ty, prefix, out);
        out.push_str(" *ibx_out");
    }
    if !first {
        out.push_str(", ");
    }
    out.push_str("const char **ibx_msg)");
}

fn emit_fn_prototypes(
    module: &Module,
    opts: &CEmitOptions,
    recursive_fns: &[bool],
    out: &mut String,
) {
    for f in &module.functions {
        let is_rec = recursive_fns.get(f.id.0 as usize).copied().unwrap_or(false);
        emit_impl_signature(module, f, &opts.symbol_prefix, is_rec, false, out);
        out.push_str(";\n");
        if !opts.emit_main {
            emit_impl_signature(module, f, &opts.symbol_prefix, is_rec, true, out);
            out.push_str(";\n");
        }
    }
    for f in &module.functions {
        if f.exported {
            let has_pod = f
                .params
                .iter()
                .any(|&pid| matches!(f.locals[pid.0 as usize].ty, Ty::Struct(_)));
            if !has_pod {
                out.push_str("IBX_C_EXPORT ");
            }
            emit_flat_export_sig(f, &module.types, &opts.symbol_prefix, false, out);
            out.push_str(";\n");
            if !opts.emit_main {
                if !has_pod {
                    out.push_str("IBX_C_EXPORT ");
                }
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
            unchecked_ok_under_boundary: false,
            is_monomorph_clone: false,
            is_synthetic_cb: false,
            is_comptime_only: false,
            max_out_specs: Vec::new(),
            bundle_params: Vec::new(),
            source_template_sym: None,
            span: 0,
        };
        let mut fe = FnCEmitter {
            module,
            func: &dummy_fn,
            opts,
            recursive_fns,
            fueled_impl: false,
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
    pub(crate) fueled_impl: bool,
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
            self.fueled_impl,
            self.out,
        );
        self.out.push_str(" {\n");
        if self.fueled_impl {
            self.out.push_str("    (void)ibx_budget;\n");
        }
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

    pub(crate) fn allow_unchecked(&self) -> bool {
        !self.func.unchecked_depends_on_requires
            || self.opts.contracts == ContractMode::Check
            || (self.opts.contracts == ContractMode::Boundary
                && (self.func.exported || self.func.unchecked_ok_under_boundary))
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
                } else if let ExprKind::NewTypedArray {
                    kind,
                    len,
                    stack_promoted: true,
                } = &init.kind
                {
                    let n = match len.kind {
                        ExprKind::LitI32(v) => v as u32,
                        ExprKind::LitU32(v) => v,
                        ExprKind::LitI53(v) => v as u32,
                        _ => 1,
                    };
                    let celem = kind.c_elem();
                    let carr = kind.c_arr_type();
                    self.write_indent();
                    let _ = writeln!(self.out, "{celem} _ibx_stk_l_{}[{n}] = {{0}};", local.0);
                    self.write_indent();
                    let _ = writeln!(
                        self.out,
                        "{carr} l_{} = {{ _ibx_stk_l_{}, {n}u }};",
                        local.0, local.0
                    );
                } else {
                    let rhs = self.eval_expr(init);
                    self.write_indent();
                    write_c_type(&self.module.types, ty, &self.opts.symbol_prefix, self.out);
                    let _ = writeln!(self.out, " l_{} = {rhs}; (void)l_{};", local.0, local.0);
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
            Stmt::SimdStore { kind, buf, index, value, unchecked, .. } => {
                self.emit_simd_store(*kind, buf, index, value, *unchecked);
            }
            Stmt::Sha256CompressBlock { state, src, offset, unchecked, .. } => {
                self.emit_sha256_compress(state, src, offset, *unchecked);
            }
            Stmt::BinaryWrite {
                kind,
                buf,
                offset,
                value,
                unchecked,
                ..
            } => {
                let b_val = self.eval_expr_for_lhs(buf, &[offset, value]);
                let o_val = self.eval_expr_for_lhs(offset, &[value]);
                let v_val = self.eval_expr(value);
                if *unchecked && self.allow_unchecked() && kind.is_le() {
                    let b_ptr = match &buf.kind {
                        ExprKind::Local(id) => self
                            .lookup_ptr_alias(BufRef::Local(*id))
                            .map(|p| format!("(uint8_t *){p}")),
                        ExprKind::Global(id) => self
                            .lookup_ptr_alias(BufRef::Global(*id))
                            .map(|p| format!("(uint8_t *){p}")),
                        _ => None,
                    }
                    .unwrap_or_else(|| format!("({b_val}).ptr"));
                    let off_expr = format!("(size_t)(uint32_t)({o_val})");
                    self.write_indent();
                    match kind {
                        BinaryKind::U16 => {
                            let _ = writeln!(self.out, "{{ uint16_t _bv = (uint16_t)(uint32_t)({v_val}); memcpy({b_ptr} + {off_expr}, &_bv, 2u); }}");
                        }
                        BinaryKind::I16 => {
                            let _ = writeln!(self.out, "{{ int16_t _bv = (int16_t)({v_val}); memcpy({b_ptr} + {off_expr}, &_bv, 2u); }}");
                        }
                        BinaryKind::I32 => {
                            let _ = writeln!(self.out, "{{ int32_t _bv = (int32_t)({v_val}); memcpy({b_ptr} + {off_expr}, &_bv, 4u); }}");
                        }
                        BinaryKind::U32 => {
                            let _ = writeln!(self.out, "{{ uint32_t _bv = (uint32_t)({v_val}); memcpy({b_ptr} + {off_expr}, &_bv, 4u); }}");
                        }
                        BinaryKind::F32 => {
                            let _ = writeln!(self.out, "{{ float _bv = ibx_canon_f32((float)({v_val})); memcpy({b_ptr} + {off_expr}, &_bv, 4u); }}");
                        }
                        BinaryKind::F64 => {
                            let _ = writeln!(self.out, "{{ double _bv = ibx_canon_f64((double)({v_val})); memcpy({b_ptr} + {off_expr}, &_bv, 8u); }}");
                        }
                        BinaryKind::I64 => {
                            let _ = writeln!(self.out, "{{ int64_t _bv = (int64_t)({v_val}); memcpy({b_ptr} + {off_expr}, &_bv, 8u); }}");
                        }
                        BinaryKind::U64 => {
                            let _ = writeln!(self.out, "{{ uint64_t _bv = (uint64_t)({v_val}); memcpy({b_ptr} + {off_expr}, &_bv, 8u); }}");
                        }
                        _ => unreachable!(),
                    }
                } else {
                    let helper = kind.c_write_helper();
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
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                let if_cond = match &cond.kind {
                    ExprKind::Un { op: UnOp::Likely, arg } => format!("IBX_LIKELY(({}))", self.eval_expr(arg)),
                    ExprKind::Un { op: UnOp::Unlikely, arg } => format!("IBX_UNLIKELY(({}))", self.eval_expr(arg)),
                    _ => format!("({}) != 0", self.eval_expr(cond)),
                };
                self.write_indent();
                let _ = writeln!(self.out, "if ({if_cond}) {{");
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
                    let _ = writeln!(self.out, "uint8_t {has} = 0u; IbxI128 {prev} = {{ 0u, 0u, 0u }};");
                    self.while_measures.push((has, prev));
                }
                if crate::emit_c_expr::expr_needs_short_circuit(cond) {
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
                let trap_macro = if msg.as_deref()
                    == Some(crate::check_struct_view::STRUCT_VIEW_STRIDE_TRAP_MSG)
                {
                    "IBX_TRAP_SLAB"
                } else {
                    "IBX_TRAP_USER"
                };
                self.write_indent();
                let _ = writeln!(self.out, "(void)({cv}); IBX_RET_TRAP({trap_macro}, \"{safe_msg}\");");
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
                        Ty::I53 | Ty::I64 => {
                            let _ = write!(self.out, "printf(\"%lld\", (long long)({v})); ");
                        }
                        Ty::U64 => {
                            let _ = write!(self.out, "printf(\"%llu\", (unsigned long long)({v})); ");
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
            && cf.step != 0
            && !stmts_may_trap_or_break(
                &cf.body,
                self.opts.contracts != ContractMode::Erase,
                self.allow_unchecked(),
            );
        let cmp = if cf.step > 0 {
            if cf.inclusive { "<=" } else { "<" }
        } else if cf.inclusive {
            ">="
        } else {
            ">"
        };
        let iv_c = c_type(&self.module.types, cf.iv_ty, &self.opts.symbol_prefix);
        let can_vectorize = use_restrict
            && cf.cert.disjoint_buffers
            && !self.opts.ubsan
            && !self.opts.fast_build
            && !crate::emit_c_old::stmts_carry_float_acc(self.module, self.func, &cf.body);
        if !self.fueled_impl {
            if leaf_hoistable && can_vectorize {
                self.out.push_str("#if defined(__clang__) && defined(__OPTIMIZE__)\n#pragma clang loop vectorize(enable)\n#endif\n");
            }
            self.emit_for_loop_range(cf, &iv_c, init_var, lim_var, cmp, false);
        } else if leaf_hoistable {
            let body_ops = count_body_ops(&cf.body).max(1);
            let chunk_iters = (65_536u64 / body_ops).max(1);
            let trip = self.fresh("trip");
            let step_abs = cf.step.unsigned_abs() as u64;
            let step64 = cf.step as i64;
            let diff_expr = if cf.step > 0 {
                format!("(uint64_t)((int64_t){lim_var} - (int64_t){init_var})")
            } else {
                format!("(uint64_t)((int64_t){init_var} - (int64_t){lim_var})")
            };
            let trip_expr = if step_abs == 1 {
                let inc = u64::from(cf.inclusive);
                format!("({init_var} {cmp} {lim_var}) ? ({diff_expr} + {inc}u) : 0u")
            } else if cf.inclusive {
                format!("({init_var} {cmp} {lim_var}) ? (({diff_expr} / {step_abs}u) + 1u) : 0u")
            } else {
                format!(
                    "({init_var} {cmp} {lim_var}) ? ((({diff_expr} - 1u) / {step_abs}u) + 1u) : 0u"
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
            if can_vectorize {
                self.out.push_str("#if defined(__clang__) && defined(__OPTIMIZE__)\n#pragma clang loop vectorize(enable)\n#endif\n");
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
            if can_vectorize {
                self.out.push_str("#if defined(__clang__) && defined(__OPTIMIZE__)\n#pragma clang loop vectorize(enable)\n#endif\n");
                self.write_indent();
            }
            let _ = writeln!(self.out, "for (uint64_t {ci} = 0u; {ci} < {ch_c}; {ci}++) {{");
            self.indent += 1;
            self.write_indent();
            if step_abs == 1 {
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
            } else {
                let _ = writeln!(
                    self.out,
                    "{iv_c} l_{} = ({iv_c})({cur} + (int64_t){ci} * INT64_C({step64})); (void)l_{};",
                    cf.iv.0, cf.iv.0
                );
            }
            self.emit_stmts(&cf.body);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
            self.write_indent();
            if step_abs == 1 {
                if cf.step > 0 {
                    let _ = writeln!(self.out, "{cur} += (int64_t){ch_c};");
                } else {
                    let _ = writeln!(self.out, "{cur} -= (int64_t){ch_c};");
                }
            } else {
                let _ = writeln!(self.out, "{cur} += (int64_t){ch_c} * INT64_C({step64});");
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
        if !self.fueled_impl {
            return;
        }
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
            Ty::TypedArray(TaKind::F64) if self.func.req.bit_exact => format!("ibx_canon_f64({v})"),
            Ty::TypedArray(TaKind::F32) if self.func.req.bit_exact => format!("ibx_canon_f32((float)({v}))"),
            Ty::TypedArray(TaKind::F32) => format!("(float)({v})"),
            Ty::TypedArray(TaKind::I16) => format!("(int16_t)({v})"),
            Ty::TypedArray(TaKind::U16) => format!("(uint16_t)(uint32_t)({v})"),
            Ty::TypedArray(TaKind::I8) => format!("(int8_t)({v})"),
            Ty::TypedArray(TaKind::U8) => format!("(uint8_t)(uint32_t)({v})"),
            _ => v,
        }
    }
}
