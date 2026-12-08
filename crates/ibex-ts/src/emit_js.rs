//! Fast zero-runtime Plain JS ES-module emitter (`TypedIR -> Plain JS`).
//!
//! Emits clean, readable JavaScript that runs natively in browsers, Bun, and Node (zero Wasm!)
//! AND feeds directly into `ibex-compile` for `--target ibc` (guaranteeing `js == ibc` parity
//! by construction per LLP 0020).
//!
//! @ref LLP 0020#summary — zero-runtime plain browser JS + --target ibc routing

use std::fmt::Write as _;

use crate::emit_js_export::{
    collect_assigned_locals, collect_hoisted_dv_params, compute_internal_call_targets,
    compute_split_exports, emit_hoisted_dv_read, emit_js_export_wrapper,
    emit_js_hoisted_dv_export_guards, leading_contract_prefix,
};
use crate::emit_js_rt::{
    UsedHelpers, emit_js_export_domain_checks, emit_js_helpers, empty_js_fn, is_spec_bigint,
    js_bin_read_helper, js_str_op_helper,
};
use crate::emit_js_table::emit_js_const_table;
use crate::ir::*;
use crate::trap::{IBX_MAX_RECURSION_DEPTH, compute_recursive_fns};
use crate::types::*;

#[derive(Clone, Debug, Default)]
pub struct JsEmitOptions {
    /// Emit `export` keywords on exported functions (set `false` when compiling standalone `.ibc` scripts).
    pub esm_exports: bool,
    /// Emit standalone `benchMain()` / `main()` runner epilogue (for `node`/`bun`/`ibex3` scripts).
    pub emit_runner: bool,
    /// Specification contract execution mode (`Erase` default for release builds).
    pub contracts: ContractMode,
    /// Force every bounds/div/i53 check to stay active regardless of Tier 1 `unchecked` flags
    /// (used by `--falsify` so verifier bugs cannot hide from the falsifier!).
    pub force_checked_bounds: bool,
}

/// Emit clean, zero-runtime ES module JavaScript from `TypedIR`.
pub fn emit_js(module: &Module, opts: &JsEmitOptions) -> String {
    let recursive_fns = compute_recursive_fns(module);
    let internal_calls = compute_internal_call_targets(module);
    let all_assigned: Vec<Vec<bool>> = module.functions.iter().map(collect_assigned_locals).collect();
    let all_req_prefix: Vec<usize> = module.functions.iter().map(leading_contract_prefix).collect();
    let all_hoisted_dvs: Vec<Vec<LocalId>> = module
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| collect_hoisted_dv_params(f, opts, &all_assigned[i], all_req_prefix[i]))
        .collect();
    let split_exports = compute_split_exports(module, &recursive_fns, &internal_calls, &all_hoisted_dvs);
    let mut body = String::with_capacity(module.functions.len() * 512 + 2048);
    let mut used = UsedHelpers::default();
    let mut byte_lits: Vec<Vec<u8>> = Vec::new();

    for g in &module.globals {
        let kw = if g.is_const { "const" } else { "let" };
        if g.exported && opts.esm_exports {
            body.push_str("export ");
        }
        let _ = write!(body, "{kw} {} = ", g.name);
        let dummy_fn = empty_js_fn();
        let mut e = JsEmitter {
            module,
            func: &dummy_fn,
            opts,
            recursive_fns: &recursive_fns,
            split_exports: &split_exports,
            assigned_locals: &[],
            hoisted_dvs: &[],
            out: &mut body,
            indent: 0,
            used: &mut used,
            byte_lits: &mut byte_lits,
            slab_views: Vec::new(),
            old_snapshots: Vec::new(),
            old_buf_snaps: Vec::new(),
            in_old_eval: false,
            cur_result_var: None,
            while_measures: Vec::new(),
            tmp_id: 0,
        };
        e.emit_expr(&g.init);
        body.push_str(";\n");
    }
    if !module.globals.is_empty() {
        body.push('\n');
    }

    for (fidx, func) in module.functions.iter().enumerate() {
        let is_rec = recursive_fns.get(func.id.0 as usize).copied().unwrap_or(false);
        let is_split = split_exports[fidx];
        let hoisted_dvs = &all_hoisted_dvs[fidx];
        let req_prefix = all_req_prefix[fidx];
        if func.exported && opts.esm_exports && !is_split {
            body.push_str("export ");
        }
        if func.exported
            && func
                .params
                .iter()
                .any(|&pid| matches!(func.locals[pid.0 as usize].ty, Ty::SlabView(_)))
        {
            used.open_slab = true;
        }
        let emit_name = if is_split {
            format!("__ibx_core_{}", func.name)
        } else {
            func.name.clone()
        };
        let _ = write!(body, "function {emit_name}(");
        for (i, &pid) in func.params.iter().enumerate() {
            if i > 0 {
                body.push_str(", ");
            }
            let _ = write!(body, "{}", js_local_name(func, pid));
        }
        if is_rec {
            if !func.params.is_empty() {
                body.push_str(", ");
            }
            if is_split {
                body.push_str("__ibxDepth");
            } else {
                body.push_str("__ibxDepth = 0");
            }
        }
        body.push_str(") {\n");
        if is_rec {
            let _ = writeln!(
                body,
                "  if (__ibxDepth >= {IBX_MAX_RECURSION_DEPTH}) throw new RangeError(\"stack depth exceeded\");"
            );
        }
        if !is_split {
            let param_names: Vec<String> = func.params.iter().map(|&pid| js_local_name(func, pid)).collect();
            emit_js_hoisted_dv_export_guards(func, &param_names, hoisted_dvs, &mut used, &mut body);
            emit_js_export_domain_checks(module, func, &mut used, &mut body);
        }
        if !func.entry_exclusivity_pairs.is_empty() {
            used.check_disjoint = true;
            for &(a, b) in &func.entry_exclusivity_pairs {
                let _ = writeln!(
                    body,
                    "  __ibxCheckDisjoint({}, {});",
                    js_local_name(func, a),
                    js_local_name(func, b)
                );
            }
        }
        let mut e = JsEmitter {
            module,
            func,
            opts,
            recursive_fns: &recursive_fns,
            split_exports: &split_exports,
            assigned_locals: &all_assigned[fidx],
            hoisted_dvs: &[],
            out: &mut body,
            indent: 1,
            used: &mut used,
            byte_lits: &mut byte_lits,
            slab_views: Vec::new(),
            old_snapshots: Vec::new(),
            old_buf_snaps: Vec::new(),
            in_old_eval: false,
            cur_result_var: None,
            while_measures: Vec::new(),
            tmp_id: 0,
        };
        for stmt in &func.body[..req_prefix] {
            if let Stmt::Contract {
                kind: ContractKind::Requires,
                cond,
                label,
                ..
            } = stmt
            {
                e.emit_contract_stmt(ContractKind::Requires, cond, label.as_deref());
            }
        }
        // @ref LLP 0020.026#3-settled-design-option-a — hoist DataView once at function entry after requires()
        for &pid in hoisted_dvs {
            let pname = js_local_name(func, pid);
            let _ = writeln!(
                e.out,
                "  const __dv_{pname} = new DataView({pname}.buffer, {pname}.byteOffset, {pname}.byteLength);"
            );
        }
        e.hoisted_dvs = hoisted_dvs;
        e.emit_fn_contract_entry();
        e.emit_stmts(&func.body[req_prefix..]);
        if !matches!(func.body.last(), Some(Stmt::Return { .. })) {
            e.emit_fn_contract_ensures(None);
        }
        body.push_str("}\n\n");
        if is_split {
            emit_js_export_wrapper(
                module,
                func,
                opts.esm_exports,
                is_rec,
                hoisted_dvs,
                &mut used,
                &mut body,
            );
        }
        if func.exported {
            for spec in &func.max_out_specs {
                let helper = if func.max_out_specs.len() == 1 {
                    format!("{}_max_out", func.name)
                } else {
                    format!("{}_{}_max_out", func.name, spec.out_param_name)
                };
                let mut params = Vec::with_capacity(spec.terms.len());
                let mut parts = vec![spec.constant.to_string()];
                for term in &spec.terms {
                    match term {
                        MaxOutTerm::ParamLen { param_name, coeff, .. } => {
                            let arg = format!("{param_name}_len");
                            params.push(arg.clone());
                            if *coeff == 1 {
                                parts.push(arg);
                            } else {
                                parts.push(format!("{coeff} * {arg}"));
                            }
                        }
                        MaxOutTerm::ParamScalar { param_name, param_ty, coeff, .. } => {
                            params.push(param_name.clone());
                            let val = if *param_ty == Ty::U32 {
                                format!("({param_name} >>> 0)")
                            } else {
                                format!("({param_name} > 0 ? {param_name} : 0)")
                            };
                            if *coeff == 1 {
                                parts.push(val);
                            } else {
                                parts.push(format!("{coeff} * {val}"));
                            }
                        }
                    }
                }
                if opts.esm_exports {
                    body.push_str("export ");
                }
                let _ = writeln!(
                    body,
                    "function {helper}({}) {{ return {}; }}\n",
                    params.join(", "),
                    parts.join(" + ")
                );
            }
        }
    }
    crate::emit_gen_sm::emit_js_gen_sm_wrappers(module, opts.esm_exports, &mut body);

    let mut out = String::with_capacity(body.len() + 1024);
    out.push_str("\"use strict\";\n");
    emit_js_helpers(&used, &byte_lits, &mut out);
    out.push_str(&body);

    if opts.emit_runner {
        let entry = module
            .functions
            .iter()
            .find(|f| f.name == "benchMain" && f.params.is_empty())
            .or_else(|| module.functions.iter().find(|f| f.name == "main" && f.params.is_empty()));
        if let Some(f) = entry {
            let _ = writeln!(
                out,
                "const __ibxPrint = typeof globalThis.window === \"undefined\" && typeof print === \"function\" ? print : console.log;"
            );
            if f.ret_ty == Ty::Void {
                let _ = writeln!(out, "{}();", f.name);
            } else {
                let _ = writeln!(out, "__ibxPrint(\"OK \" + {}());", f.name);
            }
        }
    }
    out
}

pub(crate) fn js_local_name(func: &Function, id: LocalId) -> String {
    let l = &func.locals[id.0 as usize];
    if l.is_param {
        l.name.clone()
    } else {
        format!("{}_{}", l.name, id.0)
    }
}

pub(crate) struct JsSlabHoist {
    pub(crate) buf: BufRef,
    pub(crate) vf64: String,
    pub(crate) vi32: String,
    pub(crate) vu32: String,
    pub(crate) vdir: String,
    pub(crate) vpool: String,
}

pub(crate) struct JsEmitter<'a> {
    pub(crate) module: &'a Module,
    pub(crate) func: &'a Function,
    pub(crate) opts: &'a JsEmitOptions,
    pub(crate) recursive_fns: &'a [bool],
    pub(crate) split_exports: &'a [bool],
    pub(crate) assigned_locals: &'a [bool],
    pub(crate) hoisted_dvs: &'a [LocalId],
    pub(crate) out: &'a mut String,
    pub(crate) indent: usize,
    pub(crate) used: &'a mut UsedHelpers,
    byte_lits: &'a mut Vec<Vec<u8>>,
    pub(crate) slab_views: Vec<JsSlabHoist>,
    pub(crate) old_snapshots: Vec<(usize, String)>,
    pub(crate) old_buf_snaps: Vec<(LocalId, String)>,
    pub(crate) in_old_eval: bool,
    pub(crate) cur_result_var: Option<String>,
    pub(crate) while_measures: Vec<(String, String)>,
    pub(crate) tmp_id: u32,
}

impl<'a> JsEmitter<'a> {
    pub(crate) fn allow_unchecked(&self) -> bool {
        !self.opts.force_checked_bounds
            && (!self.func.unchecked_depends_on_requires
                || self.opts.contracts == ContractMode::Check
                || (self.opts.contracts == ContractMode::Boundary
                    && (self.func.exported || self.func.unchecked_ok_under_boundary)))
    }

    pub(crate) fn write_indent(&mut self) {
        for _ in 0..self.indent {
            self.out.push_str("  ");
        }
    }

    pub(crate) fn emit_expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::LitF64(v) => {
                if v.is_nan() {
                    self.out.push_str("NaN");
                } else if v.is_infinite() {
                    self.out.push_str(if *v < 0.0 { "(-Infinity)" } else { "Infinity" });
                } else if *v == 0.0 && v.is_sign_negative() {
                    self.out.push_str("(-0)");
                } else {
                    let _ = write!(self.out, "{v:?}");
                }
            }
            ExprKind::LitI32(v) => {
                let _ = write!(self.out, "{v}");
            }
            ExprKind::LitU32(v) => {
                let _ = write!(self.out, "{v}");
            }
            ExprKind::LitI53(v) => {
                let _ = write!(self.out, "{v}");
            }
            ExprKind::LitI64(v) => {
                if *v < 0 {
                    let _ = write!(self.out, "({v}n)");
                } else {
                    let _ = write!(self.out, "{v}n");
                }
            }
            ExprKind::LitU64(v) => {
                let _ = write!(self.out, "{v}n");
            }
            ExprKind::LitBool(b) => {
                self.out.push_str(if *b { "true" } else { "false" });
            }
            ExprKind::Local(l) => {
                if self.in_old_eval
                    && let Some((_, snap)) = self.old_buf_snaps.iter().find(|(id, _)| id == l)
                {
                    self.out.push_str(snap);
                } else {
                    self.out.push_str(&js_local_name(self.func, *l));
                }
            }
            ExprKind::Global(g) => {
                self.out.push_str(&self.module.globals[g.0 as usize].name);
            }
            ExprKind::Un { op, arg } => match op {
                UnOp::Neg => {
                    if arg.ty == Ty::I32 {
                        self.out.push_str("((-");
                        self.emit_expr_num(arg);
                        self.out.push_str(") | 0)");
                    } else if arg.ty == Ty::U32 {
                        self.out.push_str("((-");
                        self.emit_expr_num(arg);
                        self.out.push_str(") >>> 0)");
                    } else {
                        self.out.push_str("(-");
                        self.emit_expr_num(arg);
                        self.out.push(')');
                    }
                }
                UnOp::Not => {
                    self.out.push_str("(!");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                UnOp::BitNot => {
                    self.out.push_str("(~");
                    self.emit_expr_num(arg);
                    self.out.push(')');
                }
                UnOp::Likely | UnOp::Unlikely => self.emit_expr(arg),
            },
            ExprKind::Bin { op, left, right } => self.emit_bin(*op, left, right),
            ExprKind::I53Bin {
                op,
                left,
                right,
                unchecked,
                spec_exact,
            } => {
                let sym = match op {
                    BinOp::Add => "+",
                    BinOp::Sub => "-",
                    BinOp::Mul => "*",
                    _ => "+",
                };
                if *spec_exact {
                    self.out.push('(');
                    self.emit_expr_bigint(left);
                    let _ = write!(self.out, " {sym} ");
                    self.emit_expr_bigint(right);
                    self.out.push(')');
                } else if *unchecked && self.allow_unchecked() {
                    if *op == BinOp::Mul && e.ty == Ty::I32 {
                        self.out.push_str("Math.imul(");
                        self.emit_expr(left);
                        self.out.push_str(", ");
                        self.emit_expr(right);
                        self.out.push(')');
                    } else if *op == BinOp::Mul && e.ty == Ty::U32 {
                        self.out.push_str("(Math.imul(");
                        self.emit_expr(left);
                        self.out.push_str(", ");
                        self.emit_expr(right);
                        self.out.push_str(") >>> 0)");
                    } else if *op == BinOp::Mul && !e.ty.is_int64() {
                        self.out.push_str("((");
                        self.emit_expr(left);
                        self.out.push_str(" * ");
                        self.emit_expr(right);
                        self.out.push_str(") + 0)");
                    } else {
                        self.out.push('(');
                        self.emit_expr(left);
                        let _ = write!(self.out, " {sym} ");
                        self.emit_expr(right);
                        self.out.push(')');
                    }
                } else {
                    let helper = match e.ty {
                        Ty::I32 => {
                            self.used.i32_check = true;
                            "__ibxI32Check"
                        }
                        Ty::U32 => {
                            self.used.u32_check = true;
                            "__ibxU32Check"
                        }
                        Ty::I64 => {
                            self.used.i64.i64_check = true;
                            "__ibxI64Check"
                        }
                        Ty::U64 => {
                            self.used.i64.u64_check = true;
                            "__ibxU64Check"
                        }
                        _ => {
                            self.used.i53_check = true;
                            "__ibxI53Check"
                        }
                    };
                    let _ = write!(self.out, "{helper}(");
                    self.emit_expr(left);
                    let _ = write!(self.out, " {sym} ");
                    self.emit_expr(right);
                    self.out.push(')');
                }
            }
            ExprKind::Wrap64Bin { op, left, right } => {
                self.emit_wrap64_bin_js(e.ty, *op, left, right);
            }
            ExprKind::Bit64Un { op, arg } => {
                self.emit_bit64_un_js(e.ty, *op, arg);
            }
            ExprKind::FloatBits { op, args } => {
                self.emit_float_bits_js(*op, args);
            }
            ExprKind::IntDiv {
                op,
                left,
                right,
                unchecked,
            } => {
                if *unchecked && !self.in_old_eval && self.allow_unchecked() {
                    match op {
                        IntDivOp::CheckedIdiv | IntDivOp::CheckedImod => {
                            let sym = if *op == IntDivOp::CheckedIdiv { "/" } else { "%" };
                            self.out.push_str("((");
                            self.emit_expr_num(left);
                            let _ = write!(self.out, " {sym} ");
                            self.emit_expr_num(right);
                            self.out.push_str(") | 0)");
                            return;
                        }
                        IntDivOp::CheckedUdiv | IntDivOp::CheckedUmod => {
                            let sym = if *op == IntDivOp::CheckedUdiv { "/" } else { "%" };
                            self.out.push_str("((");
                            self.emit_expr_num(left);
                            let _ = write!(self.out, " {sym} ");
                            self.emit_expr_num(right);
                            self.out.push_str(") >>> 0)");
                            return;
                        }
                        IntDivOp::CheckedI53Mod => {
                            self.out.push_str("((");
                            self.emit_expr_num(left);
                            self.out.push_str(" % ");
                            self.emit_expr_num(right);
                            self.out.push_str(") + 0)");
                            return;
                        }
                        IntDivOp::CheckedI53Div => {}
                        IntDivOp::CheckedI64Div | IntDivOp::CheckedU64Div => {
                            self.out.push('(');
                            self.emit_expr_num(left);
                            self.out.push_str(" / ");
                            self.emit_expr_num(right);
                            self.out.push(')');
                            return;
                        }
                        IntDivOp::CheckedI64Mod | IntDivOp::CheckedU64Mod => {
                            self.out.push('(');
                            self.emit_expr_num(left);
                            self.out.push_str(" % ");
                            self.emit_expr_num(right);
                            self.out.push(')');
                            return;
                        }
                    }
                }
                let helper = match op {
                    IntDivOp::CheckedIdiv => {
                        self.used.checked_idiv = true;
                        "__ibxCheckedIdiv"
                    }
                    IntDivOp::CheckedUdiv => {
                        self.used.checked_udiv = true;
                        "__ibxCheckedUdiv"
                    }
                    IntDivOp::CheckedImod => {
                        self.used.checked_imod = true;
                        "__ibxCheckedImod"
                    }
                    IntDivOp::CheckedUmod => {
                        self.used.checked_umod = true;
                        "__ibxCheckedUmod"
                    }
                    IntDivOp::CheckedI53Div => {
                        self.used.checked_i53_div = true;
                        "__ibxCheckedI53Div"
                    }
                    IntDivOp::CheckedI53Mod => {
                        self.used.checked_i53_mod = true;
                        "__ibxCheckedI53Mod"
                    }
                    IntDivOp::CheckedI64Div => {
                        self.used.i64.checked_i64_div = true;
                        "__ibxCheckedI64Div"
                    }
                    IntDivOp::CheckedI64Mod => {
                        self.used.i64.checked_i64_mod = true;
                        "__ibxCheckedI64Mod"
                    }
                    IntDivOp::CheckedU64Div => {
                        self.used.i64.checked_u64_div = true;
                        "__ibxCheckedU64Div"
                    }
                    IntDivOp::CheckedU64Mod => {
                        self.used.i64.checked_u64_mod = true;
                        "__ibxCheckedU64Mod"
                    }
                };
                let _ = write!(self.out, "{helper}(");
                self.emit_expr_num(left);
                self.out.push_str(", ");
                self.emit_expr_num(right);
                self.out.push(')');
            }
            ExprKind::Cast { to, arg, mode } => {
                if to.is_int64() || arg.ty.is_int64() {
                    self.emit_i64_cast_js(*to, arg, *mode);
                    return;
                }
                if let CastMode::Checked { unchecked } = mode {
                    if *to == arg.ty
                        || (*unchecked
                            && self.allow_unchecked()
                            && matches!(
                                (*to, arg.ty),
                                (Ty::I32, Ty::U32 | Ty::I53) | (Ty::U32, Ty::I32 | Ty::I53)
                            ))
                    {
                        self.emit_expr_num(arg);
                    } else {
                        match (*to, arg.ty) {
                            (Ty::I32, _) => {
                                self.used.i32_check = true;
                                self.out.push_str("__ibxI32Check(");
                                self.emit_expr_num(arg);
                                self.out.push(')');
                            }
                            (Ty::U32, _) => {
                                self.used.u32_check = true;
                                self.out.push_str("__ibxU32Check(");
                                self.emit_expr_num(arg);
                                self.out.push(')');
                            }
                            (Ty::I53, Ty::I32 | Ty::U32) => self.emit_expr_num(arg),
                            (Ty::I53, Ty::Bool) => {
                                self.out.push('(');
                                self.emit_expr(arg);
                                self.out.push_str(" ? 1 : 0)");
                            }
                            (Ty::I53, _) => {
                                self.used.i53_check = true;
                                self.out.push_str("__ibxI53Check(");
                                self.emit_expr_num(arg);
                                self.out.push(')');
                            }
                            _ => self.emit_expr_num(arg),
                        }
                    }
                } else {
                    match (*to, arg.ty) {
                        (Ty::I32, Ty::I32) => self.emit_expr(arg),
                        (Ty::I32, _) => {
                            self.out.push_str("((");
                            self.emit_expr(arg);
                            self.out.push_str(") | 0)");
                        }
                        (Ty::U32, Ty::U32) => self.emit_expr(arg),
                        (Ty::U32, _) => {
                            self.out.push_str("((");
                            self.emit_expr(arg);
                            self.out.push_str(") >>> 0)");
                        }
                        (Ty::I53, Ty::I53 | Ty::I32 | Ty::U32) => self.emit_expr(arg),
                        (Ty::I53, Ty::Bool) | (Ty::F64, Ty::Bool) => {
                            self.out.push('(');
                            self.emit_expr(arg);
                            self.out.push_str(" ? 1 : 0)");
                        }
                        (Ty::I53, _) => {
                            self.used.i53_check = true;
                            self.out.push_str("__ibxI53Check(");
                            self.emit_expr(arg);
                            self.out.push(')');
                        }
                        _ => self.emit_expr(arg),
                    }
                }
            }
            ExprKind::Math { op, args } => {
                if *op == MathOp::F64TotalCmp {
                    self.used.f64_total_cmp = true;
                    self.out.push_str("__ibxF64TotalCmp(");
                    self.emit_expr(&args[0]);
                    self.out.push_str(", ");
                    self.emit_expr(&args[1]);
                    self.out.push(')');
                    return;
                }
                if *op == MathOp::Abs && e.ty == Ty::I32 {
                    self.used.i32_check = true;
                    self.out.push_str("__ibxI32Check(Math.abs(");
                    self.emit_expr_num(&args[0]);
                    self.out.push_str("))");
                    return;
                }
                let m = match op {
                    MathOp::Sqrt => "sqrt",
                    MathOp::Abs => "abs",
                    MathOp::Floor => "floor",
                    MathOp::Ceil => "ceil",
                    MathOp::Trunc => "trunc",
                    MathOp::Min => "min",
                    MathOp::Max => "max",
                    MathOp::Imul => "imul",
                    MathOp::Clz32 => "clz32",
                    MathOp::Fround => "fround",
                    MathOp::Sin => "sin",
                    MathOp::Cos => "cos",
                    MathOp::Tan => "tan",
                    MathOp::Exp => "exp",
                    MathOp::Log => "log",
                    MathOp::Pow => "pow",
                    MathOp::F64TotalCmp => unreachable!(),
                };
                let _ = write!(self.out, "Math.{m}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_expr_num(a);
                }
                self.out.push(')');
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let use_bi = is_spec_bigint(then_expr) || is_spec_bigint(else_expr);
                self.out.push('(');
                self.emit_expr(cond);
                self.out.push_str(" ? ");
                if use_bi {
                    self.emit_expr_bigint(then_expr);
                } else {
                    self.emit_expr(then_expr);
                }
                self.out.push_str(" : ");
                if use_bi {
                    self.emit_expr_bigint(else_expr);
                } else {
                    self.emit_expr(else_expr);
                }
                self.out.push(')');
            }
            ExprKind::Call { callee, args } => {
                let target = self.module.func(*callee);
                if self.split_exports.get(callee.0 as usize).copied().unwrap_or(false) {
                    let _ = write!(self.out, "__ibx_core_{}(", target.name);
                } else {
                    let _ = write!(self.out, "{}(", target.name);
                }
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_expr(a);
                }
                if self.recursive_fns.get(callee.0 as usize).copied().unwrap_or(false) {
                    if !args.is_empty() {
                        self.out.push_str(", ");
                    }
                    if self.recursive_fns.get(self.func.id.0 as usize).copied().unwrap_or(false) {
                        self.out.push_str("__ibxDepth + 1");
                    } else {
                        self.out.push('0');
                    }
                }
                self.out.push(')');
            }
            ExprKind::StructLit {
                struct_id,
                fields,
                eval_order,
            } => {
                let s = self.module.types.struct_def(*struct_id);
                let order: Vec<usize> = if eval_order.len() == fields.len() {
                    eval_order.clone()
                } else {
                    (0..fields.len()).collect()
                };
                self.out.push_str("({ ");
                for (pos, &i) in order.iter().enumerate() {
                    if pos > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, "{}: ", s.fields[i].name);
                    self.emit_expr(&fields[i]);
                }
                self.out.push_str(" })");
            }
            ExprKind::UnionLit {
                union_id,
                arm_tag,
                struct_id,
                fields,
                eval_order,
            } => {
                let s = self.module.types.struct_def(*struct_id);
                let tag_str = self.module.types.union_def(*union_id).arm_tag_str(*arm_tag);
                let order: Vec<usize> = if eval_order.len() == fields.len() {
                    eval_order.clone()
                } else {
                    (0..fields.len()).collect()
                };
                self.out.push_str("({ ");
                for (pos, &i) in order.iter().enumerate() {
                    if pos > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, "{}: ", s.fields[i].name);
                    if s.fields[i].name == "kind"
                        && let Some(ts) = tag_str
                    {
                        let _ = write!(self.out, "\"{ts}\"");
                    } else {
                        self.emit_expr(&fields[i]);
                    }
                }
                self.out.push_str(" })");
            }
            ExprKind::FieldGet {
                base,
                struct_id,
                field_idx,
            }
            | ExprKind::UnionFieldGet {
                base,
                struct_id,
                field_idx,
                ..
            } => {
                let fname = &self.module.types.struct_def(*struct_id).fields[*field_idx].name;
                self.emit_expr(base);
                let _ = write!(self.out, ".{fname}");
            }
            ExprKind::UnionTag { base, .. } => {
                self.emit_expr(base);
                self.out.push_str(".kind");
            }
            ExprKind::IndexGet {
                buf,
                index,
                unchecked,
            } => {
                if *unchecked && !self.in_old_eval && self.allow_unchecked() {
                    self.emit_expr(buf);
                    self.out.push('[');
                    self.emit_expr_num(index);
                    self.out.push(']');
                } else if is_spec_bigint(index) {
                    self.used.trap = true;
                    self.out.push_str("((__ib, __ii) => (__ii < 0n || __ii >= BigInt(__ib.length)) ? __ibxTrap(\"index out of bounds\") : __ib[Number(__ii)])(");
                    self.emit_expr(buf);
                    self.out.push_str(", ");
                    self.emit_expr(index);
                    self.out.push(')');
                } else {
                    // Zero-call inline bounds check: TypedArray/BytesView/ValueArray elements are never null/undefined,
                    // while OOB reads evaluate to `undefined` and trigger `?? __ibxTrap(...)`.
                    self.used.trap = true;
                    self.out.push('(');
                    self.emit_expr(buf);
                    self.out.push('[');
                    self.emit_expr(index);
                    self.out.push_str("] ?? __ibxTrap(\"index out of bounds\"))");
                }
            }
            ExprKind::LengthGet { buf } => {
                self.emit_expr(buf);
                self.out.push_str(".length");
            }
            ExprKind::SlabAtField {
                slab,
                struct_id,
                index,
                field_idx,
                unchecked,
                range,
            } => {
                // Zero-allocation direct TypedArray load over the IBSL v1 ArrayBuffer (hoisted in counted loops)!
                let sdef = self.module.types.struct_def(*struct_id);
                let fdef = &sdef.fields[*field_idx];
                let stride = sdef.slab_stride.unwrap_or(8);
                let foff = fdef.slab_offset;
                let hoisted = match slab.kind {
                    ExprKind::Local(l) => self.slab_views.iter().rev().find(|h| h.buf == BufRef::Local(l)).map(|h| (h.vf64.clone(), h.vi32.clone(), h.vu32.clone(), h.vpool.clone())),
                    ExprKind::Global(g) => self.slab_views.iter().rev().find(|h| h.buf == BufRef::Global(g)).map(|h| (h.vf64.clone(), h.vi32.clone(), h.vu32.clone(), h.vpool.clone())),
                    _ => None,
                };
                if let Some((lo, hi)) = *range {
                    self.used.ranged_check = true;
                    let _ = write!(self.out, "__ibxRangedCheck(");
                    match fdef.ty {
                        Ty::I32 => {
                            let (s32, o32) = (stride / 4, foff / 4);
                            if let Some((_, vi32, ..)) = hoisted { self.out.push_str(&vi32); self.out.push('['); } else { self.emit_expr(slab); self.out.push_str("._i32["); }
                            self.emit_slab_offset_checked(slab, index, *unchecked, s32, o32);
                            self.out.push(']');
                        }
                        Ty::U32 => {
                            let (s32, o32) = (stride / 4, foff / 4);
                            if let Some((_, _, vu32, _)) = hoisted { self.out.push_str(&vu32); self.out.push('['); } else { self.emit_expr(slab); self.out.push_str("._u32["); }
                            self.emit_slab_offset_checked(slab, index, *unchecked, s32, o32);
                            self.out.push(']');
                        }
                        _ => self.out.push('0'),
                    }
                    let _ = write!(self.out, ", {lo}, {hi})");
                    return;
                }
                match fdef.ty {
                    Ty::F64 => {
                        let s64 = stride / 8;
                        let o64 = foff / 8;
                        if let Some((vf64, ..)) = hoisted {
                            self.out.push_str(&vf64);
                            self.out.push('[');
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._f64[");
                        }
                        self.emit_slab_offset_checked(slab, index, *unchecked, s64, o64);
                        self.out.push(']');
                    }
                    Ty::I32 => {
                        let s32 = stride / 4;
                        let o32 = foff / 4;
                        if let Some((_, vi32, ..)) = hoisted {
                            self.out.push_str(&vi32);
                            self.out.push('[');
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._i32[");
                        }
                        self.emit_slab_offset_checked(slab, index, *unchecked, s32, o32);
                        self.out.push(']');
                    }
                    Ty::U32 => {
                        let s32 = stride / 4;
                        let o32 = foff / 4;
                        if let Some((_, _, vu32, _)) = hoisted {
                            self.out.push_str(&vu32);
                            self.out.push('[');
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._u32[");
                        }
                        self.emit_slab_offset_checked(slab, index, *unchecked, s32, o32);
                        self.out.push(']');
                    }
                    Ty::Bool => {
                        let s32 = stride / 4;
                        let o32 = foff / 4;
                        self.out.push('(');
                        if let Some((_, _, vu32, _)) = hoisted {
                            self.out.push_str(&vu32);
                            self.out.push('[');
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._u32[");
                        }
                        self.emit_slab_offset_checked(slab, index, *unchecked, s32, o32);
                        self.out.push_str("] !== 0)");
                    }
                    Ty::StrSlice | Ty::BytesView => {
                        self.used.slab_str = true;
                        let s32 = stride / 4;
                        let o32 = foff / 4;
                        self.out.push_str("__ibxSlabStr(");
                        if let Some((_, _, vu32, vpool)) = hoisted {
                            let _ = write!(self.out, "{vu32}, {vpool}, ");
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._u32, ");
                            self.emit_expr(slab);
                            self.out.push_str("._pool, ");
                        }
                        self.emit_slab_offset_checked(slab, index, *unchecked, s32, o32);
                        self.out.push(')');
                    }
                    _ => self.out.push('0'),
                }
            }
            ExprKind::SlabRowRev {
                slab,
                index,
                unchecked,
            } => {
                let hoisted = match slab.kind {
                    ExprKind::Local(l) => self.slab_views.iter().rev().find(|h| h.buf == BufRef::Local(l)).map(|h| h.vdir.clone()),
                    ExprKind::Global(g) => self.slab_views.iter().rev().find(|h| h.buf == BufRef::Global(g)).map(|h| h.vdir.clone()),
                    _ => None,
                };
                if let Some(vdir) = hoisted {
                    self.out.push_str(&vdir);
                    self.out.push('[');
                } else {
                    self.emit_expr(slab);
                    self.out.push_str("._dir[");
                }
                self.emit_slab_offset_checked(slab, index, *unchecked, 6, 2);
                self.out.push(']');
            }
            ExprKind::OpenSlab { struct_id, bytes } => {
                self.used.open_slab = true;
                let stride = self.module.types.struct_def(*struct_id).slab_stride.unwrap_or(8);
                self.out.push_str("__ibxOpenSlab(");
                self.emit_expr(bytes);
                let _ = write!(self.out, ", {stride})");
            }
            ExprKind::NewTypedArray { kind, len, .. } => {
                let _ = write!(self.out, "new {}(", kind.js_name());
                self.emit_expr(len);
                self.out.push(')');
            }
            ExprKind::FixedArrayLit { elems, .. } => {
                self.out.push('[');
                for (i, el) in elems.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_expr(el);
                }
                self.out.push(']');
            }
            ExprKind::FixedArrayRepeat { fa_id, fill } => {
                let n = self.module.types.fixed_array_def(*fa_id).len;
                self.out.push_str("(() => { const __fv = ");
                self.emit_expr(fill);
                let _ = write!(self.out, ", __fa = new Array({n}); for (let __i = 0; __i < {n}; __i++) __fa[__i] = __fv; return __fa; }})()");
            }
            ExprKind::FixedArrayInit { fa_id, iv, body } => {
                let n = self.module.types.fixed_array_def(*fa_id).len;
                let iv_name = js_local_name(self.func, *iv);
                let _ = write!(self.out, "(() => {{ const __fa = new Array({n}); for (let {iv_name} = 0; {iv_name} < {n}; {iv_name}++) __fa[{iv_name}] = ");
                self.emit_expr(body);
                let _ = write!(self.out, "; return __fa; }})()");
            }
            ExprKind::FixedArrayWith {
                fa_id,
                base,
                index,
                value,
                unchecked,
            } => {
                let n = self.module.types.fixed_array_def(*fa_id).len;
                let skip = *unchecked && self.allow_unchecked() && !self.opts.force_checked_bounds;
                if !skip {
                    self.used.trap = true;
                }
                self.out.push_str("(() => { const __fb = ");
                self.emit_expr(base);
                self.out.push_str(", __fi = ");
                self.emit_expr(index);
                self.out.push_str(", __fv = ");
                self.emit_expr(value);
                if skip {
                    let _ = write!(
                        self.out,
                        "; const __fa = __fb.slice(); __fa[__fi] = __fv; return __fa; }})()"
                    );
                } else {
                    let _ = write!(
                        self.out,
                        "; if (!(__fi >= 0 && __fi < {n})) __ibxTrap(\"fixedArrayWith index out of bounds\"); const __fa = __fb.slice(); __fa[__fi] = __fv; return __fa; }})()"
                    );
                }
            }
            ExprKind::NewValueArray { .. } => {
                self.out.push_str("[]");
            }
            ExprKind::ValueArrayPush { arr, value } => {
                self.emit_expr(arr);
                self.out.push_str(".push(");
                self.emit_expr(value);
                self.out.push(')');
            }
            ExprKind::ValueArrayPop { arr } => self.emit_va_pop_js(arr),
            ExprKind::ValueArrayClear { arr } => self.emit_va_clear_js(arr),
            ExprKind::Clamp { val, lo, hi, unchecked } => {
                self.emit_clamp_js(val, lo, hi, *unchecked && !self.opts.force_checked_bounds)
            }
            ExprKind::BytesLit(bytes) => {
                let idx = self.byte_lits.len();
                self.byte_lits.push(bytes.clone());
                let _ = write!(self.out, "__ibxB{idx}");
            }
            ExprKind::StrSlice { base, start, end, .. } => {
                self.used.str_slice = true;
                self.out.push_str("__ibxStrSlice(");
                self.emit_expr(base);
                self.out.push_str(", ");
                self.emit_expr(start);
                self.out.push_str(", ");
                self.emit_expr(end);
                self.out.push(')');
            }
            ExprKind::Subarray {
                base,
                start,
                end,
                unchecked,
            } => {
                if *unchecked && !self.in_old_eval && self.allow_unchecked() {
                    self.emit_expr(base);
                    self.out.push_str(".subarray(");
                    self.emit_expr(start);
                    self.out.push_str(", ");
                    self.emit_expr(end);
                    self.out.push(')');
                } else {
                    self.used.subarray = true;
                    self.out.push_str("__ibxSubarray(");
                    self.emit_expr(base);
                    self.out.push_str(", ");
                    self.emit_expr(start);
                    self.out.push_str(", ");
                    self.emit_expr(end);
                    self.out.push(')');
                }
            }
            ExprKind::StrOp { op, args } => {
                let helper = js_str_op_helper(*op, self.used);
                let _ = write!(self.out, "{helper}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_str_triple(a);
                }
                self.out.push(')');
            }
            ExprKind::BinaryRead {
                kind,
                buf,
                offset,
                unchecked,
            } => {
                if *unchecked
                    && !self.in_old_eval
                    && self.allow_unchecked()
                    && let ExprKind::Local(l) = buf.kind
                    && self.hoisted_dvs.contains(&l)
                {
                    let dv = format!("__dv_{}", js_local_name(self.func, l));
                    emit_hoisted_dv_read(self, *kind, &dv, offset);
                    return;
                }
                let helper = js_bin_read_helper(*kind, self.used);
                let _ = write!(self.out, "{helper}(");
                self.emit_expr(buf);
                self.out.push_str(", ");
                self.emit_expr(offset);
                self.out.push(')');
            }
            ExprKind::BufFormatWrite {
                kind,
                buf,
                offset,
                value,
                ..
            } => {
                let helper = match kind {
                    BufFormatKind::Bytes => {
                        self.used.trap = true;
                        self.used.fmt_write_bytes = true;
                        "__ibxWriteBytes"
                    }
                    BufFormatKind::I32Dec => {
                        self.used.trap = true;
                        self.used.fmt_write_i32_dec = true;
                        "__ibxWriteI32Dec"
                    }
                    BufFormatKind::U32Dec => {
                        self.used.trap = true;
                        self.used.fmt_write_u32_dec = true;
                        "__ibxWriteU32Dec"
                    }
                    BufFormatKind::F64Dec => {
                        self.used.trap = true;
                        self.used.fmt_write_f64_dec = true;
                        "__ibxWriteF64Dec"
                    }
                    BufFormatKind::JsonStr => {
                        self.used.trap = true;
                        self.used.fmt_write_json_str = true;
                        "__ibxWriteJsonStr"
                    }
                };
                let _ = write!(self.out, "{helper}(");
                self.emit_expr(buf);
                self.out.push_str(", ");
                self.emit_expr(offset);
                self.out.push_str(", ");
                self.emit_expr(value);
                self.out.push(')');
            }
            ExprKind::ParseF64 {
                buf, start, end, ..
            } => {
                self.used.trap = true;
                self.used.parse_f64 = true;
                self.out.push_str("__ibxParseF64(");
                self.emit_expr(buf);
                self.out.push_str(", ");
                self.emit_expr(start);
                self.out.push_str(", ");
                self.emit_expr(end);
                self.out.push(')');
            }
            ExprKind::SimdLoad { kind, buf, index, .. } => {
                self.used.trap = true;
                self.used.simd = true;
                let h = match kind {
                    SimdKind::F32x4 => "__ibxF32x4Load",
                    SimdKind::I32x4 => "__ibxI32x4Load",
                    SimdKind::U8x16 => "__ibxU8x16Load",
                };
                let _ = write!(self.out, "{h}(");
                self.emit_expr(buf);
                self.out.push_str(", ");
                self.emit_expr(index);
                self.out.push(')');
            }
            ExprKind::SimdOp { op, args } => {
                self.used.simd = true;
                let (h, lane) = match op {
                    SimdOp::F32x4Splat => ("__ibxF32x4Splat", None),
                    SimdOp::F32x4Make => ("__ibxF32x4Make", None),
                    SimdOp::F32x4Add => ("__ibxF32x4Add", None),
                    SimdOp::F32x4Sub => ("__ibxF32x4Sub", None),
                    SimdOp::F32x4Mul => ("__ibxF32x4Mul", None),
                    SimdOp::F32x4Div => ("__ibxF32x4Div", None),
                    SimdOp::F32x4Neg => ("__ibxF32x4Neg", None),
                    SimdOp::F32x4Abs => ("__ibxF32x4Abs", None),
                    SimdOp::F32x4Sqrt => ("__ibxF32x4Sqrt", None),
                    SimdOp::F32x4Min => ("__ibxF32x4Min", None),
                    SimdOp::F32x4Max => ("__ibxF32x4Max", None),
                    SimdOp::F32x4Sum => ("__ibxF32x4Sum", None),
                    SimdOp::F32x4Lane(k) => ("__ibxF32x4Lane", Some(*k)),
                    SimdOp::I32x4Splat => ("__ibxI32x4Splat", None),
                    SimdOp::I32x4Make => ("__ibxI32x4Make", None),
                    SimdOp::I32x4AddWrap => ("__ibxI32x4AddWrap", None),
                    SimdOp::I32x4SubWrap => ("__ibxI32x4SubWrap", None),
                    SimdOp::I32x4MulWrap => ("__ibxI32x4MulWrap", None),
                    SimdOp::I32x4NegWrap => ("__ibxI32x4NegWrap", None),
                    SimdOp::I32x4And => ("__ibxI32x4And", None),
                    SimdOp::I32x4Or => ("__ibxI32x4Or", None),
                    SimdOp::I32x4Xor => ("__ibxI32x4Xor", None),
                    SimdOp::I32x4Min => ("__ibxI32x4Min", None),
                    SimdOp::I32x4Max => ("__ibxI32x4Max", None),
                    SimdOp::I32x4Eq => ("__ibxI32x4Eq", None),
                    SimdOp::I32x4Lt => ("__ibxI32x4Lt", None),
                    SimdOp::I32x4Select => ("__ibxI32x4Select", None),
                    SimdOp::I32x4Lane(k) => ("__ibxI32x4Lane", Some(*k)),
                    SimdOp::U8x16Splat => ("__ibxU8x16Splat", None),
                    SimdOp::U8x16AddWrap => ("__ibxU8x16AddWrap", None),
                    SimdOp::U8x16SubWrap => ("__ibxU8x16SubWrap", None),
                    SimdOp::U8x16And => ("__ibxU8x16And", None),
                    SimdOp::U8x16Or => ("__ibxU8x16Or", None),
                    SimdOp::U8x16Xor => ("__ibxU8x16Xor", None),
                    SimdOp::U8x16Eq => ("__ibxU8x16Eq", None),
                    SimdOp::U8x16Lt => ("__ibxU8x16Lt", None),
                    SimdOp::U8x16Select => ("__ibxU8x16Select", None),
                    SimdOp::U8x16Lane(k) => ("__ibxU8x16Lane", Some(*k)),
                    SimdOp::U8x16Bitmask => ("__ibxU8x16Bitmask", None),
                };
                let _ = write!(self.out, "{h}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_expr(a);
                }
                if let Some(k) = lane {
                    let _ = write!(self.out, ", {k}");
                }
                self.out.push(')');
            }
            ExprKind::ConstTable(data) => emit_js_const_table(data, self.used, self.out),
            ExprKind::ComptimeTable { .. } => unreachable!("ComptimeTable lowered before emit"),
            ExprKind::Old(inner) => {
                let key = std::ptr::from_ref(e) as usize;
                if let Some((_, snap)) = self.old_snapshots.iter().find(|(k, _)| *k == key) {
                    self.out.push_str(snap);
                } else {
                    let prev = self.in_old_eval;
                    self.in_old_eval = true;
                    self.emit_expr(inner);
                    self.in_old_eval = prev;
                }
            }
            ExprKind::ResultVal => {
                if let Some(ref rv) = self.cur_result_var {
                    self.out.push_str(rv);
                } else {
                    self.out.push_str("undefined");
                }
            }
            ExprKind::Quantifier {
                is_forall,
                var,
                lo,
                hi,
                body,
            } => self.emit_quantifier_js(*is_forall, *var, lo, hi, body),
            ExprKind::RangedCheck {
                expr,
                lo,
                hi,
                runtime_checked,
                unchecked,
            } => self.emit_ranged_check_js(
                expr,
                *lo,
                *hi,
                *runtime_checked,
                *unchecked && !self.opts.force_checked_bounds,
            ),
            ExprKind::FnRef(_) | ExprKind::Closure { .. } | ExprKind::CallParam { .. } => {
                self.out.push('0');
            }
        }
    }

    /// Emit `(buf, off, len)` triple for `StrOp` with zero JS allocation on `slab.at(i).strField`!
    fn emit_str_triple(&mut self, e: &Expr) {
        if let ExprKind::SlabAtField {
            slab,
            struct_id,
            index,
            field_idx,
            ..
        } = &e.kind
        {
            let sdef = self.module.types.struct_def(*struct_id);
            let fdef = &sdef.fields[*field_idx];
            if matches!(fdef.ty, Ty::StrSlice | Ty::BytesView) {
                let stride = sdef.slab_stride.unwrap_or(8);
                let s32 = stride / 4;
                let o32 = fdef.slab_offset / 4;
                let hoisted = match slab.kind {
                    ExprKind::Local(l) => self
                        .slab_views
                        .iter()
                        .rev()
                        .find(|h| h.buf == BufRef::Local(l))
                        .map(|h| (h.vu32.clone(), h.vpool.clone())),
                    ExprKind::Global(g) => self
                        .slab_views
                        .iter()
                        .rev()
                        .find(|h| h.buf == BufRef::Global(g))
                        .map(|h| (h.vu32.clone(), h.vpool.clone())),
                    _ => None,
                };
                if let Some((vu32, vpool)) = hoisted {
                    let _ = write!(self.out, "{vpool}, {vu32}[");
                    self.emit_slab_offset(index, s32, o32);
                    let _ = write!(self.out, "], {vu32}[");
                    self.emit_slab_offset(index, s32, o32 + 1);
                    self.out.push(']');
                    return;
                }
                // Non-hoisted slab string field: still zero subarray allocation!
                self.emit_expr(slab);
                self.out.push_str("._pool, ");
                self.emit_expr(slab);
                self.out.push_str("._u32[");
                self.emit_slab_offset(index, s32, o32);
                self.out.push_str("], ");
                self.emit_expr(slab);
                self.out.push_str("._u32[");
                self.emit_slab_offset(index, s32, o32 + 1);
                self.out.push(']');
                return;
            }
        }
        // Fast path for locals, globals, and byte literals (zero re-evaluation).
        if matches!(
            e.kind,
            ExprKind::Local(_) | ExprKind::Global(_) | ExprKind::BytesLit(_)
        ) {
            let saved_idx = if let ExprKind::BytesLit(ref b) = e.kind {
                let idx = self.byte_lits.len();
                self.byte_lits.push(b.clone());
                Some(idx)
            } else {
                None
            };
            if let Some(idx) = saved_idx {
                let _ = write!(self.out, "__ibxB{idx}, 0, __ibxB{idx}.length");
            } else {
                self.emit_expr(e);
                self.out.push_str(", 0, ");
                self.emit_expr(e);
                self.out.push_str(".length");
            }
            return;
        }
        // General expression (e.g. `strSlice(...)` call): evaluate once via IIFE/comma-safe temp?
        // Actually in JS we can evaluate once in the caller or use a tiny temp var; even cleaner,
        // emit `((__s) => ...)`? No — avoid closure alloc! Just use a tiny module scratch `let __ibxT;`:
        // `(__ibxT = <expr>), 0, __ibxT.length` — evaluated strictly left-to-right in JS!
        self.out.push_str("(__ibxT = ");
        self.emit_expr(e);
        self.out.push_str("), 0, __ibxT.length");
    }

    pub(crate) fn contracts_boundary_or_check(&self) -> bool {
        self.opts.contracts == ContractMode::Check
    }
}
