//! Fast zero-runtime Plain JS ES-module emitter (`TypedIR -> Plain JS`).
//!
//! Emits clean, readable JavaScript that runs natively in browsers, Bun, and Node (zero Wasm!)
//! AND feeds directly into `ibex-compile` for `--target ibc` (guaranteeing `js == ibc` parity
//! by construction per LLP 0017).
//!
//! @ref LLP 0017#summary — zero-runtime plain browser JS + --target ibc routing

use std::fmt::Write as _;

use crate::emit_js_rt::{
    UsedHelpers, emit_js_const_table, emit_js_export_domain_checks, emit_js_helpers, empty_js_fn,
    is_spec_bigint, js_bin_read_helper, js_str_op_helper,
};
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
    let mut body = String::with_capacity(module.functions.len() * 512 + 2048);
    let mut used = UsedHelpers::default();
    let mut byte_lits: Vec<Vec<u8>> = Vec::new();

    for g in &module.globals {
        let kw = if g.is_const { "const" } else { "let" };
        let _ = write!(body, "{kw} {} = ", g.name);
        let dummy_fn = empty_js_fn();
        let mut e = JsEmitter {
            module,
            func: &dummy_fn,
            opts,
            recursive_fns: &recursive_fns,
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

    for func in &module.functions {
        let is_rec = recursive_fns.get(func.id.0 as usize).copied().unwrap_or(false);
        if func.exported && opts.esm_exports {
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
        let _ = write!(body, "function {}(", func.name);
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
            body.push_str("__ibxDepth = 0");
        }
        body.push_str(") {\n");
        if is_rec {
            let _ = writeln!(
                body,
                "  if (__ibxDepth >= {IBX_MAX_RECURSION_DEPTH}) throw new RangeError(\"stack depth exceeded\");"
            );
        }
        emit_js_export_domain_checks(module, func, &mut used, &mut body);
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
        let mut req_prefix = 0usize;
        while req_prefix < func.body.len() {
            match &func.body[req_prefix] {
                Stmt::Contract {
                    kind: ContractKind::Requires,
                    cond,
                    label,
                    ..
                } => {
                    e.emit_contract_stmt(ContractKind::Requires, cond, label.as_deref());
                    req_prefix += 1;
                }
                Stmt::Contract {
                    kind: ContractKind::Ensures,
                    ..
                } => {
                    req_prefix += 1;
                }
                _ => break,
            }
        }
        e.emit_fn_contract_entry();
        e.emit_stmts(&func.body[req_prefix..]);
        if !matches!(func.body.last(), Some(Stmt::Return { .. })) {
            e.emit_fn_contract_ensures(None);
        }
        body.push_str("}\n\n");
    }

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
                "const __ibxPrint = typeof print === \"function\" ? print : console.log;"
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
    buf: BufRef,
    vf64: String,
    vi32: String,
    vu32: String,
    vdir: String,
    vpool: String,
}

pub(crate) struct JsEmitter<'a> {
    pub(crate) module: &'a Module,
    pub(crate) func: &'a Function,
    pub(crate) opts: &'a JsEmitOptions,
    recursive_fns: &'a [bool],
    pub(crate) out: &'a mut String,
    pub(crate) indent: usize,
    pub(crate) used: &'a mut UsedHelpers,
    byte_lits: &'a mut Vec<Vec<u8>>,
    slab_views: Vec<JsSlabHoist>,
    pub(crate) old_snapshots: Vec<(usize, String)>,
    pub(crate) old_buf_snaps: Vec<(LocalId, String)>,
    in_old_eval: bool,
    pub(crate) cur_result_var: Option<String>,
    pub(crate) while_measures: Vec<(String, String)>,
    pub(crate) tmp_id: u32,
}

impl<'a> JsEmitter<'a> {
    fn allow_unchecked(&self) -> bool {
        !self.opts.force_checked_bounds
            && (!self.func.unchecked_depends_on_requires || self.opts.contracts != ContractMode::Erase)
    }

    pub(crate) fn write_indent(&mut self) {
        for _ in 0..self.indent {
            self.out.push_str("  ");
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
                let l = &self.func.locals[local.0 as usize];
                let kw = if l.is_const { "const" } else { "let" };
                self.write_indent();
                let _ = write!(self.out, "{kw} {} = ", js_local_name(self.func, *local));
                self.emit_expr(init);
                self.out.push_str(";\n");
            }
            Stmt::Assign { local, value, .. } => {
                self.write_indent();
                let _ = write!(self.out, "{} = ", js_local_name(self.func, *local));
                self.emit_expr(value);
                self.out.push_str(";\n");
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if !(*unchecked && self.allow_unchecked()) {
                    self.used.trap = true;
                    self.write_indent();
                    self.out.push_str("{ const __i = ");
                    self.emit_expr(index);
                    self.out.push_str("; if (!(__i >= 0 && __i < ");
                    self.emit_expr(buf);
                    self.out.push_str(".length)) __ibxTrap(\"index out of bounds\"); ");
                    self.emit_expr(buf);
                    self.out.push_str("[__i] = ");
                    self.emit_expr(value);
                    self.out.push_str("; }\n");
                } else {
                    self.write_indent();
                    self.emit_expr(buf);
                    self.out.push('[');
                    self.emit_expr(index);
                    self.out.push_str("] = ");
                    self.emit_expr(value);
                    self.out.push_str(";\n");
                }
            }
            Stmt::BinaryWrite {
                kind,
                buf,
                offset,
                value,
                ..
            } => {
                let helper = match kind {
                    BinaryKind::U16 => {
                        self.used.bin_write_u16 = true;
                        "__ibxWrite16LE"
                    }
                    BinaryKind::I16 => {
                        self.used.bin_write_i16 = true;
                        "__ibxWrite16LE"
                    }
                    BinaryKind::I32 => {
                        self.used.bin_write_i32 = true;
                        "__ibxWrite32LE"
                    }
                    BinaryKind::U32 => {
                        self.used.bin_write_u32 = true;
                        "__ibxWrite32LE"
                    }
                    BinaryKind::F32 => {
                        self.used.bin_write_f32 = true;
                        "__ibxWriteF32LE"
                    }
                    BinaryKind::F64 => {
                        self.used.bin_write_f64 = true;
                        "__ibxWriteF64LE"
                    }
                    BinaryKind::U16BE => {
                        self.used.bin_write_u16_be = true;
                        "__ibxWrite16BE"
                    }
                    BinaryKind::I16BE => {
                        self.used.bin_write_i16_be = true;
                        "__ibxWrite16BE"
                    }
                    BinaryKind::I32BE => {
                        self.used.bin_write_i32_be = true;
                        "__ibxWrite32BE"
                    }
                    BinaryKind::U32BE => {
                        self.used.bin_write_u32_be = true;
                        "__ibxWrite32BE"
                    }
                    BinaryKind::F32BE => {
                        self.used.bin_write_f32_be = true;
                        "__ibxWriteF32BE"
                    }
                    BinaryKind::F64BE => {
                        self.used.bin_write_f64_be = true;
                        "__ibxWriteF64BE"
                    }
                };
                self.write_indent();
                let _ = write!(self.out, "{helper}(");
                self.emit_expr(buf);
                self.out.push_str(", ");
                self.emit_expr(offset);
                self.out.push_str(", ");
                self.emit_expr(value);
                self.out.push_str(");\n");
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                self.write_indent();
                self.out.push_str("if (");
                self.emit_expr(cond);
                self.out.push_str(") {\n");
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
                    && body
                        .iter()
                        .any(|s| matches!(s, Stmt::Contract { kind: ContractKind::Decreases, .. }));
                if track_dec {
                    self.tmp_id += 1;
                    let has = format!("__dhas_{}", self.tmp_id);
                    let prev = format!("__dprev_{}", self.tmp_id);
                    self.write_indent();
                    let _ = writeln!(self.out, "let {has} = false, {prev} = 0n;");
                    self.while_measures.push((has, prev));
                }
                self.write_indent();
                self.out.push_str("while (");
                self.emit_expr(cond);
                self.out.push_str(") {\n");
                self.indent += 1;
                self.emit_stmts(body);
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
                if track_dec {
                    self.while_measures.pop();
                }
            }
            Stmt::ForCounted(cf) => {
                let iv = js_local_name(self.func, cf.iv);
                let init_v = format!("__init_{}", cf.iv.0);
                let lim = format!("__lim_{}", cf.iv.0);
                let cmp = if cf.step > 0 {
                    if cf.inclusive { "<=" } else { "<" }
                } else if cf.inclusive {
                    ">="
                } else {
                    ">"
                };
                self.write_indent();
                let _ = write!(self.out, "const {init_v} = ");
                self.emit_expr(&cf.init);
                self.out.push_str(";\n");
                self.write_indent();
                let _ = write!(self.out, "const {lim} = ");
                self.emit_expr(&cf.limit);
                self.out.push_str(";\n");
                let saved_slabs = self.slab_views.len();
                for (bidx, &bref) in cf.cert.hoisted_bufs.iter().enumerate() {
                    let max_off = cf.cert.hoisted_max_off.get(bidx).copied().unwrap_or(0);
                    let bty = match bref {
                        BufRef::Local(l) => self.func.locals[l.0 as usize].ty,
                        BufRef::Global(g) => self.module.globals[g.0 as usize].ty,
                    };
                    let bname = match bref {
                        BufRef::Local(l) => js_local_name(self.func, l),
                        BufRef::Global(g) => self.module.globals[g.0 as usize].name.clone(),
                    };
                    let guard_proved = self.allow_unchecked()
                        && cf
                            .cert
                            .hoisted_guard_proved
                            .get(bidx)
                            .copied()
                            .unwrap_or(false);
                    if !guard_proved {
                        if cf.step > 0 {
                            let need_guard =
                                cf.limit_buf != Some(bref) || cf.inclusive || max_off > 0;
                            if need_guard {
                                self.used.trap = true;
                                let extra = (max_off as u64) + u64::from(cf.inclusive);
                                self.write_indent();
                                let _ = writeln!(
                                    self.out,
                                    "if ({init_v} {cmp} {lim} && ({lim} < 0 || {lim} + {extra} > {bname}.length)) __ibxTrap(\"bounds\");"
                                );
                            }
                        } else {
                            self.used.trap = true;
                            let extra = 1u64 + (max_off as u64);
                            self.write_indent();
                            let _ = writeln!(
                                self.out,
                                "if ({init_v} {cmp} {lim} && ({init_v} < 0 || {init_v} + {extra} > {bname}.length)) __ibxTrap(\"bounds\");"
                            );
                        }
                    }
                    if matches!(bty, Ty::SlabView(_)) && !self.slab_views.iter().any(|h| h.buf == bref) {
                        self.tmp_id += 1;
                        let id = self.tmp_id;
                        let vf64 = format!("__sf64_{id}");
                        let vi32 = format!("__si32_{id}");
                        let vu32 = format!("__su32_{id}");
                        let vdir = format!("__sdir_{id}");
                        let vpool = format!("__spool_{id}");
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "const {vf64} = {bname}._f64, {vi32} = {bname}._i32, {vu32} = {bname}._u32, {vdir} = {bname}._dir, {vpool} = {bname}._pool;"
                        );
                        self.slab_views.push(JsSlabHoist {
                            buf: bref,
                            vf64,
                            vi32,
                            vu32,
                            vdir,
                            vpool,
                        });
                    }
                }
                self.write_indent();
                if cf.step == 1 {
                    let _ = writeln!(self.out, "for (let {iv} = {init_v}; {iv} {cmp} {lim}; {iv}++) {{");
                } else if cf.step == -1 {
                    let _ = writeln!(self.out, "for (let {iv} = {init_v}; {iv} {cmp} {lim}; {iv}--) {{");
                } else if cf.step > 0 {
                    let _ = writeln!(self.out, "for (let {iv} = {init_v}; {iv} {cmp} {lim}; {iv} += {}) {{", cf.step);
                } else {
                    let _ = writeln!(self.out, "for (let {iv} = {init_v}; {iv} {cmp} {lim}; {iv} -= {}) {{", -cf.step);
                }
                self.indent += 1;
                self.emit_stmts(&cf.body);
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
                self.slab_views.truncate(saved_slabs);
            }
            Stmt::SwitchUnion {
                scrutinee,
                union_id,
                arms,
                default_body,
                ..
            } => {
                let udef = self.module.types.union_def(*union_id);
                self.write_indent();
                let _ = writeln!(self.out, "switch ({}.kind) {{", js_local_name(self.func, *scrutinee));
                self.indent += 1;
                for a in arms {
                    self.write_indent();
                    if let Some(s) = udef.arm_tag_str(a.tag) {
                        let _ = writeln!(self.out, "case \"{s}\": {{");
                    } else {
                        let _ = writeln!(self.out, "case {}: {{", a.tag);
                    }
                    self.indent += 1;
                    self.emit_stmts(&a.body);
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
                self.write_indent();
                self.out.push_str("switch (");
                self.emit_expr(scrutinee);
                self.out.push_str(") {\n");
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
                let has_ensures = self.contracts_boundary_or_check()
                    && self
                        .func
                        .body
                        .iter()
                        .any(|s| matches!(s, Stmt::Contract { kind: ContractKind::Ensures, .. }));
                if has_ensures {
                    if let Some(v) = value {
                        self.tmp_id += 1;
                        let rtmp = format!("__ret_{}", self.tmp_id);
                        self.write_indent();
                        let _ = write!(self.out, "const {rtmp} = ");
                        self.emit_expr(v);
                        self.out.push_str(";\n");
                        self.emit_fn_contract_ensures(Some(&rtmp));
                        self.write_indent();
                        let _ = writeln!(self.out, "return {rtmp};");
                    } else {
                        self.emit_fn_contract_ensures(None);
                        self.write_indent();
                        self.out.push_str("return;\n");
                    }
                } else {
                    self.write_indent();
                    if let Some(v) = value {
                        self.out.push_str("return ");
                        self.emit_expr(v);
                        self.out.push_str(";\n");
                    } else {
                        self.out.push_str("return;\n");
                    }
                }
            }
            Stmt::Contract {
                kind, cond, label, ..
            } => {
                self.emit_contract_stmt(*kind, cond, label.as_deref());
            }
            Stmt::Fail { code, msg, .. } => {
                self.used.trap = true;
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
                self.out.push_str("__ibxTrap(\"user fail(\" + (");
                self.emit_expr(code);
                let _ = writeln!(self.out, ") + \"): {safe_msg}\");");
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
                self.write_indent();
                self.emit_expr(expr);
                self.out.push_str(";\n");
            }
            Stmt::Print { args, .. } => {
                self.write_indent();
                self.out.push_str("(typeof print === \"function\" ? print : console.log)(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_expr(a);
                }
                self.out.push_str(");\n");
            }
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
                    } else if *op == BinOp::Mul {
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
            ExprKind::IntDiv {
                op,
                left,
                right,
                unchecked,
            } => {
                if *unchecked && self.allow_unchecked() {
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
                };
                let _ = write!(self.out, "{helper}(");
                self.emit_expr_num(left);
                self.out.push_str(", ");
                self.emit_expr_num(right);
                self.out.push(')');
            }
            ExprKind::Cast { to, arg, mode } => {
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
                let _ = write!(self.out, "{}(", self.module.func(*callee).name);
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
            ExprKind::StructLit { struct_id, fields } => {
                let s = self.module.types.struct_def(*struct_id);
                self.out.push_str("({ ");
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, "{}: ", s.fields[i].name);
                    self.emit_expr(f);
                }
                self.out.push_str(" })");
            }
            ExprKind::UnionLit {
                union_id,
                arm_tag,
                struct_id,
                fields,
            } => {
                let s = self.module.types.struct_def(*struct_id);
                let tag_str = self.module.types.union_def(*union_id).arm_tag_str(*arm_tag);
                self.out.push_str("({ ");
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, "{}: ", s.fields[i].name);
                    if s.fields[i].name == "kind"
                        && let Some(ts) = tag_str
                    {
                        let _ = write!(self.out, "\"{ts}\"");
                    } else {
                        self.emit_expr(f);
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
                if *unchecked && self.allow_unchecked() {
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
            ExprKind::NewTypedArray { kind, len } => {
                let _ = write!(self.out, "new {}(", kind.js_name());
                self.emit_expr(len);
                self.out.push(')');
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
            ExprKind::BytesLit(bytes) => {
                let idx = self.byte_lits.len();
                self.byte_lits.push(bytes.clone());
                let _ = write!(self.out, "__ibxB{idx}");
            }
            ExprKind::StrSlice { base, start, end } => {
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
                if *unchecked && self.allow_unchecked() {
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
                ..
            } => {
                let helper = js_bin_read_helper(*kind, self.used);
                let _ = write!(self.out, "{helper}(");
                self.emit_expr(buf);
                self.out.push_str(", ");
                self.emit_expr(offset);
                self.out.push(')');
            }
            ExprKind::ConstTable(data) => emit_js_const_table(data, self.out),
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
            } => {
                let vname = js_local_name(self.func, *var);
                self.out.push_str("((__qlo, __qhi) => { for (let ");
                self.out.push_str(&vname);
                self.out.push_str(" = __qlo; ");
                self.out.push_str(&vname);
                self.out.push_str(" < __qhi; ");
                self.out.push_str(&vname);
                if *is_forall {
                    self.out.push_str("++) { if (!(");
                    self.emit_expr(body);
                    self.out.push_str(")) return false; } return true; })(");
                } else {
                    self.out.push_str("++) { if (");
                    self.emit_expr(body);
                    self.out.push_str(") return true; } return false; })(");
                }
                self.emit_expr_num(lo);
                self.out.push_str(", ");
                self.emit_expr_num(hi);
                self.out.push(')');
            }
            ExprKind::RangedCheck { expr, .. } => self.emit_expr(expr),
            ExprKind::FnRef(_) | ExprKind::CallParam { .. } => {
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

    fn emit_slab_offset_checked(
        &mut self,
        slab: &Expr,
        index: &Expr,
        unchecked: bool,
        stride_elems: u32,
        offset_elems: u32,
    ) {
        if unchecked && self.allow_unchecked() {
            self.emit_slab_offset(index, stride_elems, offset_elems);
        } else {
            self.used.slab_idx = true;
            if stride_elems != 1 {
                self.out.push('(');
            }
            self.out.push_str("__ibxSlabIdx(");
            self.emit_expr(slab);
            self.out.push_str(".length, ");
            self.emit_expr(index);
            self.out.push(')');
            if stride_elems != 1 {
                let _ = write!(self.out, ") * {stride_elems}");
            }
            if offset_elems != 0 {
                let _ = write!(self.out, " + {offset_elems}");
            }
        }
    }

    fn emit_slab_offset(&mut self, index: &Expr, stride_elems: u32, offset_elems: u32) {
        if stride_elems == 1 {
            self.emit_expr(index);
        } else {
            self.out.push('(');
            self.emit_expr(index);
            let _ = write!(self.out, ") * {stride_elems}");
        }
        if offset_elems != 0 {
            let _ = write!(self.out, " + {offset_elems}");
        }
    }

    fn contracts_boundary_or_check(&self) -> bool {
        self.opts.contracts == ContractMode::Check
    }
}
