//! Plain JS statement emission (split from `emit_js.rs`).

use std::fmt::Write as _;

use crate::emit_js::{JsEmitter, JsSlabHoist, js_local_name};
use crate::emit_js_export::{emit_hoisted_dv_write, simple_for_bound_str};
use crate::ir::*;
use crate::types::Ty;

impl<'a> JsEmitter<'a> {
    pub(crate) fn emit_stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.emit_stmt(s);
        }
    }

    pub(crate) fn emit_stmt(&mut self, s: &Stmt) {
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
                let canon_float = self.func.req.bit_exact
                    && matches!(
                        buf.ty,
                        Ty::TypedArray(crate::types::TaKind::F64 | crate::types::TaKind::F32)
                    );
                if canon_float {
                    self.used.canon_f64 = true;
                }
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
                    if canon_float {
                        self.out.push_str("__ibxCanonF64(");
                        self.emit_expr(value);
                        self.out.push(')');
                    } else {
                        self.emit_expr(value);
                    }
                    self.out.push_str("; }\n");
                } else {
                    self.write_indent();
                    self.emit_expr(buf);
                    self.out.push('[');
                    self.emit_expr(index);
                    self.out.push_str("] = ");
                    if canon_float {
                        self.out.push_str("__ibxCanonF64(");
                        self.emit_expr(value);
                        self.out.push(')');
                    } else {
                        self.emit_expr(value);
                    }
                    self.out.push_str(";\n");
                }
            }
            Stmt::SimdStore {
                kind,
                buf,
                index,
                value,
                ..
            } => {
                self.used.trap = true;
                self.used.simd = true;
                let h = match kind {
                    crate::types::SimdKind::F32x4 => "__ibxF32x4Store",
                    crate::types::SimdKind::I32x4 => "__ibxI32x4Store",
                    crate::types::SimdKind::U8x16 => "__ibxU8x16Store",
                };
                self.write_indent();
                let _ = write!(self.out, "{h}(");
                self.emit_expr(buf);
                self.out.push_str(", ");
                self.emit_expr(index);
                self.out.push_str(", ");
                self.emit_expr(value);
                self.out.push_str(");\n");
            }
            Stmt::Sha256CompressBlock { state, src, offset, .. } => {
                self.used.trap = true;
                self.used.sha256 = true;
                self.write_indent();
                self.out.push_str("__ibxSha256CompressBlock(");
                self.emit_expr(state);
                self.out.push_str(", ");
                self.emit_expr(src);
                self.out.push_str(", ");
                self.emit_expr(offset);
                self.out.push_str(");\n");
            }
            Stmt::BinaryWrite {
                kind,
                buf,
                offset,
                value,
                unchecked,
                ..
            } => {
                if *unchecked
                    && self.allow_unchecked()
                    && let ExprKind::Local(l) = buf.kind
                    && self.hoisted_dvs.contains(&l)
                {
                    let dv = format!("__dv_{}", js_local_name(self.func, l));
                    emit_hoisted_dv_write(self, *kind, &dv, offset, value);
                    return;
                }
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
                    BinaryKind::I64 | BinaryKind::U64 => {
                        self.used.i64.bin_write_64 = true;
                        "__ibxWrite64LE"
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
                    BinaryKind::I64BE | BinaryKind::U64BE => {
                        self.used.i64.bin_write_64_be = true;
                        "__ibxWrite64BE"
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
                let cmp = if cf.step > 0 {
                    if cf.inclusive { "<=" } else { "<" }
                } else if cf.inclusive {
                    ">="
                } else {
                    ">"
                };
                // @ref LLP 0020.026#3-settled-design-option-a — omit redundant __init_N / __lim_N for simple bounds
                let init_v = if let Some(s) =
                    simple_for_bound_str(self.func, &cf.init, cf.iv, self.assigned_locals)
                {
                    s
                } else {
                    let tmp = format!("__init_{}", cf.iv.0);
                    self.write_indent();
                    let _ = write!(self.out, "const {tmp} = ");
                    self.emit_expr(&cf.init);
                    self.out.push_str(";\n");
                    tmp
                };
                let lim = if let Some(s) =
                    simple_for_bound_str(self.func, &cf.limit, cf.iv, self.assigned_locals)
                {
                    s
                } else {
                    let tmp = format!("__lim_{}", cf.iv.0);
                    self.write_indent();
                    let _ = write!(self.out, "const {tmp} = ");
                    self.emit_expr(&cf.limit);
                    self.out.push_str(";\n");
                    tmp
                };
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
                exhaustive_proved,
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
                } else if *exhaustive_proved {
                    self.used.trap = true;
                    self.write_indent();
                    self.out.push_str("default: __ibxTrap(\"non-exhaustive switch\");\n");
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
                self.out.push_str(
                    "(typeof globalThis.window === \"undefined\" && typeof print === \"function\" ? print : console.log)(",
                );
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    if matches!(a.ty, Ty::BytesView | Ty::StrSlice) {
                        self.out.push_str("(typeof TextDecoder === \"function\" ? new TextDecoder().decode(");
                        self.emit_expr(a);
                        self.out.push_str(") : String(");
                        self.emit_expr(a);
                        self.out.push_str("))");
                    } else {
                        self.emit_expr(a);
                    }
                }
                self.out.push_str(");\n");
            }
        }
    }

}
