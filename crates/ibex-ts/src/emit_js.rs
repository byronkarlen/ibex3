//! Fast zero-runtime Plain JS ES-module emitter (`TypedIR -> Plain JS`).
//!
//! Emits clean, readable JavaScript that runs natively in browsers, Bun, and Node (zero Wasm!)
//! AND feeds directly into `ibex-compile` for `--target ibc` (guaranteeing `js == ibc` parity
//! by construction per LLP 0017).
//!
//! @ref LLP 0017#summary — zero-runtime plain browser JS + --target ibc routing

use std::fmt::Write as _;

use crate::ir::*;
use crate::types::*;

#[derive(Clone, Debug, Default)]
pub struct JsEmitOptions {
    /// Emit `export` keywords on exported functions (set `false` when compiling standalone `.ibc` scripts).
    pub esm_exports: bool,
    /// Emit standalone `benchMain()` / `main()` runner epilogue (for `node`/`bun`/`ibex3` scripts).
    pub emit_runner: bool,
}

#[derive(Default)]
struct UsedHelpers {
    idiv: bool,
    udiv: bool,
    imod: bool,
    umod: bool,
    open_slab: bool,
    trap: bool,
    check_disjoint: bool,
}

/// Emit clean, zero-runtime ES module JavaScript from `TypedIR`.
pub fn emit_js(module: &Module, opts: &JsEmitOptions) -> String {
    let mut body = String::with_capacity(module.functions.len() * 512 + 2048);
    let mut used = UsedHelpers::default();

    for g in &module.globals {
        let kw = if g.is_const { "const" } else { "let" };
        let _ = write!(body, "{kw} {} = ", g.name);
        let dummy_fn = empty_fn();
        let mut e = JsEmitter {
            module,
            func: &dummy_fn,
            out: &mut body,
            indent: 0,
            used: &mut used,
            slab_views: Vec::new(),
            tmp_id: 0,
        };
        e.emit_expr(&g.init);
        body.push_str(";\n");
    }
    if !module.globals.is_empty() {
        body.push('\n');
    }

    for func in &module.functions {
        if func.exported && opts.esm_exports {
            body.push_str("export ");
        }
        let _ = write!(body, "function {}(", func.name);
        for (i, &pid) in func.params.iter().enumerate() {
            if i > 0 {
                body.push_str(", ");
            }
            let _ = write!(body, "{}", js_local_name(func, pid));
        }
        body.push_str(") {\n");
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
            out: &mut body,
            indent: 1,
            used: &mut used,
            slab_views: Vec::new(),
            tmp_id: 0,
        };
        e.emit_stmts(&func.body);
        body.push_str("}\n\n");
    }

    let mut out = String::with_capacity(body.len() + 1024);
    out.push_str("\"use strict\";\n");
    emit_helpers(&used, &mut out);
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

fn emit_helpers(u: &UsedHelpers, out: &mut String) {
    if u.trap || u.check_disjoint {
        out.push_str("function __ibxTrap(m) { throw new RangeError(\"ibex-ts trap: \" + m); }\n");
    }
    if u.check_disjoint {
        out.push_str(
            "function __ibxCheckDisjoint(a, b) { const ab = a._buf || a.buffer, bb = b._buf || b.buffer; if (ab !== bb) return; const as = a._buf ? a._start : a.byteOffset, ae = a._buf ? a._end : as + a.byteLength, bs = b._buf ? b._start : b.byteOffset, be = b._buf ? b._end : bs + b.byteLength; if (as < be && bs < ae) __ibxTrap(\"aliased mutable buffer\"); }\n",
        );
    }
    if u.idiv {
        out.push_str("function __ibxIdiv(a, b) { return b === 0 ? 0 : ((a / b) | 0); }\n");
    }
    if u.udiv {
        out.push_str("function __ibxUdiv(a, b) { return b === 0 ? 0 : ((a / b) >>> 0); }\n");
    }
    if u.imod {
        out.push_str("function __ibxImod(a, b) { return b === 0 ? 0 : ((a % b) | 0); }\n");
    }
    if u.umod {
        out.push_str("function __ibxUmod(a, b) { return b === 0 ? 0 : ((a % b) >>> 0); }\n");
    }
    if u.open_slab {
        out.push_str(
            r#"function __ibxOpenSlab(buf, expectedStride) {
  const bytes = buf instanceof Uint8Array ? buf : new Uint8Array(buf);
  if (bytes.byteLength < 64) throw new RangeError("ibex-ts trap: slab too short");
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (bytes[0] !== 73 || bytes[1] !== 66 || bytes[2] !== 83 || bytes[3] !== 76) throw new RangeError("ibex-ts trap: bad slab magic");
  if (dv.getUint32(4, true) !== 1) throw new RangeError("ibex-ts trap: bad slab version");
  const rowCount = dv.getUint32(24, true);
  const stride = dv.getUint32(28, true);
  if (stride !== expectedStride || (stride & 7) !== 0) throw new RangeError("ibex-ts trap: slab stride mismatch");
  const dirOff = dv.getUint32(36, true);
  const rowsOff = dv.getUint32(40, true);
  const base = bytes.byteOffset + rowsOff;
  const rowsBytes = rowCount * stride;
  return {
    length: rowCount,
    stride,
    _buf: bytes.buffer,
    _start: bytes.byteOffset,
    _end: bytes.byteOffset + bytes.byteLength,
    _f64: new Float64Array(bytes.buffer, base, rowsBytes >>> 3),
    _i32: new Int32Array(bytes.buffer, base, rowsBytes >>> 2),
    _u32: new Uint32Array(bytes.buffer, base, rowsBytes >>> 2),
    _dir: new Uint32Array(bytes.buffer, bytes.byteOffset + dirOff, rowCount * 6),
  };
}
"#,
        );
    }
}

fn empty_fn() -> Function {
    Function {
        id: FnId(0),
        name: String::new(),
        sym: SymId(0),
        exported: false,
        params: Vec::new(),
        ret_ty: Ty::Void,
        locals: Vec::new(),
        body: Vec::new(),
        req: CertReq::default(),
        entry_exclusivity_pairs: Vec::new(),
        span: 0,
    }
}

fn js_local_name(func: &Function, id: LocalId) -> String {
    let l = &func.locals[id.0 as usize];
    if l.is_param {
        l.name.clone()
    } else {
        format!("{}_{}", l.name, id.0)
    }
}

struct JsEmitter<'a> {
    module: &'a Module,
    func: &'a Function,
    out: &'a mut String,
    indent: usize,
    used: &'a mut UsedHelpers,
    /// Hoisted SlabView typed array properties `(buf, f64_var, i32_var, u32_var, dir_var)` for counted loops.
    slab_views: Vec<(BufRef, String, String, String, String)>,
    tmp_id: u32,
}

impl<'a> JsEmitter<'a> {
    fn write_indent(&mut self) {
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
                if !*unchecked {
                    self.used.trap = true;
                    self.write_indent();
                    self.out.push_str("{ const __i = ");
                    self.emit_expr(index);
                    self.out.push_str("; if (__i < 0 || __i >= ");
                    self.emit_expr(buf);
                    self.out.push_str(".length) __ibxTrap(\"index out of bounds\"); ");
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
                self.write_indent();
                self.out.push_str("while (");
                self.emit_expr(cond);
                self.out.push_str(") {\n");
                self.indent += 1;
                self.emit_stmts(body);
                self.indent -= 1;
                self.write_indent();
                self.out.push_str("}\n");
            }
            Stmt::ForCounted(cf) => {
                let iv = js_local_name(self.func, cf.iv);
                let lim = format!("__lim_{}", cf.iv.0);
                let cmp = if cf.inclusive { "<=" } else { "<" };
                self.write_indent();
                let _ = write!(self.out, "const {lim} = ");
                self.emit_expr(&cf.limit);
                self.out.push_str(";\n");
                let saved_slabs = self.slab_views.len();
                for &bref in &cf.cert.hoisted_bufs {
                    let bty = match bref {
                        BufRef::Local(l) => self.func.locals[l.0 as usize].ty,
                        BufRef::Global(g) => self.module.globals[g.0 as usize].ty,
                    };
                    let bname = match bref {
                        BufRef::Local(l) => js_local_name(self.func, l),
                        BufRef::Global(g) => self.module.globals[g.0 as usize].name.clone(),
                    };
                    let need_guard = cf.limit_buf != Some(bref) || cf.inclusive;
                    if need_guard {
                        self.used.trap = true;
                        self.write_indent();
                        if cf.inclusive {
                            let _ = writeln!(
                                self.out,
                                "if ({lim} >= 0 && {lim} + 1 > {bname}.length) __ibxTrap(\"bounds\");"
                            );
                        } else {
                            let _ = writeln!(
                                self.out,
                                "if ({lim} > 0 && {lim} > {bname}.length) __ibxTrap(\"bounds\");"
                            );
                        }
                    }
                    if matches!(bty, Ty::SlabView(_)) && !self.slab_views.iter().any(|(k, ..)| *k == bref) {
                        self.tmp_id += 1;
                        let id = self.tmp_id;
                        let vf64 = format!("__sf64_{id}");
                        let vi32 = format!("__si32_{id}");
                        let vu32 = format!("__su32_{id}");
                        let vdir = format!("__sdir_{id}");
                        self.write_indent();
                        let _ = writeln!(
                            self.out,
                            "const {vf64} = {bname}._f64, {vi32} = {bname}._i32, {vu32} = {bname}._u32, {vdir} = {bname}._dir;"
                        );
                        self.slab_views.push((bref, vf64, vi32, vu32, vdir));
                    }
                }
                self.write_indent();
                let _ = write!(self.out, "for (let {iv} = ");
                self.emit_expr(&cf.init);
                if cf.step == 1 {
                    let _ = writeln!(self.out, "; {iv} {cmp} {lim}; {iv}++) {{");
                } else {
                    let _ = writeln!(self.out, "; {iv} {cmp} {lim}; {iv} += {}) {{", cf.step);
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
                arms,
                default_body,
                ..
            } => {
                self.write_indent();
                let _ = writeln!(self.out, "switch ({}.kind) {{", js_local_name(self.func, *scrutinee));
                self.indent += 1;
                for a in arms {
                    self.write_indent();
                    let _ = writeln!(self.out, "case {}: {{", a.tag);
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
                self.write_indent();
                if let Some(v) = value {
                    self.out.push_str("return ");
                    self.emit_expr(v);
                    self.out.push_str(";\n");
                } else {
                    self.out.push_str("return;\n");
                }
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

    fn emit_expr(&mut self, e: &Expr) {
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
            ExprKind::LitBool(b) => {
                self.out.push_str(if *b { "true" } else { "false" });
            }
            ExprKind::Local(l) => {
                self.out.push_str(&js_local_name(self.func, *l));
            }
            ExprKind::Global(g) => {
                self.out.push_str(&self.module.globals[g.0 as usize].name);
            }
            ExprKind::Un { op, arg } => match op {
                UnOp::Neg => {
                    if arg.ty == Ty::I32 {
                        self.out.push_str("((-");
                        self.emit_expr(arg);
                        self.out.push_str(") | 0)");
                    } else if arg.ty == Ty::U32 {
                        self.out.push_str("((-");
                        self.emit_expr(arg);
                        self.out.push_str(") >>> 0)");
                    } else {
                        self.out.push_str("(-");
                        self.emit_expr(arg);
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
                    self.emit_expr(arg);
                    self.out.push(')');
                }
            },
            ExprKind::Bin { op, left, right } => self.emit_bin(*op, left, right),
            ExprKind::IntDiv { op, left, right } => {
                let helper = match op {
                    IntDivOp::Idiv => {
                        self.used.idiv = true;
                        "__ibxIdiv"
                    }
                    IntDivOp::Udiv => {
                        self.used.udiv = true;
                        "__ibxUdiv"
                    }
                    IntDivOp::Imod => {
                        self.used.imod = true;
                        "__ibxImod"
                    }
                    IntDivOp::Umod => {
                        self.used.umod = true;
                        "__ibxUmod"
                    }
                };
                let _ = write!(self.out, "{helper}(");
                self.emit_expr(left);
                self.out.push_str(", ");
                self.emit_expr(right);
                self.out.push(')');
            }
            ExprKind::Cast { to, arg } => match (*to, arg.ty) {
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
                (Ty::F64, Ty::Bool) => {
                    self.out.push('(');
                    self.emit_expr(arg);
                    self.out.push_str(" ? 1 : 0)");
                }
                _ => self.emit_expr(arg),
            },
            ExprKind::Math { op, args } => {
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
                };
                let _ = write!(self.out, "Math.{m}(");
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.emit_expr(a);
                }
                self.out.push(')');
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.out.push('(');
                self.emit_expr(cond);
                self.out.push_str(" ? ");
                self.emit_expr(then_expr);
                self.out.push_str(" : ");
                self.emit_expr(else_expr);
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
                struct_id, fields, ..
            } => {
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
                if *unchecked {
                    self.emit_expr(buf);
                    self.out.push('[');
                    self.emit_expr(index);
                    self.out.push(']');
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
                ..
            } => {
                // Zero-allocation direct TypedArray load over the IBSL v1 ArrayBuffer (hoisted in counted loops)!
                let sdef = self.module.types.struct_def(*struct_id);
                let fdef = &sdef.fields[*field_idx];
                let stride = sdef.slab_stride.unwrap_or(8);
                let foff = fdef.slab_offset;
                let hoisted = match slab.kind {
                    ExprKind::Local(l) => self.slab_views.iter().rev().find(|(k, ..)| *k == BufRef::Local(l)).cloned(),
                    ExprKind::Global(g) => self.slab_views.iter().rev().find(|(k, ..)| *k == BufRef::Global(g)).cloned(),
                    _ => None,
                };
                match fdef.ty {
                    Ty::F64 => {
                        let s64 = stride / 8;
                        let o64 = foff / 8;
                        if let Some((_, vf64, ..)) = hoisted {
                            self.out.push_str(&vf64);
                            self.out.push('[');
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._f64[");
                        }
                        self.emit_slab_offset(index, s64, o64);
                        self.out.push(']');
                    }
                    Ty::I32 => {
                        let s32 = stride / 4;
                        let o32 = foff / 4;
                        if let Some((_, _, vi32, ..)) = hoisted {
                            self.out.push_str(&vi32);
                            self.out.push('[');
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._i32[");
                        }
                        self.emit_slab_offset(index, s32, o32);
                        self.out.push(']');
                    }
                    Ty::U32 => {
                        let s32 = stride / 4;
                        let o32 = foff / 4;
                        if let Some((_, _, _, vu32, _)) = hoisted {
                            self.out.push_str(&vu32);
                            self.out.push('[');
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._u32[");
                        }
                        self.emit_slab_offset(index, s32, o32);
                        self.out.push(']');
                    }
                    Ty::Bool => {
                        let s32 = stride / 4;
                        let o32 = foff / 4;
                        self.out.push('(');
                        if let Some((_, _, _, vu32, _)) = hoisted {
                            self.out.push_str(&vu32);
                            self.out.push('[');
                        } else {
                            self.emit_expr(slab);
                            self.out.push_str("._u32[");
                        }
                        self.emit_slab_offset(index, s32, o32);
                        self.out.push_str("] !== 0)");
                    }
                    _ => self.out.push('0'),
                }
            }
            ExprKind::SlabRowRev { slab, index, .. } => {
                let hoisted = match slab.kind {
                    ExprKind::Local(l) => self.slab_views.iter().rev().find(|(k, ..)| *k == BufRef::Local(l)).cloned(),
                    ExprKind::Global(g) => self.slab_views.iter().rev().find(|(k, ..)| *k == BufRef::Global(g)).cloned(),
                    _ => None,
                };
                if let Some((_, _, _, _, vdir)) = hoisted {
                    self.out.push_str(&vdir);
                    self.out.push_str("[(");
                } else {
                    self.emit_expr(slab);
                    self.out.push_str("._dir[(");
                }
                self.emit_expr(index);
                self.out.push_str(") * 6 + 2]");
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
        }
    }

    fn emit_bin(&mut self, op: BinOp, left: &Expr, right: &Expr) {
        if left.ty == Ty::I32 {
            match op {
                BinOp::Add => {
                    self.out.push_str("((");
                    self.emit_expr(left);
                    self.out.push_str(" + ");
                    self.emit_expr(right);
                    self.out.push_str(") | 0)");
                    return;
                }
                BinOp::Sub => {
                    self.out.push_str("((");
                    self.emit_expr(left);
                    self.out.push_str(" - ");
                    self.emit_expr(right);
                    self.out.push_str(") | 0)");
                    return;
                }
                BinOp::Mul => {
                    self.out.push_str("Math.imul(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                _ => {}
            }
        }
        if left.ty == Ty::U32 {
            match op {
                BinOp::Add => {
                    self.out.push_str("((");
                    self.emit_expr(left);
                    self.out.push_str(" + ");
                    self.emit_expr(right);
                    self.out.push_str(") >>> 0)");
                    return;
                }
                BinOp::Sub => {
                    self.out.push_str("((");
                    self.emit_expr(left);
                    self.out.push_str(" - ");
                    self.emit_expr(right);
                    self.out.push_str(") >>> 0)");
                    return;
                }
                BinOp::Mul => {
                    self.out.push_str("(Math.imul(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push_str(") >>> 0)");
                    return;
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl => {
                    let sym = match op {
                        BinOp::BitAnd => "&",
                        BinOp::BitOr => "|",
                        BinOp::BitXor => "^",
                        _ => "<<",
                    };
                    self.out.push_str("((");
                    self.emit_expr(left);
                    let _ = write!(self.out, " {sym} ");
                    self.emit_expr(right);
                    self.out.push_str(") >>> 0)");
                    return;
                }
                _ => {}
            }
        }
        let sym = match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::UShr => ">>>",
            BinOp::Eq => "===",
            BinOp::Neq => "!==",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        };
        self.out.push('(');
        self.emit_expr(left);
        let _ = write!(self.out, " {sym} ");
        self.emit_expr(right);
        self.out.push(')');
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
}
