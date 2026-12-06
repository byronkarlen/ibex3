//! Fast single-buffer GNU C11 code generator for Ibex TS (`TypedIR -> C11`).
//!
//! Enforces `bounds-eliminated` (frontend-emitted pre-loop check + unchecked raw pointer indexing)
//! and `disjoint-buffers` (pre-loop overlap check + `restrict`-qualified fast loops) directly in
//! emitted C11, compiled with `-ffp-contract=off -fno-fast-math` for IEEE-exact parity.
//!
//! @ref LLP 0017#2-codegen-enforced-efficiency-certification---certify — C11 codegen enforcement

use std::fmt::Write as _;


use crate::emit_c_rt::{IBX_KERNEL_H, emit_standalone_main};
use crate::ir::*;
use crate::types::*;

#[derive(Clone, Debug)]
pub struct CEmitOptions {
    /// Emit standalone `int main(int argc, char **argv)` harness.
    pub emit_main: bool,
    /// Prefix for exported C/Rust FFI symbols (default: `""` so exported functions keep clean names).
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

/// Emit a complete standalone or FFI-ready GNU C11 translation unit from `TypedIR`.
pub fn emit_c(module: &Module, opts: &CEmitOptions) -> String {
    let mut out = String::with_capacity(module.functions.len() * 1024 + 8192);
    out.push_str(IBX_KERNEL_H);
    out.push('\n');

    emit_type_defs(module, &mut out);
    emit_globals(module, &mut out);
    emit_fn_prototypes(module, opts, &mut out);

    for func in &module.functions {
        let mut fe = FnCEmitter {
            module,
            func,
            opts,
            out: &mut out,
            indent: 1,
            ptr_aliases: Vec::new(),
            slab_aliases: Vec::new(),
            tmp_counter: 0,
        };
        fe.emit_fn();
    }

    if opts.emit_main {
        emit_standalone_main(module, opts, &mut out);
    }
    out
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
    // Emit structs in topological order (simple iterative pass for nested structs).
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
                    let _ = writeln!(out, "    uint8_t _empty;");
                } else {
                    for f in &s.fields {
                        let _ = writeln!(out, "    {} f_{};", c_type(&module.types, f.ty), f.name);
                    }
                }
                let _ = writeln!(out, "}} IbxS_{};", s.name);
                let _ = writeln!(
                    out,
                    "_Static_assert(sizeof(IbxS_{}) == {}u, \"struct layout mismatch\");\n",
                    s.name, s.c_size
                );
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

    // Emit contiguous ValueArray<T> containers for every struct and discriminated union.
    for s in &module.types.structs {
        let name = &s.name;
        let _ = writeln!(
            out,
            "typedef struct {{ IbxS_{name} *ptr; uint32_t len; uint32_t cap; }} IbxVA_{name};"
        );
        let _ = writeln!(
            out,
            "static inline IbxVA_{name} ibx_new_va_{name}(int32_t cap) {{\n    if (cap < 0) ibx_trap(\"negative ValueArray cap\");\n    uint32_t c = cap > 0 ? (uint32_t)cap : 0u;\n    IbxS_{name} *p = c ? (IbxS_{name} *)malloc((size_t)c * sizeof(IbxS_{name})) : NULL;\n    if (c && !p) ibx_trap(\"oom\");\n    return (IbxVA_{name}){{ p, 0u, c }};\n}}"
        );
        let _ = writeln!(
            out,
            "static inline uint32_t ibx_push_va_{name}(IbxVA_{name} *a, IbxS_{name} v) {{\n    if (a->len >= a->cap) {{\n        uint32_t nc = a->cap ? a->cap * 2u : 16u;\n        IbxS_{name} *np = (IbxS_{name} *)realloc(a->ptr, (size_t)nc * sizeof(IbxS_{name}));\n        if (!np) ibx_trap(\"oom\");\n        a->ptr = np;\n        a->cap = nc;\n    }}\n    a->ptr[a->len++] = v;\n    return a->len;\n}}\n"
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
            "static inline IbxVA_U_{name} ibx_new_va_u_{name}(int32_t cap) {{\n    if (cap < 0) ibx_trap(\"negative ValueArray cap\");\n    uint32_t c = cap > 0 ? (uint32_t)cap : 0u;\n    IbxU_{name} *p = c ? (IbxU_{name} *)malloc((size_t)c * sizeof(IbxU_{name})) : NULL;\n    if (c && !p) ibx_trap(\"oom\");\n    return (IbxVA_U_{name}){{ p, 0u, c }};\n}}"
        );
        let _ = writeln!(
            out,
            "static inline uint32_t ibx_push_va_u_{name}(IbxVA_U_{name} *a, IbxU_{name} v) {{\n    if (a->len >= a->cap) {{\n        uint32_t nc = a->cap ? a->cap * 2u : 16u;\n        IbxU_{name} *np = (IbxU_{name} *)realloc(a->ptr, (size_t)nc * sizeof(IbxU_{name}));\n        if (!np) ibx_trap(\"oom\");\n        a->ptr = np;\n        a->cap = nc;\n    }}\n    a->ptr[a->len++] = v;\n    return a->len;\n}}\n"
        );
    }
}

fn emit_globals(module: &Module, out: &mut String) {
    for g in &module.globals {
        match &g.init.kind {
            ExprKind::ConstTable(data) => {
                let kind = data.ta_kind();
                let (c_elem, arr_ty, len) = (
                    kind.c_elem(),
                    kind.c_arr_type(),
                    match data {
                        ConstTableData::F64(v) => v.len(),
                        ConstTableData::F32(v) => v.len(),
                        ConstTableData::I32(v) => v.len(),
                        ConstTableData::U32(v) => v.len(),
                        ConstTableData::U8(v) => v.len(),
                    },
                );
                let _ = write!(out, "static {c_elem} g_tbl_{}[{}] = {{ ", g.name, len.max(1));
                crate::emit_c_expr::write_const_table_elems(data, out);
                let _ = writeln!(out, " }};");
                let _ = writeln!(
                    out,
                    "static {arr_ty} g_{} = {{ g_tbl_{}, {len}u }};",
                    g.name, g.name
                );
            }
            ExprKind::BytesLit(bytes) => {
                let _ = write!(out, "static IbxBytesView g_{} = {{ (const uint8_t *)", g.name);
                crate::emit_c_expr::write_c_byte_string(bytes, out);
                let _ = writeln!(out, ", {}u }};", bytes.len());
            }
            ExprKind::LitI32(v) => {
                if *v == i32::MIN {
                    let _ = writeln!(out, "static int32_t g_{} = (-2147483647 - 1);", g.name);
                } else {
                    let _ = writeln!(out, "static int32_t g_{} = {v};", g.name);
                }
            }
            ExprKind::LitU32(v) => {
                let _ = writeln!(out, "static uint32_t g_{} = {v}u;", g.name);
            }
            ExprKind::LitF64(v) if v.is_finite() => {
                let s = format!("{v:?}");
                if s.contains('.') || s.contains('e') || s.contains('E') {
                    let _ = writeln!(out, "static double g_{} = {s};", g.name);
                } else {
                    let _ = writeln!(out, "static double g_{} = {s}.0;", g.name);
                }
            }
            ExprKind::LitBool(b) => {
                let _ = writeln!(out, "static uint8_t g_{} = {}u;", g.name, u8::from(*b));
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
        format!("fn_{}_{}", f.id.0, f.name)
    }
}

pub(crate) fn emit_fn_signature(module: &Module, f: &Function, prefix: &str, out: &mut String) {
    let linkage = if f.exported { "" } else { "static inline " };
    let sym = c_fn_symbol(f, prefix);
    out.push_str(linkage);
    write_c_type(&module.types, f.ret_ty, out);
    let _ = write!(out, " {sym}(");
    if f.params.is_empty() {
        out.push_str("void");
    } else {
        for (idx, &pid) in f.params.iter().enumerate() {
            if idx > 0 {
                out.push_str(", ");
            }
            let p = &f.locals[pid.0 as usize];
            write_c_type(&module.types, p.ty, out);
            let _ = write!(out, " l_{}", pid.0);
        }
    }
    out.push(')');
}

fn emit_fn_prototypes(module: &Module, opts: &CEmitOptions, out: &mut String) {
    for f in &module.functions {
        emit_fn_signature(module, f, &opts.symbol_prefix, out);
        out.push_str(";\n");
    }
    out.push('\n');

    // Emit global initializer function after prototypes so globals can call helper functions!
    let _ = writeln!(out, "void {}ibx_init_globals(void) {{", opts.symbol_prefix);
    let dummy_fn = Function {
        id: FnId(0),
        name: "ibx_init_globals".into(),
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
        fe.write_indent();
        let _ = write!(fe.out, "g_{} = ", g.name);
        fe.emit_expr(&g.init);
        fe.out.push_str(";\n");
    }
    fe.out.push_str("}\n\n");
}

pub(crate) struct FnCEmitter<'a> {
    pub(crate) module: &'a Module,
    pub(crate) func: &'a Function,
    pub(crate) opts: &'a CEmitOptions,
    pub(crate) out: &'a mut String,
    pub(crate) indent: usize,
    /// Active raw pointer variable name (often `restrict`-qualified) for hoisted buffers in loops.
    pub(crate) ptr_aliases: Vec<(BufRef, String)>,
    /// Active cached `(rows_ptr, dir_ptr, pool_ptr, pool_len)` variable names for hoisted `SlabView`s.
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

    fn write_indent(&mut self) {
        for _ in 0..self.indent {
            self.out.push_str("    ");
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.tmp_counter += 1;
        format!("_{prefix}_{}", self.tmp_counter)
    }

    fn emit_fn(&mut self) {
        emit_fn_signature(self.module, self.func, &self.opts.symbol_prefix, self.out);
        self.out.push_str(" {\n");
        // Entry-checked `&mut` buffer exclusivity (LLP 0017.001 §2.2): traps identically in C11 & JS
        // on any byte-range overlap between a mutable buffer parameter and any other buffer parameter.
        for &(a, b) in &self.func.entry_exclusivity_pairs {
            self.emit_byte_exclusivity_guard(a, b);
        }
        self.emit_stmts(&self.func.body);
        self.out.push_str("}\n\n");
    }

    fn emit_byte_exclusivity_guard(&mut self, a: LocalId, b: LocalId) {
        let a_ty = self.func.locals[a.0 as usize].ty;
        let b_ty = self.func.locals[b.0 as usize].ty;
        let ae = format!("l_{}", a.0);
        let be = format!("l_{}", b.0);
        let (as0, ae0) = buf_byte_range(a_ty, &ae);
        let (bs0, be0) = buf_byte_range(b_ty, &be);
        self.write_indent();
        let _ = writeln!(
            self.out,
            "if ((uintptr_t)({as0}) < (uintptr_t)({be0}) && (uintptr_t)({bs0}) < (uintptr_t)({ae0})) ibx_trap(\"aliased mutable buffer\");"
        );
        if matches!(b_ty, Ty::SlabView(_)) {
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if ((uintptr_t)({as0}) < (uintptr_t)({be}.dir + (size_t){be}.len * 24u) && (uintptr_t)({be}.dir) < (uintptr_t)({ae0})) ibx_trap(\"aliased mutable buffer\");"
            );
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if ((uintptr_t)({as0}) < (uintptr_t)({be}.pool + (size_t){be}.pool_len) && (uintptr_t)({be}.pool) < (uintptr_t)({ae0})) ibx_trap(\"aliased mutable buffer\");"
            );
        }
        if matches!(a_ty, Ty::SlabView(_)) {
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if ((uintptr_t)({ae}.dir) < (uintptr_t)({be0}) && (uintptr_t)({bs0}) < (uintptr_t)({ae}.dir + (size_t){ae}.len * 24u)) ibx_trap(\"aliased mutable buffer\");"
            );
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if ((uintptr_t)({ae}.pool) < (uintptr_t)({be0}) && (uintptr_t)({bs0}) < (uintptr_t)({ae}.pool + (size_t){ae}.pool_len)) ibx_trap(\"aliased mutable buffer\");"
            );
        }
    }

    fn buf_c_expr(&self, b: BufRef) -> String {
        match b {
            BufRef::Local(l) => format!("l_{}", l.0),
            BufRef::Global(g) => format!("g_{}", self.module.globals[g.0 as usize].name),
        }
    }

    fn buf_ty(&self, b: BufRef) -> Ty {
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
                self.write_indent();
                write_c_type(&self.module.types, ty, self.out);
                let _ = write!(self.out, " l_{} = ", local.0);
                self.emit_expr(init);
                self.out.push_str(";\n");
            }
            Stmt::Assign { local, value, .. } => {
                self.write_indent();
                let _ = write!(self.out, "l_{} = ", local.0);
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
                self.write_indent();
                let _ = write!(self.out, "{helper}((");
                self.emit_expr(buf);
                self.out.push_str(").ptr, (");
                self.emit_expr(buf);
                self.out.push_str(").len, ");
                if offset.ty == Ty::U32 {
                    self.out.push_str("(int64_t)(uint32_t)(");
                    self.emit_expr(offset);
                    self.out.push_str("), ");
                } else {
                    self.out.push_str("(int64_t)(");
                    self.emit_expr(offset);
                    self.out.push_str("), ");
                }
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
                for (idx, a) in args.iter().enumerate() {
                    if idx > 0 {
                        self.out.push_str("putchar(' '); ");
                    }
                    match a.ty {
                        Ty::F64 => {
                            self.out.push_str("printf(\"%.17g\", ");
                            self.emit_expr(a);
                            self.out.push_str("); ");
                        }
                        Ty::I32 => {
                            self.out.push_str("printf(\"%d\", ");
                            self.emit_expr(a);
                            self.out.push_str("); ");
                        }
                        Ty::U32 => {
                            self.out.push_str("printf(\"%u\", ");
                            self.emit_expr(a);
                            self.out.push_str("); ");
                        }
                        Ty::Bool => {
                            self.out.push_str("fputs((");
                            self.emit_expr(a);
                            self.out.push_str(") ? \"true\" : \"false\", stdout); ");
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

        self.write_indent();
        let _ = write!(self.out, "const {iv_c} {init_var} = ");
        self.emit_expr(&cf.init);
        self.out.push_str(";\n");

        self.write_indent();
        let _ = write!(self.out, "const {iv_c} {lim_var} = ");
        self.emit_expr(&cf.limit);
        self.out.push_str(";\n");

        // Emit ONE hoisted pre-loop bounds guard per certified hoisted buffer (including stencil offsets & downward loops)!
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
                            "if ({run_cond} && ((uint64_t){lim_var} + {extra}u) > (uint64_t){be}.len) ibx_trap(\"bounds\");"
                        );
                    } else if max_off > 0 {
                        let _ = writeln!(
                            self.out,
                            "if ({run_cond} && ({lim_var} < 0 || ((uint64_t)(uint32_t){lim_var} + {extra}u) > (uint64_t){be}.len || ((uint64_t)(uint32_t){lim_var} + {extra}u) > 2147483647u)) ibx_trap(\"bounds\");"
                        );
                    } else {
                        let _ = writeln!(
                            self.out,
                            "if ({run_cond} && ({lim_var} < 0 || ((uint64_t)(uint32_t){lim_var} + {extra}u) > (uint64_t){be}.len)) ibx_trap(\"bounds\");"
                        );
                    }
                }
            } else {
                // Downward counted loop: max accessed index is `init + max_off` when the loop runs at least once.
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
                        "if ({run_cond} && ({init_var} < 0 || ((uint64_t)(uint32_t){init_var} + {extra}u) > (uint64_t){be}.len || ((uint64_t)(uint32_t){init_var} + {extra}u) > 2147483647u)) ibx_trap(\"bounds\");"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "if ({run_cond} && ({init_var} < 0 || ((uint64_t)(uint32_t){init_var} + 1u) > (uint64_t){be}.len)) ibx_trap(\"bounds\");"
                    );
                }
            }
        }

        // Check if we should emit a `disjoint-buffers` runtime overlap check + `restrict` fast path!
        let has_alias_branch = !cf.cert.alias_guard_pairs.is_empty() && !cf.cert.restrict_bufs.is_empty();
        if has_alias_branch {
            self.write_indent();
            self.out.push_str("if (");
            for (idx, &(a, b)) in cf.cert.alias_guard_pairs.iter().enumerate() {
                if idx > 0 {
                    self.out.push_str(" && ");
                }
                let ae = self.buf_c_expr(a);
                let be = self.buf_c_expr(b);
                let a_end = self.buf_end_expr(a, &ae);
                let b_end = self.buf_end_expr(b, &be);
                let a_start = self.buf_start_expr(a, &ae);
                let b_start = self.buf_start_expr(b, &be);
                let _ = write!(
                    self.out,
                    "((uintptr_t)({a_end}) <= (uintptr_t)({b_start}) || (uintptr_t)({b_end}) <= (uintptr_t)({a_start}))"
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
            // Single writer or read-only buffers -> directly use `restrict` on read-only/single-writer pointers!
            let use_restrict = cf.cert.disjoint_buffers;
            self.emit_counted_for_inner(cf, &init_var, &lim_var, use_restrict);
        }

        self.indent -= 1;
        self.write_indent();
        self.out.push_str("}\n");
    }

    fn buf_start_expr(&self, b: BufRef, expr: &str) -> String {
        match self.buf_ty(b) {
            Ty::SlabView(_) => format!("{expr}.rows"),
            _ => format!("{expr}.ptr"),
        }
    }

    fn buf_end_expr(&self, b: BufRef, expr: &str) -> String {
        match self.buf_ty(b) {
            Ty::SlabView(_) => format!("({expr}.rows + (size_t){expr}.len * (size_t){expr}.stride)"),
            _ => format!("({expr}.ptr + {expr}.len)"),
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

        // Hoist raw buffer/slab pointers before the loop header!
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
                    self.slab_aliases.push((bref, rname, dname, pname, plname));
                }
                _ => {}
            }
        }

        if use_restrict
            && cf.cert.bounds_eliminated
            && cf.cert.disjoint_buffers
            && cf.cert.no_alloc
            && cf.step.abs() == 1
        {
            self.out.push_str("#ifdef __clang__\n#pragma clang loop vectorize(enable)\n#endif\n");
        }

        let cmp = if cf.step > 0 {
            if cf.inclusive { "<=" } else { "<" }
        } else if cf.inclusive {
            ">="
        } else {
            ">"
        };
        self.write_indent();
        self.out.push_str("for (");
        write_c_type(&self.module.types, cf.iv_ty, self.out);
        if cf.step > 0 {
            let _ = writeln!(
                self.out,
                " l_{} = {init_var}; l_{} {cmp} {lim_var}; l_{} += {}) {{",
                cf.iv.0, cf.iv.0, cf.iv.0, cf.step
            );
        } else {
            let _ = writeln!(
                self.out,
                " l_{} = {init_var}; l_{} {cmp} {lim_var}; l_{} -= {}) {{",
                cf.iv.0, cf.iv.0, cf.iv.0, -cf.step
            );
        }
        self.indent += 1;
        self.emit_stmts(&cf.body);
        self.indent -= 1;
        self.write_indent();
        self.out.push_str("}\n");

        self.ptr_aliases.truncate(saved_ptrs_len);
        self.slab_aliases.truncate(saved_slabs_len);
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
            self.write_indent();
            let _ = write!(self.out, "{pname}[");
            self.emit_expr(index);
            self.out.push_str("] = ");
            self.emit_typed_store_rhs(buf.ty, value);
            self.out.push_str(";\n");
            return;
        }
        // Checked dynamic index write.
        let iv = self.fresh("idx");
        self.write_indent();
        self.out.push_str("{\n");
        self.indent += 1;
        self.write_indent();
        let _ = write!(self.out, "{} {iv} = ", c_type(&self.module.types, index.ty));
        self.emit_expr(index);
        self.out.push_str(";\n");
        if !unchecked {
            self.write_indent();
            if index.ty == Ty::I32 {
                let _ = write!(self.out, "if ({iv} < 0 || (uint32_t){iv} >= ");
            } else {
                let _ = write!(self.out, "if ({iv} >= ");
            }
            self.emit_expr(buf);
            self.out.push_str(".len) ibx_trap(\"index out of bounds\");\n");
        }
        self.write_indent();
        self.emit_expr(buf);
        let _ = write!(self.out, ".ptr[(uint32_t){iv}] = ");
        self.emit_typed_store_rhs(buf.ty, value);
        self.out.push_str(";\n");
        self.indent -= 1;
        self.write_indent();
        self.out.push_str("}\n");
    }

    fn emit_typed_store_rhs(&mut self, buf_ty: Ty, value: &Expr) {
        match buf_ty {
            Ty::TypedArray(TaKind::F32) => {
                self.out.push_str("(float)(");
                self.emit_expr(value);
                self.out.push(')');
            }
            Ty::TypedArray(TaKind::I16) => {
                self.out.push_str("(int16_t)(");
                self.emit_expr(value);
                self.out.push(')');
            }
            Ty::TypedArray(TaKind::U16) => {
                self.out.push_str("(uint16_t)(");
                self.emit_expr(value);
                self.out.push(')');
            }
            Ty::TypedArray(TaKind::I8) => {
                self.out.push_str("(int8_t)(");
                self.emit_expr(value);
                self.out.push(')');
            }
            Ty::TypedArray(TaKind::U8) => {
                self.out.push_str("(uint8_t)(");
                self.emit_expr(value);
                self.out.push(')');
            }
            _ => self.emit_expr(value),
        }
    }
}

fn buf_byte_range(ty: Ty, expr: &str) -> (String, String) {
    match ty {
        Ty::TypedArray(k) => (
            format!("(const uint8_t *)({expr}.ptr)"),
            format!("((const uint8_t *)({expr}.ptr) + (size_t){expr}.len * {}u)", k.elem_size()),
        ),
        Ty::BytesView | Ty::StrSlice => (
            format!("({expr}.ptr)"),
            format!("({expr}.ptr + (size_t){expr}.len)"),
        ),
        Ty::SlabView(_) => (
            format!("({expr}.rows)"),
            format!("({expr}.rows + (size_t){expr}.len * (size_t){expr}.stride)"),
        ),
        _ => (format!("(const uint8_t *)({expr}.ptr)"), format!("(const uint8_t *)({expr}.ptr)")),
    }
}

