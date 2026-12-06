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
        Ty::BytesView => out.push_str("IbxBytesView"),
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
        let _ = writeln!(out, "static {} g_{};", c_type(&module.types, g.ty), g.name);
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
        fe.write_indent();
        let _ = write!(fe.out, "g_{} = ", g.name);
        fe.emit_expr(&g.init);
        fe.out.push_str(";\n");
    }
    fe.out.push_str("}\n\n");
}

struct FnCEmitter<'a> {
    module: &'a Module,
    func: &'a Function,
    opts: &'a CEmitOptions,
    out: &'a mut String,
    indent: usize,
    /// Active raw pointer variable name (often `restrict`-qualified) for hoisted buffers in loops.
    ptr_aliases: Vec<(BufRef, String)>,
    /// Active cached `(rows_ptr, dir_ptr)` variable names for hoisted `SlabView`s in loops.
    slab_aliases: Vec<(BufRef, String, String)>,
    tmp_counter: u32,
}

impl<'a> FnCEmitter<'a> {
    fn lookup_ptr_alias(&self, b: BufRef) -> Option<&str> {
        self.ptr_aliases
            .iter()
            .rev()
            .find(|(k, _)| *k == b)
            .map(|(_, v)| v.as_str())
    }

    fn lookup_slab_alias(&self, b: BufRef) -> Option<(&str, &str)> {
        self.slab_aliases
            .iter()
            .rev()
            .find(|(k, _, _)| *k == b)
            .map(|(_, r, d)| (r.as_str(), d.as_str()))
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
        }
        if matches!(a_ty, Ty::SlabView(_)) {
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if ((uintptr_t)({ae}.dir) < (uintptr_t)({be0}) && (uintptr_t)({bs0}) < (uintptr_t)({ae}.dir + (size_t){ae}.len * 24u)) ibx_trap(\"aliased mutable buffer\");"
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
        let lim_var = self.fresh("lim");
        let iv_c = c_type(&self.module.types, cf.iv_ty);
        self.write_indent();
        self.out.push_str("{\n");
        self.indent += 1;

        self.write_indent();
        let _ = write!(self.out, "const {iv_c} {lim_var} = ");
        self.emit_expr(&cf.limit);
        self.out.push_str(";\n");

        // Emit ONE hoisted pre-loop bounds guard per certified hoisted buffer!
        for &bref in &cf.cert.hoisted_bufs {
            let need_guard = cf.limit_buf != Some(bref) || cf.inclusive;
            if need_guard {
                let be = self.buf_c_expr(bref);
                self.write_indent();
                if cf.inclusive {
                    if cf.iv_ty == Ty::U32 {
                        let _ = writeln!(
                            self.out,
                            "if (((uint64_t){lim_var} + 1u) > (uint64_t){be}.len) ibx_trap(\"bounds\");"
                        );
                    } else {
                        let _ = writeln!(
                            self.out,
                            "if ({lim_var} >= 0 && ((uint64_t)(uint32_t){lim_var} + 1u) > (uint64_t){be}.len) ibx_trap(\"bounds\");"
                        );
                    }
                } else if cf.iv_ty == Ty::U32 {
                    let _ = writeln!(
                        self.out,
                        "if ({lim_var} > {be}.len) ibx_trap(\"bounds\");"
                    );
                } else {
                    let _ = writeln!(
                        self.out,
                        "if ({lim_var} > 0 && (uint32_t){lim_var} > {be}.len) ibx_trap(\"bounds\");"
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
            self.emit_counted_for_inner(cf, &lim_var, true);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("} else {\n");
            self.indent += 1;
            self.emit_counted_for_inner(cf, &lim_var, false);
            self.indent -= 1;
            self.write_indent();
            self.out.push_str("}\n");
        } else {
            // Single writer or read-only buffers -> directly use `restrict` on read-only/single-writer pointers!
            let use_restrict = cf.cert.disjoint_buffers;
            self.emit_counted_for_inner(cf, &lim_var, use_restrict);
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

    fn emit_counted_for_inner(&mut self, cf: &CountedFor, lim_var: &str, use_restrict: bool) {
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
                Ty::BytesView => {
                    let pname = self.fresh("bp");
                    self.write_indent();
                    let _ = writeln!(self.out, "const uint8_t *{restr} {pname} = {be}.ptr;");
                    self.ptr_aliases.push((bref, pname));
                }
                Ty::SlabView(_) => {
                    let rname = self.fresh("srows");
                    let dname = self.fresh("sdir");
                    self.write_indent();
                    let _ = writeln!(self.out, "const uint8_t *{restr} {rname} = {be}.rows;");
                    self.write_indent();
                    let _ = writeln!(self.out, "const uint8_t *{restr} {dname} = {be}.dir;");
                    self.slab_aliases.push((bref, rname, dname));
                }
                _ => {}
            }
        }

        let cmp = if cf.inclusive { "<=" } else { "<" };
        self.write_indent();
        self.out.push_str("for (");
        write_c_type(&self.module.types, cf.iv_ty, self.out);
        let _ = write!(self.out, " l_{} = ", cf.iv.0);
        self.emit_expr(&cf.init);
        let _ = writeln!(self.out, "; l_{} {cmp} {lim_var}; l_{} += {}) {{", cf.iv.0, cf.iv.0, cf.step);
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
            Ty::TypedArray(TaKind::U8) => {
                self.out.push_str("(uint8_t)(");
                self.emit_expr(value);
                self.out.push(')');
            }
            _ => self.emit_expr(value),
        }
    }

    fn emit_expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::LitF64(v) => {
                if v.is_nan() {
                    self.out.push_str("NAN");
                } else if v.is_infinite() {
                    if *v < 0.0 {
                        self.out.push_str("(-INFINITY)");
                    } else {
                        self.out.push_str("INFINITY");
                    }
                } else if *v == 0.0 && v.is_sign_negative() {
                    self.out.push_str("(-0.0)");
                } else {
                    let s = format!("{v:?}");
                    if s.contains('.') || s.contains('e') || s.contains('E') {
                        self.out.push_str(&s);
                    } else {
                        let _ = write!(self.out, "{s}.0");
                    }
                }
            }
            ExprKind::LitI32(v) => {
                if *v == i32::MIN {
                    self.out.push_str("(-2147483647 - 1)");
                } else {
                    let _ = write!(self.out, "{v}");
                }
            }
            ExprKind::LitU32(v) => {
                let _ = write!(self.out, "{v}u");
            }
            ExprKind::LitBool(b) => {
                self.out.push_str(if *b { "1u" } else { "0u" });
            }
            ExprKind::Local(l) => {
                let _ = write!(self.out, "l_{}", l.0);
            }
            ExprKind::Global(g) => {
                let _ = write!(self.out, "g_{}", self.module.globals[g.0 as usize].name);
            }
            ExprKind::Un { op, arg } => match op {
                UnOp::Neg => {
                    if arg.ty == Ty::I32 {
                        self.out.push_str("ibx_i32_neg(");
                        self.emit_expr(arg);
                        self.out.push(')');
                    } else if arg.ty == Ty::U32 {
                        self.out.push_str("(0u - (");
                        self.emit_expr(arg);
                        self.out.push_str("))");
                    } else {
                        self.out.push_str("(-(");
                        self.emit_expr(arg);
                        self.out.push_str("))");
                    }
                }
                UnOp::Not => {
                    self.out.push_str("(!(");
                    self.emit_expr(arg);
                    self.out.push_str("))");
                }
                UnOp::BitNot => {
                    self.out.push_str("(int32_t)(~(uint32_t)(");
                    self.emit_expr(arg);
                    self.out.push_str("))");
                }
            },
            ExprKind::Bin { op, left, right } => self.emit_bin(*op, left, right),
            ExprKind::IntDiv { op, left, right } => {
                let helper = match op {
                    IntDivOp::Idiv => "ibx_i32_div",
                    IntDivOp::Udiv => "ibx_u32_div",
                    IntDivOp::Imod => "ibx_i32_mod",
                    IntDivOp::Umod => "ibx_u32_mod",
                };
                let _ = write!(self.out, "{helper}(");
                self.emit_expr(left);
                self.out.push_str(", ");
                self.emit_expr(right);
                self.out.push(')');
            }
            ExprKind::Cast { to, arg } => match (*to, arg.ty) {
                (Ty::I32, Ty::F64) => {
                    self.out.push_str("ibx_f64_to_i32(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::U32, Ty::F64) => {
                    self.out.push_str("ibx_f64_to_u32(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::I32, _) => {
                    self.out.push_str("(int32_t)(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::U32, _) => {
                    self.out.push_str("(uint32_t)(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                (Ty::F64, _) => {
                    self.out.push_str("(double)(");
                    self.emit_expr(arg);
                    self.out.push(')');
                }
                _ => self.emit_expr(arg),
            },
            ExprKind::Math { op, args } => self.emit_math(*op, args),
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
                let f = self.module.func(*callee);
                let sym = c_fn_symbol(f, &self.opts.symbol_prefix);
                let _ = write!(self.out, "{sym}(");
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
                let _ = write!(self.out, "(IbxS_{}){{ ", s.name);
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, ".f_{} = ", s.fields[i].name);
                    self.emit_expr(f);
                }
                self.out.push_str(" }");
            }
            ExprKind::UnionLit {
                union_id,
                arm_tag,
                struct_id,
                fields,
            } => {
                let u = self.module.types.union_def(*union_id);
                let arm_s = self.module.types.struct_def(*struct_id);
                let _ = write!(self.out, "(IbxU_{}){{ .kind = {arm_tag}, .u = {{ .arm_{arm_tag} = {{ ", u.name);
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    let _ = write!(self.out, ".f_{} = ", arm_s.fields[i].name);
                    self.emit_expr(f);
                }
                self.out.push_str(" } } }");
            }
            ExprKind::FieldGet {
                base,
                struct_id,
                field_idx,
            } => {
                let fname = &self.module.types.struct_def(*struct_id).fields[*field_idx].name;
                self.out.push('(');
                self.emit_expr(base);
                let _ = write!(self.out, ").f_{fname}");
            }
            ExprKind::UnionTag { base, .. } => {
                self.out.push('(');
                self.emit_expr(base);
                self.out.push_str(").kind");
            }
            ExprKind::UnionFieldGet {
                base,
                arm_tag,
                struct_id,
                field_idx,
                ..
            } => {
                let fname = &self.module.types.struct_def(*struct_id).fields[*field_idx].name;
                self.out.push('(');
                self.emit_expr(base);
                let _ = write!(self.out, ").u.arm_{arm_tag}.f_{fname}");
            }
            ExprKind::IndexGet {
                buf,
                index,
                unchecked,
            } => {
                let bref = match buf.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                let cast_prefix = match buf.ty {
                    Ty::TypedArray(TaKind::F32) => "(double)",
                    Ty::TypedArray(TaKind::U8) | Ty::BytesView => "(uint32_t)",
                    _ => "",
                };
                if *unchecked
                    && let Some(br) = bref
                    && let Some(pname) = self.lookup_ptr_alias(br).map(str::to_owned)
                {
                    let _ = write!(self.out, "{cast_prefix}{pname}[");
                    self.emit_expr(index);
                    self.out.push(']');
                    return;
                }
                // Safe GNU statement-expression checked read.
                self.out.push_str("({ ");
                let _ = write!(self.out, "{} _i = ", c_type(&self.module.types, index.ty));
                self.emit_expr(index);
                self.out.push_str("; ");
                if !*unchecked {
                    if index.ty == Ty::I32 {
                        self.out.push_str("if (_i < 0 || (uint32_t)_i >= (");
                    } else {
                        self.out.push_str("if (_i >= (");
                    }
                    self.emit_expr(buf);
                    self.out.push_str(").len) ibx_trap(\"index out of bounds\"); ");
                }
                let _ = write!(self.out, "{cast_prefix}(");
                self.emit_expr(buf);
                self.out.push_str(").ptr[(uint32_t)_i]; })");
            }
            ExprKind::LengthGet { buf } => {
                self.out.push('(');
                self.emit_expr(buf);
                self.out.push_str(").len");
            }
            ExprKind::SlabAtField {
                slab,
                struct_id,
                index,
                field_idx,
                unchecked,
            } => {
                let sdef = self.module.types.struct_def(*struct_id);
                let fdef = &sdef.fields[*field_idx];
                let stride = sdef.slab_stride.unwrap_or(8);
                let foff = fdef.slab_offset;
                let reader = match fdef.ty {
                    Ty::F64 => "ibx_slab_read_f64",
                    Ty::I32 => "ibx_slab_read_i32",
                    Ty::U32 => "ibx_slab_read_u32",
                    Ty::Bool => "ibx_slab_read_bool",
                    _ => "ibx_slab_read_u32",
                };
                let bref = match slab.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                if *unchecked
                    && let Some(br) = bref
                    && let Some((rname, _)) = self.lookup_slab_alias(br)
                {
                    let rname = rname.to_owned();
                    let _ = write!(self.out, "{reader}({rname} + (size_t)(");
                    self.emit_expr(index);
                    let _ = write!(self.out, ") * {stride}u + {foff}u)");
                    return;
                }
                self.out.push_str("({ ");
                let _ = write!(self.out, "{} _i = ", c_type(&self.module.types, index.ty));
                self.emit_expr(index);
                self.out.push_str("; IbxSlabView _s = ");
                self.emit_expr(slab);
                self.out.push_str("; ");
                if !*unchecked {
                    if index.ty == Ty::I32 {
                        self.out.push_str("if (_i < 0 || (uint32_t)_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ");
                    } else {
                        self.out.push_str("if (_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ");
                    }
                }
                let _ = write!(
                    self.out,
                    "{reader}(_s.rows + (size_t)(uint32_t)_i * {stride}u + {foff}u); }})"
                );
            }
            ExprKind::SlabRowRev {
                slab,
                index,
                unchecked,
            } => {
                let bref = match slab.kind {
                    ExprKind::Local(l) => Some(BufRef::Local(l)),
                    ExprKind::Global(g) => Some(BufRef::Global(g)),
                    _ => None,
                };
                if *unchecked
                    && let Some(br) = bref
                    && let Some((_, dname)) = self.lookup_slab_alias(br)
                {
                    let dname = dname.to_owned();
                    let _ = write!(self.out, "ibx_slab_read_u32({dname} + (size_t)(");
                    self.emit_expr(index);
                    self.out.push_str(") * 24u + 8u)");
                    return;
                }
                self.out.push_str("({ ");
                let _ = write!(self.out, "{} _i = ", c_type(&self.module.types, index.ty));
                self.emit_expr(index);
                self.out.push_str("; IbxSlabView _s = ");
                self.emit_expr(slab);
                self.out.push_str("; ");
                if !*unchecked {
                    if index.ty == Ty::I32 {
                        self.out.push_str("if (_i < 0 || (uint32_t)_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ");
                    } else {
                        self.out.push_str("if (_i >= _s.len) ibx_trap(\"slab index out of bounds\"); ");
                    }
                }
                self.out.push_str("ibx_slab_read_u32(_s.dir + (size_t)(uint32_t)_i * 24u + 8u); })");
            }
            ExprKind::OpenSlab { struct_id, bytes } => {
                let stride = self.module.types.struct_def(*struct_id).slab_stride.unwrap_or(8);
                self.out.push_str("ibx_slab_open((");
                self.emit_expr(bytes);
                self.out.push_str(").ptr, (");
                self.emit_expr(bytes);
                let _ = write!(self.out, ").len, {stride}u)");
            }
            ExprKind::NewTypedArray { kind, len } => {
                let ctor = match kind {
                    TaKind::F64 => "ibx_new_f64_arr",
                    TaKind::F32 => "ibx_new_f32_arr",
                    TaKind::I32 => "ibx_new_i32_arr",
                    TaKind::U32 => "ibx_new_u32_arr",
                    TaKind::U8 => "ibx_new_u8_arr",
                };
                let _ = write!(self.out, "{ctor}((int32_t)(");
                self.emit_expr(len);
                self.out.push_str("))");
            }
            ExprKind::NewValueArray {
                elem,
                initial_cap,
            } => {
                match elem {
                    ValueElem::Struct(sid) => {
                        let sname = &self.module.types.struct_def(*sid).name;
                        let _ = write!(self.out, "ibx_new_va_{sname}((int32_t)(");
                    }
                    ValueElem::Union(uid) => {
                        let uname = &self.module.types.union_def(*uid).name;
                        let _ = write!(self.out, "ibx_new_va_u_{uname}((int32_t)(");
                    }
                }
                self.emit_expr(initial_cap);
                self.out.push_str("))");
            }
            ExprKind::ValueArrayPush { arr, value } => {
                if let Ty::ValueArray(elem) = arr.ty {
                    match elem {
                        ValueElem::Struct(sid) => {
                            let sname = &self.module.types.struct_def(sid).name;
                            let _ = write!(self.out, "ibx_push_va_{sname}(&(");
                        }
                        ValueElem::Union(uid) => {
                            let uname = &self.module.types.union_def(uid).name;
                            let _ = write!(self.out, "ibx_push_va_u_{uname}(&(");
                        }
                    }
                    self.emit_expr(arr);
                    self.out.push_str("), ");
                    self.emit_expr(value);
                    self.out.push(')');
                }
            }
        }
    }

    fn emit_bin(&mut self, op: BinOp, left: &Expr, right: &Expr) {
        if left.ty == Ty::I32 {
            match op {
                BinOp::Add => {
                    self.out.push_str("ibx_i32_add(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::Sub => {
                    self.out.push_str("ibx_i32_sub(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::Mul => {
                    self.out.push_str("ibx_i32_mul(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::Shl => {
                    self.out.push_str("ibx_i32_shl(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::Shr => {
                    self.out.push_str("ibx_i32_shr(");
                    self.emit_expr(left);
                    self.out.push_str(", ");
                    self.emit_expr(right);
                    self.out.push(')');
                    return;
                }
                BinOp::UShr => {
                    self.out.push_str("ibx_u32_shr((uint32_t)(");
                    self.emit_expr(left);
                    self.out.push_str("), (uint32_t)(");
                    self.emit_expr(right);
                    self.out.push_str("))");
                    return;
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                    let sym = match op {
                        BinOp::BitAnd => "&",
                        BinOp::BitOr => "|",
                        _ => "^",
                    };
                    self.out.push_str("(int32_t)((uint32_t)(");
                    self.emit_expr(left);
                    let _ = write!(self.out, ") {sym} (uint32_t)(");
                    self.emit_expr(right);
                    self.out.push_str("))");
                    return;
                }
                _ => {}
            }
        }
        if left.ty == Ty::U32 {
            match op {
                BinOp::Shl => {
                    self.out.push_str("((");
                    self.emit_expr(left);
                    self.out.push_str(") << ((");
                    self.emit_expr(right);
                    self.out.push_str(") & 31u))");
                    return;
                }
                BinOp::Shr => {
                    self.out.push_str("ibx_i32_shr((int32_t)(");
                    self.emit_expr(left);
                    self.out.push_str("), (int32_t)(");
                    self.emit_expr(right);
                    self.out.push_str("))");
                    return;
                }
                BinOp::UShr => {
                    self.out.push_str("ibx_u32_shr(");
                    self.emit_expr(left);
                    self.out.push_str(", (uint32_t)(");
                    self.emit_expr(right);
                    self.out.push_str("))");
                    return;
                }
                _ => {}
            }
        }
        if left.ty == Ty::F64 && op == BinOp::Mod {
            self.out.push_str("fmod(");
            self.emit_expr(left);
            self.out.push_str(", ");
            self.emit_expr(right);
            self.out.push(')');
            return;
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
            BinOp::UShr => ">>",
            BinOp::Eq => "==",
            BinOp::Neq => "!=",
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

    fn emit_math(&mut self, op: MathOp, args: &[Expr]) {
        match op {
            MathOp::Sqrt => {
                self.out.push_str("sqrt(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Abs => {
                self.out.push_str("fabs(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Floor => {
                self.out.push_str("floor(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Ceil => {
                self.out.push_str("ceil(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Trunc => {
                self.out.push_str("trunc(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Min => {
                self.out.push_str("ibx_f64_min(");
                self.emit_expr(&args[0]);
                self.out.push_str(", ");
                self.emit_expr(&args[1]);
                self.out.push(')');
            }
            MathOp::Max => {
                self.out.push_str("ibx_f64_max(");
                self.emit_expr(&args[0]);
                self.out.push_str(", ");
                self.emit_expr(&args[1]);
                self.out.push(')');
            }
            MathOp::Imul => {
                self.out.push_str("ibx_i32_mul((int32_t)(");
                self.emit_expr(&args[0]);
                self.out.push_str("), (int32_t)(");
                self.emit_expr(&args[1]);
                self.out.push_str("))");
            }
            MathOp::Clz32 => {
                self.out.push_str("ibx_clz32((uint32_t)(");
                self.emit_expr(&args[0]);
                self.out.push_str("))");
            }
            MathOp::Fround => {
                self.out.push_str("(double)(float)(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Sin => {
                self.out.push_str("sin(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Cos => {
                self.out.push_str("cos(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Tan => {
                self.out.push_str("tan(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Exp => {
                self.out.push_str("exp(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Log => {
                self.out.push_str("log(");
                self.emit_expr(&args[0]);
                self.out.push(')');
            }
            MathOp::Pow => {
                self.out.push_str("pow(");
                self.emit_expr(&args[0]);
                self.out.push_str(", ");
                self.emit_expr(&args[1]);
                self.out.push(')');
            }
        }
    }
}

fn buf_byte_range(ty: Ty, expr: &str) -> (String, String) {
    match ty {
        Ty::TypedArray(k) => (
            format!("(const uint8_t *)({expr}.ptr)"),
            format!("((const uint8_t *)({expr}.ptr) + (size_t){expr}.len * {}u)", k.elem_size()),
        ),
        Ty::BytesView => (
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

