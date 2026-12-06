//! Normative Ibex TS v0.3 trap codes, embeddability checks, and cross-target identifier hygiene.
//!
//! Single source of truth shared by C11, JS, Rust, `ibex-seam`, Swift 6, and Kotlin/JNI emitters.
//!
//! @ref LLP 0017.003#23-normative-trap-table-single-source-of-truth-across-all-backends — trap table

use crate::certify::CertReport;
use crate::ir::{ExprKind, Function, Module};
use crate::types::Ty;

/// Fixed-width numeric trap codes returned across the flat ISO C11 ABI (`uint32_t`).
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
#[repr(u32)]
pub enum IbxTrapCode {
    Ok = 0,
    Bounds = 1,
    Alias = 2,
    Slab = 3,
    Slice = 4,
    Codec = 5,
    Alloc = 6,
    Stack = 7,
    Other = 8,
}

impl IbxTrapCode {
    pub const ALL_TRAPS: [Self; 8] = [
        Self::Bounds,
        Self::Alias,
        Self::Slab,
        Self::Slice,
        Self::Codec,
        Self::Alloc,
        Self::Stack,
        Self::Other,
    ];

    pub const fn c_const_suffix(self) -> &'static str {
        match self {
            Self::Ok => "IBX_OK",
            Self::Bounds => "IBX_TRAP_BOUNDS",
            Self::Alias => "IBX_TRAP_ALIAS",
            Self::Slab => "IBX_TRAP_SLAB",
            Self::Slice => "IBX_TRAP_SLICE",
            Self::Codec => "IBX_TRAP_CODEC",
            Self::Alloc => "IBX_TRAP_ALLOC",
            Self::Stack => "IBX_TRAP_STACK",
            Self::Other => "IBX_TRAP_OTHER",
        }
    }

    pub const fn rust_variant(self) -> &'static str {
        match self {
            Self::Ok => "Other",
            Self::Bounds => "Bounds",
            Self::Alias => "Alias",
            Self::Slab => "Slab",
            Self::Slice => "Slice",
            Self::Codec => "Codec",
            Self::Alloc => "Alloc",
            Self::Stack => "Stack",
            Self::Other => "Other",
        }
    }

    pub const fn swift_case(self) -> &'static str {
        match self {
            Self::Ok => "other",
            Self::Bounds => "bounds",
            Self::Alias => "alias",
            Self::Slab => "slab",
            Self::Slice => "slice",
            Self::Codec => "codec",
            Self::Alloc => "alloc",
            Self::Stack => "stack",
            Self::Other => "other",
        }
    }

    pub const fn js_error_class(self) -> &'static str {
        match self {
            Self::Bounds
            | Self::Alias
            | Self::Slab
            | Self::Slice
            | Self::Codec
            | Self::Alloc
            | Self::Stack => "RangeError",
            Self::Ok | Self::Other => "Error",
        }
    }
}

/// Logical recursion depth cap enforced identically in C11 and JS/`.ibc` (`IBX_TRAP_STACK`).
pub const IBX_MAX_RECURSION_DEPTH: u32 = 256;

/// Compute which functions participate in any call-graph cycle (direct or mutual recursion).
pub fn compute_recursive_fns(module: &Module) -> Vec<bool> {
    let n = module.functions.len();
    let mut adj = vec![Vec::<usize>::new(); n];
    for (idx, f) in module.functions.iter().enumerate() {
        collect_callees_stmts(&f.body, &mut adj[idx]);
    }
    let mut recursive = vec![false; n];
    for start in 0..n {
        // BFS from `start`'s direct callees: if `start` is reachable, `start` is in a cycle.
        let mut seen = vec![false; n];
        let mut stack = adj[start].clone();
        while let Some(cur) = stack.pop() {
            if cur == start {
                recursive[start] = true;
                break;
            }
            if seen[cur] {
                continue;
            }
            seen[cur] = true;
            for &next in &adj[cur] {
                if !seen[next] {
                    stack.push(next);
                }
            }
        }
    }
    recursive
}

fn collect_callees_stmts(stmts: &[crate::ir::Stmt], out: &mut Vec<usize>) {
    use crate::ir::Stmt;
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => collect_callees_expr(init, out),
            Stmt::Assign { value, .. } => collect_callees_expr(value, out),
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                collect_callees_expr(buf, out);
                collect_callees_expr(index, out);
                collect_callees_expr(value, out);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                collect_callees_expr(buf, out);
                collect_callees_expr(offset, out);
                collect_callees_expr(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                collect_callees_expr(cond, out);
                collect_callees_stmts(then_body, out);
                collect_callees_stmts(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_callees_expr(cond, out);
                collect_callees_stmts(body, out);
            }
            Stmt::ForCounted(cf) => {
                collect_callees_expr(&cf.init, out);
                collect_callees_expr(&cf.limit, out);
                collect_callees_stmts(&cf.body, out);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_callees_stmts(&a.body, out);
                }
                collect_callees_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                collect_callees_expr(scrutinee, out);
                for (_, b) in arms {
                    collect_callees_stmts(b, out);
                }
                collect_callees_stmts(default_body, out);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    collect_callees_expr(v, out);
                }
            }
            Stmt::ExprStmt { expr, .. } => collect_callees_expr(expr, out),
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_callees_expr(a, out);
                }
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn collect_callees_expr(e: &crate::ir::Expr, out: &mut Vec<usize>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            out.push(callee.0 as usize);
            for a in args {
                collect_callees_expr(a, out);
            }
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        } => collect_callees_expr(arg, out),
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::IndexGet {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::SlabAtField {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        }
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        } => {
            collect_callees_expr(left, out);
            collect_callees_expr(right, out);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        }
        | ExprKind::StrSlice {
            base: cond,
            start: then_expr,
            end: else_expr,
        } => {
            collect_callees_expr(cond, out);
            collect_callees_expr(then_expr, out);
            collect_callees_expr(else_expr, out);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                collect_callees_expr(a, out);
            }
        }
        _ => {}
    }
}

/// Returns true if a module global requires runtime init or holds deeply mutable state.
pub fn global_is_deeply_mutable(g: &crate::ir::GlobalDecl) -> bool {
    if !g.is_const {
        return true;
    }
    // `const` binding initialized to a heap-allocated mutable buffer (`new Float64Array(...)`, etc.).
    matches!(
        g.init.kind,
        ExprKind::NewTypedArray { .. } | ExprKind::NewValueArray { .. }
    ) || !matches!(
        g.init.kind,
        ExprKind::ConstTable(_)
            | ExprKind::BytesLit(_)
            | ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitBool(_)
            | ExprKind::LitF64(_)
    )
}

/// Returns true if any global needs `ibx_init_globals()` (non-static-const initializer).
pub fn module_needs_init_globals(module: &Module) -> bool {
    module.globals.iter().any(|g| {
        !(matches!(
            g.init.kind,
            ExprKind::ConstTable(_)
                | ExprKind::BytesLit(_)
                | ExprKind::LitI32(_)
                | ExprKind::LitU32(_)
                | ExprKind::LitBool(_)
        ) || matches!(g.init.kind, ExprKind::LitF64(v) if v.is_finite()))
    })
}

/// Enforce v0.3 embeddable library invariants (`LLP 0017.003 §2.6`):
/// - Zero deeply-mutable globals (`IBX1020`, P12-compliant re-entrancy),
/// - Every exported function's transitive call graph is `no-alloc` (`IBX1021`),
/// - Exported functions return scalars or `void` only and do not start with reserved `ibx_`.
pub fn check_embeddable_module(module: &Module, report: &CertReport) -> Result<(), String> {
    for g in &module.globals {
        if global_is_deeply_mutable(g) {
            return Err(format!(
                "IBX1020: mutable or runtime-initialized module global `{}` is not allowed in embeddable library mode (pass buffers as parameters instead)",
                g.name
            ));
        }
    }
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        if f.name.starts_with("ibx_") {
            return Err(format!(
                "IBX1022: exported function `{}` uses reserved `ibx_` prefix",
                f.name
            ));
        }
        if !matches!(f.ret_ty, Ty::Void | Ty::Bool | Ty::I32 | Ty::U32 | Ty::F64) {
            return Err(format!(
                "IBX1021: exported function `{}` must return a scalar or void in embeddable library mode",
                f.name
            ));
        }
        if let Some(fc) = report.functions.iter().find(|r| r.name == f.name)
            && !fc.no_alloc
        {
            return Err(format!(
                "IBX1021: exported function `{}` allocates heap memory; embeddable v0.3 libraries require `no-alloc` (pass caller-owned scratch buffers as parameters)",
                f.name
            ));
        }
    }
    Ok(())
}

/// Sanitize a file stem or `--module-name` into a valid lowercase C identifier.
pub fn sanitize_c_stem(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 2);
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push('_');
        }
    }
    while out.contains("__") {
        out = out.replace("__", "_");
    }
    let trimmed = out.trim_matches('_').to_owned();
    let mut s = if trimmed.is_empty() {
        "module".to_owned()
    } else {
        trimmed
    };
    if s.as_bytes()[0].is_ascii_digit() {
        s.insert(0, 'm');
    }
    s
}

/// Convert `foo_bar-baz` or `fooBar` into `FooBarBaz`.
pub fn to_pascal_case(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 2);
    let mut cap_next = true;
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() {
            if cap_next {
                out.push(ch.to_ascii_uppercase());
                cap_next = false;
            } else {
                out.push(ch);
            }
        } else {
            cap_next = true;
        }
    }
    if out.is_empty() {
        return "Module".to_owned();
    }
    if out.as_bytes()[0].is_ascii_digit() {
        out.insert(0, 'M');
    }
    out
}

/// Escape an identifier segment according to the JNI specification (`_` -> `_1`, `.` -> `_`).
pub fn jni_escape_ident(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 8);
    for ch in s.chars() {
        match ch {
            '_' => out.push_str("_1"),
            ';' => out.push_str("_2"),
            '[' => out.push_str("_3"),
            '.' | '/' => out.push('_'),
            c if c.is_ascii_alphanumeric() => out.push(c),
            c => {
                use std::fmt::Write as _;
                let _ = write!(out, "_0{:04x}", c as u32);
            }
        }
    }
    out
}

/// Escape a Swift keyword with backticks.
pub fn escape_swift_ident(name: &str) -> String {
    match name {
        "associatedtype" | "class" | "deinit" | "enum" | "extension" | "fileprivate" | "func"
        | "import" | "init" | "inout" | "internal" | "let" | "open" | "operator" | "private"
        | "precedencegroup" | "protocol" | "public" | "rethrows" | "static" | "struct"
        | "subscript" | "typealias" | "var" | "break" | "case" | "catch" | "continue"
        | "default" | "defer" | "do" | "else" | "fallthrough" | "for" | "guard" | "if" | "in"
        | "repeat" | "return" | "throw" | "switch" | "where" | "while" | "as" | "false" | "is"
        | "nil" | "self" | "Self" | "super" | "throws" | "true" | "try" => format!("`{name}`"),
        _ => name.to_owned(),
    }
}

/// Escape a Kotlin keyword with backticks.
pub fn escape_kotlin_ident(name: &str) -> String {
    match name {
        "as" | "break" | "class" | "continue" | "do" | "else" | "false" | "for" | "fun" | "if"
        | "in" | "interface" | "is" | "null" | "object" | "package" | "return" | "super"
        | "this" | "throw" | "true" | "try" | "typealias" | "typeof" | "val" | "var" | "when"
        | "while" => format!("`{name}`"),
        _ => name.to_owned(),
    }
}

/// True if an exported function has any buffer/slab parameter (needs Direct vs Heap Kotlin split).
pub fn fn_has_buffer_params(f: &Function) -> bool {
    f.params.iter().any(|&pid| {
        matches!(
            f.locals[pid.0 as usize].ty,
            Ty::TypedArray(_) | Ty::BytesView | Ty::StrSlice | Ty::SlabView(_)
        )
    })
}
