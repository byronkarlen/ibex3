//! Normative Ibex TS v0.3 trap codes, embeddability checks, and cross-target identifier hygiene.
//!
//! Single source of truth shared by C11, JS, Rust, `ibex-seam`, Swift 6, and Kotlin/JNI emitters.
//!
//! @ref LLP 0020.003#23-normative-trap-table-single-source-of-truth-across-all-backends — trap table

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
    Timeout = 9,
    Contract = 10,
    Arith = 11,
    User = 12,
}

impl IbxTrapCode {
    pub const ALL_TRAPS: [Self; 12] = [
        Self::Bounds,
        Self::Alias,
        Self::Slab,
        Self::Slice,
        Self::Codec,
        Self::Alloc,
        Self::Stack,
        Self::Other,
        Self::Timeout,
        Self::Contract,
        Self::Arith,
        Self::User,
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
            Self::Timeout => "IBX_TRAP_TIMEOUT",
            Self::Contract => "IBX_TRAP_CONTRACT",
            Self::Arith => "IBX_TRAP_ARITH",
            Self::User => "IBX_TRAP_USER",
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
            Self::Timeout => "Timeout",
            Self::Contract => "Contract",
            Self::Arith => "Arith",
            Self::User => "User",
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
            Self::Timeout => "timeout",
            Self::Contract => "contract",
            Self::Arith => "arith",
            Self::User => "user",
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
            | Self::Stack
            | Self::Contract
            | Self::Arith
            | Self::User => "RangeError",
            Self::Ok | Self::Other | Self::Timeout => "Error",
        }
    }
}

/// Normative Exact 3 / `ibex-vm` seam ABI version (`LLP 0020.023`).
pub const IBX_SEAM_ABI_VERSION: u32 = 3;

/// Emitter version string folded into cryptographic bundle hashes (`LLP 0020.004`, `LLP 0020.005`, `LLP 0020.006`).
pub const IBX_EMITTER_VERSION: &str = "ibex-ts-0.13.0";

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
            Stmt::BinaryWrite { buf, offset, value, .. }
            | Stmt::SimdStore { buf, index: offset, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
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
            Stmt::ExprStmt { expr, .. } | Stmt::Fail { code: expr, .. } => {
                collect_callees_expr(expr, out);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_callees_expr(a, out);
                }
            }
            Stmt::Contract { .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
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
        }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => collect_callees_expr(arg, out),
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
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
            ..
        }
        | ExprKind::Subarray {
            base: cond,
            start: then_expr,
            end: else_expr,
            ..
        }
        | ExprKind::Clamp {
            val: cond,
            lo: then_expr,
            hi: else_expr,
            ..
        }
        | ExprKind::BufFormatWrite {
            buf: cond,
            offset: then_expr,
            value: else_expr,
            ..
        }
        | ExprKind::ParseF64 {
            buf: cond,
            start: then_expr,
            end: else_expr,
            ..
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

/// Enforce v0.3 embeddable library invariants (`LLP 0020.003 §2.6`):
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
        if !matches!(
            f.ret_ty,
            Ty::Void | Ty::Bool | Ty::I32 | Ty::U32 | Ty::I53 | Ty::I64 | Ty::U64 | Ty::F64
        ) && !f.ret_ty.is_flat_pod_struct(&module.types)
        {
            return Err(format!(
                "IBX1021: exported function `{}` must return a scalar, flat POD struct, or void in embeddable library mode",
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

/// Validate an injective `LLP 0020.004` native leaf stem: `^[a-z][a-z0-9_]*$`, length `1..=64`, no `__`.
pub fn is_valid_leaf_stem(stem: &str) -> bool {
    let bytes = stem.as_bytes();
    if bytes.is_empty() || bytes.len() > 64 {
        return false;
    }
    if !bytes[0].is_ascii_lowercase() {
        return false;
    }
    if stem.contains("__") {
        return false;
    }
    bytes
        .iter()
        .all(|&b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
}

/// True if every exported function in `module` is transitively `no-alloc`, non-recursive,
/// contains zero `Stmt::While` loops, and uses only unit-step counted loops (`LeafTier::T0`).
pub fn module_all_exports_bounded_t0(module: &Module, report: &CertReport) -> bool {
    let recursive = compute_recursive_fns(module);
    let n = module.functions.len();
    let mut adj = vec![Vec::<usize>::new(); n];
    for (idx, f) in module.functions.iter().enumerate() {
        collect_callees_stmts(&f.body, &mut adj[idx]);
    }
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        let Some(fc) = report.functions.iter().find(|r| r.name == f.name) else {
            return false;
        };
        if !fc.no_alloc {
            return false;
        }
        let mut seen = vec![false; n];
        let mut stack = vec![f.id.0 as usize];
        while let Some(cur) = stack.pop() {
            if seen[cur] {
                continue;
            }
            seen[cur] = true;
            if recursive.get(cur).copied().unwrap_or(false) {
                return false;
            }
            if stmts_have_while_or_bad_step(&module.functions[cur].body) {
                return false;
            }
            for &callee in &adj[cur] {
                if !seen[callee] {
                    stack.push(callee);
                }
            }
        }
    }
    true
}

fn stmts_have_while_or_bad_step(stmts: &[crate::ir::Stmt]) -> bool {
    use crate::ir::Stmt;
    for s in stmts {
        match s {
            Stmt::While { .. } => return true,
            Stmt::ForCounted(cf)
                if cf.step.abs() != 1 || stmts_have_while_or_bad_step(&cf.body) =>
            {
                return true;
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } if stmts_have_while_or_bad_step(then_body)
                || stmts_have_while_or_bad_step(else_body) =>
            {
                return true;
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } if arms.iter().any(|a| stmts_have_while_or_bad_step(&a.body))
                || stmts_have_while_or_bad_step(default_body) =>
            {
                return true;
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } if arms.iter().any(|(_, b)| stmts_have_while_or_bad_step(b))
                || stmts_have_while_or_bad_step(default_body) =>
            {
                return true;
            }
            _ => {}
        }
    }
    false
}

/// FIPS 180-4 SHA-256 digest (zero external dependencies) for `LLP 0020.004` artifact manifests.
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = Vec::with_capacity(data.len() + 72);
    padded.extend_from_slice(data);
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                chunk[i * 4],
                chunk[i * 4 + 1],
                chunk[i * 4 + 2],
                chunk[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Lowercase 64-char hex SHA-256 digest of `data`.
pub fn sha256_hex(data: &[u8]) -> String {
    use std::fmt::Write as _;
    let digest = sha256_bytes(data);
    let mut out = String::with_capacity(64);
    for b in digest {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Collect named, non-internal struct IDs referenced by exported `SlabView<Row>` parameters (`LLP 0020.009 M1.1`).
///
/// Prevents internal generic POD instantiations and inline anonymous `Value<{...}>` structs from
/// leaking `*_SLAB_STRIDE` constants into C11, Rust, Swift, or Kotlin FFI bindings.
pub(crate) fn exported_slab_structs(module: &Module) -> std::collections::BTreeSet<crate::types::StructId> {
    let mut out = std::collections::BTreeSet::new();
    for f in &module.functions {
        if !f.exported {
            continue;
        }
        for &pid in &f.params {
            if let Ty::SlabView(sid) = f.locals[pid.0 as usize].ty {
                let s = module.types.struct_def(sid);
                if !s.is_internal_only && !s.is_skolem {
                    out.insert(sid);
                }
            }
        }
    }
    out
}
