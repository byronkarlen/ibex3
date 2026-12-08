//! Per-site certification diagnostics (`IBX2001`, `IBX2002`, `IBX2006`–`IBX2008`,
//! `IBX2013`, `IBX2020`, `IBX2022`) with exact offending spans, trap/bounds categories,
//! transitive callee chains, concrete wrapping/guard fixes, and `--explain` packet coverage.

use std::collections::{BTreeSet, VecDeque};

use crate::certify_diag_sites::{collect_direct_bounds_sites, collect_direct_trap_sites};
use crate::diag::DiagBag;
use crate::ir::*;
use crate::repair_packet::{
    PrettyCtx, RepairClass, RepairPacket, pretty_ir_expr, stable_obligation_id,
};
use crate::types::{FnId, SymId};
use crate::verify_t1::ObligationRecord;

pub(crate) const MAX_SITES_PER_FN: usize = 6;

/// One concrete certification failure site inside a function.
#[derive(Clone, Debug)]
pub(crate) struct SiteFinding {
    pub(crate) span: u32,
    pub(crate) category: &'static str,
    pub(crate) detail: String,
    pub(crate) why: String,
    pub(crate) fix: String,
    pub(crate) goal: String,
}

pub(crate) struct PrettyMeta {
    local_names: Vec<String>,
    local_brands: Vec<Option<SymId>>,
    global_names: Vec<String>,
    global_brands: Vec<Option<SymId>>,
    fn_names: Vec<String>,
    fn_ret_brands: Vec<Option<SymId>>,
}

impl PrettyMeta {
    pub(crate) fn for_fn(module: &Module, func: &Function) -> Self {
        Self {
            local_names: func.locals.iter().map(|l| l.name.clone()).collect(),
            local_brands: func.locals.iter().map(|l| l.brand).collect(),
            global_names: module.globals.iter().map(|g| g.name.clone()).collect(),
            global_brands: module.globals.iter().map(|g| g.brand).collect(),
            fn_names: module.functions.iter().map(|f| f.name.clone()).collect(),
            fn_ret_brands: module.functions.iter().map(|f| f.ret_brand).collect(),
        }
    }

    pub(crate) fn expr(&self, module: &Module, e: &Expr) -> String {
        let pctx = PrettyCtx {
            local_names: &self.local_names,
            local_brands: &self.local_brands,
            global_names: &self.global_names,
            global_brands: &self.global_brands,
            fn_names: &self.fn_names,
            fn_ret_brands: &self.fn_ret_brands,
            types: &module.types,
        };
        pretty_ir_expr(e, &pctx, false)
    }
}

/// Shortest call-graph path from `start` to a distinct function satisfying `has_direct(idx)`.
fn find_callee_chain(
    start: usize,
    direct_calls: &[Vec<FnId>],
    has_direct: impl Fn(usize) -> bool,
) -> Option<Vec<usize>> {
    let n = direct_calls.len();
    let mut visited = vec![false; n];
    let mut parent: Vec<Option<usize>> = vec![None; n];
    let mut q = VecDeque::new();
    visited[start] = true;
    for &c in &direct_calls[start] {
        let ci = c.0 as usize;
        if ci < n && !visited[ci] {
            visited[ci] = true;
            parent[ci] = Some(start);
            q.push_back(ci);
        }
    }
    while let Some(u) = q.pop_front() {
        if has_direct(u) {
            let mut chain = vec![u];
            let mut cur = u;
            while let Some(p) = parent[cur] {
                chain.push(p);
                cur = p;
            }
            chain.reverse();
            return Some(chain);
        }
        for &c in &direct_calls[u] {
            let ci = c.0 as usize;
            if ci < n && !visited[ci] {
                visited[ci] = true;
                parent[ci] = Some(u);
                q.push_back(ci);
            }
        }
    }
    None
}

/// Find the byte span of the first call to `target_callee` inside `stmts`.
fn find_call_span_stmts(stmts: &[Stmt], target: FnId) -> Option<u32> {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                if let Some(sp) = find_call_span_expr(init, target) {
                    return Some(sp);
                }
            }
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                if let Some(sp) = find_call_span_expr(buf, target)
                    .or_else(|| find_call_span_expr(index, target))
                    .or_else(|| find_call_span_expr(value, target))
                {
                    return Some(sp);
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                if let Some(sp) = find_call_span_expr(cond, target)
                    .or_else(|| find_call_span_stmts(then_body, target))
                    .or_else(|| find_call_span_stmts(else_body, target))
                {
                    return Some(sp);
                }
            }
            Stmt::While { cond, body, .. } => {
                if let Some(sp) = find_call_span_expr(cond, target)
                    .or_else(|| find_call_span_stmts(body, target))
                {
                    return Some(sp);
                }
            }
            Stmt::ForCounted(cf) => {
                if let Some(sp) = find_call_span_expr(&cf.init, target)
                    .or_else(|| find_call_span_expr(&cf.limit, target))
                    .or_else(|| find_call_span_stmts(&cf.body, target))
                {
                    return Some(sp);
                }
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    if let Some(sp) = find_call_span_stmts(&a.body, target) {
                        return Some(sp);
                    }
                }
                if let Some(sp) = find_call_span_stmts(default_body, target) {
                    return Some(sp);
                }
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                if let Some(sp) = find_call_span_expr(scrutinee, target) {
                    return Some(sp);
                }
                for (_, b) in arms {
                    if let Some(sp) = find_call_span_stmts(b, target) {
                        return Some(sp);
                    }
                }
                if let Some(sp) = find_call_span_stmts(default_body, target) {
                    return Some(sp);
                }
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                if let Some(sp) = find_call_span_expr(v, target) {
                    return Some(sp);
                }
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    if let Some(sp) = find_call_span_expr(a, target) {
                        return Some(sp);
                    }
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
        }
    }
    None
}

fn find_call_span_expr(e: &Expr, target: FnId) -> Option<u32> {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if *callee == target {
                return Some(e.span);
            }
            args.iter().find_map(|a| find_call_span_expr(a, target))
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            find_call_span_expr(left, target).or_else(|| find_call_span_expr(right, target))
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => find_call_span_expr(arg, target),
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray { base, start, end, .. }
        | ExprKind::ParseF64 { buf: base, start, end, .. }
        | ExprKind::Clamp { val: base, lo: start, hi: end, .. }
        | ExprKind::BufFormatWrite { buf: base, offset: start, value: end, .. }
        | ExprKind::FixedArrayWith { base, index: start, value: end, .. }
        | ExprKind::Ternary { cond: base, then_expr: start, else_expr: end }
        | ExprKind::Quantifier { lo: base, hi: start, body: end, .. } => {
            find_call_span_expr(base, target)
                .or_else(|| find_call_span_expr(start, target))
                .or_else(|| find_call_span_expr(end, target))
        }
        ExprKind::CallParam { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::SimdOp { args, .. } => args.iter().find_map(|a| find_call_span_expr(a, target)),
        ExprKind::LitBool(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitF64(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::FnRef(_)
        | ExprKind::ResultVal => None,
    }
}

fn format_chain(module: &Module, chain: &[usize]) -> String {
    chain
        .iter()
        .map(|&idx| format!("`{}`", module.functions[idx].name))
        .collect::<Vec<_>>()
        .join(" -> ")
}

pub(crate) fn format_buf_format_why_fix(kind: BufFormatKind, buf_s: &str, off_s: &str, val_s: &str) -> (String, String, String) {
    match kind {
        BufFormatKind::Bytes => (
            format!("`writeBytes({buf_s}, {off_s}, {val_s})` requires `{off_s} >= 0 && {off_s} + src.length <= {buf_s}.length` (in `jsonFmt`/`fmt`, each step reserves worst-case bytes: `i32`=11, `u32`=10, `i53`=17, `f64`=25, `boolean`=5, `StrSlice`=2+6*len)."),
            format!("Cover the worst-case total byte count via `maxOut({buf_s}, ...)` or an inline `if ({buf_s}.length < ...)` guard (remember `i32` reserves 11 bytes even when value-narrowed)."),
            format!("0 <= {off_s} && {off_s} + {val_s}.length <= {buf_s}.length"),
        ),
        BufFormatKind::I32Dec => (
            format!("`writeI32Dec({buf_s}, {off_s}, {val_s})` reserves 11 bytes (`\"-2147483648\"`) regardless of narrower `i32` value bounds."),
            format!("Ensure `{buf_s}.length - {off_s} >= 11` (e.g. count 11 bytes per `i32` hole in `maxOut({buf_s}, ...)` or inline `if ({buf_s}.length < ...)`)."),
            format!("0 <= {off_s} && {off_s} + 11 <= {buf_s}.length"),
        ),
        BufFormatKind::U32Dec => (
            format!("`writeU32Dec({buf_s}, {off_s}, {val_s})` reserves 10 bytes (`\"4294967295\"`)."),
            format!("Ensure `{buf_s}.length - {off_s} >= 10` in `maxOut({buf_s}, ...)` or an inline capacity guard."),
            format!("0 <= {off_s} && {off_s} + 10 <= {buf_s}.length"),
        ),
        BufFormatKind::F64Dec => (
            format!("`writeF64Dec({buf_s}, {off_s}, {val_s})` reserves 25 bytes (worst-case ECMA-262 shortest decimal)."),
            format!("Ensure `{buf_s}.length - {off_s} >= 25` in `maxOut({buf_s}, ...)` or an inline capacity guard."),
            format!("0 <= {off_s} && {off_s} + 25 <= {buf_s}.length"),
        ),
        BufFormatKind::JsonStr => (
            format!("`writeJsonStr({buf_s}, {off_s}, {val_s})` reserves `2 + 6 * {val_s}.length` bytes (quotes + worst-case `\\u00xx` escaping)."),
            format!("Ensure `{buf_s}.length >= {off_s} + 2 + 6 * {val_s}.length` via `maxOut({buf_s}, ...)` or an inline `if ({buf_s}.length < ...)` guard."),
            format!("0 <= {off_s} && {off_s} + 2 + 6 * {val_s}.length <= {buf_s}.length"),
        ),
    }
}

pub(crate) fn push_unique_site(out: &mut Vec<SiteFinding>, seen: &mut BTreeSet<(u32, &'static str)>, f: SiteFinding) {
    if out.len() < MAX_SITES_PER_FN && seen.insert((f.span, f.category)) {
        out.push(f);
    }
}

/// Emit per-site `IBX2013` (`no-trap`) diagnostics and ensure every trap cause appears in `--explain` `repair_packets`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn emit_no_trap_diagnostics(
    module: &Module,
    fn_idx: usize,
    direct_calls: &[Vec<FnId>],
    obligations: &[ObligationRecord],
    recursive_fns: &[bool],
    unproved_export_alias_spans: &[BTreeSet<u32>],
    repair_packets: &mut Vec<RepairPacket>,
    diags: &mut DiagBag,
) {
    let func = &module.functions[fn_idx];
    let direct = collect_direct_trap_sites(
        module,
        func,
        fn_idx,
        obligations,
        recursive_fns,
        unproved_export_alias_spans,
        diags,
    );

    if !direct.is_empty() {
        for site in &direct {
            let (line, col) = diags.line_col(site.span);
            let existing_bridge = repair_packets
                .iter()
                .find(|p| {
                    p.fn_name == func.name
                        && p.line == line
                        && (p.col == col || p.kind == site.category)
                        && !p.missing_bridge.is_empty()
                })
                .map(|p| p.missing_bridge.clone());
            let why = if let Some(ref br) = existing_bridge {
                format!("{} Missing bridge: `{br}`.", site.why)
            } else {
                site.why.clone()
            };
            diags.error(
                "IBX2013",
                site.span,
                format!(
                    "Function `{}` failed `no-trap` certification [{}]: {}",
                    func.name, site.category, site.detail
                ),
                why,
                site.fix.clone(),
            );
            let already_has_pkt = repair_packets
                .iter()
                .any(|p| p.fn_name == func.name && p.line == line && p.col == col);
            if !already_has_pkt {
                let id = stable_obligation_id(&func.name, site.category, &site.detail, &site.goal);
                repair_packets.push(RepairPacket {
                    obligation_id: id,
                    file: diags.file().to_owned(),
                    fn_name: func.name.clone(),
                    kind: site.category,
                    line,
                    col,
                    goal: site.goal.clone(),
                    classification: RepairClass::NoCounterexampleFound,
                    known_facts: Vec::new(),
                    missing_bridge: site.fix.clone(),
                    vertex: Vec::new(),
                    suggested_patches: Vec::new(),
                });
            }
        }
        return;
    }

    // Transitive trap in a callee: locate shortest call chain to a callee with a direct trap site.
    let chain = find_callee_chain(fn_idx, direct_calls, |ci| {
        !collect_direct_trap_sites(
            module,
            &module.functions[ci],
            ci,
            obligations,
            recursive_fns,
            unproved_export_alias_spans,
            diags,
        )
        .is_empty()
    });
    if let Some(ch) = chain {
        let leaf_idx = *ch.last().unwrap();
        let leaf_sites = collect_direct_trap_sites(
            module,
            &module.functions[leaf_idx],
            leaf_idx,
            obligations,
            recursive_fns,
            unproved_export_alias_spans,
            diags,
        );
        let first_hop = FnId(ch[1] as u32);
        let call_span = find_call_span_stmts(&func.body, first_hop).unwrap_or(func.span);
        let chain_s = format_chain(module, &ch);
        if let Some(leaf) = leaf_sites.first() {
            let (leaf_line, leaf_col) = diags.line_col(leaf.span);
            let (call_line, call_col) = diags.line_col(call_span);
            diags.error(
                "IBX2013",
                call_span,
                format!(
                    "Function `{}` failed `no-trap` certification via {chain_s} [{}:{} {}]: {}",
                    func.name, leaf_line, leaf_col, leaf.category, leaf.detail
                ),
                leaf.why.clone(),
                format!("Fix `{}` at line {leaf_line}: {}", module.functions[leaf_idx].name, leaf.fix),
            );
            let id = stable_obligation_id(&func.name, leaf.category, &chain_s, &leaf.goal);
            repair_packets.push(RepairPacket {
                obligation_id: id,
                file: diags.file().to_owned(),
                fn_name: func.name.clone(),
                kind: leaf.category,
                line: call_line,
                col: call_col,
                goal: format!("via {chain_s} (line {leaf_line}): {}", leaf.goal),
                classification: RepairClass::NoCounterexampleFound,
                known_facts: Vec::new(),
                missing_bridge: leaf.fix.clone(),
                vertex: Vec::new(),
                suggested_patches: Vec::new(),
            });
            return;
        }
    }

    diags.error(
        "IBX2013",
        func.span,
        format!("Function `{}` failed `no-trap` certification", func.name),
        "Function or a transitive callee still has an undischarged runtime check (bounds, overflow, division, cast, or `fail(...)`).",
        "Add `requires(...)` bounds so Tier 1 / Farkas discharges all checks, or run with `--explain`.",
    );
}

/// Emit per-site `IBX2002` (`bounds-eliminated`) diagnostics with callee chains and bridge hints.
pub(crate) fn emit_bounds_diagnostics(
    module: &Module,
    fn_idx: usize,
    direct_calls: &[Vec<FnId>],
    repair_packets: &[RepairPacket],
    diags: &mut DiagBag,
) {
    let func = &module.functions[fn_idx];
    let direct = collect_direct_bounds_sites(module, func);
    if !direct.is_empty() {
        for site in &direct {
            let (line, col) = diags.line_col(site.span);
            let existing_bridge = repair_packets
                .iter()
                .find(|p| {
                    p.fn_name == func.name
                        && p.line == line
                        && (p.col == col || p.kind == site.category)
                        && !p.missing_bridge.is_empty()
                })
                .map(|p| p.missing_bridge.clone());
            let why = if let Some(ref br) = existing_bridge {
                format!("{} Missing bridge: `{br}`.", site.why)
            } else {
                site.why.clone()
            };
            diags.error(
                "IBX2002",
                site.span,
                format!(
                    "Function `{}` failed `bounds-eliminated` certification [{}]: {}",
                    func.name, site.category, site.detail
                ),
                why,
                site.fix.clone(),
            );
        }
        return;
    }

    if let Some(ch) = find_callee_chain(fn_idx, direct_calls, |ci| {
        !collect_direct_bounds_sites(module, &module.functions[ci]).is_empty()
    }) {
        let leaf_idx = *ch.last().unwrap();
        let leaf_sites = collect_direct_bounds_sites(module, &module.functions[leaf_idx]);
        let call_span = find_call_span_stmts(&func.body, FnId(ch[1] as u32)).unwrap_or(func.span);
        let chain_s = format_chain(module, &ch);
        if let Some(leaf) = leaf_sites.first() {
            let (leaf_line, leaf_col) = diags.line_col(leaf.span);
            diags.error(
                "IBX2002",
                call_span,
                format!(
                    "Function `{}` failed `bounds-eliminated` certification via {chain_s} [{}:{}]: {}",
                    func.name, leaf_line, leaf_col, leaf.detail
                ),
                leaf.why.clone(),
                format!("Fix `{}` at line {leaf_line}: {}", module.functions[leaf_idx].name, leaf.fix),
            );
            return;
        }
    }

    diags.error(
        "IBX2002",
        func.span,
        format!("Function `{}` failed `bounds-eliminated` certification on one or more loops or callees", func.name),
        "A loop, expression, or transitive callee indexes a buffer not statically proven within `0..len`.",
        "Use a canonical counted `for` loop or add relational bounds / `requires(...)`.",
    );
}

/// Collect direct allocating expressions inside `func`.
fn collect_direct_alloc_sites(func: &Function, is_recursive: bool) -> Vec<(u32, &'static str, String)> {
    let mut out = Vec::new();
    collect_alloc_stmts(&func.body, false, is_recursive, &mut out);
    out
}

fn collect_alloc_stmts(
    stmts: &[Stmt],
    in_nested: bool,
    is_recursive: bool,
    out: &mut Vec<(u32, &'static str, String)>,
) {
    for s in stmts {
        if out.len() >= MAX_SITES_PER_FN {
            return;
        }
        match s {
            Stmt::Let { init, .. } => collect_alloc_expr(init, in_nested, is_recursive, out),
            Stmt::Assign { value: e, .. }
            | Stmt::ExprStmt { expr: e, .. }
            | Stmt::Return { value: Some(e), .. }
            | Stmt::Fail { code: e, .. } => collect_alloc_expr(e, true, is_recursive, out),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                collect_alloc_expr(buf, true, is_recursive, out);
                collect_alloc_expr(index, true, is_recursive, out);
                collect_alloc_expr(value, true, is_recursive, out);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_alloc_expr(cond, true, is_recursive, out);
                collect_alloc_stmts(then_body, true, is_recursive, out);
                collect_alloc_stmts(else_body, true, is_recursive, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_alloc_expr(cond, true, is_recursive, out);
                collect_alloc_stmts(body, true, is_recursive, out);
            }
            Stmt::ForCounted(cf) => {
                collect_alloc_expr(&cf.init, true, is_recursive, out);
                collect_alloc_expr(&cf.limit, true, is_recursive, out);
                collect_alloc_stmts(&cf.body, true, is_recursive, out);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_alloc_stmts(&a.body, true, is_recursive, out);
                }
                collect_alloc_stmts(default_body, true, is_recursive, out);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                collect_alloc_expr(scrutinee, true, is_recursive, out);
                for (_, b) in arms {
                    collect_alloc_stmts(b, true, is_recursive, out);
                }
                collect_alloc_stmts(default_body, true, is_recursive, out);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_alloc_expr(a, true, is_recursive, out);
                }
            }
            Stmt::Contract { cond, .. } => collect_alloc_expr(cond, true, is_recursive, out),
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn collect_alloc_expr(
    e: &Expr,
    in_nested: bool,
    is_recursive: bool,
    out: &mut Vec<(u32, &'static str, String)>,
) {
    if out.len() >= MAX_SITES_PER_FN {
        return;
    }
    match &e.kind {
        ExprKind::NewTypedArray { kind, len, stack_promoted } => {
            if !*stack_promoted {
                let reason = if is_recursive {
                    "stack promotion is disabled in recursive functions".to_owned()
                } else if in_nested {
                    "only outermost `const tmp = new TypedArray(N)` declarations are eligible for stack promotion (not inside loops/branches)".to_owned()
                } else if let ExprKind::LitI32(n) = len.kind {
                    let bytes = (n as i64).saturating_mul(kind.elem_size() as i64);
                    if n <= 0 || n > 1024 || bytes > 8192 {
                        format!("size ({n} elems, {bytes} bytes) exceeds stack-scratch cap (<= 1,024 elems and <= 8,192 bytes)")
                    } else {
                        "local escapes (returned/aliased/reassigned) or exceeds 16 KB frame / 64 KB call-DAG stack cap".to_owned()
                    }
                } else {
                    "length is not a compile-time positive constant (only constant-size non-escaping scratch <= 8 KB stack-promotes)".to_owned()
                };
                out.push((e.span, "new TypedArray", reason));
            }
            collect_alloc_expr(len, true, is_recursive, out);
        }
        ExprKind::NewValueArray { initial_cap, .. } => {
            out.push((e.span, "new ValueArray", "growable `ValueArray` allocates on the heap".into()));
            collect_alloc_expr(initial_cap, true, is_recursive, out);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            out.push((e.span, "ValueArray.push", "`ValueArray.push` may allocate/grow on the heap".into()));
            collect_alloc_expr(arr, true, is_recursive, out);
            collect_alloc_expr(value, true, is_recursive, out);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. } => {
            collect_alloc_expr(left, true, is_recursive, out);
            collect_alloc_expr(right, true, is_recursive, out);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => collect_alloc_expr(arg, true, is_recursive, out),
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray { base, start, end, .. }
        | ExprKind::ParseF64 { buf: base, start, end, .. }
        | ExprKind::Clamp { val: base, lo: start, hi: end, .. }
        | ExprKind::BufFormatWrite { buf: base, offset: start, value: end, .. }
        | ExprKind::FixedArrayWith { base, index: start, value: end, .. }
        | ExprKind::Ternary { cond: base, then_expr: start, else_expr: end }
        | ExprKind::Quantifier { lo: base, hi: start, body: end, .. } => {
            collect_alloc_expr(base, true, is_recursive, out);
            collect_alloc_expr(start, true, is_recursive, out);
            collect_alloc_expr(end, true, is_recursive, out);
        }
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::SimdOp { args, .. } => {
            for a in args {
                collect_alloc_expr(a, true, is_recursive, out);
            }
        }
        _ => {}
    }
}

/// Emit per-site `IBX2001` (`no-alloc`) diagnostics with stack-promotion refusal reason & callee chain.
pub(crate) fn emit_no_alloc_diagnostics(
    module: &Module,
    fn_idx: usize,
    direct_calls: &[Vec<FnId>],
    recursive_fns: &[bool],
    diags: &mut DiagBag,
) {
    let func = &module.functions[fn_idx];
    let prefix = if func.exported {
        format!("Exported kernel `{}` failed mandatory `no-alloc` safety", func.name)
    } else {
        format!("Function `{}` failed `no-alloc` certification", func.name)
    };
    let direct = collect_direct_alloc_sites(func, recursive_fns.get(fn_idx).copied().unwrap_or(false));
    if !direct.is_empty() {
        for (sp, kind, reason) in direct {
            diags.error(
                "IBX2001",
                sp,
                format!("{prefix}: `{kind}` allocates on heap"),
                format!("Heap allocation violates `no-alloc`: {reason}."),
                "Pass a caller-owned `TypedArray` parameter (`In`/`Out`/`InOut`), use `FixedArray<T, N>` (<= 4 KB), or use an outermost non-escaping constant-size `new TypedArray(N)` (<= 8 KB).",
            );
        }
        return;
    }
    if let Some(ch) = find_callee_chain(fn_idx, direct_calls, |ci| {
        !collect_direct_alloc_sites(&module.functions[ci], recursive_fns.get(ci).copied().unwrap_or(false)).is_empty()
    }) {
        let leaf_idx = *ch.last().unwrap();
        let leaf_sites = collect_direct_alloc_sites(&module.functions[leaf_idx], recursive_fns.get(leaf_idx).copied().unwrap_or(false));
        let call_span = find_call_span_stmts(&func.body, FnId(ch[1] as u32)).unwrap_or(func.span);
        let chain_s = format_chain(module, &ch);
        if let Some((lsp, kind, reason)) = leaf_sites.first() {
            let (line, _) = diags.line_col(*lsp);
            diags.error(
                "IBX2001",
                call_span,
                format!("{prefix} via {chain_s} (line {line}: `{kind}`)"),
                format!("Transitive callee allocates on heap: {reason}."),
                format!("Eliminate allocation in `{}` (line {line}) by passing a caller-owned scratch buffer.", module.functions[leaf_idx].name),
            );
            return;
        }
    }
    diags.error(
        "IBX2001",
        func.span,
        format!("{prefix} (LLP 0020.001 §2.1)"),
        "Exported Ibex TS kernels must be strictly `no-alloc` (zero `new TypedArray`/`new ValueArray`/`.push` in transitive callees).",
        "Pre-allocate caller-owned `TypedArray` buffers outside the kernel and pass them as parameters.",
    );
}

/// Find first direct span for `bit-exact` (transcendental `Math.*`), `no-io` (`print`/`console.log`), or `total` (unproved `while`).
fn find_first_math_transcendental(stmts: &[Stmt]) -> Option<(u32, &'static str)> {
    fn in_expr(e: &Expr) -> Option<(u32, &'static str)> {
        match &e.kind {
            ExprKind::Math { op, args } => {
                let name = match op {
                    MathOp::Sin => Some("Math.sin"),
                    MathOp::Cos => Some("Math.cos"),
                    MathOp::Tan => Some("Math.tan"),
                    MathOp::Exp => Some("Math.exp"),
                    MathOp::Log => Some("Math.log"),
                    MathOp::Pow => Some("Math.pow"),
                    _ => None,
                };
                if let Some(n) = name {
                    return Some((e.span, n));
                }
                args.iter().find_map(in_expr)
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::Wrap64Bin { left, right, .. }
            | ExprKind::IndexGet { buf: left, index: right, .. }
            | ExprKind::BinaryRead { buf: left, offset: right, .. }
            | ExprKind::SimdLoad { buf: left, index: right, .. }
            | ExprKind::ValueArrayPush { arr: left, value: right } => in_expr(left).or_else(|| in_expr(right)),
            ExprKind::Un { arg, .. }
            | ExprKind::Bit64Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::FieldGet { base: arg, .. }
            | ExprKind::UnionFieldGet { base: arg, .. }
            | ExprKind::RangedCheck { expr: arg, .. } => in_expr(arg),
            ExprKind::Clamp { val: a, lo: b, hi: c, .. }
            | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c } => {
                in_expr(a).or_else(|| in_expr(b)).or_else(|| in_expr(c))
            }
            ExprKind::Call { args, .. }
            | ExprKind::CallParam { args, .. }
            | ExprKind::StructLit { fields: args, .. }
            | ExprKind::UnionLit { fields: args, .. }
            | ExprKind::FixedArrayLit { elems: args, .. }
            | ExprKind::SimdOp { args, .. } => args.iter().find_map(in_expr),
            _ => None,
        }
    }
    for s in stmts {
        let hit = match s {
            Stmt::Let { init: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::ExprStmt { expr: e, .. }
            | Stmt::Return { value: Some(e), .. } => in_expr(e),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                in_expr(buf).or_else(|| in_expr(index)).or_else(|| in_expr(value))
            }
            Stmt::If { cond, then_body, else_body, .. } => in_expr(cond)
                .or_else(|| find_first_math_transcendental(then_body))
                .or_else(|| find_first_math_transcendental(else_body)),
            Stmt::While { cond, body, .. } => in_expr(cond).or_else(|| find_first_math_transcendental(body)),
            Stmt::ForCounted(cf) => in_expr(&cf.init)
                .or_else(|| in_expr(&cf.limit))
                .or_else(|| find_first_math_transcendental(&cf.body)),
            Stmt::SwitchUnion { arms, default_body, .. } => arms
                .iter()
                .find_map(|a| find_first_math_transcendental(&a.body))
                .or_else(|| find_first_math_transcendental(default_body)),
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => in_expr(scrutinee)
                .or_else(|| arms.iter().find_map(|(_, b)| find_first_math_transcendental(b)))
                .or_else(|| find_first_math_transcendental(default_body)),
            Stmt::Print { args, .. } => args.iter().find_map(in_expr),
            _ => None,
        };
        if hit.is_some() {
            return hit;
        }
    }
    None
}

fn find_first_print(stmts: &[Stmt]) -> Option<u32> {
    for s in stmts {
        match s {
            Stmt::Print { span, .. } => return Some(*span),
            Stmt::If { then_body, else_body, .. } => {
                if let Some(sp) = find_first_print(then_body).or_else(|| find_first_print(else_body)) {
                    return Some(sp);
                }
            }
            Stmt::While { body, .. } => {
                if let Some(sp) = find_first_print(body) {
                    return Some(sp);
                }
            }
            Stmt::ForCounted(cf) => {
                if let Some(sp) = find_first_print(&cf.body) {
                    return Some(sp);
                }
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                if let Some(sp) = arms.iter().find_map(|a| find_first_print(&a.body)).or_else(|| find_first_print(default_body)) {
                    return Some(sp);
                }
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                if let Some(sp) = arms.iter().find_map(|(_, b)| find_first_print(b)).or_else(|| find_first_print(default_body)) {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

fn find_first_while_span(stmts: &[Stmt]) -> Option<u32> {
    for s in stmts {
        match s {
            Stmt::While { span, .. } => return Some(*span),
            Stmt::If { then_body, else_body, .. } => {
                if let Some(sp) = find_first_while_span(then_body).or_else(|| find_first_while_span(else_body)) {
                    return Some(sp);
                }
            }
            Stmt::ForCounted(cf) => {
                if let Some(sp) = find_first_while_span(&cf.body) {
                    return Some(sp);
                }
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                if let Some(sp) = arms.iter().find_map(|a| find_first_while_span(&a.body)).or_else(|| find_first_while_span(default_body)) {
                    return Some(sp);
                }
            }
            Stmt::SwitchInt { arms, default_body, .. } => {
                if let Some(sp) = arms.iter().find_map(|(_, b)| find_first_while_span(b)).or_else(|| find_first_while_span(default_body)) {
                    return Some(sp);
                }
            }
            _ => {}
        }
    }
    None
}

pub(crate) fn emit_bit_exact_diag(
    module: &Module,
    fn_idx: usize,
    direct_calls: &[Vec<FnId>],
    diags: &mut DiagBag,
) {
    let func = &module.functions[fn_idx];
    if let Some((sp, op)) = find_first_math_transcendental(&func.body) {
        diags.error(
            "IBX2006",
            sp,
            format!("Function `{}` failed `bit-exact` certification: `{op}(...)` is non-bit-exact", func.name),
            "Libm transcendentals (`Math.sin/cos/tan/exp/log/pow`) vary in the last ULP across platforms.",
            "Restrict `bit-exact` kernels to IEEE-754 `+ - * / sqrt floor ceil trunc abs min max fround`, integer ops, or a sealed `comptime` lookup table.",
        );
        return;
    }
    if let Some(ch) = find_callee_chain(fn_idx, direct_calls, |ci| find_first_math_transcendental(&module.functions[ci].body).is_some()) {
        let leaf_idx = *ch.last().unwrap();
        let (lsp, op) = find_first_math_transcendental(&module.functions[leaf_idx].body).unwrap();
        let call_span = find_call_span_stmts(&func.body, FnId(ch[1] as u32)).unwrap_or(func.span);
        let (line, _) = diags.line_col(lsp);
        diags.error(
            "IBX2006",
            call_span,
            format!("Function `{}` failed `bit-exact` certification via {} (line {line}: `{op}`)", func.name, format_chain(module, &ch)),
            "Transitive callee invokes a libm transcendental whose last ULP varies across platforms.",
            format!("Remove `{op}` from `{}` (line {line}) or replace with a polynomial/LUT approximation.", module.functions[leaf_idx].name),
        );
        return;
    }
    diags.error(
        "IBX2006",
        func.span,
        format!("Function `{}` failed `bit-exact` certification", func.name),
        "Function transitively calls libm transcendentals (`Math.sin/cos/tan/exp/log/pow`), whose last ULP varies across platforms.",
        "Restrict `bit-exact` kernels to IEEE-754 `+ - * / sqrt floor ceil trunc abs min max fround` and integer ops.",
    );
}

pub(crate) fn emit_no_io_diag(
    module: &Module,
    fn_idx: usize,
    direct_calls: &[Vec<FnId>],
    diags: &mut DiagBag,
) {
    let func = &module.functions[fn_idx];
    if let Some(sp) = find_first_print(&func.body) {
        diags.error(
            "IBX2022",
            sp,
            format!("Function `{}` failed `no-io` certification: `console.log`/`print` call", func.name),
            "`no-io` (including `realtime-audio` and `rollback-deterministic`) forbids `console.log`/`print` (`LLP 0020.015 §3.1`).",
            "Remove this logging/printing statement from certified kernels.",
        );
        return;
    }
    if let Some(ch) = find_callee_chain(fn_idx, direct_calls, |ci| find_first_print(&module.functions[ci].body).is_some()) {
        let leaf_idx = *ch.last().unwrap();
        let lsp = find_first_print(&module.functions[leaf_idx].body).unwrap();
        let call_span = find_call_span_stmts(&func.body, FnId(ch[1] as u32)).unwrap_or(func.span);
        let (line, _) = diags.line_col(lsp);
        diags.error(
            "IBX2022",
            call_span,
            format!("Function `{}` failed `no-io` certification via {} (line {line}: `print`/`console.log`)", func.name, format_chain(module, &ch)),
            "`no-io` forbids transitive logging/printing (`LLP 0020.015 §3.1`).",
            format!("Remove `console.log`/`print` in `{}` (line {line}).", module.functions[leaf_idx].name),
        );
        return;
    }
    diags.error(
        "IBX2022",
        func.span,
        format!("Function `{}` failed `no-io` certification", func.name),
        "`no-io` (including `realtime-audio` and `rollback-deterministic`) forbids `console.log`/`print` in transitive callees (`LLP 0020.015 §3.1`).",
        "Remove logging/printing from certified kernels.",
    );
}

pub(crate) fn emit_total_diag(
    module: &Module,
    fn_idx: usize,
    direct_calls: &[Vec<FnId>],
    own_unproved_while: &[bool],
    recursive_fns: &[bool],
    diags: &mut DiagBag,
) {
    let func = &module.functions[fn_idx];
    if own_unproved_while[fn_idx] {
        let sp = find_first_while_span(&func.body).unwrap_or(func.span);
        diags.error(
            "IBX2007",
            sp,
            format!("Function `{}` failed `terminates`/`total` certification: unproven `while` loop", func.name),
            "This `while` loop lacks a Tier-1-verified `decreases(...)` measure (or its measure was not proven strictly decreasing and >= 0).",
            "Add `invariant(...)` + `decreases(hi - lo)` at the top of the `while` body, or rewrite as a bounded counted `for` loop.",
        );
        return;
    }
    if let Some(ch) = find_callee_chain(fn_idx, direct_calls, |ci| own_unproved_while[ci] || recursive_fns[ci]) {
        let leaf_idx = *ch.last().unwrap();
        let call_span = find_call_span_stmts(&func.body, FnId(ch[1] as u32)).unwrap_or(func.span);
        let reason = if recursive_fns[leaf_idx] { "recursive cycle" } else { "unproven `while` loop" };
        diags.error(
            "IBX2007",
            call_span,
            format!("Function `{}` failed `terminates`/`total` certification via {} ({reason})", func.name, format_chain(module, &ch)),
            "A transitive callee is recursive or contains a `while` loop without a verified `decreases(...)` measure.",
            format!("Prove termination in `{}` (add `decreases(...)` or rewrite iteratively).", module.functions[leaf_idx].name),
        );
        return;
    }
    diags.error(
        "IBX2007",
        func.span,
        format!("Function `{}` failed `total` certification (unproven `while` termination or recursive callee)", func.name),
        "A `while` loop (or transitive callee) lacks a Tier-1-verified `decreases(...)` termination measure.",
        "Add `decreases(hi - lo)` (or rewrite as a bounded counted `for` loop).",
    );
}
