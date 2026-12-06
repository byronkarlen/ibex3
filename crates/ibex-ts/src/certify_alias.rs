//! Interprocedural buffer exclusivity propagation, local writable aliasing checks,
//! and transitive effect (`bit-exact`, `pure`, `no-mutable-global`) analysis (`LLP 0017.005` G6).

use std::collections::{BTreeMap, BTreeSet};

use crate::diag::DiagBag;
use crate::ir::*;
use crate::types::{FnId, Ty};

/// Origin of a buffer binding for interprocedural exclusivity propagation (`LLP 0017.005` G6).
#[derive(Copy, Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum BufRoot {
    Param(LocalId),
    Fresh(LocalId),
    ConstGlobal(GlobalId),
    MutGlobal(GlobalId),
}

#[derive(Clone, Debug)]
pub(crate) struct CallSiteArgs {
    pub callee: FnId,
    pub span: u32,
    pub args: Vec<(Option<BufRoot>, bool, u32)>,
}

pub(crate) struct ModuleAliasEffects {
    pub entry_exclusivity: Vec<Vec<(LocalId, LocalId)>>,
    pub guaranteed_disjoint: Vec<Vec<(LocalId, LocalId)>>,
    pub non_bit_exact: Vec<bool>,
    pub impure: Vec<bool>,
    pub fn_roots: Vec<BTreeMap<LocalId, BufRoot>>,
}

/// Compute interprocedural written-param propagation, local alias diagnostics (`IBX2010`, `IBX1040`),
/// caller-proven `guaranteed_disjoint_pairs`, and transitive `bit-exact`/`pure` properties.
pub(crate) fn analyze_module_aliasing_and_effects(
    module: &Module,
    direct_calls: &[Vec<FnId>],
    written_params: &mut [Vec<bool>],
    param_forwards: &mut [Vec<(usize, FnId, usize)>],
    diags: &mut DiagBag,
) -> ModuleAliasEffects {
    let nf = module.functions.len();
    let mut call_sites: Vec<Vec<CallSiteArgs>> = vec![Vec::new(); nf];
    let mut fn_roots: Vec<BTreeMap<LocalId, BufRoot>> = Vec::with_capacity(nf);
    let mut non_bit_exact = vec![false; nf];
    let mut impure = vec![false; nf];

    for (i, f) in module.functions.iter().enumerate() {
        let mut alias_writes = Vec::new();
        let roots = scan_fn_lineage_and_calls(
            module,
            f,
            &mut written_params[i],
            &mut param_forwards[i],
            &mut call_sites[i],
            &mut alias_writes,
        );
        fn_roots.push(roots);
        for (span, code) in alias_writes {
            if code == "IBX1040" {
                diags.error(
                    "IBX1040",
                    span,
                    "Cannot mutate readonly constant table or `In<T>` buffer",
                    "Readonly buffers are placed in `.rodata` or passed as `const` pointers.",
                    "Write to a mutable `Out<T>` / `InOut<T>` parameter instead.",
                );
            } else {
                diags.error(
                    "IBX2010",
                    span,
                    "Writable local alias of buffer violates single-owner exclusivity",
                    "Creating a local alias (`const b = a; b[i] = ...`) breaks disjoint-buffer verification.",
                    "Mutate the owning buffer parameter directly instead of aliasing it.",
                );
            }
        }
        scan_fn_direct_effects(module, &f.body, &mut non_bit_exact[i], &mut impure[i]);
    }

    // Re-run fixed-point for `written_params`, `non_bit_exact`, and `impure`.
    for (i, wp) in written_params.iter().enumerate() {
        if wp.iter().any(|&w| w) {
            impure[i] = true;
        }
    }
    loop {
        let mut changed = false;
        for i in 0..nf {
            for &(p_idx, callee, callee_p_idx) in &param_forwards[i] {
                if callee_p_idx < written_params[callee.0 as usize].len()
                    && written_params[callee.0 as usize][callee_p_idx]
                    && !written_params[i][p_idx]
                {
                    written_params[i][p_idx] = true;
                    impure[i] = true;
                    changed = true;
                }
            }
            for &callee in &direct_calls[i] {
                let ci = callee.0 as usize;
                if non_bit_exact[ci] && !non_bit_exact[i] {
                    non_bit_exact[i] = true;
                    changed = true;
                }
                if impure[ci] && !impure[i] {
                    impure[i] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Validate all call sites for readonly-to-mutating (`IBX1040`) and same-root mutating alias (`IBX2010`).
    let mut sites_by_callee: Vec<Vec<(usize, &CallSiteArgs)>> = vec![Vec::new(); nf];
    for (caller_idx, sites) in call_sites.iter().enumerate() {
        for site in sites {
            let ci = site.callee.0 as usize;
            sites_by_callee[ci].push((caller_idx, site));
            for (k, &(_, is_ro, arg_span)) in site.args.iter().enumerate() {
                let callee_writes = written_params[ci].get(k).copied().unwrap_or(false);
                if callee_writes && is_ro {
                    diags.error(
                        "IBX1040",
                        arg_span,
                        format!(
                            "Cannot pass readonly buffer to mutating parameter {} of `{}`",
                            k + 1,
                            module.functions[ci].name
                        ),
                        "Parameter is mutated inside the callee; passing `In<T>` / `Readonly` / `constTable` violates immutability.",
                        "Pass a writable buffer or change the parameter mode to `InOut<T>` / `Out<T>`.",
                    );
                }
            }
            // Internal (non-exported) callees rely on caller exclusivity rather than runtime entry guards.
            if !module.functions[ci].exported {
                for a in 0..site.args.len() {
                    let Some(ra) = site.args[a].0 else { continue };
                    let wa = written_params[ci].get(a).copied().unwrap_or(false);
                    for b in (a + 1)..site.args.len() {
                        let Some(rb) = site.args[b].0 else { continue };
                        let wb = written_params[ci].get(b).copied().unwrap_or(false);
                        if (wa || wb) && ra == rb {
                            diags.error(
                                "IBX2010",
                                site.span,
                                format!(
                                    "Aliased mutable buffer passed to `{}` (arguments {} and {} share backing storage)",
                                    module.functions[ci].name,
                                    a + 1,
                                    b + 1
                                ),
                                "Ibex TS enforces Rust-style `&mut` exclusivity across internal call arguments (LLP 0017.005 G6).",
                                "Pass distinct non-overlapping buffers for mutating call arguments.",
                            );
                        }
                    }
                }
            }
        }
    }

    // Compute entry-checked exclusivity pairs on exported functions.
    let mut entry_exclusivity: Vec<Vec<(LocalId, LocalId)>> = vec![Vec::new(); nf];
    let mut disjoint_sets: Vec<BTreeSet<(LocalId, LocalId)>> = vec![BTreeSet::new(); nf];
    for (i, func) in module.functions.iter().enumerate() {
        if !func.exported {
            continue;
        }
        let buf_params: Vec<(usize, LocalId, Ty)> = func
            .params
            .iter()
            .enumerate()
            .filter_map(|(idx, &lid)| {
                let ty = func.locals[lid.0 as usize].ty;
                ty.is_buffer().then_some((idx, lid, ty))
            })
            .collect();
        for &(m_idx, m_lid, m_ty) in &buf_params {
            if matches!(m_ty, Ty::TypedArray(_)) && written_params[i][m_idx] {
                for &(_, o_lid, _) in &buf_params {
                    if o_lid == m_lid {
                        continue;
                    }
                    let pair = if m_lid < o_lid {
                        (m_lid, o_lid)
                    } else {
                        (o_lid, m_lid)
                    };
                    if !entry_exclusivity[i].contains(&pair) {
                        entry_exclusivity[i].push(pair);
                        disjoint_sets[i].insert(pair);
                    }
                }
            }
        }
    }

    // Monotone interprocedural propagation of caller-proven disjoint pairs to internal callees (G6).
    loop {
        let mut changed = false;
        for ci in 0..nf {
            let func = &module.functions[ci];
            if func.exported || sites_by_callee[ci].is_empty() {
                continue;
            }
            let buf_params: Vec<(usize, LocalId)> = func
                .params
                .iter()
                .enumerate()
                .filter_map(|(idx, &lid)| func.locals[lid.0 as usize].ty.is_buffer().then_some((idx, lid)))
                .collect();
            for x in 0..buf_params.len() {
                let (ia, la) = buf_params[x];
                for &(ib, lb) in buf_params.iter().skip(x + 1) {
                    let pair = if la < lb { (la, lb) } else { (lb, la) };
                    if disjoint_sets[ci].contains(&pair) {
                        continue;
                    }
                    let all_sites_disjoint = sites_by_callee[ci].iter().all(|&(caller_idx, site)| {
                        let ra = site.args.get(ia).and_then(|t| t.0);
                        let rb = site.args.get(ib).and_then(|t| t.0);
                        roots_disjoint_in_caller(ra, rb, &disjoint_sets[caller_idx])
                    });
                    if all_sites_disjoint {
                        disjoint_sets[ci].insert(pair);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let guaranteed_disjoint = disjoint_sets
        .into_iter()
        .map(|s| s.into_iter().collect())
        .collect();

    ModuleAliasEffects {
        entry_exclusivity,
        guaranteed_disjoint,
        non_bit_exact,
        impure,
        fn_roots,
    }
}

/// True if two buffer roots inside `caller` are provably disjoint in host memory.
pub(crate) fn roots_disjoint_in_caller(
    ra: Option<BufRoot>,
    rb: Option<BufRoot>,
    caller_disjoint: &BTreeSet<(LocalId, LocalId)>,
) -> bool {
    let (Some(a), Some(b)) = (ra, rb) else {
        return false;
    };
    match (a, b) {
        (BufRoot::Param(pa), BufRoot::Param(pb)) if pa != pb => {
            let p = if pa < pb { (pa, pb) } else { (pb, pa) };
            caller_disjoint.contains(&p)
        }
        (BufRoot::Fresh(fa), BufRoot::Fresh(fb)) => fa != fb,
        (BufRoot::Fresh(_), BufRoot::Param(_) | BufRoot::ConstGlobal(_) | BufRoot::MutGlobal(_))
        | (BufRoot::Param(_) | BufRoot::ConstGlobal(_) | BufRoot::MutGlobal(_), BufRoot::Fresh(_)) => {
            true
        }
        (BufRoot::ConstGlobal(_), BufRoot::Param(_))
        | (BufRoot::Param(_), BufRoot::ConstGlobal(_)) => true,
        (BufRoot::ConstGlobal(ga), BufRoot::ConstGlobal(gb)) => ga != gb,
        _ => false,
    }
}

fn scan_fn_lineage_and_calls(
    module: &Module,
    func: &Function,
    written_params: &mut [bool],
    param_forwards: &mut Vec<(usize, FnId, usize)>,
    call_sites: &mut Vec<CallSiteArgs>,
    alias_write_spans: &mut Vec<(u32, &'static str)>,
) -> BTreeMap<LocalId, BufRoot> {
    let mut roots: BTreeMap<LocalId, BufRoot> = BTreeMap::new();
    for &pid in &func.params {
        if func.locals[pid.0 as usize].ty.is_buffer() {
            roots.insert(pid, BufRoot::Param(pid));
        }
    }
    collect_roots_stmts(module, func, &func.body, &mut roots);
    scan_calls_and_writes_stmts(
        module,
        func,
        &func.body,
        &roots,
        written_params,
        param_forwards,
        call_sites,
        alias_write_spans,
    );
    roots
}

fn expr_buf_root(e: &Expr, roots: &BTreeMap<LocalId, BufRoot>, module: &Module) -> Option<BufRoot> {
    match &e.kind {
        ExprKind::Local(l) => roots.get(l).copied(),
        ExprKind::Global(g) => {
            if module.globals[g.0 as usize].is_const {
                Some(BufRoot::ConstGlobal(*g))
            } else {
                Some(BufRoot::MutGlobal(*g))
            }
        }
        ExprKind::OpenSlab { bytes, .. } => expr_buf_root(bytes, roots, module),
        ExprKind::StrSlice { base, .. } => expr_buf_root(base, roots, module),
        ExprKind::SlabAtField { slab, .. } => expr_buf_root(slab, roots, module),
        _ => None,
    }
}

fn expr_is_readonly_buf(e: &Expr, func: &Function, module: &Module) -> bool {
    match &e.kind {
        ExprKind::Local(l) => func.locals[l.0 as usize].is_readonly,
        ExprKind::Global(g) => module.globals[g.0 as usize].is_readonly,
        ExprKind::ConstTable(_) | ExprKind::BytesLit(_) => true,
        _ => false,
    }
}

fn collect_roots_stmts(
    module: &Module,
    func: &Function,
    stmts: &[Stmt],
    roots: &mut BTreeMap<LocalId, BufRoot>,
) {
    for s in stmts {
        match s {
            Stmt::Let { local, init, .. } => {
                if func.locals[local.0 as usize].ty.is_buffer() {
                    if matches!(
                        init.kind,
                        ExprKind::NewTypedArray { .. }
                            | ExprKind::NewValueArray { .. }
                            | ExprKind::ConstTable(_)
                    ) {
                        roots.insert(*local, BufRoot::Fresh(*local));
                    } else if let Some(r) = expr_buf_root(init, roots, module) {
                        roots.insert(*local, r);
                    }
                }
            }
            Stmt::Assign { local, .. } => {
                if func.locals[local.0 as usize].ty.is_buffer() {
                    roots.remove(local);
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_roots_stmts(module, func, then_body, roots);
                collect_roots_stmts(module, func, else_body, roots);
            }
            Stmt::While { body, .. } => collect_roots_stmts(module, func, body, roots),
            Stmt::ForCounted(cf) => collect_roots_stmts(module, func, &cf.body, roots),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_roots_stmts(module, func, &a.body, roots);
                }
                collect_roots_stmts(module, func, default_body, roots);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_roots_stmts(module, func, b, roots);
                }
                collect_roots_stmts(module, func, default_body, roots);
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_calls_and_writes_stmts(
    module: &Module,
    func: &Function,
    stmts: &[Stmt],
    roots: &BTreeMap<LocalId, BufRoot>,
    written_params: &mut [bool],
    param_forwards: &mut Vec<(usize, FnId, usize)>,
    call_sites: &mut Vec<CallSiteArgs>,
    alias_write_spans: &mut Vec<(u32, &'static str)>,
) {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf,
                index,
                value,
                span,
                ..
            } => {
                check_buf_write_root(buf, *span, func, roots, written_params, alias_write_spans);
                scan_calls_expr(module, func, buf, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, index, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, value, roots, param_forwards, call_sites);
            }
            Stmt::BinaryWrite {
                buf,
                offset,
                value,
                span,
                ..
            } => {
                check_buf_write_root(buf, *span, func, roots, written_params, alias_write_spans);
                scan_calls_expr(module, func, buf, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, offset, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, value, roots, param_forwards, call_sites);
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                scan_calls_expr(module, func, init, roots, param_forwards, call_sites);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_calls_expr(module, func, cond, roots, param_forwards, call_sites);
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    then_body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                );
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    else_body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                );
            }
            Stmt::While { cond, body, .. } => {
                scan_calls_expr(module, func, cond, roots, param_forwards, call_sites);
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                );
            }
            Stmt::ForCounted(cf) => {
                scan_calls_expr(module, func, &cf.init, roots, param_forwards, call_sites);
                scan_calls_expr(module, func, &cf.limit, roots, param_forwards, call_sites);
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    &cf.body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                );
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_calls_and_writes_stmts(
                        module,
                        func,
                        &a.body,
                        roots,
                        written_params,
                        param_forwards,
                        call_sites,
                        alias_write_spans,
                    );
                }
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    default_body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                );
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_calls_expr(module, func, scrutinee, roots, param_forwards, call_sites);
                for (_, b) in arms {
                    scan_calls_and_writes_stmts(
                        module,
                        func,
                        b,
                        roots,
                        written_params,
                        param_forwards,
                        call_sites,
                        alias_write_spans,
                    );
                }
                scan_calls_and_writes_stmts(
                    module,
                    func,
                    default_body,
                    roots,
                    written_params,
                    param_forwards,
                    call_sites,
                    alias_write_spans,
                );
            }
            Stmt::Return { value: Some(v), .. } => {
                scan_calls_expr(module, func, v, roots, param_forwards, call_sites);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    scan_calls_expr(module, func, a, roots, param_forwards, call_sites);
                }
            }
            _ => {}
        }
    }
}

fn check_buf_write_root(
    buf: &Expr,
    span: u32,
    func: &Function,
    roots: &BTreeMap<LocalId, BufRoot>,
    written_params: &mut [bool],
    alias_write_spans: &mut Vec<(u32, &'static str)>,
) {
    if let ExprKind::Local(l) = buf.kind
        && let Some(&root) = roots.get(&l)
    {
        match root {
            BufRoot::Param(p) => {
                if let Some(p_idx) = func.params.iter().position(|&x| x == p) {
                    written_params[p_idx] = true;
                }
                if p != l {
                    alias_write_spans.push((span, "IBX2010"));
                }
            }
            BufRoot::Fresh(orig) if orig != l => {
                alias_write_spans.push((span, "IBX2010"));
            }
            BufRoot::ConstGlobal(_) => {
                alias_write_spans.push((span, "IBX1040"));
            }
            _ => {}
        }
    }
}

fn scan_calls_expr(
    module: &Module,
    func: &Function,
    e: &Expr,
    roots: &BTreeMap<LocalId, BufRoot>,
    param_forwards: &mut Vec<(usize, FnId, usize)>,
    call_sites: &mut Vec<CallSiteArgs>,
) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            let mut site_args = Vec::with_capacity(args.len());
            for (arg_idx, a) in args.iter().enumerate() {
                let r = expr_buf_root(a, roots, module);
                if let Some(BufRoot::Param(p)) = r
                    && let Some(p_idx) = func.params.iter().position(|&x| x == p)
                {
                    param_forwards.push((p_idx, *callee, arg_idx));
                }
                site_args.push((r, expr_is_readonly_buf(a, func, module), a.span));
                scan_calls_expr(module, func, a, roots, param_forwards, call_sites);
            }
            call_sites.push(CallSiteArgs {
                callee: *callee,
                span: e.span,
                args: site_args,
            });
        }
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
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => {
            scan_calls_expr(module, func, left, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, right, roots, param_forwards, call_sites);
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
        } => scan_calls_expr(module, func, arg, roots, param_forwards, call_sites),
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                scan_calls_expr(module, func, a, roots, param_forwards, call_sites);
            }
        }
        ExprKind::StrSlice { base, start, end } => {
            scan_calls_expr(module, func, base, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, start, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, end, roots, param_forwards, call_sites);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_calls_expr(module, func, cond, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, then_expr, roots, param_forwards, call_sites);
            scan_calls_expr(module, func, else_expr, roots, param_forwards, call_sites);
        }
        _ => {}
    }
}

fn scan_fn_direct_effects(
    module: &Module,
    stmts: &[Stmt],
    has_non_bit_exact: &mut bool,
    has_impure_io_or_global: &mut bool,
) {
    for s in stmts {
        match s {
            Stmt::Print { args, .. } => {
                *has_impure_io_or_global = true;
                for a in args {
                    scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
                }
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                scan_expr_effects(module, init, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                if matches!(buf.kind, ExprKind::Global(_)) {
                    *has_impure_io_or_global = true;
                }
                scan_expr_effects(module, buf, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, index, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, value, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                if matches!(buf.kind, ExprKind::Global(_)) {
                    *has_impure_io_or_global = true;
                }
                scan_expr_effects(module, buf, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, offset, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, value, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, then_body, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, else_body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::ForCounted(cf) => {
                scan_expr_effects(module, &cf.init, has_non_bit_exact, has_impure_io_or_global);
                scan_expr_effects(module, &cf.limit, has_non_bit_exact, has_impure_io_or_global);
                scan_fn_direct_effects(module, &cf.body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_fn_direct_effects(module, &a.body, has_non_bit_exact, has_impure_io_or_global);
                }
                scan_fn_direct_effects(module, default_body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_expr_effects(module, scrutinee, has_non_bit_exact, has_impure_io_or_global);
                for (_, b) in arms {
                    scan_fn_direct_effects(module, b, has_non_bit_exact, has_impure_io_or_global);
                }
                scan_fn_direct_effects(module, default_body, has_non_bit_exact, has_impure_io_or_global);
            }
            Stmt::Return { value: Some(v), .. } => {
                scan_expr_effects(module, v, has_non_bit_exact, has_impure_io_or_global);
            }
            _ => {}
        }
    }
}

fn scan_expr_effects(
    module: &Module,
    e: &Expr,
    has_non_bit_exact: &mut bool,
    has_impure_io_or_global: &mut bool,
) {
    match &e.kind {
        ExprKind::Global(g) => {
            if !module.globals[g.0 as usize].is_const {
                *has_impure_io_or_global = true;
            }
        }
        ExprKind::Math { op, args } => {
            if matches!(
                op,
                MathOp::Sin | MathOp::Cos | MathOp::Tan | MathOp::Exp | MathOp::Log | MathOp::Pow
            ) {
                *has_non_bit_exact = true;
            }
            for a in args {
                scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
            }
        }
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
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => {
            scan_expr_effects(module, left, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, right, has_non_bit_exact, has_impure_io_or_global);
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
        } => scan_expr_effects(module, arg, has_non_bit_exact, has_impure_io_or_global),
        ExprKind::Call { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                scan_expr_effects(module, a, has_non_bit_exact, has_impure_io_or_global);
            }
        }
        ExprKind::StrSlice { base, start, end } => {
            scan_expr_effects(module, base, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, start, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, end, has_non_bit_exact, has_impure_io_or_global);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_effects(module, cond, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, then_expr, has_non_bit_exact, has_impure_io_or_global);
            scan_expr_effects(module, else_expr, has_non_bit_exact, has_impure_io_or_global);
        }
        _ => {}
    }
}
