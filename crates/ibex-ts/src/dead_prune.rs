//! Target-aware post-monomorphization dead-function, dead-global, and dead-template pruning
//! (`LLP 0020.010 §4.2`).
//!
//! - `PruneRoots::EntryAll` (default runner/fuzzer/certify builds): roots at ALL entry-module
//!   functions (`!f.name.starts_with("ibxm_")`) and entry/effectful globals, pruning only
//!   unreachable imported functions, pure imported globals, and unreachable imported templates.
//! - `PruneRoots::ExportsOnly` (`--target wasm`, `--library`): roots strictly at `f.exported`
//!   functions + effectful globals, pruning non-exported `benchMain` and dead internal helpers.

use rustc_hash::FxHashSet as HashSet;

use crate::ir::*;
use crate::types::{FnId, SymId};

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum PruneRoots {
    /// Keep all entry-module functions (including `benchMain` and unused entry helpers); prune dead imports.
    EntryAll,
    /// Keep only `export function`s and their transitive callees (for `--target wasm` / library builds).
    ExportsOnly,
}

/// Compact `module.functions`, `module.globals`, and `module.template_specs` to live reachable items,
/// remapping every `FnId` and `GlobalId` cleanly across all expressions and statements.
pub fn prune_dead_items(module: &mut Module, roots: PruneRoots) {
    let nf = module.functions.len();
    let ng = module.globals.len();
    let mut live_fns = vec![false; nf];
    let mut live_globals = vec![false; ng];
    let mut fn_queue: Vec<usize> = Vec::new();
    let mut glob_queue: Vec<usize> = Vec::new();

    for (i, f) in module.functions.iter().enumerate() {
        let is_root = match roots {
            PruneRoots::EntryAll => !f.name.starts_with("ibxm_") && !f.is_comptime_only,
            PruneRoots::ExportsOnly => f.exported,
        };
        if is_root {
            live_fns[i] = true;
            fn_queue.push(i);
        }
    }

    // Preserve all entry globals (under EntryAll) and all effectful/trapping globals unconditionally.
    for (i, g) in module.globals.iter().enumerate() {
        let is_root = match roots {
            PruneRoots::EntryAll => !g.name.starts_with("ibxm_") || global_init_may_have_effect(&g.init),
            PruneRoots::ExportsOnly => global_init_may_have_effect(&g.init),
        };
        if is_root {
            live_globals[i] = true;
            glob_queue.push(i);
        }
    }

    // Complete BFS across `Call`, `FnRef`, `Closure`, and `Global` references.
    while !fn_queue.is_empty() || !glob_queue.is_empty() {
        while let Some(fi) = fn_queue.pop() {
            let mut f_refs = Vec::new();
            let mut g_refs = Vec::new();
            collect_refs_stmts(&module.functions[fi].body, &mut f_refs, &mut g_refs);
            for fid in f_refs {
                let idx = fid.0 as usize;
                if idx < nf && !live_fns[idx] {
                    live_fns[idx] = true;
                    fn_queue.push(idx);
                }
            }
            for gid in g_refs {
                let idx = gid.0 as usize;
                if idx < ng && !live_globals[idx] {
                    live_globals[idx] = true;
                    glob_queue.push(idx);
                }
            }
        }
        while let Some(gi) = glob_queue.pop() {
            let mut f_refs = Vec::new();
            let mut g_refs = Vec::new();
            collect_refs_expr(&module.globals[gi].init, &mut f_refs, &mut g_refs);
            for fid in f_refs {
                let idx = fid.0 as usize;
                if idx < nf && !live_fns[idx] {
                    live_fns[idx] = true;
                    fn_queue.push(idx);
                }
            }
            for gid in g_refs {
                let idx = gid.0 as usize;
                if idx < ng && !live_globals[idx] {
                    live_globals[idx] = true;
                    glob_queue.push(idx);
                }
            }
        }
    }

    // Fast path: nothing pruned.
    if live_fns.iter().all(|&b| b) && live_globals.iter().all(|&b| b) {
        prune_template_specs(module, roots);
        return;
    }

    let mut fn_remap: Vec<Option<FnId>> = vec![None; nf];
    let mut new_fns = Vec::with_capacity(nf);
    for (old_idx, mut f) in module.functions.drain(..).enumerate() {
        if live_fns[old_idx] {
            let new_id = FnId(new_fns.len() as u32);
            fn_remap[old_idx] = Some(new_id);
            f.id = new_id;
            new_fns.push(f);
        }
    }
    module.functions = new_fns;

    let mut glob_remap: Vec<Option<GlobalId>> = vec![None; ng];
    let mut new_globals = Vec::with_capacity(ng);
    for (old_idx, mut g) in module.globals.drain(..).enumerate() {
        if live_globals[old_idx] {
            let new_id = GlobalId(new_globals.len() as u32);
            glob_remap[old_idx] = Some(new_id);
            g.id = new_id;
            new_globals.push(g);
        }
    }
    module.globals = new_globals;

    // Remap all `FnId` and `GlobalId` references across retained functions and globals.
    for f in &mut module.functions {
        remap_stmts(&mut f.body, &fn_remap, &glob_remap);
    }
    for g in &mut module.globals {
        remap_expr(&mut g.init, &fn_remap, &glob_remap);
    }

    prune_template_specs(module, roots);
}

fn prune_template_specs(module: &mut Module, roots: PruneRoots) {
    let live_syms: HashSet<SymId> = module
        .functions
        .iter()
        .filter_map(|f| f.source_template_sym)
        .collect();
    module.template_specs.retain(|ts| {
        live_syms.contains(&ts.sym)
            || (roots == PruneRoots::EntryAll && !ts.name.starts_with("ibxm_"))
    });
}

fn global_init_may_have_effect(e: &Expr) -> bool {
    !matches!(
        &e.kind,
        ExprKind::LitF64(_)
            | ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitI53(_)
            | ExprKind::LitI64(_)
            | ExprKind::LitU64(_)
            | ExprKind::LitBool(_)
            | ExprKind::BytesLit(_)
            | ExprKind::ConstTable(_)
    )
}

fn collect_refs_stmts(stmts: &[Stmt], fns: &mut Vec<FnId>, globs: &mut Vec<GlobalId>) {
    for s in stmts {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::ExprStmt { expr: e, .. }
            | Stmt::Fail { code: e, .. }
            | Stmt::Contract { cond: e, .. } => collect_refs_expr(e, fns, globs),
            Stmt::Return { value: Some(e), .. } => collect_refs_expr(e, fns, globs),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                collect_refs_expr(buf, fns, globs);
                collect_refs_expr(index, fns, globs);
                collect_refs_expr(value, fns, globs);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    collect_refs_expr(a, fns, globs);
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                collect_refs_expr(cond, fns, globs);
                collect_refs_stmts(then_body, fns, globs);
                collect_refs_stmts(else_body, fns, globs);
            }
            Stmt::While { cond, body, .. } => {
                collect_refs_expr(cond, fns, globs);
                collect_refs_stmts(body, fns, globs);
            }
            Stmt::ForCounted(cf) => {
                collect_refs_expr(&cf.init, fns, globs);
                collect_refs_expr(&cf.limit, fns, globs);
                collect_refs_stmts(&cf.body, fns, globs);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    collect_refs_stmts(&a.body, fns, globs);
                }
                collect_refs_stmts(default_body, fns, globs);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                collect_refs_expr(scrutinee, fns, globs);
                for (_, b) in arms {
                    collect_refs_stmts(b, fns, globs);
                }
                collect_refs_stmts(default_body, fns, globs);
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn collect_refs_expr(e: &Expr, fns: &mut Vec<FnId>, globs: &mut Vec<GlobalId>) {
    match &e.kind {
        ExprKind::Global(g) => globs.push(*g),
        ExprKind::FnRef(fid) => fns.push(*fid),
        ExprKind::Closure { fn_id, captures } => {
            fns.push(*fn_id);
            for c in captures {
                collect_refs_expr(c, fns, globs);
            }
        }
        ExprKind::Call { callee, args } => {
            fns.push(*callee);
            for a in args {
                collect_refs_expr(a, fns, globs);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            collect_refs_expr(left, fns, globs);
            collect_refs_expr(right, fns, globs);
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
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. } => collect_refs_expr(arg, fns, globs),
        ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. } => {
            collect_refs_expr(a, fns, globs);
            collect_refs_expr(b, fns, globs);
            collect_refs_expr(c, fns, globs);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                collect_refs_expr(a, fns, globs);
            }
        }
        _ => {}
    }
}

fn remap_stmts(stmts: &mut [Stmt], fn_map: &[Option<FnId>], g_map: &[Option<GlobalId>]) {
    for s in stmts {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::ExprStmt { expr: e, .. }
            | Stmt::Fail { code: e, .. }
            | Stmt::Contract { cond: e, .. } => remap_expr(e, fn_map, g_map),
            Stmt::Return { value: Some(e), .. } => remap_expr(e, fn_map, g_map),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                remap_expr(buf, fn_map, g_map);
                remap_expr(index, fn_map, g_map);
                remap_expr(value, fn_map, g_map);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    remap_expr(a, fn_map, g_map);
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                remap_expr(cond, fn_map, g_map);
                remap_stmts(then_body, fn_map, g_map);
                remap_stmts(else_body, fn_map, g_map);
            }
            Stmt::While { cond, body, .. } => {
                remap_expr(cond, fn_map, g_map);
                remap_stmts(body, fn_map, g_map);
            }
            Stmt::ForCounted(cf) => {
                remap_expr(&mut cf.init, fn_map, g_map);
                remap_expr(&mut cf.limit, fn_map, g_map);
                if let Some(BufRef::Global(g)) = &mut cf.limit_buf
                    && let Some(ng) = g_map[g.0 as usize]
                {
                    *g = ng;
                }
                for b in &mut cf.cert.hoisted_bufs {
                    if let BufRef::Global(g) = b
                        && let Some(ng) = g_map[g.0 as usize]
                    {
                        *g = ng;
                    }
                }
                for b in &mut cf.cert.restrict_bufs {
                    if let BufRef::Global(g) = b
                        && let Some(ng) = g_map[g.0 as usize]
                    {
                        *g = ng;
                    }
                }
                for (a, b) in &mut cf.cert.alias_guard_pairs {
                    if let BufRef::Global(g) = a
                        && let Some(ng) = g_map[g.0 as usize]
                    {
                        *g = ng;
                    }
                    if let BufRef::Global(g) = b
                        && let Some(ng) = g_map[g.0 as usize]
                    {
                        *g = ng;
                    }
                }
                remap_stmts(&mut cf.body, fn_map, g_map);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    remap_stmts(&mut a.body, fn_map, g_map);
                }
                remap_stmts(default_body, fn_map, g_map);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                remap_expr(scrutinee, fn_map, g_map);
                for (_, b) in arms {
                    remap_stmts(b, fn_map, g_map);
                }
                remap_stmts(default_body, fn_map, g_map);
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn remap_expr(e: &mut Expr, fn_map: &[Option<FnId>], g_map: &[Option<GlobalId>]) {
    match &mut e.kind {
        ExprKind::Global(g) => {
            if let Some(ng) = g_map[g.0 as usize] {
                *g = ng;
            }
        }
        ExprKind::FnRef(fid) => {
            if let Some(nf) = fn_map[fid.0 as usize] {
                *fid = nf;
            }
        }
        ExprKind::Closure { fn_id, captures } => {
            if let Some(nf) = fn_map[fn_id.0 as usize] {
                *fn_id = nf;
            }
            for c in captures {
                remap_expr(c, fn_map, g_map);
            }
        }
        ExprKind::Call { callee, args } => {
            if let Some(nf) = fn_map[callee.0 as usize] {
                *callee = nf;
            }
            for a in args {
                remap_expr(a, fn_map, g_map);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            remap_expr(left, fn_map, g_map);
            remap_expr(right, fn_map, g_map);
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
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. } => remap_expr(arg, fn_map, g_map),
        ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::FixedArrayWith { base: a, index: b, value: c, .. } => {
            remap_expr(a, fn_map, g_map);
            remap_expr(b, fn_map, g_map);
            remap_expr(c, fn_map, g_map);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                remap_expr(a, fn_map, g_map);
            }
        }
        _ => {}
    }
}
