//! AST/TypedIR traversal helpers for `certify.rs` (allocation, call graph, written params,
//! loop buffer scanning, unchecked-index marking, and checked-access verification).
//!
//! @ref LLP 0017.001#21-strictly-scalar--flat-buffer-view-exports-pure-2a-decoupled-from-optimization-tier — certifier IR scans

use std::collections::{BTreeMap, BTreeSet};

use crate::certify_alias::{BufRoot, RootSet};
use crate::diag::DiagBag;
use crate::ir::*;
use crate::types::{FnId, Ty};

/// Recognize `iv` (`Some(0)`) or constant non-negative stencil offset `iv + C` / `C + iv` (`Some(C)`).
pub(crate) fn extract_iv_plus_const(e: &Expr, iv: LocalId) -> Option<u32> {
    match &e.kind {
        ExprKind::Local(l) if *l == iv => Some(0),
        ExprKind::Bin {
            op: BinOp::Add,
            left,
            right,
        }
        | ExprKind::I53Bin {
            op: BinOp::Add,
            left,
            right,
            ..
        } => {
            if matches!(left.kind, ExprKind::Local(l) if l == iv) {
                match right.kind {
                    ExprKind::LitI32(c) if (0..=65536).contains(&c) => Some(c as u32),
                    ExprKind::LitU32(c) if c <= 65536 => Some(c),
                    _ => None,
                }
            } else if matches!(right.kind, ExprKind::Local(l) if l == iv) {
                match left.kind {
                    ExprKind::LitI32(c) if (0..=65536).contains(&c) => Some(c as u32),
                    ExprKind::LitU32(c) if c <= 65536 => Some(c),
                    _ => None,
                }
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn buf_ty(b: BufRef, local_tys: &[Ty], global_tys: &[Ty]) -> Ty {
    match b {
        BufRef::Local(l) => local_tys[l.0 as usize],
        BufRef::Global(g) => global_tys[g.0 as usize],
    }
}

pub(crate) fn buffers_may_alias(a: Ty, b: Ty) -> bool {
    match (a, b) {
        (Ty::ValueArray(ea), Ty::ValueArray(eb)) => ea == eb,
        (Ty::ValueArray(_), _) | (_, Ty::ValueArray(_)) => false,
        _ => a.is_buffer() && b.is_buffer(),
    }
}

pub(crate) fn expr_buf_ref(e: &Expr) -> Option<BufRef> {
    match e.kind {
        ExprKind::Local(l) => Some(BufRef::Local(l)),
        ExprKind::Global(g) => Some(BufRef::Global(g)),
        _ => None,
    }
}

pub(crate) fn scan_stmts_alloc_calls(stmts: &[Stmt], alloc: &mut bool, calls: &mut Vec<FnId>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } | Stmt::Assign { value: init, .. } | Stmt::ExprStmt { expr: init, .. } => {
                scan_expr_alloc_calls(init, alloc, calls);
            }
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                scan_expr_alloc_calls(buf, alloc, calls);
                scan_expr_alloc_calls(index, alloc, calls);
                scan_expr_alloc_calls(value, alloc, calls);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                scan_expr_alloc_calls(buf, alloc, calls);
                scan_expr_alloc_calls(offset, alloc, calls);
                scan_expr_alloc_calls(value, alloc, calls);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_expr_alloc_calls(cond, alloc, calls);
                scan_stmts_alloc_calls(then_body, alloc, calls);
                scan_stmts_alloc_calls(else_body, alloc, calls);
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_alloc_calls(cond, alloc, calls);
                scan_stmts_alloc_calls(body, alloc, calls);
            }
            Stmt::ForCounted(cf) => {
                scan_expr_alloc_calls(&cf.init, alloc, calls);
                scan_expr_alloc_calls(&cf.limit, alloc, calls);
                scan_stmts_alloc_calls(&cf.body, alloc, calls);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_stmts_alloc_calls(&a.body, alloc, calls);
                }
                scan_stmts_alloc_calls(default_body, alloc, calls);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_expr_alloc_calls(scrutinee, alloc, calls);
                for (_, b) in arms {
                    scan_stmts_alloc_calls(b, alloc, calls);
                }
                scan_stmts_alloc_calls(default_body, alloc, calls);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                scan_expr_alloc_calls(v, alloc, calls);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    scan_expr_alloc_calls(a, alloc, calls);
                }
            }
            Stmt::Contract { cond, .. } => {
                scan_expr_alloc_calls(cond, alloc, calls);
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. } => {}
        }
    }
}

pub(crate) fn scan_expr_alloc_calls(e: &Expr, alloc: &mut bool, calls: &mut Vec<FnId>) {
    match &e.kind {
        ExprKind::NewTypedArray { len, .. } => {
            *alloc = true;
            scan_expr_alloc_calls(len, alloc, calls);
        }
        ExprKind::NewValueArray { initial_cap, .. } => {
            *alloc = true;
            scan_expr_alloc_calls(initial_cap, alloc, calls);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            *alloc = true;
            scan_expr_alloc_calls(arr, alloc, calls);
            scan_expr_alloc_calls(value, alloc, calls);
        }
        ExprKind::Call { callee, args } => {
            calls.push(*callee);
            for a in args {
                scan_expr_alloc_calls(a, alloc, calls);
            }
        }
        ExprKind::CallParam { args, .. } => {
            for a in args {
                scan_expr_alloc_calls(a, alloc, calls);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. } => {
            scan_expr_alloc_calls(left, alloc, calls);
            scan_expr_alloc_calls(right, alloc, calls);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => scan_expr_alloc_calls(arg, alloc, calls),
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                scan_expr_alloc_calls(a, alloc, calls);
            }
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        }
        | ExprKind::Clamp {
            val: base,
            lo: start,
            hi: end,
            ..
        }
        | ExprKind::Quantifier {
            lo: base,
            hi: start,
            body: end,
            ..
        } => {
            scan_expr_alloc_calls(base, alloc, calls);
            scan_expr_alloc_calls(start, alloc, calls);
            scan_expr_alloc_calls(end, alloc, calls);
        }
        ExprKind::BinaryRead { buf, offset, .. } => {
            scan_expr_alloc_calls(buf, alloc, calls);
            scan_expr_alloc_calls(offset, alloc, calls);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_alloc_calls(cond, alloc, calls);
            scan_expr_alloc_calls(then_expr, alloc, calls);
            scan_expr_alloc_calls(else_expr, alloc, calls);
        }
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField {
            slab: buf, index, ..
        }
        | ExprKind::SlabRowRev {
            slab: buf, index, ..
        } => {
            scan_expr_alloc_calls(buf, alloc, calls);
            scan_expr_alloc_calls(index, alloc, calls);
        }
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitBool(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::FnRef(_)
        | ExprKind::ResultVal => {}
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn scan_loop_body(
    stmts: &[Stmt],
    iv: LocalId,
    mutated_locals: &mut BTreeSet<LocalId>,
    declared_in_loop: &mut BTreeSet<LocalId>,
    pushed_bufs: &mut BTreeSet<BufRef>,
    read_bufs: &mut BTreeSet<BufRef>,
    written_bufs: &mut BTreeSet<BufRef>,
    iv_indexed_bufs: &mut BTreeMap<BufRef, u32>,
    non_iv_indexed: &mut bool,
) {
    for s in stmts {
        match s {
            Stmt::Let { local, init, .. } => {
                declared_in_loop.insert(*local);
                scan_loop_expr(
                    init,
                    iv,
                    pushed_bufs,
                    read_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::Assign { local, value, .. } => {
                mutated_locals.insert(*local);
                scan_loop_expr(
                    value,
                    iv,
                    pushed_bufs,
                    read_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                if let Some(bref) = expr_buf_ref(buf) {
                    written_bufs.insert(bref);
                    if let Some(off) = extract_iv_plus_const(index, iv) {
                        let entry = iv_indexed_bufs.entry(bref).or_insert(0);
                        if off > *entry {
                            *entry = off;
                        }
                    } else {
                        *non_iv_indexed = true;
                    }
                } else {
                    *non_iv_indexed = true;
                }
                scan_loop_expr(index, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_expr(value, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                if let Some(bref) = expr_buf_ref(buf) {
                    written_bufs.insert(bref);
                }
                *non_iv_indexed = true;
                scan_loop_expr(offset, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_expr(value, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_loop_expr(cond, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_body(
                    then_body,
                    iv,
                    mutated_locals,
                    declared_in_loop,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
                scan_loop_body(
                    else_body,
                    iv,
                    mutated_locals,
                    declared_in_loop,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::While { cond, body, .. } => {
                scan_loop_expr(cond, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_body(
                    body,
                    iv,
                    mutated_locals,
                    declared_in_loop,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::ForCounted(inner) => {
                scan_loop_expr(&inner.init, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_expr(&inner.limit, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                scan_loop_body(
                    &inner.body,
                    iv,
                    mutated_locals,
                    declared_in_loop,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_loop_body(
                        &a.body,
                        iv,
                        mutated_locals,
                        declared_in_loop,
                        pushed_bufs,
                        read_bufs,
                        written_bufs,
                        iv_indexed_bufs,
                        non_iv_indexed,
                    );
                }
                scan_loop_body(
                    default_body,
                    iv,
                    mutated_locals,
                    declared_in_loop,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_loop_expr(scrutinee, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                for (_, b) in arms {
                    scan_loop_body(
                        b,
                        iv,
                        mutated_locals,
                        declared_in_loop,
                        pushed_bufs,
                        read_bufs,
                        written_bufs,
                        iv_indexed_bufs,
                        non_iv_indexed,
                    );
                }
                scan_loop_body(
                    default_body,
                    iv,
                    mutated_locals,
                    declared_in_loop,
                    pushed_bufs,
                    read_bufs,
                    written_bufs,
                    iv_indexed_bufs,
                    non_iv_indexed,
                );
            }
            Stmt::Return { value: Some(e), .. }
            | Stmt::ExprStmt { expr: e, .. }
            | Stmt::Fail { code: e, .. } => {
                scan_loop_expr(e, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    scan_loop_expr(a, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
        }
    }
}

pub(crate) fn scan_loop_expr(
    e: &Expr,
    iv: LocalId,
    pushed_bufs: &mut BTreeSet<BufRef>,
    read_bufs: &mut BTreeSet<BufRef>,
    iv_indexed_bufs: &mut BTreeMap<BufRef, u32>,
    non_iv_indexed: &mut bool,
) {
    match &e.kind {
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField {
            slab: buf, index, ..
        }
        | ExprKind::SlabRowRev {
            slab: buf, index, ..
        } => {
            if let Some(bref) = expr_buf_ref(buf) {
                read_bufs.insert(bref);
                if let Some(off) = extract_iv_plus_const(index, iv) {
                    let entry = iv_indexed_bufs.entry(bref).or_insert(0);
                    if off > *entry {
                        *entry = off;
                    }
                } else {
                    *non_iv_indexed = true;
                }
            } else {
                *non_iv_indexed = true;
            }
            scan_loop_expr(index, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            if let Some(bref) = expr_buf_ref(arr) {
                pushed_bufs.insert(bref);
            }
            scan_loop_expr(value, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        ExprKind::ValueArrayPop { arr } | ExprKind::ValueArrayClear { arr } => {
            if let Some(bref) = expr_buf_ref(arr) {
                pushed_bufs.insert(bref);
            }
            scan_loop_expr(arr, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. } => {
            scan_loop_expr(left, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            scan_loop_expr(right, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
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
        | ExprKind::RangedCheck { expr: arg, .. } => {
            scan_loop_expr(arg, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed)
        }
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                if let Some(bref) = expr_buf_ref(a) {
                    read_bufs.insert(bref);
                    if matches!(a.ty, Ty::ValueArray(_)) {
                        pushed_bufs.insert(bref);
                    }
                }
                scan_loop_expr(a, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            }
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        }
        | ExprKind::Clamp {
            val: base,
            lo: start,
            hi: end,
            ..
        } => {
            if let Some(bref) = expr_buf_ref(base) {
                read_bufs.insert(bref);
            }
            scan_loop_expr(base, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            scan_loop_expr(start, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            scan_loop_expr(end, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        ExprKind::BinaryRead { buf, offset, .. } => {
            if let Some(bref) = expr_buf_ref(buf) {
                read_bufs.insert(bref);
            }
            *non_iv_indexed = true;
            scan_loop_expr(offset, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_loop_expr(cond, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            scan_loop_expr(then_expr, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
            scan_loop_expr(else_expr, iv, pushed_bufs, read_bufs, iv_indexed_bufs, non_iv_indexed);
        }
        _ => {}
    }
}

pub(crate) fn mark_unchecked_in_stmts(stmts: &mut [Stmt], iv: LocalId, hoisted: &BTreeSet<BufRef>) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => mark_unchecked_in_expr(init, iv, hoisted),
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if let Some(bref) = expr_buf_ref(buf)
                    && hoisted.contains(&bref) && extract_iv_plus_const(index, iv).is_some() {
                        *unchecked = true;
                    }
                mark_unchecked_in_expr(index, iv, hoisted);
                mark_unchecked_in_expr(value, iv, hoisted);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                mark_unchecked_in_expr(buf, iv, hoisted);
                mark_unchecked_in_expr(offset, iv, hoisted);
                mark_unchecked_in_expr(value, iv, hoisted);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                mark_unchecked_in_expr(cond, iv, hoisted);
                mark_unchecked_in_stmts(then_body, iv, hoisted);
                mark_unchecked_in_stmts(else_body, iv, hoisted);
            }
            Stmt::While { cond, body, .. } => {
                mark_unchecked_in_expr(cond, iv, hoisted);
                mark_unchecked_in_stmts(body, iv, hoisted);
            }
            Stmt::ForCounted(inner) => {
                mark_unchecked_in_expr(&mut inner.init, iv, hoisted);
                mark_unchecked_in_expr(&mut inner.limit, iv, hoisted);
                // Do not shadow iv inside nested loop if same LocalId (unique by construction).
                mark_unchecked_in_stmts(&mut inner.body, iv, hoisted);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    mark_unchecked_in_stmts(&mut a.body, iv, hoisted);
                }
                mark_unchecked_in_stmts(default_body, iv, hoisted);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                mark_unchecked_in_expr(scrutinee, iv, hoisted);
                for (_, b) in arms {
                    mark_unchecked_in_stmts(b, iv, hoisted);
                }
                mark_unchecked_in_stmts(default_body, iv, hoisted);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                mark_unchecked_in_expr(v, iv, hoisted)
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    mark_unchecked_in_expr(a, iv, hoisted);
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
        }
    }
}

pub(crate) fn mark_unchecked_in_expr(e: &mut Expr, iv: LocalId, hoisted: &BTreeSet<BufRef>) {
    match &mut e.kind {
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        }
        | ExprKind::SlabAtField {
            slab: buf,
            index,
            unchecked,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: buf,
            index,
            unchecked,
        } => {
            if let Some(bref) = expr_buf_ref(buf)
                && hoisted.contains(&bref) && extract_iv_plus_const(index, iv).is_some() {
                    *unchecked = true;
                }
            mark_unchecked_in_expr(index, iv, hoisted);
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. } => {
            mark_unchecked_in_expr(left, iv, hoisted);
            mark_unchecked_in_expr(right, iv, hoisted);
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
        | ExprKind::RangedCheck { expr: arg, .. } => mark_unchecked_in_expr(arg, iv, hoisted),
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                mark_unchecked_in_expr(a, iv, hoisted);
            }
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        }
        | ExprKind::Clamp {
            val: base,
            lo: start,
            hi: end,
            ..
        } => {
            mark_unchecked_in_expr(base, iv, hoisted);
            mark_unchecked_in_expr(start, iv, hoisted);
            mark_unchecked_in_expr(end, iv, hoisted);
        }
        ExprKind::BinaryRead { buf, offset, .. } => {
            mark_unchecked_in_expr(buf, iv, hoisted);
            mark_unchecked_in_expr(offset, iv, hoisted);
        }
        ExprKind::ValueArrayPush { arr, value } => {
            mark_unchecked_in_expr(arr, iv, hoisted);
            mark_unchecked_in_expr(value, iv, hoisted);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            mark_unchecked_in_expr(cond, iv, hoisted);
            mark_unchecked_in_expr(then_expr, iv, hoisted);
            mark_unchecked_in_expr(else_expr, iv, hoisted);
        }
        _ => {}
    }
}

pub(crate) fn has_any_checked_indexing_stmts(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                if has_any_checked_indexing_expr(init) {
                    return true;
                }
            }
            Stmt::IndexAssign {
                buf,
                index,
                value,
                unchecked,
                ..
            } => {
                if !*unchecked
                    || has_any_checked_indexing_expr(buf)
                    || has_any_checked_indexing_expr(index)
                    || has_any_checked_indexing_expr(value)
                {
                    return true;
                }
            }
            Stmt::BinaryWrite {
                buf,
                offset,
                value,
                unchecked,
                ..
            } => {
                if !*unchecked
                    || has_any_checked_indexing_expr(buf)
                    || has_any_checked_indexing_expr(offset)
                    || has_any_checked_indexing_expr(value)
                {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if has_any_checked_indexing_expr(cond)
                    || has_any_checked_indexing_stmts(then_body)
                    || has_any_checked_indexing_stmts(else_body)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if has_any_checked_indexing_expr(cond) || has_any_checked_indexing_stmts(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if has_any_checked_indexing_expr(&cf.init)
                    || has_any_checked_indexing_expr(&cf.limit)
                    || has_any_checked_indexing_stmts(&cf.body)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| has_any_checked_indexing_stmts(&a.body))
                    || has_any_checked_indexing_stmts(default_body)
                {
                    return true;
                }
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                if has_any_checked_indexing_expr(scrutinee)
                    || arms.iter().any(|(_, b)| has_any_checked_indexing_stmts(b))
                    || has_any_checked_indexing_stmts(default_body)
                {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                if has_any_checked_indexing_expr(v) {
                    return true;
                }
            }
            Stmt::Print { args, .. } => {
                if args.iter().any(has_any_checked_indexing_expr) {
                    return true;
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
        }
    }
    false
}

pub(crate) fn has_any_checked_indexing_expr(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::IndexGet {
            buf,
            index,
            unchecked,
        }
        | ExprKind::SlabAtField {
            slab: buf,
            index,
            unchecked,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: buf,
            index,
            unchecked,
        } => {
            !*unchecked
                || has_any_checked_indexing_expr(buf)
                || has_any_checked_indexing_expr(index)
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. } => {
            has_any_checked_indexing_expr(left) || has_any_checked_indexing_expr(right)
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
        | ExprKind::RangedCheck { expr: arg, .. } => has_any_checked_indexing_expr(arg),
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            args.iter().any(has_any_checked_indexing_expr)
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        }
        | ExprKind::Clamp {
            val: base,
            lo: start,
            hi: end,
            ..
        } => {
            has_any_checked_indexing_expr(base)
                || has_any_checked_indexing_expr(start)
                || has_any_checked_indexing_expr(end)
        }
        ExprKind::BinaryRead {
            buf,
            offset,
            unchecked,
            ..
        } => {
            !*unchecked
                || has_any_checked_indexing_expr(buf)
                || has_any_checked_indexing_expr(offset)
        }
        ExprKind::ValueArrayPush { arr, value } => {
            has_any_checked_indexing_expr(arr) || has_any_checked_indexing_expr(value)
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            has_any_checked_indexing_expr(cond)
                || has_any_checked_indexing_expr(then_expr)
                || has_any_checked_indexing_expr(else_expr)
        }
        _ => false,
    }
}

pub(crate) fn scan_stmts_written_params(
    stmts: &[Stmt],
    params: &[LocalId],
    written: &mut [bool],
    forwards: &mut Vec<(usize, FnId, usize)>,
) {
    for s in stmts {
        match s {
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                if let ExprKind::Local(l) = buf.kind
                    && let Some(idx) = params.iter().position(|&p| p == l)
                {
                    written[idx] = true;
                }
                scan_expr_written_params(buf, params, forwards);
                scan_expr_written_params(index, params, forwards);
                scan_expr_written_params(value, params, forwards);
            }
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
                if let ExprKind::Local(l) = buf.kind
                    && let Some(idx) = params.iter().position(|&p| p == l)
                {
                    written[idx] = true;
                }
                scan_expr_written_params(buf, params, forwards);
                scan_expr_written_params(offset, params, forwards);
                scan_expr_written_params(value, params, forwards);
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                scan_expr_written_params(init, params, forwards);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                scan_expr_written_params(cond, params, forwards);
                scan_stmts_written_params(then_body, params, written, forwards);
                scan_stmts_written_params(else_body, params, written, forwards);
            }
            Stmt::While { cond, body, .. } => {
                scan_expr_written_params(cond, params, forwards);
                scan_stmts_written_params(body, params, written, forwards);
            }
            Stmt::ForCounted(cf) => {
                scan_expr_written_params(&cf.init, params, forwards);
                scan_expr_written_params(&cf.limit, params, forwards);
                scan_stmts_written_params(&cf.body, params, written, forwards);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    scan_stmts_written_params(&a.body, params, written, forwards);
                }
                scan_stmts_written_params(default_body, params, written, forwards);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                scan_expr_written_params(scrutinee, params, forwards);
                for (_, b) in arms {
                    scan_stmts_written_params(b, params, written, forwards);
                }
                scan_stmts_written_params(default_body, params, written, forwards);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                scan_expr_written_params(v, params, forwards);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    scan_expr_written_params(a, params, forwards);
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Contract { .. } => {}
        }
    }
}

/// True if `target` is accessed inside `stmts` via any non-hoisted path (`BinaryRead`/`BinaryWrite`,
/// `Subarray`/`StrSlice`/`StrOp`/`OpenSlab`, or passed directly to a callee) so C11 `restrict`
/// must NOT be emitted on `target` (preventing C11 §6.7.3.1p4 mixed-access UB).
pub(crate) fn loop_body_has_non_hoisted_buf_use(stmts: &[Stmt], target: BufRef) -> bool {
    fn is_ref(e: &Expr, target: BufRef) -> bool {
        match (&e.kind, target) {
            (ExprKind::Local(l), BufRef::Local(tl)) => *l == tl,
            (ExprKind::Global(g), BufRef::Global(tg)) => *g == tg,
            _ => false,
        }
    }
    fn expr_uses(e: &Expr, target: BufRef) -> bool {
        match &e.kind {
            ExprKind::BinaryRead { buf, offset, .. } => is_ref(buf, target) || expr_uses(buf, target) || expr_uses(offset, target),
            ExprKind::Subarray { base, start, end, .. } | ExprKind::StrSlice { base, start, end } => {
                is_ref(base, target) || expr_uses(base, target) || expr_uses(start, target) || expr_uses(end, target)
            }
            ExprKind::OpenSlab { bytes, .. } => is_ref(bytes, target) || expr_uses(bytes, target),
            ExprKind::Call { args, .. } | ExprKind::CallParam { args, .. } | ExprKind::StrOp { args, .. } => {
                args.iter().any(|a| is_ref(a, target) || expr_uses(a, target))
            }
            ExprKind::IndexGet {
                buf,
                index,
                unchecked,
            } => (!*unchecked && is_ref(buf, target)) || expr_uses(buf, target) || expr_uses(index, target),
            ExprKind::Bin { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::SlabAtField { slab: left, index: right, .. }
            | ExprKind::SlabRowRev { slab: left, index: right, .. }
            | ExprKind::ValueArrayPush { arr: left, value: right } => {
                expr_uses(left, target) || expr_uses(right, target)
            }
            ExprKind::Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::FieldGet { base: arg, .. }
            | ExprKind::UnionTag { base: arg, .. }
            | ExprKind::UnionFieldGet { base: arg, .. }
            | ExprKind::LengthGet { buf: arg }
            | ExprKind::NewTypedArray { len: arg, .. }
            | ExprKind::NewValueArray { initial_cap: arg, .. }
            | ExprKind::ValueArrayPop { arr: arg }
            | ExprKind::ValueArrayClear { arr: arg }
            | ExprKind::RangedCheck { expr: arg, .. }
            | ExprKind::Old(arg) => expr_uses(arg, target),
            ExprKind::Ternary { cond, then_expr, else_expr } => {
                expr_uses(cond, target)
                    || is_ref(then_expr, target)
                    || expr_uses(then_expr, target)
                    || is_ref(else_expr, target)
                    || expr_uses(else_expr, target)
            }
            ExprKind::Clamp { val: cond, lo: then_expr, hi: else_expr, .. } => {
                expr_uses(cond, target) || expr_uses(then_expr, target) || expr_uses(else_expr, target)
            }
            ExprKind::Math { args, .. }
            | ExprKind::StructLit { fields: args, .. }
            | ExprKind::UnionLit { fields: args, .. } => args.iter().any(|a| expr_uses(a, target)),
            ExprKind::Quantifier { lo, hi, body, .. } => {
                expr_uses(lo, target) || expr_uses(hi, target) || expr_uses(body, target)
            }
            ExprKind::LitBool(_)
            | ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitI53(_)
            | ExprKind::LitF64(_)
            | ExprKind::Local(_)
            | ExprKind::Global(_)
            | ExprKind::BytesLit(_)
            | ExprKind::ConstTable(_)
            | ExprKind::FnRef(_)
            | ExprKind::ResultVal => false,
        }
    }
    for s in stmts {
        let hit = match s {
            Stmt::BinaryWrite { buf, offset, value, .. } => {
                is_ref(buf, target) || expr_uses(buf, target) || expr_uses(offset, target) || expr_uses(value, target)
            }
            Stmt::IndexAssign { buf, index, value, unchecked, .. } => {
                (!*unchecked && is_ref(buf, target))
                    || expr_uses(buf, target)
                    || expr_uses(index, target)
                    || expr_uses(value, target)
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. }
            | Stmt::Fail { code: init, .. }
            | Stmt::Contract { cond: init, .. } => is_ref(init, target) || expr_uses(init, target),
            Stmt::Return { value: Some(v), .. } => is_ref(v, target) || expr_uses(v, target),
            Stmt::Print { args, .. } => args.iter().any(|a| is_ref(a, target) || expr_uses(a, target)),
            Stmt::If { cond, then_body, else_body, .. } => {
                expr_uses(cond, target)
                    || loop_body_has_non_hoisted_buf_use(then_body, target)
                    || loop_body_has_non_hoisted_buf_use(else_body, target)
            }
            Stmt::While { cond, body, .. } => {
                expr_uses(cond, target) || loop_body_has_non_hoisted_buf_use(body, target)
            }
            Stmt::ForCounted(cf) => {
                cf.cert.hoisted_bufs.contains(&target)
                    || expr_uses(&cf.init, target)
                    || expr_uses(&cf.limit, target)
                    || loop_body_has_non_hoisted_buf_use(&cf.body, target)
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                arms.iter().any(|a| loop_body_has_non_hoisted_buf_use(&a.body, target))
                    || loop_body_has_non_hoisted_buf_use(default_body, target)
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                expr_uses(scrutinee, target)
                    || arms.iter().any(|(_, b)| loop_body_has_non_hoisted_buf_use(b, target))
                    || loop_body_has_non_hoisted_buf_use(default_body, target)
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => false,
        };
        if hit {
            return true;
        }
    }
    false
}

pub(crate) fn scan_expr_written_params(
    e: &Expr,
    params: &[LocalId],
    forwards: &mut Vec<(usize, FnId, usize)>,
) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            for (arg_idx, a) in args.iter().enumerate() {
                if let ExprKind::Local(l) = a.kind
                    && let Some(p_idx) = params.iter().position(|&p| p == l)
                {
                    forwards.push((p_idx, *callee, arg_idx));
                }
                scan_expr_written_params(a, params, forwards);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. } => {
            scan_expr_written_params(left, params, forwards);
            scan_expr_written_params(right, params, forwards);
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
        | ExprKind::RangedCheck { expr: arg, .. } => {
            scan_expr_written_params(arg, params, forwards)
        }
        ExprKind::IndexGet { buf, index, .. }
        | ExprKind::SlabAtField {
            slab: buf, index, ..
        }
        | ExprKind::SlabRowRev {
            slab: buf, index, ..
        } => {
            scan_expr_written_params(buf, params, forwards);
            scan_expr_written_params(index, params, forwards);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                scan_expr_written_params(a, params, forwards);
            }
        }
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        }
        | ExprKind::Clamp {
            val: base,
            lo: start,
            hi: end,
            ..
        } => {
            scan_expr_written_params(base, params, forwards);
            scan_expr_written_params(start, params, forwards);
            scan_expr_written_params(end, params, forwards);
        }
        ExprKind::BinaryRead { buf, offset, .. } => {
            scan_expr_written_params(buf, params, forwards);
            scan_expr_written_params(offset, params, forwards);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            scan_expr_written_params(cond, params, forwards);
            scan_expr_written_params(then_expr, params, forwards);
            scan_expr_written_params(else_expr, params, forwards);
        }
        _ => {}
    }
}

/// Enforce write-only `Out<T>` parameter semantics (`IBX1044`): reading from `Out<T>` buffer
/// elements or forwarding to any non-`Out<T>` callee parameter is rejected statically.
pub(crate) fn check_out_param_reads(
    module: &Module,
    func: &Function,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
) {
    let mut out_params: BTreeSet<LocalId> = BTreeSet::new();
    for &pid in &func.params {
        let decl = &func.locals[pid.0 as usize];
        if decl.ty.is_buffer() && decl.param_mode == crate::types::ParamMode::Out {
            out_params.insert(pid);
        }
    }
    if out_params.is_empty() {
        return;
    }
    check_out_stmts(module, &func.body, &out_params, roots, diags, func);
}

fn expr_out_param_root(
    e: &Expr,
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
) -> Option<LocalId> {
    match &e.kind {
        ExprKind::Local(l) => {
            if out_params.contains(l) {
                return Some(*l);
            }
            if let Some(rs) = roots.get(l) {
                for r in &rs.roots {
                    if let BufRoot::Param(p) = r
                        && out_params.contains(p)
                    {
                        return Some(*p);
                    }
                }
            }
            None
        }
        ExprKind::Subarray { base, .. } | ExprKind::StrSlice { base, .. } => {
            expr_out_param_root(base, out_params, roots)
        }
        ExprKind::Ternary {
            then_expr,
            else_expr,
            ..
        } => expr_out_param_root(then_expr, out_params, roots)
            .or_else(|| expr_out_param_root(else_expr, out_params, roots)),
        _ => None,
    }
}

fn emit_out_read_error(diags: &mut DiagBag, func: &Function, p: LocalId, span: u32, detail: &str) {
    let pname = &func.locals[p.0 as usize].name;
    diags.error(
        "IBX1044",
        span,
        format!("Cannot {detail} write-only `Out<T>` parameter `{pname}`"),
        "`Out<T>` parameters are strictly write-only and may contain uninitialized caller memory.",
        format!("Write only to `{pname}` (or pass it to an `Out<T>` callee parameter), or declare `{pname}: InOut<...>` if contents are read."),
    );
}

fn check_out_expr(
    module: &Module,
    e: &Expr,
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
    func: &Function,
) {
    match &e.kind {
        ExprKind::IndexGet { buf, index, .. } | ExprKind::BinaryRead { buf, offset: index, .. } => {
            if let Some(p) = expr_out_param_root(buf, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "read from");
            }
            check_out_expr(module, buf, out_params, roots, diags, func);
            check_out_expr(module, index, out_params, roots, diags, func);
        }
        ExprKind::OpenSlab { bytes: arg, .. } => {
            if let Some(p) = expr_out_param_root(arg, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "read slab from");
            }
            check_out_expr(module, arg, out_params, roots, diags, func);
        }
        ExprKind::StrSlice { base, start, end } => {
            if let Some(p) = expr_out_param_root(base, out_params, roots) {
                emit_out_read_error(diags, func, p, e.span, "slice-read from");
            }
            check_out_expr(module, base, out_params, roots, diags, func);
            check_out_expr(module, start, out_params, roots, diags, func);
            check_out_expr(module, end, out_params, roots, diags, func);
        }
        ExprKind::StrOp { args, .. } => {
            for a in args {
                if let Some(p) = expr_out_param_root(a, out_params, roots) {
                    emit_out_read_error(diags, func, p, a.span, "read bytes from");
                }
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        ExprKind::Call { callee, args } => {
            let cf = &module.functions[callee.0 as usize];
            for (idx, a) in args.iter().enumerate() {
                if let Some(p) = expr_out_param_root(a, out_params, roots) {
                    let callee_is_out = cf
                        .params
                        .get(idx)
                        .is_some_and(|&pid| cf.locals[pid.0 as usize].param_mode == crate::types::ParamMode::Out);
                    if !callee_is_out {
                        emit_out_read_error(
                            diags,
                            func,
                            p,
                            a.span,
                            &format!("pass to non-`Out<T>` parameter of `{}` from", cf.name),
                        );
                    }
                }
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            check_out_expr(module, left, out_params, roots, diags, func);
            check_out_expr(module, right, out_params, roots, diags, func);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray { initial_cap: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::RangedCheck { expr: arg, .. } => {
            check_out_expr(module, arg, out_params, roots, diags, func);
        }
        ExprKind::Subarray { base, start, end, .. }
        | ExprKind::Clamp { val: base, lo: start, hi: end, .. } => {
            check_out_expr(module, base, out_params, roots, diags, func);
            check_out_expr(module, start, out_params, roots, diags, func);
            check_out_expr(module, end, out_params, roots, diags, func);
        }
        ExprKind::Ternary { cond, then_expr, else_expr } => {
            check_out_expr(module, cond, out_params, roots, diags, func);
            check_out_expr(module, then_expr, out_params, roots, diags, func);
            check_out_expr(module, else_expr, out_params, roots, diags, func);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. } => {
            for a in args {
                check_out_expr(module, a, out_params, roots, diags, func);
            }
        }
        _ => {}
    }
}

fn check_out_stmts(
    module: &Module,
    stmts: &[Stmt],
    out_params: &BTreeSet<LocalId>,
    roots: &BTreeMap<LocalId, RootSet>,
    diags: &mut DiagBag,
    func: &Function,
) {
    for s in stmts {
        match s {
            Stmt::Contract { cond, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
            }
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                check_out_expr(module, init, out_params, roots, diags, func);
            }
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. } => {
                if !matches!(buf.kind, ExprKind::Local(_)) {
                    check_out_expr(module, buf, out_params, roots, diags, func);
                }
                check_out_expr(module, index, out_params, roots, diags, func);
                check_out_expr(module, value, out_params, roots, diags, func);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
                check_out_stmts(module, then_body, out_params, roots, diags, func);
                check_out_stmts(module, else_body, out_params, roots, diags, func);
            }
            Stmt::While { cond, body, .. } => {
                check_out_expr(module, cond, out_params, roots, diags, func);
                check_out_stmts(module, body, out_params, roots, diags, func);
            }
            Stmt::ForCounted(cf) => {
                check_out_expr(module, &cf.init, out_params, roots, diags, func);
                check_out_expr(module, &cf.limit, out_params, roots, diags, func);
                check_out_stmts(module, &cf.body, out_params, roots, diags, func);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    check_out_stmts(module, &a.body, out_params, roots, diags, func);
                }
                check_out_stmts(module, default_body, out_params, roots, diags, func);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                check_out_expr(module, scrutinee, out_params, roots, diags, func);
                for (_, b) in arms {
                    check_out_stmts(module, b, out_params, roots, diags, func);
                }
                check_out_stmts(module, default_body, out_params, roots, diags, func);
            }
            Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => {
                check_out_expr(module, v, out_params, roots, diags, func);
            }
            Stmt::Print { args, .. } => {
                for a in args {
                    check_out_expr(module, a, out_params, roots, diags, func);
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}
