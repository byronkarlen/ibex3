//! Alias write/call scanning and spec-call collectors factored from `certify_alias.rs`.

use std::collections::{BTreeMap, BTreeSet};

use crate::certify_alias::{
    BufRoot, CallSiteArgs, FnRetSummary, RootSet, SubviewState, WrittenTarget, expr_buf_roots,
};
use crate::ir::*;
use crate::types::FnId;

pub(crate) struct AliasScanCtx<'a> {
    pub(crate) func: &'a Function,
    pub(crate) global_roots: &'a [RootSet],
    pub(crate) ret_summaries: &'a [FnRetSummary],
    pub(crate) roots: &'a BTreeMap<LocalId, RootSet>,
    pub(crate) mutated: &'a BTreeSet<LocalId>,
    pub(crate) subview_defs: &'a BTreeSet<LocalId>,
    pub(crate) written_params: &'a mut [bool],
    pub(crate) param_forwards: &'a mut Vec<(usize, FnId, usize)>,
    pub(crate) call_sites: &'a mut Vec<CallSiteArgs>,
    pub(crate) alias_write_spans: &'a mut Vec<(u32, &'static str)>,
    pub(crate) wrote_global_or_unknown: &'a mut bool,
    pub(crate) written_mglobals: &'a mut BTreeSet<GlobalId>,
    pub(crate) written_targets: &'a mut Vec<WrittenTarget>,
}

impl<'a> AliasScanCtx<'a> {
    pub(crate) fn scan_stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::IndexAssign { buf, index, value, span, .. } => {
                    self.check_write(buf, *span);
                    self.scan_expr(buf);
                    self.scan_expr(index);
                    self.scan_expr(value);
                }
                Stmt::BinaryWrite { buf, offset, value, span, .. }
                | Stmt::SimdStore { buf, index: offset, value, span, .. }
                | Stmt::Sha256CompressBlock { state: buf, src: value, offset, span, .. } => {
                    self.check_write(buf, *span);
                    self.scan_expr(buf);
                    self.scan_expr(offset);
                    self.scan_expr(value);
                }
                Stmt::Let { init, .. }
                | Stmt::Assign { value: init, .. }
                | Stmt::ExprStmt { expr: init, .. } => self.scan_expr(init),
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.scan_expr(cond);
                    self.scan_stmts(then_body);
                    self.scan_stmts(else_body);
                }
                Stmt::While { cond, body, .. } => {
                    self.scan_expr(cond);
                    self.scan_stmts(body);
                }
                Stmt::ForCounted(cf) => {
                    self.scan_expr(&cf.init);
                    self.scan_expr(&cf.limit);
                    self.scan_stmts(&cf.body);
                }
                Stmt::SwitchUnion { arms, default_body, .. } => {
                    for a in arms {
                        self.scan_stmts(&a.body);
                    }
                    self.scan_stmts(default_body);
                }
                Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                    self.scan_expr(scrutinee);
                    for (_, b) in arms {
                        self.scan_stmts(b);
                    }
                    self.scan_stmts(default_body);
                }
                Stmt::Return { value: Some(v), .. } | Stmt::Fail { code: v, .. } => self.scan_expr(v),
                Stmt::Print { args, .. } => {
                    for a in args {
                        self.scan_expr(a);
                    }
                }
                Stmt::Return { value: None, .. }
                | Stmt::Break { .. }
                | Stmt::Continue { .. }
                | Stmt::Contract { .. } => {}
            }
        }
    }

    fn check_write(&mut self, buf: &Expr, span: u32) {
        let rs = expr_buf_roots(buf, self.func, self.global_roots, self.roots, self.mutated, self.ret_summaries);
        if rs.readonly {
            self.alias_write_spans.push((span, "IBX1040"));
        }
        let direct_local = match buf.kind {
            ExprKind::Local(l) => Some(l),
            _ => None,
        };
        let direct_ref = match buf.kind {
            ExprKind::Local(l) => Some(BufRef::Local(l)),
            ExprKind::Global(g) => Some(BufRef::Global(g)),
            _ => None,
        };
        let mut aliased = rs.unknown || rs.roots.len() > 1;
        if rs.unknown {
            *self.wrote_global_or_unknown = true;
        }
        let is_single_subview = matches!(rs.subview, SubviewState::Known(..))
            && !rs.unknown
            && rs.roots.len() == 1
            && direct_local.is_some_and(|l| self.subview_defs.contains(&l));
        for &root in &rs.roots {
            match root {
                BufRoot::Param(p) => {
                    if let Some(p_idx) = self.func.params.iter().position(|&x| x == p) {
                        self.written_params[p_idx] = true;
                    }
                    if direct_local != Some(p) && !is_single_subview {
                        aliased = true;
                    }
                }
                BufRoot::Fresh(orig) => {
                    if direct_local != Some(orig) && !is_single_subview {
                        aliased = true;
                    }
                }
                BufRoot::ArenaSlice { parent, slice_lid, .. } => {
                    if let crate::certify_alias::ArenaParent::Param(p) = parent
                        && let Some(p_idx) = self.func.params.iter().position(|&x| x == p)
                    {
                        self.written_params[p_idx] = true;
                    }
                    if direct_local != Some(slice_lid) && !is_single_subview {
                        aliased = true;
                    }
                }
                BufRoot::ConstGlobal(_) | BufRoot::ConstTable => {
                    if !rs.readonly {
                        self.alias_write_spans.push((span, "IBX1040"));
                    }
                }
                BufRoot::MutGlobal(g) => {
                    *self.wrote_global_or_unknown = true;
                    self.written_mglobals.insert(g);
                    if !matches!(buf.kind, ExprKind::Global(bg) if bg == g) {
                        aliased = true;
                    }
                }
            }
        }
        if aliased && !rs.readonly {
            self.alias_write_spans.push((span, "IBX2010"));
        }
        self.written_targets.push((direct_ref, buf.ty, rs, span));
    }

    fn scan_expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Call { callee, args } => {
                let mut site_args = Vec::with_capacity(args.len());
                for (arg_idx, a) in args.iter().enumerate() {
                    let rs = expr_buf_roots(a, self.func, self.global_roots, self.roots, self.mutated, self.ret_summaries);
                    for &r in &rs.roots {
                        if let BufRoot::Param(p) | BufRoot::ArenaSlice { parent: crate::certify_alias::ArenaParent::Param(p), .. } = r
                            && let Some(p_idx) = self.func.params.iter().position(|&x| x == p)
                        {
                            self.param_forwards.push((p_idx, *callee, arg_idx));
                        }
                    }
                    site_args.push((rs, a.span));
                    self.scan_expr(a);
                }
                self.call_sites.push(CallSiteArgs {
                    callee: *callee,
                    span: e.span,
                    args: site_args,
                });
            }
            ExprKind::ValueArrayPush { arr, value } => {
                self.check_write(arr, e.span);
                self.scan_expr(arr);
                self.scan_expr(value);
            }
            ExprKind::BufFormatWrite {
                buf, offset, value, ..
            }
            | ExprKind::FixedArrayWith {
                base: buf,
                index: offset,
                value,
                ..
            } => {
                self.check_write(buf, e.span);
                self.scan_expr(buf);
                self.scan_expr(offset);
                self.scan_expr(value);
            }
            ExprKind::ParseF64 {
                buf, start, end, ..
            } => {
                self.scan_expr(buf);
                self.scan_expr(start);
                self.scan_expr(end);
            }
            ExprKind::ValueArrayPop { arr } | ExprKind::ValueArrayClear { arr } => {
                self.check_write(arr, e.span);
                self.scan_expr(arr);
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
                self.scan_expr(left);
                self.scan_expr(right);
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
            | ExprKind::FixedArrayRepeat { fill: arg, .. }
            | ExprKind::FixedArrayInit { body: arg, .. }
            | ExprKind::Old(arg)
            | ExprKind::RangedCheck { expr: arg, .. } => self.scan_expr(arg),
            ExprKind::Math { args, .. }
            | ExprKind::FloatBits { args, .. }
            | ExprKind::StrOp { args, .. }
            | ExprKind::StructLit { fields: args, .. }
            | ExprKind::UnionLit { fields: args, .. }
            | ExprKind::FixedArrayLit { elems: args, .. }
            | ExprKind::SimdOp { args, .. }
            | ExprKind::CallParam { args, .. }
            | ExprKind::Closure { captures: args, .. } => {
                for a in args {
                    self.scan_expr(a);
                }
            }
            ExprKind::StrSlice { base, start, end, .. }
            | ExprKind::Subarray { base, start, end, .. }
            | ExprKind::Clamp { val: base, lo: start, hi: end, .. }
            | ExprKind::Quantifier { lo: base, hi: start, body: end, .. } => {
                self.scan_expr(base);
                self.scan_expr(start);
                self.scan_expr(end);
            }
            ExprKind::Ternary { cond, then_expr, else_expr } => {
                self.scan_expr(cond);
                self.scan_expr(then_expr);
                self.scan_expr(else_expr);
            }
            ExprKind::LitF64(_)
            | ExprKind::LitI32(_)
            | ExprKind::LitU32(_)
            | ExprKind::LitI53(_)
            | ExprKind::LitI64(_)
            | ExprKind::LitU64(_)
            | ExprKind::LitBool(_)
            | ExprKind::Local(_)
            | ExprKind::Global(_)
            | ExprKind::BytesLit(_)
            | ExprKind::ConstTable(_)
            | ExprKind::ComptimeTable { .. }
            | ExprKind::FnRef(_)
            | ExprKind::ResultVal => {}
        }
    }
}

pub(crate) fn collect_spec_calls_stmts(stmts: &[Stmt], out: &mut Vec<(FnId, u32)>) {
    for s in stmts {
        match s {
            Stmt::Contract { cond, .. } => collect_spec_calls_expr(cond, out),
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_spec_calls_stmts(then_body, out);
                collect_spec_calls_stmts(else_body, out);
            }
            Stmt::While { body, .. } => collect_spec_calls_stmts(body, out),
            Stmt::ForCounted(cf) => collect_spec_calls_stmts(&cf.body, out),
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    collect_spec_calls_stmts(&a.body, out);
                }
                collect_spec_calls_stmts(default_body, out);
            }
            Stmt::SwitchInt {
                arms, default_body, ..
            } => {
                for (_, b) in arms {
                    collect_spec_calls_stmts(b, out);
                }
                collect_spec_calls_stmts(default_body, out);
            }
            _ => {}
        }
    }
}

fn collect_spec_calls_expr(e: &Expr, out: &mut Vec<(FnId, u32)>) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            out.push((*callee, e.span));
            for a in args {
                collect_spec_calls_expr(a, out);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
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
        } => {
            collect_spec_calls_expr(left, out);
            collect_spec_calls_expr(right, out);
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
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. }
        | ExprKind::FixedArrayInit { body: arg, .. }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg } => collect_spec_calls_expr(arg, out),
        ExprKind::Clamp { val, lo, hi, .. }
        | ExprKind::BufFormatWrite { buf: val, offset: lo, value: hi, .. }
        | ExprKind::ParseF64 { buf: val, start: lo, end: hi, .. }
        | ExprKind::FixedArrayWith { base: val, index: lo, value: hi, .. } => {
            collect_spec_calls_expr(val, out);
            collect_spec_calls_expr(lo, out);
            collect_spec_calls_expr(hi, out);
        }
        ExprKind::Quantifier { lo, hi, body, .. } => {
            collect_spec_calls_expr(lo, out);
            collect_spec_calls_expr(hi, out);
            collect_spec_calls_expr(body, out);
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_spec_calls_expr(cond, out);
            collect_spec_calls_expr(then_expr, out);
            collect_spec_calls_expr(else_expr, out);
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            collect_spec_calls_expr(base, out);
            collect_spec_calls_expr(start, out);
            collect_spec_calls_expr(end, out);
        }
        ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::SimdOp { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Closure { captures: args, .. } => {
            for a in args {
                collect_spec_calls_expr(a, out);
            }
        }
        ExprKind::LitF64(_)
        | ExprKind::LitI32(_)
        | ExprKind::LitU32(_)
        | ExprKind::LitI53(_)
        | ExprKind::LitI64(_)
        | ExprKind::LitU64(_)
        | ExprKind::LitBool(_)
        | ExprKind::Local(_)
        | ExprKind::Global(_)
        | ExprKind::BytesLit(_)
        | ExprKind::ConstTable(_)
        | ExprKind::ComptimeTable { .. }
        | ExprKind::FnRef(_)
        | ExprKind::ResultVal => {}
    }
}
