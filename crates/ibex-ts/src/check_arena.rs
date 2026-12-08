//! Typed Zero-TBAA `BumpArena` frontend checking and lowering (`LLP 0020.021 §3`).
//!
//! `openU8Arena`, `openI32Arena`, `openU32Arena`, `openF64Arena`, and `arenaAlloc`
//! carve strictly disjoint, zero-filled `InOut` typed slices from a single caller-owned
//! typed array buffer with zero C11 TBAA punning, zero runtime alignment traps, and
//! pre+post parent exclusivity (`IBX1162`, `IBX1163`).
//!
//! @ref LLP 0020.021#3-pillar-2--typed-zero-tbaa-bumparena-panel-settled-redesign

use oxc_ast::ast::*;
use oxc_span::GetSpan;

use crate::check::{Checker, FnCtx};
use crate::ir::*;
use crate::types::*;

/// Compile-time local binding for a typed `BumpArena` handle (`open{U8,I32,U32,F64}Arena`).
#[derive(Clone, Debug)]
pub(crate) struct ArenaBinding {
    pub buf_lid: LocalId,
    pub kind: TaKind,
    /// Current SSA cursor local (`None` == literal `0`).
    pub ssa_cursor: Option<LocalId>,
    pub next_site: u32,
    /// Set to `true` after an `if`/`else` branch allocated from this outer arena;
    /// forbids subsequent allocations after the branch so C11/Wasm and Stock Node stay bit-identical.
    pub branch_tainted: bool,
}

impl FnCtx {
    pub(crate) fn lookup_arena(&self, sym: SymId) -> Option<&ArenaBinding> {
        for depth in (0..self.arenas.len()).rev() {
            if let Some(a) = self.arenas[depth].get(&sym) {
                return Some(a);
            }
            if self.scopes.get(depth).is_some_and(|s| s.contains_key(&sym))
                || self
                    .bundle_locals
                    .get(depth)
                    .is_some_and(|s| s.contains_key(&sym))
                || self
                    .struct_views
                    .get(depth)
                    .is_some_and(|s| s.contains_key(&sym))
            {
                return None;
            }
        }
        None
    }

    pub(crate) fn lookup_arena_mut(&mut self, sym: SymId) -> Option<&mut ArenaBinding> {
        let mut found_depth = None;
        for depth in (0..self.arenas.len()).rev() {
            if self.arenas[depth].contains_key(&sym) {
                found_depth = Some(depth);
                break;
            }
            if self.scopes.get(depth).is_some_and(|s| s.contains_key(&sym))
                || self
                    .bundle_locals
                    .get(depth)
                    .is_some_and(|s| s.contains_key(&sym))
                || self
                    .struct_views
                    .get(depth)
                    .is_some_and(|s| s.contains_key(&sym))
            {
                return None;
            }
        }
        found_depth.and_then(|d| self.arenas[d].get_mut(&sym))
    }

    /// Snapshot `(scope_idx, sym, ssa_cursor, next_site, branch_tainted)` for every in-scope arena before an `if`/`switch`.
    pub(crate) fn snapshot_arenas(&self) -> Vec<(usize, SymId, Option<LocalId>, u32, bool)> {
        let mut snap = Vec::new();
        for (si, scope) in self.arenas.iter().enumerate() {
            for (&sym, b) in scope {
                snap.push((si, sym, b.ssa_cursor, b.next_site, b.branch_tainted));
            }
        }
        snap
    }

    /// Restore `ssa_cursor` and `branch_tainted` before checking an `else` / sibling `switch` arm (keeping `next_site` monotonic).
    pub(crate) fn restore_arena_cursors_for_else(
        &mut self,
        snap: &[(usize, SymId, Option<LocalId>, u32, bool)],
    ) {
        for &(si, sym, ssa_cursor, _, branch_tainted) in snap {
            if let Some(b) = self.arenas.get_mut(si).and_then(|s| s.get_mut(&sym)) {
                b.ssa_cursor = ssa_cursor;
                b.branch_tainted = branch_tainted;
            }
        }
    }

    /// After an `if`/`else` or `switch` completes, mark any outer arena that allocated in any arm as
    /// `branch_tainted` so post-branch allocations cannot diverge from Stock Node's dynamic offset.
    pub(crate) fn finalize_arenas_after_if(
        &mut self,
        snap: &[(usize, SymId, Option<LocalId>, u32, bool)],
    ) {
        for &(si, sym, ssa_cursor, pre_site, pre_tainted) in snap {
            if let Some(b) = self.arenas.get_mut(si).and_then(|s| s.get_mut(&sym)) {
                if b.next_site > pre_site {
                    b.ssa_cursor = ssa_cursor;
                    b.branch_tainted = true;
                } else {
                    b.branch_tainted = pre_tainted;
                }
            }
        }
    }
}

impl Checker {
    /// Match `const arena = open{U8,I32,U32,F64}Arena(buf)` (`LLP 0020.021 §3.2–3.3`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_match_open_arena(
        &mut self,
        sym: SymId,
        name: &str,
        is_const: bool,
        init_ast: &Expression<'_>,
        span: u32,
        ctx: &mut FnCtx,
        out: &[Stmt],
    ) -> bool {
        let Expression::CallExpression(c) = init_ast else {
            return false;
        };
        let Expression::Identifier(callee) = &c.callee else {
            return false;
        };
        let kind = match callee.name.as_str() {
            "openU8Arena" => TaKind::U8,
            "openI32Arena" => TaKind::I32,
            "openU32Arena" => TaKind::U32,
            "openF64Arena" => TaKind::F64,
            _ => return false,
        };
        let cname = callee.name.as_str();
        if !is_const {
            self.diags.error(
                "IBX1162",
                span,
                format!("`BumpArena` handle `{name}` must be declared `const`"),
                "Arena handles are non-escaping compile-time cursor bindings (`LLP 0020.021 §3.3`).",
                format!("Write `const {name} = {cname}(...);`."),
            );
        }
        if ctx.loop_depth > 0 {
            self.diags.error(
                "IBX1163",
                span,
                format!("`{cname}` cannot be called inside a loop"),
                "Typed `BumpArena` handles must be opened in straight-line code so slice disjointness is static (`LLP 0020.021 §3.3`).",
                "Open the arena before the loop and pass carved slices into loops.",
            );
            return true;
        }
        if c.arguments.len() != 1 {
            self.diags.error(
                "IBX1010",
                c.span.start,
                format!("`{cname}(buf)` expects exactly 1 writable `{}` argument", kind.js_name()),
                "Open a typed bump arena over one caller-owned `Out` or `InOut` buffer.",
                format!("Call `{cname}(scratch)`."),
            );
            return true;
        }
        let buf_expr = self.check_arg(&c.arguments[0], Some(Ty::TypedArray(kind)), ctx);
        self.expect_type(Ty::TypedArray(kind), buf_expr.ty, buf_expr.span, cname);
        let ExprKind::Local(buf_lid) = buf_expr.kind else {
            self.diags.error(
                "IBX1162",
                buf_expr.span,
                format!("`{cname}` backing buffer must be a direct parameter or `ViewBundle` field"),
                "Arenas require an exclusively owned local/parameter backing buffer (`LLP 0020.021 §3.3`).",
                "Pass a writable buffer parameter or `ViewBundle` field directly.",
            );
            return true;
        };
        let bdecl = ctx.local(buf_lid);
        if !bdecl.is_param && !ctx.fresh_buf_locals.contains(&buf_lid) {
            self.diags.error(
                "IBX1162",
                buf_expr.span,
                format!("`{cname}` backing buffer `{}` must be a direct parameter, `ViewBundle` field, or fresh scratch array", bdecl.name),
                "Opening an arena on a local alias or subview would allow pre-existing aliases to overlap carved arena slices (`LLP 0020.021 §3.3`).",
                "Pass the backing buffer parameter or `ViewBundle` field directly to `open*Arena(...)`.",
            );
            return true;
        }
        if bdecl.is_readonly || bdecl.param_mode == ParamMode::In {
            self.diags.error(
                "IBX1040",
                buf_expr.span,
                format!("`{cname}` cannot open read-only `In<{}>` buffer `{}`", kind.js_name(), bdecl.name),
                "Arena slices are writable zero-filled `InOut` buffers.",
                format!("Declare `{}` as `Out<{}>` or `InOut<{}>`.", bdecl.name, kind.js_name(), kind.js_name()),
            );
            return true;
        }
        if ctx.arena_owned_bufs.contains(&buf_lid) {
            self.diags.error(
                "IBX1162",
                buf_expr.span,
                format!("Buffer `{}` is already owned by another `BumpArena`", bdecl.name),
                "Opening two arenas over the same buffer would allow overlapping carved slices (`LLP 0020.021 §3.3`).",
                "Use one arena handle per scratch buffer.",
            );
            return true;
        }
        // Pre-use exclusivity check (Neon #3): forbid ANY pre-existing read/write/subview/call/StructView
        // on `buf_lid` anywhere earlier in the function (including outside the current `if`/`switch` block!).
        if ctx.buf_used_non_len.contains(&buf_lid) || stmts_use_buf_non_contract(out, buf_lid) {
            self.diags.error(
                "IBX1162",
                buf_expr.span,
                format!(
                    "Buffer `{}` was already accessed or sliced before `{cname}`",
                    bdecl.name
                ),
                "Pre-existing subviews or accesses on a `BumpArena` parent buffer can alias carved arena slices (`LLP 0020.021 §3.3`).",
                "Open the arena before touching the scratch buffer (only `requires`/`maxOut` length checks may precede `open*Arena`).",
            );
            return true;
        }
        ctx.arena_owned_bufs.insert(buf_lid);
        if let Some(scope) = ctx.arenas.last_mut() {
            scope.insert(
                sym,
                ArenaBinding {
                    buf_lid,
                    kind,
                    ssa_cursor: None,
                    next_site: 0,
                    branch_tainted: false,
                },
            );
        }
        true
    }

    /// Match `const slice = arenaAlloc(arena, count)` (`LLP 0020.021 §3.2–3.3`).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn try_match_arena_alloc(
        &mut self,
        sym: SymId,
        name: &str,
        is_const: bool,
        type_ann: Option<&TSTypeAnnotation<'_>>,
        init_ast: &Expression<'_>,
        span: u32,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::CallExpression(c) = init_ast else {
            return false;
        };
        let Expression::Identifier(callee) = &c.callee else {
            return false;
        };
        if callee.name != "arenaAlloc" {
            return false;
        }
        if ctx.loop_depth > 0 {
            self.diags.error(
                "IBX1163",
                span,
                "`arenaAlloc(...)` cannot be called inside a loop",
                "Straight-line `arenaAlloc` call sites guarantee static pairwise disjointness across slices (`LLP 0020.021 §3.3`).",
                "Allocate slices before the loop and reuse them inside the loop.",
            );
            return true;
        }
        if c.arguments.len() != 2 {
            self.diags.error(
                "IBX1010",
                c.span.start,
                "`arenaAlloc(arena, count)` expects exactly 2 arguments",
                "Specify the typed `BumpArena` handle and the non-negative element count.",
                "Write `const tmp = arenaAlloc(arena, n);`.",
            );
            return true;
        }
        let Some(Expression::Identifier(arena_id)) = c.arguments[0].as_expression() else {
            self.diags.error(
                "IBX1162",
                c.arguments[0].span().start,
                "`arenaAlloc` first argument must be an in-scope `BumpArena` identifier",
                "Pass the `const` handle returned by `openU8Arena` / `openI32Arena` / `openU32Arena` / `openF64Arena`.",
                "Write `const tmp = arenaAlloc(arena, n);`.",
            );
            return true;
        };
        let Some(arena_sym) = self.interner.get(arena_id.name.as_str()) else {
            self.diags.error(
                "IBX1162",
                arena_id.span.start,
                format!("Unknown `BumpArena` handle `{}`", arena_id.name),
                "Open an arena with `openU8Arena`/`openI32Arena`/`openU32Arena`/`openF64Arena` first.",
                "Declare `const arena = openI32Arena(scratch);`.",
            );
            return true;
        };
        let Some((buf_lid, kind, prev_ssa, site_id, branch_tainted)) = ctx
            .lookup_arena(arena_sym)
            .map(|a| (a.buf_lid, a.kind, a.ssa_cursor, a.next_site, a.branch_tainted))
        else {
            self.diags.error(
                "IBX1162",
                arena_id.span.start,
                format!("`{}` is not a `BumpArena` handle", arena_id.name),
                "Pass a handle returned by `open{U8,I32,U32,F64}Arena`.",
                "Declare `const arena = openI32Arena(scratch);`.",
            );
            return true;
        };
        if branch_tainted {
            self.diags.error(
                "IBX1163",
                span,
                format!(
                    "Cannot call `arenaAlloc({}, ...)` after a conditional branch already allocated from `{}`",
                    arena_id.name, arena_id.name
                ),
                "Conditional bump-pointer updates make post-branch offsets path-dependent (`LLP 0020.021 §3.3`).",
                "Move shared `arenaAlloc` calls before the `if`/`else`, or allocate branch-local slices only inside mutually exclusive branches.",
            );
            return true;
        }

        let slice_ty = Ty::TypedArray(kind);
        if let Some(ann) = type_ann {
            let dt = self.resolve_type(&ann.type_annotation);
            self.expect_type(dt, slice_ty, span, "`arenaAlloc` variable type");
        }
        let count_expr = self.check_arg(&c.arguments[1], Some(Ty::I32), ctx);
        if !count_expr.ty.is_index_int() && count_expr.ty != Ty::Error {
            self.expect_type(Ty::I32, count_expr.ty, count_expr.span, "`arenaAlloc` count");
        }
        let count_i32 = if count_expr.ty == Ty::I32 {
            count_expr
        } else {
            Expr::unbranded(
                Ty::I32,
                count_expr.span,
                ExprKind::Cast {
                    to: Ty::I32,
                    arg: Box::new(count_expr),
                    mode: CastMode::Checked { unchecked: false },
                },
            )
        };

        // Compute `start` and `end = start + count` using clean SSA locals so Tier-1 DBM & Farkas
        // discharge `end <= scratch.length` without variable bloat!
        let start_expr = if let Some(sc) = prev_ssa {
            Expr::unbranded(Ty::I32, span, ExprKind::Local(sc))
        } else {
            Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0))
        };

        let end_init = if matches!(start_expr.kind, ExprKind::LitI32(0)) {
            count_i32
        } else {
            Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::I53Bin {
                    op: BinOp::Add,
                    left: Box::new(start_expr.clone()),
                    right: Box::new(count_i32),
                    unchecked: false,
                    spec_exact: false,
                },
            )
        };
        let ename = format!("__ar_e_{site_id}");
        let esym = self.interner.intern(&ename);
        let end_lid = ctx.add_local_with_mode(ename, esym, Ty::I32, true, false, ParamMode::In, false);
        out.push(Stmt::Let {
            local: end_lid,
            init: end_init,
            span,
        });

        // Carve slice via `ExprKind::Subarray` (proves `0 <= start <= end <= buf.length` AND
        // records exact linear equality `slice.length == end - start` in Tier-1 DBM!).
        let slice_lid = ctx.add_local_with_mode(
            name.to_owned(),
            sym,
            slice_ty,
            is_const,
            false,
            ParamMode::InOut,
            false,
        );
        ctx.locals[slice_lid.0 as usize].arena_origin = Some((buf_lid, site_id));
        out.push(Stmt::Let {
            local: slice_lid,
            init: Expr::unbranded(
                slice_ty,
                span,
                ExprKind::Subarray {
                    base: Box::new(Expr::unbranded(slice_ty, span, ExprKind::Local(buf_lid))),
                    start: Box::new(start_expr),
                    end: Box::new(Expr::unbranded(Ty::I32, span, ExprKind::Local(end_lid))),
                    unchecked: false,
                },
            ),
            span,
        });

        if let Some(binding) = ctx.lookup_arena_mut(arena_sym) {
            binding.ssa_cursor = Some(end_lid);
            binding.next_site = site_id + 1;
        }

        // Deterministic zero-fill loop (canonical counted `for`: zero-cost `memset` under C11 `-O3`,
        // zero uninitialized `Out` UB across all 7 arms!).
        let ziv_name = format!("__ar_z_{site_id}");
        let ziv_sym = self.interner.intern(&ziv_name);
        let ziv_lid = ctx.add_local_with_mode(ziv_name, ziv_sym, Ty::I32, false, false, ParamMode::In, false);
        let zero_val = match kind {
            TaKind::F64 | TaKind::F32 => Expr::unbranded(Ty::F64, span, ExprKind::LitF64(0.0)),
            TaKind::U32 => Expr::unbranded(Ty::U32, span, ExprKind::LitU32(0)),
            TaKind::I64 => Expr::unbranded(Ty::I64, span, ExprKind::LitI64(0)),
            TaKind::U64 => Expr::unbranded(Ty::U64, span, ExprKind::LitU64(0)),
            _ => Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0)),
        };
        out.push(Stmt::ForCounted(CountedFor {
            iv: ziv_lid,
            iv_ty: Ty::I32,
            init: Expr::unbranded(Ty::I32, span, ExprKind::LitI32(0)),
            limit: Expr::unbranded(
                Ty::I32,
                span,
                ExprKind::LengthGet {
                    buf: Box::new(Expr::unbranded(slice_ty, span, ExprKind::Local(slice_lid))),
                },
            ),
            limit_buf: Some(BufRef::Local(slice_lid)),
            inclusive: false,
            step: 1,
            body_open_brace_end: Some(span),
            body: vec![Stmt::IndexAssign {
                buf: Expr::unbranded(slice_ty, span, ExprKind::Local(slice_lid)),
                index: Expr::unbranded(Ty::I32, span, ExprKind::Local(ziv_lid)),
                value: zero_val,
                unchecked: false,
                span,
            }],
            req: CertReq::default(),
            cert: LoopCert::default(),
            span,
        }));
        true
    }
}

/// Returns `true` if any already-emitted non-contract statement references `target`
/// (catches pre-existing subviews/reads/writes before `open*Arena` -> `IBX1162`, Neon #3!).
fn stmts_use_buf_non_contract(stmts: &[Stmt], target: LocalId) -> bool {
    for s in stmts {
        match s {
            Stmt::Contract { .. } => {}
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => {
                if expr_uses_buf(init, target) {
                    return true;
                }
            }
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                if expr_uses_buf(buf, target)
                    || expr_uses_buf(index, target)
                    || expr_uses_buf(value, target)
                {
                    return true;
                }
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                if expr_uses_buf(cond, target)
                    || stmts_use_buf_non_contract(then_body, target)
                    || stmts_use_buf_non_contract(else_body, target)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_uses_buf(cond, target) || stmts_use_buf_non_contract(body, target) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if expr_uses_buf(&cf.init, target)
                    || expr_uses_buf(&cf.limit, target)
                    || stmts_use_buf_non_contract(&cf.body, target)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                if arms.iter().any(|a| stmts_use_buf_non_contract(&a.body, target))
                    || stmts_use_buf_non_contract(default_body, target)
                {
                    return true;
                }
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                if expr_uses_buf(scrutinee, target)
                    || arms.iter().any(|(_, b)| stmts_use_buf_non_contract(b, target))
                    || stmts_use_buf_non_contract(default_body, target)
                {
                    return true;
                }
            }
            Stmt::Return { value: Some(v), .. } => {
                if expr_uses_buf(v, target) {
                    return true;
                }
            }
            Stmt::Print { args, .. } => {
                if args.iter().any(|a| expr_uses_buf(a, target)) {
                    return true;
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Fail { .. } => {}
        }
    }
    false
}

/// Record every buffer `LocalId` used outside `Stmt::Contract` and `.length` reads across `stmts`
/// so `open*Arena` inside nested `if`/`switch` blocks enforces function-wide pre-use exclusivity.
pub(crate) fn record_buf_uses_stmts(
    stmts: &[Stmt],
    out: &mut rustc_hash::FxHashSet<LocalId>,
) {
    for s in stmts {
        match s {
            Stmt::Contract { .. } => {}
            Stmt::Let { init, .. }
            | Stmt::Assign { value: init, .. }
            | Stmt::ExprStmt { expr: init, .. } => record_buf_uses_expr(init, out),
            Stmt::IndexAssign { buf, index, value, .. }
            | Stmt::BinaryWrite { buf, offset: index, value, .. }
            | Stmt::SimdStore { buf, index, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: index, offset: value, .. } => {
                record_buf_uses_expr(buf, out);
                record_buf_uses_expr(index, out);
                record_buf_uses_expr(value, out);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                record_buf_uses_expr(cond, out);
                record_buf_uses_stmts(then_body, out);
                record_buf_uses_stmts(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                record_buf_uses_expr(cond, out);
                record_buf_uses_stmts(body, out);
            }
            Stmt::ForCounted(cf) => {
                record_buf_uses_expr(&cf.init, out);
                record_buf_uses_expr(&cf.limit, out);
                record_buf_uses_stmts(&cf.body, out);
            }
            Stmt::SwitchUnion { arms, default_body, .. } => {
                for a in arms {
                    record_buf_uses_stmts(&a.body, out);
                }
                record_buf_uses_stmts(default_body, out);
            }
            Stmt::SwitchInt { scrutinee, arms, default_body, .. } => {
                record_buf_uses_expr(scrutinee, out);
                for (_, b) in arms {
                    record_buf_uses_stmts(b, out);
                }
                record_buf_uses_stmts(default_body, out);
            }
            Stmt::Return { value: Some(v), .. } => record_buf_uses_expr(v, out),
            Stmt::Print { args, .. } => {
                for a in args {
                    record_buf_uses_expr(a, out);
                }
            }
            Stmt::Return { value: None, .. }
            | Stmt::Break { .. }
            | Stmt::Continue { .. }
            | Stmt::Fail { .. } => {}
        }
    }
}

fn record_buf_uses_expr(e: &Expr, out: &mut rustc_hash::FxHashSet<LocalId>) {
    match &e.kind {
        ExprKind::Local(l) => {
            if e.ty.is_buffer() {
                out.insert(*l);
            }
        }
        ExprKind::LengthGet { buf } if matches!(buf.kind, ExprKind::Local(_)) => {}
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            record_buf_uses_expr(left, out);
            record_buf_uses_expr(right, out);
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
        | ExprKind::RangedCheck { expr: arg, .. } => record_buf_uses_expr(arg, out),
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
                record_buf_uses_expr(a, out);
            }
        }
        ExprKind::FixedArrayWith { base: a, index: b, value: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. } => {
            record_buf_uses_expr(a, out);
            record_buf_uses_expr(b, out);
            record_buf_uses_expr(c, out);
        }
        _ => {}
    }
}

fn expr_uses_buf(e: &Expr, target: LocalId) -> bool {
    match &e.kind {
        ExprKind::Local(l) => *l == target,
        // Reading `.length` alone before `open*Arena` (e.g., `if (scratch.length < n) return -1;`)
        // does NOT read/write/alias elements — allow length guards before `open*Arena`!
        ExprKind::LengthGet { buf } if matches!(buf.kind, ExprKind::Local(l) if l == target) => {
            false
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet { buf: left, index: right, .. }
        | ExprKind::BinaryRead { buf: left, offset: right, .. }
        | ExprKind::SimdLoad { buf: left, index: right, .. }
        | ExprKind::SlabAtField { slab: left, index: right, .. }
        | ExprKind::SlabRowRev { slab: left, index: right, .. }
        | ExprKind::ValueArrayPush { arr: left, value: right } => {
            expr_uses_buf(left, target) || expr_uses_buf(right, target)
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
        | ExprKind::RangedCheck { expr: arg, .. } => expr_uses_buf(arg, target),
        ExprKind::Call { args, .. }
        | ExprKind::CallParam { args, .. }
        | ExprKind::Closure { captures: args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::SimdOp { args, .. } => args.iter().any(|a| expr_uses_buf(a, target)),
        ExprKind::FixedArrayWith { base: a, index: b, value: c, .. }
        | ExprKind::StrSlice { base: a, start: b, end: c, .. }
        | ExprKind::Subarray { base: a, start: b, end: c, .. }
        | ExprKind::Clamp { val: a, lo: b, hi: c, .. }
        | ExprKind::ParseF64 { buf: a, start: b, end: c, .. }
        | ExprKind::BufFormatWrite { buf: a, offset: b, value: c, .. }
        | ExprKind::Ternary { cond: a, then_expr: b, else_expr: c }
        | ExprKind::Quantifier { lo: a, hi: b, body: c, .. } => {
            expr_uses_buf(a, target) || expr_uses_buf(b, target) || expr_uses_buf(c, target)
        }
        _ => false,
    }
}
