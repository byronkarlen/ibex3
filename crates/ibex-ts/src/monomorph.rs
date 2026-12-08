//! Compile-time monomorphization of downward function parameters (`Ty::Fn`) and read-only
//! capturing closures (`ExprKind::Closure`, `LLP 0020.009 M1.3`).
//!
//! Specializes every call to a helper function accepting `(T...) => R` parameters into a direct
//! concrete `TypedIR` `Function` with deterministic C++17-safe mangling, threading lifted capture
//! parameters across multi-hop HOF chains and snapshotting pre-monomorph template theorem surfaces
//! onto `Module::template_specs` before deleting polymorphic templates.
//!
//! @ref LLP 0020.001#23-invariant-defined-expressiveness-fence — monomorphized function parameters
//! @ref LLP 0020.009#m13-downward-only-read-only-capturing-closures----spec-lock-template-preservation

use rustc_hash::FxHashMap as HashMap;

use crate::check_v011::{c_safe_mangle, nom_ty_mangle_part};
use crate::diag::DiagBag;
use crate::ir::*;
use crate::types::{FnId, Interner, NomTy, ParamMode, SymId, Ty, TypeArena};

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
struct CaptureMeta {
    ty: Ty,
    brand: Option<SymId>,
    range: Option<(i128, i128)>,
}

#[derive(Clone, Debug)]
struct BoundCallback {
    fn_id: FnId,
    /// LocalIds in the CURRENT specialized function holding the lifted captures for `fn_id`.
    capture_locals: Vec<LocalId>,
}

type SpecKey = (FnId, Vec<(FnId, Vec<CaptureMeta>)>);

/// Specialize all calls to functions with `Ty::Fn` parameters and eliminate template functions
/// plus pre-monomorph `ExprKind::Closure` nodes before `certify_module`.
pub fn monomorphize_module(module: &mut Module, diags: &DiagBag) {
    let has_any_poly = module.functions.iter().any(is_poly_fn);
    if !has_any_poly {
        return;
    }

    // Snapshot canonical pre-monomorph theorem surfaces for every HOF template BEFORE deletion (`LLP 0020.009 M1.3`).
    let poly_snapshots: Vec<TemplateSpecSurface> = module
        .functions
        .iter()
        .filter(|f| is_poly_fn(f) && f.source_template_sym.is_none())
        .map(|f| crate::spec_guard::snapshot_template_spec(f, module, diags))
        .collect();
    module.template_specs.extend(poly_snapshots);

    let orig_count = module.functions.len();
    let templates: Vec<Function> = module.functions.clone();
    let mut cache: HashMap<SpecKey, FnId> = HashMap::default();
    let mut new_fns: Vec<Function> = Vec::new();

    // Rewrite every non-polymorphic function's body first, queuing specializations on demand.
    let mut queue: Vec<(usize, HashMap<LocalId, BoundCallback>)> = Vec::new();
    for idx in 0..orig_count {
        if !is_poly_fn(&module.functions[idx]) {
            queue.push((idx, HashMap::default()));
        }
    }

    let mut q_pos = 0usize;
    while q_pos < queue.len() {
        let (fn_idx, env) = queue[q_pos].clone();
        q_pos += 1;

        let (mut body, cur_locals) = if fn_idx < orig_count {
            let b = std::mem::take(&mut module.functions[fn_idx].body);
            let l = module.functions[fn_idx].locals.clone();
            (b, l)
        } else {
            let b = std::mem::take(&mut new_fns[fn_idx - orig_count].body);
            let l = new_fns[fn_idx - orig_count].locals.clone();
            (b, l)
        };

        let mut ctx = RewriteCtx {
            templates: &templates,
            types: &module.types,
            interner: &mut module.interner,
            orig_count,
            cache: &mut cache,
            new_fns: &mut new_fns,
            queue: &mut queue,
            env: &env,
            cur_locals: &cur_locals,
        };
        ctx.rewrite_stmts(&mut body);

        if fn_idx < orig_count {
            module.functions[fn_idx].body = body;
        } else {
            new_fns[fn_idx - orig_count].body = body;
        }
    }

    // Rewrite global initializers too (in case a global calls a polymorphic helper).
    let empty_env = HashMap::default();
    let empty_locals: Vec<LocalDecl> = Vec::new();
    for g in &mut module.globals {
        let mut ctx = RewriteCtx {
            templates: &templates,
            types: &module.types,
            interner: &mut module.interner,
            orig_count,
            cache: &mut cache,
            new_fns: &mut new_fns,
            queue: &mut queue,
            env: &empty_env,
            cur_locals: &empty_locals,
        };
        ctx.rewrite_expr(&mut g.init);
    }
    // Drain any specializations triggered by globals.
    while q_pos < queue.len() {
        let (fn_idx, env) = queue[q_pos].clone();
        q_pos += 1;
        let mut body = std::mem::take(&mut new_fns[fn_idx - orig_count].body);
        let cur_locals = new_fns[fn_idx - orig_count].locals.clone();
        let mut ctx = RewriteCtx {
            templates: &templates,
            types: &module.types,
            interner: &mut module.interner,
            orig_count,
            cache: &mut cache,
            new_fns: &mut new_fns,
            queue: &mut queue,
            env: &env,
            cur_locals: &cur_locals,
        };
        ctx.rewrite_stmts(&mut body);
        new_fns[fn_idx - orig_count].body = body;
    }

    module.functions.extend(new_fns);

    // Compact out original polymorphic templates and remap all FnIds cleanly.
    let mut old_to_new: Vec<Option<FnId>> = vec![None; module.functions.len()];
    let mut kept = Vec::with_capacity(module.functions.len());
    for (old_idx, mut f) in module.functions.drain(..).enumerate() {
        if is_poly_fn(&f) {
            continue;
        }
        let new_id = FnId(kept.len() as u32);
        f.id = new_id;
        old_to_new[old_idx] = Some(new_id);
        kept.push(f);
    }
    for f in &mut kept {
        remap_stmts(&mut f.body, &old_to_new);
    }
    for g in &mut module.globals {
        remap_expr(&mut g.init, &old_to_new);
    }
    module.functions = kept;
}

fn is_poly_fn(f: &Function) -> bool {
    f.params
        .iter()
        .any(|p| matches!(f.locals[p.0 as usize].ty, Ty::Fn(_)))
}

struct RewriteCtx<'a> {
    templates: &'a [Function],
    types: &'a TypeArena,
    interner: &'a mut Interner,
    orig_count: usize,
    cache: &'a mut HashMap<SpecKey, FnId>,
    new_fns: &'a mut Vec<Function>,
    queue: &'a mut Vec<(usize, HashMap<LocalId, BoundCallback>)>,
    env: &'a HashMap<LocalId, BoundCallback>,
    cur_locals: &'a [LocalDecl],
}

impl<'a> RewriteCtx<'a> {
    /// Resolve a callback argument expression into `(callee_fn_id, capture_metas, capture_arg_exprs)`.
    fn resolve_cb_arg(&self, e: &Expr) -> Option<(FnId, Vec<CaptureMeta>, Vec<Expr>)> {
        match &e.kind {
            ExprKind::FnRef(fid) => Some((*fid, Vec::new(), Vec::new())),
            ExprKind::Closure { fn_id, captures } => {
                let metas = captures
                    .iter()
                    .map(|c| {
                        let range = match c.kind {
                            ExprKind::Local(l) => self
                                .cur_locals
                                .get(l.0 as usize)
                                .and_then(|d| d.range),
                            _ => None,
                        };
                        CaptureMeta {
                            ty: c.ty,
                            brand: c.brand,
                            range,
                        }
                    })
                    .collect();
                Some((*fn_id, metas, captures.clone()))
            }
            ExprKind::Local(lid) => {
                let bound = self.env.get(lid)?;
                let mut metas = Vec::with_capacity(bound.capture_locals.len());
                let mut exprs = Vec::with_capacity(bound.capture_locals.len());
                for &cl in &bound.capture_locals {
                    let decl = &self.cur_locals[cl.0 as usize];
                    metas.push(CaptureMeta {
                        ty: decl.ty,
                        brand: decl.brand,
                        range: decl.range,
                    });
                    exprs.push(Expr::branded(
                        decl.ty,
                        e.span,
                        ExprKind::Local(cl),
                        decl.brand,
                    ));
                }
                Some((bound.fn_id, metas, exprs))
            }
            _ => None,
        }
    }

    fn specialize(&mut self, callee: FnId, fn_args: Vec<(FnId, Vec<CaptureMeta>)>) -> FnId {
        let key = (callee, fn_args.clone());
        if let Some(&existing) = self.cache.get(&key) {
            return existing;
        }
        let tmpl = &self.templates[callee.0 as usize];
        let new_idx = self.orig_count + self.new_fns.len();
        let new_id = FnId(new_idx as u32);
        self.cache.insert(key, new_id);

        // Deterministic C++17-safe structural mangling independent of call-site order (`LLP 0020.009 M1.3`).
        let mut parts = Vec::with_capacity(fn_args.len() * 2);
        for (fid, caps) in &fn_args {
            let cb_name = self
                .templates
                .get(fid.0 as usize)
                .map_or_else(|| format!("f{}", fid.0), |f| f.name.clone());
            parts.push(cb_name);
            for cm in caps {
                parts.push(nom_ty_mangle_part(
                    NomTy::new(cm.ty, cm.brand),
                    self.types,
                    self.interner,
                ));
            }
        }
        let mangled = c_safe_mangle(&tmpl.name, &parts);
        let mangled_sym = self.interner.intern(&mangled);

        let mut cloned = tmpl.clone();
        cloned.id = new_id;
        cloned.exported = false;
        cloned.name = mangled;
        cloned.sym = mangled_sym;
        cloned.is_monomorph_clone = true;
        cloned.source_template_sym = Some(tmpl.source_template_sym.unwrap_or(tmpl.sym));

        let mut sub_env: HashMap<LocalId, BoundCallback> = HashMap::default();
        let mut fn_arg_iter = fn_args.into_iter();
        let mut concrete_params = Vec::with_capacity(cloned.params.len() + 4);
        let mut cap_seq = 0usize;

        for &pid in &tmpl.params {
            if matches!(cloned.locals[pid.0 as usize].ty, Ty::Fn(_)) {
                if let Some((target_fn, cap_metas)) = fn_arg_iter.next() {
                    let mut cap_lids = Vec::with_capacity(cap_metas.len());
                    for cm in cap_metas {
                        let lid = LocalId(cloned.locals.len() as u32);
                        let cname = format!("ibx_mcap_{cap_seq}");
                        cap_seq += 1;
                        let csym = self.interner.intern(&cname);
                        let is_ro = cm.ty.is_buffer();
                        cloned.locals.push(LocalDecl {
                            id: lid,
                            name: cname,
                            sym: csym,
                            ty: cm.ty,
                            is_const: true,
                            is_param: true,
                            is_readonly: is_ro,
                            param_mode: ParamMode::In,
                            range: cm.range,
                            brand: cm.brand,
                            is_capture: true,
                            arena_origin: None,
                        });
                        concrete_params.push(lid);
                        cap_lids.push(lid);
                    }
                    sub_env.insert(
                        pid,
                        BoundCallback {
                            fn_id: target_fn,
                            capture_locals: cap_lids,
                        },
                    );
                }
                cloned.locals[pid.0 as usize].ty = Ty::Void;
                cloned.locals[pid.0 as usize].is_param = false;
            } else {
                concrete_params.push(pid);
            }
        }
        cloned.params = concrete_params;

        self.new_fns.push(cloned);
        self.queue.push((new_idx, sub_env));
        new_id
    }

    fn rewrite_stmts(&mut self, stmts: &mut [Stmt]) {
        for s in stmts {
            match s {
                Stmt::Let { init, .. } => self.rewrite_expr(init),
                Stmt::Assign { value, .. } => self.rewrite_expr(value),
                Stmt::IndexAssign {
                    buf, index, value, ..
                } => {
                    self.rewrite_expr(buf);
                    self.rewrite_expr(index);
                    self.rewrite_expr(value);
                }
                Stmt::BinaryWrite { buf, offset, value, .. }
                | Stmt::SimdStore { buf, index: offset, value, .. }
                | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
                    self.rewrite_expr(buf);
                    self.rewrite_expr(offset);
                    self.rewrite_expr(value);
                }
                Stmt::If {
                    cond,
                    then_body,
                    else_body,
                    ..
                } => {
                    self.rewrite_expr(cond);
                    self.rewrite_stmts(then_body);
                    self.rewrite_stmts(else_body);
                }
                Stmt::While { cond, body, .. } => {
                    self.rewrite_expr(cond);
                    self.rewrite_stmts(body);
                }
                Stmt::ForCounted(cf) => {
                    self.rewrite_expr(&mut cf.init);
                    self.rewrite_expr(&mut cf.limit);
                    self.rewrite_stmts(&mut cf.body);
                }
                Stmt::SwitchUnion {
                    arms, default_body, ..
                } => {
                    for a in arms {
                        self.rewrite_stmts(&mut a.body);
                    }
                    self.rewrite_stmts(default_body);
                }
                Stmt::SwitchInt {
                    scrutinee,
                    arms,
                    default_body,
                    ..
                } => {
                    self.rewrite_expr(scrutinee);
                    for (_, b) in arms {
                        self.rewrite_stmts(b);
                    }
                    self.rewrite_stmts(default_body);
                }
                Stmt::Return { value, .. } => {
                    if let Some(v) = value {
                        self.rewrite_expr(v);
                    }
                }
                Stmt::ExprStmt { expr, .. } => self.rewrite_expr(expr),
                Stmt::Print { args, .. } => {
                    for a in args {
                        self.rewrite_expr(a);
                    }
                }
                Stmt::Contract { cond, .. } | Stmt::Fail { code: cond, .. } => {
                    self.rewrite_expr(cond);
                }
                Stmt::Break { .. } | Stmt::Continue { .. } => {}
            }
        }
    }

    fn rewrite_expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::CallParam { param, args } => {
                for a in args.iter_mut() {
                    self.rewrite_expr(a);
                }
                if let Some(bound) = self.env.get(param) {
                    let moved = std::mem::take(args);
                    let mut full_args = Vec::with_capacity(bound.capture_locals.len() + moved.len());
                    for &cl in &bound.capture_locals {
                        let decl = &self.cur_locals[cl.0 as usize];
                        full_args.push(Expr::branded(
                            decl.ty,
                            e.span,
                            ExprKind::Local(cl),
                            decl.brand,
                        ));
                    }
                    full_args.extend(moved);
                    e.kind = ExprKind::Call {
                        callee: bound.fn_id,
                        args: full_args,
                    };
                }
            }
            ExprKind::Call { callee, args } => {
                let cid = *callee;
                if (cid.0 as usize) < self.templates.len()
                    && is_poly_fn(&self.templates[cid.0 as usize])
                {
                    let tmpl = &self.templates[cid.0 as usize];
                    let mut fn_args = Vec::new();
                    let mut val_args = Vec::new();
                    for (idx, mut arg) in std::mem::take(args).into_iter().enumerate() {
                        let is_fn_param = tmpl
                            .params
                            .get(idx)
                            .is_some_and(|p| matches!(tmpl.locals[p.0 as usize].ty, Ty::Fn(_)));
                        if is_fn_param {
                            if let Some((fid, metas, mut cap_exprs)) = self.resolve_cb_arg(&arg) {
                                fn_args.push((fid, metas));
                                for ce in &mut cap_exprs {
                                    self.rewrite_expr(ce);
                                }
                                val_args.extend(cap_exprs);
                            }
                        } else {
                            self.rewrite_expr(&mut arg);
                            val_args.push(arg);
                        }
                    }
                    let spec_id = self.specialize(cid, fn_args);
                    *callee = spec_id;
                    *args = val_args;
                } else {
                    for a in args.iter_mut() {
                        self.rewrite_expr(a);
                    }
                }
            }
            ExprKind::Closure { captures, .. } => {
                for c in captures {
                    self.rewrite_expr(c);
                }
            }
            ExprKind::Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::I53Bin { left, right, .. }
            | ExprKind::Wrap64Bin { left, right, .. } => {
                self.rewrite_expr(left);
                self.rewrite_expr(right);
            }
            ExprKind::Un { arg, .. }
            | ExprKind::Bit64Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::Old(arg)
            | ExprKind::RangedCheck { expr: arg, .. } => self.rewrite_expr(arg),
            ExprKind::FloatBits { args, .. } => {
                for a in args {
                    self.rewrite_expr(a);
                }
            }
            ExprKind::Quantifier { lo, hi, body, .. } => {
                self.rewrite_expr(lo);
                self.rewrite_expr(hi);
                self.rewrite_expr(body);
            }
            ExprKind::Math { args, .. } | ExprKind::StrOp { args, .. } => {
                for a in args {
                    self.rewrite_expr(a);
                }
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.rewrite_expr(cond);
                self.rewrite_expr(then_expr);
                self.rewrite_expr(else_expr);
            }
            ExprKind::StructLit { fields, .. } | ExprKind::UnionLit { fields, .. } => {
                for f in fields {
                    self.rewrite_expr(f);
                }
            }
            ExprKind::FieldGet { base, .. }
            | ExprKind::UnionTag { base, .. }
            | ExprKind::UnionFieldGet { base, .. } => self.rewrite_expr(base),
            ExprKind::IndexGet { buf, index, .. } => {
                self.rewrite_expr(buf);
                self.rewrite_expr(index);
            }
            ExprKind::LengthGet { buf } => self.rewrite_expr(buf),
            ExprKind::SlabAtField { slab, index, .. } | ExprKind::SlabRowRev { slab, index, .. } => {
                self.rewrite_expr(slab);
                self.rewrite_expr(index);
            }
            ExprKind::OpenSlab { bytes, .. } => self.rewrite_expr(bytes),
            ExprKind::NewTypedArray { len, .. } => self.rewrite_expr(len),
            ExprKind::FixedArrayLit { elems, .. } => {
                for a in elems {
                    self.rewrite_expr(a);
                }
            }
            ExprKind::FixedArrayRepeat { fill, .. } => self.rewrite_expr(fill),
            ExprKind::FixedArrayInit { body, .. } => self.rewrite_expr(body),
            ExprKind::FixedArrayWith {
                base, index, value, ..
            } => {
                self.rewrite_expr(base);
                self.rewrite_expr(index);
                self.rewrite_expr(value);
            }
            ExprKind::NewValueArray { initial_cap, .. } => self.rewrite_expr(initial_cap),
            ExprKind::ValueArrayPush { arr, value } => {
                self.rewrite_expr(arr);
                self.rewrite_expr(value);
            }
            ExprKind::ValueArrayPop { arr } | ExprKind::ValueArrayClear { arr } => {
                self.rewrite_expr(arr);
            }
            ExprKind::Clamp { val, lo, hi, .. } => {
                self.rewrite_expr(val);
                self.rewrite_expr(lo);
                self.rewrite_expr(hi);
            }
            ExprKind::StrSlice { base, start, end, .. }
            | ExprKind::Subarray {
                base, start, end, ..
            } => {
                self.rewrite_expr(base);
                self.rewrite_expr(start);
                self.rewrite_expr(end);
            }
            ExprKind::BinaryRead { buf, offset, .. }
            | ExprKind::SimdLoad { buf, index: offset, .. } => {
                self.rewrite_expr(buf);
                self.rewrite_expr(offset);
            }
            ExprKind::SimdOp { args, .. } => {
                for a in args {
                    self.rewrite_expr(a);
                }
            }
            ExprKind::BufFormatWrite {
                buf, offset, value, ..
            }
            | ExprKind::ParseF64 {
                buf,
                start: offset,
                end: value,
                ..
            } => {
                self.rewrite_expr(buf);
                self.rewrite_expr(offset);
                self.rewrite_expr(value);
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

fn remap_stmts(stmts: &mut [Stmt], map: &[Option<FnId>]) {
    for s in stmts {
        match s {
            Stmt::Let { init, .. } => remap_expr(init, map),
            Stmt::Assign { value, .. } => remap_expr(value, map),
            Stmt::IndexAssign {
                buf, index, value, ..
            } => {
                remap_expr(buf, map);
                remap_expr(index, map);
                remap_expr(value, map);
            }
            Stmt::BinaryWrite { buf, offset, value, .. }
            | Stmt::SimdStore { buf, index: offset, value, .. }
            | Stmt::Sha256CompressBlock { state: buf, src: value, offset, .. } => {
                remap_expr(buf, map);
                remap_expr(offset, map);
                remap_expr(value, map);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                remap_expr(cond, map);
                remap_stmts(then_body, map);
                remap_stmts(else_body, map);
            }
            Stmt::While { cond, body, .. } => {
                remap_expr(cond, map);
                remap_stmts(body, map);
            }
            Stmt::ForCounted(cf) => {
                remap_expr(&mut cf.init, map);
                remap_expr(&mut cf.limit, map);
                remap_stmts(&mut cf.body, map);
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                for a in arms {
                    remap_stmts(&mut a.body, map);
                }
                remap_stmts(default_body, map);
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                remap_expr(scrutinee, map);
                for (_, b) in arms {
                    remap_stmts(b, map);
                }
                remap_stmts(default_body, map);
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    remap_expr(v, map);
                }
            }
            Stmt::ExprStmt { expr, .. } => remap_expr(expr, map),
            Stmt::Print { args, .. } => {
                for a in args {
                    remap_expr(a, map);
                }
            }
            Stmt::Contract { cond, .. } | Stmt::Fail { code: cond, .. } => remap_expr(cond, map),
            Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
}

fn remap_expr(e: &mut Expr, map: &[Option<FnId>]) {
    match &mut e.kind {
        ExprKind::Call { callee, args } => {
            if let Some(new_id) = map.get(callee.0 as usize).and_then(|x| *x) {
                *callee = new_id;
            }
            for a in args {
                remap_expr(a, map);
            }
        }
        ExprKind::Closure { fn_id, captures } => {
            if let Some(new_id) = map.get(fn_id.0 as usize).and_then(|x| *x) {
                *fn_id = new_id;
            }
            for c in captures {
                remap_expr(c, map);
            }
        }
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. } => {
            remap_expr(left, map);
            remap_expr(right, map);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => remap_expr(arg, map),
        ExprKind::Quantifier { lo, hi, body, .. } => {
            remap_expr(lo, map);
            remap_expr(hi, map);
            remap_expr(body, map);
        }
        ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::CallParam { args, .. } => {
            for a in args {
                remap_expr(a, map);
            }
        }
        ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            remap_expr(cond, map);
            remap_expr(then_expr, map);
            remap_expr(else_expr, map);
        }
        ExprKind::StructLit { fields, .. } | ExprKind::UnionLit { fields, .. } => {
            for f in fields {
                remap_expr(f, map);
            }
        }
        ExprKind::FieldGet { base, .. }
        | ExprKind::UnionTag { base, .. }
        | ExprKind::UnionFieldGet { base, .. } => remap_expr(base, map),
        ExprKind::IndexGet { buf, index, .. } => {
            remap_expr(buf, map);
            remap_expr(index, map);
        }
        ExprKind::LengthGet { buf } => remap_expr(buf, map),
        ExprKind::SlabAtField { slab, index, .. } | ExprKind::SlabRowRev { slab, index, .. } => {
            remap_expr(slab, map);
            remap_expr(index, map);
        }
        ExprKind::OpenSlab { bytes, .. } => remap_expr(bytes, map),
        ExprKind::NewTypedArray { len, .. } => remap_expr(len, map),
        ExprKind::FixedArrayLit { elems, .. } => {
            for a in elems {
                remap_expr(a, map);
            }
        }
        ExprKind::FixedArrayRepeat { fill, .. } => remap_expr(fill, map),
        ExprKind::FixedArrayInit { body, .. } => remap_expr(body, map),
        ExprKind::FixedArrayWith {
            base, index, value, ..
        } => {
            remap_expr(base, map);
            remap_expr(index, map);
            remap_expr(value, map);
        }
        ExprKind::NewValueArray { initial_cap, .. } => remap_expr(initial_cap, map),
        ExprKind::ValueArrayPush { arr, value } => {
            remap_expr(arr, map);
            remap_expr(value, map);
        }
        ExprKind::ValueArrayPop { arr } | ExprKind::ValueArrayClear { arr } => {
            remap_expr(arr, map);
        }
        ExprKind::Clamp { val, lo, hi, .. } => {
            remap_expr(val, map);
            remap_expr(lo, map);
            remap_expr(hi, map);
        }
        ExprKind::StrSlice { base, start, end, .. }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            remap_expr(base, map);
            remap_expr(start, map);
            remap_expr(end, map);
        }
        ExprKind::BinaryRead { buf, offset, .. }
        | ExprKind::SimdLoad { buf, index: offset, .. } => {
            remap_expr(buf, map);
            remap_expr(offset, map);
        }
        ExprKind::SimdOp { args, .. } => {
            for a in args {
                remap_expr(a, map);
            }
        }
        ExprKind::BufFormatWrite {
            buf, offset, value, ..
        }
        | ExprKind::ParseF64 {
            buf,
            start: offset,
            end: value,
            ..
        } => {
            remap_expr(buf, map);
            remap_expr(offset, map);
            remap_expr(value, map);
        }
        ExprKind::Wrap64Bin { left, right, .. } => {
            remap_expr(left, map);
            remap_expr(right, map);
        }
        ExprKind::Bit64Un { arg, .. } => remap_expr(arg, map),
        ExprKind::FloatBits { args, .. } => {
            for a in args {
                remap_expr(a, map);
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
