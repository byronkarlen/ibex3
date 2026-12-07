//! Compile-time monomorphization of non-capturing function parameters (`Ty::Fn`).
//!
//! Specializes every call to a helper function accepting `(T...) => R` parameters into a direct
//! concrete `TypedIR` `Function` before certification and codegen. Guarantees zero indirect calls,
//! zero runtime closures, and full Clang `-O3` inlining across C11, plain JS, and `.ibc`.
//!
//! @ref LLP 0020.001#23-invariant-defined-expressiveness-fence — monomorphized function parameters

use rustc_hash::FxHashMap as HashMap;

use crate::ir::*;
use crate::types::{FnId, Ty};

/// Specialize all calls to functions with `Ty::Fn` parameters and eliminate template functions.
pub fn monomorphize_module(module: &mut Module) {
    let has_any_poly = module.functions.iter().any(is_poly_fn);
    if !has_any_poly {
        return;
    }

    let orig_count = module.functions.len();
    let templates: Vec<Function> = module.functions.clone();
    let mut cache: HashMap<(FnId, Vec<FnId>), FnId> = HashMap::default();
    let mut new_fns: Vec<Function> = Vec::new();
    let mut mono_counter: u32 = 0;

    // Rewrite every non-polymorphic function's body first, queuing specializations on demand.
    let mut queue: Vec<(usize, HashMap<LocalId, FnId>)> = Vec::new();
    for idx in 0..orig_count {
        if !is_poly_fn(&module.functions[idx]) {
            queue.push((idx, HashMap::default()));
        }
    }

    let mut q_pos = 0usize;
    while q_pos < queue.len() {
        let (fn_idx, env) = queue[q_pos].clone();
        q_pos += 1;

        let mut body = if fn_idx < orig_count {
            std::mem::take(&mut module.functions[fn_idx].body)
        } else {
            std::mem::take(&mut new_fns[fn_idx - orig_count].body)
        };

        let mut ctx = RewriteCtx {
            templates: &templates,
            orig_count,
            cache: &mut cache,
            new_fns: &mut new_fns,
            queue: &mut queue,
            mono_counter: &mut mono_counter,
            env: &env,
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
    for g in &mut module.globals {
        let mut ctx = RewriteCtx {
            templates: &templates,
            orig_count,
            cache: &mut cache,
            new_fns: &mut new_fns,
            queue: &mut queue,
            mono_counter: &mut mono_counter,
            env: &empty_env,
        };
        ctx.rewrite_expr(&mut g.init);
    }
    // Drain any specializations triggered by globals.
    while q_pos < queue.len() {
        let (fn_idx, env) = queue[q_pos].clone();
        q_pos += 1;
        let mut body = std::mem::take(&mut new_fns[fn_idx - orig_count].body);
        let mut ctx = RewriteCtx {
            templates: &templates,
            orig_count,
            cache: &mut cache,
            new_fns: &mut new_fns,
            queue: &mut queue,
            mono_counter: &mut mono_counter,
            env: &env,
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
    orig_count: usize,
    cache: &'a mut HashMap<(FnId, Vec<FnId>), FnId>,
    new_fns: &'a mut Vec<Function>,
    queue: &'a mut Vec<(usize, HashMap<LocalId, FnId>)>,
    mono_counter: &'a mut u32,
    env: &'a HashMap<LocalId, FnId>,
}

impl<'a> RewriteCtx<'a> {
    fn resolve_fn_arg(&self, e: &Expr) -> Option<FnId> {
        match &e.kind {
            ExprKind::FnRef(fid) => Some(*fid),
            ExprKind::Local(lid) => self.env.get(lid).copied(),
            _ => None,
        }
    }

    fn specialize(&mut self, callee: FnId, fn_args: Vec<FnId>) -> FnId {
        let key = (callee, fn_args.clone());
        if let Some(&existing) = self.cache.get(&key) {
            return existing;
        }
        let tmpl = &self.templates[callee.0 as usize];
        *self.mono_counter += 1;
        let new_idx = self.orig_count + self.new_fns.len();
        let new_id = FnId(new_idx as u32);
        self.cache.insert(key, new_id);

        let mut cloned = tmpl.clone();
        cloned.id = new_id;
        cloned.exported = false;
        cloned.name = format!("{}__m{}", tmpl.name, *self.mono_counter);

        let mut sub_env = HashMap::default();
        let mut fn_arg_iter = fn_args.into_iter();
        let mut concrete_params = Vec::with_capacity(cloned.params.len());
        for &pid in &tmpl.params {
            if matches!(cloned.locals[pid.0 as usize].ty, Ty::Fn(_)) {
                if let Some(target_fn) = fn_arg_iter.next() {
                    sub_env.insert(pid, target_fn);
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
                Stmt::BinaryWrite {
                    buf, offset, value, ..
                } => {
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
                if let Some(&target_fn) = self.env.get(param) {
                    let moved = std::mem::take(args);
                    e.kind = ExprKind::Call {
                        callee: target_fn,
                        args: moved,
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
                            if let Some(fid) = self.resolve_fn_arg(&arg) {
                                fn_args.push(fid);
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
            ExprKind::Bin { left, right, .. }
            | ExprKind::IntDiv { left, right, .. }
            | ExprKind::I53Bin { left, right, .. } => {
                self.rewrite_expr(left);
                self.rewrite_expr(right);
            }
            ExprKind::Un { arg, .. }
            | ExprKind::Cast { arg, .. }
            | ExprKind::Old(arg)
            | ExprKind::RangedCheck { expr: arg, .. } => self.rewrite_expr(arg),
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
            ExprKind::StrSlice { base, start, end }
            | ExprKind::Subarray {
                base, start, end, ..
            } => {
                self.rewrite_expr(base);
                self.rewrite_expr(start);
                self.rewrite_expr(end);
            }
            ExprKind::BinaryRead { buf, offset, .. } => {
                self.rewrite_expr(buf);
                self.rewrite_expr(offset);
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
            Stmt::BinaryWrite {
                buf, offset, value, ..
            } => {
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
        ExprKind::Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::I53Bin { left, right, .. } => {
            remap_expr(left, map);
            remap_expr(right, map);
        }
        ExprKind::Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. } => {
            remap_expr(arg, map)
        }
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
        ExprKind::StrSlice { base, start, end }
        | ExprKind::Subarray {
            base, start, end, ..
        } => {
            remap_expr(base, map);
            remap_expr(start, map);
            remap_expr(end, map);
        }
        ExprKind::BinaryRead { buf, offset, .. } => {
            remap_expr(buf, map);
            remap_expr(offset, map);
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
