//! Scope and capture analysis for unified AST-direct generator and `async` functions.
//!
//! @ref LLP 0005.003#step-1--reverse-pipeline-direct-lowering-green-at-every-step — resumable capture and per-iteration let analysis

use std::collections::HashSet;

use oxc_ast::{AstKind, ast::*};
use oxc_semantic::SymbolId;

use crate::{
    Result,
    scope::{
        Analysis, AsyncGenHelpers, AsyncHelpers, GenHelpers, ResumableInfo, ResumableKind, SynthId,
        Unit,
    },
};

impl<'a> Analysis<'a> {
    pub(crate) fn register_resumables(&mut self, nodes: &oxc_semantic::AstNodes<'a>) -> Result<()> {
        let mut found = Vec::<(u16, ResumableKind, bool)>::new();
        for (id, &unit) in self.functions.iter().enumerate() {
            match unit {
                Unit::Script(_) if self.is_async_module => {
                    found.push((id as u16, ResumableKind::Async, false));
                }
                Unit::Function(f) if f.r#async && f.generator => {
                    found.push((id as u16, ResumableKind::AsyncGenerator, false));
                }
                Unit::Function(f) if f.generator => {
                    found.push((id as u16, ResumableKind::Generator, false));
                }
                Unit::Function(f) if f.r#async => {
                    let defer = f.params.items.iter().any(|p| {
                        p.initializer.is_some()
                            || !matches!(p.pattern, BindingPattern::BindingIdentifier(_))
                    }) || f.params.rest.is_some();
                    found.push((id as u16, ResumableKind::Async, defer));
                }
                Unit::Arrow(f) if f.r#async => {
                    let defer = f.params.items.iter().any(|p| {
                        p.initializer.is_some()
                            || !matches!(p.pattern, BindingPattern::BindingIdentifier(_))
                    }) || f.params.rest.is_some();
                    found.push((id as u16, ResumableKind::Async, defer));
                }
                _ => {}
            }
        }
        if found.is_empty() {
            return Ok(());
        }

        let mut uses_this_set = HashSet::<u16>::new();
        let mut needs_spill_set = HashSet::<u16>::new();
        if self.is_async_module && self.module_static_deps.iter().any(|&(_, is_async)| is_async) {
            needs_spill_set.insert(0);
        }
        let resumable_ids: HashSet<u16> = found.iter().map(|&(id, _, _)| id).collect();
        for node in nodes.iter() {
            let owner = self.owner(node.scope_id());
            // Both `this` and `super` depend on the lexical receiver in methods/arrows.
            if matches!(node.kind(), AstKind::ThisExpression(_) | AstKind::Super(_)) {
                let mut cur = owner;
                loop {
                    if resumable_ids.contains(&cur) {
                        uses_this_set.insert(cur);
                        break;
                    }
                    if !self.functions[cur as usize].is_arrow() {
                        break;
                    }
                    let Some(p) = self.effective_parent_function(cur) else {
                        break;
                    };
                    cur = p;
                }
            }
            if !resumable_ids.contains(&owner) {
                continue;
            }
            match node.kind() {
                AstKind::TryStatement(t) if t.finalizer.is_some() => {
                    needs_spill_set.insert(owner);
                }
                AstKind::ForInStatement(_)
                | AstKind::ForOfStatement(_)
                | AstKind::SwitchStatement(_) => {
                    needs_spill_set.insert(owner);
                }
                AstKind::YieldExpression(y) if y.delegate => {
                    needs_spill_set.insert(owner);
                }
                AstKind::YieldExpression(_) | AstKind::AwaitExpression(_) => {
                    let parent = nodes.parent_node(node.id());
                    let simple_parent = match parent.kind() {
                        AstKind::ExpressionStatement(_) | AstKind::ReturnStatement(_) => true,
                        AstKind::VariableDeclarator(d) => {
                            matches!(d.id, BindingPattern::BindingIdentifier(_))
                        }
                        AstKind::AssignmentExpression(a) => {
                            a.operator.as_str() == "="
                                && matches!(a.left, AssignmentTarget::AssignmentTargetIdentifier(_))
                                && matches!(
                                    nodes.parent_kind(parent.id()),
                                    AstKind::ExpressionStatement(_)
                                )
                        }
                        _ => false,
                    };
                    if !simple_parent {
                        needs_spill_set.insert(owner);
                    }
                }
                _ => {}
            }
        }

        let mut has_gen = false;
        let mut has_async = false;
        let mut has_async_gen = false;
        for (outer_id, kind, defer_params) in found {
            match kind {
                ResumableKind::Generator => has_gen = true,
                ResumableKind::Async => has_async = true,
                ResumableKind::AsyncGenerator => {
                    has_gen = true;
                    has_async = true;
                    has_async_gen = true;
                }
            }
            let driver_id = self.push_helper_unit(Unit::ResumableDriver(outer_id));
            let uses_this = uses_this_set.contains(&outer_id);
            let needs_spill = needs_spill_set.contains(&outer_id);
            self.resumable.insert(
                outer_id,
                ResumableInfo {
                    kind,
                    driver_id,
                    uses_this,
                    needs_spill,
                    defer_params,
                },
            );
            // Every local symbol owned by a resumable function must be cell-backed so
            // it persists across suspensions and is shared with the driver closure.
            let owned_syms: Vec<SymbolId> = self
                .owners
                .iter()
                .filter_map(|(&sym, &owner)| (owner == outer_id).then_some(sym))
                .collect();
            for sym in owned_syms {
                self.captured.insert(sym);
            }
            self.add_synth(SynthId::ResumableState(outer_id), outer_id, true);
            if needs_spill {
                self.add_synth(SynthId::ResumableSpill(outer_id), outer_id, false);
            }
            if uses_this && !self.functions[outer_id as usize].is_arrow() {
                self.add_synth(SynthId::ResumableThis(outer_id), outer_id, false);
            }
            if kind == ResumableKind::Async
                && defer_params
                && let Some(params) = self.functions[outer_id as usize].params()
            {
                for i in 0..params.items.len() {
                    self.add_synth(SynthId::AsyncRawParam(outer_id, i as u16), outer_id, false);
                }
                if params.rest.is_some() {
                    self.add_synth(SynthId::AsyncRawRest(outer_id), outer_id, false);
                }
            }
        }

        if has_gen {
            let iter_self = self.push_helper_unit(Unit::IterSelf);
            let gen_return = self.push_helper_unit(Unit::GenReturn);
            let gen_throw = self.push_helper_unit(Unit::GenThrow);
            self.gen_helpers = Some(GenHelpers {
                iter_self,
                gen_return,
                gen_throw,
            });
            self.atoms.extend(
                [
                    "next",
                    "return",
                    "throw",
                    "value",
                    "done",
                    "Symbol",
                    "iterator",
                    "TypeError",
                ]
                .map(str::to_string),
            );
        }
        if has_async {
            let run = self.push_helper_unit(Unit::AsyncRun);
            let executor = self.push_helper_unit(Unit::AsyncExecutor);
            let step = self.push_helper_unit(Unit::AsyncStep);
            let fulfilled = self.push_helper_unit(Unit::AsyncFulfilled);
            let rejected = self.push_helper_unit(Unit::AsyncRejected);
            self.async_helpers = Some(AsyncHelpers {
                run,
                executor,
                step,
                fulfilled,
                rejected,
            });
            self.atoms
                .extend(["Promise", "prototype", "resolve", "then", "value", "done"].map(str::to_string));
        }
        if has_async_gen {
            let next = self.push_helper_unit(Unit::AsyncGenNext);
            let ret = self.push_helper_unit(Unit::AsyncGenReturn);
            let throw = self.push_helper_unit(Unit::AsyncGenThrow);
            let run = self.push_helper_unit(Unit::AsyncGenRun);
            let executor = self.push_helper_unit(Unit::AsyncGenExecutor);
            let step = self.push_helper_unit(Unit::AsyncGenStep);
            self.async_gen_helpers = Some(AsyncGenHelpers {
                next,
                ret,
                throw,
                run,
                executor,
                step,
            });
            self.atoms.extend(
                ["asyncIterator", "next", "return", "throw", "value", "done", "shift"]
                    .map(str::to_string),
            );
        }
        if has_gen || has_async {
            self.atoms.extend(
                ["Reflect", "ownKeys", "Object", "assign", "setPrototypeOf"].map(str::to_string),
            );
        }
        Ok(())
    }

    pub(crate) fn finalize_resumables(&mut self) {
        let mut pairs: Vec<(u16, ResumableInfo)> =
            self.resumable.iter().map(|(&k, &v)| (k, v)).collect();
        pairs.sort_by_key(|(k, _)| *k);
        for (outer_id, info) in pairs {
            let driver_id = info.driver_id;
            // Forward outer's symbol upvalues + all symbols owned by outer.
            let mut driver_uvs = self.upvalues[outer_id as usize].clone();
            let mut owned_syms: Vec<SymbolId> = self
                .owners
                .iter()
                .filter_map(|(&sym, &owner)| (owner == outer_id).then_some(sym))
                .collect();
            owned_syms.sort_unstable();
            for &sym in &owned_syms {
                if !driver_uvs.contains(&sym) {
                    driver_uvs.push(sym);
                }
                // Any block/loop-scoped `let`/`const` owned by a resumable function that is
                // captured by a nested closure needs a per-iteration box-in-cell so each loop
                // iteration captures its own fresh binding without mutating the driver's upval.
                if !self.scoping.symbol_flags(sym).is_function_scoped_declaration()
                    && self.upvalues.iter().enumerate().any(|(fid, uvs)| {
                        fid != outer_id as usize
                            && fid != driver_id as usize
                            && uvs.contains(&sym)
                    })
                {
                    self.resumable_boxed_lets.insert(sym);
                }
            }
            self.upvalues[driver_id as usize] = driver_uvs;

            // Forward arrow_this if outer is an async arrow.
            if self.facts.arrow_this[outer_id as usize] {
                self.facts.arrow_this[driver_id as usize] = true;
            }

            // Forward outer's synthetic upvalues.
            let mut driver_synths: Vec<SynthId> = self.synth_upvalues[outer_id as usize].clone();

            // Capture outer's own synthetic slots needed by driver.
            let mut push_synth = |s: SynthId| {
                if !driver_synths.contains(&s) {
                    driver_synths.push(s);
                }
            };
            push_synth(SynthId::ResumableState(outer_id));
            if info.needs_spill {
                push_synth(SynthId::ResumableSpill(outer_id));
            }
            if info.uses_this && !self.functions[outer_id as usize].is_arrow() {
                push_synth(SynthId::ResumableThis(outer_id));
            }
            if info.kind == ResumableKind::Async
                && info.defer_params
                && let Some(params) = self.functions[outer_id as usize].params()
            {
                for i in 0..params.items.len() {
                    push_synth(SynthId::AsyncRawParam(outer_id, i as u16));
                }
                if params.rest.is_some() {
                    push_synth(SynthId::AsyncRawRest(outer_id));
                }
            }
            if let Some(&arg_target) = self.fn_arguments_target.get(&outer_id) {
                self.fn_arguments_target.insert(driver_id, arg_target);
                let arg_synth = SynthId::FnArguments(arg_target);
                if self.synth_owners.get(&arg_synth) == Some(&outer_id) {
                    self.synth_cells.insert(arg_synth);
                    push_synth(arg_synth);
                }
            }
            if let Some(&ctx) = self.fn_class_ctx.get(&outer_id) {
                self.fn_class_ctx.insert(driver_id, ctx);
            }
            if let Some(&home_span) = self.fn_home_obj.get(&outer_id) {
                self.fn_home_obj.insert(driver_id, home_span);
            }
            if let Some(&ctor_target) = self.derived_this_target.get(&outer_id) {
                self.derived_this_target.insert(driver_id, ctor_target);
            }
            if let Some(&nt_target) = self.fn_new_target.get(&outer_id) {
                self.fn_new_target.insert(driver_id, nt_target);
            }
            // Forward any SynthIds owned by outer_id that represent class or module metadata.
            let mut outer_class_synths: Vec<SynthId> = self
                .synth_owners
                .iter()
                .filter_map(|(&s, &o)| {
                    (o == outer_id
                        && matches!(
                            s,
                            SynthId::ArrowNewTarget(_)
                                | SynthId::ClassCtor(_)
                                | SynthId::ClassInit(_)
                                | SynthId::ClassBrand(_)
                                | SynthId::ClassPrivate(_, _)
                                | SynthId::ClassComputedKey(_, _)
                                | SynthId::HomeObject(_)
                                | SynthId::ModulesArray
                                | SynthId::ModuleDefault
                                | SynthId::ImportMeta
                        ))
                    .then_some(s)
                })
                .collect();
            outer_class_synths.sort();
            for s in outer_class_synths {
                push_synth(s);
            }
            self.synth_upvalues[driver_id as usize] = driver_synths;
        }
    }
}
