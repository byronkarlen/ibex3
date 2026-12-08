//! ES2024 `async function*` (AsyncGenerator) and `for await (... of ...)` lowering.
//!
//! Builds directly on the unified resumable state machine (`resumable.rs`):
//! - Inside an `AsyncGenerator`, `await expr` suspends with `{ value: expr, done: 2 }`,
//!   `yield expr` first awaits `expr` (`done: 2`) and then suspends with `{ value, done: false }`,
//!   and completion returns `{ value, done: true }`.
//! - The outer `async function*` returns `{ next, return, throw, [Symbol.asyncIterator] }`,
//!   each method returning a Promise driven by `AsyncGenRun` / `AsyncGenExecutor` / `AsyncGenStep`.

use ibex_bc::{LiteralConst, Opcode};
use oxc_ast::ast::*;

use crate::{
    CompileError, Result,
    lower::{Control, Finally, Lower},
    scope::Unit,
};

impl<'m, 's, 'a> Lower<'m, 's, 'a> {
    /// Emit `{ value: val_reg, done: done_const }` using a pre-shaped object template.
    pub(crate) fn emit_iter_result_const(
        &mut self,
        dst: u8,
        val_reg: u8,
        done_const: LiteralConst,
    ) -> Result<()> {
        let val_key = self.module.intern_string("value");
        let done_key = self.module.intern_string("done");
        self.pools.object()?;
        let tmpl = self.module.add_obj_template(vec![
            (val_key, LiteralConst::Undefined),
            (done_key, done_const),
        ]);
        self.emit_u16(Opcode::NewObjectWithBuffer, dst, tmpl);
        self.emit(Opcode::PutOwnBySlot, &[dst, 0, val_reg]);
        Ok(())
    }

    /// Emit the outer `{ next, return, throw, [Symbol.asyncIterator] }` AsyncGenerator object.
    pub(crate) fn compile_async_gen_outer(&mut self, driver: u8) -> Result<()> {
        let helpers = self.analysis.async_gen_helpers.unwrap();
        let iter = self.alloc()?;
        let next_k = self.module.intern_string("next");
        let ret_k = self.module.intern_string("return");
        let thr_k = self.module.intern_string("throw");
        self.pools.object()?;
        let tmpl = self.module.add_obj_template(vec![
            (next_k, LiteralConst::Undefined),
            (ret_k, LiteralConst::Undefined),
            (thr_k, LiteralConst::Undefined),
        ]);
        self.emit_u16(Opcode::NewObjectWithBuffer, iter, tmpl);

        // Wrap driver + head-indexed FIFO request queue + awaiting_return flag + head index:
        // `[driver, [], false, 0]` (LLP 0020.004 — O(1) head-indexed queue, zero Array.shift).
        let ag_state = self.alloc()?;
        self.emit_u16(Opcode::NewArray, ag_state, 4);
        let queue = self.alloc()?;
        self.emit_u16(Opcode::NewArray, queue, 0);
        let f_flag = self.alloc()?;
        self.emit(Opcode::LoadFalse, &[f_flag]);
        let zero = self.alloc()?;
        self.emit(Opcode::LoadZero, &[zero]);
        self.emit(Opcode::ArrayPush, &[ag_state, driver]);
        self.emit(Opcode::ArrayPush, &[ag_state, queue]);
        self.emit(Opcode::ArrayPush, &[ag_state, f_flag]);
        self.emit(Opcode::ArrayPush, &[ag_state, zero]);

        let next_fn = self.alloc()?;
        let [a, b] = (self.fn_base + helpers.next).to_le_bytes();
        self.emit(Opcode::NewClosure1, &[next_fn, a, b, ag_state]);
        self.emit(Opcode::PutOwnBySlot, &[iter, 0, next_fn]);

        let ret_fn = self.alloc()?;
        let [a, b] = (self.fn_base + helpers.ret).to_le_bytes();
        self.emit(Opcode::NewClosure1, &[ret_fn, a, b, ag_state]);
        self.emit(Opcode::PutOwnBySlot, &[iter, 1, ret_fn]);

        let thr_fn = self.alloc()?;
        let [a, b] = (self.fn_base + helpers.throw).to_le_bytes();
        self.emit(Opcode::NewClosure1, &[thr_fn, a, b, ag_state]);
        self.emit(Opcode::PutOwnBySlot, &[iter, 2, thr_fn]);

        // iter[Symbol.asyncIterator] = iter_self
        let sym = self.alloc()?;
        self.get_global(sym, "Symbol")?;
        let sym_ai = self.alloc()?;
        self.get_id(sym_ai, sym, "asyncIterator")?;
        let iter_self = self.alloc()?;
        let [a, b] = (self.fn_base + self.analysis.gen_helpers.unwrap().iter_self).to_le_bytes();
        self.emit(Opcode::NewClosure, &[iter_self, a, b, 0]);
        self.emit(Opcode::PutByVal, &[iter, sym_ai, iter_self]);

        let ign = self.alloc()?;
        self.call_builtin(ign, 503, &[iter])?; // SetGeneratorProto
        self.emit(Opcode::Ret, &[iter]);
        Ok(())
    }

    /// Compile the shared `AsyncGenerator` helper functions.
    pub(crate) fn compile_async_gen_helper(&mut self, unit: Unit<'a>) -> Result<()> {
        let ag = self.analysis.async_gen_helpers.unwrap();
        let ah = self.analysis.async_helpers.unwrap();
        match unit {
            Unit::AsyncGenNext | Unit::AsyncGenReturn | Unit::AsyncGenThrow => {
                // fn(val: r0), upval[0] = driver -> AsyncGenRun(driver, val, mode)
                let mode_val = match unit {
                    Unit::AsyncGenNext => 0.0,
                    Unit::AsyncGenThrow => 1.0,
                    Unit::AsyncGenReturn => 2.0,
                    _ => unreachable!(),
                };
                let driver = self.alloc()?;
                self.emit(Opcode::GetUpval, &[driver, 0]);
                let mode = self.alloc()?;
                self.number(mode, mode_val)?;
                let run = self.alloc()?;
                let [a, b] = (self.fn_base + ag.run).to_le_bytes();
                self.emit(Opcode::NewClosure, &[run, a, b, 0]);
                let res = self.alloc()?;
                self.emit(Opcode::Call3, &[res, run, driver, 0, mode]);
                self.emit(Opcode::Ret, &[res]);
            }
            Unit::AsyncGenRun => {
                // fn(ag_state: r0, init_val: r1, init_mode: r2) -> Promise
                // Leaf AsyncAllocPromise + head-indexed queue (0 BoundCallbacks, 0 Array.shift).
                const BUILTIN_ASYNC_ALLOC_PROMISE: u16 = 571;
                let promise = self.alloc()?;
                self.call_builtin(promise, BUILTIN_ASYNC_ALLOC_PROMISE, &[])?;

                let one = self.alloc()?;
                self.number(one, 1.0)?;
                let three = self.alloc()?;
                self.number(three, 3.0)?;
                let queue = self.alloc()?;
                self.emit(Opcode::GetByVal, &[queue, 0, one]);

                let req = self.alloc()?;
                self.emit_u16(Opcode::NewArray, req, 3);
                self.emit(Opcode::ArrayPush, &[req, 2]); // init_mode
                self.emit(Opcode::ArrayPush, &[req, 1]); // init_val
                self.emit(Opcode::ArrayPush, &[req, promise]);
                self.emit(Opcode::ArrayPush, &[queue, req]);

                let qlen = self.alloc()?;
                self.emit(Opcode::GetLength, &[qlen, queue]);
                let head = self.alloc()?;
                self.emit(Opcode::GetByVal, &[head, 0, three]);
                let pending = self.alloc()?;
                self.emit(Opcode::SubN, &[pending, qlen, head]);
                let start_now = self.ir.label();
                self.ir.branch(Opcode::JStrictEq, &[pending, one], start_now);
                self.emit(Opcode::Ret, &[promise]);

                self.ir.bind(start_now);
                let step_cell = self.alloc()?;
                let undef = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undef]);
                self.emit(Opcode::NewCell, &[step_cell, undef]);

                let fulfilled = self.alloc()?;
                let [a, b] = (self.fn_base + ah.fulfilled).to_le_bytes();
                self.emit(Opcode::NewClosure1, &[fulfilled, a, b, step_cell]);
                let rejected = self.alloc()?;
                let [a, b] = (self.fn_base + ah.rejected).to_le_bytes();
                self.emit(Opcode::NewClosure1, &[rejected, a, b, step_cell]);

                let step = self.alloc()?;
                let [a, b] = (self.fn_base + ag.step).to_le_bytes();
                self.emit(Opcode::NewClosure, &[step, a, b, 3]);
                self.emit(Opcode::SetClosureUpval, &[step, 0, 0]); // ag_state
                self.emit(Opcode::SetClosureUpval, &[step, 1, fulfilled]);
                self.emit(Opcode::SetClosureUpval, &[step, 2, rejected]);
                self.emit(Opcode::StoreCell, &[step_cell, step]);

                let ign = self.alloc()?;
                self.emit(Opcode::Call2, &[ign, step, 2, 1]); // step(init_mode, init_val)
                self.emit(Opcode::Ret, &[promise]);
            }
            Unit::AsyncGenExecutor => {
                self.emit(Opcode::RetUndef, &[]);
            }
            Unit::AsyncGenStep => {
                // fn(mode: r0, val: r1), upvals: 0=ag_state([driver, queue, await_ret, head]), 1=fulfilled, 2=rejected
                const BUILTIN_ASYNC_RESOLVE_TRY_FAST: u16 = 572;
                const BUILTIN_ASYNC_REJECT: u16 = 573;
                const BUILTIN_ASYNC_AWAIT_TRY_FAST: u16 = 574;
                let ag_state = self.alloc()?;
                let fulfilled = self.alloc()?;
                let rejected = self.alloc()?;
                self.emit(Opcode::GetUpval, &[ag_state, 0]);
                self.emit(Opcode::GetUpval, &[fulfilled, 1]);
                self.emit(Opcode::GetUpval, &[rejected, 2]);

                let zero = self.alloc()?;
                self.emit(Opcode::LoadZero, &[zero]);
                let one = self.alloc()?;
                self.number(one, 1.0)?;
                let two = self.alloc()?;
                self.number(two, 2.0)?;
                let three = self.alloc()?;
                self.number(three, 3.0)?;
                let undef = self.alloc()?;
                self.emit(Opcode::LoadUndef, &[undef]);
                let driver = self.alloc()?;
                self.emit(Opcode::GetByVal, &[driver, ag_state, zero]);
                let queue = self.alloc()?;
                self.emit(Opcode::GetByVal, &[queue, ag_state, one]);

                let loop_top = self.ir.label();
                let try_start = self.ir.label();
                let try_end = self.ir.label();
                let caught = self.ir.label();
                let do_await = self.ir.label();
                let do_await_ret = self.ir.label();
                let await_try_start = self.ir.label();
                let await_try_end = self.ir.label();
                let await_caught = self.ir.label();
                let not_await_ret = self.ir.label();
                let await_ret_rej = self.ir.label();
                let check_next = self.ir.label();
                let exc = self.alloc()?;
                let await_exc = self.alloc()?;
                let ign = self.alloc()?;

                self.ir.bind(loop_top);
                // If returning from AsyncGeneratorAwaitReturn (done === 3), settle queue[head] directly.
                let ar_flag = self.alloc()?;
                self.emit(Opcode::GetByVal, &[ar_flag, ag_state, two]);
                self.ir.branch(Opcode::JFalse, &[ar_flag], not_await_ret);
                let f_false = self.alloc()?;
                self.emit(Opcode::LoadFalse, &[f_false]);
                self.emit(Opcode::PutByVal, &[ag_state, two, f_false]);
                self.ir.branch(Opcode::JStrictEq, &[0, one], await_ret_rej);
                let ar_res = self.alloc()?;
                self.emit_iter_result_const(ar_res, 1, LiteralConst::Bool(true))?;
                let ar_req = self.emit_ag_dequeue(ag_state, queue, zero, one, three, undef)?;
                let ar_p = self.alloc()?;
                self.emit(Opcode::GetByVal, &[ar_p, ar_req, two]);
                self.call_builtin(ign, BUILTIN_ASYNC_RESOLVE_TRY_FAST, &[ar_p, ar_res])?;
                self.ir.jump(check_next);

                self.ir.bind(await_ret_rej);
                let ar_req2 = self.emit_ag_dequeue(ag_state, queue, zero, one, three, undef)?;
                let ar_p2 = self.alloc()?;
                self.emit(Opcode::GetByVal, &[ar_p2, ar_req2, two]);
                self.call_builtin(ign, BUILTIN_ASYNC_REJECT, &[ar_p2, 1])?;
                self.ir.jump(check_next);

                self.ir.bind(not_await_ret);
                self.ir.bind(try_start);
                let result = self.alloc()?;
                self.emit(Opcode::Call2, &[result, driver, 1, 0]); // driver(val, mode)
                let done = self.alloc()?;
                self.get_id(done, result, "done")?;
                self.ir.branch(Opcode::JStrictEq, &[done, two], do_await);
                self.ir.branch(Opcode::JStrictEq, &[done, three], do_await_ret);

                // Yielded (done === false) or completed (done === true): O(1) dequeue & resolve!
                let req = self.emit_ag_dequeue(ag_state, queue, zero, one, three, undef)?;
                let req_p = self.alloc()?;
                self.emit(Opcode::GetByVal, &[req_p, req, two]);
                self.call_builtin(ign, BUILTIN_ASYNC_RESOLVE_TRY_FAST, &[req_p, result])?;
                self.ir.jump(check_next);

                // AsyncGeneratorAwaitReturn on suspendedStart / completed (done === 3):
                self.ir.bind(do_await_ret);
                let ret_v = self.alloc()?;
                self.get_id(ret_v, result, "value")?;
                let t_true = self.alloc()?;
                self.emit(Opcode::LoadTrue, &[t_true]);
                let ok_r = self.alloc()?;
                self.call_builtin(ok_r, BUILTIN_ASYNC_AWAIT_TRY_FAST, &[ret_v, fulfilled, rejected])?;
                let ret_slow = self.ir.label();
                self.ir.branch(Opcode::JFalse, &[ok_r], ret_slow);
                self.emit(Opcode::PutByVal, &[ag_state, two, t_true]);
                self.emit(Opcode::RetUndef, &[]);
                self.ir.bind(ret_slow);
                let promise_r = self.alloc()?;
                self.get_global(promise_r, "Promise")?;
                let p_resolve_r = self.alloc()?;
                self.get_id(p_resolve_r, promise_r, "resolve")?;
                let wrapped_r = self.alloc()?;
                self.call_registers(wrapped_r, p_resolve_r, Some(promise_r), &[ret_v])?;
                self.emit(Opcode::PutByVal, &[ag_state, two, t_true]);
                let then_r = self.alloc()?;
                self.get_id(then_r, wrapped_r, "then")?;
                self.call_registers(ign, then_r, Some(wrapped_r), &[fulfilled, rejected])?;
                self.emit(Opcode::RetUndef, &[]);

                // Suspended on internal `await` (done === 2):
                self.ir.bind(do_await);
                self.ir.bind(await_try_start);
                let val = self.alloc()?;
                self.get_id(val, result, "value")?;
                let ok_a = self.alloc()?;
                self.call_builtin(ok_a, BUILTIN_ASYNC_AWAIT_TRY_FAST, &[val, fulfilled, rejected])?;
                let await_done = self.ir.label();
                self.ir.branch(Opcode::JTrue, &[ok_a], await_done);
                let promise = self.alloc()?;
                self.get_global(promise, "Promise")?;
                let p_resolve = self.alloc()?;
                self.get_id(p_resolve, promise, "resolve")?;
                let wrapped = self.alloc()?;
                self.call_registers(wrapped, p_resolve, Some(promise), &[val])?;
                let then_fn = self.alloc()?;
                self.get_id(then_fn, wrapped, "then")?;
                self.call_registers(ign, then_fn, Some(wrapped), &[fulfilled, rejected])?;
                self.ir.bind(await_done);
                self.emit(Opcode::RetUndef, &[]);
                self.ir.bind(await_try_end);
                self.ir.bind(await_caught);
                self.ir.handler(await_try_start, await_try_end, await_caught, await_exc);
                self.mov(0, one);
                self.mov(1, await_exc);
                self.ir.jump(loop_top);
                self.ir.bind(try_end);

                self.ir.bind(caught);
                self.ir.handler(try_start, try_end, caught, exc);
                let f_clr = self.alloc()?;
                self.emit(Opcode::LoadFalse, &[f_clr]);
                self.emit(Opcode::PutByVal, &[ag_state, two, f_clr]);
                let req2 = self.emit_ag_dequeue(ag_state, queue, zero, one, three, undef)?;
                let req_p2 = self.alloc()?;
                self.emit(Opcode::GetByVal, &[req_p2, req2, two]);
                self.call_builtin(ign, BUILTIN_ASYNC_REJECT, &[req_p2, exc])?;

                self.ir.bind(check_next);
                let cur_head = self.alloc()?;
                self.emit(Opcode::GetByVal, &[cur_head, ag_state, three]);
                let qlen = self.alloc()?;
                self.emit(Opcode::GetLength, &[qlen, queue]);
                let has_more = self.ir.label();
                self.ir.branch(Opcode::JStrictNeq, &[cur_head, qlen], has_more);
                self.emit(Opcode::RetUndef, &[]);
                self.ir.bind(has_more);
                let next_req = self.alloc()?;
                self.emit(Opcode::GetByVal, &[next_req, queue, cur_head]);
                self.emit(Opcode::GetByVal, &[0, next_req, zero]); // next mode
                self.emit(Opcode::GetByVal, &[1, next_req, one]);  // next val
                self.ir.jump(loop_top);
            }
            _ => unreachable!(),
        }
        Ok(())
    }

    /// Emit O(1) head-indexed FIFO dequeue from `queue` (`ag_state[3] = head`), clearing the
    /// dequeued slot for GC and resetting `queue.length = 0; head = 0` when drained (`LLP 0020.004`).
    fn emit_ag_dequeue(
        &mut self,
        ag_state: u8,
        queue: u8,
        zero: u8,
        one: u8,
        three: u8,
        undef: u8,
    ) -> Result<u8> {
        let req = self.alloc()?;
        let mark = self.mark();
        let head = self.alloc()?;
        self.emit(Opcode::GetByVal, &[head, ag_state, three]);
        self.emit(Opcode::GetByVal, &[req, queue, head]);
        self.emit(Opcode::PutByVal, &[queue, head, undef]);
        self.emit(Opcode::AddN, &[head, head, one]);
        let qlen = self.alloc()?;
        self.emit(Opcode::GetLength, &[qlen, queue]);
        let keep = self.ir.label();
        self.ir.branch(Opcode::JStrictNeq, &[head, qlen], keep);
        self.put_id(queue, "length", zero)?;
        self.mov(head, zero);
        self.ir.bind(keep);
        self.emit(Opcode::PutByVal, &[ag_state, three, head]);
        self.release(mark);
        Ok(req)
    }

    /// Direct AST/IR lowering of `for await (lhs of iterable)` inside async / async-generator functions.
    pub(crate) fn for_await(&mut self, statement: &ForOfStatement<'a>) -> Result<()> {
        if !self.is_resumable() {
            return Err(CompileError::new(
                "for await is only valid inside async functions or async generators",
            ));
        }
        let spill_mark = self.spill_mark();
        let mark = self.mark();
        if let Some(scope) = statement.scope_id.get() {
            self.enter_scope(scope)?;
        }
        let iterable = self.expr(&statement.right)?;
        let (iterator, next, done, from_sync) = self.open_async_iterator(iterable)?;
        let iter_s = self.spill(iterator)?;
        let next_s = self.spill(next)?;
        let done_s = self.spill(done)?;
        let sync_s = self.spill(from_sync)?;

        let try_start = self.ir.label();
        let top = self.ir.label();
        let try_end = self.ir.label();
        let exceptional = self.ir.label();
        let normal = self.ir.label();
        let final_entry = self.ir.label();
        let end = self.ir.label();

        let exception = self.alloc()?;
        let kind = self.alloc()?;
        let saved_val = self.alloc()?;
        let kind_slot = self.alloc_spill_slot();
        let value_slot = self.alloc_spill_slot();

        let depth_before = self.finalizers.len();
        self.finalizers.push(Finally {
            entry: final_entry,
            kind,
            value: saved_val,
            kind_slot: Some(kind_slot),
            value_slot: Some(value_slot),
            actions: Vec::new(),
        });
        let depth_after = self.finalizers.len();
        let labels = std::mem::take(&mut self.pending_labels);
        self.controls.push(Control {
            labels,
            break_to: end,
            continue_to: Some(top),
            break_finally_depth: depth_before,
            continue_finally_depth: depth_after,
            unlabeled_break: true,
        });

        self.ir.bind(try_start);
        self.ir.bind(top);
        let step_mark = self.mark();
        let value = self.alloc()?;

        // Mark done = true while awaiting next() and reading .done / .value.
        let t_flag = self.alloc()?;
        self.emit(Opcode::LoadTrue, &[t_flag]);
        self.store_spill(done_s, t_flag)?;

        let cur_iter = self.alloc()?;
        let cur_next = self.alloc()?;
        self.load_spill(cur_iter, iter_s)?;
        self.load_spill(cur_next, next_s)?;
        let raw_result = self.alloc()?;
        self.call_registers(raw_result, cur_next, Some(cur_iter), &[])?;
        let result = self.alloc()?;
        self.emit_suspend_reg_mode(raw_result, result, statement.span.start, true)?;
        self.require_object(result, "Iterator result is not an object")?;
        let is_done = self.alloc()?;
        self.get_id(is_done, result, "done")?;
        self.ir.branch(Opcode::JTrue, &[is_done], normal);
        let raw_val = self.alloc()?;
        self.get_id(raw_val, result, "value")?;

        // Mark done = false BEFORE unwrapping sync-iterator value so rejected promises
        // trigger AsyncIteratorClose(syncIterator) per ES2024 AsyncFromSyncIteratorContinuation!
        let f_flag = self.alloc()?;
        self.emit(Opcode::LoadFalse, &[f_flag]);
        self.store_spill(done_s, f_flag)?;

        // For sync-to-async fallback iterators, await each yielded value per ES2024 7.4.4.
        let is_sync = self.alloc()?;
        self.load_spill(is_sync, sync_s)?;
        let skip_await_val = self.ir.label();
        let val_ready = self.ir.label();
        self.ir.branch(Opcode::JFalse, &[is_sync], skip_await_val);
        self.emit_suspend_reg_mode(raw_val, value, statement.span.start, true)?;
        self.ir.jump(val_ready);
        self.ir.bind(skip_await_val);
        self.mov(value, raw_val);
        self.ir.bind(val_ready);

        match &statement.left {
            ForStatementLeft::VariableDeclaration(d) => {
                if let Some(scope) = statement.scope_id.get() {
                    self.enter_scope(scope)?;
                }
                self.bind_pattern(&d.declarations[0].id, value)?;
            }
            target => self.assign_pattern(target.to_assignment_target(), value)?,
        }
        self.release(step_mark);
        self.stmt(&statement.body)?;
        self.ir.jump(top);
        self.ir.bind(try_end);

        // Exceptional completion
        self.ir.bind(exceptional);
        self.ir.handler(try_start, try_end, exceptional, exception);
        self.store_spill(value_slot, exception)?;
        let tmp = self.alloc()?;
        self.number(tmp, -1.0)?;
        self.store_spill(kind_slot, tmp)?;
        self.ir.jump(final_entry);

        // Normal exhaustion
        self.ir.bind(normal);
        let tmp2 = self.alloc()?;
        self.number(tmp2, 0.0)?;
        self.store_spill(kind_slot, tmp2)?;
        self.ir.jump(final_entry);

        // AsyncIteratorClose pad
        self.ir.bind(final_entry);
        self.controls.pop();
        let context = self.finalizers.pop().unwrap();
        let close_iter = self.alloc()?;
        let close_done = self.alloc()?;
        self.load_spill(close_iter, iter_s)?;
        self.load_spill(close_done, done_s)?;
        let kind_val = self.alloc()?;
        self.load_spill(kind_val, kind_slot)?;

        let tag = self.alloc()?;
        let on_throw = self.ir.label();
        self.number(tag, -1.0)?;
        self.ir.branch(Opcode::JStrictEq, &[kind_val, tag], on_throw);

        self.async_iterator_close(close_iter, close_done, false, statement.span.start)?;
        let action_labels = context
            .actions
            .iter()
            .map(|_| self.ir.label())
            .collect::<Vec<_>>();
        for (index, &label) in action_labels.iter().enumerate() {
            self.number(tag, (index + 1) as f64)?;
            self.ir.branch(Opcode::JStrictEq, &[kind_val, tag], label);
        }
        self.ir.jump(end);

        self.ir.bind(on_throw);
        self.async_iterator_close(close_iter, close_done, true, statement.span.start)?;
        let rethrow = self.alloc()?;
        self.load_spill(rethrow, value_slot)?;
        self.emit(Opcode::Throw, &[rethrow]);

        for (action, label) in context.actions.into_iter().zip(action_labels) {
            self.ir.bind(label);
            let sv = self.alloc()?;
            self.load_spill(sv, value_slot)?;
            self.abrupt(action, Some(sv))?;
        }

        self.ir.bind(end);
        self.release(mark);
        self.release_spill(spill_mark);
        Ok(())
    }

    fn open_async_iterator(&mut self, iterable: u8) -> Result<(u8, u8, u8, u8)> {
        let iterator = self.alloc()?;
        let next = self.alloc()?;
        let done = self.alloc()?;
        let from_sync = self.alloc()?;

        let mark = self.mark();
        let undef = self.alloc()?;
        let null = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undef]);
        self.emit(Opcode::LoadNull, &[null]);

        let sym = self.alloc()?;
        self.get_global(sym, "Symbol")?;
        let sym_ai = self.alloc()?;
        self.get_id(sym_ai, sym, "asyncIterator")?;
        let method = self.alloc()?;
        self.emit(Opcode::GetByVal, &[method, iterable, sym_ai]);

        let try_sync = self.ir.label();
        let have_method = self.ir.label();
        self.ir.branch(Opcode::JStrictEq, &[method, undef], try_sync);
        self.ir.branch(Opcode::JStrictEq, &[method, null], try_sync);
        self.emit(Opcode::LoadFalse, &[from_sync]);
        self.ir.jump(have_method);

        self.ir.bind(try_sync);
        let sym_it = self.alloc()?;
        self.get_id(sym_it, sym, "iterator")?;
        self.emit(Opcode::GetByVal, &[method, iterable, sym_it]);
        self.emit(Opcode::LoadTrue, &[from_sync]);

        self.ir.bind(have_method);
        self.call_registers(iterator, method, Some(iterable), &[])?;
        self.require_object(iterator, "Async iterator must return an object")?;
        self.get_id(next, iterator, "next")?;
        self.emit(Opcode::LoadTrue, &[done]);
        self.release(mark);
        Ok((iterator, next, done, from_sync))
    }

    fn async_iterator_close(
        &mut self,
        iterator: u8,
        done: u8,
        suppress_errors: bool,
        span_start: u32,
    ) -> Result<()> {
        let mark = self.mark();
        let skip = self.ir.label();
        self.ir.branch(Opcode::JTrue, &[done], skip);

        let try_start = self.ir.label();
        let try_end = self.ir.label();
        let caught = self.ir.label();
        let exc = self.alloc()?;

        if suppress_errors {
            self.ir.bind(try_start);
        }
        let close_fn = self.alloc()?;
        self.get_id(close_fn, iterator, "return")?;
        let undef = self.alloc()?;
        let null = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undef]);
        self.emit(Opcode::LoadNull, &[null]);
        self.ir.branch(Opcode::JStrictEq, &[close_fn, undef], skip);
        self.ir.branch(Opcode::JStrictEq, &[close_fn, null], skip);
        let raw_closed = self.alloc()?;
        self.call_registers(raw_closed, close_fn, Some(iterator), &[])?;
        let closed = self.alloc()?;
        self.emit_suspend_reg_mode(raw_closed, closed, span_start, true)?;
        if !suppress_errors {
            self.require_object(closed, "Iterator return result is not an object")?;
        }
        if suppress_errors {
            self.ir.bind(try_end);
            self.ir.jump(skip);
            self.ir.bind(caught);
            self.ir.handler(try_start, try_end, caught, exc);
        }
        self.ir.bind(skip);
        self.release(mark);
        Ok(())
    }

    /// Low-level generator suspension used by `yield*`: yields `val` and returns the raw
    /// resumed `(input, mode)` pair without immediately throwing or returning, so `yield*`
    /// can forward `.throw()` and `.return()` to the delegated inner iterator per ES2024 15.5.5.
    fn emit_yield_raw(
        &mut self,
        val: u8,
        out_input: u8,
        out_mode: u8,
        span_start: u32,
        is_async_gen: bool,
    ) -> Result<()> {
        let (outer_id, kind) = {
            let Some(r) = self.resumable.as_ref() else {
                return Err(CompileError::new("yield* outside generator"));
            };
            (r.outer_id, r.kind)
        };
        let mark = self.mark();
        let prev_span = self.ir.set_span(Some(span_start));

        let yield_val = if is_async_gen {
            let awaited = self.alloc()?;
            self.emit_suspend_reg_mode(val, awaited, span_start, true)?;
            awaited
        } else {
            val
        };

        let resume_label = self.ir.label();
        let state_num = {
            let r = self.resumable.as_mut().unwrap();
            let num = (r.resume_points.len() as i32) + 1;
            r.resume_points.push((num, resume_label));
            num
        };
        let st = self.alloc()?;
        self.number(st, state_num as f64)?;
        self.store_synth(crate::scope::SynthId::ResumableState(outer_id), st)?;
        let res = self.alloc()?;
        self.emit_iter_result_const(res, yield_val, LiteralConst::Bool(false))?;
        self.emit(Opcode::Ret, &[res]);

        self.ir.bind(resume_label);
        if kind == crate::scope::ResumableKind::Generator {
            let tag = self.alloc()?;
            self.number(tag, -2.0)?;
            self.store_synth(crate::scope::SynthId::ResumableState(outer_id), tag)?;
        }
        // r0 = input, r1 = mode (0/undef = next, 1 = throw, 2 = return)
        self.mov(out_input, 0);
        self.mov(out_mode, 1);
        self.emit(Opcode::LoadZero, &[1]);
        self.ir.set_span(prev_span);
        self.release(mark);
        Ok(())
    }

    /// Lower ES2024 `yield* expr` for both synchronous `function*` and `async function*`.
    pub(crate) fn emit_yield_star(
        &mut self,
        arg: &Expression<'a>,
        dst: u8,
        span_start: u32,
    ) -> Result<()> {
        let kind = self
            .resumable
            .as_ref()
            .map(|r| r.kind)
            .ok_or_else(|| CompileError::new("yield* outside generator"))?;
        if !matches!(
            kind,
            crate::scope::ResumableKind::Generator | crate::scope::ResumableKind::AsyncGenerator
        ) {
            return Err(CompileError::new("yield* outside generator"));
        }
        let is_async_gen = kind == crate::scope::ResumableKind::AsyncGenerator;
        let spill_mark = self.spill_mark();
        let mark = self.mark();

        let iterable = self.alloc()?;
        self.expr_into(arg, iterable)?;

        let iter_s = self.alloc_spill_slot();
        let next_s = self.alloc_spill_slot();
        let sync_s = self.alloc_spill_slot();
        let rec_val_s = self.alloc_spill_slot();
        let rec_mode_s = self.alloc_spill_slot();

        if is_async_gen {
            let (iterator, next, _done, from_sync) = self.open_async_iterator(iterable)?;
            self.store_spill(iter_s, iterator)?;
            self.store_spill(next_s, next)?;
            self.store_spill(sync_s, from_sync)?;
        } else {
            let (iterator, next, _done) = self.open_iterator(iterable)?;
            self.store_spill(iter_s, iterator)?;
            self.store_spill(next_s, next)?;
            let f_false = self.alloc()?;
            self.emit(Opcode::LoadFalse, &[f_false]);
            self.store_spill(sync_s, f_false)?;
        }

        let init_val = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[init_val]);
        self.store_spill(rec_val_s, init_val)?;
        let init_mode = self.alloc()?;
        self.emit(Opcode::LoadZero, &[init_mode]);
        self.store_spill(rec_mode_s, init_mode)?;
        self.release(mark);

        let loop_head = self.ir.label();
        let do_throw = self.ir.label();
        let do_return = self.ir.label();
        let check_result = self.ir.label();
        let done_label = self.ir.label();

        // Spill slot for inner iterator result when converging from next / throw paths.
        let inner_res_s = self.alloc_spill_slot();

        self.ir.bind(loop_head);
        let step_mark = self.mark();
        let mode = self.alloc()?;
        self.load_spill(mode, rec_mode_s)?;
        let tag = self.alloc()?;
        self.number(tag, 1.0)?;
        self.ir.branch(Opcode::JStrictEq, &[mode, tag], do_throw);
        self.number(tag, 2.0)?;
        self.ir.branch(Opcode::JStrictEq, &[mode, tag], do_return);

        // Normal path: innerResult = iterator.next(received)
        {
            let cur_iter = self.alloc()?;
            let cur_next = self.alloc()?;
            let cur_val = self.alloc()?;
            self.load_spill(cur_iter, iter_s)?;
            self.load_spill(cur_next, next_s)?;
            self.load_spill(cur_val, rec_val_s)?;
            let raw_res = self.alloc()?;
            self.call_registers(raw_res, cur_next, Some(cur_iter), &[cur_val])?;
            let res = if is_async_gen {
                let awaited = self.alloc()?;
                self.emit_suspend_reg_mode(raw_res, awaited, span_start, true)?;
                awaited
            } else {
                raw_res
            };
            self.store_spill(inner_res_s, res)?;
            self.ir.jump(check_result);
        }

        // Throw path: forward .throw(received) to inner iterator
        self.ir.bind(do_throw);
        {
            let t_mark = self.mark();
            let cur_iter = self.alloc()?;
            self.load_spill(cur_iter, iter_s)?;
            let throw_fn = self.alloc()?;
            self.get_id(throw_fn, cur_iter, "throw")?;
            let undef = self.alloc()?;
            let null = self.alloc()?;
            self.emit(Opcode::LoadUndef, &[undef]);
            self.emit(Opcode::LoadNull, &[null]);
            let no_throw = self.ir.label();
            self.ir.branch(Opcode::JStrictEq, &[throw_fn, undef], no_throw);
            self.ir.branch(Opcode::JStrictEq, &[throw_fn, null], no_throw);

            let cur_val = self.alloc()?;
            self.load_spill(cur_val, rec_val_s)?;
            let raw_res = self.alloc()?;
            self.call_registers(raw_res, throw_fn, Some(cur_iter), &[cur_val])?;
            let res = if is_async_gen {
                let awaited = self.alloc()?;
                self.emit_suspend_reg_mode(raw_res, awaited, span_start, true)?;
                awaited
            } else {
                raw_res
            };
            self.store_spill(inner_res_s, res)?;
            self.ir.jump(check_result);

            // Inner iterator lacks `throw`: close it cleanly if `return` exists, then throw TypeError.
            self.ir.bind(no_throw);
            let close_iter = self.alloc()?;
            self.load_spill(close_iter, iter_s)?;
            let f_done = self.alloc()?;
            self.emit(Opcode::LoadFalse, &[f_done]);
            if is_async_gen {
                self.async_iterator_close(close_iter, f_done, false, span_start)?;
            } else {
                self.iterator_close(close_iter, f_done, false)?;
            }
            self.throw_error(
                "TypeError",
                "The iterator does not provide a 'throw' method",
            )?;
            self.release(t_mark);
        }

        // Return path: forward .return(received) to inner iterator
        self.ir.bind(do_return);
        {
            let r_mark = self.mark();
            let cur_iter = self.alloc()?;
            self.load_spill(cur_iter, iter_s)?;
            let ret_fn = self.alloc()?;
            self.get_id(ret_fn, cur_iter, "return")?;
            let undef = self.alloc()?;
            let null = self.alloc()?;
            self.emit(Opcode::LoadUndef, &[undef]);
            self.emit(Opcode::LoadNull, &[null]);
            let no_ret = self.ir.label();
            self.ir.branch(Opcode::JStrictEq, &[ret_fn, undef], no_ret);
            self.ir.branch(Opcode::JStrictEq, &[ret_fn, null], no_ret);

            let cur_val = self.alloc()?;
            self.load_spill(cur_val, rec_val_s)?;
            let raw_res = self.alloc()?;
            self.call_registers(raw_res, ret_fn, Some(cur_iter), &[cur_val])?;
            let res = if is_async_gen {
                let awaited = self.alloc()?;
                self.emit_suspend_reg_mode(raw_res, awaited, span_start, true)?;
                awaited
            } else {
                raw_res
            };
            self.require_object(res, "Iterator result is not an object")?;
            let is_done = self.alloc()?;
            self.get_id(is_done, res, "done")?;
            let ret_not_done = self.ir.label();
            self.ir.branch(Opcode::JFalse, &[is_done], ret_not_done);
            let ret_val = self.alloc()?;
            self.get_id(ret_val, res, "value")?;
            if is_async_gen {
                let is_sync = self.alloc()?;
                self.load_spill(is_sync, sync_s)?;
                let skip_u = self.ir.label();
                self.ir.branch(Opcode::JFalse, &[is_sync], skip_u);
                let unw = self.alloc()?;
                self.emit_suspend_reg_mode(ret_val, unw, span_start, true)?;
                self.mov(ret_val, unw);
                self.ir.bind(skip_u);
            }
            self.abrupt(crate::lower::Abrupt::Return, Some(ret_val))?;

            // Inner `return()` returned `{ done: false, value }` (e.g., yield inside inner finally):
            // yield that value and continue delegating!
            self.ir.bind(ret_not_done);
            let y_val = self.alloc()?;
            self.get_id(y_val, res, "value")?;
            if is_async_gen {
                let is_sync = self.alloc()?;
                self.load_spill(is_sync, sync_s)?;
                let skip_u = self.ir.label();
                self.ir.branch(Opcode::JFalse, &[is_sync], skip_u);
                let unw = self.alloc()?;
                self.emit_suspend_reg_mode(y_val, unw, span_start, true)?;
                self.mov(y_val, unw);
                self.ir.bind(skip_u);
            }
            let next_in = self.alloc()?;
            let next_mode = self.alloc()?;
            self.emit_yield_raw(y_val, next_in, next_mode, span_start, false)?;
            self.store_spill(rec_val_s, next_in)?;
            self.store_spill(rec_mode_s, next_mode)?;
            self.ir.jump(loop_head);

            self.ir.bind(no_ret);
            let cur_val2 = self.alloc()?;
            self.load_spill(cur_val2, rec_val_s)?;
            let final_ret = if is_async_gen {
                let awaited = self.alloc()?;
                self.emit_suspend_reg_mode(cur_val2, awaited, span_start, true)?;
                awaited
            } else {
                cur_val2
            };
            self.abrupt(crate::lower::Abrupt::Return, Some(final_ret))?;
            self.release(r_mark);
        }

        // Common check for next / throw inner result
        self.ir.bind(check_result);
        {
            let c_mark = self.mark();
            let res = self.alloc()?;
            self.load_spill(res, inner_res_s)?;
            self.require_object(res, "Iterator result is not an object")?;
            let is_done = self.alloc()?;
            self.get_id(is_done, res, "done")?;
            let not_done = self.ir.label();
            self.ir.branch(Opcode::JFalse, &[is_done], not_done);
            self.get_id(dst, res, "value")?;
            if is_async_gen {
                let is_sync = self.alloc()?;
                self.load_spill(is_sync, sync_s)?;
                let skip_u = self.ir.label();
                self.ir.branch(Opcode::JFalse, &[is_sync], skip_u);
                let unw = self.alloc()?;
                self.emit_suspend_reg_mode(dst, unw, span_start, true)?;
                self.mov(dst, unw);
                self.ir.bind(skip_u);
            }
            self.ir.jump(done_label);

            self.ir.bind(not_done);
            let y_val = self.alloc()?;
            self.get_id(y_val, res, "value")?;
            if is_async_gen {
                let is_sync = self.alloc()?;
                self.load_spill(is_sync, sync_s)?;
                let skip_u = self.ir.label();
                self.ir.branch(Opcode::JFalse, &[is_sync], skip_u);
                let t_start = self.ir.label();
                let t_end = self.ir.label();
                let t_catch = self.ir.label();
                let t_exc = self.alloc()?;
                self.ir.bind(t_start);
                let unw = self.alloc()?;
                self.emit_suspend_reg_mode(y_val, unw, span_start, true)?;
                self.mov(y_val, unw);
                self.ir.bind(t_end);
                self.ir.jump(skip_u);
                self.ir.bind(t_catch);
                self.ir.handler(t_start, t_end, t_catch, t_exc);
                let exc_slot = self.spill(t_exc)?;
                let ci = self.alloc()?;
                self.load_spill(ci, iter_s)?;
                let f_done = self.alloc()?;
                self.emit(Opcode::LoadFalse, &[f_done]);
                self.async_iterator_close(ci, f_done, true, span_start)?;
                let rethrow = self.alloc()?;
                self.load_spill(rethrow, exc_slot)?;
                self.emit(Opcode::Throw, &[rethrow]);
                self.ir.bind(skip_u);
            }
            let next_in = self.alloc()?;
            let next_mode = self.alloc()?;
            self.emit_yield_raw(y_val, next_in, next_mode, span_start, false)?;
            self.store_spill(rec_val_s, next_in)?;
            self.store_spill(rec_mode_s, next_mode)?;
            self.ir.jump(loop_head);
            self.release(c_mark);
        }

        self.ir.bind(done_label);
        self.release(step_mark);
        self.release_spill(spill_mark);
        Ok(())
    }
}
