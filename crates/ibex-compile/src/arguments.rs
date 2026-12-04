//! Direct AST/IR lowering for implicit `arguments` bindings without source rewrites.
//!
//! @ref LLP 0005.003#step-1--reverse-pipeline-direct-lowering-green-at-every-step — AST-direct arguments capture

use ibex_bc::Opcode;

use crate::{
    Result,
    lower::Lower,
    scope::{SynthId, Unit},
};

impl<'a> Lower<'_, '_, 'a> {
    /// Allocate the module-wide `[callee, args_arr, prepare_fn]` side-channel in the root frame.
    pub(crate) fn init_args_state(&mut self) -> Result<()> {
        if self.analysis.shared_args_state {
            return Ok(());
        }
        let Some(&state_reg) = self.synth_locals.get(&SynthId::ArgsState) else {
            return Ok(());
        };
        let prep_id = self.analysis.args_prepare_fn.expect("missing ArgsPrepare");
        let mark = self.mark();
        self.emit_u16(Opcode::NewArray, state_reg, 3);
        let tmp = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[tmp]);
        self.emit(Opcode::ArrayPush, &[state_reg, tmp]);
        self.emit(Opcode::ArrayPush, &[state_reg, tmp]);
        self.closure(tmp, prep_id)?;
        self.emit(Opcode::ArrayPush, &[state_reg, tmp]);
        self.release(mark);
        Ok(())
    }

    /// Populate `SynthId::FnArguments(self.id)` at function entry before default initializers run.
    pub(crate) fn init_fn_arguments(&mut self, unit: Unit<'a>) -> Result<()> {
        if !self.analysis.fns_using_arguments.contains(&self.id) {
            return Ok(());
        }
        let mark = self.mark();
        let state = self.synth_reg(SynthId::ArgsState)?;
        let self_fn = self.alloc()?;
        self.load_synth(self_fn, SynthId::SelfClosure(self.id))?;
        let zero = self.alloc()?;
        self.number(zero, 0.0)?;
        let one = self.alloc()?;
        self.number(one, 1.0)?;
        let cur_callee = self.alloc()?;
        self.emit(Opcode::GetByVal, &[cur_callee, state, zero]);

        let args_reg = self.alloc()?;
        let fallback = self.ir.label();
        let done = self.ir.label();
        self.ir
            .branch(Opcode::JStrictNeq, &[cur_callee, self_fn], fallback);

        // Matched caller-provided arguments list.
        self.emit(Opcode::GetByVal, &[args_reg, state, one]);
        let undef = self.alloc()?;
        self.emit(Opcode::LoadUndef, &[undef]);
        self.emit(Opcode::PutByVal, &[state, zero, undef]);
        self.emit(Opcode::PutByVal, &[state, one, undef]);
        self.ir.jump(done);

        // Fallback when invoked from native/host/cross-module code without caller side-channel.
        // Use true VM `CallFrame::argc` (`BUILTIN_CALL_ARGC`) so cross-module `arguments.length`
        // accurately reflects actual arguments passed (LLP 0010).
        self.ir.bind(fallback);
        self.needs_argc = true;
        let param_count = unit.params().map_or(0, |p| p.items.len());
        let argc_reg = self.alloc()?;
        self.call_builtin(argc_reg, crate::class::BUILTIN_CALL_ARGC, &[])?;
        self.emit_u16(Opcode::NewArray, args_reg, param_count as u16);
        let idx_reg = self.alloc()?;
        for index in 0..param_count {
            self.number(idx_reg, (index + 1) as f64)?;
            self.ir.branch(Opcode::JLess, &[argc_reg, idx_reg], done);
            self.emit(Opcode::ArrayPush, &[args_reg, index as u8]);
        }

        self.ir.bind(done);
        let tag_tmp = self.alloc()?;
        self.call_builtin(tag_tmp, 502, &[args_reg])?;
        self.store_synth(SynthId::FnArguments(self.id), args_reg)?;
        self.release(mark);
        Ok(())
    }

    fn copy_array_like(&mut self, dst: u8, list: u8) -> Result<()> {
        let mark = self.mark();
        self.emit_u16(Opcode::NewArray, dst, 0);
        let end = self.ir.label();
        self.branch_nullish(list, end)?;
        let len = self.alloc()?;
        self.emit(Opcode::GetLength, &[len, list]);
        let idx = self.alloc()?;
        self.number(idx, 0.0)?;
        let body = self.ir.label();
        self.ir.branch(Opcode::JLess, &[idx, len], body);
        self.ir.jump(end);
        self.ir.bind(body);
        let item = self.alloc()?;
        self.emit(Opcode::GetByVal, &[item, list, idx]);
        self.emit(Opcode::ArrayPush, &[dst, item]);
        self.emit(Opcode::AddI8N, &[idx, idx, 1]);
        self.ir.branch(Opcode::JLess, &[idx, len], body);
        self.ir.bind(end);
        self.release(mark);
        Ok(())
    }

    /// Compile the synthesized `ArgsPrepare(state, callee, receiver, args_arr) -> [prev_c, prev_a]` helper.
    pub(crate) fn compile_args_prepare(&mut self) -> Result<()> {
        let state = 0u8;
        let callee = 1u8;
        let receiver = 2u8;
        let args_arr = 3u8;

        let zero = self.alloc()?;
        self.number(zero, 0.0)?;
        let one = self.alloc()?;
        self.number(one, 1.0)?;
        let two = self.alloc()?;
        self.number(two, 2.0)?;

        let prev = self.alloc()?;
        self.emit_u16(Opcode::NewArray, prev, 2);
        let tmp = self.alloc()?;
        self.emit(Opcode::GetByVal, &[tmp, state, zero]);
        self.emit(Opcode::ArrayPush, &[prev, tmp]);
        self.emit(Opcode::GetByVal, &[tmp, state, one]);
        self.emit(Opcode::ArrayPush, &[prev, tmp]);

        let check_apply = self.ir.label();
        let check_reflect = self.ir.label();
        let default_case = self.ir.label();

        // 1. Check `callee === Function.prototype.call`
        let fn_ctor = self.alloc()?;
        self.get_global(fn_ctor, "Function")?;
        let fn_proto = self.alloc()?;
        self.get_id(fn_proto, fn_ctor, "prototype")?;
        let target = self.alloc()?;
        self.get_id(target, fn_proto, "call")?;
        self.ir
            .branch(Opcode::JStrictNeq, &[callee, target], check_apply);

        self.emit(Opcode::PutByVal, &[state, zero, receiver]);
        let rest = self.alloc()?;
        self.emit_u16(Opcode::NewArray, rest, 0);
        let len = self.alloc()?;
        self.emit(Opcode::GetLength, &[len, args_arr]);
        let idx = self.alloc()?;
        self.number(idx, 1.0)?;
        let slice_body = self.ir.label();
        let slice_end = self.ir.label();
        self.ir.branch(Opcode::JLessN, &[idx, len], slice_body);
        self.ir.jump(slice_end);
        self.ir.bind(slice_body);
        self.emit(Opcode::GetByVal, &[tmp, args_arr, idx]);
        self.emit(Opcode::ArrayPush, &[rest, tmp]);
        self.ir
            .branch(Opcode::IncAndJLessN, &[idx, len], slice_body);
        self.ir.bind(slice_end);
        self.emit(Opcode::PutByVal, &[state, one, rest]);
        self.emit(Opcode::Ret, &[prev]);

        // 2. Check `callee === Function.prototype.apply`
        self.ir.bind(check_apply);
        self.get_id(target, fn_proto, "apply")?;
        self.ir
            .branch(Opcode::JStrictNeq, &[callee, target], check_reflect);
        self.emit(Opcode::PutByVal, &[state, zero, receiver]);
        let list = self.alloc()?;
        self.emit(Opcode::GetByVal, &[list, args_arr, one]);
        let copied = self.alloc()?;
        self.copy_array_like(copied, list)?;
        self.emit(Opcode::PutByVal, &[state, one, copied]);
        self.emit(Opcode::Ret, &[prev]);

        // 3. Check `callee === Reflect.apply`
        self.ir.bind(check_reflect);
        let reflect = self.alloc()?;
        self.get_global(reflect, "Reflect")?;
        self.get_id(target, reflect, "apply")?;
        self.ir
            .branch(Opcode::JStrictNeq, &[callee, target], default_case);
        self.emit(Opcode::GetByVal, &[tmp, args_arr, zero]);
        self.emit(Opcode::PutByVal, &[state, zero, tmp]);
        self.emit(Opcode::GetByVal, &[list, args_arr, two]);
        self.copy_array_like(copied, list)?;
        self.emit(Opcode::PutByVal, &[state, one, copied]);
        self.emit(Opcode::Ret, &[prev]);

        // 4. Ordinary call
        self.ir.bind(default_case);
        self.emit(Opcode::PutByVal, &[state, zero, callee]);
        self.emit(Opcode::PutByVal, &[state, one, args_arr]);
        self.emit(Opcode::Ret, &[prev]);
        Ok(())
    }

    /// Execute an already-prepared call window `base` (`base=callee, base+1=this, base+2..=args`)
    /// with `ArgsState` side-channel tracking, without adding any extra frame on the JS call stack.
    pub(crate) fn emit_tracked_call_window(
        &mut self,
        dst: u8,
        base: u8,
        argc: usize,
        construct: bool,
    ) -> Result<()> {
        let mark = self.mark();
        let state = self.synth_reg(SynthId::ArgsState)?;
        let zero = self.alloc()?;
        self.number(zero, 0.0)?;
        let one = self.alloc()?;
        self.number(one, 1.0)?;

        let args_arr = self.alloc()?;
        self.emit_u16(Opcode::NewArray, args_arr, argc as u16);
        for i in 0..argc {
            self.emit(Opcode::ArrayPush, &[args_arr, base + 2 + i as u8]);
        }

        let prev = self.alloc()?;
        if construct {
            self.emit_u16(Opcode::NewArray, prev, 2);
            let tmp = self.alloc()?;
            self.emit(Opcode::GetByVal, &[tmp, state, zero]);
            self.emit(Opcode::ArrayPush, &[prev, tmp]);
            self.emit(Opcode::GetByVal, &[tmp, state, one]);
            self.emit(Opcode::ArrayPush, &[prev, tmp]);
            self.emit(Opcode::PutByVal, &[state, zero, base]);
            self.emit(Opcode::PutByVal, &[state, one, args_arr]);
        } else {
            let two = self.alloc()?;
            self.number(two, 2.0)?;
            let prep = self.alloc()?;
            self.emit(Opcode::GetByVal, &[prep, state, two]);
            self.call_registers(prev, prep, None, &[state, base, base + 1, args_arr])?;
        }

        let exc = self.alloc()?;
        let try_start = self.ir.label();
        let try_end = self.ir.label();
        let caught = self.ir.label();
        let end = self.ir.label();

        self.ir.bind(try_start);
        self.emit(
            if construct {
                Opcode::Construct
            } else {
                Opcode::Call
            },
            &[dst, base, argc as u8],
        );
        self.ir.bind(try_end);

        // Normal restore
        let restore_tmp = self.alloc()?;
        self.emit(Opcode::GetByVal, &[restore_tmp, prev, zero]);
        self.emit(Opcode::PutByVal, &[state, zero, restore_tmp]);
        self.emit(Opcode::GetByVal, &[restore_tmp, prev, one]);
        self.emit(Opcode::PutByVal, &[state, one, restore_tmp]);
        self.ir.jump(end);

        // Exceptional restore + rethrow
        self.ir.bind(caught);
        self.ir.handler(try_start, try_end, caught, exc);
        self.emit(Opcode::GetByVal, &[restore_tmp, prev, zero]);
        self.emit(Opcode::PutByVal, &[state, zero, restore_tmp]);
        self.emit(Opcode::GetByVal, &[restore_tmp, prev, one]);
        self.emit(Opcode::PutByVal, &[state, one, restore_tmp]);
        self.emit(Opcode::Throw, &[exc]);

        self.ir.bind(end);
        self.release(mark);
        Ok(())
    }

    /// Execute a spread call (`function.apply(receiver, args_arr)` or `Reflect.construct(function, args_arr)`)
    /// with `ArgsState` tracking.
    pub(crate) fn emit_tracked_spread_call(
        &mut self,
        dst: u8,
        function: u8,
        receiver: u8,
        args_arr: u8,
        construct: bool,
    ) -> Result<()> {
        let mark = self.mark();
        let state = self.synth_reg(SynthId::ArgsState)?;
        let zero = self.alloc()?;
        self.number(zero, 0.0)?;
        let one = self.alloc()?;
        self.number(one, 1.0)?;

        let prev = self.alloc()?;
        if construct {
            self.emit_u16(Opcode::NewArray, prev, 2);
            let tmp = self.alloc()?;
            self.emit(Opcode::GetByVal, &[tmp, state, zero]);
            self.emit(Opcode::ArrayPush, &[prev, tmp]);
            self.emit(Opcode::GetByVal, &[tmp, state, one]);
            self.emit(Opcode::ArrayPush, &[prev, tmp]);
            self.emit(Opcode::PutByVal, &[state, zero, function]);
            self.emit(Opcode::PutByVal, &[state, one, args_arr]);
        } else {
            let two = self.alloc()?;
            self.number(two, 2.0)?;
            let prep = self.alloc()?;
            self.emit(Opcode::GetByVal, &[prep, state, two]);
            self.call_registers(prev, prep, None, &[state, function, receiver, args_arr])?;
        }

        let exc = self.alloc()?;
        let try_start = self.ir.label();
        let try_end = self.ir.label();
        let caught = self.ir.label();
        let end = self.ir.label();

        self.ir.bind(try_start);
        let method = self.alloc()?;
        if construct {
            let reflect = self.alloc()?;
            self.get_global(reflect, "Reflect")?;
            self.get_id(method, reflect, "construct")?;
            self.call_registers(dst, method, Some(reflect), &[function, args_arr])?;
        } else {
            let reflect = self.alloc()?;
            self.get_global(reflect, "Reflect")?;
            self.get_id(method, reflect, "apply")?;
            self.call_registers(dst, method, Some(reflect), &[function, receiver, args_arr])?;
        }
        self.ir.bind(try_end);

        let restore_tmp = self.alloc()?;
        self.emit(Opcode::GetByVal, &[restore_tmp, prev, zero]);
        self.emit(Opcode::PutByVal, &[state, zero, restore_tmp]);
        self.emit(Opcode::GetByVal, &[restore_tmp, prev, one]);
        self.emit(Opcode::PutByVal, &[state, one, restore_tmp]);
        self.ir.jump(end);

        self.ir.bind(caught);
        self.ir.handler(try_start, try_end, caught, exc);
        self.emit(Opcode::GetByVal, &[restore_tmp, prev, zero]);
        self.emit(Opcode::PutByVal, &[state, zero, restore_tmp]);
        self.emit(Opcode::GetByVal, &[restore_tmp, prev, one]);
        self.emit(Opcode::PutByVal, &[state, one, restore_tmp]);
        self.emit(Opcode::Throw, &[exc]);

        self.ir.bind(end);
        self.release(mark);
        Ok(())
    }
}
