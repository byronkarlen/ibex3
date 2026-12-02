//! Compact variable-width `.ibc` AOT bytecode ISA, encoder, disassembler, and lazy verifier.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — .ibc wire format and lazy per-function verification

pub mod disasm;
pub mod format;
pub mod opcode;
pub mod verify;

pub use disasm::disassemble_module;
pub use format::{
    Emitter, ExceptionHandler, FuncBuild, FunctionMeta, IbcHeader, LiteralConst, ModuleBuilder,
    ModuleView, StringEntry, fnv1a_str,
};
pub use opcode::Opcode;
pub use verify::{VerifyError, verify_function, verify_module_header};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn encode_verify_and_disassemble_round_trip() {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("main");
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 0);
        e.emit_u8_i8(Opcode::LoadI8, 1, 0);
        e.emit_u8_i8(Opcode::LoadI8, 2, 10);
        let loop_pc = e.pos();
        e.emit_u8_u8_u8(Opcode::AddN, 0, 0, 1);
        let (br_start, br_patch) = e.emit_jcond2(Opcode::IncAndJLessN, 1, 2);
        e.patch_i16(br_start, br_patch, loop_pc);
        e.emit_u8(Opcode::Ret, 0);
        let fn_id = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 3,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fn_id as u32);
        let bytes = mb.finish();

        let view = verify_module_header(&bytes).expect("valid header");
        verify_function(&view, 0).expect("valid fn");
        let asm = disassemble_module(&view);
        assert!(asm.contains("IncAndJLessN"));
    }

    #[test]
    fn verifier_rejects_bad_reg_and_bad_jump_and_fallthrough() {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("bad");
        // 1. Out-of-bounds register
        let mut e1 = Emitter::new();
        e1.emit_u8_i8(Opcode::LoadI8, 5, 1);
        e1.emit_u8(Opcode::Ret, 0);
        mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e1.finish(),
            handlers: vec![],
        });
        // 2. Non-boundary jump target
        let mut e2 = Emitter::new();
        e2.emit_u8_i8(Opcode::LoadI8, 0, 1);
        let (j_start, j_patch) = e2.emit_jmp(Opcode::Jmp);
        e2.patch_i16(j_start, j_patch, 1); // lands inside LoadI8 operand!
        mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e2.finish(),
            handlers: vec![],
        });
        // 3. Fallthrough without terminator
        let mut e3 = Emitter::new();
        e3.emit_u8_i8(Opcode::LoadI8, 0, 1);
        mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e3.finish(),
            handlers: vec![],
        });

        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.reg");
        assert_eq!(verify_function(&view, 1).unwrap_err().kind, "inst.jump_target");
        assert_eq!(verify_function(&view, 2).unwrap_err().kind, "func.fallthrough");
    }
}
