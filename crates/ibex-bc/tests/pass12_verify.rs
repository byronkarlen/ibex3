//! Pass 12 bytecode verifier regression tests (Bugs A1, A2).

use ibex_bc::format::{Emitter, FuncBuild, ModuleBuilder};
use ibex_bc::opcode::Opcode;
use ibex_bc::verify::{verify_function, verify_module_header};

fn build_two_fn(child_regs: u16, child_upvals: u16, child_code: Vec<u8>) -> Vec<u8> {
    let mut mb = ModuleBuilder::new();
    let main_name = mb.intern_string("main");
    let child_name = mb.intern_string("child");
    let mut main_e = Emitter::new();
    main_e.emit0(Opcode::RetUndef);
    let main_id = mb.add_function(FuncBuild {
        name_str: main_name,
        num_regs: 1,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: main_e.finish(),
        handlers: vec![],
    });
    let _child_id = mb.add_function(FuncBuild {
        name_str: child_name,
        num_regs: child_regs,
        num_params: 0,
        num_ics: 0,
        num_upvalues: child_upvals,
        flags: 0,
        code: child_code,
        handlers: vec![],
    });
    mb.set_entry(main_id as u32);
    mb.finish()
}

#[test]
fn iter_next_done_branch_preserves_cell_in_dst_and_rejects_cell_escape() {
    // r0 = NewCell(r1); r2 = empty iter;
    // IterNext r0, r2, done -> on done branch, r0 STILL holds Cell!
    // Ret r0 at done label must be rejected as inst.cell_escape.
    for use_short in [false, true] {
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 1, 7);
        e.emit_u8_u8(Opcode::NewCell, 0, 1);
        e.emit_u8_u16(Opcode::NewArray, 2, 0);
        e.emit_u8_u8(Opcode::IterOpen, 2, 2);
        let iter_pc = e.pos();
        if use_short {
            e.emit_raw(&[Opcode::IterNext8 as u8, 0, 2, 1, 0]);
        } else {
            e.emit_raw(&[Opcode::IterNext as u8, 0, 2, 1, 0, 0]);
        }
        // Not-done path: overwrite r0 with plain int and return.
        e.emit_u8_i8(Opcode::LoadI8, 0, 1);
        e.emit_u8(Opcode::Ret, 0);
        // Done path: r0 was NOT written by IterNext, so it still holds a Cell!
        let done_pc = e.pos();
        let rel = (done_pc - iter_pc) as isize;
        let mut code = e.finish();
        if use_short {
            code[iter_pc + 4] = (rel as i8) as u8;
        } else {
            let b = (rel as i16).to_le_bytes();
            code[iter_pc + 4] = b[0];
            code[iter_pc + 5] = b[1];
        }
        // Append Ret r0 at done_pc
        code.push(Opcode::Ret as u8);
        code.push(0);

        let bytes = build_two_fn(3, 0, code);
        let view = verify_module_header(&bytes).unwrap();
        let err = verify_function(&view, 1).expect_err("IterNext done branch must not clear Cell in dst");
        assert_eq!(err.kind, "inst.cell_escape");
    }
}

#[test]
fn rejects_num_upvalues_over_255_and_get_upvals_u8_wrap() {
    // Case 1: num_upvalues = 256 must be rejected (closure upval table is u8-indexed).
    let mut e = Emitter::new();
    e.emit0(Opcode::RetUndef);
    let bytes = build_two_fn(2, 256, e.finish());
    let view = verify_module_header(&bytes).unwrap();
    let err = verify_function(&view, 1).expect_err("num_upvalues=256 must be rejected");
    assert_eq!(err.kind, "func.upvals");

    // Case 2: GetUpvals with start=250, count=10 (wraps u8 to 4) must be rejected.
    let mut e2 = Emitter::new();
    e2.emit_u8_u8_u8(Opcode::GetUpvals, 0, 250, 10);
    e2.emit0(Opcode::RetUndef);
    let bytes2 = build_two_fn(16, 255, e2.finish());
    let view2 = verify_module_header(&bytes2).unwrap();
    let err2 = verify_function(&view2, 1).expect_err("GetUpvals start+count > num_upvalues must be rejected");
    assert_eq!(err2.kind, "inst.upval");

    // Case 3: GetUpvals with dst=250, count=10 (wraps u8 to 4) must be rejected.
    let mut e3 = Emitter::new();
    e3.emit_u8_u8_u8(Opcode::GetUpvals, 250, 0, 10);
    e3.emit0(Opcode::RetUndef);
    let bytes3 = build_two_fn(255, 16, e3.finish());
    let view3 = verify_module_header(&bytes3).unwrap();
    let err3 = verify_function(&view3, 1).expect_err("GetUpvals dst+count > num_regs must be rejected");
    assert_eq!(err3.kind, "inst.reg");
}
