use super::*;
use crate::format::{Emitter, FuncBuild, ModuleBuilder};

fn build_single_fn(num_regs: u16, num_upvalues: u16, code: Vec<u8>) -> Vec<u8> {
    let mut mb = ModuleBuilder::new();
    let name = mb.intern_string("main");
    let fid = mb.add_function(FuncBuild {
        name_str: name,
        num_regs,
        num_params: 0,
        num_ics: 0,
        num_upvalues,
        flags: 0,
        code,
        handlers: vec![],
    });
    mb.set_entry(fid as u32);
    mb.finish()
}

#[test]
fn rejects_non_cell_operands_for_load_and_store_cell() {
    // LoadCell on plain integer register
    let mut e = Emitter::new();
    e.emit_u8_i8(Opcode::LoadI8, 0, 42);
    e.emit_u8_u8(Opcode::LoadCell, 1, 0);
    e.emit_u8(Opcode::Ret, 1);
    let bytes = build_single_fn(2, 0, e.finish());
    let view = verify_module_header(&bytes).unwrap();
    assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cell_type");

    // StoreCell on plain integer register
    let mut e2 = Emitter::new();
    e2.emit_u8_i8(Opcode::LoadI8, 0, 7);
    e2.emit_u8_u8(Opcode::StoreCell, 0, 0);
    e2.emit_u8(Opcode::Ret, 0);
    let bytes2 = build_single_fn(2, 0, e2.finish());
    let view2 = verify_module_header(&bytes2).unwrap();
    assert_eq!(verify_function(&view2, 0).unwrap_err().kind, "inst.cell_type");

    // Cell leaking directly to Ret
    let mut e3 = Emitter::new();
    e3.emit_u8_i8(Opcode::LoadI8, 0, 7);
    e3.emit_u8_u8(Opcode::NewCell, 1, 0);
    e3.emit_u8(Opcode::Ret, 1);
    let bytes3 = build_single_fn(2, 0, e3.finish());
    let view3 = verify_module_header(&bytes3).unwrap();
    assert_eq!(verify_function(&view3, 0).unwrap_err().kind, "inst.cell_escape");
}

#[test]
fn rejects_invalid_closure_and_put_own_by_slot_operands() {
    // SetClosureUpval on non-closure
    let mut e = Emitter::new();
    e.emit_u8_i8(Opcode::LoadI8, 0, 1);
    e.emit_u8_u8_u8(Opcode::SetClosureUpval, 0, 0, 0);
    e.emit_u8(Opcode::Ret, 0);
    let bytes = build_single_fn(2, 0, e.finish());
    let view = verify_module_header(&bytes).unwrap();
    assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.closure_type");

    // PutOwnBySlot on non-object
    let mut e2 = Emitter::new();
    e2.emit_u8_i8(Opcode::LoadI8, 0, 1);
    e2.emit_u8_u8_u8(Opcode::PutOwnBySlot, 0, 0, 0);
    e2.emit_u8(Opcode::Ret, 0);
    let bytes2 = build_single_fn(2, 0, e2.finish());
    let view2 = verify_module_header(&bytes2).unwrap();
    assert_eq!(verify_function(&view2, 0).unwrap_err().kind, "inst.object_type");

    // Entry function declaring upvalues
    let mut e3 = Emitter::new();
    e3.emit_u8_u8(Opcode::GetUpval, 0, 0);
    e3.emit_u8(Opcode::Ret, 0);
    let bytes3 = build_single_fn(1, 1, e3.finish());
    let view3 = verify_module_header(&bytes3).unwrap();
    assert_eq!(
        verify_function(&view3, 0).unwrap_err().kind,
        "func.entry_upvals"
    );
}

#[test]
fn enforces_closure_capture_layout_and_cell_upvalue_initialization() {
    let make_mod = |outer_builder: &dyn Fn(&mut Emitter, u16)| -> Vec<u8> {
        let mut mb = ModuleBuilder::new();
        let s_inner = mb.intern_string("inner");
        let s_main = mb.intern_string("main");
        // inner reads upval 0 as an UpvalCell
        let mut ei = Emitter::new();
        ei.emit_u8_u8(Opcode::GetUpval, 0, 0);
        ei.emit_u8_u8(Opcode::LoadCell, 1, 0);
        ei.emit_u8(Opcode::Ret, 1);
        let inner = mb.add_function(FuncBuild {
            name_str: s_inner,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: ei.finish(),
            handlers: vec![],
        });
        let mut em = Emitter::new();
        outer_builder(&mut em, inner);
        let main = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 4,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![],
        });
        mb.set_entry(main as u32);
        mb.finish()
    };

    // 1. NewClosure allocates 0 slots for 1-upvalue target -> rejected.
    let b1 = make_mod(&|em, inner| {
        em.emit_u8_u16_u8(Opcode::NewClosure, 0, inner, 0);
        em.emit_u8(Opcode::Ret, 0);
    });
    let v1 = verify_module_header(&b1).unwrap();
    assert_eq!(verify_function(&v1, 1).unwrap_err().kind, "inst.upval");

    // 2. SetClosureUpval writes slot 1 into 1-slot closure -> rejected.
    let b2 = make_mod(&|em, inner| {
        em.emit_u8_i8(Opcode::LoadI8, 0, 1);
        em.emit_u8_u8(Opcode::NewCell, 1, 0);
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, inner, 1);
        em.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 1, 1);
        em.emit_u8(Opcode::Ret, 2);
    });
    let v2 = verify_module_header(&b2).unwrap();
    assert_eq!(verify_function(&v2, 1).unwrap_err().kind, "inst.upval");

    // 3. SetClosureUpval writes non-cell into cell-demanding upvalue 0 -> rejected.
    let b3 = make_mod(&|em, inner| {
        em.emit_u8_i8(Opcode::LoadI8, 0, 99);
        em.emit_u8_u16_u8(Opcode::NewClosure, 1, inner, 1);
        em.emit_u8_u8_u8(Opcode::SetClosureUpval, 1, 0, 0);
        em.emit_u8(Opcode::Ret, 1);
    });
    let v3 = verify_module_header(&b3).unwrap();
    assert_eq!(verify_function(&v3, 1).unwrap_err().kind, "inst.cell_type");

    // 4. NewClosure1 passes non-cell into cell-demanding upvalue 0 -> rejected.
    let b4 = make_mod(&|em, inner| {
        em.emit_u8_i8(Opcode::LoadI8, 0, 99);
        em.emit_raw(&[Opcode::NewClosure1 as u8, 1, inner as u8, (inner >> 8) as u8, 0]);
        em.emit_u8(Opcode::Ret, 1);
    });
    let v4 = verify_module_header(&b4).unwrap();
    assert_eq!(verify_function(&v4, 1).unwrap_err().kind, "inst.cell_type");

    // 5. Closure escapes before required cell upvalue 0 is initialized -> rejected.
    let b5 = make_mod(&|em, inner| {
        em.emit_u8_u16_u8(Opcode::NewClosure, 0, inner, 1);
        em.emit_u8(Opcode::Ret, 0);
    });
    let v5 = verify_module_header(&b5).unwrap();
    assert_eq!(
        verify_function(&v5, 1).unwrap_err().kind,
        "inst.closure_uninit"
    );

    // 6. Valid NewCell + NewClosure + SetClosureUpval -> accepted!
    let b6 = make_mod(&|em, inner| {
        em.emit_u8_i8(Opcode::LoadI8, 0, 7);
        em.emit_u8_u8(Opcode::NewCell, 1, 0);
        em.emit_u8_u16_u8(Opcode::NewClosure, 2, inner, 1);
        em.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 0, 1);
        em.emit_u8(Opcode::Ret, 2);
    });
    let v6 = verify_module_header(&b6).unwrap();
    verify_function(&v6, 1).expect("valid closure must pass");
    verify_function(&v6, 0).expect("valid inner must pass");
}

#[test]
fn aristotle_bc_verifier_counterexamples() {
    // Counterexample 1: exception handler try_end landing mid-instruction (pc 1 inside 3-byte LoadI8).
    let mut mb1 = ModuleBuilder::new();
    let s_main = mb1.intern_string("main");
    let mut em1 = Emitter::new();
    em1.emit_u8_i8(Opcode::LoadI8, 0, 1); // pc 0..3
    let handler_pc = em1.pos() as u32; // pc 3
    em1.emit_u8(Opcode::Ret, 0);
    mb1.add_function(FuncBuild {
        name_str: s_main,
        num_regs: 1,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: em1.finish(),
        handlers: vec![crate::format::ExceptionHandler {
            try_start: 0,
            try_end: 1, // mid-instruction inside LoadI8!
            handler_pc,
            exc_reg: 0,
            pad: 0,
        }],
    });
    let b1 = mb1.finish();
    let v1 = verify_module_header(&b1).unwrap();
    assert_eq!(verify_function(&v1, 0).unwrap_err().kind, "func.exc");

    // Counterexample 2: function code range exceeding header.code_len (even if bytes exist past code_off).
    let mut mb2 = ModuleBuilder::new();
    let s_main2 = mb2.intern_string("main");
    let mut em2 = Emitter::new();
    em2.emit_u8_i8(Opcode::LoadI8, 0, 1);
    em2.emit_u8(Opcode::Ret, 0);
    mb2.add_function(FuncBuild {
        name_str: s_main2,
        num_regs: 1,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: em2.finish(),
        handlers: vec![],
    });
    let mut b2 = mb2.finish();
    // Patch header.code_len (at offset 56) to 0 while function meta still claims code_len > 0.
    b2[56..60].copy_from_slice(&0u32.to_le_bytes());
    let v2 = verify_module_header(&b2).unwrap();
    assert_eq!(v2.header.code_len, 0);
    assert_eq!(verify_function(&v2, 0).unwrap_err().kind, "func.code");

    // Counterexample 3: meta.name_str out of bounds (>= header.num_strings).
    let mut mb3 = ModuleBuilder::new();
    let mut em3 = Emitter::new();
    em3.emit0(Opcode::RetUndef);
    mb3.add_function(FuncBuild {
        name_str: 1_000_000,
        num_regs: 1,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: em3.finish(),
        handlers: vec![],
    });
    let b3 = mb3.finish();
    let v3 = verify_module_header(&b3).unwrap();
    assert_eq!(verify_function(&v3, 0).unwrap_err().kind, "func.name_str");
}

#[test]
fn infallible_closure_init_inside_try_verifies() {
    // Regression test: `NewClosure` + `SetClosureUpval` inside an enclosing `try` handler
    // (e.g. nested `for-of` loops) must NOT trigger spurious `inst.closure_uninit` edges.
    let mut mb = ModuleBuilder::new();
    let s_main = mb.intern_string("main");
    let s_child = mb.intern_string("child");

    let mut em_child = Emitter::new();
    em_child.emit_u8_u8(Opcode::GetUpval, 0, 0);
    em_child.emit_u8_u8(Opcode::LoadCell, 1, 0);
    em_child.emit_u8(Opcode::Ret, 1);
    let child = mb.add_function(FuncBuild {
        name_str: s_child,
        num_regs: 2,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 1,
        flags: 0,
        code: em_child.finish(),
        handlers: vec![],
    });

    let mut em = Emitter::new();
    em.emit_u8_i8(Opcode::LoadI8, 0, 1);
    em.emit_u8_u8(Opcode::NewCell, 1, 0);
    let try_start = em.pos() as u32;
    em.emit_u8_u16_u8(Opcode::NewClosure, 2, child, 1);
    em.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 0, 1);
    let (j_start, j_patch) = em.emit_jmp(Opcode::Jmp);
    let catch_pc = em.pos() as u32;
    em.emit_u8(Opcode::Ret, 3);
    let done_pc = em.pos();
    em.patch_i16(j_start, j_patch, done_pc);
    em.emit_u8(Opcode::Ret, 2);
    let main = mb.add_function(FuncBuild {
        name_str: s_main,
        num_regs: 4,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code: em.finish(),
        handlers: vec![crate::format::ExceptionHandler {
            try_start,
            try_end: catch_pc,
            handler_pc: catch_pc,
            exc_reg: 3,
            pad: 0,
        }],
    });
    mb.set_entry(main as u32);
    let bytes = mb.finish();
    let v = verify_module_header(&bytes).unwrap();
    verify_function(&v, main as u32).expect("infallible closure init inside try must verify");
}

#[test]
fn rejects_forbidden_internal_builtins_and_non_object_put_own_by_slot() {
    // 1. CallBuiltin must reject host-bound internal dispatch IDs (InvokeHostCap=7,
    //    BoundCallback=160, InvokeExternalNative=459).
    for bid in [7u16, 160u16, 459u16] {
        let mut e = Emitter::new();
        e.emit_u8_u16_u8_u8(Opcode::CallBuiltin, 0, bid, 0, 0);
        e.emit_u8(Opcode::Ret, 0);
        let bytes = build_single_fn(2, 0, e.finish());
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(
            verify_function(&view, 0).unwrap_err().kind,
            "inst.forbidden_builtin",
            "CallBuiltin({bid}) must be rejected by verifier"
        );
    }

    // 2. PutOwnBySlot must reject LoadGlobal (which may be frozen globalThis).
    {
        let mut e = Emitter::new();
        e.emit_u8(Opcode::LoadGlobal, 0);
        e.emit_u8_i8(Opcode::LoadI8, 1, 1);
        e.emit_u8_u8_u8(Opcode::PutOwnBySlot, 0, 0, 1);
        e.emit_u8(Opcode::Ret, 0);
        let bytes = build_single_fn(2, 0, e.finish());
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.object_type");
    }

    // 3. PutOwnBySlot must reject NewArray (ArrayCell != ObjectCell).
    {
        let mut e = Emitter::new();
        e.emit_u8_u16(Opcode::NewArray, 0, 2);
        e.emit_u8_i8(Opcode::LoadI8, 1, 1);
        e.emit_u8_u8_u8(Opcode::PutOwnBySlot, 0, 0, 1);
        e.emit_u8(Opcode::Ret, 0);
        let bytes = build_single_fn(2, 0, e.finish());
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.object_type");
    }

    // 4. PutOwnBySlot must reject NewClosure (ClosureCell != ObjectCell).
    {
        let mut mb = ModuleBuilder::new();
        let s_c = mb.intern_string("c");
        let s_m = mb.intern_string("m");
        let mut ec = Emitter::new();
        ec.emit_raw(&[Opcode::RetUndef as u8]);
        let cid = mb.add_function(FuncBuild {
            name_str: s_c,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: ec.finish(),
            handlers: vec![],
        });
        let mut em = Emitter::new();
        em.emit_u8_u16_u8(Opcode::NewClosure, 0, cid, 0);
        em.emit_u8_i8(Opcode::LoadI8, 1, 1);
        em.emit_u8_u8_u8(Opcode::PutOwnBySlot, 0, 0, 1);
        em.emit_u8(Opcode::Ret, 0);
        let mid = mb.add_function(FuncBuild {
            name_str: s_m,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![],
        });
        mb.set_entry(mid as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, mid as u32).unwrap_err().kind, "inst.object_type");
    }
}

#[test]
fn pass2_verifier_rejects_rest_cell_leak_unlisted_builtins_and_host_cap_spoofing() {
    use crate::CapManifest;

    // 1. NewRestArray must reject leaking an UpvalCell from frame registers >= start.
    {
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 1);
        e.emit_u8_u8(Opcode::NewCell, 2, 0);
        e.emit_u8_u8(Opcode::NewRestArray, 1, 0); // start=0 covers reg 2 (Cell)!
        e.emit_u8(Opcode::Ret, 1);
        let bytes = build_single_fn(3, 0, e.finish());
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cell_escape");
    }

    // 2. CallBuiltin(415) (CallSuperForward) must reject leaking an UpvalCell from any frame reg.
    {
        let mut e = Emitter::new();
        e.emit_u8_i8(Opcode::LoadI8, 0, 1);
        e.emit_u8_i8(Opcode::LoadI8, 1, 2);
        e.emit_u8_u8(Opcode::NewCell, 2, 0);
        e.emit_u8_u16_u8_u8(Opcode::CallBuiltin, 3, 415, 0, 2);
        e.emit_u8(Opcode::Ret, 3);
        let bytes = build_single_fn(4, 0, e.finish());
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cell_escape");
    }

    // 3. Explicit CallBuiltin allowlist rejects internal Promise helpers (555/557), arbitrary IDs
    //    (333), and wrong arities for allowed IDs (ObjectFreeze=16 with argc=0, HostCapResolve=405 with argc=1).
    for (bid, argc) in [(555u16, 0u8), (557, 0), (333, 0), (16, 0), (405, 1)] {
        let mut e = Emitter::new();
        e.emit_u8_u16_u8_u8(Opcode::CallBuiltin, 0, bid, 0, argc);
        e.emit_u8(Opcode::Ret, 0);
        let bytes = build_single_fn(3, 0, e.finish());
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(
            verify_function(&view, 0).unwrap_err().kind,
            "inst.forbidden_builtin",
            "CallBuiltin(bid={bid}, argc={argc}) must be rejected"
        );
    }

    // 4. CallBuiltin(405) (HostCapResolve) requires constant string operands, package_str match,
    //    and declaration in CapManifest.
    // (4a) Non-constant operand (from parameter register) -> inst.cap_operand.
    {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("dyn_cap");
        let cap = mb.intern_string("exact:http");
        let mut e = Emitter::new();
        e.emit_u8_u32(Opcode::LoadStr, 1, cap);
        e.emit_u8_u16_u8_u8(Opcode::CallBuiltin, 2, 405, 0, 2);
        e.emit_u8(Opcode::Ret, 2);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 3,
            num_params: 1,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        let mut man = CapManifest::default();
        man.add_capability("pkg-a", "exact:http");
        mb.set_cap_manifest(man);
        mb.set_entry(fid as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cap_operand");
    }

    // (4b) Constant operands whose package mismatches FunctionMeta::package_str -> inst.cap_package.
    {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("spoof_pkg");
        let pkg_a = mb.intern_string("pkg-a");
        let pkg_b = mb.intern_string("pkg-b");
        let cap = mb.intern_string("exact:http");
        let mut e = Emitter::new();
        e.emit_u8_u32(Opcode::LoadStr, 0, pkg_a);
        e.emit_u8_u32(Opcode::LoadStr, 1, cap);
        e.emit_u8_u16_u8_u8(Opcode::CallBuiltin, 2, 405, 0, 2);
        e.emit_u8(Opcode::Ret, 2);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 3,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_func_package_str(fid, pkg_b);
        let mut man = CapManifest::default();
        man.add_capability("pkg-a", "exact:http");
        mb.set_cap_manifest(man);
        mb.set_entry(fid as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cap_package");
    }

    // (4c) Matching FunctionMeta::package_str + declared in CapManifest -> verifies cleanly!
    {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("ok_cap");
        let pkg_a = mb.intern_string("pkg-a");
        let cap = mb.intern_string("exact:http");
        let mut e = Emitter::new();
        e.emit_u8_u32(Opcode::LoadStr, 0, pkg_a);
        e.emit_u8_u32(Opcode::LoadStr, 1, cap);
        e.emit_u8_u16_u8_u8(Opcode::CallBuiltin, 2, 405, 0, 2);
        e.emit_u8(Opcode::Ret, 2);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 3,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_func_package_str(fid, pkg_a);
        let mut man = CapManifest::default();
        man.add_capability("pkg-a", "exact:http");
        mb.set_cap_manifest(man);
        mb.set_entry(fid as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        verify_function(&view, 0).expect("properly attributed & declared HostCapResolve verifies");
    }
}

#[test]
fn verify_cache_matches_stateless_on_nested_closures_and_rejects_bad_capture() {
    // 3-level nested closure: outer (0 upvals) -> mid (1 cell upval) -> inner (1 cell upval).
    // Verifies both valid (cell passed down) and invalid (non-cell passed) match stateless results.
    for valid in [true, false] {
        let mut mb = ModuleBuilder::new();
        let s_in = mb.intern_string("inner");
        let s_mid = mb.intern_string("mid");
        let s_out = mb.intern_string("outer");

        let mut ein = Emitter::new();
        ein.emit_u8_u8(Opcode::GetUpval, 0, 0);
        ein.emit_u8_u8(Opcode::LoadCell, 1, 0);
        ein.emit_u8(Opcode::Ret, 1);
        let in_id = mb.add_function(FuncBuild {
            name_str: s_in,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: ein.finish(),
            handlers: vec![],
        });

        let mut emid = Emitter::new();
        emid.emit_u8_u8(Opcode::GetUpval, 0, 0);
        emid.emit_u8_u16_u8(Opcode::NewClosure1, 1, in_id, 0);
        emid.emit_u8(Opcode::Ret, 1);
        let mid_id = mb.add_function(FuncBuild {
            name_str: s_mid,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: emid.finish(),
            handlers: vec![],
        });

        let mut eout = Emitter::new();
        eout.emit_u8_i8(Opcode::LoadI8, 0, 7);
        if valid {
            eout.emit_u8_u8(Opcode::NewCell, 1, 0);
        } else {
            eout.emit_u8_u8(Opcode::Mov, 1, 0);
        }
        eout.emit_u8_u16_u8(Opcode::NewClosure1, 2, mid_id, 1);
        eout.emit_u8(Opcode::Ret, 2);
        let out_id = mb.add_function(FuncBuild {
            name_str: s_out,
            num_regs: 3,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: eout.finish(),
            handlers: vec![],
        });
        mb.set_entry(out_id as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();

        let mut cache = VerifyCache::new(view.header.num_functions as usize);
        for id in [out_id as u32, mid_id as u32, in_id as u32] {
            let r_cached = verify_function_cached(&view, id, &mut cache);
            let r_plain = verify_function(&view, id);
            assert_eq!(
                r_cached.is_ok(),
                r_plain.is_ok(),
                "cache mismatch for valid={valid} fn={id}"
            );
            if id == out_id as u32 {
                assert_eq!(r_cached.is_ok(), valid);
            }
        }
    }
}

#[test]
fn pass7_cfg_join_blocks_cell_and_upval_escape_while_allowing_valid_merges() {
    // 1. Direct Cell + Any CFG join -> Ret MUST reject with `inst.cell_escape` (4-inst exploit).
    {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("cell_any_escape");
        let mut e = Emitter::new();
        e.emit_u8(Opcode::LoadZero, 0);
        let j = e.emit_jcond1(Opcode::JTrue, 0);
        e.emit_u8_u8(Opcode::NewCell, 0, 0);
        let tgt = e.pos();
        e.patch_i16(j.0, j.1, tgt);
        e.emit_u8(Opcode::Ret, 0);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cell_escape");
    }

    // 2. Cell + Any CFG join -> NewRestArray MUST reject with `inst.cell_escape`.
    {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("cell_rest_escape");
        let mut e = Emitter::new();
        e.emit_u8(Opcode::LoadZero, 0);
        e.emit_u8(Opcode::LoadZero, 1);
        let j = e.emit_jcond1(Opcode::JTrue, 0);
        e.emit_u8_u8(Opcode::NewCell, 1, 0);
        let tgt = e.pos();
        e.patch_i16(j.0, j.1, tgt);
        e.emit_u8_u8(Opcode::NewRestArray, 0, 0);
        e.emit_u8(Opcode::Ret, 0);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cell_escape");
    }

    // 3. Upval(0) + Any CFG join -> Ret MUST propagate `demands.value.set(0)` so caller
    //    passing a Cell into NewClosure1 is rejected with `inst.cell_escape` (and passing a
    //    JS value succeeds).
    for pass_cell in [true, false] {
        let mut mb = ModuleBuilder::new();
        let s_inner = mb.intern_string("inner_uv_join");
        let s_outer = mb.intern_string("outer_uv_join");

        let mut ein = Emitter::new();
        ein.emit_u8(Opcode::LoadZero, 0);
        let j = ein.emit_jcond1(Opcode::JTrue, 0);
        ein.emit_u8_u8(Opcode::GetUpval, 0, 0);
        let tgt = ein.pos();
        ein.patch_i16(j.0, j.1, tgt);
        ein.emit_u8(Opcode::Ret, 0);
        let in_id = mb.add_function(FuncBuild {
            name_str: s_inner,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: ein.finish(),
            handlers: vec![],
        });

        let mut eout = Emitter::new();
        eout.emit_u8(Opcode::LoadZero, 0);
        if pass_cell {
            eout.emit_u8_u8(Opcode::NewCell, 1, 0);
        } else {
            eout.emit_u8_u8(Opcode::Mov, 1, 0);
        }
        eout.emit_u8_u16_u8(Opcode::NewClosure1, 2, in_id, 1);
        eout.emit_u8(Opcode::Ret, 2);
        let out_id = mb.add_function(FuncBuild {
            name_str: s_outer,
            num_regs: 3,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: eout.finish(),
            handlers: vec![],
        });
        mb.set_entry(out_id as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        let res = verify_function(&view, out_id as u32);
        if pass_cell {
            assert_eq!(res.unwrap_err().kind, "inst.cell_escape");
        } else {
            res.expect("valid by-value upval join should verify");
        }
    }

    // 4. Upval(0) + Upval(1) CFG join -> Ret demands BOTH upval 0 and upval 1 as JS values;
    //    passing a Cell in upval 1 MUST be rejected.
    {
        let mut mb = ModuleBuilder::new();
        let s_in = mb.intern_string("inner_uv01");
        let s_out = mb.intern_string("outer_uv01");

        let mut ein = Emitter::new();
        ein.emit_u8_u8(Opcode::GetUpval, 0, 0);
        let j = ein.emit_jcond1(Opcode::JTrue, 1);
        ein.emit_u8_u8(Opcode::GetUpval, 0, 1);
        let tgt = ein.pos();
        ein.patch_i16(j.0, j.1, tgt);
        ein.emit_u8(Opcode::Ret, 0);
        let in_id = mb.add_function(FuncBuild {
            name_str: s_in,
            num_regs: 2,
            num_params: 1,
            num_ics: 0,
            num_upvalues: 2,
            flags: 0,
            code: ein.finish(),
            handlers: vec![],
        });

        let mut eout = Emitter::new();
        eout.emit_u8(Opcode::LoadZero, 0);
        eout.emit_u8_u8(Opcode::NewCell, 1, 0);
        eout.emit_u8_u16_u8(Opcode::NewClosure, 2, in_id, 2);
        eout.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 0, 0);
        eout.emit_u8_u8_u8(Opcode::SetClosureUpval, 2, 1, 1);
        eout.emit_u8(Opcode::Ret, 2);
        let out_id = mb.add_function(FuncBuild {
            name_str: s_out,
            num_regs: 3,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: eout.finish(),
            handlers: vec![],
        });
        mb.set_entry(out_id as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(
            verify_function(&view, out_id as u32).unwrap_err().kind,
            "inst.cell_escape"
        );
    }

    // 5. Upval(0) used as Cell (LoadCell) AND joined with Any then read via Ret -> `inst.upval_type`.
    {
        let mut mb = ModuleBuilder::new();
        let entry_name = mb.intern_string("entry");
        let name = mb.intern_string("uv_cell_and_merged_val");
        let mut e0 = Emitter::new();
        e0.emit0(Opcode::RetUndef);
        let entry_id = mb.add_function(FuncBuild {
            name_str: entry_name,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e0.finish(),
            handlers: vec![],
        });
        let mut e = Emitter::new();
        e.emit_u8_u8(Opcode::GetUpval, 0, 0);
        e.emit_u8_u8(Opcode::LoadCell, 1, 0);
        let j = e.emit_jcond1(Opcode::JTrue, 1);
        e.emit_u8(Opcode::LoadZero, 0);
        let tgt = e.pos();
        e.patch_i16(j.0, j.1, tgt);
        e.emit_u8(Opcode::Ret, 0);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(entry_id as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(
            verify_function(&view, fid as u32).unwrap_err().kind,
            "inst.upval_type"
        );
    }

    // 6. Dead temp register reuse: Cell or Cell-backed Upval(0) merged with Any in a DEAD
    //    register that is never read after the merge MUST still verify cleanly!
    {
        let mut mb = ModuleBuilder::new();
        let entry_name = mb.intern_string("entry");
        let name = mb.intern_string("dead_cell_temp_reuse");
        let mut e0 = Emitter::new();
        e0.emit0(Opcode::RetUndef);
        let entry_id = mb.add_function(FuncBuild {
            name_str: entry_name,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e0.finish(),
            handlers: vec![],
        });
        let mut e = Emitter::new();
        e.emit_u8_u8(Opcode::GetUpval, 0, 0);
        e.emit_u8_u8(Opcode::LoadCell, 1, 0);
        let j = e.emit_jcond1(Opcode::JTrue, 1);
        e.emit_u8(Opcode::LoadZero, 0);
        e.emit_u8_u8(Opcode::NewCell, 2, 1);
        let tgt = e.pos();
        e.patch_i16(j.0, j.1, tgt);
        e.emit_u8(Opcode::Ret, 1);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 3,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(entry_id as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        verify_function(&view, fid as u32)
            .expect("dead merged Cell/Upval temp register must verify");
    }
}

#[test]
fn pass10_pc0_backedge_loop_and_recursive_closure_upval_fixpoint() {
    // 1. Valid function whose only jump targets PC 0 (e.g. `do { ... } while (cond)` starting
    //    at pc 0) must NOT panic in `join_into` when `num_leaders == 1`.
    {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("pc0_loop_valid");
        let mut e = Emitter::new();
        let loop_pc = e.pos(); // pc 0
        e.emit_u8_u8(Opcode::NewCell, 1, 0);
        e.emit_u8_u8(Opcode::LoadCell, 0, 1);
        let j = e.emit_jcond1(Opcode::JTrue, 0);
        e.patch_i16(j.0, j.1, loop_pc);
        e.emit_u8(Opcode::Ret, 0);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        verify_function(&view, 0).expect("valid pc-0 backedge loop must verify without panic");
    }

    // 2. Exploit: single-leader function with backward jump to PC 0 smuggling an `UpvalCell`
    //    across the backedge into `Ret` on iteration 2 MUST be rejected (`inst.cell_escape`).
    {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("pc0_loop_cell_escape");
        let mut e = Emitter::new();
        let loop_pc = e.pos(); // pc 0
        // On iter 1: r0 is Any (param 0), r1 is Any. Jump not taken? Wait: if we copy r1 -> r0
        // at pc 0, set r1 = NewCell(r0), then conditionally jump back to pc 0, then Ret r0:
        // iter 1: r0 = Any, r1 = Cell; backedge to pc 0 joins r1 = Cell|Any into pc 0;
        // iter 2: Mov r0, r1 makes r0 = Cell|Any -> Ret r0 MUST fail with `inst.cell_escape`!
        e.emit_u8_u8(Opcode::Mov, 0, 1);
        e.emit_u8_u8(Opcode::NewCell, 1, 0);
        let j = e.emit_jcond1(Opcode::JTrue, 2);
        e.patch_i16(j.0, j.1, loop_pc);
        e.emit_u8(Opcode::Ret, 0);
        let fid = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 3,
            num_params: 3,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        mb.set_entry(fid as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert_eq!(verify_function(&view, 0).unwrap_err().kind, "inst.cell_escape");
        let mut cache = VerifyCache::new(1);
        assert_eq!(
            verify_function_cached(&view, 0, &mut cache).unwrap_err().kind,
            "inst.cell_escape"
        );
    }

    // 3. Exploit: self-recursive closure (`func_id` captures itself passing `42` into upvalue 0,
    //    while also loading upvalue 0 as a Cell via `LoadCell`) MUST be rejected because
    //    `dependents` must propagate root `func_id`'s own demands back to itself.
    {
        let mut mb = ModuleBuilder::new();
        let s_entry = mb.intern_string("entry");
        let s_self = mb.intern_string("self_rec");
        let mut e0 = Emitter::new();
        e0.emit0(Opcode::RetUndef);
        let entry_id = mb.add_function(FuncBuild {
            name_str: s_entry,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e0.finish(),
            handlers: vec![],
        });
        // fn 1 (self-recursive, 1 upval): builds NewClosure1(fn 1, r0=42), then LoadCell(upval 0)
        let mut es = Emitter::new();
        es.emit_u8_i8(Opcode::LoadI8, 0, 42);
        es.emit_u8_u16_u8(Opcode::NewClosure1, 1, 1, 0);
        es.emit_u8_u8(Opcode::GetUpval, 2, 0);
        es.emit_u8_u8(Opcode::LoadCell, 3, 2);
        es.emit_u8(Opcode::Ret, 1);
        let self_id = mb.add_function(FuncBuild {
            name_str: s_self,
            num_regs: 4,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: es.finish(),
            handlers: vec![],
        });
        assert_eq!(self_id, 1);
        mb.set_entry(entry_id as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert!(
            verify_function(&view, self_id as u32).is_err(),
            "self-recursive closure passing raw integer into cell-demanding upvalue must be rejected"
        );
    }

    // 4. Exploit: mutually-recursive closures (`A -> B -> A`) where A passes `42` to B's upval 0,
    //    B passes upval 0 to A's upval 0, and A uses upval 0 with `LoadCell` MUST be rejected!
    {
        let mut mb = ModuleBuilder::new();
        let s_entry = mb.intern_string("entry");
        let s_a = mb.intern_string("mut_a");
        let s_b = mb.intern_string("mut_b");
        let mut e0 = Emitter::new();
        e0.emit0(Opcode::RetUndef);
        let entry_id = mb.add_function(FuncBuild {
            name_str: s_entry,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e0.finish(),
            handlers: vec![],
        });
        // fn 1 (A): LoadI8 r0, 42; NewClosure1 r1, fn 2 (B), r0; GetUpval r2, 0; LoadCell r3, r2; Ret r1
        let mut ea = Emitter::new();
        ea.emit_u8_i8(Opcode::LoadI8, 0, 42);
        ea.emit_u8_u16_u8(Opcode::NewClosure1, 1, 2, 0);
        ea.emit_u8_u8(Opcode::GetUpval, 2, 0);
        ea.emit_u8_u8(Opcode::LoadCell, 3, 2);
        ea.emit_u8(Opcode::Ret, 1);
        let a_id = mb.add_function(FuncBuild {
            name_str: s_a,
            num_regs: 4,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: ea.finish(),
            handlers: vec![],
        });
        // fn 2 (B): GetUpval r0, 0; NewClosure1 r1, fn 1 (A), r0; Ret r1
        let mut eb = Emitter::new();
        eb.emit_u8_u8(Opcode::GetUpval, 0, 0);
        eb.emit_u8_u16_u8(Opcode::NewClosure1, 1, 1, 0);
        eb.emit_u8(Opcode::Ret, 1);
        let b_id = mb.add_function(FuncBuild {
            name_str: s_b,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 1,
            flags: 0,
            code: eb.finish(),
            handlers: vec![],
        });
        assert_eq!((a_id, b_id), (1, 2));
        mb.set_entry(entry_id as u32);
        let bytes = mb.finish();
        let view = verify_module_header(&bytes).unwrap();
        assert!(
            verify_function(&view, a_id as u32).is_err(),
            "mutually-recursive closure passing raw integer into cell-demanding upvalue must be rejected"
        );
    }
}
