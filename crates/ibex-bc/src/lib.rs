//! Compact variable-width `.ibc` AOT bytecode ISA, encoder, disassembler, and lazy verifier.
//!
//! @ref LLP 0001#34-bytecode-isa-and-musttail-dispatch — .ibc wire format and lazy per-function verification

pub mod decode;
pub mod disasm;
pub mod format;
pub mod manifest;
pub mod opcode;
pub mod spec;
pub mod verify;
pub mod verify_core;

pub use decode::{DecodeError, DecodedInst, DecodedOp, decode_all, decode_inst};
pub use disasm::disassemble_module;
pub use format::{
    Emitter, ExceptionHandler, FUNC_DEBUG_ENTRY_SIZE, FUNC_FLAG_ASYNC, FUNC_FLAG_CLASS_CTOR,
    FUNC_FLAG_DERIVED_CTOR, FUNC_FLAG_GENERATOR, FUNC_FLAG_HAS_SPEC_LENGTH, FUNC_FLAG_NEEDS_ARGC,
    FUNC_FLAG_NON_CONSTRUCTOR, FUNC_FLAG_NO_PROTOTYPE, FUNC_SPEC_LENGTH_SHIFT, FuncBuild,
    FunctionMeta, IBC_FLAG_DEBUG_FUNC_FILE, IBC_FLAG_HAS_DEBUG, IbcHeader,
    LEGACY_FUNC_DEBUG_ENTRY_SIZE, LINE_ENTRY_SIZE, LineEntry, LiteralConst, ModuleBuilder,
    ModuleView, StringEntry, fnv1a_str,
};
pub use manifest::{
    CapManifest, IBC_FLAG_CAP_MANIFEST, PROFILE_ALL_KNOWN, PROFILE_CRYPTO, PROFILE_FETCH,
    PROFILE_FS, PROFILE_INTL, PROFILE_WEB_CORE, PROFILE_WEB_FETCH, PROFILE_WS,
    format_profile_bits,
};
pub use opcode::Opcode;
pub use spec::{OPCODE_SPECS, OpcodeFlags, OpcodeSpec, OperandKind, OperandSpec};
pub use verify::{
    VerifyCache, VerifyError, is_allowed_call_builtin, verify_function, verify_function_cached,
    verify_module_header,
};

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

    #[test]
    fn debug_line_table_round_trip_and_verification() {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("demo");
        let mut e = Emitter::new();
        let pc0 = e.pos() as u32;
        e.emit_u8_i8(Opcode::LoadI8, 0, 1);
        let pc1 = e.pos() as u32;
        e.emit_u8_i8(Opcode::LoadI8, 1, 2);
        let pc2 = e.pos() as u32;
        e.emit_u8(Opcode::Ret, 0);
        let fn_id = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 2,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: e.finish(),
            handlers: vec![],
        });
        let fn_id1 = mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: vec![Opcode::RetUndef as u8],
            handlers: vec![],
        });
        mb.set_source_file("app.js");
        mb.set_func_source_file(fn_id1, "helper.ts");
        mb.set_func_line_table(
            fn_id,
            vec![
                LineEntry { pc: pc0, line: 2, col: 5 },
                LineEntry { pc: pc1, line: 4, col: 9 },
                LineEntry { pc: pc2, line: 7, col: 3 },
            ],
        );
        mb.set_entry(fn_id as u32);
        let bytes = mb.finish();

        let view = verify_module_header(&bytes).expect("valid header with debug");
        assert_eq!(view.debug_source_file().as_deref(), Some("app.js"));
        assert_eq!(view.debug_func_source_file(0).as_deref(), Some("app.js"));
        assert_eq!(view.debug_func_source_file(1).as_deref(), Some("helper.ts"));
        assert_eq!(view.debug_func_source_file(2), None);
        assert_eq!(view.lookup_line(0, pc0), Some((2, 5)));
        assert_eq!(view.lookup_line(0, pc0 + 1), Some((2, 5)));
        assert_eq!(view.lookup_line(0, pc1), Some((4, 9)));
        assert_eq!(view.lookup_line(0, pc2), Some((7, 3)));
        assert_eq!(view.lookup_line(0, pc2 + 10), Some((7, 3)));
        assert_eq!(view.lookup_line(1, 0), None);
        let asm = disassemble_module(&view);
        assert!(asm.contains("[helper.ts]"));

        // Truncating the debug section must be rejected by Stage 1 verifier.
        let truncated = &bytes[..bytes.len() - 4];
        assert_eq!(verify_module_header(truncated).err().unwrap().kind, "debug.bounds");

        // Legacy v1 debug image: IBC_FLAG_HAS_DEBUG without IBC_FLAG_DEBUG_FUNC_FILE
        // uses 8-byte `(start, count)` per-function debug entries and falls back to module file.
        let debug_off = view.debug_section_off().unwrap();
        let mut legacy = bytes[..debug_off].to_vec();
        legacy[6..8].copy_from_slice(&IBC_FLAG_HAS_DEBUG.to_le_bytes());
        // Debug header: source_file_str (u32), num_entries = 3 (u32)
        legacy.extend_from_slice(&bytes[debug_off..debug_off + 8]);
        // Two 8-byte func entries: fn0=(0, 3), fn1=(3, 0)
        legacy.extend_from_slice(&0u32.to_le_bytes());
        legacy.extend_from_slice(&3u32.to_le_bytes());
        legacy.extend_from_slice(&3u32.to_le_bytes());
        legacy.extend_from_slice(&0u32.to_le_bytes());
        // Copy the 3 LineEntry records from the 12-byte image
        let orig_entries_off = debug_off + 8 + 2 * FUNC_DEBUG_ENTRY_SIZE;
        legacy.extend_from_slice(&bytes[orig_entries_off..]);

        let legacy_view = verify_module_header(&legacy).expect("valid legacy 8-byte v1 debug");
        assert_eq!(legacy_view.func_debug_entry_size(), LEGACY_FUNC_DEBUG_ENTRY_SIZE);
        assert_eq!(legacy_view.debug_source_file().as_deref(), Some("app.js"));
        assert_eq!(legacy_view.debug_func_source_file(0).as_deref(), Some("app.js"));
        assert_eq!(legacy_view.debug_func_source_file(1).as_deref(), Some("app.js"));
        assert_eq!(legacy_view.lookup_line(0, pc0), Some((2, 5)));
        assert_eq!(legacy_view.lookup_line(0, pc1), Some((4, 9)));
        assert_eq!(legacy_view.lookup_line(0, pc2), Some((7, 3)));
        assert_eq!(legacy_view.lookup_line(1, 0), None);

        // IBC_FLAG_DEBUG_FUNC_FILE without IBC_FLAG_HAS_DEBUG must be rejected.
        let mut bad_flags = bytes.clone();
        bad_flags[6..8].copy_from_slice(&IBC_FLAG_DEBUG_FUNC_FILE.to_le_bytes());
        assert_eq!(verify_module_header(&bad_flags).err().unwrap().kind, "debug.flags");
    }

    #[test]
    fn opcode_specs_decode_and_reg_offsets_are_consistent() {
        let mut seen = [false; 256];
        for spec in OPCODE_SPECS {
            assert!(!seen[spec.byte as usize], "duplicate byte 0x{:02x}", spec.byte);
            seen[spec.byte as usize] = true;
            assert_eq!(Opcode::from_u8(spec.byte), Some(spec.op));
            assert_eq!(spec.op.byte_len(), spec.byte_len as usize);
            assert_eq!(spec.op.name(), spec.name);
            assert_eq!(spec.op.is_terminator(), spec.flags.terminator);

            // Verify reg_offsets agrees with spec.operands.
            let (reads, write) = spec::reg_offsets(spec.op);
            let expected_reads: Vec<usize> = spec
                .operands
                .iter()
                .filter(|o| o.kind.is_reg_read())
                .map(|o| o.byte_offset as usize)
                .collect();
            let expected_write: Option<usize> = spec
                .operands
                .iter()
                .find(|o| o.kind.is_reg_write())
                .map(|o| o.byte_offset as usize);
            assert_eq!(reads, expected_reads.as_slice(), "read regs for {}", spec.name);
            assert_eq!(write, expected_write, "write reg for {}", spec.name);

            // Decode synthetic instruction & check truncated decode error.
            let mut buf = vec![0u8; spec.byte_len as usize];
            buf[0] = spec.byte;
            for (idx, b) in buf.iter_mut().enumerate().skip(1) {
                *b = (idx as u8) * 3;
            }
            let inst = decode_inst(&buf, 0).expect("decode synthetic inst");
            assert_eq!(inst.opcode, spec.op);
            assert_eq!(inst.len, spec.byte_len as usize);
            if spec.byte_len > 1 {
                assert_eq!(
                    decode_inst(&buf[..spec.byte_len as usize - 1], 0),
                    Err(DecodeError::Truncated { pc: 0, op: spec.op })
                );
            }
        }

        // All other bytes must return None.
        for b in 0u8..=255u8 {
            if !seen[b as usize] {
                assert_eq!(Opcode::from_u8(b), None);
                assert_eq!(
                    decode_inst(&[b], 0),
                    Err(DecodeError::UnknownOpcode { pc: 0, byte: b })
                );
            }
        }
    }

    #[test]
    fn cap_manifest_round_trip_and_verifier_bounds() {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("main");
        mb.add_function(FuncBuild {
            name_str: name,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: vec![Opcode::RetUndef as u8],
            handlers: vec![],
        });
        mb.set_source_file("app.ts");
        mb.require_profile(PROFILE_FETCH | PROFILE_WEB_CORE);
        mb.add_capability("pkg-a@1.0.0", "exact:http");
        mb.add_capability("pkg-b@2.0.0", "exact:crypto");
        mb.set_entry(0);
        let bytes = mb.finish();

        let view = verify_module_header(&bytes).expect("valid header + debug + cap manifest");
        assert_eq!(view.debug_source_file().as_deref(), Some("app.ts"));
        let manifest = view.cap_manifest().expect("cap manifest present");
        assert_eq!(manifest.required_profiles, PROFILE_FETCH | PROFILE_WEB_CORE);
        assert_eq!(
            manifest.capabilities,
            vec![
                ("pkg-a@1.0.0".to_string(), "exact:http".to_string()),
                ("pkg-b@2.0.0".to_string(), "exact:crypto".to_string()),
            ]
        );

        // Truncated manifest must fail closed.
        let truncated = &bytes[..bytes.len() - 3];
        assert_eq!(
            verify_module_header(truncated).err().unwrap().kind,
            "manifest.bounds"
        );

        // Invalid UTF-8 in cap_spec must fail closed.
        let mut bad_utf8 = bytes.clone();
        let last = bad_utf8.len() - 1;
        bad_utf8[last] = 0xFF;
        assert_eq!(
            verify_module_header(&bad_utf8).err().unwrap().kind,
            "manifest.utf8"
        );

        // Unknown profile bit must fail closed.
        let mut mb2 = ModuleBuilder::new();
        let n2 = mb2.intern_string("m");
        mb2.add_function(FuncBuild {
            name_str: n2,
            num_regs: 1,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: vec![Opcode::RetUndef as u8],
            handlers: vec![],
        });
        mb2.require_profile(1 << 30);
        let bad_prof_bytes = mb2.finish();
        assert_eq!(
            verify_module_header(&bad_prof_bytes).err().unwrap().kind,
            "manifest.profile"
        );
    }
}
