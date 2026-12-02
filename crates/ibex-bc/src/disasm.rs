//! Human- and agent-readable `.ibc` disassembler.

use crate::format::{ModuleView, rd_u16, rd_u32};
use crate::opcode::Opcode;
use std::fmt::Write;

pub fn disassemble_module(module: &ModuleView<'_>) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "; ibc v{} — {} functions, {} strings, {} f64 consts (entry=fn#{})",
        module.header.version,
        module.header.num_functions,
        module.header.num_strings,
        module.header.num_consts,
        module.header.entry_func
    );
    if let Some(src) = module.debug_source_file() {
        let _ = writeln!(out, "; source: {src}");
    }
    for id in 0..module.header.num_functions {
        if let Some(meta) = module.function_meta(id) {
            let name = module
                .string_entry(meta.name_str)
                .map(|s| String::from_utf8_lossy(s.raw).into_owned())
                .unwrap_or_else(|| format!("fn_{id}"));
            let _ = writeln!(
                out,
                "\nfn#{id} \"{name}\" (regs={}, params={}, ics={}, upvals={}, bytes={}):",
                meta.num_regs, meta.num_params, meta.num_ics, meta.num_upvalues, meta.code_len
            );
            if let Some(code) = module.function_code(&meta) {
                let mut pc = 0;
                while pc < code.len() {
                    let Some(op) = Opcode::from_u8(code[pc]) else {
                        let _ = writeln!(out, "  {pc:04}: <invalid 0x{:02x}>", code[pc]);
                        break;
                    };
                    let len = op.byte_len();
                    if pc + len > code.len() {
                        let _ = writeln!(out, "  {pc:04}: {op:?} <truncated>");
                        break;
                    }
                    let ins = &code[pc..pc + len];
                    let _ = write!(out, "  {pc:04}: {op:?}");
                    match op {
                        Opcode::RetUndef => {}
                        Opcode::Ret
                        | Opcode::LoadUndef
                        | Opcode::LoadNull
                        | Opcode::LoadTrue
                        | Opcode::LoadFalse
                        | Opcode::LoadZero
                        | Opcode::LoadGlobal
                        | Opcode::LoadThis
                        | Opcode::Throw => {
                            let _ = write!(out, " r{}", ins[1]);
                        }
                        Opcode::LoadI8 => {
                            let _ = write!(out, " r{}, {}", ins[1], ins[2] as i8);
                        }
                        Opcode::LoadI32 => {
                            let v = i32::from_le_bytes([ins[2], ins[3], ins[4], ins[5]]);
                            let _ = write!(out, " r{}, {v}", ins[1]);
                        }
                        Opcode::LoadConstF64 => {
                            let idx = rd_u16(ins, 2);
                            let v = module.const_f64(idx).unwrap_or(f64::NAN);
                            let _ = write!(out, " r{}, c#{idx} ({v})", ins[1]);
                        }
                        Opcode::LoadStr => {
                            let sid = rd_u32(ins, 2);
                            let _ = write!(out, " r{}, s#{sid}", ins[1]);
                        }
                        Opcode::GetById | Opcode::PutById | Opcode::CallProp0 => {
                            let atom = rd_u16(ins, 3);
                            let _ = write!(out, " r{}, r{}, a#{atom}, ic#{}", ins[1], ins[2], ins[5]);
                        }
                        Opcode::NewClosure1 => {
                            let fn_id = rd_u16(ins, 2);
                            let _ = write!(out, " r{}, fn#{fn_id}, r{}", ins[1], ins[4]);
                        }
                        Opcode::Call0 => {
                            let _ = write!(out, " r{}, r{}", ins[1], ins[2]);
                        }
                        Opcode::Call1 => {
                            let _ = write!(out, " r{}, r{}, r{}", ins[1], ins[2], ins[3]);
                        }
                        Opcode::Call2 => {
                            let _ = write!(out, " r{}, r{}, r{}, r{}", ins[1], ins[2], ins[3], ins[4]);
                        }
                        Opcode::Call3 => {
                            let _ = write!(
                                out,
                                " r{}, r{}, r{}, r{}, r{}",
                                ins[1], ins[2], ins[3], ins[4], ins[5]
                            );
                        }
                        Opcode::Call | Opcode::Construct => {
                            let _ = write!(out, " r{}, base=r{}, argc={}", ins[1], ins[2], ins[3]);
                        }
                        Opcode::Jmp => {
                            let rel = i16::from_le_bytes([ins[1], ins[2]]) as isize;
                            let _ = write!(out, " -> {}", (pc as isize) + rel);
                        }
                        Opcode::JTrue | Opcode::JFalse => {
                            let rel = i16::from_le_bytes([ins[2], ins[3]]) as isize;
                            let _ = write!(out, " r{}, -> {}", ins[1], (pc as isize) + rel);
                        }
                        Opcode::JLess
                        | Opcode::JLessN
                        | Opcode::JLeN
                        | Opcode::JStrictEq
                        | Opcode::JStrictNeq
                        | Opcode::IncAndJLessN => {
                            let rel = i16::from_le_bytes([ins[3], ins[4]]) as isize;
                            let _ = write!(
                                out,
                                " r{}, r{}, -> {}",
                                ins[1],
                                ins[2],
                                (pc as isize) + rel
                            );
                        }
                        _ => {
                            for &b in &ins[1..] {
                                let _ = write!(out, " {b}");
                            }
                        }
                    }
                    out.push('\n');
                    pc += len;
                }
            }
        }
    }
    out
}
