//! Human- and agent-readable `.ibc` disassembler driven by [`crate::spec::OPCODE_SPECS`].
//!
//! @ref LLP 0005.002#step-1--const-rust-isa-descriptor-table--unified-decodeencode-in-cratesibex-bc — spec-driven disassembler

use crate::decode::{DecodeError, decode_inst};
use crate::format::{ModuleView, rd_u16, rd_u32};
use crate::spec::OperandKind;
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
            let file_suffix = module
                .debug_func_source_file(id)
                .map(|f| format!(" [{f}]"))
                .unwrap_or_default();
            let _ = writeln!(
                out,
                "\nfn#{id} \"{name}\"{file_suffix} (regs={}, params={}, ics={}, upvals={}, bytes={}):",
                meta.num_regs, meta.num_params, meta.num_ics, meta.num_upvalues, meta.code_len
            );
            if let Some(code) = module.function_code(&meta) {
                let mut pc = 0;
                while pc < code.len() {
                    let inst = match decode_inst(code, pc) {
                        Ok(inst) => inst,
                        Err(DecodeError::UnknownOpcode { byte, .. }) => {
                            let _ = writeln!(out, "  {pc:04}: <invalid 0x{byte:02x}>");
                            break;
                        }
                        Err(DecodeError::Truncated { op, .. }) => {
                            let _ = writeln!(out, "  {pc:04}: {} <truncated>", op.name());
                            break;
                        }
                        Err(DecodeError::EndOfStream { .. }) => break,
                    };
                    let spec = inst.opcode.spec();
                    let ins = &code[pc..pc + inst.len];
                    let _ = write!(out, "  {pc:04}: {}", spec.name);
                    for (idx, operand) in spec.operands.iter().enumerate() {
                        let sep = if idx == 0 { " " } else { ", " };
                        let off = operand.byte_offset as usize;
                        let _ = write!(out, "{sep}");
                        match operand.kind {
                            OperandKind::RegDst
                            | OperandKind::RegSrc
                            | OperandKind::RegInOut
                            | OperandKind::RegCell
                            | OperandKind::RegClosure => {
                                let _ = write!(out, "r{}", ins[off]);
                            }
                            OperandKind::CallBase | OperandKind::BuiltinBase => {
                                let _ = write!(out, "base=r{}", ins[off]);
                            }
                            OperandKind::U8 => {
                                let _ = write!(out, "{}={}", operand.name, ins[off]);
                            }
                            OperandKind::I8 => {
                                let _ = write!(out, "{}", ins[off] as i8);
                            }
                            OperandKind::U16 => {
                                let _ = write!(out, "{}={}", operand.name, rd_u16(ins, off));
                            }
                            OperandKind::I16 => {
                                let v = i16::from_le_bytes([ins[off], ins[off + 1]]);
                                let _ = write!(out, "{v}");
                            }
                            OperandKind::I32 => {
                                let v = i32::from_le_bytes([
                                    ins[off],
                                    ins[off + 1],
                                    ins[off + 2],
                                    ins[off + 3],
                                ]);
                                let _ = write!(out, "{v}");
                            }
                            OperandKind::ConstU16 => {
                                let cidx = rd_u16(ins, off);
                                let v = module.const_f64(cidx).unwrap_or(f64::NAN);
                                let _ = write!(out, "c#{cidx} ({v})");
                            }
                            OperandKind::StrU8 => {
                                let _ = write!(out, "s#{}", ins[off]);
                            }
                            OperandKind::StrU16 => {
                                let _ = write!(out, "s#{}", rd_u16(ins, off));
                            }
                            OperandKind::StrU32 => {
                                let sid = rd_u32(ins, off);
                                let _ = write!(out, "s#{sid}");
                            }
                            OperandKind::AtomU8 => {
                                let _ = write!(out, "a#{}", ins[off]);
                            }
                            OperandKind::AtomU16 => {
                                let atom = rd_u16(ins, off);
                                let _ = write!(out, "a#{atom}");
                            }
                            OperandKind::ObjTmplU8 => {
                                let _ = write!(out, "obj#{}", ins[off]);
                            }
                            OperandKind::ObjTmplU16 => {
                                let tid = rd_u16(ins, off);
                                let _ = write!(out, "obj#{tid}");
                            }
                            OperandKind::ArrTmplU8 => {
                                let _ = write!(out, "arr#{}", ins[off]);
                            }
                            OperandKind::ArrTmplU16 => {
                                let tid = rd_u16(ins, off);
                                let _ = write!(out, "arr#{tid}");
                            }
                            OperandKind::FuncU8 => {
                                let _ = write!(out, "fn#{}", ins[off]);
                            }
                            OperandKind::FuncU16 => {
                                let fid = rd_u16(ins, off);
                                let _ = write!(out, "fn#{fid}");
                            }
                            OperandKind::IcU8 => {
                                let _ = write!(out, "ic#{}", ins[off]);
                            }
                            OperandKind::UpvalU8 => {
                                let _ = write!(out, "uv#{}", ins[off]);
                            }
                            OperandKind::Rel8 => {
                                let rel = (ins[off] as i8) as isize;
                                let _ = write!(out, "-> {}", (pc as isize) + rel);
                            }
                            OperandKind::Rel16 => {
                                let rel = i16::from_le_bytes([ins[off], ins[off + 1]]) as isize;
                                let _ = write!(out, "-> {}", (pc as isize) + rel);
                            }
                            OperandKind::Rel32 => {
                                let rel = i32::from_le_bytes([
                                    ins[off],
                                    ins[off + 1],
                                    ins[off + 2],
                                    ins[off + 3],
                                ]) as isize;
                                let _ = write!(out, "-> {}", (pc as isize) + rel);
                            }
                        }
                    }
                    out.push('\n');
                    pc += inst.len;
                }
            }
        }
    }
    out
}
