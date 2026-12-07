//! Intra-basic-block cell load/store forwarding and CSE.
//!
//! Eliminates redundant `LoadCell` instructions after `StoreCell` or repeated
//! `LoadCell` instructions within a single straight-line basic block, while
//! remaining sound across control flow, exception handler boundaries, and
//! non-private cell mutations.

use crate::pool::FxHashMap;

use ibex_bc::Opcode;

use crate::ir::{Instruction, Ir, Registers, operands};

#[derive(Clone)]
enum CellState {
    /// Cell currently holds the value stored from `src_reg` when `reg_ver[src_reg] == src_ver`.
    Stored { src_reg: u8, src_ver: usize },
    /// Cell was loaded at `first_idx` into `first_dst` (when `reg_ver[first_dst] == first_ver`).
    Loaded {
        first_idx: usize,
        first_dst: u8,
        first_ver: usize,
    },
}

enum Action {
    Delete,
    ReplaceMov { dst: u8, src: u8 },
    RedirectLoad { cached: u8, orig_dst: u8 },
}

/// Forward `StoreCell -> LoadCell` and reuse repeated `LoadCell`s within each
/// basic block. `private_cells` marks cell registers (distinct upvalue slots in
/// a resumable driver) that no other live closure can observe or mutate.
pub(crate) fn optimize_cells(ir: &mut Ir, private_cells: Registers, max_regs: &mut u16) {
    let base_regs = *max_regs;
    let original = std::mem::take(&mut ir.instructions);
    let orig_spans = std::mem::take(&mut ir.spans);
    let mut output = Vec::with_capacity(original.len());
    let mut out_spans = Vec::with_capacity(orig_spans.len());
    let mut block: Vec<(Instruction, Option<u32>)> = Vec::new();

    for (index, instruction) in original.into_iter().enumerate() {
        let span = orig_spans.get(index).copied().flatten();
        let is_block_end = match &instruction {
            Instruction::Bytes(b) if !b.is_empty() => matches!(
                Opcode::from_u8(b[0]).unwrap(),
                Opcode::Call
                    | Opcode::Call0
                    | Opcode::Call1
                    | Opcode::Call2
                    | Opcode::Call3
                    | Opcode::CallProp0
                    | Opcode::CallProp1
                    | Opcode::CallProp2
                    | Opcode::CallProp0_8
                    | Opcode::CallProp1_8
                    | Opcode::CallProp2_8
                    | Opcode::CallThis0
                    | Opcode::CallThis1
                    | Opcode::CallThis2
                    | Opcode::RequireObject
                    | Opcode::IterOpen
                    | Opcode::IterClose
                    | Opcode::DefineOwn
                    | Opcode::Construct
                    | Opcode::CallBuiltin
                    | Opcode::Ret
                    | Opcode::RetUndef
                    | Opcode::Throw
                    | Opcode::ThrowError
                    | Opcode::ThrowError8
            ),
            Instruction::Bytes(_) => false,
            Instruction::Branch { .. } | Instruction::Label(_) => true,
        };
        if is_block_end {
            optimize_cell_block(&mut block, &mut output, &mut out_spans, private_cells, base_regs, max_regs);
            output.push(instruction);
            out_spans.push(span);
        } else {
            block.push((instruction, span));
        }
    }
    optimize_cell_block(&mut block, &mut output, &mut out_spans, private_cells, base_regs, max_regs);
    ir.instructions = output;
    ir.spans = out_spans;
}

/// Ops that cannot invoke user JS (getters, proxies, `valueOf`, `toString`) or mutate any cell.
fn is_cell_transparent(op: Opcode) -> bool {
    use Opcode::*;
    matches!(
        op,
        Mov | LoadUndef
            | LoadNull
            | LoadTrue
            | LoadFalse
            | LoadZero
            | LoadOne
            | LoadI8
            | LoadI16
            | LoadI32
            | LoadConstF64
            | LoadStr
            | LoadStr8
            | LoadStr16
            | LoadGlobal
            | LoadThis
            | GetUpval
            | GetUpvals
            | Not
            | TypeOf
            | StrictEq
            | StrictNeq
            | AddN
            | SubN
            | MulN
            | DivN
            | NewObject
            | NewObjectWithBuffer
            | NewObjectWithBuffer8
            | NewArray
            | NewArray8
            | NewArrayWithBuffer
            | NewArrayWithBuffer8
            | PutOwnBySlot
            | NewClosure
            | NewClosure0
            | NewClosure0_8
            | NewClosure8
            | NewClosure1
            | NewClosure1_8
            | SetClosureUpval
            | LoadCell
    )
}

fn optimize_cell_block(
    block: &mut Vec<(Instruction, Option<u32>)>,
    output: &mut Vec<Instruction>,
    out_spans: &mut Vec<Option<u32>>,
    private_cells: Registers,
    base_regs: u16,
    max_regs: &mut u16,
) {
    if block.is_empty() {
        return;
    }
    // Fast-skip blocks with no `LoadCell` or `StoreCell` (only those opcodes can ever
    // record an optimization `Action`; avoids 2 KB `reg_ver` memset + map overhead).
    //
    // @ref LLP 0007.014#23-zero-dep-fxhashmap--block-fast-skips-in-ibex-compile-poolrs-optrs-peepholers-factsrs-scopers-lowerrs — fast-skip cell-free blocks
    let has_cell_access = block.iter().any(|(instruction, _)| {
        matches!(
            instruction,
            Instruction::Bytes(b)
                if !b.is_empty()
                    && (b[0] == Opcode::LoadCell as u8 || b[0] == Opcode::StoreCell as u8)
        )
    });
    if !has_cell_access {
        for (instruction, span) in block.drain(..) {
            output.push(instruction);
            out_spans.push(span);
        }
        return;
    }

    let mut next_cache_reg = base_regs;
    let mut reg_ver = [0usize; 256];
    let mut cells: FxHashMap<u8, CellState> = FxHashMap::default();
    // Maps first_idx of a LoadCell -> allocated cache register (if first_dst was clobbered before reuse).
    let mut cached_loads: FxHashMap<usize, u8> = FxHashMap::default();
    let mut actions: FxHashMap<usize, Action> = FxHashMap::default();

    for (idx, (instruction, _)) in block.iter().enumerate() {
        let Instruction::Bytes(b) = instruction else {
            unreachable!()
        };
        if b.is_empty() {
            continue;
        }
        let op = Opcode::from_u8(b[0]).unwrap();

        match op {
            Opcode::LoadCell => {
                let dst = b[1];
                let cell = b[2];
                let existing = cells.get(&cell).cloned();
                cells.remove(&dst);
                match existing {
                    Some(CellState::Stored { src_reg, src_ver })
                        if reg_ver[src_reg as usize] == src_ver =>
                    {
                        actions.insert(idx, Action::ReplaceMov { dst, src: src_reg });
                        if dst != src_reg {
                            reg_ver[dst as usize] += 1;
                        }
                    }
                    Some(CellState::Loaded {
                        first_idx,
                        first_dst,
                        first_ver,
                    }) => {
                        if reg_ver[first_dst as usize] == first_ver {
                            actions.insert(idx, Action::ReplaceMov { dst, src: first_dst });
                            if dst != first_dst {
                                reg_ver[dst as usize] += 1;
                            }
                        } else if let Some(&cached) = cached_loads.get(&first_idx) {
                            actions.insert(idx, Action::ReplaceMov { dst, src: cached });
                            if dst != cached {
                                reg_ver[dst as usize] += 1;
                            }
                        } else if next_cache_reg < 256 {
                            let cached = next_cache_reg as u8;
                            next_cache_reg += 1;
                            if next_cache_reg > *max_regs {
                                *max_regs = next_cache_reg;
                            }
                            cached_loads.insert(first_idx, cached);
                            actions.insert(
                                first_idx,
                                Action::RedirectLoad {
                                    cached,
                                    orig_dst: first_dst,
                                },
                            );
                            actions.insert(idx, Action::ReplaceMov { dst, src: cached });
                            reg_ver[dst as usize] += 1;
                        } else {
                            reg_ver[dst as usize] += 1;
                            cells.insert(
                                cell,
                                CellState::Loaded {
                                    first_idx: idx,
                                    first_dst: dst,
                                    first_ver: reg_ver[dst as usize],
                                },
                            );
                        }
                    }
                    _ => {
                        reg_ver[dst as usize] += 1;
                        if dst != cell {
                            cells.insert(
                                cell,
                                CellState::Loaded {
                                    first_idx: idx,
                                    first_dst: dst,
                                    first_ver: reg_ver[dst as usize],
                                },
                            );
                        }
                    }
                }
            }
            Opcode::StoreCell => {
                let cell = b[1];
                let val = b[2];
                let already_holds = match cells.get(&cell) {
                    Some(CellState::Stored { src_reg, src_ver }) => {
                        *src_reg == val && reg_ver[val as usize] == *src_ver
                    }
                    Some(CellState::Loaded {
                        first_dst,
                        first_ver,
                        ..
                    }) => *first_dst == val && reg_ver[val as usize] == *first_ver,
                    None => false,
                };
                if already_holds {
                    actions.insert(idx, Action::Delete);
                } else {
                    if !private_cells.contains(cell) {
                        // A non-private cell write could alias another non-private cell register.
                        cells.retain(|&c, _| private_cells.contains(c));
                    }
                    cells.insert(
                        cell,
                        CellState::Stored {
                            src_reg: val,
                            src_ver: reg_ver[val as usize],
                        },
                    );
                }
            }
            Opcode::NewCell => {
                let dst = b[1];
                let src = b[2];
                let src_ver = reg_ver[src as usize];
                reg_ver[dst as usize] += 1;
                cells.remove(&dst);
                if dst != src {
                    cells.insert(dst, CellState::Stored { src_reg: src, src_ver });
                }
            }
            _ => {
                if !is_cell_transparent(op) {
                    // Non-private cells may be mutated by getters/proxies/valueOf.
                    // Private resumable driver cells cannot be reached by any other function.
                    cells.retain(|&c, _| private_cells.contains(c));
                }
                if let (_, Some(write)) = operands(b) {
                    let wreg = b[write];
                    reg_ver[wreg as usize] += 1;
                    // If a register holding a cell pointer is overwritten, drop its entry.
                    cells.remove(&wreg);
                }
            }
        }
    }

    for (idx, (mut instruction, span)) in block.drain(..).enumerate() {
        match actions.remove(&idx) {
            Some(Action::Delete) => {}
            Some(Action::ReplaceMov { dst, src }) => {
                if dst != src {
                    output.push(Instruction::Bytes(vec![Opcode::Mov as u8, dst, src]));
                    out_spans.push(span);
                }
            }
            Some(Action::RedirectLoad { cached, orig_dst }) => {
                let Instruction::Bytes(b) = &mut instruction else {
                    unreachable!()
                };
                b[1] = cached;
                output.push(instruction);
                out_spans.push(span);
                if orig_dst != cached {
                    output.push(Instruction::Bytes(vec![Opcode::Mov as u8, orig_dst, cached]));
                    out_spans.push(span);
                }
            }
            None => {
                output.push(instruction);
                out_spans.push(span);
            }
        }
    }
}
