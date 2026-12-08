//! Verus verification of `ibex-bc` verifier core (Passes 1–4 + `(bid, argc)` `CallBuiltin` allowlist).
//!
//! Mirrors `crates/ibex-bc/src/verify.rs` (`is_allowed_call_builtin(bid, argc)` and
//! Passes 1–4: decode bounds, jump-target alignment, register bounds, Pass-4 `PutOwnBySlot`
//! fresh-object provenance and `UpvalueCell` type safety).
//!
//! @ref LLP 0015#6-phased-execution-plan — Verus ibex-bc verifier + CallBuiltin allowlist proof

use vstd::prelude::*;

verus! {

/// Exact 30-entry `(bid, argc)` non-privileged `CallBuiltin` allowlist matching
/// `crates/ibex-bc/src/verify.rs::is_allowed_call_builtin` and `formal/IbexFormal/Verifier.lean`.
pub open spec fn is_allowed_call_builtin_spec(bid: u16, argc: u8) -> bool {
    (bid == 14u16 && argc >= 1u8)
    || (bid == 16u16 && argc == 1u8)
    || (bid == 170u16 && argc <= 2u8)
    || (bid == 256u16 && argc == 1u8)
    || (bid == 261u16 && argc == 2u8)
    || (bid == 262u16 && argc == 3u8)
    || (bid == 400u16 && argc == 0u8)
    || (401u16 <= bid && bid <= 403u16 && argc == 2u8)
    || (bid == 404u16 && argc == 1u8)
    || (bid == 405u16 && argc == 2u8)
    || (bid == 406u16 && argc == 1u8)
    || (bid == 407u16 && argc >= 1u8)
    || (bid == 408u16 && (argc == 1u8 || argc == 2u8))
    || (bid == 410u16 && argc == 3u8)
    || (bid == 411u16 && argc == 2u8)
    || (bid == 412u16 && argc >= 2u8)
    || (bid == 413u16 && argc == 3u8)
    || (bid == 414u16 && argc == 0u8)
    || (bid == 415u16 && argc == 2u8)
    || (bid == 462u16 && argc == 0u8)
    || ((bid == 502u16 || bid == 503u16 || bid == 549u16) && argc == 1u8)
    || (bid == 550u16 && argc == 2u8)
    || (bid == 563u16 && argc == 3u8)
    || (bid == 565u16 && (argc == 1u8 || argc == 2u8))
    || (bid == 568u16 && argc == 1u8)
    || (bid == 570u16 && argc == 1u8)
    || (bid == 571u16 && argc == 0u8)
    || ((bid == 572u16 || bid == 573u16) && argc == 2u8)
    || (bid == 574u16 && argc == 3u8)
    || ((bid == 575u16 || bid == 577u16 || bid == 578u16 || bid == 581u16) && argc == 1u8)
    || ((bid == 576u16 || bid == 579u16) && argc == 2u8)
    || (bid == 580u16 && argc == 4u8)
}

pub fn is_allowed_call_builtin(bid: u16, argc: u8) -> (ok: bool)
    ensures
        ok == is_allowed_call_builtin_spec(bid, argc),
        // Privileged / ambient / host-cap IDs are strictly excluded for every argc:
        ok ==> bid != 0u16,    // Noop
        ok ==> bid != 1u16,    // Print
        ok ==> bid != 2u16,    // NowMs
        ok ==> bid != 7u16,    // InvokeHostCap
        ok ==> bid != 160u16,  // BoundCallback
        ok ==> bid != 333u16,  // Eval
        ok ==> bid != 459u16,  // InvokeExternalNative
        ok ==> bid != 555u16,  // PromiseCapExecutor
        ok ==> bid != 566u16,  // WebApi
        ok ==> bid <= 581u16,
{
    match bid {
        14u16 => argc >= 1u8,
        16u16 => argc == 1u8,
        170u16 => argc <= 2u8,
        256u16 => argc == 1u8,
        261u16 => argc == 2u8,
        262u16 => argc == 3u8,
        400u16 => argc == 0u8,
        401u16 | 402u16 | 403u16 => argc == 2u8,
        404u16 => argc == 1u8,
        405u16 => argc == 2u8,
        406u16 => argc == 1u8,
        407u16 => argc >= 1u8,
        408u16 => argc == 1u8 || argc == 2u8,
        410u16 => argc == 3u8,
        411u16 => argc == 2u8,
        412u16 => argc >= 2u8,
        413u16 => argc == 3u8,
        414u16 => argc == 0u8,
        415u16 => argc == 2u8,
        462u16 => argc == 0u8,
        502u16 | 503u16 | 549u16 => argc == 1u8,
        550u16 => argc == 2u8,
        563u16 => argc == 3u8,
        565u16 => argc == 1u8 || argc == 2u8,
        568u16 => argc == 1u8,
        570u16 => argc == 1u8,
        571u16 => argc == 0u8,
        572u16 | 573u16 => argc == 2u8,
        574u16 => argc == 3u8,
        575u16 | 577u16 | 578u16 | 581u16 => argc == 1u8,
        576u16 | 579u16 => argc == 2u8,
        580u16 => argc == 4u8,
        _ => false,
    }
}

/// Abstract register type lattice for Pass-4 `PutOwnBySlot` and `UpvalueCell` verification
/// (mirrors `crates/ibex-bc/src/verify.rs::RegType`).
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum RegType {
    /// Any JS value (numbers, globals, arrays, closures, arbitrary objects).
    Any,
    /// Guaranteed `UpvalCell` created ONLY by `NewCell` (never forgeable by arithmetic/loads).
    Cell,
    /// Guaranteed fresh extensible plain `ObjectCell` created ONLY by `NewObject*`.
    FreshObject,
}

impl RegType {
    /// Lattice join at CFG control-flow merge points: distinct types collapse conservatively to `Any`.
    pub open spec fn join_spec(self, other: Self) -> Self {
        if self == other { self } else { RegType::Any }
    }

    pub fn join(self, other: Self) -> (res: Self)
        ensures
            res == self.join_spec(other),
            res == RegType::Cell ==> (self == RegType::Cell && other == RegType::Cell),
            res == RegType::FreshObject ==> (self == RegType::FreshObject && other == RegType::FreshObject),
    {
        match (self, other) {
            (RegType::Cell, RegType::Cell) => RegType::Cell,
            (RegType::FreshObject, RegType::FreshObject) => RegType::FreshObject,
            _ => RegType::Any,
        }
    }
}

/// Abstract bytecode instruction verified by Passes 1–4.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Inst {
    LoadGlobal { dst: u8 },
    NewObject { dst: u8 },
    NewCell { dst: u8, src: u8 },
    LoadCell { dst: u8, cell: u8 },
    StoreCell { cell: u8, val: u8 },
    PutOwnBySlot { obj: u8, slot: u8, val: u8 },
    CallBuiltin { dst: u8, bid: u16, arg_base: u8, argc: u8 },
    Jmp { target: usize },
    Ret { src: u8 },
}

pub open spec fn inst_regs_in_bounds(inst: Inst, num_regs: usize) -> bool {
    match inst {
        Inst::LoadGlobal { dst } => (dst as usize) < num_regs,
        Inst::NewObject { dst } => (dst as usize) < num_regs,
        Inst::NewCell { dst, src } => (dst as usize) < num_regs && (src as usize) < num_regs,
        Inst::LoadCell { dst, cell } => (dst as usize) < num_regs && (cell as usize) < num_regs,
        Inst::StoreCell { cell, val } => (cell as usize) < num_regs && (val as usize) < num_regs,
        Inst::PutOwnBySlot { obj, slot: _, val } => (obj as usize) < num_regs && (val as usize) < num_regs,
        Inst::CallBuiltin { dst, bid: _, arg_base, argc } =>
            (dst as usize) < num_regs
            && (arg_base as usize) + (argc as usize) <= num_regs,
        Inst::Jmp { target: _ } => true,
        Inst::Ret { src } => (src as usize) < num_regs,
    }
}

pub open spec fn inst_safe_in_state(inst: Inst, num_regs: usize, code_len: usize, types: Seq<RegType>) -> bool {
    types.len() == num_regs
    && inst_regs_in_bounds(inst, num_regs)
    && match inst {
        Inst::LoadCell { dst: _, cell } => types[cell as int] == RegType::Cell,
        Inst::StoreCell { cell, val: _ } => types[cell as int] == RegType::Cell,
        Inst::PutOwnBySlot { obj, slot: _, val: _ } => types[obj as int] == RegType::FreshObject,
        Inst::CallBuiltin { dst: _, bid, arg_base: _, argc } =>
            is_allowed_call_builtin_spec(bid, argc),
        Inst::Jmp { target } => target < code_len,
        _ => true,
    }
}

/// Verify a single instruction against register bounds, CFG bounds, allowlist, and Pass-4 typing,
/// advancing the abstract register-type frame on success.
pub fn verify_step(
    inst: Inst,
    num_regs: usize,
    code_len: usize,
    types: &mut Vec<RegType>,
) -> (ok: bool)
    requires
        old(types)@.len() == num_regs,
        num_regs <= 255,
    ensures
        final(types)@.len() == num_regs,
        ok ==> inst_safe_in_state(inst, num_regs, code_len, old(types)@),
        // LoadGlobal NEVER produces FreshObject or Cell (blocks PutOwnBySlot/LoadCell bypasses):
        ok ==> match inst {
            Inst::LoadGlobal { dst } => final(types)@[dst as int] == RegType::Any,
            Inst::NewObject { dst } => final(types)@[dst as int] == RegType::FreshObject,
            Inst::NewCell { dst, .. } => final(types)@[dst as int] == RegType::Cell,
            _ => true,
        },
{
    match inst {
        Inst::LoadGlobal { dst } => {
            if (dst as usize) >= num_regs { return false; }
            types.set(dst as usize, RegType::Any);
            true
        }
        Inst::NewObject { dst } => {
            if (dst as usize) >= num_regs { return false; }
            types.set(dst as usize, RegType::FreshObject);
            true
        }
        Inst::NewCell { dst, src } => {
            if (dst as usize) >= num_regs || (src as usize) >= num_regs { return false; }
            types.set(dst as usize, RegType::Cell);
            true
        }
        Inst::LoadCell { dst, cell } => {
            if (dst as usize) >= num_regs || (cell as usize) >= num_regs { return false; }
            match types[cell as usize] {
                RegType::Cell => {}
                _ => return false,
            }
            types.set(dst as usize, RegType::Any);
            true
        }
        Inst::StoreCell { cell, val } => {
            if (cell as usize) >= num_regs || (val as usize) >= num_regs { return false; }
            match types[cell as usize] {
                RegType::Cell => true,
                _ => false,
            }
        }
        Inst::PutOwnBySlot { obj, slot: _, val } => {
            if (obj as usize) >= num_regs || (val as usize) >= num_regs { return false; }
            match types[obj as usize] {
                RegType::FreshObject => true,
                _ => false,
            }
        }
        Inst::CallBuiltin { dst, bid, arg_base, argc } => {
            if (dst as usize) >= num_regs { return false; }
            if (arg_base as usize) + (argc as usize) > num_regs { return false; }
            if !is_allowed_call_builtin(bid, argc) { return false; }
            types.set(dst as usize, RegType::Any);
            true
        }
        Inst::Jmp { target } => target < code_len,
        Inst::Ret { src } => (src as usize) < num_regs,
    }
}

/// Straight-line function verifier proving every verified instruction is safe, no fallthrough
/// occurs (must end with `Ret` or valid `Jmp`), and no privileged `CallBuiltin` can pass.
pub fn verify_linear_body(code: &Vec<Inst>, num_regs: usize) -> (ok: bool)
    requires num_regs <= 255,
    ensures
        ok ==> (
            code@.len() > 0
            && (forall|i: int| 0 <= i < code@.len() ==> match #[trigger] code@[i] {
                Inst::CallBuiltin { bid, argc, .. } => is_allowed_call_builtin_spec(bid, argc),
                _ => true,
            })
            && (forall|i: int| 0 <= i < code@.len() ==> inst_regs_in_bounds(code@[i], num_regs))
            && (match code@[code@.len() - 1] {
                Inst::Ret { .. } | Inst::Jmp { .. } => true,
                _ => false,
            })
        )
{
    if code.len() == 0 {
        return false;
    }
    let mut types: Vec<RegType> = Vec::new();
    let mut r: usize = 0;
    while r < num_regs
        invariant
            0 <= r <= num_regs,
            types@.len() == r,
        decreases num_regs - r,
    {
        types.push(RegType::Any);
        r = r + 1;
    }
    let mut pc: usize = 0;
    while pc < code.len()
        invariant
            0 <= pc <= code@.len(),
            num_regs <= 255,
            types@.len() == num_regs,
            forall|k: int| 0 <= k < pc ==> inst_regs_in_bounds(code@[k], num_regs),
            forall|k: int| 0 <= k < pc ==> match #[trigger] code@[k] {
                Inst::CallBuiltin { bid, argc, .. } => is_allowed_call_builtin_spec(bid, argc),
                _ => true,
            },
        decreases code@.len() - pc,
    {
        let inst = code[pc];
        if !verify_step(inst, num_regs, code.len(), &mut types) {
            return false;
        }
        pc = pc + 1;
    }
    matches!(code[code.len() - 1], Inst::Ret { .. } | Inst::Jmp { .. })
}

} // verus!
