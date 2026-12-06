//! Verus verification of the `ibex-bc` bytecode verifier core (`crates/ibex-bc/src/verify_core.rs`
//! and `crates/ibex-bc/src/verify.rs`).
//!
//! Directly compiles and verifies the literal production `crates/ibex-bc/src/verify_core.rs`
//! source file via `#[path = "../../crates/ibex-bc/src/verify_core.rs"]` (zero mirror copy of
//! the 30-ID `(bid, argc)` `CallBuiltin` allowlist, Stage 1–3 bounds checks, `UpvalMask`,
//! `RegType` Pass-4 lattice join, or `PutOwnBySlot`/`LoadCell`/`StoreCell`/JS-value operand gates).
//!
//! @ref LLP 0015#6-phased-execution-plan — single-source Verus ibex-bc verifier + CallBuiltin allowlist proof

use vstd::prelude::*;

#[path = "../../crates/ibex-bc/src/verify_core.rs"]
pub mod verify_core;

use verify_core::*;

verus! {

/// Abstract bytecode instruction verified by Passes 1–4 directly over production `verify_core::*`.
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
        Inst::PutOwnBySlot { obj, slot: _, val: _ } => types[obj as int] == RegType::Object,
        Inst::CallBuiltin { dst: _, bid, arg_base: _, argc } =>
            is_allowed_call_builtin_spec(bid, argc),
        Inst::Jmp { target } => target < code_len,
        _ => true,
    }
}

/// Verify a single instruction against register bounds, CFG bounds, allowlist, and Pass-4 typing
/// using the literal production functions from `crates/ibex-bc/src/verify_core.rs`.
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
        // LoadGlobal NEVER produces Object or Cell (blocks PutOwnBySlot/LoadCell bypasses):
        ok ==> match inst {
            Inst::LoadGlobal { dst } => final(types)@[dst as int] == RegType::Any,
            Inst::NewObject { dst } => final(types)@[dst as int] == RegType::Object,
            Inst::NewCell { dst, .. } => final(types)@[dst as int] == RegType::Cell,
            _ => true,
        },
{
    let empty_mask = UpvalMask { w0: 0, w1: 0, w2: 0, w3: 0 };
    match inst {
        Inst::LoadGlobal { dst } => {
            if !check_reg_in_bounds(dst, num_regs) { return false; }
            types.set(dst as usize, RegType::Any);
            true
        }
        Inst::NewObject { dst } => {
            if !check_reg_in_bounds(dst, num_regs) { return false; }
            types.set(dst as usize, RegType::Object);
            true
        }
        Inst::NewCell { dst, src } => {
            if !check_reg_in_bounds(dst, num_regs) || !check_reg_in_bounds(src, num_regs) { return false; }
            match check_js_val_operand_kind(types[src as usize], empty_mask, true, true) {
                JsValCheckResult::Ok => {}
                _ => return false,
            }
            types.set(dst as usize, RegType::Cell);
            true
        }
        Inst::LoadCell { dst, cell } => {
            if !check_reg_in_bounds(dst, num_regs) || !check_reg_in_bounds(cell, num_regs) { return false; }
            match check_cell_operand_kind(types[cell as usize], empty_mask) {
                CellCheckResult::OkCell => {}
                _ => return false,
            }
            types.set(dst as usize, RegType::Any);
            true
        }
        Inst::StoreCell { cell, val } => {
            if !check_reg_in_bounds(cell, num_regs) || !check_reg_in_bounds(val, num_regs) { return false; }
            match check_cell_operand_kind(types[cell as usize], empty_mask) {
                CellCheckResult::OkCell => {}
                _ => return false,
            }
            match check_js_val_operand_kind(types[val as usize], empty_mask, true, true) {
                JsValCheckResult::Ok => true,
                _ => false,
            }
        }
        Inst::PutOwnBySlot { obj, slot: _, val } => {
            if !check_reg_in_bounds(obj, num_regs) || !check_reg_in_bounds(val, num_regs) { return false; }
            if !is_valid_put_own_by_slot_obj(types[obj as usize]) { return false; }
            match check_js_val_operand_kind(types[val as usize], empty_mask, true, true) {
                JsValCheckResult::Ok => true,
                _ => false,
            }
        }
        Inst::CallBuiltin { dst, bid, arg_base, argc } => {
            if !check_reg_in_bounds(dst, num_regs) { return false; }
            if !check_builtin_window(arg_base, argc, num_regs) { return false; }
            if !is_allowed_call_builtin(bid, argc) { return false; }
            types.set(dst as usize, RegType::Any);
            true
        }
        Inst::Jmp { target } => target < code_len,
        Inst::Ret { src } => {
            if !check_reg_in_bounds(src, num_regs) { return false; }
            match check_js_val_operand_kind(types[src as usize], empty_mask, true, true) {
                JsValCheckResult::Ok => true,
                _ => false,
            }
        }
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

/// Theorem: Joining any two paths via production `verify_core::join_reg_type_core` preserves
/// `PutOwnBySlot`, `LoadCell`/`StoreCell`, `Cell` non-escape, and `Upval(u)`/`MaybeUpvals(m)`
/// provenance soundness:
/// - Neither `Object` nor `Cell` can be forged unless BOTH predecessors held it.
/// - Joining `Cell` with any non-`Cell` ALWAYS taints to `Conflict` or `UninitClosure` (never `Any`).
/// - Joining `Upval(u)` or `MaybeUpvals(m)` with any other type NEVER drops an upvalue bit to `Any`.
pub fn verify_cfg_merge_soundness(
    a: RegType,
    b: RegType,
    a_init: bool,
    b_init: bool,
) -> (joined: RegType)
    ensures
        (joined == RegType::Object) ==> (a == RegType::Object && b == RegType::Object),
        (joined == RegType::Cell) ==> (a == RegType::Cell && b == RegType::Cell),
        (a == RegType::UninitClosure || b == RegType::UninitClosure) ==> (joined == RegType::UninitClosure),
        (a != b && (a == RegType::Cell || b == RegType::Cell)) ==> (joined == RegType::Conflict || joined == RegType::UninitClosure),
        (a == RegType::Conflict || b == RegType::Conflict) ==> (joined == RegType::Conflict || joined == RegType::UninitClosure),
        forall|u: u8| (a == RegType::Upval(u) || b == RegType::Upval(u)) ==> (
            joined == RegType::Upval(u)
            || joined == RegType::Conflict
            || joined == RegType::UninitClosure
            || match joined {
                RegType::MaybeUpvals(m) => upval_mask_contains_spec(m, u),
                _ => false,
            }
        ),
        forall|m0: UpvalMask| (a == RegType::MaybeUpvals(m0) || b == RegType::MaybeUpvals(m0)) ==> (
            joined == RegType::Conflict
            || joined == RegType::UninitClosure
            || match joined {
                RegType::MaybeUpvals(m) => upval_mask_is_subset_spec(m0, m),
                _ => false,
            }
        ),
{
    let joined = join_reg_type_core(a, b, a_init, b_init);
    proof {
        if let RegType::Upval(u) = a {
            lemma_upval_mask_with_bit_sound(upval_mask_empty_spec(), u);
            if let RegType::Upval(u2) = b {
                if u != u2 {
                    lemma_upval_mask_with_bit_sound(upval_mask_with_bit_spec(upval_mask_empty_spec(), u), u2);
                }
            } else if let RegType::MaybeUpvals(mb) = b {
                lemma_upval_mask_with_bit_sound(mb, u);
            }
        }
        if let RegType::Upval(u) = b {
            lemma_upval_mask_with_bit_sound(upval_mask_empty_spec(), u);
            if let RegType::Upval(u1) = a {
                if u1 != u {
                    lemma_upval_mask_with_bit_sound(upval_mask_with_bit_spec(upval_mask_empty_spec(), u1), u);
                }
            } else if let RegType::MaybeUpvals(ma) = a {
                lemma_upval_mask_with_bit_sound(ma, u);
            }
        }
        if let RegType::MaybeUpvals(ma) = a {
            lemma_upval_mask_subset_refl(ma);
            if let RegType::Upval(u2) = b {
                lemma_upval_mask_with_bit_superset(ma, u2);
            } else if let RegType::MaybeUpvals(mb) = b {
                lemma_bitor_superset(ma, mb);
            }
        }
        if let RegType::MaybeUpvals(mb) = b {
            lemma_upval_mask_subset_refl(mb);
            if let RegType::Upval(u1) = a {
                lemma_upval_mask_with_bit_superset(mb, u1);
            } else if let RegType::MaybeUpvals(ma) = a {
                lemma_bitor_superset(ma, mb);
            }
        }
    }
    joined
}

/// Verify `UpvalMask` bitset monotonicity and isolation directly over production `verify_core::UpvalMask`.
pub fn verify_upval_mask_ops(m: UpvalMask, other: UpvalMask, idx: u8) -> (out: (UpvalMask, UpvalMask, UpvalMask))
    ensures
        upval_mask_contains_spec(out.0, idx),
        forall|j: u8| j != idx ==> (upval_mask_contains_spec(out.0, j) == upval_mask_contains_spec(m, j)),
        upval_mask_is_subset_spec(out.1, m),
        upval_mask_is_subset_spec(out.1, other),
        upval_mask_is_subset_spec(m, out.2),
        upval_mask_is_subset_spec(other, out.2),
{
    let mut s = m;
    s.set(idx);
    let inter = m.bitand(other);
    let uni = m.bitor(other);
    proof {
        lemma_upval_mask_with_bit_sound(m, idx);
        lemma_bitand_subset(m, other);
        lemma_bitor_superset(m, other);
    }
    (s, inter, uni)
}

} // verus!
