//! Single-source pure bytecode verifier logic shared directly between production
//! `ibex-bc` (`crates/ibex-bc/src/verify.rs`) and the Verus proof suite
//! (`formal/verus/verifier_proofs.rs`).
//!
//! Covers:
//! - Stage 1 table-range overflow/bounds checking (`check_table_range`)
//! - Pass 1–3 register, call/builtin window, jump target, and exception handler bounds
//! - Exact 30-ID `(bid, argc)` `Opcode::CallBuiltin` non-privileged allowlist (`is_allowed_call_builtin`)
//! - Pass 4 `UpvalMask`, `UpvalDemands`, `RegType` lattice join (`join_reg_type_core`), and
//!   typed operand gates (`is_valid_put_own_by_slot_obj`, `check_cell_operand_kind`,
//!   `check_js_val_operand_kind`).
//!
//! Zero runtime dependencies: under normal `rustc` builds `cfg(verus_keep_ghost)` is unset
//! and all Verus specs evaporate, leaving pure `#[inline(always)]` Rust. Under `verus`,
//! the exact same compiled function bodies are verified directly with zero mirror duplication
//! and zero `assume`/`external_body`.
//!
//! @ref LLP 0015#6-phased-execution-plan — single-source ibex-bc verifier core
//! @ref LLP 0002#1-core-principle-verify-what-justifies-unsafe-and-security-not-the-entire-js-library — verifier soundness core

#![allow(unexpected_cfgs)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
macro_rules! verus_items {
    ($($tt:tt)*) => { $($tt)* };
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::verus as verus_items;

verus_items! {

/// 256-bit upvalue demand/initialization bitset (`idx in 0..=255`).
#[derive(Copy, Clone, Eq, PartialEq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default))]
pub struct UpvalMask {
    pub w0: u64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

/// Pair of upvalue-kind demand bitsets (`cell` vs JS `value`) for a function.
#[derive(Copy, Clone, Eq, PartialEq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Default))]
pub struct UpvalDemands {
    pub cell: UpvalMask,
    pub value: UpvalMask,
}

/// Pass-4 abstract register type lattice for heap-operand and closure-initialization proofs.
#[derive(Copy, Clone, Eq, PartialEq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum RegType {
    Any,
    ConstStr(u32),
    Cell,
    Upval(u8),
    /// Joined JS value that may originate from any upvalue slot set in the mask (non-empty).
    /// Rejected as a `Cell`; when consumed as a JS value, demands every bit in `UpvalDemands.value`
    /// and rejects if any bit conflicts with `UpvalDemands.cell`.
    MaybeUpvals(UpvalMask),
    Object,
    Closure {
        fn_id: u32,
        nuv: u8,
        cell_init: UpvalMask,
    },
    /// Absorbing type conflict (e.g. `Cell` merged with a non-`Cell` across a CFG join).
    /// Inert in dead registers, strictly rejected by every JS-value, Cell, Object, and Closure consumer.
    Conflict,
    UninitClosure,
}

/// Outcome of Pass-4 checking a `LoadCell`/`StoreCell` cell operand.
#[derive(Copy, Clone, Eq, PartialEq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum CellCheckResult {
    OkCell,
    DemandUpvalCell(u8),
    UpvalConflict(u8),
    WrongType,
}

/// Outcome of Pass-4 checking a general JS-value operand.
#[derive(Copy, Clone, Eq, PartialEq)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub enum JsValCheckResult {
    Ok,
    DemandUpvalValue(u8),
    DemandUpvalValues(UpvalMask),
    UpvalConflict(u8),
    UpvalMaskConflict,
    CellEscape,
    ClosureUninit,
    ClosureMissingCells(u32),
}

} // verus_items!

impl UpvalMask {
    pub const EMPTY: Self = Self {
        w0: 0,
        w1: 0,
        w2: 0,
        w3: 0,
    };

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures res == upval_mask_with_bit_spec(self, idx)
    ))]
    #[inline(always)]
    pub const fn with_bit(self, idx: u8) -> Self {
        let word = idx / 64;
        let bit = 1u64 << ((idx % 64) as u64);
        match word {
            0 => Self {
                w0: self.w0 | bit,
                w1: self.w1,
                w2: self.w2,
                w3: self.w3,
            },
            1 => Self {
                w0: self.w0,
                w1: self.w1 | bit,
                w2: self.w2,
                w3: self.w3,
            },
            2 => Self {
                w0: self.w0,
                w1: self.w1,
                w2: self.w2 | bit,
                w3: self.w3,
            },
            _ => Self {
                w0: self.w0,
                w1: self.w1,
                w2: self.w2,
                w3: self.w3 | bit,
            },
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures *final(self) == upval_mask_with_bit_spec(*old(self), idx)
    ))]
    #[inline(always)]
    pub fn set(&mut self, idx: u8) {
        *self = self.with_bit(idx);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        ensures ok == upval_mask_contains_spec(self, idx)
    ))]
    #[inline(always)]
    pub const fn contains(self, idx: u8) -> bool {
        let word = idx / 64;
        let bit = 1u64 << ((idx % 64) as u64);
        let w = match word {
            0 => self.w0,
            1 => self.w1,
            2 => self.w2,
            _ => self.w3,
        };
        (w & bit) != 0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        ensures ok == upval_mask_is_subset_spec(self, other)
    ))]
    #[inline(always)]
    pub const fn is_subset_of(self, other: Self) -> bool {
        (self.w0 & !other.w0) == 0
            && (self.w1 & !other.w1) == 0
            && (self.w2 & !other.w2) == 0
            && (self.w3 & !other.w3) == 0
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures res == upval_mask_bitand_spec(self, other)
    ))]
    #[inline(always)]
    pub const fn bitand(self, other: Self) -> Self {
        Self {
            w0: self.w0 & other.w0,
            w1: self.w1 & other.w1,
            w2: self.w2 & other.w2,
            w3: self.w3 & other.w3,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures res == upval_mask_bitor_spec(self, other)
    ))]
    #[inline(always)]
    pub const fn bitor(self, other: Self) -> Self {
        Self {
            w0: self.w0 | other.w0,
            w1: self.w1 | other.w1,
            w2: self.w2 | other.w2,
            w3: self.w3 | other.w3,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok =>
        ensures ok == upval_mask_is_empty_spec(self)
    ))]
    #[inline(always)]
    pub const fn is_empty(self) -> bool {
        self.w0 == 0 && self.w1 == 0 && self.w2 == 0 && self.w3 == 0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == upval_mask_with_bit_spec(upval_mask_empty_spec(), idx)
))]
#[inline(always)]
pub const fn upval_mask_singleton(idx: u8) -> UpvalMask {
    UpvalMask {
        w0: 0,
        w1: 0,
        w2: 0,
        w3: 0,
    }
    .with_bit(idx)
}

impl UpvalDemands {
    pub const EMPTY: Self = Self {
        cell: UpvalMask::EMPTY,
        value: UpvalMask::EMPTY,
    };

    #[cfg_attr(verus_keep_ghost, verus_spec(res =>
        ensures
            res.cell == upval_mask_bitor_spec(self.cell, other.cell),
            res.value == upval_mask_bitor_spec(self.value, other.value),
    ))]
    #[inline(always)]
    pub const fn union(self, other: Self) -> Self {
        Self {
            cell: self.cell.bitor(other.cell),
            value: self.value.bitor(other.value),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn upval_mask_word_spec(m: UpvalMask, word: u8) -> u64 {
    if word == 0u8 {
        m.w0
    } else if word == 1u8 {
        m.w1
    } else if word == 2u8 {
        m.w2
    } else {
        m.w3
    }
}

pub open spec fn upval_mask_with_bit_spec(m: UpvalMask, idx: u8) -> UpvalMask {
    let word = idx / 64u8;
    let bit = 1u64 << ((idx % 64u8) as u64);
    if word == 0u8 {
        UpvalMask { w0: m.w0 | bit, w1: m.w1, w2: m.w2, w3: m.w3 }
    } else if word == 1u8 {
        UpvalMask { w0: m.w0, w1: m.w1 | bit, w2: m.w2, w3: m.w3 }
    } else if word == 2u8 {
        UpvalMask { w0: m.w0, w1: m.w1, w2: m.w2 | bit, w3: m.w3 }
    } else {
        UpvalMask { w0: m.w0, w1: m.w1, w2: m.w2, w3: m.w3 | bit }
    }
}

pub open spec fn upval_mask_contains_spec(m: UpvalMask, idx: u8) -> bool {
    let word = idx / 64u8;
    let bit = 1u64 << ((idx % 64u8) as u64);
    (upval_mask_word_spec(m, word) & bit) != 0u64
}

pub open spec fn upval_mask_is_subset_spec(a: UpvalMask, b: UpvalMask) -> bool {
    (a.w0 & !b.w0) == 0u64
        && (a.w1 & !b.w1) == 0u64
        && (a.w2 & !b.w2) == 0u64
        && (a.w3 & !b.w3) == 0u64
}

pub open spec fn upval_mask_bitand_spec(a: UpvalMask, b: UpvalMask) -> UpvalMask {
    UpvalMask {
        w0: a.w0 & b.w0,
        w1: a.w1 & b.w1,
        w2: a.w2 & b.w2,
        w3: a.w3 & b.w3,
    }
}

pub open spec fn upval_mask_bitor_spec(a: UpvalMask, b: UpvalMask) -> UpvalMask {
    UpvalMask {
        w0: a.w0 | b.w0,
        w1: a.w1 | b.w1,
        w2: a.w2 | b.w2,
        w3: a.w3 | b.w3,
    }
}

pub open spec fn upval_mask_empty_spec() -> UpvalMask {
    UpvalMask { w0: 0u64, w1: 0u64, w2: 0u64, w3: 0u64 }
}

pub open spec fn upval_mask_is_empty_spec(m: UpvalMask) -> bool {
    m.w0 == 0u64 && m.w1 == 0u64 && m.w2 == 0u64 && m.w3 == 0u64
}

proof fn lemma_u64_or_bit_sets_self(w: u64, shift: u64)
    requires
        shift < 64u64,
    ensures
        ((w | (1u64 << shift)) & (1u64 << shift)) != 0u64,
{
    assert(((w | (1u64 << shift)) & (1u64 << shift)) != 0u64) by (bit_vector)
        requires shift < 64u64;
}

proof fn lemma_u64_or_bit_preserves_other(w: u64, s1: u64, s2: u64)
    requires
        s1 < 64u64,
        s2 < 64u64,
        s1 != s2,
    ensures
        (((w | (1u64 << s1)) & (1u64 << s2)) != 0u64) == ((w & (1u64 << s2)) != 0u64),
{
    assert((((w | (1u64 << s1)) & (1u64 << s2)) != 0u64) == ((w & (1u64 << s2)) != 0u64)) by (bit_vector)
        requires
            s1 < 64u64,
            s2 < 64u64,
            s1 != s2;
}

pub proof fn lemma_upval_mask_with_bit_sound(m: UpvalMask, idx: u8)
    ensures
        upval_mask_contains_spec(upval_mask_with_bit_spec(m, idx), idx),
        forall|j: u8| j != idx ==> (
            upval_mask_contains_spec(upval_mask_with_bit_spec(m, idx), j)
                == upval_mask_contains_spec(m, j)
        ),
{
    let new_m = upval_mask_with_bit_spec(m, idx);
    let wi = idx / 64u8;
    let si = (idx % 64u8) as u64;
    let old_w = upval_mask_word_spec(m, wi);
    lemma_u64_or_bit_sets_self(old_w, si);
    assert forall|j: u8| j != idx implies (
        upval_mask_contains_spec(new_m, j) == upval_mask_contains_spec(m, j)
    ) by {
        let wj = j / 64u8;
        let sj = (j % 64u8) as u64;
        if wj == wi {
            assert(si != sj);
            lemma_u64_or_bit_preserves_other(old_w, si, sj);
        }
    };
}

proof fn lemma_u64_and_subset(x: u64, y: u64)
    ensures
        ((x & y) & !x) == 0u64,
        ((x & y) & !y) == 0u64,
{
    assert(((x & y) & !x) == 0u64 && ((x & y) & !y) == 0u64) by (bit_vector);
}

proof fn lemma_u64_or_superset(x: u64, y: u64)
    ensures
        (x & !(x | y)) == 0u64,
        (y & !(x | y)) == 0u64,
{
    assert((x & !(x | y)) == 0u64 && (y & !(x | y)) == 0u64) by (bit_vector);
}

pub proof fn lemma_bitand_subset(a: UpvalMask, b: UpvalMask)
    ensures
        upval_mask_is_subset_spec(upval_mask_bitand_spec(a, b), a),
        upval_mask_is_subset_spec(upval_mask_bitand_spec(a, b), b),
{
    lemma_u64_and_subset(a.w0, b.w0);
    lemma_u64_and_subset(a.w1, b.w1);
    lemma_u64_and_subset(a.w2, b.w2);
    lemma_u64_and_subset(a.w3, b.w3);
}

pub proof fn lemma_bitor_superset(a: UpvalMask, b: UpvalMask)
    ensures
        upval_mask_is_subset_spec(a, upval_mask_bitor_spec(a, b)),
        upval_mask_is_subset_spec(b, upval_mask_bitor_spec(a, b)),
{
    lemma_u64_or_superset(a.w0, b.w0);
    lemma_u64_or_superset(a.w1, b.w1);
    lemma_u64_or_superset(a.w2, b.w2);
    lemma_u64_or_superset(a.w3, b.w3);
}

proof fn lemma_u64_subset_refl(x: u64)
    ensures
        (x & !x) == 0u64,
{
    assert((x & !x) == 0u64) by (bit_vector);
}

pub proof fn lemma_upval_mask_subset_refl(m: UpvalMask)
    ensures
        upval_mask_is_subset_spec(m, m),
{
    lemma_u64_subset_refl(m.w0);
    lemma_u64_subset_refl(m.w1);
    lemma_u64_subset_refl(m.w2);
    lemma_u64_subset_refl(m.w3);
}

pub proof fn lemma_upval_mask_with_bit_superset(m: UpvalMask, idx: u8)
    ensures
        upval_mask_is_subset_spec(m, upval_mask_with_bit_spec(m, idx)),
{
    let bit = 1u64 << ((idx % 64u8) as u64);
    lemma_u64_subset_refl(m.w0);
    lemma_u64_subset_refl(m.w1);
    lemma_u64_subset_refl(m.w2);
    lemma_u64_subset_refl(m.w3);
    lemma_u64_or_superset(m.w0, bit);
    lemma_u64_or_superset(m.w1, bit);
    lemma_u64_or_superset(m.w2, bit);
    lemma_u64_or_superset(m.w3, bit);
}

/// Exact 35-entry `(bid, argc)` non-privileged `CallBuiltin` allowlist specification matching
/// `formal/IbexFormal/Verifier.lean`.
pub open spec fn is_allowed_call_builtin_spec(bid: u16, argc: u8) -> bool {
    (bid == 14u16 && argc >= 1u8)
    || (bid == 16u16 && argc == 1u8)
    || (bid == 98u16 && argc == 2u8)
    || (bid == 170u16 && argc <= 2u8)
    || (bid == 180u16 && argc == 1u8)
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
    || (bid == 571u16 && argc == 3u8)
    || (bid == 572u16 && (argc == 2u8 || argc == 3u8))
    || (bid == 574u16 && argc == 2u8)
    || (bid == 575u16 && argc == 2u8)
}

} // verus!

/// Explicit compiler-emitted `Opcode::CallBuiltin` allowlist (ID + arity).
///
/// Only compiler-generated helper IDs are permitted in bytecode `CallBuiltin` instructions;
/// all other `BuiltinId` variants (including host-bound dispatchers and internal Promise
/// executor/combinator callbacks) must only be invoked through host/VM-minted `NativeFnCell`s.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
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
        ok ==> bid != 573u16,  // AsyncFromSyncFulfill
        ok ==> bid <= 575u16,
))]
#[inline(always)]
pub const fn is_allowed_call_builtin(bid: u16, argc: u8) -> bool {
    match bid {
        14 => argc >= 1,               // ObjectAssign
        16 => argc == 1,               // ObjectFreeze
        98 => argc == 2,               // MathPow (intrinsic **)
        170 => argc <= 2,              // RegExpCtor
        180 => argc == 1,              // BigIntCtor (intrinsic BigInt literal / **)
        256 => argc == 1,              // ReflectOwnKeys
        261 => argc == 2,              // ObjectSetProto
        262 => argc == 3,              // ObjectDefineProp
        400 => argc == 0,              // PrivateBrandNew
        401..=403 => argc == 2,        // PrivateBrandInit / Get / Has
        404 => argc == 1,              // InternalThrowTypeError
        405 => argc == 2,              // HostCapResolve
        406 => argc == 1,              // InternalBytesFromHex
        407 => argc >= 1,              // ObjectRest
        408 => argc == 1 || argc == 2, // IsFastArray
        410 => argc == 3,              // RegExpLitTest
        411 => argc == 2,              // ArrayAppendIterable
        412 => argc >= 2,              // CallSuper
        413 => argc == 3,              // CallSuperSpread
        414 => argc == 0,              // CallArgc
        415 => argc == 2,              // CallSuperForward
        462 => argc == 0,              // GetNewTarget
        502 | 503 | 549 => argc == 1,  // TagArgumentsObj / SetGeneratorProto / ToPropertyKey
        550 => argc == 2,              // UpdateNumeric
        563 => argc == 3,              // SetFunctionName
        565 => argc == 1 || argc == 2, // GetTemplateObject
        568 => argc == 1,              // ForInKeys
        570 => argc == 1,              // HardenExportGraph
        571 => argc == 3,              // CreateDataProperty
        572 => argc == 2 || argc == 3, // AwaitPromiseThen
        574 => argc == 2,              // CopyDataProperties
        575 => argc == 2,              // IterRest
        _ => false,
    }
}

/// Overflow-safe Stage-1 section table range check: `off + count * stride <= total`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(end) =>
                (off as int) + (count as int) * (stride as int) == (end as int)
                && (end as int) <= (total as int),
            None =>
                (off as int) + (count as int) * (stride as int) > (total as int),
        }
))]
#[inline(always)]
pub const fn check_table_range(total: usize, off: u32, count: u32, stride: usize) -> Option<usize> {
    let span = match (count as usize).checked_mul(stride) {
        Some(s) => s,
        None => return None,
    };
    let end = match (off as usize).checked_add(span) {
        Some(e) => e,
        None => return None,
    };
    if end > total { None } else { Some(end) }
}

/// Pass-1 function register/parameter frame invariants (`1 <= num_regs <= 256` and `num_params <= num_regs`).
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (1u16 <= num_regs && num_regs <= 256u16 && num_params <= num_regs)
))]
#[inline(always)]
pub const fn check_num_regs_and_params(num_regs: u16, num_params: u16) -> bool {
    num_regs >= 1 && num_regs <= 256 && num_params <= num_regs
}

/// Pass-1 single register bounds check (`reg < num_regs`).
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ((reg as usize) < num_regs)
))]
#[inline(always)]
pub const fn check_reg_in_bounds(reg: u8, num_regs: usize) -> bool {
    (reg as usize) < num_regs
}

/// Pass-1 `Call`/`Construct` window bounds check (`base + 2 + argc <= num_regs`).
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ((base as int) + 2 + (argc as int) <= (num_regs as int))
))]
#[inline(always)]
pub const fn check_call_window(base: u8, argc: u8, num_regs: usize) -> bool {
    (base as usize) + 2 + (argc as usize) <= num_regs
}

/// Pass-1 `CallBuiltin` argument window bounds check (`base + argc <= num_regs`).
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == ((base as int) + (argc as int) <= (num_regs as int))
))]
#[inline(always)]
pub const fn check_builtin_window(base: u8, argc: u8, num_regs: usize) -> bool {
    (base as usize) + (argc as usize) <= num_regs
}

/// Overflow-safe Pass-2 relative jump target bounds check: returns `Some(tgt)` iff `0 <= src_pc + rel < code_len`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some(tgt) =>
                (tgt as int) == (src_pc as int) + (rel as int)
                && (tgt as int) < (code_len as int),
            None =>
                (src_pc as int) + (rel as int) < 0
                || (src_pc as int) + (rel as int) >= (code_len as int),
        }
))]
#[inline(always)]
pub const fn check_jump_target_in_bounds(
    src_pc: usize,
    rel: isize,
    code_len: usize,
) -> Option<usize> {
    if rel >= 0 {
        match src_pc.checked_add(rel as usize) {
            Some(tgt) => {
                if tgt < code_len {
                    Some(tgt)
                } else {
                    None
                }
            }
            None => None,
        }
    } else {
        let back: usize = if rel == isize::MIN {
            (isize::MAX as usize) + 1
        } else {
            (-rel) as usize
        };
        match src_pc.checked_sub(back) {
            Some(tgt) => {
                if tgt < code_len {
                    Some(tgt)
                } else {
                    None
                }
            }
            None => None,
        }
    }
}

/// Pass-3 exception handler structural bounds check.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures
        ok == (try_start < try_end
            && try_end <= code_len
            && handler_pc < code_len
            && (exc_reg as usize) < num_regs)
))]
#[inline(always)]
pub const fn check_exc_handler_bounds(
    try_start: usize,
    try_end: usize,
    handler_pc: usize,
    code_len: usize,
    exc_reg: u8,
    num_regs: usize,
) -> bool {
    try_start < try_end
        && try_end <= code_len
        && handler_pc < code_len
        && (exc_reg as usize) < num_regs
}

/// Pass-4 `PutOwnBySlot` receiver provenance gate: strictly requires `RegType::Object`.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok == (ty == RegType::Object)
))]
#[inline(always)]
pub const fn is_valid_put_own_by_slot_obj(ty: RegType) -> bool {
    matches!(ty, RegType::Object)
}

/// Pass-4 `LoadCell`/`StoreCell` operand check.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            CellCheckResult::OkCell => ty == RegType::Cell,
            CellCheckResult::DemandUpvalCell(u) =>
                ty == RegType::Upval(u) && !upval_mask_contains_spec(value_demands, u),
            CellCheckResult::UpvalConflict(u) =>
                ty == RegType::Upval(u) && upval_mask_contains_spec(value_demands, u),
            CellCheckResult::WrongType =>
                ty != RegType::Cell && !matches!(ty, RegType::Upval(_)),
        }
))]
#[inline(always)]
pub const fn check_cell_operand_kind(ty: RegType, value_demands: UpvalMask) -> CellCheckResult {
    match ty {
        RegType::Cell => CellCheckResult::OkCell,
        RegType::Upval(u) => {
            if value_demands.contains(u) {
                CellCheckResult::UpvalConflict(u)
            } else {
                CellCheckResult::DemandUpvalCell(u)
            }
        }
        _ => CellCheckResult::WrongType,
    }
}

/// Pass-4 general JS-value operand check: strictly rejects `RegType::Cell` and `RegType::Conflict`
/// (prevents `UpvalCell` escape to JS directly or across CFG merges), rejects `RegType::UninitClosure`,
/// rejects uninitialized closures when `enforce_complete`, and rejects upvalue kind conflicts against
/// `cell_demands` (for both singleton `Upval(u)` and merged `MaybeUpvals(m)`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (ty == RegType::Cell || ty == RegType::Conflict) ==> (res == JsValCheckResult::CellEscape),
        (ty == RegType::UninitClosure) ==> (res == JsValCheckResult::ClosureUninit),
        match res {
            JsValCheckResult::Ok =>
                ty != RegType::Cell
                && ty != RegType::Conflict
                && ty != RegType::UninitClosure
                && !matches!(ty, RegType::Upval(_))
                && !matches!(ty, RegType::MaybeUpvals(_))
                && (matches!(ty, RegType::Closure { .. }) ==> (!enforce_complete || closure_init)),
            JsValCheckResult::DemandUpvalValue(u) =>
                ty == RegType::Upval(u) && !upval_mask_contains_spec(cell_demands, u),
            JsValCheckResult::DemandUpvalValues(m) =>
                ty == RegType::MaybeUpvals(m)
                && upval_mask_is_empty_spec(upval_mask_bitand_spec(cell_demands, m)),
            JsValCheckResult::UpvalConflict(u) =>
                ty == RegType::Upval(u) && upval_mask_contains_spec(cell_demands, u),
            JsValCheckResult::UpvalMaskConflict => match ty {
                RegType::MaybeUpvals(m) =>
                    !upval_mask_is_empty_spec(upval_mask_bitand_spec(cell_demands, m)),
                _ => false,
            },
            JsValCheckResult::CellEscape => ty == RegType::Cell || ty == RegType::Conflict,
            JsValCheckResult::ClosureUninit => ty == RegType::UninitClosure,
            JsValCheckResult::ClosureMissingCells(cfn) =>
                enforce_complete && !closure_init && match ty {
                    RegType::Closure { fn_id, .. } => fn_id == cfn,
                    _ => false,
                },
        }
))]
#[inline(always)]
pub const fn check_js_val_operand_kind(
    ty: RegType,
    cell_demands: UpvalMask,
    enforce_complete: bool,
    closure_init: bool,
) -> JsValCheckResult {
    match ty {
        RegType::Any | RegType::Object | RegType::ConstStr(_) => JsValCheckResult::Ok,
        RegType::Upval(u) => {
            if cell_demands.contains(u) {
                JsValCheckResult::UpvalConflict(u)
            } else {
                JsValCheckResult::DemandUpvalValue(u)
            }
        }
        RegType::MaybeUpvals(m) => {
            if cell_demands.bitand(m).is_empty() {
                JsValCheckResult::DemandUpvalValues(m)
            } else {
                JsValCheckResult::UpvalMaskConflict
            }
        }
        RegType::Cell | RegType::Conflict => JsValCheckResult::CellEscape,
        RegType::UninitClosure => JsValCheckResult::ClosureUninit,
        RegType::Closure { fn_id, .. } => {
            if enforce_complete && !closure_init {
                JsValCheckResult::ClosureMissingCells(fn_id)
            } else {
                JsValCheckResult::Ok
            }
        }
    }
}

/// Pass-4 CFG merge lattice join over `RegType`.
///
/// Proves:
/// - `Object` and `Cell` provenance are strictly preserved only when BOTH paths carry them.
/// - `UninitClosure` is an absorbing top taint element across all joins.
/// - `Cell` joined with ANY non-`Cell` NEVER silently collapses to `Any`, `Object`, `ConstStr`,
///   `Upval`, `MaybeUpvals`, or `Closure` (always taints to `Conflict` or `UninitClosure`).
/// - `Conflict` is absorbing below `UninitClosure`.
/// - `Upval(u)` and `MaybeUpvals(m)` NEVER silently collapse to `Any`: every upvalue index is
///   preserved in `MaybeUpvals` (or taints to `Conflict`/`UninitClosure`) so reads after a merge
///   always propagate `UpvalDemands.value` and catch cell/value conflicts.
/// - Joining two closures for the same `(fn_id, nuv)` intersects their `cell_init` masks.
/// - Joining any uninitialized closure with another type NEVER silently collapses to `Any`,
///   `Object`, or `Cell` (always taints to `UninitClosure`).
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        (res == RegType::Object) ==> (a == RegType::Object && b == RegType::Object),
        (res == RegType::Cell) ==> (a == RegType::Cell && b == RegType::Cell),
        (a == RegType::UninitClosure || b == RegType::UninitClosure) ==> (res == RegType::UninitClosure),
        (a == RegType::Conflict || b == RegType::Conflict) ==> (res == RegType::Conflict || res == RegType::UninitClosure),
        (a == b) ==> (res == a),
        (a != b && (a == RegType::Cell || b == RegType::Cell)) ==> (res == RegType::Conflict || res == RegType::UninitClosure),
        (a != b && matches!(a, RegType::Closure { .. }) && !a_init) ==> (
            res != RegType::Any && res != RegType::Object && res != RegType::Cell
        ),
        (a != b && matches!(b, RegType::Closure { .. }) && !b_init) ==> (
            res != RegType::Any && res != RegType::Object && res != RegType::Cell
        ),
        match a {
            RegType::Upval(u) =>
                res == RegType::Upval(u)
                || res == RegType::Conflict
                || res == RegType::UninitClosure
                || match res {
                    RegType::MaybeUpvals(m) =>
                        m == upval_mask_with_bit_spec(upval_mask_empty_spec(), u)
                        || match b {
                            RegType::Upval(u2) =>
                                m == upval_mask_with_bit_spec(upval_mask_with_bit_spec(upval_mask_empty_spec(), u), u2),
                            RegType::MaybeUpvals(mb) =>
                                m == upval_mask_with_bit_spec(mb, u),
                            _ => false,
                        },
                    _ => false,
                },
            RegType::MaybeUpvals(ma) =>
                res == RegType::Conflict
                || res == RegType::UninitClosure
                || match res {
                    RegType::MaybeUpvals(m) =>
                        m == ma
                        || match b {
                            RegType::Upval(u2) => m == upval_mask_with_bit_spec(ma, u2),
                            RegType::MaybeUpvals(mb) => m == upval_mask_bitor_spec(ma, mb),
                            _ => false,
                        },
                    _ => false,
                },
            _ => true,
        },
        match b {
            RegType::Upval(u) =>
                res == RegType::Upval(u)
                || res == RegType::Conflict
                || res == RegType::UninitClosure
                || match res {
                    RegType::MaybeUpvals(m) =>
                        m == upval_mask_with_bit_spec(upval_mask_empty_spec(), u)
                        || match a {
                            RegType::Upval(u1) =>
                                m == upval_mask_with_bit_spec(upval_mask_with_bit_spec(upval_mask_empty_spec(), u1), u),
                            RegType::MaybeUpvals(ma) =>
                                m == upval_mask_with_bit_spec(ma, u),
                            _ => false,
                        },
                    _ => false,
                },
            RegType::MaybeUpvals(mb) =>
                res == RegType::Conflict
                || res == RegType::UninitClosure
                || match res {
                    RegType::MaybeUpvals(m) =>
                        m == mb
                        || match a {
                            RegType::Upval(u1) => m == upval_mask_with_bit_spec(mb, u1),
                            RegType::MaybeUpvals(ma) => m == upval_mask_bitor_spec(ma, mb),
                            _ => false,
                        },
                    _ => false,
                },
            _ => true,
        },
))]
#[inline(always)]
pub const fn join_reg_type_core(a: RegType, b: RegType, a_init: bool, b_init: bool) -> RegType {
    match (a, b) {
        (RegType::UninitClosure, _) | (_, RegType::UninitClosure) => RegType::UninitClosure,
        (
            RegType::Closure {
                fn_id: f1,
                nuv: n1,
                cell_init: c1,
            },
            RegType::Closure {
                fn_id: f2,
                nuv: n2,
                cell_init: c2,
            },
        ) => {
            if f1 == f2 && n1 == n2 {
                if c1.w0 == c2.w0 && c1.w1 == c2.w1 && c1.w2 == c2.w2 && c1.w3 == c2.w3 {
                    a
                } else {
                    RegType::Closure {
                        fn_id: f1,
                        nuv: n1,
                        cell_init: c1.bitand(c2),
                    }
                }
            } else if a_init && b_init {
                RegType::Any
            } else {
                RegType::UninitClosure
            }
        }
        (RegType::Closure { .. }, other) => {
            if !a_init {
                RegType::UninitClosure
            } else {
                match other {
                    RegType::Cell | RegType::Conflict => RegType::Conflict,
                    RegType::Upval(u) => RegType::MaybeUpvals(upval_mask_singleton(u)),
                    RegType::MaybeUpvals(m) => RegType::MaybeUpvals(m),
                    _ => RegType::Any,
                }
            }
        }
        (other, RegType::Closure { .. }) => {
            if !b_init {
                RegType::UninitClosure
            } else {
                match other {
                    RegType::Cell | RegType::Conflict => RegType::Conflict,
                    RegType::Upval(u) => RegType::MaybeUpvals(upval_mask_singleton(u)),
                    RegType::MaybeUpvals(m) => RegType::MaybeUpvals(m),
                    _ => RegType::Any,
                }
            }
        }
        (RegType::Conflict, _) | (_, RegType::Conflict) => RegType::Conflict,
        (RegType::Cell, RegType::Cell) => RegType::Cell,
        (RegType::Cell, _) | (_, RegType::Cell) => RegType::Conflict,
        (RegType::Upval(u1), RegType::Upval(u2)) => {
            if u1 == u2 {
                RegType::Upval(u1)
            } else {
                RegType::MaybeUpvals(upval_mask_singleton(u1).with_bit(u2))
            }
        }
        (RegType::MaybeUpvals(m1), RegType::MaybeUpvals(m2)) => {
            if m1.w0 == m2.w0 && m1.w1 == m2.w1 && m1.w2 == m2.w2 && m1.w3 == m2.w3 {
                RegType::MaybeUpvals(m1)
            } else {
                RegType::MaybeUpvals(m1.bitor(m2))
            }
        }
        (RegType::MaybeUpvals(m), RegType::Upval(u))
        | (RegType::Upval(u), RegType::MaybeUpvals(m)) => RegType::MaybeUpvals(m.with_bit(u)),
        (RegType::Upval(u), _) | (_, RegType::Upval(u)) => {
            RegType::MaybeUpvals(upval_mask_singleton(u))
        }
        (RegType::MaybeUpvals(m), _) | (_, RegType::MaybeUpvals(m)) => RegType::MaybeUpvals(m),
        (RegType::Object, RegType::Object) => RegType::Object,
        (RegType::ConstStr(s1), RegType::ConstStr(s2)) => {
            if s1 == s2 {
                RegType::ConstStr(s1)
            } else {
                RegType::Any
            }
        }
        _ => RegType::Any,
    }
}
