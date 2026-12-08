//! Verified pristine lockdown `Math.*` recognition and C11 inline codegen (`LLP 0018.003`).
//!
//! Shared across `emit.rs`, `fast_leaf.rs`, and `loop_emit_cfg.rs` so all three tiers emit
//! identical ES2024 IEEE-754 exact expressions (`-ffp-contract=off -fno-fast-math`) gated on
//! `VM_FLAG_MATH_PRISTINE_LOCKED` and `r{obj} == (PTAG_OBJECT | (uint64_t)vm->math_obj)`.
//!
//! @ref LLP 0018.003#21-verified-pristine-lockdown-math-devirtualization-vmstatevm_fast_flags--gc-rooted-vmstatemath_obj — AOT Math.* inlining

use crate::analyze::{DecodedOp, FuncAnalysis, op_use_def};
use ibex_bc::ModuleView;
use std::collections::HashMap;

#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub enum MathOp {
    Abs,
    Sqrt,
    Floor,
    Ceil,
    Trunc,
    Round,
    Exp,
    Cos,
    Sin,
    Log,
    Clz32,
    Fround,
    Min2,
    Max2,
    Imul2,
}

impl MathOp {
    #[inline]
    pub(crate) fn arity(self) -> u8 {
        match self {
            Self::Min2 | Self::Max2 | Self::Imul2 => 2,
            _ => 1,
        }
    }
}

/// Match an inlinable `Math.<name>` with exact argument count `argc`.
pub(crate) fn match_math_op(name: &str, argc: u8) -> Option<MathOp> {
    match (name, argc) {
        ("abs", 1) => Some(MathOp::Abs),
        ("sqrt", 1) => Some(MathOp::Sqrt),
        ("floor", 1) => Some(MathOp::Floor),
        ("ceil", 1) => Some(MathOp::Ceil),
        ("trunc", 1) => Some(MathOp::Trunc),
        ("round", 1) => Some(MathOp::Round),
        ("exp", 1) => Some(MathOp::Exp),
        ("cos", 1) => Some(MathOp::Cos),
        ("sin", 1) => Some(MathOp::Sin),
        ("log", 1) => Some(MathOp::Log),
        ("clz32", 1) => Some(MathOp::Clz32),
        ("fround", 1) => Some(MathOp::Fround),
        ("min", 2) => Some(MathOp::Min2),
        ("max", 2) => Some(MathOp::Max2),
        ("imul", 2) => Some(MathOp::Imul2),
        _ => None,
    }
}

/// Emit an ES2024-exact IEEE-754 C11 `double` expression for `op` operating on `double` C exprs.
pub(crate) fn emit_math_c_expr(op: MathOp, a0: &str, a1: Option<&str>) -> String {
    match op {
        MathOp::Abs => format!("fabs({a0})"),
        MathOp::Sqrt => format!("sqrt({a0})"),
        MathOp::Floor => format!("floor({a0})"),
        MathOp::Ceil => format!("ceil({a0})"),
        MathOp::Trunc => format!("trunc({a0})"),
        MathOp::Round => format!("ibex_math_round({a0})"),
        MathOp::Exp => format!("exp({a0})"),
        MathOp::Cos => format!("cos({a0})"),
        MathOp::Sin => format!("sin({a0})"),
        MathOp::Log => format!("log({a0})"),
        MathOp::Clz32 => format!("ibex_math_clz32({a0})"),
        MathOp::Fround => format!("(double)(float)({a0})"),
        MathOp::Min2 => format!("ibex_math_min({a0}, {})", a1.unwrap()),
        MathOp::Max2 => format!("ibex_math_max({a0}, {})", a1.unwrap()),
        MathOp::Imul2 => format!("ibex_math_imul({a0}, {})", a1.unwrap()),
    }
}

#[derive(Copy, Clone, Debug)]
pub(crate) struct MathGetPlan {
    pub(crate) slot: usize,
    pub(crate) obj_reg: u8,
    pub(crate) elide_get: bool,
}

#[derive(Copy, Clone, Debug)]
pub(crate) struct MathCallSite {
    pub(crate) slot: usize,
    pub(crate) op: MathOp,
    pub(crate) elide_get: bool,
    pub(crate) atom: u16,
    pub(crate) ic: u16,
}

#[derive(Default)]
pub(crate) struct MathCallPlan {
    pub(crate) num_slots: usize,
    pub(crate) by_get: HashMap<usize, MathGetPlan>,
    pub(crate) by_call: HashMap<usize, MathCallSite>,
}

fn is_pure_no_safepoint_arg_op(op: &DecodedOp) -> bool {
    matches!(
        op,
        DecodedOp::Mov { .. }
            | DecodedOp::LoadUndef(_)
            | DecodedOp::LoadNull(_)
            | DecodedOp::LoadTrue(_)
            | DecodedOp::LoadFalse(_)
            | DecodedOp::LoadI8 { .. }
            | DecodedOp::LoadI32 { .. }
            | DecodedOp::LoadConstF64 { .. }
            | DecodedOp::LoadThis(_)
            | DecodedOp::LoadArgCount(_)
    )
}

fn is_control_flow_op(op: &DecodedOp) -> bool {
    matches!(
        op,
        DecodedOp::Jmp { .. }
            | DecodedOp::JTrue { .. }
            | DecodedOp::JFalse { .. }
            | DecodedOp::JLess { .. }
            | DecodedOp::JLessN { .. }
            | DecodedOp::JLeN { .. }
            | DecodedOp::IncAndJLessN { .. }
            | DecodedOp::JStrictEq { .. }
            | DecodedOp::JStrictNeq { .. }
            | DecodedOp::Ret(_)
            | DecodedOp::RetUndef
            | DecodedOp::Throw(_)
    )
}

/// Resolve an ASCII `.ibc` string table entry by ID.
#[inline]
pub(crate) fn ascii_string_at<'a>(view: &'a ModuleView<'a>, id: u16) -> Option<&'a str> {
    let se = view.string_entry(id as u32)?;
    if se.is_two_byte {
        return None;
    }
    std::str::from_utf8(se.raw).ok()
}

/// Plan straight-line `GetById(base, obj, "exp"|"min"|...)` + `Call(dst, base, 1|2)` sites.
///
/// Always evaluates the receiver check `r{obj} == vm->math_obj` at the `GetById` PC before any
/// argument expressions execute so ES2024 evaluation order (`null.exp(sideEffect())`) is exact.
pub(crate) fn plan_math_calls(view: &ModuleView<'_>, fa: &FuncAnalysis) -> MathCallPlan {
    let mut plan = MathCallPlan::default();
    let insts = &fa.insts;
    let n = insts.len();
    for get_idx in 0..n {
        let DecodedOp::GetById {
            dst: fn_r,
            obj: obj_r,
            atom,
            ic,
        } = insts[get_idx].op
        else {
            continue;
        };
        let Some(name) = ascii_string_at(view, atom) else {
            continue;
        };
        if match_math_op(name, 1).is_none() && match_math_op(name, 2).is_none() {
            continue;
        }
        // Scan forward within the same straight-line basic block for the matching `Call`.
        let mut elide_get = true;
        let max_j = (get_idx + 13).min(n);
        for (j, inst_j) in insts.iter().enumerate().take(max_j).skip(get_idx + 1) {
            if fa.label_pcs.contains(&inst_j.pc) {
                break;
            }
            if let DecodedOp::Call { dst, base, argc } = inst_j.op
                && base == fn_r
            {
                if let Some(mop) = match_math_op(name, argc)
                    // `fn_r` must not stay live after `Call` (unless overwritten by `dst`).
                    && (dst == fn_r || !fa.live_after[j].contains(fn_r))
                {
                    let slot = plan.num_slots;
                    plan.num_slots += 1;
                    plan.by_get.insert(
                        get_idx,
                        MathGetPlan {
                            slot,
                            obj_reg: obj_r,
                            elide_get,
                        },
                    );
                    plan.by_call.insert(
                        j,
                        MathCallSite {
                            slot,
                            op: mop,
                            elide_get,
                            atom,
                            ic: ic as u16,
                        },
                    );
                }
                break;
            }
            if is_control_flow_op(&inst_j.op) {
                break;
            }
            // If `fn_r` is read or written by an intervening instruction, abort pairing.
            let (uses, defs) = op_use_def(inst_j.op, fa.meta.num_regs);
            if uses.contains(fn_r) || defs.contains(fn_r) {
                break;
            }
            if !is_pure_no_safepoint_arg_op(&inst_j.op) {
                elide_get = false;
            }
        }
    }
    plan
}
