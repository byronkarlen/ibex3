//! Speculative zero-frame-overhead fast-leaf AOT call inlining.
//!
//! Generates `static __attribute__((always_inline)) inline int {prefix}_fast_leaf_{fn_id}(...)`
//! for small, loop-free, exception-free leaf functions (including arithmetic, bitwise ops,
//! upvalue/cell reads, forward branches, comparisons, read-only `GetById` PIC hits, and
//! bump-allocated nursery objects/closures initialized solely via `PutOwnBySlot` on fresh
//! allocations). On any non-fast operand, PIC miss, or nursery/GC-stress fallback, `FL_BAIL()`
//! rolls back `vm->nursery_ptr` to its entry watermark and returns `0` with ZERO observable
//! side effects (never mutating pre-existing heap cells, `budget`, or `vm` state), allowing
//! the caller to fall through seamlessly to the exact standard `CallFrame` path.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — sound speculative AOT leaf inlining

use crate::analyze::{DecodedOp, FuncAnalysis, op_use_def};
use crate::loop_opt::canonical_f64_bits;
use crate::math_opt::{emit_math_c_expr, plan_math_calls};
use ibex_bc::ModuleView;
use std::collections::BTreeMap;
use std::fmt::Write;

/// Maximum bytecode byte length for a speculative fast-leaf function.
///
/// @ref LLP 0018.000#24-4-arg-math-capable-fast_leaf-cratesibex-aotsrcfast_leafrs — raised for 4-arg Math leaves
pub const MAX_FAST_LEAF_CODE_LEN: u32 = 160;

/// Maximum decoded instruction count for a speculative fast-leaf function.
pub const MAX_FAST_LEAF_INSTS: usize = 64;

/// Maximum virtual register count for a speculative fast-leaf function.
pub const MAX_FAST_LEAF_REGS: u16 = 24;

/// Maximum fast-leaf dispatch entries inlined directly at each callsite.
pub const MAX_INLINE_FAST_LEAVES: usize = 8;

/// Maximum fast-leaf functions routed through the shared per-module `{prefix}_dispatch_fast_leaf`
/// helper (zero per-callsite code bloat on large multi-function bundles).
pub const MAX_DISPATCH_FAST_LEAVES: usize = 64;

/// Returns `true` when `op` is supported by the speculative fast-leaf emitter
/// (forward-only jumps; `PutOwnBySlot` is validated separately against freshly allocated
/// nursery objects so pre-existing heap state is never mutated).
fn is_fast_leaf_op(op: &DecodedOp, pc: usize) -> bool {
    match *op {
        DecodedOp::Ret(_)
        | DecodedOp::RetUndef
        | DecodedOp::Mov { .. }
        | DecodedOp::LoadUndef(_)
        | DecodedOp::LoadNull(_)
        | DecodedOp::LoadTrue(_)
        | DecodedOp::LoadFalse(_)
        | DecodedOp::LoadZero(_)
        | DecodedOp::LoadI8 { .. }
        | DecodedOp::LoadI32 { .. }
        | DecodedOp::LoadConstF64 { .. }
        | DecodedOp::LoadStr { .. }
        | DecodedOp::LoadGlobal(_)
        | DecodedOp::LoadThis(_)
        | DecodedOp::GetUpval { .. }
        | DecodedOp::LoadCell { .. }
        | DecodedOp::Add { .. }
        | DecodedOp::AddN { .. }
        | DecodedOp::Sub { .. }
        | DecodedOp::SubN { .. }
        | DecodedOp::Mul { .. }
        | DecodedOp::MulN { .. }
        | DecodedOp::Div { .. }
        | DecodedOp::DivN { .. }
        | DecodedOp::Mod { .. }
        | DecodedOp::Neg { .. }
        | DecodedOp::AddI8N { .. }
        | DecodedOp::BitAndI8N { .. }
        | DecodedOp::BitAnd { .. }
        | DecodedOp::BitOr { .. }
        | DecodedOp::BitXor { .. }
        | DecodedOp::BitNot { .. }
        | DecodedOp::Shl { .. }
        | DecodedOp::Shr { .. }
        | DecodedOp::UShr { .. }
        | DecodedOp::Not { .. }
        | DecodedOp::TypeOf { .. }
        | DecodedOp::Eq { .. }
        | DecodedOp::Neq { .. }
        | DecodedOp::StrictEq { .. }
        | DecodedOp::StrictNeq { .. }
        | DecodedOp::Lt { .. }
        | DecodedOp::Le { .. }
        | DecodedOp::Gt { .. }
        | DecodedOp::Ge { .. }
        | DecodedOp::GetById { .. }
        | DecodedOp::GetGlobalById { .. }
        | DecodedOp::GetByVal { .. }
        | DecodedOp::GetLength { .. }
        | DecodedOp::NewObjectWithBuffer { .. }
        | DecodedOp::PutOwnBySlot { .. } => true,

        DecodedOp::Jmp { target }
        | DecodedOp::Jmp32 { target }
        | DecodedOp::JTrue { target, .. }
        | DecodedOp::JFalse { target, .. }
        | DecodedOp::JLess { target, .. }
        | DecodedOp::JLessN { target, .. }
        | DecodedOp::JLeN { target, .. }
        | DecodedOp::JStrictEq { target, .. }
        | DecodedOp::JStrictNeq { target, .. } => target > pc,

        _ => false,
    }
}

/// Returns `true` when `fa` is eligible for speculative zero-frame fast-leaf emission.
///
/// Exactness invariant: every eligible function is loop-free, call-free, and handler-free,
/// never mutates pre-existing heap objects (`PutOwnBySlot` is only permitted on nursery
/// objects freshly allocated in the same straight-line block and rolled back on bailout),
/// so its exact deterministic fuel cost is strictly `1` (the call entry itself).
pub fn is_fast_leaf_candidate(view: &ModuleView<'_>, fa: &FuncAnalysis) -> bool {
    if fa.has_loops
        || !fa.handlers.is_empty()
        || (fa.meta.flags & (ibex_bc::FUNC_FLAG_CLASS_CTOR | ibex_bc::FUNC_FLAG_NEEDS_ARGC)) != 0
        || fa.meta.code_len > MAX_FAST_LEAF_CODE_LEN
        || fa.insts.len() > MAX_FAST_LEAF_INSTS
        || fa.meta.num_regs > MAX_FAST_LEAF_REGS
        || fa.meta.num_params > 4
    {
        return false;
    }
    let math_plan = plan_math_calls(view, fa);
    let mut fresh_mask: u32 = 0;
    for (inst_idx, inst) in fa.insts.iter().enumerate() {
        if fa.label_pcs.contains(&inst.pc) {
            fresh_mask = 0;
        }
        let is_planned_math_call = matches!(inst.op, DecodedOp::Call { .. })
            && math_plan.by_call.contains_key(&inst_idx);
        if !is_planned_math_call && !is_fast_leaf_op(&inst.op, inst.pc) {
            return false;
        }
        match inst.op {
            DecodedOp::NewObjectWithBuffer { dst, .. } => {
                if dst >= 24 {
                    return false;
                }
                fresh_mask |= 1u32 << dst;
            }
            DecodedOp::PutOwnBySlot { obj, .. } => {
                if obj >= 24 || (fresh_mask & (1u32 << obj)) == 0 {
                    return false;
                }
            }
            DecodedOp::Mov { dst, src } => {
                if dst >= 24 || src >= 24 {
                    return false;
                }
                if (fresh_mask & (1u32 << src)) != 0 {
                    fresh_mask |= 1u32 << dst;
                } else {
                    fresh_mask &= !(1u32 << dst);
                }
            }
            DecodedOp::Ret(_) | DecodedOp::RetUndef | DecodedOp::Jmp { .. } | DecodedOp::Jmp32 { .. } => {
                fresh_mask = 0;
            }
            _ => {
                let (_, defs) = op_use_def(inst.op, fa.meta.num_regs);
                for r in defs.iter() {
                    if r >= 24 {
                        return false;
                    }
                    fresh_mask &= !(1u32 << r);
                }
            }
        }
    }
    true
}

/// Returns `true` iff `fa` is a pure non-allocating `fast_leaf` (zero GC safepoints, safe to
/// hoist inside unboxed `0018.001` loops!).
#[inline]
pub fn is_pure_noalloc_fast_leaf(fa: &FuncAnalysis) -> bool {
    fa.is_fast_leaf
        && !fa
            .insts
            .iter()
            .any(|i| matches!(i.op, DecodedOp::NewObjectWithBuffer { .. }))
}

/// Emit an inline pure fast truthiness check storing `0`/`1` into `out_var`, or
/// immediately bailing from the fast leaf on unhandled tags (BigInt/Symbol).
fn emit_fast_truthy(out: &mut String, reg: u8, out_var: &str) {
    let _ = writeln!(out, "    uint32_t {out_var};");
    let _ = writeln!(out, "    if (r{reg} < FIRST_TAG_BITS) {{ double _td = u64_to_f64(r{reg}); {out_var} = (_td != 0.0 && _td == _td) ? 1u : 0u; }}");
    let _ = writeln!(out, "    else if (r{reg} == ETAG_TRUE) {{ {out_var} = 1u; }}");
    let _ = writeln!(out, "    else if (r{reg} == ETAG_FALSE || r{reg} == ETAG_UNDEFINED || r{reg} == ETAG_NULL || r{reg} == ETAG_EMPTY) {{ {out_var} = 0u; }}");
    let _ = writeln!(out, "    else if ((r{reg} & PTAG_MASK) == PTAG_STRING) {{ uint32_t _tl; memcpy(&_tl, cage + (uint32_t)r{reg} + 4, 4); {out_var} = _tl != 0u; }}");
    let _ = writeln!(out, "    else if ((r{reg} & PTAG_MASK) == PTAG_OBJECT) {{ {out_var} = 1u; }}");
    let _ = writeln!(out, "    else {{ FL_BAIL(); }}");
}

/// Emit an always-inline speculative fast-leaf helper.
///
/// Returns `1` and writes `*out_ret` on fast-path completion, or returns `0` immediately
/// with zero side effects (rolling back any speculative nursery bump) so the caller falls
/// through to the standard `CallFrame` path.
pub fn emit_fast_leaf_helper(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    prefix: &str,
) {
    let fn_id = fa.fn_id;
    let nregs = fa.meta.num_regs as usize;
    let has_alloc = fa
        .insts
        .iter()
        .any(|i| matches!(i.op, DecodedOp::NewObjectWithBuffer { .. }));
    let always_inline = fa.meta.code_len <= 80 && !has_alloc;
    let fn_attr = if always_inline {
        "static __attribute__((always_inline)) inline"
    } else {
        "static __attribute__((unused))"
    };
    let _ = writeln!(
        out,
        "{fn_attr} int {prefix}_fast_leaf_{fn_id}(VmState *vm, uint8_t *cage, uint32_t cl_off, Pic4 *ics, uint64_t this_v, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *out_ret) {{"
    );
    let _ = writeln!(
        out,
        "    (void)vm; (void)cage; (void)cl_off; (void)ics; (void)this_v; (void)a0; (void)a1; (void)a2; (void)a3;"
    );
    if has_alloc {
        let _ = writeln!(out, "    uint32_t _fl_np0 = vm->nursery_ptr;");
        let _ = writeln!(out, "#define FL_BAIL() do {{ vm->nursery_ptr = _fl_np0; return 0; }} while (0)");
    } else {
        let _ = writeln!(out, "#define FL_BAIL() return 0");
    }
    for r in 0..nregs {
        let init = match r {
            0 => "a0",
            1 => "a1",
            2 => "a2",
            3 => "a3",
            _ => "ETAG_UNDEFINED",
        };
        let _ = writeln!(out, "    uint64_t r{r} = {init};");
    }
    let math_plan = plan_math_calls(view, fa);

    // Intra-basic-block Same-Object GetById Shape CSE:
    // Because fast-leaf NEVER invokes a slow path, GC, or mutation, once `r{obj}` is
    // verified as `PTAG_OBJECT` + `CELL_OBJECT` in the current straight-line block,
    // its `(obj_ptr, shape_id, inline_cap)` stays unconditionally valid until a label
    // or a write to `r{obj}`!
    let mut cached_objs: BTreeMap<u8, usize> = BTreeMap::new();
    let mut next_cse_id: usize = 0;

    for (inst_idx, inst) in fa.insts.iter().enumerate() {
        let pc = inst.pc;
        if fa.label_pcs.contains(&pc) {
            cached_objs.clear();
            let _ = writeln!(out, "L_fl_pc_{pc}: ;");
        }
        match inst.op {
            DecodedOp::Ret(reg) => {
                let _ = writeln!(out, "    *out_ret = r{reg}; return 1;");
                cached_objs.clear();
            }
            DecodedOp::RetUndef => {
                let _ = writeln!(out, "    *out_ret = ETAG_UNDEFINED; return 1;");
                cached_objs.clear();
            }
            DecodedOp::Mov { dst, src } => {
                let _ = writeln!(out, "    r{dst} = r{src};");
            }
            DecodedOp::LoadUndef(dst) => {
                let _ = writeln!(out, "    r{dst} = ETAG_UNDEFINED;");
            }
            DecodedOp::LoadNull(dst) => {
                let _ = writeln!(out, "    r{dst} = ETAG_NULL;");
            }
            DecodedOp::LoadTrue(dst) => {
                let _ = writeln!(out, "    r{dst} = ETAG_TRUE;");
            }
            DecodedOp::LoadFalse(dst) => {
                let _ = writeln!(out, "    r{dst} = ETAG_FALSE;");
            }
            DecodedOp::LoadZero(dst) => {
                let _ = writeln!(out, "    r{dst} = UINT64_C(0);");
            }
            DecodedOp::LoadI8 { dst, imm } => {
                let bits = (imm as f64).to_bits();
                let _ = writeln!(out, "    r{dst} = UINT64_C(0x{bits:016x});");
            }
            DecodedOp::LoadI32 { dst, imm } => {
                let bits = (imm as f64).to_bits();
                let _ = writeln!(out, "    r{dst} = UINT64_C(0x{bits:016x});");
            }
            DecodedOp::LoadConstF64 { dst, idx } => {
                let bits = canonical_f64_bits(view.const_f64(idx).unwrap_or(f64::NAN));
                let _ = writeln!(out, "    r{dst} = UINT64_C(0x{bits:016x});");
            }
            DecodedOp::LoadStr { dst, sid } => {
                let _ = writeln!(
                    out,
                    "    {{ uint32_t _sp = vm->mod_strings[{sid}u]; if (__builtin_expect(_sp == 0u, 0)) FL_BAIL(); r{dst} = PTAG_STRING | (uint64_t)_sp; }}"
                );
            }
            DecodedOp::LoadGlobal(dst) => {
                let _ = writeln!(out, "    r{dst} = PTAG_OBJECT | (uint64_t)vm->global_obj;");
            }
            DecodedOp::LoadThis(dst) => {
                let _ = writeln!(out, "    r{dst} = this_v;");
            }
            DecodedOp::GetUpval { dst, idx } => {
                let _ = writeln!(
                    out,
                    "    {{ uint32_t _sv; memcpy(&_sv, cage + cl_off + 24u + (size_t){idx}u * 4u, 4); r{dst} = unpack_sv(cage, _sv); }}"
                );
            }
            DecodedOp::LoadCell { dst, cell } => {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect((r{cell} & PTAG_MASK) != PTAG_CELL || (uint32_t)r{cell} == 0u, 0)) FL_BAIL();"
                );
                let _ = writeln!(
                    out,
                    "    {{ uint32_t _sv; memcpy(&_sv, cage + (uint32_t)r{cell} + 8u, 4); r{dst} = unpack_sv(cage, _sv); }}"
                );
            }

            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => {
                emit_fl_bin_arith(out, dst, a, b, "+");
            }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => {
                emit_fl_bin_arith(out, dst, a, b, "-");
            }
            DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => {
                emit_fl_bin_arith(out, dst, a, b, "*");
            }
            DecodedOp::Div { dst, a, b } | DecodedOp::DivN { dst, a, b } => {
                emit_fl_bin_arith(out, dst, a, b, "/");
            }
            DecodedOp::Mod { dst, a, b } => {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect(!((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)), 0)) FL_BAIL();"
                );
                let _ = writeln!(
                    out,
                    "    r{dst} = f64_to_u64(fmod(u64_to_f64(r{a}), u64_to_f64(r{b})));"
                );
            }
            DecodedOp::Neg { dst, src } => {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect(!(r{src} < FIRST_TAG_BITS), 0)) FL_BAIL();"
                );
                let _ = writeln!(out, "    r{dst} = f64_to_u64(-u64_to_f64(r{src}));");
            }
            DecodedOp::AddI8N { dst, src, imm } => {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect(!(r{src} < FIRST_TAG_BITS), 0)) FL_BAIL();"
                );
                let _ = writeln!(
                    out,
                    "    r{dst} = f64_to_u64(u64_to_f64(r{src}) + (double)({imm}));"
                );
            }
            DecodedOp::BitAndI8N { dst, src, imm } => {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect(!(r{src} < FIRST_TAG_BITS), 0)) FL_BAIL();"
                );
                let _ = writeln!(
                    out,
                    "    {{ double _da = u64_to_f64(r{src}); r{dst} = f64_to_u64((double)(js_to_i32(_da) & (int32_t)({imm}))); }}"
                );
            }
            DecodedOp::BitAnd { dst, a, b } => {
                emit_fl_bit_binop(out, dst, a, b, "(double)(js_to_i32(_da) & js_to_i32(_db))");
            }
            DecodedOp::BitOr { dst, a, b } => {
                emit_fl_bit_binop(out, dst, a, b, "(double)(js_to_i32(_da) | js_to_i32(_db))");
            }
            DecodedOp::BitXor { dst, a, b } => {
                emit_fl_bit_binop(out, dst, a, b, "(double)(js_to_i32(_da) ^ js_to_i32(_db))");
            }
            DecodedOp::Shl { dst, a, b } => {
                emit_fl_bit_binop(
                    out,
                    dst,
                    a,
                    b,
                    "(double)(int32_t)((uint32_t)js_to_i32(_da) << ((uint32_t)js_to_i32(_db) & 31u))",
                );
            }
            DecodedOp::Shr { dst, a, b } => {
                emit_fl_bit_binop(
                    out,
                    dst,
                    a,
                    b,
                    "(double)(js_to_i32(_da) >> ((uint32_t)js_to_i32(_db) & 31u))",
                );
            }
            DecodedOp::UShr { dst, a, b } => {
                emit_fl_bit_binop(
                    out,
                    dst,
                    a,
                    b,
                    "(double)(((uint32_t)js_to_i32(_da)) >> ((uint32_t)js_to_i32(_db) & 31u))",
                );
            }
            DecodedOp::BitNot { dst, src } => {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect(!(r{src} < FIRST_TAG_BITS), 0)) FL_BAIL();"
                );
                let _ = writeln!(
                    out,
                    "    r{dst} = f64_to_u64((double)(~js_to_i32(u64_to_f64(r{src}))));"
                );
            }
            DecodedOp::Not { dst, src } => {
                out.push_str("    {\n");
                emit_fast_truthy(out, src, "_nt");
                let _ = writeln!(out, "    r{dst} = _nt ? ETAG_FALSE : ETAG_TRUE; }}");
            }
            DecodedOp::TypeOf { dst, src } => {
                let _ = writeln!(out, "    r{dst} = inline_typeof_val(vm, cage, r{src});");
            }

            DecodedOp::Eq { dst, a, b } => emit_fl_num_cmp(out, dst, a, b, "=="),
            DecodedOp::Neq { dst, a, b } => emit_fl_num_cmp(out, dst, a, b, "!="),
            DecodedOp::Lt { dst, a, b } => emit_fl_num_cmp(out, dst, a, b, "<"),
            DecodedOp::Le { dst, a, b } => emit_fl_num_cmp(out, dst, a, b, "<="),
            DecodedOp::Gt { dst, a, b } => emit_fl_num_cmp(out, dst, a, b, ">"),
            DecodedOp::Ge { dst, a, b } => emit_fl_num_cmp(out, dst, a, b, ">="),
            DecodedOp::StrictEq { dst, a, b } => emit_fl_strict_eq(out, dst, a, b, false),
            DecodedOp::StrictNeq { dst, a, b } => emit_fl_strict_eq(out, dst, a, b, true),

            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => {
                let _ = writeln!(out, "    goto L_fl_pc_{target};");
                cached_objs.clear();
            }
            DecodedOp::JTrue { cond, target } => {
                out.push_str("    {\n");
                emit_fast_truthy(out, cond, "_jt");
                let _ = writeln!(out, "    if (_jt) goto L_fl_pc_{target}; }}");
            }
            DecodedOp::JFalse { cond, target } => {
                out.push_str("    {\n");
                emit_fast_truthy(out, cond, "_jf");
                let _ = writeln!(out, "    if (!_jf) goto L_fl_pc_{target}; }}");
            }
            DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect(!((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)), 0)) FL_BAIL();"
                );
                let _ = writeln!(
                    out,
                    "    if (u64_to_f64(r{a}) < u64_to_f64(r{b})) goto L_fl_pc_{target};"
                );
            }
            DecodedOp::JLeN { a, b, target } => {
                let _ = writeln!(
                    out,
                    "    if (__builtin_expect(!((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)), 0)) FL_BAIL();"
                );
                let _ = writeln!(
                    out,
                    "    if (u64_to_f64(r{a}) <= u64_to_f64(r{b})) goto L_fl_pc_{target};"
                );
            }
            DecodedOp::JStrictEq { a, b, target } => {
                emit_fl_jstrict(out, a, b, target, false);
            }
            DecodedOp::JStrictNeq { a, b, target } => {
                emit_fl_jstrict(out, a, b, target, true);
            }

            DecodedOp::GetLength { dst, obj } => {
                let _ = writeln!(out, "    if ((r{obj} & PTAG_MASK) == PTAG_OBJECT) {{");
                let _ = writeln!(out, "        const uint8_t *_o = cage + (uint32_t)r{obj}; uint32_t _m; memcpy(&_m, _o, 4); uint32_t _k = _m & 0xffu;");
                let _ = writeln!(out, "        if (__builtin_expect(_k == CELL_ARRAY, 1)) {{ uint32_t _l; memcpy(&_l, _o + 4, 4); r{dst} = f64_to_u64((double)_l); }}");
                let _ = writeln!(out, "        else if (_k == CELL_TYPED_ARRAY && (_m & FLAG_TA_AUTO_LEN) == 0u) {{ uint32_t _ab, _tp; memcpy(&_ab, _o + 8, 4); memcpy(&_tp, _o + 32, 4); if (_ab == 0u || _tp != 0u) FL_BAIL(); uint32_t _am, _aept; memcpy(&_am, cage + _ab, 4); memcpy(&_aept, cage + _ab + 16, 4); if (_aept == 0u || (_am & FLAG_AB_RESIZABLE) != 0u) FL_BAIL(); uint32_t _l; memcpy(&_l, _o + 4, 4); r{dst} = f64_to_u64((double)_l); }} else FL_BAIL();");
                let _ = writeln!(out, "    }} else if ((r{obj} & PTAG_MASK) == PTAG_STRING) {{");
                let _ = writeln!(out, "        uint32_t _l; memcpy(&_l, cage + (uint32_t)r{obj} + 4, 4); r{dst} = f64_to_u64((double)_l);");
                let _ = writeln!(out, "    }} else FL_BAIL();");
            }

            DecodedOp::NewObjectWithBuffer { dst, tid } => {
                let _ = writeln!(out, "    {{ ObjTmplEntry *_te = &vm->obj_tmpls[{tid}u];");
                let _ = writeln!(out, "      if (__builtin_expect(vm->gc_stress || !_te->ready || (uint64_t)vm->nursery_ptr + (uint64_t)_te->alloc_bytes > (uint64_t)vm->nursery_end, 0)) FL_BAIL();");
                let _ = writeln!(out, "      uint32_t _off = vm->nursery_ptr; vm->nursery_ptr = _off + _te->alloc_bytes;");
                let _ = writeln!(out, "      uint8_t *_p = cage + _off; uint16_t _ic = _te->inline_cap;");
                let _ = writeln!(out, "      uint32_t _m = CELL_OBJECT | ((uint32_t)_ic << 16), _z = 0u, _pr = vm->object_proto;");
                let _ = writeln!(out, "      memcpy(_p, &_m, 4); memcpy(_p + 4, &_te->shape_id, 4); memcpy(_p + 8, &_z, 4); memcpy(_p + 12, &_pr, 4);");
                let _ = writeln!(out, "      copy_slots_fast(_p + 16, _te->slots, _ic);");
                let _ = writeln!(out, "      r{dst} = PTAG_OBJECT | (uint64_t)_off; }}");
            }

            DecodedOp::PutOwnBySlot { obj, slot, val } => {
                let _ = writeln!(out, "    {{ uint32_t _off = (uint32_t)r{obj}; uint8_t *_o = cage + _off;");
                let _ = writeln!(out, "      uint32_t _m; memcpy(&_m, _o, 4); uint32_t _sv;");
                let _ = writeln!(out, "      if (__builtin_expect({slot}u >= (_m >> 16) || !try_pack_sv_fast(vm, cage, r{val}, &_sv), 0)) FL_BAIL();");
                let _ = writeln!(out, "      memcpy(_o + 16 + (size_t){slot}u * 4u, &_sv, 4); }}");
            }

            DecodedOp::GetByVal { dst, obj, key } => {
                let _ = writeln!(out, "    if (__builtin_expect(((r{obj} & PTAG_MASK) != PTAG_OBJECT) | (r{key} >= FIRST_TAG_BITS), 0)) FL_BAIL();");
                let _ = writeln!(out, "    {{ const uint8_t *_vo = cage + (uint32_t)r{obj}; uint32_t _vm; memcpy(&_vm, _vo, 4); uint32_t _vk = _vm & 0xffu;");
                let _ = writeln!(out, "      double _kd = u64_to_f64(r{key}); if (__builtin_expect(!(_kd >= 0.0 && _kd <= 2147483647.0), 0)) FL_BAIL();");
                let _ = writeln!(out, "      int32_t _si = (int32_t)_kd; if (__builtin_expect((double)_si != _kd, 0)) FL_BAIL();");
                let _ = writeln!(out, "      uint32_t _idx = (uint32_t)_si, _vlen; memcpy(&_vlen, _vo + 4, 4);");
                let _ = writeln!(out, "      if (_vk == CELL_ARRAY && _idx < _vlen) {{");
                let _ = writeln!(out, "          uint32_t _st; memcpy(&_st, _vo + 12, 4); uint16_t _ek = (uint16_t)(_vm >> 16);");
                let _ = writeln!(out, "          if (_ek == 0u) {{ uint32_t _dl; memcpy(&_dl, cage + _st + 8, 4); if (__builtin_expect(_idx >= _dl, 0)) FL_BAIL(); double _dv; memcpy(&_dv, cage + _st + 16 + (size_t)_idx * 8u, 8); r{dst} = f64_to_u64(_dv); }}");
                let _ = writeln!(out, "          else {{ uint32_t _sl; memcpy(&_sl, cage + _st + 8, 4); if (__builtin_expect(_idx >= _sl, 0)) FL_BAIL(); uint32_t _sv; memcpy(&_sv, cage + _st + 16 + (size_t)_idx * 4u, 4); if (__builtin_expect(_sv == SV_EMPTY, 0)) FL_BAIL(); r{dst} = unpack_sv(cage, _sv); }}");
                let _ = writeln!(out, "      }} else if (_vk == CELL_TYPED_ARRAY && _idx < _vlen) {{");
                let _ = writeln!(out, "          uint64_t _tv; if (!inline_ta_get(vm, cage, _vo, _vm, _idx, &_tv)) FL_BAIL(); r{dst} = _tv;");
                let _ = writeln!(out, "      }} else FL_BAIL(); }}");
            }

            DecodedOp::GetGlobalById { dst, ic, .. } => {
                let _ = writeln!(out, "    {{ const uint8_t *_go = cage + vm->global_obj; uint32_t _gm, _gsh; memcpy(&_gm, _go, 4); memcpy(&_gsh, _go + 4, 4); uint32_t _gic = _gm >> 16;");
                let _ = writeln!(out, "      const Pic4 *_pic = &ics[{ic}u]; int _hit = 0;");
                let _ = writeln!(out, "      if (__builtin_expect(_pic->entries[0].shape_id == _gsh && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[0].slot < _gic, 1)) {{");
                let _ = writeln!(out, "          uint32_t _sv; memcpy(&_sv, _go + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
                let _ = writeln!(out, "      }} else {{");
                let _ = writeln!(out, "          for (int _k = 0; _k < 4; _k++) {{");
                let _ = writeln!(out, "              if (_pic->entries[_k].shape_id == _gsh) {{");
                let _ = writeln!(out, "                  uint32_t _kd = _pic->entries[_k].kind_epoch & 0xffu;");
                let _ = writeln!(out, "                  if (_kd == PIC_OWN_INLINE && _pic->entries[_k].slot < _gic) {{");
                let _ = writeln!(out, "                      uint32_t _sv; memcpy(&_sv, _go + 16 + (size_t)_pic->entries[_k].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
                let _ = writeln!(out, "                  }} else if (_kd == PIC_OWN_OVERFLOW && _gic == _pic->entries[_k].aux_u32) {{");
                let _ = writeln!(out, "                      uint32_t _ov; memcpy(&_ov, _go + 8, 4); uint32_t _sv; memcpy(&_sv, cage + _ov + 16 + (size_t)_pic->entries[_k].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
                let _ = writeln!(out, "                  }} break;");
                let _ = writeln!(out, "              }}");
                let _ = writeln!(out, "          }}");
                let _ = writeln!(out, "      }} if (!_hit) FL_BAIL(); }}");
            }

            DecodedOp::GetById { dst, obj, ic, .. } => {
                if math_plan.by_get.contains_key(&inst_idx) {
                    // Verify pristine locked Math at the GetById PC (exact ES2024 evaluation order!).
                    let _ = writeln!(
                        out,
                        "    if (__builtin_expect(((vm->vm_fast_flags & VM_FLAG_MATH_PRISTINE_LOCKED) == 0u) | (r{obj} != (PTAG_OBJECT | (uint64_t)vm->math_obj)), 0)) FL_BAIL();"
                    );
                    let _ = writeln!(out, "    r{dst} = ETAG_UNDEFINED;");
                } else {
                    let cse_id = if let Some(&existing) = cached_objs.get(&obj) {
                        existing
                    } else {
                        let id = next_cse_id;
                        next_cse_id += 1;
                        let _ = writeln!(
                            out,
                            "    if (__builtin_expect((r{obj} & PTAG_MASK) != PTAG_OBJECT, 0)) FL_BAIL();"
                        );
                        let _ = writeln!(
                            out,
                            "    const uint8_t *_fo_{id} = cage + (uint32_t)r{obj}; uint32_t _fm_{id}; memcpy(&_fm_{id}, _fo_{id}, 4);"
                        );
                        let _ = writeln!(
                            out,
                            "    if (__builtin_expect((_fm_{id} & 0xffu) != CELL_OBJECT, 0)) FL_BAIL();"
                        );
                        let _ = writeln!(
                            out,
                            "    uint32_t _fsh_{id}; memcpy(&_fsh_{id}, _fo_{id} + 4, 4); uint32_t _fic_{id} = _fm_{id} >> 16;"
                        );
                        if dst != obj {
                            cached_objs.insert(obj, id);
                        }
                        id
                    };
                    emit_fl_pic_load(out, dst, ic, cse_id);
                }
            }

            DecodedOp::Call { dst, base, .. } => {
                let mc = math_plan.by_call.get(&inst_idx).expect("only planned Math calls allowed in fast_leaf");
                let a0 = base + 2;
                if mc.op.arity() == 2 {
                    let a1 = base + 3;
                    let _ = writeln!(out, "    if (__builtin_expect(!((r{a0} < FIRST_TAG_BITS) & (r{a1} < FIRST_TAG_BITS)), 0)) FL_BAIL();");
                    let expr = emit_math_c_expr(mc.op, &format!("u64_to_f64(r{a0})"), Some(&format!("u64_to_f64(r{a1})")));
                    let _ = writeln!(out, "    r{dst} = f64_to_u64({expr});");
                } else {
                    let _ = writeln!(out, "    if (__builtin_expect(r{a0} >= FIRST_TAG_BITS, 0)) FL_BAIL();");
                    let expr = emit_math_c_expr(mc.op, &format!("u64_to_f64(r{a0})"), None);
                    let _ = writeln!(out, "    r{dst} = f64_to_u64({expr});");
                }
            }

            _ => unreachable!("unexpected op in fast_leaf helper: {:?}", inst.op),
        }

        // Remove any cached object register overwritten by this instruction.
        let (_, defs) = op_use_def(inst.op, fa.meta.num_regs);
        for r in defs.iter() {
            cached_objs.remove(&r);
        }
    }

    let _ = writeln!(out, "    *out_ret = ETAG_UNDEFINED; return 1;");
    let _ = writeln!(out, "#undef FL_BAIL");
    let _ = writeln!(out, "}}\n");
}

/// Emit a single shared per-module fast-leaf dispatcher for bundles with >8 leaf functions,
/// enabling zero-frame fast-leaf execution across `compact_call` and normal calls without `.text` bloat.
pub fn emit_fast_leaf_dispatcher(out: &mut String, prefix: &str, dispatch_leaves: &[u32]) {
    let _ = writeln!(
        out,
        "static __attribute__((noinline, unused)) int {prefix}_dispatch_fast_leaf(VmState *vm, uint8_t *cage, uint32_t cfid, uint32_t cl_off, uint64_t tv, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t *out_ret) {{"
    );
    if dispatch_leaves.is_empty() {
        let _ = writeln!(out, "    (void)vm; (void)cage; (void)cfid; (void)cl_off; (void)tv; (void)a0; (void)a1; (void)a2; (void)a3; (void)out_ret; return 0;");
        let _ = writeln!(out, "}}\n");
        return;
    }
    let _ = writeln!(out, "    switch (cfid) {{");
    for &lid in dispatch_leaves {
        let _ = writeln!(
            out,
            "        case {lid}u: {{ FuncExecMeta *lfm = &vm->funcs[{lid}u]; return (__builtin_expect(lfm->aot_fn == {prefix}_fn_{lid}, 1)) ? {prefix}_fast_leaf_{lid}(vm, cage, cl_off, lfm->ics, tv, a0, a1, a2, a3, out_ret) : 0; }}"
        );
    }
    let _ = writeln!(out, "        default: return 0;");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}\n");
}

fn emit_fl_bin_arith(out: &mut String, dst: u8, a: u8, b: u8, op: &str) {
    let _ = writeln!(
        out,
        "    if (__builtin_expect(!((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)), 0)) FL_BAIL();"
    );
    let _ = writeln!(
        out,
        "    r{dst} = f64_to_u64(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));"
    );
}

fn emit_fl_bit_binop(out: &mut String, dst: u8, a: u8, b: u8, expr: &str) {
    let _ = writeln!(
        out,
        "    if (__builtin_expect(!((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)), 0)) FL_BAIL();"
    );
    let _ = writeln!(
        out,
        "    {{ double _da = u64_to_f64(r{a}), _db = u64_to_f64(r{b}); r{dst} = f64_to_u64({expr}); }}"
    );
}

fn emit_fl_num_cmp(out: &mut String, dst: u8, a: u8, b: u8, op: &str) {
    let _ = writeln!(
        out,
        "    if (__builtin_expect(!((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)), 0)) FL_BAIL();"
    );
    let _ = writeln!(
        out,
        "    r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {op} u64_to_f64(r{b}));"
    );
}

fn emit_fl_strict_eq(out: &mut String, dst: u8, a: u8, b: u8, negate: bool) {
    let (cmp, same, diff) = if negate { ("!=", "0u", "1u") } else { ("==", "1u", "0u") };
    let _ = writeln!(out, "    if ((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)) {{ r{dst} = ETAG_BOOL | (uint32_t)(u64_to_f64(r{a}) {cmp} u64_to_f64(r{b})); }}");
    let _ = writeln!(out, "    else if (r{a} == r{b}) {{ r{dst} = ETAG_BOOL | {same}; }}");
    let _ = writeln!(out, "    else if (((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "        const uint8_t *_sa = cage + (uint32_t)r{a}, *_sb = cage + (uint32_t)r{b};");
    let _ = writeln!(out, "        uint32_t _ma, _mb; memcpy(&_ma, _sa, 4); memcpy(&_mb, _sb, 4);");
    let _ = writeln!(out, "        if (((_ma & 0x05ffu) == CELL_STRING_INLINE) & ((_mb & 0x05ffu) == CELL_STRING_INLINE)) {{");
    let _ = writeln!(out, "            uint32_t _la, _lb; memcpy(&_la, _sa + 12, 4); memcpy(&_lb, _sb + 12, 4);");
    let _ = writeln!(out, "            uint32_t _eq = (_la == _lb && (_la == 0u || memcmp(_sa + 16, _sb + 16, _la) == 0)) ? 1u : 0u;");
    if negate {
        let _ = writeln!(out, "            r{dst} = ETAG_BOOL | (_eq ^ 1u);");
    } else {
        let _ = writeln!(out, "            r{dst} = ETAG_BOOL | _eq;");
    }
    let _ = writeln!(out, "        }} else FL_BAIL();");
    let _ = writeln!(out, "    }} else if (((r{a} & PTAG_MASK) == PTAG_BIGINT) & ((r{b} & PTAG_MASK) == PTAG_BIGINT)) {{ FL_BAIL(); }}");
    let _ = writeln!(out, "    else {{ r{dst} = ETAG_BOOL | {diff}; }}");
}

fn emit_fl_jstrict(out: &mut String, a: u8, b: u8, target: usize, negate: bool) {
    let cond = if negate { "!_eq" } else { "_eq" };
    let _ = writeln!(out, "    {{ uint32_t _eq;");
    let _ = writeln!(out, "      if ((r{a} < FIRST_TAG_BITS) & (r{b} < FIRST_TAG_BITS)) _eq = (uint32_t)(u64_to_f64(r{a}) == u64_to_f64(r{b}));");
    let _ = writeln!(out, "      else if (r{a} == r{b}) _eq = 1u;");
    let _ = writeln!(out, "      else if (((r{a} & PTAG_MASK) == PTAG_STRING) & ((r{b} & PTAG_MASK) == PTAG_STRING)) {{");
    let _ = writeln!(out, "          const uint8_t *_sa = cage + (uint32_t)r{a}, *_sb = cage + (uint32_t)r{b};");
    let _ = writeln!(out, "          uint32_t _ma, _mb; memcpy(&_ma, _sa, 4); memcpy(&_mb, _sb, 4);");
    let _ = writeln!(out, "          if (((_ma & 0x05ffu) == CELL_STRING_INLINE) & ((_mb & 0x05ffu) == CELL_STRING_INLINE)) {{");
    let _ = writeln!(out, "              uint32_t _la, _lb; memcpy(&_la, _sa + 12, 4); memcpy(&_lb, _sb + 12, 4);");
    let _ = writeln!(out, "              _eq = (_la == _lb && (_la == 0u || memcmp(_sa + 16, _sb + 16, _la) == 0)) ? 1u : 0u;");
    let _ = writeln!(out, "          }} else FL_BAIL();");
    let _ = writeln!(out, "      }} else if (((r{a} & PTAG_MASK) == PTAG_BIGINT) & ((r{b} & PTAG_MASK) == PTAG_BIGINT)) FL_BAIL();");
    let _ = writeln!(out, "      else _eq = 0u;");
    let _ = writeln!(out, "      if ({cond}) goto L_fl_pc_{target}; }}");
}

fn emit_fl_pic_load(out: &mut String, dst: u8, ic: u8, cse_id: usize) {
    let _ = writeln!(out, "    {{ const Pic4 *_pic = &ics[{ic}u];");
    let _ = writeln!(out, "      if (__builtin_expect(_pic->entries[0].shape_id == _fsh_{cse_id} && (_pic->entries[0].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[0].slot < _fic_{cse_id}, 1)) {{");
    let _ = writeln!(out, "          uint32_t _sv; memcpy(&_sv, _fo_{cse_id} + 16 + (size_t)_pic->entries[0].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv);");
    let _ = writeln!(out, "      }} else if (_pic->entries[1].shape_id == _fsh_{cse_id} && (_pic->entries[1].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[1].slot < _fic_{cse_id}) {{");
    let _ = writeln!(out, "          uint32_t _sv; memcpy(&_sv, _fo_{cse_id} + 16 + (size_t)_pic->entries[1].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv);");
    let _ = writeln!(out, "      }} else if (_pic->entries[2].shape_id == _fsh_{cse_id} && (_pic->entries[2].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[2].slot < _fic_{cse_id}) {{");
    let _ = writeln!(out, "          uint32_t _sv; memcpy(&_sv, _fo_{cse_id} + 16 + (size_t)_pic->entries[2].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv);");
    let _ = writeln!(out, "      }} else if (_pic->entries[3].shape_id == _fsh_{cse_id} && (_pic->entries[3].kind_epoch & 0xffu) == PIC_OWN_INLINE && _pic->entries[3].slot < _fic_{cse_id}) {{");
    let _ = writeln!(out, "          uint32_t _sv; memcpy(&_sv, _fo_{cse_id} + 16 + (size_t)_pic->entries[3].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv);");
    let _ = writeln!(out, "      }} else {{");
    let _ = writeln!(out, "          int _hit = 0;");
    let _ = writeln!(out, "          for (int _k = 0; _k < 4; _k++) {{");
    let _ = writeln!(out, "              if (_pic->entries[_k].shape_id == _fsh_{cse_id}) {{");
    let _ = writeln!(out, "                  uint32_t _ke = _pic->entries[_k].kind_epoch, _kd = _ke & 0xffu;");
    let _ = writeln!(out, "                  if (_kd == PIC_OWN_OVERFLOW && __builtin_expect(_fic_{cse_id} == _pic->entries[_k].aux_u32, 1)) {{");
    let _ = writeln!(out, "                      uint32_t _ov; memcpy(&_ov, _fo_{cse_id} + 8, 4); uint32_t _sv; memcpy(&_sv, cage + _ov + 16 + (size_t)_pic->entries[_k].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "                  }} else if (_kd == PIC_PROTO_INLINE && (_ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                      uint32_t _sv; memcpy(&_sv, cage + _pic->entries[_k].aux_u32 + 16 + (size_t)_pic->entries[_k].slot * 4u, 4); r{dst} = unpack_sv(cage, _sv); _hit = 1;");
    let _ = writeln!(out, "                  }} else if (_kd == PIC_ABSENT && (_ke >> 8) == (vm->proto_epoch & 0x00ffffffu)) {{");
    let _ = writeln!(out, "                      r{dst} = ETAG_UNDEFINED; _hit = 1;");
    let _ = writeln!(out, "                  }}");
    let _ = writeln!(out, "                  break;");
    let _ = writeln!(out, "              }}");
    let _ = writeln!(out, "          }}");
    let _ = writeln!(out, "          if (!_hit) FL_BAIL();");
    let _ = writeln!(out, "      }} }}");
}

/// Pre-validated TypedArray-view raw worker plan (`LLP 0019.001` §2.2).
#[derive(Clone, Debug)]
pub struct RawTypedLeafInfo {
    pub fn_id: u32,
    pub arr_param: u8,
    pub uses_math: bool,
    pub math_global_ics: Vec<u8>,
}

/// Recognize a pure `!has_alloc` `fast_leaf` whose sole non-numeric parameter is a read-only
/// TypedArray / `PackedDoubles` `arr_param`, enabling a zero-boxing raw C worker.
// @ref LLP 0019.001#2-settled-design-post-5-seat-panel — raw TypedArray leaf analysis
pub fn analyze_raw_typed_leaf(
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
) -> Option<RawTypedLeafInfo> {
    if !is_pure_noalloc_fast_leaf(fa)
        || fa.meta.num_upvalues != 0
        || fa.meta.num_params == 0
        || fa.meta.num_params > 4
        || fa.meta.code_len > 128
    {
        return None;
    }
    let math_plan = plan_math_calls(view, fa);
    let mut math_this_regs = std::collections::BTreeSet::new();
    for &cidx in math_plan.by_call.keys() {
        if let DecodedOp::Call { base, .. } = fa.insts[cidx].op {
            math_this_regs.insert(base + 1);
        }
    }
    let mut arr_param: Option<u8> = None;
    let mut math_global_ics = std::collections::BTreeSet::new();
    let mut math_regs = std::collections::BTreeSet::new();
    for (idx, inst) in fa.insts.iter().enumerate() {
        if let Some(mg) = math_plan.by_get.get(&idx) {
            if !math_regs.contains(&mg.obj_reg) {
                return None;
            }
            continue;
        }
        if math_plan.by_call.contains_key(&idx) {
            continue;
        }
        match inst.op {
            DecodedOp::LoadUndef(dst) if math_this_regs.contains(&dst) => {}
            DecodedOp::GetGlobalById { dst, atom, ic } => {
                if crate::math_opt::ascii_string_at(view, atom) != Some("Math") {
                    return None;
                }
                math_regs.insert(dst);
                math_global_ics.insert(ic);
            }
            DecodedOp::GetByVal { obj, .. } => {
                if u16::from(obj) >= fa.meta.num_params {
                    return None;
                }
                match arr_param {
                    None => arr_param = Some(obj),
                    Some(p) if p == obj => {}
                    _ => return None,
                }
            }
            DecodedOp::LoadZero(_)
            | DecodedOp::LoadI8 { .. }
            | DecodedOp::LoadI32 { .. }
            | DecodedOp::LoadConstF64 { .. }
            | DecodedOp::Mov { .. }
            | DecodedOp::Add { .. }
            | DecodedOp::AddN { .. }
            | DecodedOp::Sub { .. }
            | DecodedOp::SubN { .. }
            | DecodedOp::Mul { .. }
            | DecodedOp::MulN { .. }
            | DecodedOp::Div { .. }
            | DecodedOp::DivN { .. }
            | DecodedOp::Mod { .. }
            | DecodedOp::Neg { .. }
            | DecodedOp::AddI8N { .. }
            | DecodedOp::BitAndI8N { .. }
            | DecodedOp::BitAnd { .. }
            | DecodedOp::BitOr { .. }
            | DecodedOp::BitXor { .. }
            | DecodedOp::BitNot { .. }
            | DecodedOp::Shl { .. }
            | DecodedOp::Shr { .. }
            | DecodedOp::UShr { .. }
            | DecodedOp::Jmp { .. }
            | DecodedOp::Jmp32 { .. }
            | DecodedOp::JLess { .. }
            | DecodedOp::JLessN { .. }
            | DecodedOp::JLeN { .. }
            | DecodedOp::JStrictEq { .. }
            | DecodedOp::JStrictNeq { .. }
            | DecodedOp::Ret(_) => {}
            _ => return None,
        }
    }
    let ap = arr_param?;
    for (idx, inst) in fa.insts.iter().enumerate() {
        if math_plan.by_get.contains_key(&idx)
            || math_plan.by_call.contains_key(&idx)
            || matches!(inst.op, DecodedOp::GetByVal { .. } | DecodedOp::GetGlobalById { .. })
        {
            let (_, defs) = op_use_def(inst.op, fa.meta.num_regs);
            if defs.contains(ap) {
                return None;
            }
            if let DecodedOp::GetByVal { key, .. } = inst.op
                && key == ap
            {
                return None;
            }
            continue;
        }
        let (uses, defs) = op_use_def(inst.op, fa.meta.num_regs);
        if uses.contains(ap) || defs.contains(ap) {
            return None;
        }
    }
    Some(RawTypedLeafInfo {
        fn_id: fa.fn_id,
        arr_param: ap,
        uses_math: !math_plan.by_call.is_empty(),
        math_global_ics: math_global_ics.into_iter().collect(),
    })
}

/// Emit `static __attribute__((always_inline)) inline int {prefix}_fast_leaf_raw_{fn_id}(...)`
/// operating directly on pre-validated `(_tdp, _tlen, _ttk)` and unboxed `double` arguments.
pub fn emit_raw_typed_leaf_helper(
    out: &mut String,
    view: &ModuleView<'_>,
    fa: &FuncAnalysis,
    info: &RawTypedLeafInfo,
    prefix: &str,
) {
    let fn_id = fa.fn_id;
    let nregs = fa.meta.num_regs as usize;
    let math_plan = plan_math_calls(view, fa);
    let _ = writeln!(
        out,
        "static __attribute__((always_inline)) inline int {prefix}_fast_leaf_raw_{fn_id}(const uint8_t * restrict _tdp, uint32_t _tlen, uint16_t _ttk, double _da0, double _da1, double _da2, double _da3, double *out_ret) {{"
    );
    let _ = writeln!(
        out,
        "    (void)_tdp; (void)_tlen; (void)_ttk; (void)_da0; (void)_da1; (void)_da2; (void)_da3;"
    );
    for r in 0..nregs {
        if r as u8 == info.arr_param {
            continue;
        }
        let init = match r {
            0 => "_da0",
            1 => "_da1",
            2 => "_da2",
            3 => "_da3",
            _ => "0.0",
        };
        let _ = writeln!(out, "    double _d{r} = {init}; (void)_d{r};");
    }
    for (idx, inst) in fa.insts.iter().enumerate() {
        let pc = inst.pc;
        if fa.label_pcs.contains(&pc) {
            let _ = writeln!(out, "L_rl_pc_{pc}: ;");
        }
        if math_plan.by_get.contains_key(&idx)
            || matches!(inst.op, DecodedOp::GetGlobalById { .. } | DecodedOp::LoadUndef(_))
        {
            continue;
        }
        if let Some(mc) = math_plan.by_call.get(&idx) {
            if let DecodedOp::Call { dst, base, .. } = inst.op {
                let a0 = base + 2;
                let a1 = if mc.op.arity() == 2 {
                    Some(format!("_d{}", base + 3))
                } else {
                    None
                };
                let expr = emit_math_c_expr(mc.op, &format!("_d{a0}"), a1.as_deref());
                let _ = writeln!(out, "    _d{dst} = {expr};");
            }
            continue;
        }
        match inst.op {
            DecodedOp::GetByVal { dst, key, .. } => {
                let _ = writeln!(
                    out,
                    "    {{ double _kd = _d{key}; int32_t _si = (_kd >= 0.0 && _kd <= 2147483647.0) ? (int32_t)_kd : -1;"
                );
                let _ = writeln!(
                    out,
                    "      if (__builtin_expect(_si < 0 || (double)_si != _kd || (uint32_t)_si >= _tlen, 0)) return 0;"
                );
                let _ = writeln!(out, "      uint32_t _ix = (uint32_t)_si;");
                let _ = writeln!(out, "      if (__builtin_expect(_ttk == 8u || _ttk == 255u, 1)) {{ memcpy(&_d{dst}, _tdp + (size_t)_ix * 8u, 8); }}");
                let _ = writeln!(out, "      else if (_ttk == 0u || _ttk == 2u) {{ _d{dst} = (double)_tdp[_ix]; }}");
                let _ = writeln!(out, "      else if (_ttk == 5u) {{ int32_t _iv; memcpy(&_iv, _tdp + (size_t)_ix * 4u, 4); _d{dst} = (double)_iv; }}");
                let _ = writeln!(out, "      else if (_ttk == 6u) {{ uint32_t _uv; memcpy(&_uv, _tdp + (size_t)_ix * 4u, 4); _d{dst} = (double)_uv; }}");
                let _ = writeln!(out, "      else {{ uint16_t _uv; memcpy(&_uv, _tdp + (size_t)_ix * 2u, 2); _d{dst} = (double)_uv; }} }}");
            }
            DecodedOp::LoadZero(d) => { let _ = writeln!(out, "    _d{d} = 0.0;"); }
            DecodedOp::LoadI8 { dst, imm } => { let _ = writeln!(out, "    _d{dst} = {:.1};", imm as f64); }
            DecodedOp::LoadI32 { dst, imm } => { let _ = writeln!(out, "    _d{dst} = (double)({imm});"); }
            DecodedOp::LoadConstF64 { dst, idx: ci } => {
                let bits = canonical_f64_bits(view.const_f64(ci).unwrap_or(f64::NAN));
                let _ = writeln!(out, "    _d{dst} = u64_to_f64(UINT64_C(0x{bits:016x}));");
            }
            DecodedOp::Mov { dst, src } => { let _ = writeln!(out, "    _d{dst} = _d{src};"); }
            DecodedOp::Add { dst, a, b } | DecodedOp::AddN { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = _d{a} + _d{b};"); }
            DecodedOp::Sub { dst, a, b } | DecodedOp::SubN { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = _d{a} - _d{b};"); }
            DecodedOp::Mul { dst, a, b } | DecodedOp::MulN { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = _d{a} * _d{b};"); }
            DecodedOp::Div { dst, a, b } | DecodedOp::DivN { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = _d{a} / _d{b};"); }
            DecodedOp::Mod { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = fmod(_d{a}, _d{b});"); }
            DecodedOp::Neg { dst, src } => { let _ = writeln!(out, "    _d{dst} = -_d{src};"); }
            DecodedOp::AddI8N { dst, src, imm } => { let _ = writeln!(out, "    _d{dst} = _d{src} + (double)({imm});"); }
            DecodedOp::BitAndI8N { dst, src, imm } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{src}) & ({imm}));"); }
            DecodedOp::BitAnd { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{a}) & js_to_i32(_d{b}));"); }
            DecodedOp::BitOr { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{a}) | js_to_i32(_d{b}));"); }
            DecodedOp::BitXor { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{a}) ^ js_to_i32(_d{b}));"); }
            DecodedOp::BitNot { dst, src } => { let _ = writeln!(out, "    _d{dst} = (double)(~js_to_i32(_d{src}));"); }
            DecodedOp::Shl { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(int32_t)((uint32_t)js_to_i32(_d{a}) << ((uint32_t)js_to_i32(_d{b}) & 31u));"); }
            DecodedOp::Shr { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(js_to_i32(_d{a}) >> ((uint32_t)js_to_i32(_d{b}) & 31u));"); }
            DecodedOp::UShr { dst, a, b } => { let _ = writeln!(out, "    _d{dst} = (double)(((uint32_t)js_to_i32(_d{a})) >> ((uint32_t)js_to_i32(_d{b}) & 31u));"); }
            DecodedOp::Jmp { target } | DecodedOp::Jmp32 { target } => { let _ = writeln!(out, "    goto L_rl_pc_{target};"); }
            DecodedOp::JLess { a, b, target } | DecodedOp::JLessN { a, b, target } => { let _ = writeln!(out, "    if (_d{a} < _d{b}) goto L_rl_pc_{target};"); }
            DecodedOp::JLeN { a, b, target } => { let _ = writeln!(out, "    if (_d{a} <= _d{b}) goto L_rl_pc_{target};"); }
            DecodedOp::JStrictEq { a, b, target } => { let _ = writeln!(out, "    if (_d{a} == _d{b}) goto L_rl_pc_{target};"); }
            DecodedOp::JStrictNeq { a, b, target } => { let _ = writeln!(out, "    if (_d{a} != _d{b}) goto L_rl_pc_{target};"); }
            DecodedOp::Ret(r) => { let _ = writeln!(out, "    *out_ret = _d{r}; return 1;"); }
            _ => unreachable!("unexpected op in raw_typed_leaf: {:?}", inst.op),
        }
    }
    let _ = writeln!(out, "    return 0;\n}}\n");
}
