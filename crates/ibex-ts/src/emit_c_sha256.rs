//! Hardware-accelerated FIPS 180-4 SHA-256 block compression primitive (`sha256CompressBlock`)
//! for C11 (ARMv8 `__ARM_FEATURE_SHA2` + portable ISO C11 scalar fallback/Wasm32) and JS.
//!
//! Emits `IBX_SHA256_H` strictly on demand (`module_uses_sha256`), adding zero bytes to modules
//! that do not invoke `sha256CompressBlock`. Supports `-DIBX_SHA256_SCALAR=1` to force the
//! pure ISO C11 scalar oracle for differential verification.
//!
//! @ref LLP 0020.025#73-follow-on-fast-paths-sha256compressblock-bsmapi32fast-likelyunlikely--json-scanner — hardware SHA-256 block primitive

use std::fmt::Write as _;

use oxc_ast::ast::*;

use crate::check::{Checker, FnCtx};
use crate::emit_c::FnCEmitter;
use crate::ir::*;
use crate::types::*;

/// Detect whether `module` invokes `Stmt::Sha256CompressBlock` anywhere.
pub(crate) fn module_uses_sha256(module: &Module) -> bool {
    module.functions.iter().any(|f| stmts_use_sha256(&f.body))
}

fn stmts_use_sha256(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Sha256CompressBlock { .. } => true,
        Stmt::If { then_body, else_body, .. } => {
            stmts_use_sha256(then_body) || stmts_use_sha256(else_body)
        }
        Stmt::While { body, .. } => stmts_use_sha256(body),
        Stmt::ForCounted(cf) => stmts_use_sha256(&cf.body),
        Stmt::SwitchUnion { arms, default_body, .. } => {
            arms.iter().any(|a| stmts_use_sha256(&a.body)) || stmts_use_sha256(default_body)
        }
        Stmt::SwitchInt { arms, default_body, .. } => {
            arms.iter().any(|(_, b)| stmts_use_sha256(b)) || stmts_use_sha256(default_body)
        }
        Stmt::Let { .. }
        | Stmt::Assign { .. }
        | Stmt::IndexAssign { .. }
        | Stmt::BinaryWrite { .. }
        | Stmt::SimdStore { .. }
        | Stmt::Return { .. }
        | Stmt::Break { .. }
        | Stmt::Continue { .. }
        | Stmt::Print { .. }
        | Stmt::Fail { .. }
        | Stmt::Contract { .. }
        | Stmt::ExprStmt { .. } => false,
    })
}

/// On-demand strict ISO C11 (`-std=c11 -pedantic-errors`) SHA-256 64-byte block compression
/// runtime header: ARMv8 SHA-256 hardware intrinsics when `__ARM_FEATURE_SHA2` is active
/// (baseline on Apple Silicon and ARMv8+crypto), with a bit-identical ISO C11 scalar fallback
/// for Wasm32 `-nostdlib`, non-SHA CPUs, and `-DIBX_SHA256_SCALAR=1` oracle builds.
pub(crate) const IBX_SHA256_H: &str = r#"#ifndef IBX_SHA256_H
#define IBX_SHA256_H
IBX_CONST uint32_t IBX_SHA256_K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

#if defined(__aarch64__) && defined(__ARM_FEATURE_SHA2) && !defined(__wasm32__) && !defined(IBX_SHA256_SCALAR)
#include <arm_neon.h>
IBX_INLINE void ibx_sha256_compress_block(uint32_t *st, const uint8_t *blk) {
    uint32x4_t s0 = vld1q_u32(st);
    uint32x4_t s1 = vld1q_u32(st + 4);
    const uint32x4_t s0_save = s0;
    const uint32x4_t s1_save = s1;
    uint32x4_t m0 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(blk + 0u)));
    uint32x4_t m1 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(blk + 16u)));
    uint32x4_t m2 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(blk + 32u)));
    uint32x4_t m3 = vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8(blk + 48u)));
    uint32x4_t t0, t1, s0_tmp;
#define IBX_SHA_RNDS(m, kidx) do { \
    t0 = vaddq_u32((m), vld1q_u32(IBX_SHA256_K + (kidx))); \
    s0_tmp = s0; \
    s0 = vsha256hq_u32(s0, s1, t0); \
    s1 = vsha256h2q_u32(s1, s0_tmp, t0); \
} while (0)
#define IBX_SHA_UPD(a, b, c, d) do { \
    t1 = vsha256su0q_u32((a), (b)); \
    (a) = vsha256su1q_u32(t1, (c), (d)); \
} while (0)
    IBX_SHA_RNDS(m0, 0);  IBX_SHA_UPD(m0, m1, m2, m3);
    IBX_SHA_RNDS(m1, 4);  IBX_SHA_UPD(m1, m2, m3, m0);
    IBX_SHA_RNDS(m2, 8);  IBX_SHA_UPD(m2, m3, m0, m1);
    IBX_SHA_RNDS(m3, 12); IBX_SHA_UPD(m3, m0, m1, m2);
    IBX_SHA_RNDS(m0, 16); IBX_SHA_UPD(m0, m1, m2, m3);
    IBX_SHA_RNDS(m1, 20); IBX_SHA_UPD(m1, m2, m3, m0);
    IBX_SHA_RNDS(m2, 24); IBX_SHA_UPD(m2, m3, m0, m1);
    IBX_SHA_RNDS(m3, 28); IBX_SHA_UPD(m3, m0, m1, m2);
    IBX_SHA_RNDS(m0, 32); IBX_SHA_UPD(m0, m1, m2, m3);
    IBX_SHA_RNDS(m1, 36); IBX_SHA_UPD(m1, m2, m3, m0);
    IBX_SHA_RNDS(m2, 40); IBX_SHA_UPD(m2, m3, m0, m1);
    IBX_SHA_RNDS(m3, 44); IBX_SHA_UPD(m3, m0, m1, m2);
    IBX_SHA_RNDS(m0, 48);
    IBX_SHA_RNDS(m1, 52);
    IBX_SHA_RNDS(m2, 56);
    IBX_SHA_RNDS(m3, 60);
#undef IBX_SHA_RNDS
#undef IBX_SHA_UPD
    vst1q_u32(st, vaddq_u32(s0, s0_save));
    vst1q_u32(st + 4, vaddq_u32(s1, s1_save));
}
#else
IBX_INLINE uint32_t ibx_sha_rotr(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }
IBX_INLINE void ibx_sha256_compress_block(uint32_t *st, const uint8_t *blk) {
    uint32_t w[16];
    for (uint32_t i = 0u; i < 16u; i++) {
        w[i] = ((uint32_t)blk[i * 4u] << 24u) | ((uint32_t)blk[i * 4u + 1u] << 16u)
             | ((uint32_t)blk[i * 4u + 2u] << 8u) | (uint32_t)blk[i * 4u + 3u];
    }
    uint32_t a = st[0], b = st[1], c = st[2], d = st[3];
    uint32_t e = st[4], f = st[5], g = st[6], h = st[7];
    for (uint32_t i = 0u; i < 64u; i++) {
        uint32_t wi;
        if (i < 16u) {
            wi = w[i];
        } else {
            uint32_t w15 = w[(i + 1u) & 15u];
            uint32_t w2 = w[(i + 14u) & 15u];
            uint32_t s0 = ibx_sha_rotr(w15, 7u) ^ ibx_sha_rotr(w15, 18u) ^ (w15 >> 3u);
            uint32_t s1 = ibx_sha_rotr(w2, 17u) ^ ibx_sha_rotr(w2, 19u) ^ (w2 >> 10u);
            wi = w[i & 15u] + s0 + w[(i + 9u) & 15u] + s1;
            w[i & 15u] = wi;
        }
        uint32_t S1 = ibx_sha_rotr(e, 6u) ^ ibx_sha_rotr(e, 11u) ^ ibx_sha_rotr(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + IBX_SHA256_K[i] + wi;
        uint32_t S0 = ibx_sha_rotr(a, 2u) ^ ibx_sha_rotr(a, 13u) ^ ibx_sha_rotr(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    st[0] += a; st[1] += b; st[2] += c; st[3] += d;
    st[4] += e; st[5] += f; st[6] += g; st[7] += h;
}
#endif
#endif
"#;

/// On-demand JS FIPS 180-4 SHA-256 64-byte block compressor emitted by `emit_js_rt.rs`.
pub(crate) const IBX_SHA256_JS: &str = r#"const __ibxShaK = new Uint32Array([
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
]);
const __ibxShaW = new Uint32Array(16);
function __ibxSha256CompressBlock(st, src, off) {
  const o = off | 0;
  if (st.length < 8 || o < 0 || src.length < 64 || o > src.length - 64) __ibxTrap("bounds");
  for (let i = 0; i < 16; i++) {
    const p = o + (i << 2);
    __ibxShaW[i] = ((src[p] << 24) | (src[p + 1] << 16) | (src[p + 2] << 8) | src[p + 3]) >>> 0;
  }
  let a = st[0] >>> 0, b = st[1] >>> 0, c = st[2] >>> 0, d = st[3] >>> 0;
  let e = st[4] >>> 0, f = st[5] >>> 0, g = st[6] >>> 0, h = st[7] >>> 0;
  for (let i = 0; i < 64; i++) {
    let wi;
    if (i < 16) {
      wi = __ibxShaW[i];
    } else {
      const w15 = __ibxShaW[(i + 1) & 15];
      const w2 = __ibxShaW[(i + 14) & 15];
      const s0 = (((w15 >>> 7) | (w15 << 25)) ^ ((w15 >>> 18) | (w15 << 14)) ^ (w15 >>> 3)) >>> 0;
      const s1 = (((w2 >>> 17) | (w2 << 15)) ^ ((w2 >>> 19) | (w2 << 13)) ^ (w2 >>> 10)) >>> 0;
      wi = (__ibxShaW[i & 15] + s0 + __ibxShaW[(i + 9) & 15] + s1) >>> 0;
      __ibxShaW[i & 15] = wi;
    }
    const S1 = (((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7))) >>> 0;
    const ch = ((e & f) ^ ((~e) & g)) >>> 0;
    const t1 = (h + S1 + ch + __ibxShaK[i] + wi) >>> 0;
    const S0 = (((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10))) >>> 0;
    const maj = ((a & b) ^ (a & c) ^ (b & c)) >>> 0;
    const t2 = (S0 + maj) >>> 0;
    h = g; g = f; f = e; e = (d + t1) >>> 0;
    d = c; c = b; b = a; a = (t1 + t2) >>> 0;
  }
  st[0] = (st[0] + a) >>> 0; st[1] = (st[1] + b) >>> 0;
  st[2] = (st[2] + c) >>> 0; st[3] = (st[3] + d) >>> 0;
  st[4] = (st[4] + e) >>> 0; st[5] = (st[5] + f) >>> 0;
  st[6] = (st[6] + g) >>> 0; st[7] = (st[7] + h) >>> 0;
}
"#;

impl Checker {
    /// Handle `sha256CompressBlock(state, src, offset)` statement (`Stmt::Sha256CompressBlock`).
    pub(crate) fn try_check_sha256_compress_stmt(
        &mut self,
        c: &CallExpression<'_>,
        ctx: &mut FnCtx,
        out: &mut Vec<Stmt>,
    ) -> bool {
        let Expression::Identifier(id) = &c.callee else {
            return false;
        };
        if id.name.as_str() != "sha256CompressBlock" {
            return false;
        }
        let span = c.span.start;
        if c.arguments.len() != 3 {
            self.diags.error(
                "IBX1010",
                span,
                "`sha256CompressBlock(state, src, offset)` expects 3 arguments".to_owned(),
                "SHA-256 block compression takes `InOut<Uint32Array>` state (len >= 8), byte source, and byte offset.",
                "Call `sha256CompressBlock(state, src, offset)`.",
            );
            return true;
        }
        let state = self.check_arg_v02(&c.arguments[0], None, ctx);
        if matches!(&state.kind, ExprKind::Local(l) if ctx.locals[l.0 as usize].is_capture) {
            self.diags.error(
                "IBX1019",
                state.span,
                "`sha256CompressBlock` cannot mutate captured outer buffer".to_owned(),
                "Captured outer buffers are lifted as read-only `In<T>` views.",
                "Pass mutable `InOut<Uint32Array>` or a local stack-promoted `new Uint32Array(8)`.",
            );
            return true;
        }
        if self.is_readonly_buf(&state, ctx) {
            self.diags.error(
                "IBX1040",
                state.span,
                "`sha256CompressBlock` cannot mutate read-only (`In<T>` / `ConstTable`) state buffer".to_owned(),
                "FDAVS forbids mutating read-only buffers.",
                "Pass `InOut<Uint32Array>` or a local `new Uint32Array(8)`.",
            );
            return true;
        }
        if state.ty != Ty::TypedArray(TaKind::U32) && state.ty != Ty::Error {
            self.diags.error(
                "IBX1008",
                state.span,
                format!(
                    "`sha256CompressBlock` state must be `Uint32Array`, found `{}`",
                    state.ty.display(&self.types)
                ),
                "SHA-256 state is an 8-word `Uint32Array`.",
                "Pass `InOut<Uint32Array>` (length >= 8).",
            );
        }
        let src = self.check_arg_v02(&c.arguments[1], None, ctx);
        if !src.ty.is_byte_source() && src.ty != Ty::Error {
            self.diags.error(
                "IBX1008",
                src.span,
                format!(
                    "`sha256CompressBlock` source must be `Uint8Array` / `BytesView` / `StrSlice`, found `{}`",
                    src.ty.display(&self.types)
                ),
                "SHA-256 compresses 64-byte blocks from a byte buffer.",
                "Pass `In<Uint8Array>`, `BytesView`, or `StrSlice`.",
            );
        }
        let offset = self.check_arg_v02(&c.arguments[2], Some(Ty::I32), ctx);
        if !offset.ty.is_index_int() && offset.ty != Ty::Error {
            self.diags.error(
                "IBX1092",
                offset.span,
                format!(
                    "`sha256CompressBlock` offset must be `i32`/`u32`/`i53`, found `{}`",
                    offset.ty.display(&self.types)
                ),
                "Buffer byte offsets must be 32/53-bit integers.",
                "Pass an `i32` or `u32` byte offset.",
            );
        }
        out.push(Stmt::Sha256CompressBlock {
            state,
            src,
            offset,
            unchecked: false,
            span,
        });
        true
    }
}

impl<'a> FnCEmitter<'a> {
    pub(crate) fn emit_sha256_compress(
        &mut self,
        state: &Expr,
        src: &Expr,
        offset: &Expr,
        unchecked: bool,
    ) {
        let st_v = self.eval_expr_for_lhs(state, &[src, offset]);
        let src_v = self.eval_expr_for_lhs(src, &[offset]);
        let off_v = self.eval_expr(offset);
        if self.fueled_impl {
            self.write_indent();
            self.out.push_str(
                "{ uint32_t _fst = ibx_budget_charge(ibx_budget, 64u, ibx_msg); if (IBX_UNLIKELY(_fst != IBX_OK)) return _fst; }\n",
            );
        }
        if !(unchecked && self.allow_unchecked()) {
            self.write_indent();
            let _ = writeln!(
                self.out,
                "if (IBX_UNLIKELY(({st_v}).len < 8u || (int64_t)({off_v}) < 0 || (uint64_t)({src_v}).len < 64u || (uint64_t)(int64_t)({off_v}) > (uint64_t)({src_v}).len - 64u)) IBX_RET_TRAP(IBX_TRAP_BOUNDS, \"sha256CompressBlock out of bounds\");"
            );
        }
        self.write_indent();
        let _ = writeln!(
            self.out,
            "ibx_sha256_compress_block(({st_v}).ptr, (const uint8_t *)({src_v}).ptr + (size_t)(uint32_t)({off_v}));"
        );
    }
}
