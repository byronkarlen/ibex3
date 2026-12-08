//! Zero-libc, zero-heap, locale-independent shortest-round-trip `parseF64` runtime (`LLP 0020.011`).
//!
//! - Dedicated 696-entry 128-bit Eisel-Lemire table (`IBX_EL_POW5`, `q in -348..=347`, bit-127
//!   normalized, rounded UP for `q < 0` and truncated for `q >= 0`).
//! - Exact Clinger fast path + ISO C11 §6.5.7p5-clean Eisel-Lemire fast path using portable
//!   32-bit-limb `ibx_umul128` (zero `__uint128_t`, zero `__multi3`).
//! - Bounded stack-allocated exact decimal fallback (`uint8_t digits[832]`, 768 digits + sticky)
//!   guaranteeing 100% IEEE-754 binary64 round-to-nearest-even across all normals, subnormals,
//!   and midpoints under strict `-std=c11 -pedantic-errors` and freestanding `wasm32 -nostdlib`.

use std::fmt::Write as _;
use std::sync::OnceLock;

use crate::emit_c_u128::BigUInt;
use crate::ir::{Expr, ExprKind, Module, Stmt};

fn pow5_big(n: usize) -> BigUInt {
    let mut x = BigUInt::from_u32(1);
    for _ in 0..n {
        x.mul_small(5);
    }
    x
}

/// Compute the 128-bit normalized Eisel-Lemire power-of-5 entry `(hi, lo)` for `q in -348..=347`,
/// matching Rust `core::num::dec2flt::lemire` / `fast_float`:
/// - `q >= 0`: `5^q` normalized to `[2^127, 2^128)` (truncated if `> 128` bits).
/// - `q < 0`: `5^q = 1 / 5^(-q)` normalized to `[2^127, 2^128)`, **rounded UP by +1**.
fn compute_eisel_lemire_entry(q: i32) -> (u64, u64) {
    let (v, exact_fl10) = if q >= 0 {
        let mut p = pow5_big(q as usize);
        let bl = p.bit_len();
        let fl10 = q + (bl as i32 - 1);
        if bl <= 128 {
            p.shl(128 - bl);
        } else {
            p.shr(bl - 128);
        }
        (p.to_u128(), fl10)
    } else {
        let den = pow5_big((-q) as usize);
        let dbl = den.bit_len();
        let fl10 = q - dbl as i32;
        let mut num = BigUInt::from_u32(1);
        num.shl(127 + dbl);
        let quot = num.div_floor(&den);
        (quot.to_u128() + 1, fl10)
    };
    debug_assert!(v >= (1u128 << 127), "entry q={q} not bit-127 normalized");
    // Verify ISO C11 non-negative floor approximation matches exact `floor(log2(10^q))` for every q.
    let p = 217706i64 * (q as i64);
    let approx_fl = if p >= 0 {
        p >> 16
    } else {
        -((-p + 65535) >> 16)
    };
    debug_assert_eq!(approx_fl, exact_fl10 as i64, "floor_log2_10 mismatch at q={q}");
    ((v >> 64) as u64, v as u64)
}

/// Detect whether `module` uses `parseF64` anywhere in its globals or functions.
pub(crate) fn module_uses_parse_f64(module: &Module) -> bool {
    module.globals.iter().any(|g| expr_uses_parse_f64(&g.init))
        || module.functions.iter().any(|f| stmts_uses_parse_f64(&f.body))
}

fn stmts_uses_parse_f64(stmts: &[Stmt]) -> bool {
    for s in stmts {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Assign { value: e, .. }
            | Stmt::ExprStmt { expr: e, .. }
            | Stmt::Fail { code: e, .. }
            | Stmt::Contract { cond: e, .. } => {
                if expr_uses_parse_f64(e) {
                    return true;
                }
            }
            Stmt::Return { value: Some(e), .. } => {
                if expr_uses_parse_f64(e) {
                    return true;
                }
            }
            Stmt::IndexAssign {
                buf, index, value, ..
            }
            | Stmt::BinaryWrite {
                buf,
                offset: index,
                value,
                ..
            }
            | Stmt::SimdStore {
                buf, index, value, ..
            }
            | Stmt::Sha256CompressBlock {
                state: buf, src: index, offset: value, ..
            } => {
                if expr_uses_parse_f64(buf)
                    || expr_uses_parse_f64(index)
                    || expr_uses_parse_f64(value)
                {
                    return true;
                }
            }
            Stmt::Print { args, .. } => {
                if args.iter().any(expr_uses_parse_f64) {
                    return true;
                }
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
                ..
            } => {
                if expr_uses_parse_f64(cond)
                    || stmts_uses_parse_f64(then_body)
                    || stmts_uses_parse_f64(else_body)
                {
                    return true;
                }
            }
            Stmt::While { cond, body, .. } => {
                if expr_uses_parse_f64(cond) || stmts_uses_parse_f64(body) {
                    return true;
                }
            }
            Stmt::ForCounted(cf) => {
                if expr_uses_parse_f64(&cf.init)
                    || expr_uses_parse_f64(&cf.limit)
                    || stmts_uses_parse_f64(&cf.body)
                {
                    return true;
                }
            }
            Stmt::SwitchUnion {
                arms, default_body, ..
            } => {
                if arms.iter().any(|a| stmts_uses_parse_f64(&a.body))
                    || stmts_uses_parse_f64(default_body)
                {
                    return true;
                }
            }
            Stmt::SwitchInt {
                scrutinee,
                arms,
                default_body,
                ..
            } => {
                if expr_uses_parse_f64(scrutinee)
                    || arms.iter().any(|(_, b)| stmts_uses_parse_f64(b))
                    || stmts_uses_parse_f64(default_body)
                {
                    return true;
                }
            }
            Stmt::Return { value: None, .. } | Stmt::Break { .. } | Stmt::Continue { .. } => {}
        }
    }
    false
}

fn expr_uses_parse_f64(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::ParseF64 { .. } => true,
        ExprKind::Bin { left, right, .. }
        | ExprKind::I53Bin { left, right, .. }
        | ExprKind::IntDiv { left, right, .. }
        | ExprKind::Wrap64Bin { left, right, .. }
        | ExprKind::IndexGet {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::BinaryRead {
            buf: left,
            offset: right,
            ..
        }
        | ExprKind::SimdLoad {
            buf: left,
            index: right,
            ..
        }
        | ExprKind::SlabAtField {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::SlabRowRev {
            slab: left,
            index: right,
            ..
        }
        | ExprKind::ValueArrayPush {
            arr: left,
            value: right,
        } => expr_uses_parse_f64(left) || expr_uses_parse_f64(right),
        ExprKind::Un { arg, .. }
        | ExprKind::Bit64Un { arg, .. }
        | ExprKind::Cast { arg, .. }
        | ExprKind::FieldGet { base: arg, .. }
        | ExprKind::UnionTag { base: arg, .. }
        | ExprKind::UnionFieldGet { base: arg, .. }
        | ExprKind::LengthGet { buf: arg }
        | ExprKind::OpenSlab { bytes: arg, .. }
        | ExprKind::NewTypedArray { len: arg, .. }
        | ExprKind::NewValueArray {
            initial_cap: arg, ..
        }
        | ExprKind::ValueArrayPop { arr: arg }
        | ExprKind::ValueArrayClear { arr: arg }
        | ExprKind::Old(arg)
        | ExprKind::RangedCheck { expr: arg, .. }
        | ExprKind::FixedArrayRepeat { fill: arg, .. } => expr_uses_parse_f64(arg),
        ExprKind::Subarray {
            base: a,
            start: b,
            end: c,
            ..
        }
        | ExprKind::StrSlice {
            base: a,
            start: b,
            end: c,
            ..
        }
        | ExprKind::Ternary {
            cond: a,
            then_expr: b,
            else_expr: c,
        }
        | ExprKind::Clamp {
            val: a,
            lo: b,
            hi: c,
            ..
        }
        | ExprKind::Quantifier {
            lo: a,
            hi: b,
            body: c,
            ..
        }
        | ExprKind::BufFormatWrite {
            buf: a,
            offset: b,
            value: c,
            ..
        }
        | ExprKind::FixedArrayWith {
            base: a,
            index: b,
            value: c,
            ..
        } => expr_uses_parse_f64(a) || expr_uses_parse_f64(b) || expr_uses_parse_f64(c),
        ExprKind::Call { args, .. }
        | ExprKind::Math { args, .. }
        | ExprKind::StrOp { args, .. }
        | ExprKind::FloatBits { args, .. }
        | ExprKind::StructLit { fields: args, .. }
        | ExprKind::UnionLit { fields: args, .. }
        | ExprKind::FixedArrayLit { elems: args, .. }
        | ExprKind::SimdOp { args, .. } => args.iter().any(expr_uses_parse_f64),
        ExprKind::FixedArrayInit { body, .. } => expr_uses_parse_f64(body),
        _ => false,
    }
}

/// Complete strict ISO C11 zero-libc `parseF64` implementation, generated once per process.
pub(crate) fn ibx_parse_f64_h() -> &'static str {
    static CELL: OnceLock<String> = OnceLock::new();
    CELL.get_or_init(|| {
        let mut out = String::with_capacity(38 * 1024);
        out.push_str("#ifndef IBX_PARSE_F64_DEFINED\n#define IBX_PARSE_F64_DEFINED\n");
        out.push_str("/* Zero-libc Eisel-Lemire + 768-digit exact decimal f64 parser (LLP 0020.011) */\n");
        out.push_str("IBX_CONST uint64_t ibx_el_pow5[696][2] = {\n");
        for q in -348i32..=347i32 {
            let (hi, lo) = compute_eisel_lemire_entry(q);
            let _ = writeln!(out, "    {{ UINT64_C(0x{hi:016x}), UINT64_C(0x{lo:016x}) }},");
        }
        out.push_str("};\n");
        out.push_str(IBX_PARSE_F64_BODY_C);
        out.push_str("#endif\n");
        out
    })
}

const IBX_PARSE_F64_BODY_C: &str = r#"IBX_CONST double ibx_pf64_pow10[23] = {
    1e0,  1e1,  1e2,  1e3,  1e4,  1e5,  1e6,  1e7,
    1e8,  1e9,  1e10, 1e11, 1e12, 1e13, 1e14, 1e15,
    1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22
};

IBX_INLINE double ibx_pf64_from_bits(uint64_t bits) {
    double d;
    memcpy(&d, &bits, sizeof(double));
    return d;
}

IBX_INLINE double ibx_pf64_signed_zero(uint64_t sign) {
    return ibx_pf64_from_bits(sign << 63);
}

IBX_INLINE double ibx_pf64_signed_inf(uint64_t sign) {
    return ibx_pf64_from_bits((sign << 63) | UINT64_C(0x7ff0000000000000));
}

IBX_INLINE void ibx_pf64_dec_trim(uint8_t *digits, uint32_t *ndigits) {
    uint32_t n = *ndigits;
    while (n > 0u && digits[n - 1u] == 0u) {
        n--;
    }
    *ndigits = n;
}

/* Multiply decimal value (0.digits[0..nd] * 10^dp) by 2^k (1 <= k <= 29) in-place. */
IBX_INLINE void ibx_pf64_dec_shl(
    uint8_t *digits, uint32_t *ndigits, int32_t *dp, uint8_t *truncated, uint32_t k
) {
    uint32_t n = *ndigits;
    if (n == 0u) return;
    /* Reserve 10 leading slots (2^29 < 10^9 -> at most 9 new leading digits; 768 + 10 = 778 < 832). */
    memmove(digits + 10u, digits, (size_t)n);
    uint64_t carry = 0u;
    uint32_t i = n;
    while (i > 0u) {
        i--;
        uint64_t v = ((uint64_t)digits[i + 10u] << k) + carry;
        digits[i + 10u] = (uint8_t)(v % UINT64_C(10));
        carry = v / UINT64_C(10);
    }
    uint32_t lead = 0u;
    while (carry > 0u) {
        lead++;
        digits[10u - lead] = (uint8_t)(carry % UINT64_C(10));
        carry /= UINT64_C(10);
    }
    uint32_t total = lead + n;
    memmove(digits, digits + (10u - lead), (size_t)total);
    *dp += (int32_t)lead;
    if (total > 768u) {
        for (uint32_t j = 768u; j < total; j++) {
            if (digits[j] != 0u) {
                *truncated = 1u;
                break;
            }
        }
        total = 768u;
    }
    *ndigits = total;
    ibx_pf64_dec_trim(digits, ndigits);
}

/* Divide decimal value (0.digits[0..nd] * 10^dp) by 2^k (1 <= k <= 29) in-place. */
IBX_INLINE void ibx_pf64_dec_shr(
    uint8_t *digits, uint32_t *ndigits, int32_t *dp, uint8_t *truncated, uint32_t k
) {
    uint32_t n = *ndigits;
    if (n == 0u) return;
    uint64_t mask = (UINT64_C(1) << k) - UINT64_C(1);
    uint64_t rem = 0u;
    uint32_t r = 0u;
    uint32_t w = 0u;
    while (r < n || rem > 0u) {
        uint64_t d = (r < n) ? (uint64_t)digits[r] : UINT64_C(0);
        rem = rem * UINT64_C(10) + d;
        r++;
        uint64_t q = rem >> k;
        rem &= mask;
        if (w == 0u && q == 0u) {
            (*dp)--;
            continue;
        }
        if (w < 768u) {
            digits[w++] = (uint8_t)q;
        } else if (q != 0u) {
            *truncated = 1u;
        }
        if (r >= n && w >= 768u) {
            if (rem != 0u) {
                *truncated = 1u;
            }
            break;
        }
    }
    *ndigits = w;
    ibx_pf64_dec_trim(digits, ndigits);
}

IBX_FN double ibx_parse_f64_exact_fallback(
    const uint8_t *ptr, uint32_t start, uint32_t end, uint64_t sign, int64_t explicit_exp
) {
    uint8_t digits[832];
    uint32_t nd = 0u;
    int64_t dp64 = 0;
    uint8_t truncated = 0u;
    uint32_t p = start;
    if (p < end && (ptr[p] == (uint8_t)'+' || ptr[p] == (uint8_t)'-')) {
        p++;
    }
    while (p < end && ptr[p] >= (uint8_t)'0' && ptr[p] <= (uint8_t)'9') {
        uint8_t d = (uint8_t)(ptr[p] - (uint8_t)'0');
        p++;
        if (nd == 0u && d == 0u) continue;
        if (nd < 768u) {
            digits[nd++] = d;
        } else if (d != 0u) {
            truncated = 1u;
        }
        dp64 += 1;
    }
    if (p < end && ptr[p] == (uint8_t)'.') {
        p++;
        while (p < end && ptr[p] >= (uint8_t)'0' && ptr[p] <= (uint8_t)'9') {
            uint8_t d = (uint8_t)(ptr[p] - (uint8_t)'0');
            p++;
            if (nd == 0u && d == 0u) {
                dp64 -= 1;
                continue;
            }
            if (nd < 768u) {
                digits[nd++] = d;
            } else if (d != 0u) {
                truncated = 1u;
            }
        }
    }
    ibx_pf64_dec_trim(digits, &nd);
    if (nd == 0u) {
        return ibx_pf64_signed_zero(sign);
    }
    dp64 += explicit_exp;
    if (dp64 > INT64_C(309)) {
        return ibx_pf64_signed_inf(sign);
    }
    if (dp64 <= INT64_C(-324)) {
        return ibx_pf64_signed_zero(sign);
    }
    int32_t dp = (int32_t)dp64;
    int32_t exp2 = 0;
    /* Normalize decimal into [1.0, 2.0): dp == 1 && digits[0] == 1. */
    while (dp > 1 || (dp == 1 && digits[0] >= 2u)) {
        uint32_t k = 1u;
        if (dp > 1) {
            int32_t est = (dp - 1) * 3;
            k = (est > 29) ? 29u : (uint32_t)est;
        }
        ibx_pf64_dec_shr(digits, &nd, &dp, &truncated, k);
        exp2 += (int32_t)k;
    }
    while (dp <= 0) {
        uint32_t k;
        if (dp < 0) {
            int32_t est = (-dp) * 3;
            k = (est > 29) ? 29u : (uint32_t)est;
        } else {
            k = (digits[0] < 5u) ? 2u : 1u;
        }
        ibx_pf64_dec_shl(digits, &nd, &dp, &truncated, k);
        exp2 -= (int32_t)k;
    }
    if (exp2 > 1023) {
        return ibx_pf64_signed_inf(sign);
    }
    if (exp2 < -1075) {
        return ibx_pf64_signed_zero(sign);
    }
    int32_t biased_exp;
    int32_t shift_bits;
    if (exp2 >= -1022) {
        biased_exp = exp2 + 1023;
        shift_bits = 52;
    } else {
        biased_exp = 0;
        shift_bits = 52 + (exp2 + 1022);
    }
    if (shift_bits > 0) {
        int32_t rem = shift_bits;
        while (rem > 0) {
            uint32_t k = (rem > 29) ? 29u : (uint32_t)rem;
            ibx_pf64_dec_shl(digits, &nd, &dp, &truncated, k);
            rem -= (int32_t)k;
        }
    } else if (shift_bits < 0) {
        ibx_pf64_dec_shr(digits, &nd, &dp, &truncated, (uint32_t)(-shift_bits));
    }
    uint64_t mant = 0u;
    for (int32_t i = 0; i < dp; i++) {
        uint64_t d = ((uint32_t)i < nd) ? (uint64_t)digits[i] : UINT64_C(0);
        mant = mant * UINT64_C(10) + d;
    }
    uint8_t round_up = 0u;
    if (dp >= 0) {
        uint8_t first_frac = ((uint32_t)dp < nd) ? digits[dp] : 0u;
        uint8_t has_more = truncated;
        for (uint32_t i = (uint32_t)dp + 1u; i < nd; i++) {
            if (digits[i] != 0u) {
                has_more = 1u;
                break;
            }
        }
        if (first_frac > 5u || (first_frac == 5u && (has_more != 0u || (mant & UINT64_C(1)) != 0u))) {
            round_up = 1u;
        }
    }
    if (round_up != 0u) {
        mant += UINT64_C(1);
    }
    if (biased_exp == 0) {
        if (mant >= (UINT64_C(1) << 52)) {
            biased_exp = 1;
            mant &= (UINT64_C(1) << 52) - UINT64_C(1);
        }
    } else {
        if (mant >= (UINT64_C(1) << 53)) {
            mant >>= 1;
            biased_exp += 1;
        }
        if (biased_exp >= 2047) {
            return ibx_pf64_signed_inf(sign);
        }
    }
    uint64_t bits = (sign << 63) | ((uint64_t)biased_exp << 52) | (mant & ((UINT64_C(1) << 52) - UINT64_C(1)));
    return ibx_pf64_from_bits(bits);
}

IBX_FN void ibx_parse_f64_core(
    const uint8_t *ptr, uint32_t start, uint32_t end,
    uint8_t *out_ok, double *out_val, int32_t *out_next
) {
    uint32_t p = start;
    uint64_t sign = 0u;
    if (p < end && (ptr[p] == (uint8_t)'+' || ptr[p] == (uint8_t)'-')) {
        if (ptr[p] == (uint8_t)'-') sign = 1u;
        p++;
    }
    uint64_t sig = 0u;
    int64_t ndigits_kept = 0;
    int64_t extra_int_digits = 0;
    int64_t frac_digits_kept = 0;
    uint8_t has_digits = 0u;
    uint8_t truncated = 0u;

    while (p < end && ptr[p] >= (uint8_t)'0' && ptr[p] <= (uint8_t)'9') {
        uint8_t d = (uint8_t)(ptr[p] - (uint8_t)'0');
        has_digits = 1u;
        p++;
        if (ndigits_kept == 0 && d == 0u) continue;
        if (ndigits_kept < 19) {
            sig = sig * UINT64_C(10) + (uint64_t)d;
            ndigits_kept++;
        } else {
            extra_int_digits++;
            if (d != 0u) truncated = 1u;
        }
    }
    if (p < end && ptr[p] == (uint8_t)'.') {
        p++;
        while (p < end && ptr[p] >= (uint8_t)'0' && ptr[p] <= (uint8_t)'9') {
            uint8_t d = (uint8_t)(ptr[p] - (uint8_t)'0');
            has_digits = 1u;
            p++;
            if (ndigits_kept == 0 && d == 0u) {
                frac_digits_kept++;
                continue;
            }
            if (ndigits_kept < 19) {
                sig = sig * UINT64_C(10) + (uint64_t)d;
                ndigits_kept++;
                frac_digits_kept++;
            } else {
                if (d != 0u) truncated = 1u;
            }
        }
    }
    if (!has_digits) {
        *out_ok = 0u;
        *out_val = 0.0;
        *out_next = (int32_t)start;
        return;
    }
    int64_t explicit_exp = 0;
    if (p < end && (ptr[p] == (uint8_t)'e' || ptr[p] == (uint8_t)'E')) {
        uint32_t saved_p = p;
        p++;
        uint8_t exp_neg = 0u;
        if (p < end && (ptr[p] == (uint8_t)'+' || ptr[p] == (uint8_t)'-')) {
            if (ptr[p] == (uint8_t)'-') exp_neg = 1u;
            p++;
        }
        uint8_t has_exp_digits = 0u;
        int64_t abs_exp = 0;
        while (p < end && ptr[p] >= (uint8_t)'0' && ptr[p] <= (uint8_t)'9') {
            has_exp_digits = 1u;
            if (abs_exp < INT64_C(1000000000000)) {
                abs_exp = abs_exp * INT64_C(10) + (int64_t)(ptr[p] - (uint8_t)'0');
                if (abs_exp > INT64_C(1000000000000)) {
                    abs_exp = INT64_C(1000000000000);
                }
            }
            p++;
        }
        if (!has_exp_digits) {
            p = saved_p;
        } else {
            explicit_exp = exp_neg ? -abs_exp : abs_exp;
        }
    }
    *out_ok = 1u;
    *out_next = (int32_t)p;

    if (ndigits_kept == 0) {
        *out_val = ibx_pf64_signed_zero(sign);
        return;
    }
    int64_t exp10 = explicit_exp + extra_int_digits - frac_digits_kept;
    int64_t sci_exp = exp10 + ndigits_kept;
    if (sci_exp > INT64_C(309)) {
        *out_val = ibx_pf64_signed_inf(sign);
        return;
    }
    if (sci_exp <= INT64_C(-324)) {
        *out_val = ibx_pf64_signed_zero(sign);
        return;
    }
    /* Fast path 1: Clinger exact 1-FP-op path. */
    if (!truncated && exp10 >= -22 && exp10 <= 22 && sig < (UINT64_C(1) << 53)) {
        double v = (double)sig;
        if (exp10 > 0) {
            v = v * ibx_pf64_pow10[(uint32_t)exp10];
        } else if (exp10 < 0) {
            v = v / ibx_pf64_pow10[(uint32_t)(-exp10)];
        }
        if (sign != 0u) v = -v;
        *out_val = v;
        return;
    }
    /* Fast path 2: Eisel-Lemire 128-bit multiplication (q in -348..=347). */
    if (!truncated && exp10 >= -348 && exp10 <= 347) {
        int32_t lz = ibx_clz64(sig);
        uint64_t m = sig << (uint32_t)lz;
        int64_t prod = INT64_C(217706) * exp10;
        int64_t fl = (prod >= 0) ? (prod >> 16) : -((-prod + INT64_C(65535)) >> 16);
        int64_t exp2 = fl + INT64_C(63) - (int64_t)lz + INT64_C(1023);
        uint32_t tbl_idx = (uint32_t)(exp10 + 348);
        uint64_t w_hi = ibx_el_pow5[tbl_idx][0];
        uint64_t w_lo = ibx_el_pow5[tbl_idx][1];
        uint64_t p_hi = 0u, p_lo = 0u;
        ibx_umul128(m, w_hi, &p_hi, &p_lo);
        uint8_t el_ok = 1u;
        if ((p_hi & UINT64_C(0x1ff)) == UINT64_C(0x1ff)) {
            uint64_t q_hi = 0u, q_lo = 0u;
            ibx_umul128(m, w_lo, &q_hi, &q_lo);
            (void)q_lo;
            uint64_t merged_lo = p_lo + q_hi;
            if (merged_lo < p_lo) {
                p_hi += UINT64_C(1);
            }
            p_lo = merged_lo;
            if ((p_hi & UINT64_C(0x1ff)) == UINT64_C(0x1ff) && (p_lo + UINT64_C(1)) == UINT64_C(0)) {
                el_ok = 0u;
            }
        }
        if (el_ok != 0u) {
            uint32_t upperbit = (uint32_t)(p_hi >> 63);
            uint32_t shift = upperbit + 9u;
            uint64_t mantissa = p_hi >> shift;
            exp2 += (int64_t)upperbit;
            uint64_t low_mask = (UINT64_C(1) << shift) - UINT64_C(1);
            uint64_t low_bits = p_hi & low_mask;
            if (exp2 > 0 && low_bits > UINT64_C(1) && low_bits < low_mask) {
                mantissa += (mantissa & UINT64_C(1));
                mantissa >>= 1;
                if (mantissa >= (UINT64_C(1) << 53)) {
                    mantissa >>= 1;
                    exp2 += 1;
                }
                if (exp2 >= 2047) {
                    *out_val = ibx_pf64_signed_inf(sign);
                } else {
                    uint64_t bits = (sign << 63) | ((uint64_t)exp2 << 52)
                        | (mantissa & ((UINT64_C(1) << 52) - UINT64_C(1)));
                    *out_val = ibx_pf64_from_bits(bits);
                }
                return;
            }
        }
    }
    /* Exact fallback: bounded stack 768-digit + sticky decimal arithmetic. */
    *out_val = ibx_parse_f64_exact_fallback(ptr, start, end, sign, explicit_exp);
}

IBX_INLINE uint32_t ibx_parse_f64(
    const uint8_t *ptr, uint32_t len, int64_t start, int64_t end,
    uint8_t *out_ok, double *out_val, int32_t *out_next, const char **ibx_msg
) {
    if (IBX_UNLIKELY(start < 0 || end < start || (uint64_t)end > (uint64_t)len)) {
        IBX_RET_TRAP(IBX_TRAP_BOUNDS, "parseF64 slice out of bounds");
    }
    ibx_parse_f64_core(ptr, (uint32_t)start, (uint32_t)end, out_ok, out_val, out_next);
    return IBX_OK;
}

IBX_INLINE void ibx_parse_f64_unchecked(
    const uint8_t *ptr, int64_t start, int64_t end,
    uint8_t *out_ok, double *out_val, int32_t *out_next
) {
    ibx_parse_f64_core(ptr, (uint32_t)start, (uint32_t)end, out_ok, out_val, out_next);
}
"#;

/// Emitted JS runtime helper for `parseF64` (canonicalized 768+sticky normalization matching
/// C11, `.wasm`, V8, and `ibex-vm` Rust `str::parse::<f64>()` bit-for-bit — `LLP 0020.011 §5`).
pub(crate) const IBX_PARSE_F64_JS: &str = r#"function __ibxParseF64(buf, start, end) {
  if (start < 0 || end < start || end > buf.length) __ibxTrap("parseF64 slice out of bounds");
  let p = start, neg = false;
  if (p < end && (buf[p] === 43 || buf[p] === 45)) { neg = buf[p] === 45; p++; }
  let hasDigits = false, sig = "", dp = 0, sticky = false;
  while (p < end && buf[p] >= 48 && buf[p] <= 57) {
    const d = buf[p] - 48; hasDigits = true; p++;
    if (sig.length === 0 && d === 0) continue;
    if (sig.length < 768) sig += String.fromCharCode(48 + d);
    else if (d !== 0) sticky = true;
    dp += 1;
  }
  if (p < end && buf[p] === 46) {
    p++;
    while (p < end && buf[p] >= 48 && buf[p] <= 57) {
      const d = buf[p] - 48; hasDigits = true; p++;
      if (sig.length === 0 && d === 0) { dp -= 1; continue; }
      if (sig.length < 768) sig += String.fromCharCode(48 + d);
      else if (d !== 0) sticky = true;
    }
  }
  if (!hasDigits) return { ok: false, value: 0.0, next: start | 0 };
  let explicitExp = 0;
  if (p < end && (buf[p] === 101 || buf[p] === 69)) {
    const saved = p; p++;
    let expNeg = false;
    if (p < end && (buf[p] === 43 || buf[p] === 45)) { expNeg = buf[p] === 45; p++; }
    let hasExpDigits = false, absExp = 0;
    while (p < end && buf[p] >= 48 && buf[p] <= 57) {
      hasExpDigits = true;
      if (absExp < 1000000000000) {
        absExp = absExp * 10 + (buf[p] - 48);
        if (absExp > 1000000000000) absExp = 1000000000000;
      }
      p++;
    }
    if (!hasExpDigits) p = saved;
    else explicitExp = expNeg ? -absExp : absExp;
  }
  const next = p | 0;
  if (sig.length === 0) return { ok: true, value: neg ? -0.0 : 0.0, next };
  const sciExp = dp + explicitExp;
  if (sciExp > 309) return { ok: true, value: neg ? -Infinity : Infinity, next };
  if (sciExp <= -324) return { ok: true, value: neg ? -0.0 : 0.0, next };
  return { ok: true, value: Number((neg ? "-0." : "0.") + sig + (sticky ? "1" : "") + "e" + sciExp), next };
}
"#;
