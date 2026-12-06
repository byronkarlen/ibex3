#!/usr/bin/env bash
# CBMC Bounded Model Checking runner for `crates/ibex-vm/src/dispatch_abi.h`.
#
# Verifies 10 symbolic harnesses directly over the unmodified production C header
# with bounds, pointer, overflow, undefined-shift, and unwinding assertions enabled.
#
# @ref LLP 0015#41-t1b-in-cage-attacker-sandbox-model-primary-host-boundary — CBMC C ABI proofs

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
HARNESS="$ROOT/formal/cbmc/dispatch_abi_proofs.c"

CBMC_BIN="${CBMC_BIN:-$(command -v cbmc || true)}"
if [ -z "$CBMC_BIN" ]; then
    echo "[verify-cbmc] FAIL: 'cbmc' not found in PATH" >&2
    exit 1
fi

echo "[verify-cbmc] CBMC: $("$CBMC_BIN" --version | head -n 1)"

PROOFS=(
    proof_ept_resolve_sound
    proof_ept_buffer_ro_and_rw_fail_closed
    proof_ept_typed_array_ro_and_rw_bounds
    proof_str_raw_view_ext_and_slice_clamped
    proof_pack_sv_noalloc_sound
    proof_unpack_sv_no_tag_forgery
    proof_inline_ta_get_bounds_and_nanbox_sound
    proof_inline_ta_put_fail_closed_and_bounds
    proof_inline_str_strict_eq_clamped
    proof_inline_read_own_slot_bounds_and_no_tag_forgery
    proof_f64_to_f32_safe_bounds_and_exact
)

CBMC_FLAGS=(
    --bounds-check
    --pointer-check
    --pointer-overflow-check
    --signed-overflow-check
    --div-by-zero-check
    --undefined-shift-check
    --unwinding-assertions
    --object-bits 10
    --unwind 70
    --verbosity 4
)

PASSED=0
for fn in "${PROOFS[@]}"; do
    OUT="$("$CBMC_BIN" "$HARNESS" --function "$fn" "${CBMC_FLAGS[@]}" 2>&1)" || {
        echo "$OUT" >&2
        echo "[verify-cbmc] FAIL: $fn" >&2
        exit 1
    }
    SUMMARY="$(echo "$OUT" | grep -E '^\*\* |VERIFICATION' | tr '\n' ' ' | sed 's/  */ /g')"
    echo "[verify-cbmc] PASS $fn — $SUMMARY"
    PASSED=$((PASSED + 1))
done

echo ""
echo "[verify-cbmc] PASS: $PASSED/${#PROOFS[@]} CBMC proofs verified directly on crates/ibex-vm/src/dispatch_abi.h."
