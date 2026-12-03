#!/usr/bin/env bash
# Continuous off-gate code-level assurance for ibex3 (LLP 0005.006).
# Strictly async — NOT part of the 5 blocking checks in rules/RULES.md.
#
# Reports ALL failures in a single run (no fail-fast) before exiting non-zero.
#
# @ref LLP 0005.006#3-sealed-heapptr32-invariant--async-code-level-assurance — async verification suite

set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

FAILURES=()

run_step() {
    local name="$1"
    shift
    echo ""
    echo "========================================================================"
    echo "[verify-async] $name"
    echo "========================================================================"
    if "$@"; then
        echo "[verify-async] PASS: $name"
    else
        local rc=$?
        echo "[verify-async] FAIL ($rc): $name"
        FAILURES+=("$name (exit $rc)")
    fi
}

echo "[verify-async] Building release binaries (ibex3, ibex3c, ibex-aot-rt)..."
cargo build --release -p ibex-cli -p ibex-compiler-cli -p ibex-aot-rt
export IBEX_AOT_RT_LIB="$ROOT/target/release/libibex_aot_rt.a"

# 1. IBEX_GC_STRESS=1 across workspace tests and all JS/TS conformance suites
run_step "GC-stress: cargo test --workspace" \
    env IBEX_GC_STRESS=1 cargo test --workspace --no-fail-fast

run_step "GC-stress: conformance.mjs (interpreter)" \
    env IBEX_GC_STRESS=1 node tests/conformance.mjs

run_step "GC-stress: test262-core.mjs (interpreter)" \
    env IBEX_GC_STRESS=1 node tests/test262-core.mjs

run_step "GC-stress: real-libs.mjs (interpreter)" \
    env IBEX_GC_STRESS=1 node tests/real-libs.mjs

# 2. IBEX3_AOT=1 + IBEX3_AOT_UBSAN=1 across conformance, test262-core, and real-libs
run_step "AOT+UBSan: conformance.mjs" \
    env IBEX3_AOT=1 IBEX3_AOT_UBSAN=1 node tests/conformance.mjs

run_step "AOT+UBSan: test262-core.mjs" \
    env IBEX3_AOT=1 IBEX3_AOT_UBSAN=1 node tests/test262-core.mjs

run_step "AOT+UBSan: real-libs.mjs" \
    env IBEX3_AOT=1 IBEX3_AOT_UBSAN=1 node tests/real-libs.mjs

# 3. Deterministic corpus fuzzing of verify_module_header, verify_function, and Vm::from_snapshot
run_step "Corpus fuzz: malformed .ibc + IBS0 snapshot validation" \
    cargo test -p ibex-aot --test aot_integration fuzz_malformed_ibc_and_snapshot_corpus -- --exact

# 4. Differential interpreter == AOT --step-fuel parity checks (OSR, liveness spills, selective AOT)
run_step "Differential AOT == interpreter --step-fuel parity (OSR + liveness + selective)" \
    cargo test -p ibex-aot --test aot_integration -- --nocapture \
        aot_stepped_osr_pause_resume_exact_fuel \
        aot_step_fuel_zero_rejected_and_step_fuel_one_completes \
        aot_liveness_filtered_spills_shrink_and_preserve_parity \
        aot_selective_manifest_cpuprofile_and_text_budget

echo ""
echo "========================================================================"
if [ "${#FAILURES[@]}" -eq 0 ]; then
    echo "[verify-async] ALL CHECKS PASSED"
    exit 0
else
    echo "[verify-async] ${#FAILURES[@]} CHECK(S) FAILED:"
    for f in "${FAILURES[@]}"; do
        echo "  - $f"
    done
    exit 1
fi
