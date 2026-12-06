#!/usr/bin/env bash
# Continuous off-gate code-level assurance for ibex3 (LLP 0005.006).
# Strictly async — NOT part of the 5 blocking checks in rules/RULES.md.
#
# Reports ALL test-stage failures in a single run (no fail-fast) before exiting non-zero.
# Fails immediately if the release binary build fails (never runs against stale binaries).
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

# Run a filtered cargo test command and fail if either cargo exits non-zero OR 0 tests ran.
run_cargo_nonempty() {
    local name="$1"
    local min_passed="$2"
    shift 2
    echo ""
    echo "========================================================================"
    echo "[verify-async] $name"
    echo "========================================================================"
    local log
    log="$(mktemp)"
    "$@" 2>&1 | tee "$log"
    local rc=${PIPESTATUS[0]}
    local passed=0
    while IFS= read -r n; do
        passed=$((passed + n))
    done < <(grep -oE '[0-9]+ passed;' "$log" | awk '{print $1}')
    rm -f "$log"
    if [ "$rc" -ne 0 ]; then
        echo "[verify-async] FAIL ($rc): $name"
        FAILURES+=("$name (exit $rc)")
    elif [ "$passed" -lt "$min_passed" ]; then
        echo "[verify-async] FAIL: $name matched only $passed passed tests (expected >= $min_passed)"
        FAILURES+=("$name (matched $passed < $min_passed tests)")
    else
        echo "[verify-async] PASS: $name ($passed tests passed)"
    fi
}

echo "[verify-async] Building release binaries (ibex3, ibex3c, ibex-aot-rt)..."
if ! cargo build --release -p ibex-cli -p ibex-compiler-cli -p ibex-aot-rt; then
    echo "[verify-async] FATAL: cargo build --release failed; refusing to test stale binaries." >&2
    exit 1
fi
export IBEX_AOT_RT_LIB="$ROOT/target/release/libibex_aot_rt.a"

# 1. IBEX_GC_STRESS=1 across workspace tests and all JS/TS conformance suites (interpreter + AOT)
run_step "GC-stress: cargo test --workspace" \
    env IBEX_GC_STRESS=1 cargo test --workspace --no-fail-fast

run_step "GC-stress: conformance.mjs (interpreter)" \
    env IBEX_GC_STRESS=1 node tests/conformance.mjs

run_step "GC-stress: test262-core.mjs (interpreter)" \
    env IBEX_GC_STRESS=1 node tests/test262-core.mjs

run_step "GC-stress: real-libs.mjs (interpreter)" \
    env IBEX_GC_STRESS=1 node tests/real-libs.mjs

run_step "AOT+GC-stress: conformance.mjs" \
    env IBEX3_AOT=1 IBEX_GC_STRESS=1 node tests/conformance.mjs

run_step "AOT+GC-stress: real-libs.mjs" \
    env IBEX3_AOT=1 IBEX_GC_STRESS=1 node tests/real-libs.mjs

# 2. IBEX3_AOT=1 + IBEX3_AOT_UBSAN=1 across conformance, test262-core, and real-libs
run_step "AOT+UBSan: conformance.mjs" \
    env IBEX3_AOT=1 IBEX3_AOT_UBSAN=1 node tests/conformance.mjs

run_step "AOT+UBSan: test262-core.mjs" \
    env IBEX3_AOT=1 IBEX3_AOT_UBSAN=1 node tests/test262-core.mjs

run_step "AOT+UBSan: real-libs.mjs" \
    env IBEX3_AOT=1 IBEX3_AOT_UBSAN=1 node tests/real-libs.mjs

# 3. Deterministic corpus fuzzing of verify_module_header, verify_function, Vm::from_snapshot, CapTableCore, and T1b cage corruption
run_cargo_nonempty "Corpus fuzz: malformed .ibc + IBS0 snapshot validation" 1 \
    cargo test -p ibex-aot --test aot_integration fuzz_malformed_ibc_and_snapshot_corpus -- --exact

run_cargo_nonempty "LLP 0015 structure-aware fuzzers (.ibc, IBS0, CapTableCore, T1b cage)" 4 \
    cargo test -p ibex-vm --test llp0015_fuzz

# 4. Differential interpreter == AOT --step-fuel parity checks (OSR, liveness spills, CallProp0 GC, selective AOT)
run_cargo_nonempty "Differential AOT == interpreter --step-fuel parity (OSR + liveness + selective)" 5 \
    cargo test -p ibex-aot --test aot_integration -- --exact --nocapture \
        aot_stepped_osr_pause_resume_exact_fuel \
        aot_step_fuel_zero_rejected_and_step_fuel_one_completes \
        aot_liveness_filtered_spills_shrink_and_preserve_parity \
        aot_selective_manifest_cpuprofile_and_text_budget \
        aot_callprop0_getter_gc_stress_and_dead_root_reclamation

# 5. Formal proof & Lean differential verification (LLP 0002 / LLP 0015)
# @ref LLP 0015#6-phased-execution-plan — continuous offline proof verification in verify-async.sh
run_step "Lean 4 differential test (lean_differential)" \
    cargo test -p ibex-vm --test lean_differential

if [ -x "$ROOT/scripts/verify-proofs.sh" ]; then
    run_step "Offline formal proof suite (Lean 4 + Verus + Z3 QF_FPBV)" \
        "$ROOT/scripts/verify-proofs.sh" --no-write
elif command -v lake >/dev/null 2>&1; then
    run_step "Lean 4 proofs (lake build + CheckAxioms)" \
        bash -c "cd '$ROOT/formal' && lake build && lake env lean CheckAxioms.lean"
fi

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
