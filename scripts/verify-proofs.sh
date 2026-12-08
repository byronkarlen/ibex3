#!/usr/bin/env bash
# Offline-reproducible formal proof verifier & VERIFICATION.json generator for ibex3 (LLP 0015 / LLP 0015.001).
#
# Runs completely offline (zero network access):
#   1. Lean 4 (`lake build` + `CheckAxioms.lean` strict 3-axiom allowlist: propext, Classical.choice, Quot.sound)
#   2. Z3 SMT-LIB2 proofs + per-block non-vacuity (`ieee754_value.smt2` QF_FPBV + `ibex_ts_arith.smt2` QF_BV)
#   3. Verus default-deny zero-waiver audit (recursive `formal/verus/` + 5 shared cores) + `verus formal/verus/lib.rs`
#   4. CBMC literal-vacuity audit + bounded model checking directly over `crates/ibex-vm/src/dispatch_abi.h`
#   5. Emits `VERIFICATION.json` with measured counts, exact Git SHA, prover versions, and binary hash
#      (refuses writing on dirty working tree unless `--allow-dirty` is passed; pass `--no-write` to skip writing).
#
# @ref LLP 0015#44-offline-reproducible-toolchain-phase-0-verus-spike--honest-tcbmd — offline verify-proofs.sh
# @ref LLP 0015.001#2-settled-scope-1b--bounded-repair--tcb-shrink-100150-loc — hardened audit & ibex_ts_arith Z3 coverage

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

WRITE_JSON=1
ALLOW_DIRTY=0
CHECK_LEDGER=0
MIN_LEAN_THEOREMS=42
MIN_VERUS_OBLIGATIONS=285
MIN_CBMC_PROOFS=11

for arg in "$@"; do
    case "$arg" in
        --no-write) WRITE_JSON=0 ;;
        --allow-dirty) ALLOW_DIRTY=1 ;;
        --check-ledger) CHECK_LEDGER=1 ;;
        *) echo "usage: $0 [--no-write] [--allow-dirty] [--check-ledger]" >&2; exit 2 ;;
    esac
done

# Discover local offline prover binaries without requiring custom shell rc files.
export PATH="$HOME/.elan/bin:$HOME/.local/share/verus/verus-arm64-macos:$HOME/.local/share/verus/verus-x86-linux:/opt/homebrew/bin:$PATH"

LAKE_BIN="${LAKE_BIN:-$(command -v lake || true)}"
VERUS_BIN="${VERUS_BIN:-$(command -v verus || true)}"
Z3_BIN="${Z3_BIN:-$(command -v z3 || true)}"
CBMC_BIN="${CBMC_BIN:-$(command -v cbmc || true)}"

if [ -z "$LAKE_BIN" ]; then
    echo "[verify-proofs] FAIL: 'lake' (Lean 4) not found in PATH or ~/.elan/bin" >&2
    exit 1
fi
if [ -z "$VERUS_BIN" ]; then
    echo "[verify-proofs] FAIL: 'verus' not found in PATH or ~/.local/share/verus/*" >&2
    exit 1
fi
if [ -z "$Z3_BIN" ]; then
    echo "[verify-proofs] FAIL: 'z3' not found in PATH or Verus bundle" >&2
    exit 1
fi
if [ -z "$CBMC_BIN" ]; then
    echo "[verify-proofs] FAIL: 'cbmc' not found in PATH" >&2
    exit 1
fi

LEAN_VERSION="$(cd "$ROOT/formal" && "$LAKE_BIN" env lean --version | head -n 1)"
VERUS_VERSION="$("$VERUS_BIN" --version | awk '/Version:/ {print $2}')"
Z3_VERSION="$("$Z3_BIN" --version | head -n 1)"
CBMC_VERSION="$("$CBMC_BIN" --version | head -n 1)"

echo "[verify-proofs] Lean  : $LEAN_VERSION"
echo "[verify-proofs] Verus : $VERUS_VERSION"
echo "[verify-proofs] Z3    : $Z3_VERSION"
echo "[verify-proofs] CBMC  : $CBMC_VERSION"

# 1. Lean 4 build + mechanical #print axioms audit (strict 3-axiom allowlist, 0 sorryAx, 0 native/custom axioms).
echo ""
echo "[verify-proofs] (1/4) Running Lean 4 lake build + CheckAxioms.lean..."
(cd "$ROOT/formal" && "$LAKE_BIN" build)
AXIOM_OUT="$(cd "$ROOT/formal" && "$LAKE_BIN" env lean CheckAxioms.lean 2>&1)"
echo "$AXIOM_OUT"

LEAN_AUDIT_RES="$(python3 "$ROOT/scripts/proof_audit.py" lean "$AXIOM_OUT" "$ROOT/formal")"
read -r LEAN_THEOREM_COUNT LEAN_SORRY_COUNT LEAN_UNEXPECTED_AXIOMS <<< "$LEAN_AUDIT_RES"
if [ "$LEAN_SORRY_COUNT" -ne 0 ] || [ "$LEAN_UNEXPECTED_AXIOMS" -ne 0 ]; then
    echo "[verify-proofs] FAIL: Lean audit found sorry=$LEAN_SORRY_COUNT unexpected=$LEAN_UNEXPECTED_AXIOMS" >&2
    exit 1
fi
if [ "$LEAN_THEOREM_COUNT" -lt "$MIN_LEAN_THEOREMS" ]; then
    echo "[verify-proofs] FAIL: expected >= $MIN_LEAN_THEOREMS audited Lean 4 theorems, got $LEAN_THEOREM_COUNT" >&2
    exit 1
fi
echo "[verify-proofs] PASS: Lean 4 ($LEAN_THEOREM_COUNT audited headline theorems, $LEAN_SORRY_COUNT sorryAx, $LEAN_UNEXPECTED_AXIOMS unexpected axioms)"

# 2. Z3 SMT-LIB2 proofs + per-block non-vacuity checks (ieee754_value.smt2 QF_FPBV + ibex_ts_arith.smt2 QF_BV).
echo ""
echo "[verify-proofs] (2/4) Running Z3 proofs + non-vacuity checks (ieee754_value.smt2 & ibex_ts_arith.smt2)..."
Z3_FPBV_COUNT="$(python3 "$ROOT/scripts/proof_audit.py" z3 "$ROOT/formal/z3/ieee754_value.smt2" "$Z3_BIN" 5)"
Z3_BV_COUNT="$(python3 "$ROOT/scripts/proof_audit.py" z3 "$ROOT/formal/z3/ibex_ts_arith.smt2" "$Z3_BIN" 8)"
echo "[verify-proofs] PASS: Z3 QF_FPBV ($Z3_FPBV_COUNT/5 unsat + 5/5 non-vacuous) & QF_BV ($Z3_BV_COUNT/8 unsat + 8/8 non-vacuous)"

# 3. Verus default-deny zero-waiver audit (recursive formal/verus/ + 5 shared cores) + Verus verification.
echo ""
echo "[verify-proofs] (3/4) Auditing and verifying Verus suite (formal/verus/ + 5 shared production cores)..."
SHARED_CORES=(
    "$ROOT/crates/ibex-value/src/value_core.rs"
    "$ROOT/crates/ibex-heap/src/ept_core.rs"
    "$ROOT/crates/ibex-bc/src/verify_core.rs"
    "$ROOT/crates/ibex-compile/src/package_policy_core.rs"
    "$ROOT/crates/ibex-vm/src/cap_table_core.rs"
)
VERUS_CHEAT_COUNT="$(python3 "$ROOT/scripts/proof_audit.py" verus "$ROOT/formal/verus" --cores "${SHARED_CORES[@]}")"
if [ "$VERUS_CHEAT_COUNT" -ne 0 ]; then
    echo "[verify-proofs] FAIL: $VERUS_CHEAT_COUNT forbidden cheat/waiver construct(s) in Verus suite" >&2
    exit 1
fi
VERUS_OUT="$("$VERUS_BIN" --triggers-mode silent --crate-type=lib "$ROOT/formal/verus/lib.rs" 2>&1)"
echo "$VERUS_OUT"
VERUS_COUNTS="$(echo "$VERUS_OUT" | sed -nE 's/.*verification results:: ([0-9]+) verified, ([0-9]+) errors.*/\1 \2/p' | tail -n 1)"
if [ -z "$VERUS_COUNTS" ]; then
    echo "[verify-proofs] FAIL: could not parse Verus verification results!" >&2
    exit 1
fi
read -r VERUS_VERIFIED VERUS_ERRORS <<< "$VERUS_COUNTS"
if [ "$VERUS_ERRORS" -ne 0 ] || [ "$VERUS_VERIFIED" -lt "$MIN_VERUS_OBLIGATIONS" ]; then
    echo "[verify-proofs] FAIL: Verus reported verified=$VERUS_VERIFIED (min $MIN_VERUS_OBLIGATIONS), errors=$VERUS_ERRORS" >&2
    exit 1
fi
echo "[verify-proofs] PASS: Verus ($VERUS_VERIFIED verified obligations, $VERUS_ERRORS errors, $VERUS_CHEAT_COUNT waivers)"

# 4. CBMC literal-vacuity audit + bounded model checking directly over unmodified crates/ibex-vm/src/dispatch_abi.h.
echo ""
echo "[verify-proofs] (4/4) Auditing and running CBMC C ABI proofs (formal/cbmc/dispatch_abi_proofs.c)..."
CBMC_CHEAT_COUNT="$(python3 "$ROOT/scripts/proof_audit.py" cbmc "$ROOT/formal/cbmc/dispatch_abi_proofs.c")"
if [ "$CBMC_CHEAT_COUNT" -ne 0 ]; then
    echo "[verify-proofs] FAIL: $CBMC_CHEAT_COUNT vacuous __CPROVER_assume construct(s) in dispatch_abi_proofs.c" >&2
    exit 1
fi
CBMC_OUT="$(CBMC_BIN="$CBMC_BIN" "$ROOT/scripts/verify-cbmc.sh")"
echo "$CBMC_OUT"
CBMC_PASSED_PROOFS="$(echo "$CBMC_OUT" | sed -nE 's/^\[verify-cbmc\] PASS ([A-Za-z0-9_]+) .*/\1/p')"
CBMC_VERIFIED="$(echo "$CBMC_PASSED_PROOFS" | grep -c . || true)"
if [ "$CBMC_VERIFIED" -lt "$MIN_CBMC_PROOFS" ]; then
    echo "[verify-proofs] FAIL: CBMC verified $CBMC_VERIFIED proofs (min $MIN_CBMC_PROOFS)" >&2
    exit 1
fi
CBMC_PROOFS_JSON="$(python3 -c 'import json, sys; print(json.dumps([l for l in sys.stdin.read().splitlines() if l]))' <<< "$CBMC_PASSED_PROOFS")"
echo "[verify-proofs] PASS: CBMC ($CBMC_VERIFIED verified harnesses on crates/ibex-vm/src/dispatch_abi.h)"

if [ "$WRITE_JSON" -eq 1 ]; then
    GIT_SHA="$(git rev-parse HEAD)"
    GIT_DIRTY="$(git status --porcelain | wc -l | tr -d ' ')"
    if [ "$GIT_DIRTY" -ne 0 ] && [ "$ALLOW_DIRTY" -ne 1 ]; then
        echo "[verify-proofs] FAIL: refusing to write VERIFICATION.json with $GIT_DIRTY dirty file(s) (commit first or pass --allow-dirty)" >&2
        exit 1
    fi
    GENERATED_AT="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    IBEX3_SHA="null"
    if [ -f "$ROOT/target/release/ibex3" ]; then
        IBEX3_SHA="\"$(shasum -a 256 "$ROOT/target/release/ibex3" | awk '{print $1}')\""
    fi
    cat > "$ROOT/VERIFICATION.json" <<EOF
{
  "schema_version": 1,
  "llp": "LLP 0015",
  "verified_tier": "Phases 0-1 (VM-granularity T1b server containment + verified out-of-cage kernel/verifier core)",
  "git_sha": "$GIT_SHA",
  "dirty_files_at_generation": $GIT_DIRTY,
  "generated_utc": "$GENERATED_AT",
  "tcb_doc": "TCB.md",
  "release_binary_sha256": {
    "target/release/ibex3": $IBEX3_SHA
  },
  "provers": {
    "lean4": "$LEAN_VERSION",
    "verus": "$VERUS_VERSION",
    "z3": "$Z3_VERSION",
    "cbmc": "$CBMC_VERSION"
  },
  "results": {
    "lean4": {
      "status": "passed",
      "audited_headline_theorems": $LEAN_THEOREM_COUNT,
      "sorry_count": $LEAN_SORRY_COUNT,
      "unexpected_axioms": $LEAN_UNEXPECTED_AXIOMS,
      "modules": [
        "formal/IbexFormal.lean",
        "formal/IbexFormal/Verifier.lean",
        "formal/IbexFormal/Gc.lean",
        "formal/IbexFormal/CapSec.lean",
        "formal/IbexFormal/ShapePic.lean",
        "formal/IbexFormal/CoreIsa.lean",
        "formal/IbexFormal/IbexTsSoundness.lean",
        "formal/IbexFormal/FarkasChecker.lean"
      ]
    },
    "z3_qf_fpbv": {
      "status": "passed",
      "file": "formal/z3/ieee754_value.smt2",
      "unsat_theorems": $Z3_FPBV_COUNT,
      "expected_theorems": 5
    },
    "z3_qf_bv": {
      "status": "passed",
      "file": "formal/z3/ibex_ts_arith.smt2",
      "unsat_theorems": $Z3_BV_COUNT,
      "expected_theorems": 8
    },
    "verus": {
      "status": "passed",
      "entry": "formal/verus/lib.rs",
      "verified_obligations": $VERUS_VERIFIED,
      "errors": $VERUS_ERRORS,
      "assume_or_admit_or_external_body": $VERUS_CHEAT_COUNT,
      "modules": [
        "formal/verus/value_proofs.rs",
        "formal/verus/ept_proofs.rs",
        "formal/verus/cap_table_proofs.rs",
        "formal/verus/package_policy_proofs.rs",
        "formal/verus/verifier_proofs.rs",
        "formal/verus/safe_api_rooting_proofs.rs"
      ],
      "shared_production_cores": [
        "crates/ibex-value/src/value_core.rs",
        "crates/ibex-heap/src/ept_core.rs",
        "crates/ibex-bc/src/verify_core.rs",
        "crates/ibex-compile/src/package_policy_core.rs",
        "crates/ibex-vm/src/cap_table_core.rs"
      ]
    },
    "cbmc": {
      "status": "passed",
      "harness": "formal/cbmc/dispatch_abi_proofs.c",
      "target_header": "crates/ibex-vm/src/dispatch_abi.h",
      "verified_proofs": $CBMC_VERIFIED,
      "errors": 0,
      "proofs": $CBMC_PROOFS_JSON
    }
  },
  "claims_ledger": {
    "T1b_server_hardened_va_cage": "implemented_and_verified_ept_core_and_cbmc_abi",
    "T1b_mobile_unmasked": "ept_and_host_table_bounds_only",
    "T1a_full_in_cage_integrity": "unproved_phase2_exploratory",
    "T2_resource_containment": "kernel_vectors_and_rootscope_scratch_charged_time_metered",
    "T3_vm_granularity_isolation": "implemented_and_verified_cap_table_core",
    "T3_intra_realm_package_isolation": "unproved_requires_T1a_phase2",
    "T5_1_bytecode_cap_ceiling": "implemented_and_verified",
    "T5_2_package_policy_core": "implemented_and_verified",
    "T4_aot_translation_validation": "out_of_scope_differential_tested_only"
  }
}
EOF
    echo ""
    echo "[verify-proofs] Wrote $ROOT/VERIFICATION.json (git_sha=$GIT_SHA)"
fi

if [ "$CHECK_LEDGER" -eq 1 ]; then
    echo ""
    echo "[verify-proofs] Checking committed VERIFICATION.json consistency against live prover run..."
    python3 "$ROOT/scripts/proof_audit.py" ledger "$ROOT/VERIFICATION.json" "$ROOT" "$LEAN_THEOREM_COUNT" "$Z3_FPBV_COUNT" "$Z3_BV_COUNT" "$VERUS_VERIFIED" "$VERUS_VERSION" "$Z3_VERSION" "$CBMC_VERIFIED" "$CBMC_PROOFS_JSON"
fi

echo ""
echo "[verify-proofs] ALL OFFLINE PROOFS VERIFIED SUCCESSFULLY."
