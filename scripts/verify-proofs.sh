#!/usr/bin/env bash
# Offline-reproducible formal proof verifier & VERIFICATION.json generator for ibex3 (LLP 0015).
#
# Runs completely offline (zero network access):
#   1. Lean 4 (`lake build` + `CheckAxioms.lean` strict axiom allowlist, 0 `sorryAx`)
#   2. Z3 QF_FPBV IEEE-754 Float64 bit-vector proof (`formal/z3/ieee754_value.smt2`)
#   3. Verus comment-stripped zero-cheat audit + `verus formal/verus/lib.rs` (>= 270 verified)
#   4. CBMC bounded model checking directly over `crates/ibex-vm/src/dispatch_abi.h` (`scripts/verify-cbmc.sh`)
#   5. Emits `VERIFICATION.json` with measured counts, exact Git SHA, prover versions, and binary hash
#      (refuses writing on dirty working tree unless `--allow-dirty` is passed; pass `--no-write` to skip writing).
#
# @ref LLP 0015#44-offline-reproducible-toolchain-phase-0-verus-spike--honest-tcbmd — offline verify-proofs.sh

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

WRITE_JSON=1
ALLOW_DIRTY=0
CHECK_LEDGER=0
MIN_VERUS_OBLIGATIONS=270
MIN_CBMC_PROOFS=10

for arg in "$@"; do
    case "$arg" in
        --no-write) WRITE_JSON=0 ;;
        --allow-dirty) ALLOW_DIRTY=1 ;;
        --check-ledger) CHECK_LEDGER=1 ;;
        *) echo "usage: $0 [--no-write] [--allow-dirty] [--check-ledger]" >&2; exit 2 ;;
    esac
done

# Discover local offline prover binaries without requiring custom shell rc files.
export PATH="$HOME/.elan/bin:$HOME/.local/share/verus/verus-arm64-macos:$HOME/.local/share/verus/verus-x86-linux:$PATH"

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

# 1. Lean 4 build + mechanical #print axioms audit (strict allowlist, 0 sorryAx, 0 custom axioms).
echo ""
echo "[verify-proofs] (1/4) Running Lean 4 lake build + CheckAxioms.lean..."
(cd "$ROOT/formal" && "$LAKE_BIN" build)
AXIOM_OUT="$(cd "$ROOT/formal" && "$LAKE_BIN" env lean CheckAxioms.lean 2>&1)"
echo "$AXIOM_OUT"

LEAN_AUDIT_RES="$(python3 - "$AXIOM_OUT" "$ROOT/formal" <<'PY'
import pathlib, re, sys
out = sys.argv[1]
formal_dir = pathlib.Path(sys.argv[2])
# Static check: no user-declared `axiom` statements in formal/*.lean or formal/IbexFormal/*.lean.
user_axioms = []
for p in sorted(formal_dir.rglob("*.lean")):
    if ".lake" in p.parts:
        continue
    src = re.sub(r"/-.*?-/", "", p.read_text(encoding="utf-8"), flags=re.S)
    for idx, line in enumerate(src.splitlines(), 1):
        code = re.sub(r"--.*", "", line)
        if re.match(r"^\s*(?:private\s+|protected\s+)?axiom\b", code):
            user_axioms.append(f"{p.name}:{idx}:{code.strip()}")
if user_axioms:
    sys.stderr.write("[verify-proofs] FAIL: user-declared Lean axiom(s): " + ", ".join(user_axioms) + "\n")
    sys.exit(1)

allowed = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
}
theorems = 0
sorry_count = 0
unexpected = []
for m in re.finditer(
    r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)\s*$",
    out,
    flags=re.M | re.S,
):
    theorems += 1
    thm = m.group(1)
    body = m.group(2)
    if body is None:
        continue
    bv_re = re.compile(r"^" + re.escape(thm) + r"\._native\.bv_decide\.ax_\d+_\d+$")
    for ax in [a.strip() for a in body.split(",") if a.strip()]:
        if ax == "sorryAx" or ax.endswith(".sorryAx"):
            sorry_count += 1
        if ax not in allowed and not bv_re.match(ax):
            unexpected.append(f"{thm}->{ax}")
print(f"{theorems} {sorry_count} {len(unexpected)}")
if unexpected:
    sys.stderr.write("[verify-proofs] FAIL: unexpected Lean axioms: " + ", ".join(unexpected) + "\n")
    sys.exit(1)
PY
)"
read -r LEAN_THEOREM_COUNT LEAN_SORRY_COUNT LEAN_UNEXPECTED_AXIOMS <<< "$LEAN_AUDIT_RES"
if [ "$LEAN_SORRY_COUNT" -ne 0 ] || [ "$LEAN_UNEXPECTED_AXIOMS" -ne 0 ]; then
    echo "[verify-proofs] FAIL: Lean audit found sorry=$LEAN_SORRY_COUNT unexpected=$LEAN_UNEXPECTED_AXIOMS" >&2
    exit 1
fi
if [ "$LEAN_THEOREM_COUNT" -lt 20 ]; then
    echo "[verify-proofs] FAIL: expected >= 20 audited Lean 4 theorems, got $LEAN_THEOREM_COUNT" >&2
    exit 1
fi
echo "[verify-proofs] PASS: Lean 4 ($LEAN_THEOREM_COUNT audited headline theorems, $LEAN_SORRY_COUNT sorryAx, $LEAN_UNEXPECTED_AXIOMS unexpected axioms)"

# 2. Z3 QF_FPBV IEEE-754 Float64 bit-vector proof.
echo ""
echo "[verify-proofs] (2/4) Running Z3 QF_FPBV IEEE-754 proof (formal/z3/ieee754_value.smt2)..."
Z3_OUT="$("$Z3_BIN" "$ROOT/formal/z3/ieee754_value.smt2")"
echo "$Z3_OUT"
Z3_UNSAT_COUNT="$(echo "$Z3_OUT" | grep -cx 'unsat' || true)"
Z3_NON_UNSAT="$(echo "$Z3_OUT" | grep -vx 'unsat' || true)"
if [ "$Z3_UNSAT_COUNT" -ne 5 ] || [ -n "$Z3_NON_UNSAT" ]; then
    echo "[verify-proofs] FAIL: expected exactly 5 unsat results from Z3, got $Z3_UNSAT_COUNT" >&2
    exit 1
fi
echo "[verify-proofs] PASS: Z3 QF_FPBV ($Z3_UNSAT_COUNT/5 theorems unsat)"

# 3. Verus comment-stripped static zero-cheat audit + verification of formal/verus/lib.rs
#    (auditing both formal/verus/*.rs and all 5 directly-verified shared production cores).
echo ""
echo "[verify-proofs] (3/4) Auditing and verifying Verus suite (formal/verus/lib.rs + 5 shared production cores)..."
SHARED_CORES=(
    "$ROOT/crates/ibex-value/src/value_core.rs"
    "$ROOT/crates/ibex-heap/src/ept_core.rs"
    "$ROOT/crates/ibex-bc/src/verify_core.rs"
    "$ROOT/crates/ibex-compile/src/package_policy_core.rs"
    "$ROOT/crates/ibex-vm/src/cap_table_core.rs"
)
VERUS_CHEAT_COUNT="$(python3 - "$ROOT"/formal/verus/*.rs "${SHARED_CORES[@]}" <<'PY'
import pathlib, re, sys

def strip_comments(src: str) -> str:
    # Remove /* ... */ block comments (preserving newlines) and // line comments.
    src = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    return "\n".join(re.sub(r"//.*", "", line) for line in src.splitlines())

cheat_re = re.compile(
    r"(?:^|[^A-Za-z0-9_])(assume|admit)\s*\("
    r"|(?:^|[^A-Za-z0-9_])assume_specification\b"
    r"|verifier::external\b"
    r"|external_body\b"
    r"|verifier::truncate\b"
)
hits = []
for path_s in sys.argv[1:]:
    p = pathlib.Path(path_s)
    clean = strip_comments(p.read_text(encoding="utf-8"))
    for idx, line in enumerate(clean.splitlines(), 1):
        if cheat_re.search(line):
            hits.append(f"{p.name}:{idx}:{line.strip()}")
for h in hits:
    sys.stderr.write(f"[verify-proofs] CHEAT HIT: {h}\n")
print(len(hits))
PY
)"
if [ "$VERUS_CHEAT_COUNT" -ne 0 ]; then
    echo "[verify-proofs] FAIL: $VERUS_CHEAT_COUNT forbidden cheat construct(s) in formal/verus/" >&2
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
echo "[verify-proofs] PASS: Verus ($VERUS_VERIFIED verified obligations, $VERUS_ERRORS errors, $VERUS_CHEAT_COUNT cheats)"

# 4. CBMC bounded model checking directly over unmodified crates/ibex-vm/src/dispatch_abi.h.
echo ""
echo "[verify-proofs] (4/4) Running CBMC C ABI proofs (formal/cbmc/dispatch_abi_proofs.c)..."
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
        "formal/IbexFormal/CoreIsa.lean"
      ]
    },
    "z3_qf_fpbv": {
      "status": "passed",
      "file": "formal/z3/ieee754_value.smt2",
      "unsat_theorems": $Z3_UNSAT_COUNT,
      "expected_theorems": 5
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
    python3 - "$ROOT/VERIFICATION.json" "$ROOT" "$LEAN_THEOREM_COUNT" "$Z3_UNSAT_COUNT" "$VERUS_VERIFIED" "$VERUS_VERSION" "$Z3_VERSION" "$CBMC_VERIFIED" "$CBMC_PROOFS_JSON" <<'PY'
import json, pathlib, re, sys

ledger_path = pathlib.Path(sys.argv[1])
root = pathlib.Path(sys.argv[2])
live_lean = int(sys.argv[3])
live_z3 = int(sys.argv[4])
live_verus = int(sys.argv[5])
live_verus_ver = sys.argv[6]
live_z3_ver = sys.argv[7]
live_cbmc = int(sys.argv[8])
live_cbmc_proofs = json.loads(sys.argv[9])

if not ledger_path.is_file():
    sys.stderr.write("[verify-proofs] FAIL: VERIFICATION.json missing\n")
    sys.exit(1)

data = json.loads(ledger_path.read_text(encoding="utf-8"))
errors = []

if data.get("schema_version") != 1:
    errors.append(f"unexpected schema_version={data.get('schema_version')}")
if data.get("dirty_files_at_generation") != 0:
    errors.append(f"VERIFICATION.json generated from dirty tree ({data.get('dirty_files_at_generation')})")

# Prover version alignment (cross-platform: Lean checks version number from formal/lean-toolchain; CBMC checks non-empty).
toolchain = (root / "formal" / "lean-toolchain").read_text(encoding="utf-8").strip()
m_ver = re.search(r"v(\d+\.\d+\.\d+)", toolchain)
provers = data.get("provers", {})
if m_ver and f"version {m_ver.group(1)}" not in str(provers.get("lean4", "")):
    errors.append(f"provers.lean4 ({provers.get('lean4')!r}) does not match formal/lean-toolchain ({toolchain!r})")
if provers.get("verus") != live_verus_ver:
    errors.append(f"provers.verus ({provers.get('verus')!r}) != live ({live_verus_ver!r})")
if provers.get("z3") != live_z3_ver:
    errors.append(f"provers.z3 ({provers.get('z3')!r}) != live ({live_z3_ver!r})")
if not str(provers.get("cbmc", "")).strip():
    errors.append("provers.cbmc missing from VERIFICATION.json")

res = data.get("results", {})
lean = res.get("lean4", {})
if lean.get("status") != "passed" or lean.get("sorry_count") != 0 or lean.get("unexpected_axioms") != 0:
    errors.append(f"lean4 ledger status/axioms invalid: {lean}")
if live_lean < int(lean.get("audited_headline_theorems", 0)):
    errors.append(f"live Lean theorems ({live_lean}) < ledger ({lean.get('audited_headline_theorems')})")
if int(lean.get("audited_headline_theorems", 0)) != live_lean:
    errors.append(f"ledger Lean theorems ({lean.get('audited_headline_theorems')}) != live ({live_lean}) — refresh VERIFICATION.json")

z3 = res.get("z3_qf_fpbv", {})
if z3.get("status") != "passed" or int(z3.get("unsat_theorems", 0)) != live_z3:
    errors.append(f"z3 ledger mismatch: {z3} vs live={live_z3}")

verus = res.get("verus", {})
if verus.get("status") != "passed" or verus.get("errors") != 0 or verus.get("assume_or_admit_or_external_body") != 0:
    errors.append(f"verus ledger status/cheats invalid: {verus}")
if int(verus.get("verified_obligations", 0)) != live_verus:
    errors.append(f"ledger Verus obligations ({verus.get('verified_obligations')}) != live ({live_verus}) — refresh VERIFICATION.json")

cbmc = res.get("cbmc", {})
if cbmc.get("status") != "passed" or cbmc.get("errors") != 0:
    errors.append(f"cbmc ledger status/errors invalid: {cbmc}")
if int(cbmc.get("verified_proofs", 0)) != live_cbmc:
    errors.append(f"ledger CBMC proofs ({cbmc.get('verified_proofs')}) != live ({live_cbmc}) — refresh VERIFICATION.json")
if list(cbmc.get("proofs", [])) != live_cbmc_proofs:
    errors.append(f"ledger CBMC proof list mismatch: {cbmc.get('proofs')} vs live={live_cbmc_proofs}")

for rel in (
    list(verus.get("modules", []))
    + list(verus.get("shared_production_cores", []))
    + list(lean.get("modules", []))
    + [p for p in (cbmc.get("harness"), cbmc.get("target_header")) if p]
):
    if not (root / rel).is_file():
        errors.append(f"ledger references missing file: {rel}")

expected_cores = {
    "crates/ibex-value/src/value_core.rs",
    "crates/ibex-heap/src/ept_core.rs",
    "crates/ibex-bc/src/verify_core.rs",
    "crates/ibex-compile/src/package_policy_core.rs",
    "crates/ibex-vm/src/cap_table_core.rs",
}
if set(verus.get("shared_production_cores", [])) != expected_cores:
    errors.append(f"ledger shared_production_cores mismatch: {verus.get('shared_production_cores')}")

if errors:
    for e in errors:
        sys.stderr.write(f"[verify-proofs] LEDGER DRIFT: {e}\n")
    sys.exit(1)
print(f"[verify-proofs] PASS: VERIFICATION.json matches live provers (Lean={live_lean}, Z3={live_z3}, Verus={live_verus}, CBMC={live_cbmc}, 5 shared cores)")
PY
fi

echo ""
echo "[verify-proofs] ALL OFFLINE PROOFS VERIFIED SUCCESSFULLY."
