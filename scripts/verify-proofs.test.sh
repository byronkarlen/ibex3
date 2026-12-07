#!/usr/bin/env bash
# Planted-cheat self-test exercising the EXACT production audit entrypoint (`scripts/proof_audit.py`)
# invoked by `scripts/verify-proofs.sh` (LLP 0015).

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
AUDIT="$ROOT/scripts/proof_audit.py"

if [ ! -f "$AUDIT" ]; then
    echo "[verify-proofs.test] FAIL: missing production audit engine $AUDIT" >&2
    exit 1
fi

python3 - "$ROOT" "$AUDIT" <<'PY'
import json
import pathlib
import subprocess
import sys
import tempfile

root = pathlib.Path(sys.argv[1])
audit = pathlib.Path(sys.argv[2])

def run_audit(args, stdin_text=None):
    return subprocess.run(
        [sys.executable, str(audit), *args],
        input=stdin_text,
        text=True,
        capture_output=True,
    )

with tempfile.TemporaryDirectory(prefix="ibex_proof_audit_test_") as td:
    tmp = pathlib.Path(td)

    # 1. Production Verus cheat audit: rejects every cheat construct, accepts clean/commented files.
    must_reject = [
        "assume(false);",
        "  admit();",
        "#[verifier::external_body]\nfn f() {}",
        "#[verifier::external]\nfn f() {}",
        "assume_specification[ foo ]();",
        "#[verifier::truncate]\nfn f() {}",
    ]
    for i, sample in enumerate(must_reject):
        p = tmp / f"bad_{i}.rs"
        p.write_text(sample, encoding="utf-8")
        r = run_audit(["verus", str(p)])
        assert r.returncode != 0, f"FAIL: production verus audit did not reject {sample!r}"
        assert "CHEAT HIT" in r.stderr, f"FAIL: expected CHEAT HIT diagnostic for {sample!r}, got {r.stderr!r}"

    must_accept = [
        "//! Zero assume(), admit(), or external_body axioms here.",
        "/* assume(false); external_body */ fn clean() {}",
        "fn check_assumed_value() {}",
    ]
    for i, sample in enumerate(must_accept):
        p = tmp / f"good_{i}.rs"
        p.write_text(sample, encoding="utf-8")
        r = run_audit(["verus", str(p)])
        assert r.returncode == 0, f"FAIL: production verus audit falsely rejected {sample!r}: {r.stderr}"
        assert r.stdout.strip() == "0"

    # 2. Production Lean axiom audit: positive & negative axiom outputs AND user-declared `axiom` file.
    clean_formal = tmp / "formal_clean"
    clean_formal.mkdir()
    (clean_formal / "Ok.lean").write_text("-- axiom comment\ntheorem ok : True := trivial\n", encoding="utf-8")

    for good_out in [
        "'IbexFormal.foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
        "'IbexFormal.bar' does not depend on any axioms\n",
        "'IbexFormal.x' depends on axioms: [propext,\n IbexFormal.x._native.bv_decide.ax_1_5]\n",
    ]:
        r = run_audit(["lean", "-", str(clean_formal)], stdin_text=good_out)
        assert r.returncode == 0, f"FAIL: production lean audit rejected clean output {good_out!r}: {r.stderr}"
        assert r.stdout.strip() == "1 0 0", f"unexpected output: {r.stdout!r}"

    for bad_out in [
        "'IbexFormal.baz' depends on axioms: [IbexFormal.cheat]\n",
        "'IbexFormal.baz' depends on axioms: [IbexFormal.other._native.bv_decide.ax_1_5]\n",
        "'IbexFormal.qux' depends on axioms: [my_axiom, sorryAx]\n",
    ]:
        r = run_audit(["lean", "-", str(clean_formal)], stdin_text=bad_out)
        assert r.returncode != 0, f"FAIL: production lean audit accepted bad axioms: {bad_out!r}"

    bad_formal = tmp / "formal_bad"
    bad_formal.mkdir()
    (bad_formal / "Cheat.lean").write_text("axiom cheat : False\n", encoding="utf-8")
    r = run_audit(["lean", "'IbexFormal.foo' does not depend on any axioms\n", str(bad_formal)])
    assert r.returncode != 0, "FAIL: production lean audit missed user-declared `axiom` in .lean file"
    assert "user-declared Lean axiom" in r.stderr

    # 3. Production ledger check: committed VERIFICATION.json passes when live counts match,
    #    and fails on dirty flag, prover version drift, count drift, and CBMC proof-list drift.
    ledger_path = root / "VERIFICATION.json"
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    live_lean = str(ledger["results"]["lean4"]["audited_headline_theorems"])
    live_z3 = str(ledger["results"]["z3_qf_fpbv"]["unsat_theorems"])
    live_verus = str(ledger["results"]["verus"]["verified_obligations"])
    live_verus_ver = str(ledger["provers"]["verus"])
    live_z3_ver = str(ledger["provers"]["z3"])
    live_cbmc = str(ledger["results"]["cbmc"]["verified_proofs"])
    live_cbmc_proofs = json.dumps(ledger["results"]["cbmc"]["proofs"])

    r_ok = run_audit([
        "ledger", str(ledger_path), str(root),
        live_lean, live_z3, live_verus, live_verus_ver, live_z3_ver, live_cbmc, live_cbmc_proofs,
    ])
    assert r_ok.returncode == 0, f"FAIL: committed VERIFICATION.json failed production ledger check: {r_ok.stderr}"

    stale = json.loads(json.dumps(ledger))
    stale["dirty_files_at_generation"] = 1
    stale["results"]["verus"]["verified_obligations"] = 999999
    stale["results"]["lean4"]["audited_headline_theorems"] = 1
    stale["results"]["cbmc"]["verified_proofs"] = 1
    stale["results"]["cbmc"]["proofs"] = ["fake_proof"]
    stale_path = tmp / "STALE_VERIFICATION.json"
    stale_path.write_text(json.dumps(stale), encoding="utf-8")

    r_bad = run_audit([
        "ledger", str(stale_path), str(root),
        live_lean, live_z3, live_verus, live_verus_ver, live_z3_ver, live_cbmc, live_cbmc_proofs,
    ])
    assert r_bad.returncode != 0, "FAIL: production ledger check accepted stale VERIFICATION.json"
    for expected_substr in ["dirty tree", "Verus obligations", "Lean theorems", "CBMC proofs", "CBMC proof list"]:
        assert expected_substr in r_bad.stderr, f"FAIL: missing {expected_substr!r} in {r_bad.stderr!r}"

print("[verify-proofs.test] PASS: production proof_audit.py rejected all planted cheats, bad axioms & ledger drift.")
PY
