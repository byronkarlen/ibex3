#!/usr/bin/env bash
# Planted-cheat self-test exercising the EXACT production audit entrypoint (`scripts/proof_audit.py`)
# invoked by `scripts/verify-proofs.sh` (LLP 0015 / LLP 0015.001).

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
AUDIT="$ROOT/scripts/proof_audit.py"

if [ ! -f "$AUDIT" ]; then
    echo "[verify-proofs.test] FAIL: missing production audit engine $AUDIT" >&2
    exit 1
fi

export PATH="$HOME/.local/share/verus/verus-arm64-macos:$HOME/.local/share/verus/verus-x86-linux:/opt/homebrew/bin:$PATH"
Z3_BIN="${Z3_BIN:-$(command -v z3 || true)}"

python3 - "$ROOT" "$AUDIT" "$Z3_BIN" <<'PY'
import json
import pathlib
import subprocess
import sys
import tempfile

root = pathlib.Path(sys.argv[1])
audit = pathlib.Path(sys.argv[2])
z3_bin = sys.argv[3]

def run_audit(args, stdin_text=None):
    return subprocess.run(
        [sys.executable, str(audit), *args],
        input=stdin_text,
        text=True,
        capture_output=True,
    )

with tempfile.TemporaryDirectory(prefix="ibex_proof_audit_test_") as td:
    tmp = pathlib.Path(td)

    # 1. Production Verus default-deny cheat audit: rejects every cheat, string-masked bypass,
    #    default-deny verifier attribute, recursive submod cheat, and undocumented core cfg gate.
    must_reject_proof = [
        "assume(false);",
        "assume\n(false);",
        'let _ = "/*"; assume(false); let _ = "*/";',
        "  admit();",
        "#[verifier::external_body]\nfn f() {}",
        "#[verifier::external]\nfn f() {}",
        "#[verifier::external_fn_specification]\nfn f() {}",
        "#[verifier(external)]\nfn f() {}",
        "#[verifier::exec_allows_no_decreases_clause]\nfn f() {}",
        "assume_specification[ foo ]();",
        "#[verifier::truncate]\nfn f() {}",
        "axiom fn sneak();",
        "#[cfg(false)]\nfn hidden() {}",
        "macro_rules! hide { () => {}; }",
    ]
    for i, sample in enumerate(must_reject_proof):
        p = tmp / f"bad_{i}.rs"
        p.write_text(sample, encoding="utf-8")
        r = run_audit(["verus", str(p)])
        assert r.returncode != 0, f"FAIL: production verus audit did not reject {sample!r}"
        assert "CHEAT HIT" in r.stderr, f"FAIL: expected CHEAT HIT diagnostic for {sample!r}, got {r.stderr!r}"

    # Recursive subdirectory scanning in formal/verus/
    sub = tmp / "verus_tree" / "nested"
    sub.mkdir(parents=True)
    (sub / "cheat.rs").write_text("fn x() { assume(false); }\n", encoding="utf-8")
    r_rec = run_audit(["verus", str(tmp / "verus_tree")])
    assert r_rec.returncode != 0, "FAIL: recursive verus directory scan missed nested cheat.rs"

    # Undocumented #[cfg(not(verus_keep_ghost))] in a shared production core must fail closed
    bad_core = tmp / "value_core.rs"
    bad_core.write_text("#[cfg(not(verus_keep_ghost))]\npub fn sneaky() {}\n", encoding="utf-8")
    r_core = run_audit(["verus", "--cores", str(bad_core)])
    assert r_core.returncode != 0, "FAIL: core audit allowed undocumented #[cfg(not(verus_keep_ghost))]"

    good_core = tmp / "ept_core.rs"
    good_core.write_text("#[cfg(not(verus_keep_ghost))]\nmacro_rules! verus_items { ($($t:tt)*) => {}; }\n", encoding="utf-8")
    r_core_ok = run_audit(["verus", "--cores", str(good_core)])
    assert r_core_ok.returncode == 0, f"FAIL: core audit rejected clean verus_items shim: {r_core_ok.stderr}"

    must_accept = [
        "//! Verified offline with zero trust waivers.",
        "fn check_assumed_value() { let mut v = Vec::new(); v.truncate(0); }",
    ]
    for i, sample in enumerate(must_accept):
        p = tmp / f"good_{i}.rs"
        p.write_text(sample, encoding="utf-8")
        r = run_audit(["verus", str(p)])
        assert r.returncode == 0, f"FAIL: production verus audit falsely rejected {sample!r}: {r.stderr}"
        assert r.stdout.strip() == "0"

    # 2. Production Lean 3-axiom audit: only {propext, Classical.choice, Quot.sound};
    #    rejects sorryAx, bv_decide, native_decide, Lean.ofReduceBool, Lean.trustCompiler,
    #    user/noncomputable axioms, and @[implemented_by]/@[extern]/@[csimp].
    clean_formal = tmp / "formal_clean"
    clean_formal.mkdir()
    (clean_formal / "Ok.lean").write_text("-- clean proof\ntheorem ok : True := trivial\n", encoding="utf-8")

    for good_out in [
        "'IbexFormal.foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
        "'IbexFormal.bar' does not depend on any axioms\n",
    ]:
        r = run_audit(["lean", "-", str(clean_formal)], stdin_text=good_out)
        assert r.returncode == 0, f"FAIL: production lean audit rejected clean output {good_out!r}: {r.stderr}"
        assert r.stdout.strip() == "1 0 0", f"unexpected output: {r.stdout!r}"

    for bad_out in [
        "'IbexFormal.baz' depends on axioms: [IbexFormal.cheat]\n",
        "'IbexFormal.baz' depends on axioms: [IbexFormal.baz._native.bv_decide.ax_1_5]\n",
        "'IbexFormal.baz' depends on axioms: [Lean.ofReduceBool, Lean.trustCompiler]\n",
        "'IbexFormal.qux' depends on axioms: [my_axiom, sorryAx]\n",
    ]:
        r = run_audit(["lean", "-", str(clean_formal)], stdin_text=bad_out)
        assert r.returncode != 0, f"FAIL: production lean audit accepted bad axioms: {bad_out!r}"

    for idx, bad_lean_src in enumerate([
        "axiom cheat : False\n",
        "noncomputable axiom spoof : False\n",
        "/- /- nested -/ axiom sneaky : False -/\n",
        "@[implemented_by fake] def real : Bool := false\n",
        "@[csimp] theorem bad : True := trivial\n",
    ]):
        bf = tmp / f"formal_bad_{idx}"
        bf.mkdir()
        (bf / "Cheat.lean").write_text(bad_lean_src, encoding="utf-8")
        r = run_audit(["lean", "'IbexFormal.foo' does not depend on any axioms\n", str(bf)])
        assert r.returncode != 0, f"FAIL: production lean audit missed {bad_lean_src!r}"

    # 3. Z3 non-vacuity audit (top-level assert, literal assert false, and inside-push contradiction)
    if z3_bin:
        bad_z3_top = tmp / "bad_top.smt2"
        bad_z3_top.write_text("(set-logic QF_BV)\n(assert false)\n(push)\n(assert true)\n(check-sat)\n(pop)\n", encoding="utf-8")
        assert run_audit(["z3", str(bad_z3_top), z3_bin, "1"]).returncode != 0, "FAIL: z3 audit missed top-level assert"

        bad_z3_vac = tmp / "bad_vac.smt2"
        bad_z3_vac.write_text(
            "(set-logic QF_BV)\n(declare-const x (_ BitVec 8))\n"
            "(push)\n(assert (= x #x00))\n(assert (= x #x01))\n(assert (not (= x #x02)))\n(check-sat)\n(pop)\n",
            encoding="utf-8",
        )
        assert run_audit(["z3", str(bad_z3_vac), z3_bin, "1"]).returncode != 0, "FAIL: z3 audit missed contradictory inside-push hypotheses"

        good_z3 = tmp / "good.smt2"
        good_z3.write_text(
            "(set-logic QF_BV)\n(declare-const x (_ BitVec 8))\n"
            "(push)\n(assert (= x #x00))\n(assert (not (= (bvadd x #x01) #x01)))\n(check-sat)\n(pop)\n",
            encoding="utf-8",
        )
        r_gz3 = run_audit(["z3", str(good_z3), z3_bin, "1"])
        assert r_gz3.returncode == 0 and r_gz3.stdout.strip() == "1", f"FAIL: z3 audit rejected clean file: {r_gz3.stderr}"

    # 4. CBMC literal-vacuity audit
    bad_c = tmp / "bad_cbmc.c"
    bad_c.write_text("void p(void) { __CPROVER_assume( 0 ); __CPROVER_assert(0, \"x\"); }\n", encoding="utf-8")
    assert run_audit(["cbmc", str(bad_c)]).returncode != 0, "FAIL: cbmc audit missed __CPROVER_assume(0)"

    good_c = tmp / "good_cbmc.c"
    good_c.write_text("void p(unsigned x) { __CPROVER_assume(x < 10); __CPROVER_assert(x < 10, \"x\"); }\n", encoding="utf-8")
    assert run_audit(["cbmc", str(good_c)]).returncode == 0, "FAIL: cbmc audit falsely rejected clean harness"

    # 5. Production ledger check: committed VERIFICATION.json passes when live counts match,
    #    and fails on dirty flag, prover version drift, count drift, and CBMC proof-list drift.
    ledger_path = root / "VERIFICATION.json"
    ledger = json.loads(ledger_path.read_text(encoding="utf-8"))
    live_lean = str(ledger["results"]["lean4"]["audited_headline_theorems"])
    live_z3_fpbv = str(ledger["results"]["z3_qf_fpbv"]["unsat_theorems"])
    live_z3_bv = str(ledger["results"]["z3_qf_bv"]["unsat_theorems"])
    live_verus = str(ledger["results"]["verus"]["verified_obligations"])
    live_verus_ver = str(ledger["provers"]["verus"])
    live_z3_ver = str(ledger["provers"]["z3"])
    live_cbmc = str(ledger["results"]["cbmc"]["verified_proofs"])
    live_cbmc_proofs = json.dumps(ledger["results"]["cbmc"]["proofs"])

    r_ok = run_audit([
        "ledger", str(ledger_path), str(root),
        live_lean, live_z3_fpbv, live_z3_bv, live_verus, live_verus_ver, live_z3_ver, live_cbmc, live_cbmc_proofs,
    ])
    assert r_ok.returncode == 0, f"FAIL: committed VERIFICATION.json failed production ledger check: {r_ok.stderr}"

    stale = json.loads(json.dumps(ledger))
    stale["dirty_files_at_generation"] = 1
    stale["results"]["verus"]["verified_obligations"] = 999999
    stale["results"]["lean4"]["audited_headline_theorems"] = 1
    stale["results"]["z3_qf_bv"]["unsat_theorems"] = 1
    stale["results"]["cbmc"]["verified_proofs"] = 1
    stale["results"]["cbmc"]["proofs"] = ["fake_proof"]
    stale_path = tmp / "STALE_VERIFICATION.json"
    stale_path.write_text(json.dumps(stale), encoding="utf-8")

    r_bad = run_audit([
        "ledger", str(stale_path), str(root),
        live_lean, live_z3_fpbv, live_z3_bv, live_verus, live_verus_ver, live_z3_ver, live_cbmc, live_cbmc_proofs,
    ])
    assert r_bad.returncode != 0, "FAIL: production ledger check accepted stale VERIFICATION.json"
    for expected_substr in ["dirty tree", "Verus obligations", "Lean theorems", "z3_qf_bv", "CBMC proofs", "CBMC proof list"]:
        assert expected_substr in r_bad.stderr, f"FAIL: missing {expected_substr!r} in {r_bad.stderr!r}"

print("[verify-proofs.test] PASS: production proof_audit.py rejected all planted cheats, bad axioms, vacuity & ledger drift.")
PY
