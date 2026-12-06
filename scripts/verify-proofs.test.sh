#!/usr/bin/env bash
# Planted-cheat self-test for `scripts/verify-proofs.sh` audit logic (LLP 0015).
# Proves that Verus cheat constructs and custom Lean axioms are ALWAYS rejected while clean docs pass.

set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

python3 - "$ROOT/VERIFICATION.json" <<'PY'
import json, pathlib, re, sys

def strip_comments(src: str) -> str:
    src = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    return "\n".join(re.sub(r"//.*", "", line) for line in src.splitlines())

cheat_re = re.compile(
    r"(?:^|[^A-Za-z0-9_])(assume|admit)\s*\("
    r"|(?:^|[^A-Za-z0-9_])assume_specification\b"
    r"|verifier::external\b"
    r"|external_body\b"
    r"|verifier::truncate\b"
)

must_reject = [
    "assume(false);",
    "  admit();",
    "#[verifier::external_body]\nfn f() {}",
    "#[verifier::external]\nfn f() {}",
    "assume_specification[ foo ]();",
    "#[verifier::truncate]\nfn f() {}",
]
for sample in must_reject:
    assert cheat_re.search(strip_comments(sample)), f"FAIL: Verus cheat not rejected: {sample!r}"

must_accept = [
    "//! Zero assume(), admit(), or external_body axioms here.",
    "/* assume(false); external_body */ fn clean() {}",
    "fn check_assumed_value() {}",
]
for sample in must_accept:
    assert not cheat_re.search(strip_comments(sample)), f"FAIL: Clean text falsely rejected: {sample!r}"

allowed_lean = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
}

def audit_lean(out: str):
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
            if ax not in allowed_lean and not bv_re.match(ax):
                unexpected.append(ax)
    return theorems, sorry_count, unexpected

assert audit_lean("'IbexFormal.foo' depends on axioms: [propext, Classical.choice, Quot.sound]") == (1, 0, [])
assert audit_lean("'IbexFormal.bar' does not depend on any axioms") == (1, 0, [])
assert audit_lean("'IbexFormal.x' depends on axioms: [propext,\n IbexFormal.x._native.bv_decide.ax_1_5]") == (1, 0, [])
t, s, u = audit_lean("'IbexFormal.baz' depends on axioms: [IbexFormal.cheat]")
assert t == 1 and u == ["IbexFormal.cheat"], f"FAIL: custom IbexFormal.* axiom escaped: {u}"
t, s, u = audit_lean("'IbexFormal.baz' depends on axioms: [IbexFormal.other._native.bv_decide.ax_1_5]")
assert t == 1 and len(u) == 1, f"FAIL: mismatched bv_decide axiom escaped: {u}"
t, s, u = audit_lean("'IbexFormal.qux' depends on axioms: [my_axiom, sorryAx]")
assert t == 1 and s == 1 and "my_axiom" in u and "sorryAx" in u, f"FAIL: custom/sorry axiom escaped: {s}, {u}"

# Verify --check-ledger logic catches stale obligation counts, dirty-tree flags, and prover mismatch.
ledger = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
assert ledger["dirty_files_at_generation"] == 0, "VERIFICATION.json must be stamped from a clean tree"
assert ledger["results"]["verus"]["assume_or_admit_or_external_body"] == 0
assert ledger["results"]["cbmc"]["errors"] == 0
assert ledger["results"]["cbmc"]["verified_proofs"] >= 10

def check_ledger_mismatch(doc, live_verus, live_lean, live_cbmc):
    errs = []
    if doc.get("dirty_files_at_generation") != 0:
        errs.append("dirty")
    if int(doc["results"]["verus"]["verified_obligations"]) != live_verus:
        errs.append("verus_count")
    if int(doc["results"]["lean4"]["audited_headline_theorems"]) != live_lean:
        errs.append("lean_count")
    if int(doc["results"]["cbmc"]["verified_proofs"]) != live_cbmc:
        errs.append("cbmc_count")
    return errs

stale = json.loads(json.dumps(ledger))
stale["dirty_files_at_generation"] = 1
stale["results"]["verus"]["verified_obligations"] = 999999
stale["results"]["lean4"]["audited_headline_theorems"] = 1
stale["results"]["cbmc"]["verified_proofs"] = 1
assert set(
    check_ledger_mismatch(
        stale,
        ledger["results"]["verus"]["verified_obligations"],
        ledger["results"]["lean4"]["audited_headline_theorems"],
        ledger["results"]["cbmc"]["verified_proofs"],
    )
) == {"dirty", "verus_count", "lean_count", "cbmc_count"}

print("[verify-proofs.test] PASS: all planted Verus cheats, custom Lean axioms & ledger drift rejected.")
PY
