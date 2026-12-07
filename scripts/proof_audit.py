#!/usr/bin/env python3
"""Shared formal-proof audit engine invoked by both `scripts/verify-proofs.sh` and `scripts/verify-proofs.test.sh`."""

from __future__ import annotations

import json
import pathlib
import re
import sys

ALLOWED_LEAN_AXIOMS = {
    "propext",
    "Classical.choice",
    "Quot.sound",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
}

VERUS_CHEAT_RE = re.compile(
    r"(?:^|[^A-Za-z0-9_])(assume|admit)\s*\("
    r"|(?:^|[^A-Za-z0-9_])assume_specification\b"
    r"|verifier::external\b"
    r"|external_body\b"
    r"|verifier::truncate\b"
)

EXPECTED_SHARED_CORES = {
    "crates/ibex-value/src/value_core.rs",
    "crates/ibex-heap/src/ept_core.rs",
    "crates/ibex-bc/src/verify_core.rs",
    "crates/ibex-compile/src/package_policy_core.rs",
    "crates/ibex-vm/src/cap_table_core.rs",
}


def strip_rust_comments(src: str) -> str:
    src = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), src, flags=re.S)
    return "\n".join(re.sub(r"//.*", "", line) for line in src.splitlines())


def audit_lean_output(axiom_out: str, formal_dir: pathlib.Path | None = None):
    user_axioms = []
    if formal_dir is not None:
        for p in sorted(formal_dir.rglob("*.lean")):
            if ".lake" in p.parts:
                continue
            src = re.sub(r"/-.*?-/", "", p.read_text(encoding="utf-8"), flags=re.S)
            for idx, line in enumerate(src.splitlines(), 1):
                code = re.sub(r"--.*", "", line)
                if re.match(r"^\s*(?:private\s+|protected\s+)?axiom\b", code):
                    user_axioms.append(f"{p.name}:{idx}:{code.strip()}")
    theorems = 0
    sorry_count = 0
    unexpected = []
    for m in re.finditer(
        r"^'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)\s*$",
        axiom_out,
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
            if ax not in ALLOWED_LEAN_AXIOMS and not bv_re.match(ax):
                unexpected.append(f"{thm}->{ax}")
    return theorems, sorry_count, unexpected, user_axioms


def audit_verus_files(paths: list[pathlib.Path]) -> list[str]:
    hits = []
    for p in paths:
        clean = strip_rust_comments(p.read_text(encoding="utf-8"))
        for idx, line in enumerate(clean.splitlines(), 1):
            if VERUS_CHEAT_RE.search(line):
                hits.append(f"{p.name}:{idx}:{line.strip()}")
    return hits


def check_ledger_consistency(
    ledger_path: pathlib.Path,
    root: pathlib.Path,
    live_lean: int,
    live_z3: int,
    live_verus: int,
    live_verus_ver: str,
    live_z3_ver: str,
    live_cbmc: int,
    live_cbmc_proofs: list[str],
) -> list[str]:
    if not ledger_path.is_file():
        return ["VERIFICATION.json missing"]
    data = json.loads(ledger_path.read_text(encoding="utf-8"))
    errors = []
    if data.get("schema_version") != 1:
        errors.append(f"unexpected schema_version={data.get('schema_version')}")
    if data.get("dirty_files_at_generation") != 0:
        errors.append(
            f"VERIFICATION.json generated from dirty tree ({data.get('dirty_files_at_generation')})"
        )

    toolchain = (root / "formal" / "lean-toolchain").read_text(encoding="utf-8").strip()
    m_ver = re.search(r"v(\d+\.\d+\.\d+)", toolchain)
    provers = data.get("provers", {})
    if m_ver and f"version {m_ver.group(1)}" not in str(provers.get("lean4", "")):
        errors.append(
            f"provers.lean4 ({provers.get('lean4')!r}) does not match formal/lean-toolchain ({toolchain!r})"
        )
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
        errors.append(
            f"live Lean theorems ({live_lean}) < ledger ({lean.get('audited_headline_theorems')})"
        )
    if int(lean.get("audited_headline_theorems", 0)) != live_lean:
        errors.append(
            f"ledger Lean theorems ({lean.get('audited_headline_theorems')}) != live ({live_lean}) — refresh VERIFICATION.json"
        )

    z3 = res.get("z3_qf_fpbv", {})
    if z3.get("status") != "passed" or int(z3.get("unsat_theorems", 0)) != live_z3:
        errors.append(f"z3 ledger mismatch: {z3} vs live={live_z3}")

    verus = res.get("verus", {})
    if verus.get("status") != "passed" or verus.get("errors") != 0 or verus.get("assume_or_admit_or_external_body") != 0:
        errors.append(f"verus ledger status/cheats invalid: {verus}")
    if int(verus.get("verified_obligations", 0)) != live_verus:
        errors.append(
            f"ledger Verus obligations ({verus.get('verified_obligations')}) != live ({live_verus}) — refresh VERIFICATION.json"
        )

    cbmc = res.get("cbmc", {})
    if cbmc.get("status") != "passed" or cbmc.get("errors") != 0:
        errors.append(f"cbmc ledger status/errors invalid: {cbmc}")
    if int(cbmc.get("verified_proofs", 0)) != live_cbmc:
        errors.append(
            f"ledger CBMC proofs ({cbmc.get('verified_proofs')}) != live ({live_cbmc}) — refresh VERIFICATION.json"
        )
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

    if set(verus.get("shared_production_cores", [])) != EXPECTED_SHARED_CORES:
        errors.append(f"ledger shared_production_cores mismatch: {verus.get('shared_production_cores')}")

    return errors


def main(argv: list[str]) -> int:
    if len(argv) < 2:
        sys.stderr.write("usage: proof_audit.py <lean|verus|ledger> ...\n")
        return 2
    cmd = argv[1]
    if cmd == "lean":
        if len(argv) != 4:
            sys.stderr.write("usage: proof_audit.py lean <axiom_out_or_minus> <formal_dir>\n")
            return 2
        axiom_out = sys.stdin.read() if argv[2] == "-" else argv[2]
        formal_dir = pathlib.Path(argv[3]) if argv[3] else None
        theorems, sorry_count, unexpected, user_axioms = audit_lean_output(axiom_out, formal_dir)
        if user_axioms:
            sys.stderr.write(
                "[verify-proofs] FAIL: user-declared Lean axiom(s): " + ", ".join(user_axioms) + "\n"
            )
            return 1
        print(f"{theorems} {sorry_count} {len(unexpected)}")
        if sorry_count or unexpected:
            if unexpected:
                sys.stderr.write(
                    "[verify-proofs] FAIL: unexpected Lean axioms: " + ", ".join(unexpected) + "\n"
                )
            return 1
        return 0
    if cmd == "verus":
        hits = audit_verus_files([pathlib.Path(p) for p in argv[2:]])
        for h in hits:
            sys.stderr.write(f"[verify-proofs] CHEAT HIT: {h}\n")
        print(len(hits))
        return 1 if hits else 0
    if cmd == "ledger":
        if len(argv) != 11:
            sys.stderr.write(
                "usage: proof_audit.py ledger <ledger> <root> <lean> <z3> <verus> <verus_ver> <z3_ver> <cbmc> <cbmc_proofs_json>\n"
            )
            return 2
        errors = check_ledger_consistency(
            ledger_path=pathlib.Path(argv[2]),
            root=pathlib.Path(argv[3]),
            live_lean=int(argv[4]),
            live_z3=int(argv[5]),
            live_verus=int(argv[6]),
            live_verus_ver=argv[7],
            live_z3_ver=argv[8],
            live_cbmc=int(argv[9]),
            live_cbmc_proofs=json.loads(argv[10]),
        )
        if errors:
            for e in errors:
                sys.stderr.write(f"[verify-proofs] LEDGER DRIFT: {e}\n")
            return 1
        print(
            f"[verify-proofs] PASS: VERIFICATION.json matches live provers "
            f"(Lean={argv[4]}, Z3={argv[5]}, Verus={argv[6]}, CBMC={argv[9]}, 5 shared cores)"
        )
        return 0
    sys.stderr.write(f"unknown proof_audit subcommand: {cmd}\n")
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
