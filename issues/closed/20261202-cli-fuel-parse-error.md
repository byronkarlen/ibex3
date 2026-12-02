# An invalid explicit fuel budget silently becomes an unlimited run

**Status:** Closed
**Resolution:** distinguish omitted, valid (including 0), and invalid --fuel arguments in ibex-cli and exit with code 2 before loading modules or snapshots
**Systems:** CLI, Fuel
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified by reading CLI option parsing and VM defaults. `crates/ibex-cli/src/main.rs:39` turns an unsuccessful `u64` parse into `None`. The configuration block at line 80 treats that as an omitted budget and retains `u64::MAX` from `crates/ibex-vm/src/vm.rs:444`. A caller supplying a mistyped or out-of-range numeric limit gets neither a diagnostic nor its requested execution bound.

Treat absence, a valid limit (including zero), and a parse error as distinct CLI states. Reject an invalid explicit value before module loading or snapshot restoration, and keep the documented default for an omitted option.

Reviewed at `ce00904`.
