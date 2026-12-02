# RegExp matching never charges the embedding VM’s fuel budget

**Status:** Closed
**Resolution:** Threaded host VM fuel through RegExp exec/test/match/matchAll/search/replace/split with exact step accounting and DISPATCH_BUDGET exhaustion.
**Systems:** VM, RegExp, Fuel
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-02

Verified by running `console.log(/^[abc]+$/.test('abca'));` with `ibex3 --fuel 1 --print-fuel`. It matches and reports `fuel_spent=0`. `crates/ibex-vm/src/regexp_js.rs:149` passes the input and start index to the matcher. `crates/ibex-vm/src/regexp_exec.rs:152` starts a private fixed step counter, and `regexp_exec.rs:191` restarts it for each global match. Neither path consults or accounts against the host grant.

LLP 0001 §8 and LLP 0003 §2 describe a single deterministic budget for dispatch and matching. Thread that budget through `exec`, `test` and bulk string operations, preserving accounting even when a match stops early. Check that the host can observe the work and exhaust a deliberately small grant on ordinary matching.

Reviewed at `ce00904`.
