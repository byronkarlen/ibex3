# Restoring a Web snapshot drops the requested clock and breaks JSON stdout

**Status:** Closed
**Resolution:** Added Vm::from_snapshot_with_config_and_natives and forwarded full VmConfig (clock, console capture, host_env) through CLI Web and non-Web snapshot restore in crates/ibex-cli/src/main.rs.
**Systems:** CLI, Web features, Snapshot restore
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Dropped plumbing · Feature-flag and link-unit seams · Asymmetric pairs
**Verification:** Saved and restored a Web snapshot with the all-features CLI and compared with a fresh launch.

Save a Web snapshot containing a function that logs and returns `Date.now()`. Invoke it with `--web --load-snapshot state.ibs --now-ms 456 --json --call report`. It logged the wall clock on a separate stdout line, returned that wall-clock value and produced an empty JSON logs array. A fresh launch returned 456 and captured the log inside its single JSON report.

The CLI prepares the fixed clock and JSON console at lines 534–548. The Web restore branch at lines 562–568 forwards only the heap size and natives; the helper rebuilds the remaining config from its defaults. Bind the requested host environment on restore and verify that stdout parses as one JSON object. [CLI configuration](../../crates/ibex-cli/src/main.rs) · [Snapshot helper, lines 463–480](../../crates/ibex-vm/src/snapshot_restore.rs)
