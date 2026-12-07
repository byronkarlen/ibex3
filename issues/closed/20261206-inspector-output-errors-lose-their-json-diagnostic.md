# A profiler output write failure returns a JSON error with no explanation

**Status:** Closed
**Resolution:** Populated structured JSON io error payloads with output kind, path, and cause for CPU profile, fuel profile, and heap snapshot write failures in crates/ibex-cli/src/main.rs.
**Systems:** CLI, Inspection, Structured diagnostics
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Swallowed errors · Halfway failure and unwinding
**Verification:** Ran the inspection-enabled CLI with a valid program and an output under a nonexistent directory.

Request `--json --cpu-profile missing/profile.cpuprofile` while running a successfully compiled script. The process exited with status 2 and the output reported failure, but its error field was null and stderr was empty. Callers cannot tell which requested output failed or why.

The profile and heap snapshot branches set the exit status at lines 804–835 but populate no structured error. Snapshot-save failure already supplies an I/O payload at lines 843–856. Return a diagnostic with the output kind and cause for each inspector writer and check it with JSON mode enabled. [CLI output handling](../../crates/ibex-cli/src/main.rs)
