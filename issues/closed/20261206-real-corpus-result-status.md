# The real-corpus runner reports success when a requested backend fails

**Status:** Closed
**Resolution:** Tracked per-backend results in bench/real-corpus.mjs, marked AOT failures as aot_fail with diagnostics in JSON, and set exit code 1 on any backend failure.
**Systems:** Benchmarks, AOT, Testing
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

I ran the self-contained Richards workload with one sample and `--aot`, using a compiler wrapper that delegated bytecode compilation to the release compiler and returned a diagnostic for AOT. The runner printed `[PASS] ... aot=ERR`, summarized `1/1 passed, 0 failed`, wrote JSON with `status: "pass"`, and exited 0. In a separate run with an interpreter that returned a diagnostic and a nonzero status, the summary correctly said `0/1 passed` but the runner still exited 0.

AOT errors are recorded in `aotErr` while the workload is unconditionally marked as passed. The summary also leaves the process exit code at its default. Track each requested backend's result, propagate failures to the workload and process status, and keep the diagnostic in the JSON report. Check both backend failures with a one-workload runner fixture. [AOT result aggregation](../bench/real-corpus.mjs#L1070) · [Summary and exit](../bench/real-corpus.mjs#L1118)

Reviewed at `9bce902`.
