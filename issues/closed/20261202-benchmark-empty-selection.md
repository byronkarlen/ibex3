# A benchmark run can succeed after dropping requested engines and every workload

**Status:** Closed
**Resolution:** fail fast with clear diagnostics and skip writing --out when explicitly requested engines are missing or --filter matches zero workloads
**Systems:** Benchmarks, Tooling
**Severity:** P3
**Author:** Codex
**Date:** 2026-12-02

Verified with `node bench/run.mjs --engines node,unavailable --filter no-such-workload --out /tmp/empty-bench.json`. It exits zero and writes a result containing only the Node engine and an empty `workloads` object. An automated comparison can therefore report success without collecting its requested measurements.

`bench/run.mjs:146` silently filters the explicit engine list. The workload filter at line 155 has no empty-result check. Report missing explicitly requested engines and no-match workload filters before reporting a successful run. Keep automatic engine discovery usable when the caller supplied no engine list.

Reviewed at `ce00904`.
