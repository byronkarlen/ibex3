# PGO training reuses old bytecode after a workload changes

**Status:** Closed
**Resolution:** key PGO training bytecode cache by SHA-256 of wrapped source, compilation flags, and compiler binary while preserving cross-pass reuse
**Systems:** Benchmarks, PGO, Build
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-02

Verified with the unmodified training runner, the real compiler and VM, and a two-workload fixture. Warm a cache with `function benchMain(){return 1}`. Change that workload to compute `1` using a loop while keeping the ID and expected answer. Both training runs succeed. The warm artifact’s SHA-256 prefix stays `63f85db203705d`. A fresh cache on the new source produces `defd1a019001af`. The second warm run trains on the old instructions.

`bench/pgo-train.mjs:145` keys the artifact only by workload ID and file existence. `scripts/build-pgo.sh:79` preserves that directory across builds and only builds the default compiler when its binary is missing. Refresh training bytecode when the wrapped source, compilation options or compiler change. Preserve reuse between the C and Rust passes with the same inputs.

Reviewed at `ce00904`.
