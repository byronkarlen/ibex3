# `bench/go-vs-ibx`: Ibex TS (`.ibx.ts`) & Ibex Hybrid vs Go Benchmark Suite

Reproducible benchmark suite comparing **Ibex TS (`.ibx.ts`)**, **Pure TypeScript on Ibex (`ibex run` / `ibex build --aot`)**, and **Ibex Hybrid (thin Rust host + certified `.ibx.ts` C11 `-O3` kernel + `.ts` on `ibex-vm`/`ibex-aot`)** against **Go** on Apple Silicon (`darwin/arm64`).

Every implementation in Track 1 and Track 2 was authored blind by a frontier model in strict directory isolation (0 transcript leaks across all 24 authoring runs) and cross-verified for bit-exact output parity across all arms.

See [LLP 0020.024](../../llp/0020.024-ibex-ts-vs-go-benchmark.research.md) for the full analysis and root-cause profiling, and [LLP 0020.025](../../llp/0020.025-ibex-ts-track1-codegen-and-stdlib-fastpaths.rfc.md) for the Track 1 codegen optimization RFC.

## Structure

- `track1/` — 6 direct kernel-vs-kernel workloads (`k1`–`k6`), comparing `.ibx.ts` (`--contracts=erase` and `--contracts=boundary`, C11 `-O3`) against frontier Go, Go stdlib baselines (`encoding/json`, `regexp`), and `go-tuned` (`k5` open-addressed slice map).
- `track2/` — 4 complete mixed-stack applications (`a1`–`a4`), comparing Go, Pure-TS (`ibex run` interp + `ibex build --aot`), and Ibex Hybrid (`--mode interp` + `--mode aot`).
  - `a1-logpipe`: 200,000-line (~15.6 MiB) NDJSON streaming log ingestion + dynamic alert rule + JSON report.
  - `a2-edge-router`: Local HTTP/1.1 Keep-Alive multi-tenant webhook gateway (HMAC-SHA256 + JSON + atomic rate limits + fuel-sandboxed policy hook, 20,000 requests across 8 concurrent connections).
  - `a3-simtick`: Deterministic 240 Hz entity simulation (4,096 entities x 1,000 ticks + periodic binary snapshots, bit-exact `f32` FNV-1a hash).
  - `a4-fastindex`: Multi-file developer code/doc indexer & TF-IDF search CLI (800 files, 8.2 MiB).
- `run-track1.mjs`, `track1-drivers.mjs` — Track 1 build, checksum-parity, and timing harness.
- `run-track2.mjs` — Track 2 build (clean + incremental), parity, C11 HTTP/1.1 Keep-Alive load generator, and timing harness.
- `results.json` — Consolidated machine-readable baseline measurements (Track 1 + Track 2 + blind authoring metrics).

## Reproducing

Build release Ibex binaries first from the repository root:

```bash
cargo build --release -p ibex-compiler-cli -p ibex-standalone -p ibex-aot-rt
```

Then run Track 1 and Track 2 on a quiet machine:

```bash
node bench/go-vs-ibx/run-track1.mjs
node bench/go-vs-ibx/run-track2.mjs
```

## Baseline Headline Summary (`5a5328d`, Apple Silicon `darwin/arm64`)

### Track 1 — Kernel vs Kernel (Mean Latency, `--contracts=boundary` vs Go)

| Kernel | `.ibx.ts` (`boundary`) | `.ibx.ts` (`erase`) | Frontier Go | Go Stdlib / Tuned | Binary Size (`.ibx.ts` / Go) | Build (`.ibx.ts` / Go incr / Go clean) |
|---|---:|---:|---:|---:|---:|---:|
| `k1-json-scan-fmt` | 5.93 ms | 6.70 ms | **3.42 ms** | 38.02 ms (`encoding/json`) | **34 KiB** / 2.42 MiB | 369 ms / **93 ms** / 1.51 s |
| `k2-frame-sha256` | 11.40 ms | 11.26 ms | **2.88 ms** | — | **50 KiB** / 2.71 MiB | 221 ms / **99 ms** / 1.50 s |
| `k3-physics-aos` | 9.50 ms | 9.98 ms | **5.01 ms** | — | **33 KiB** / 2.41 MiB | 1,683 ms* / **87 ms** / 1.36 s |
| `k4-dfa-router` | 6.01 ms | 6.88 ms | **5.18 ms** | 45.47 ms (`regexp`) | **66 KiB** / 2.41 MiB | 132 ms / **90 ms** / 1.65 s |
| `k5-pool-map-churn` | **7.61 ms** (p99 184 us) | 7.78 ms | 12.64 ms (p99 2,061 us) | **2.92 ms** (`go-tuned`) | **34 KiB** / 2.42 MiB | 206 ms / **119 ms** / 1.40 s |
| `k6-stencil-dsp` | **7.06 ms** | 10.38 ms | 7.63 ms | — | **34 KiB** / 2.42 MiB | 168 ms / **89 ms** / 1.41 s |

\*`k3-physics-aos` compile time included a 1.59 s `--falsify` timeout inside `--verify`; Tier-1 + Clang `-O3` alone was ~125 ms.

### Track 1 — Post-LLP 0020.025 Results (`--contracts=boundary` now default, unchanged `kernel.ibx.ts`)

| Kernel | Before `.ibx.ts` | **After `.ibx.ts` (default)** | Delta | Frontier Go (same run) | vs Frontier Go | Build (Before -> After) |
|---|---:|---:|---:|---:|---:|---:|
| `k1-json-scan-fmt` | 5.93 ms | **3.79 ms** (p99 3.85 ms) | **-36.1%** | 3.32 ms | 0.88x (**10.84x** vs `encoding/json`) | 369 -> 366 ms |
| `k2-frame-sha256` | 11.40 ms | **2.48 ms** (p99 3.03 ms) | **-78.2% (4.60x)** | 3.02 ms *(hw SHA-256)* | **1.21x faster** *(ARMv8 `sha256CompressBlock`)* | 221 -> 234 ms |
| `k3-physics-aos` | 9.50 ms | **9.34 ms** (p99 9.38 ms) | **-1.7%** | 5.39 ms | 0.58x *(matches pure C 9.41 ms)* | **1,683 -> 124 ms** |
| `k4-dfa-router` | 6.01 ms | **5.03 ms** (p99 5.16 ms) | **-16.3%** | 5.22 ms | **1.04x faster** (**8.86x** vs `regexp`) | 132 -> 139 ms |
| `k5-pool-map-churn` | 7.61 ms | **5.98 ms** (`5.35 ms` `ibx-fast`, **p99 130 us**) | **-21.4% / -29.7%** | 7.83–9.55 ms | **1.46–1.60x faster** *(HalfSipHash-1-3 default; `bsMapI32Fast*` opt-in)* | 206 -> 219–228 ms |
| `k6-stencil-dsp` | 7.06 ms | **6.92 ms** (p99 7.07 ms) | **-2.0%** | 7.81 ms | **1.13x faster** | 168 -> 179 ms |

### Track 2 — Complete Mixed-Stack Applications (`--contracts=boundary`)

| App | Go | Pure-TS (`interp` / `aot`) | Ibex Hybrid (`interp` / `aot`) | Hybrid vs Pure-TS | Hybrid vs Go |
|---|---|---|---|---:|---:|
| `a1-logpipe` (200k lines, exec) | **18.43 ms** (5.5 MiB) | 107.1 / 99.8 ms (100 MiB) | 25.71 / 25.39 ms (19.7 MiB) | **3.9x–4.2x faster** | 0.73x |
| `a2-edge-router` (20k reqs, 8 conns) | 106,529 req/s (p99 172 us, 19.6 MiB) | N/A (no `node:http`) | **175,184 / 168,206 req/s** (p99 **70 / 74 us**, **9.1 MiB**) | — | **1.58x–1.64x faster, 2.3x–2.5x lower p99** |
| `a3-simtick` (4096 x 1000 ticks) | **92.14 us/tick** (p99.9 164 us) | 1,438 / 1,398 us/tick | 102.36 / 102.42 us/tick (p99.9 173–188 us, **3.9 MiB**) | **13.6x–14.1x faster** | 0.90x |
| `a4-fastindex` (800 files, CLI wall) | **12.16 ms** (parallel goroutines) | 176.0 / 144.0 ms | 25.15 / 24.24 ms (single-threaded, **5.2 MiB**) | **5.9x–7.0x faster** | 0.50x |
