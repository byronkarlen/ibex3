# a4-fastindex: Local Multi-File Code & Doc Indexer + Search CLI

Build a fast developer CLI that recursively walks a directory of source/doc files, tokenizes ASCII identifiers,
computes per-document and corpus-wide token frequencies, scores a multi-term query, and prints the top-5 matching files.

## CLI Interface
- Usage: `<bin> [--mode interp|aot] <corpus-dir> <term1,term2,...>`

## Indexing Rules
1. Recursively walk `<corpus-dir>`, collecting regular files whose name ends in `.ts`, `.rs`, `.go`, or `.md`.
   Sort collected files lexicographically by relative POSIX path (e.g. `dir/a.ts` < `dir/b.md`).
2. For each file, tokenize its raw bytes into ASCII identifier tokens:
   - Start char: `[A-Za-z_]`
   - Continuation chars: `[A-Za-z0-9_]`
   - Convert ASCII uppercase `A-Z` to lowercase `a-z`.
   - Keep only tokens of length `2 <= len <= 32`.
   - Compute FNV-1a 32-bit hash (`offset=2166136261`, `prime=16777619`) of each lowercased token.
   - Track `totalTokens` (sum of all kept tokens across all files), `uniqueHashes` (count of distinct 32-bit token hashes across the entire corpus), and for each query term (lowercased, comma-separated, hashed with FNV-1a 32-bit):
     - `tf[doc][q]`: number of occurrences of query term `q`'s hash in `doc`.
     - `df[q]`: number of documents with `tf[doc][q] > 0`.
3. Query Scoring & Ranking:
   For each document `d`:
   - `score = sum_{q where tf[d][q] > 0} (tf[d][q] * (1000 + floor(10000 / df[q])))`
   - Keep documents with `score > 0`, sort by `score` descending, tie-break by relative path ascending, take top 5.
   - Compute `topHash` = FNV-1a 32-bit hash of the string `"<relpath1>:<score1>,<relpath2>:<score2>,..."` (up to 5 entries, comma-joined, empty string if 0 matches).
4. Print one line to stdout:
   `OK <filesIndexed> <totalTokens> <uniqueHashes> <topHashHex8> <execMs>`

## Ibex Hybrid Arm (`kernel.ibx.ts` + `app.ts` + `build.rs` + `src/main.rs`)
Read `/Users/ccheever/projects/ibex3/bench/go-vs-ibx/track2/HOST_GUIDE.md` first!
- `kernel.ibx.ts`: Certified (`no-alloc`, `bounds-eliminated`, `no-trap`, `terminates`, `bit-exact`) hot-path ASCII identifier tokenizer + FNV-1a 32-bit hasher + per-doc query term counter + corpus unique-hash open-addressed set (`@ibex/std/map` or fixed table).
- `app.ts`: Query string parser + document TF-IDF ranker & top-5 formatter running in `ibex-vm` (`--mode interp`) or `ibex-aot` (`--mode aot`).
- `src/main.rs` + `build.rs` + `Cargo.toml` (package name `a4-fastindex-hybrid`): Thin Rust CLI walking `<corpus-dir>`, reading files, calling `kernel_ffi` zero-copy on file bytes, invoking `app.ts` for ranking, and printing `OK ...`.
- Build with `cargo build --release --manifest-path /Users/ccheever/projects/ibex3/bench/go-vs-ibx/track2/Cargo.toml -p a4-fastindex-hybrid` and verify BOTH `--mode interp` and `--mode aot` with `node ../smoke.mjs`!
