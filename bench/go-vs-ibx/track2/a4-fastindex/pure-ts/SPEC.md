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

## Pure-TS Arm (`app.ts`)
- Write a single standalone TypeScript CLI (`app.ts`) targeting `ibex` (`node:fs`, `node:path`, `node:process`).
- Verify with `node ../smoke.mjs /Users/ccheever/projects/ibex3/target/release/ibex run app.ts`.
