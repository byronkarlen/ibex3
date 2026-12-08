# What ibex3 Does Not Do

This is the most valuable file in the repository. It should stay longer than the doing-list.

## The bar that makes this list derivable

Exact3 runs real JavaScript and TypeScript data modules from AOT bytecode at **≤ 1.0× Hermes
boot time and execution time**, sharing records, strings, and buffers with Contract and Rust
without JSON serialization. Everything not required by that does not exist.

## Not building

- **A JIT compiler (for now).** iOS forbids writable-executable memory, mobile apps care more about
  startup and binary size than JIT warmup, and hot compute belongs in AOT compilation or Rust.
  Keep the VM's frame, IC, and slow-path seams clean so a future JIT isn't foreclosed, but do
  not build one or spend runtime/size budget on it.
- **Exact2 or legacy Ibex compatibility.** Clean break for Exact3 (`expo/exact3`) only; no
  Hermes/JSI shims or legacy Ibex runtime APIs.
- **A full Node or Bun server runtime, package manager, or N-API host.** ibex3 is an embeddable
  VM for Exact3, not a drop-in Express/Next.js server runtime, bundler, or package manager.
  *(Scope trade, 2026-12-06, LLP 0019: carved out an opt-in leaf crate `crates/ibex-standalone`
  for prebuilt `.ibc` single-file TypeScript CLI packaging over a minimal Tier 1 CLI subset,
  linking 0 bytes into `ibex-vm`/`ibex-cli`; in exchange, Tier 2 server networking
  `node:http`/`https`/`net`/`tls`/`dns`/`AsyncLocalStorage`, N-API addons, and default per-app
  Clang AOT CLI packaging are explicitly kept off the doing-list.)*
- **A bespoke JS/TS parser from scratch.** Reuse an ultra-fast Rust frontend (e.g., Oxc) for
  parsing and TypeScript stripping unless measurements force a custom parser.
- **Runtime `eval` before the AOT VM meets the Hermes bar.** Keep scoping and bytecode
  compatible so runtime `eval` can be added later (and linked only when used), without
  blocking the core engine.
- **A Contract interpreter.** Open as a future question with low confidence; do not design
  or complicate the JS VM for Contract execution unless proven worthwhile.
- **Lazy `RecordView` proxy objects for Contract rows.** Eagerly materialize small flat rows
  into pre-shaped ordinary JS objects (~50 µs for 4,096 rows), keeping zero-copy for strings
  and `ArrayBuffer`s and laziness at the cursor boundary. Unblocked only if a measured wide
  or deeply nested unread-field Contract workload proves eager materialization misses budget.
- **Browser-engine replacement on the web.** Web targets already have the browser's JS engine.
- **Exact3 crate integration of `.ibx.ts` native C11 leaves before post-Beta reopening.** Exact 3
  `LLP 1208.000` (`expo/exact3` `rules/DEFERRED.md`) keeps Exact 3's first-party Rust crates pure
  Rust and defers `LLP 0020.004` §4–§6 (`js/ibex-leaf-api`, `js/ibex/src/leaves.rs`,
  `js/ibex-search-kernel`) until after Beta and `LLP 1208` S2 under a new consumer-backed Spec.

## Process not doing

- **No speculative specs.** A spec needs an implementer and a date, or it is not written.
- **No safe-Rust-only dogma on hot paths.** Use Rust by default, and use `unsafe` Rust,
  assembly, and SIMD freely behind narrow, tested boundaries whenever benchmarks require it.
- **No blocking check slower than 60 seconds** or that cannot be run locally.
- **No per-PR metadata, review-round bureaucracy, or extra blocking checks beyond five.**

## Deliberately worse

- **No backwards compatibility before 1.0.** Bytecode format, internal ABIs, and crate APIs
  break freely as measurements guide the design.
- **Generated files are built, never committed.**
- **Sparse prose.** Benchmarks, Test262 counts, and code are the authority.

## Moving something off this list

Write one line naming what it unblocks, and take something off the doing-list in the same
PR. If nothing can come off, the answer is no.
