# Blind Panel Review — LLP 0003 (`gpt-6.2-astra`)

- **Reviewer:** Astra (`gpt-6.2-astra`, blind, read-only)
- **Verdict:** **Revise**

## Findings

- **Snapshot restore** would reuse the saving process’s `StringExternal.data_ptr`, `ArrayBuffer.data_ptr` and BigInt limb `Vec` headers. Serialize backing stores by ID, allocate each once, and patch owners while preserving aliases and detachment. Transfer limb ownership exactly once during GC. Rebuild `compiled_id` from source and flags. Validate layout version, cell boundaries and reference kinds. A drained queue can hide pending host I/O. Rebind it under destination permissions or reject the snapshot. Test restore in a fresh process at a different cage base.

- **Moving GC** must rewrite `HeapPtr32` and pointer-tagged `SmallValue` slots, including queued jobs and suspended frames. Root trap operands across callbacks. An old Promise receiving a young result and an old entries array receiving a young key each need a write barrier on the slot owner.

- **WeakMap** entries retain values when both table and key are live. Mark to a fixed point before clearing. Forward or clear nursery weak edges in old tables. Weak collections accept nonregistered symbols. For `Map`/`Set`, `CellId` hashing splits equal strings and BigInts. Implement `SameValueZero`, preserve object hashes across relocation, and repair live iterator cursors during tombstone compaction.

- **RegExp’s `lastIndex`** accepts arbitrary JS values. `ToLength` can run user code, and writes can throw. `g` searches forward, `y` forbids scanning even with `g`, and both reset on failure. Empty `exec` matches write the match end. `matchAll` advances separately. Preserve UTF-16 indices and lone surrogates. Byte skipping requires a mandatory prefix under the active case folding. Restore captures per backtracking branch. Meter compilation, scans, retries and backreference comparisons by work performed. Bound stack and capture memory. ES2024 also requires `d`, `v`, lookbehind and named backreferences.

- **Async functions** start synchronously. Lower `await` with intrinsic `PromiseResolve` and `PerformPromiseThen`, preserving pending returns and throws through `finally`. Reaction triples omit species-provided resolve/reject functions. Run jobs under their recorded realm and authority at host checkpoints, sharing one turn budget across recursively enqueued jobs.

- **Array `for..of`** must guard `@@iterator` and `next`, observe changing length and inherited indices at holes, and run `IteratorClose` on `break`, `return` or body throws.

- **Derived `this`** starts uninitialized. `super()` forwards `new.target`, binds the returned object, then initializes derived fields. `super` accessors use the home object’s prototype and the actual receiver. Symbol-backed private fields leak through `Reflect.ownKeys`. Use brand-checked private slots.

- **Proxy dispatch** must cover cached prototype walks from ordinary receivers, calls and construction. Check revocation on entry and target invariants after reentrant traps. `globalThis` can transitively expose host capabilities. Gate `eval` and every dynamic function constructor per realm. Direct `eval` needs live bindings and inherits their authority.
