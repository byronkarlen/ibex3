# LLP 0003 Blind Review — Fable (Claude Opus 4.6)

**Date:** 2026-12-02
**Seat:** Fable (`claude-opus-4-6`)
**Pass:** 1
**Verdict:** Revise

## Key Findings
1. **Ephemeron fixpoint marking:** `WeakMap`/`WeakSet` cannot clear keys during sweep alone — transitive ephemeron chains require a fixpoint convergence loop during marking/evacuation.
2. **Write barriers on `Promise` reactions:** Attaching `.then()` to an old-gen `Promise` mutates `reactions: HeapPtr32` and must fire generational write barriers.
3. **`RegExp` `lastIndex`:** Cannot be a raw `u32`; ES2024 requires a writable JS value (`SmallValue` / ordinary property).
4. **UTF-16 RegExp semantics & lookbehind:** Operate directly on UTF-16/Latin-1 code units (matching VM string representation) and include lookbehind (`(?<=...)`, `(?<!...)`).
5. **Private fields (`#field`) & `for..of`:** Private fields must not be exposed by `Object.getOwnPropertySymbols` / `Proxy` traps; `for..of` array fast-path must guard length/mutation.
6. **Snapshot external `data_ptr` fixup:** `StringExternal` / `ArrayBuffer` store raw host `*mut u8` pointers that must be rebound from `ext_id` on snapshot restore.
7. **Capability security:** Specify `Proxy` internal method trap coverage and unhandled Promise rejection / microtask error propagation boundaries.
