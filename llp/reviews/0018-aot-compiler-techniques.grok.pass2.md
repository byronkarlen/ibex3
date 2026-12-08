# Panel Review (Pass 2): LLP 0018 & 0018.000–0018.004 — Grok

- **Documents:** `llp/0018-aot-compiler-techniques.research.md`, `llp/0018.000`–`0018.004` (Pass 2 Revised Draft)
- **Reviewer:** Seat 5 (Weight 5) — Grok (`grok -p ... -m grok-4.7 --effort xhigh`)
- **Date:** 2026-12-06
- **Mode:** Mutually blind 5-seat weighted panel (`Neon > Fable > Astra > Opus > Grok`)

---

I'll read the revised Pass 2 drafts against the rules and the AOT/VM code, and report only remaining fundamental issues.The drafts are in. Next I’ll check the fuel, GC, string, and lockdown claims against the VM and AOT code.There are four remaining fundamental issues. These drafts are not ready to implement.

**1. `0018.003` optimizes a replace path that `j6-marked` never runs.**
`MD.replace(re, string)` goes through `String.prototype.replace` to `RegExp.prototype[@@replace]`, which is `builtin_regexp_symbol_replace` in `regexp_es2024.rs`. That function converts the whole string to UTF-16, then calls `regexp_exec` once per match and builds a match object each time. `string_replace_regexp` in `regexp_js.rs` runs only when `@@replace` is missing. Default intrinsics install `BuiltinId::RegExpSymbolReplace`, so a faster `string_replace_regexp` does not move `j6-marked` for the interpreter or AOT.

Fix: put the streaming scanner in `builtin_regexp_symbol_replace` (and the global `@@match` path), and only when `is_plain_fast_regexp` is true: native `exec`, default prototype, no own properties. On that gate, scan code units (UTF-16 and Latin-1), not raw bytes, and keep `lastIndex` reset, empty-match advance, and `charge_runtime_fuel`. Any other regexp stays on `regexp_exec`.

**2. `0018.001` can put a `fast_leaf` call inside a `restrict` chunk. That is C undefined behavior.**
The chunk helper is `restrict`-qualified only when the typed-array ranges are disjoint. `restrict` means that while the helper runs, those objects are accessed only through those pointers. `splitSum` and any other `always_inline` leaf load the same buffer through a cage pointer. Inlining that leaf into the helper, or calling it from the helper, breaks `restrict`. Clang `-O3` may miscompile it. `exact3-sumtree` is the loop that both walks a `Float64Array` and calls a leaf on that array.

Fix: a `restrict` chunk may only use its `restrict` pointers. Leave `fast_leaf` calls outside that helper, or pass the same `restrict` pointers through and make every access in the leaf derive from them.

**3. `0018.001` allows a signed `int32_t` loop counter up to `2^31 - 1`. The increment is signed-overflow undefined behavior.**
The rule is `0 <= init <= lim <= 2^31 - 1`, held as `int32_t` or `uint32_t`, for both `iv < lim` and `iv <= lim`. For `iv <= 2147483647`, the body runs with `iv == 2147483647` and the next `int32_t` increment overflows. In C that is undefined behavior, not wrap. `uint32_t` can represent the successor `2^31`. `int32_t` cannot.

Fix: the counter type must represent `last_iv + step`. Use `uint32_t` or `int64_t` for that bound. Use `int32_t` only when `last_iv < 2147483647`.

**4. `0018.000` cannot produce the `RangeError` stack it claims.**
`make_range_error` captures `Error.stack` by walking `vm->fp` (`format_stack_trace` in `stack_trace.rs`). The zero-frame path never pushes those `CallFrame`s. On `DISPATCH_STACK_OVERFLOW` the outer frame calls `ibex_slow_stack_overflow`, so the stack shows the entry frame, not the recursive depth. The message can match. The stack does not. That breaks the RFC's overflow parity for `try { fib(1e9) } catch (e) { e.stack }`.

Fix: keep the fast path frameless. On the overflow edge only, before `ibex_slow_stack_overflow`, synthesize the missing `(fn_id, pc)` frames (or teach `format_stack_trace` to read a side list the direct calls already counted). Do not call `ibex_slow_stack_overflow` until that list is visible to the walker.
