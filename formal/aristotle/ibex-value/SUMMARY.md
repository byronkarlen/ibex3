# Aristotle Audit: `ibex3-value-encoding`

- **Run ID:** `720f76f6-389a-4711-9d87-002305e64d4c` (internal run `c86e0784-f0ab-41f6-92f3-7e19e9d86a36`)
- **Pinned Base Commit:** `4aad5cc` (pre-`LLP 0005.006` sealing)
- **Artifact Audited:** Compiled `crates/ibex-value/src/lib.rs` (x86-64 release profile, `debug_assertions` off)
- **Public Specs Archived:** [`Model.lean`](./Model.lean), [`Properties.lean`](./Properties.lean)
- **Outcome:** **6 / 7 properties machine-proved** (including no-panic & zero-UB across `core::f64` bit ops and `as` casts); **1 property refuted** with concrete counterexample; **1 release-mode alignment gap** surfaced.

## Proved Properties (6 / 7)

1. **`value_tag_predicates_disjoint`:** For every raw `u64`, no two of the 11 `Value` tag predicates (`is_number`, `is_empty`, `is_undefined`, `is_null`, `is_bool`, `as_symbol`, `as_host_cap`, `is_string`, `is_bigint`, `is_object`, `is_cell`) both answer positively.
2. **`value_from_f64_canonical`:** `Value::from_f64(n)` returns `Value(CANONICAL_NAN_BITS)` for every NaN and `Value(n.to_bits())` otherwise; result is always `< FIRST_TAG_BITS` with `is_pointer()`, `is_symbol()`, and `is_host_cap()` all `false`.
3. **`small_value_tags_disjoint`:** Every 32-bit `SmallValue` falls in exactly one tag class, and `tag()`, `is_boxed_double()`, `is_symbol()`, `is_pointer()`, and `as_smi()` agree with that class.
4. **`try_from_f64_smi_exact`:** Returns `None` for NaNs, ±∞, `-0.0`, fractions, and out-of-range doubles; returns `Some(SmallValue(((n as u32) << 3) | STAG_SMI))` for every integer `n ∈ [SMI_MIN, SMI_MAX]` and round-trips through `unpack_inline` to `Ok(Value::from_i32(n))`.
5. **`pack_unpack_lossless`:** For every register `Value` packable without boxing (5 immediates, symbols/HostCaps `≤ MAX_SMALL_ID`, 8-byte-aligned heap pointers, SMIs), `try_pack_inline` succeeds inline and `unpack_inline` returns the exact original `Value`.
6. **`canonical_unpack_pack_lossless`:** For every canonical non-`BoxedDouble` `SmallValue` (immediates with `raw >> 3 <= 4`, and all other non-`BoxedDouble` slots), `unpack_inline` followed by `try_pack_inline` returns the exact original slot.

## Findings & Resolutions in `ibex3`

1. **Refuted non-canonical immediate round-trip (`SmallValue(47)`):**
   - `SmallValue::unpack_inline` mapped any Immediate slot with `raw >> 3 >= 4` to `Value::TRUE`, collapsing corrupt slot `SmallValue(47)` into `SmallValue(39)`.
   - **Resolution (`ac263e7`):** Added `SmallValue::is_canonical()` (`tag() != STAG_IMMEDIATE || (raw >> 3) <= 4`) and enforced it in `IBS0` snapshot validation (`snapshot.rs::validate_small_value`) and unit tests.
2. **Release-mode unaligned `HeapPtr32` packing (`repro/unaligned_pointer_pack`) & C ABI parity:**
   - `HeapPtr32(pub u32)` previously exposed its inner `u32` publicly and checked alignment only via `debug_assert!`, allowing `Value::from_object(HeapPtr32(1))` in release builds to pack into a `STAG_STRING` slot; meanwhile `crates/ibex-vm/src/dispatch_abi.h::pack_sv_noalloc` silently masked low bits (`& ~7u`).
   - **Resolution (`LLP 0005.006`):**
     - Sealed `HeapPtr32(u32)` private in `crates/ibex-value/src/lib.rs`, added release-checked `HeapPtr32::new` (`assert!((offset & 7) == 0)`) and `HeapPtr32::try_new`, exposed `unsafe fn new_unchecked` exclusively for mathematically 8-byte-aligned allocator bump paths, and enforced alignment in `Value::as_ptr` and `SmallValue::try_pack_inline`.
     - Updated C `crates/ibex-vm/src/dispatch_abi.h::pack_sv_noalloc` to explicitly reject `((uint32_t)v & 7u) != 0u` (returning `0`, with `try_pack_sv_fast` trapping on forged non-double `v >= FIRST_TAG_BITS`) instead of silently masking `& ~7u`.
     - Hardened `crates/ibex-heap/src/gc.rs` to assert 8-byte alignment in `restore_snapshot_regions` and decode forwarding pointers via `HeapPtr32::try_new` with explicit poison diagnostics.
