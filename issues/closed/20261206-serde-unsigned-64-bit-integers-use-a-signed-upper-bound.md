# The Rust serde bridge cannot round-trip the exactly representable u64 value 2^63

**Status:** Closed
**Resolution:** Fixed u64 deserialization upper bound to 2^64 exclusive and rejected inexact u64/i64 JS number serialization in crates/ibex-seam/src/serde_bridge.rs and serde_fast.rs.
**Systems:** Rust data seam, Serde, Number conversion
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Numeric narrowing, Unicode slicing and escaping · Asymmetric pairs
**Verification:** Linked a Rust executable to the reviewed crates and called the public to_js and from_js APIs.

Serialize `1u64 << 63` to a VM value, then deserialize it as `u64`. Serialization succeeds, but deserialization returns an error expecting a u64. The control value `1u64 << 62` succeeds, and both powers of two are exactly representable as JavaScript Numbers. Separately, `9007199254740993u64` was silently round-tripped as `9007199254740992u64`.

The unsigned deserializer uses 2^63 as its exclusive upper bound. The serializer casts to f64 without checking whether the integer can be represented exactly. Correct the unsigned range and give callers a lossless representation or a clear refusal for integers that cannot survive conversion. [Rust serde bridge, lines 137–138 and 1084–1097](../../crates/ibex-seam/src/serde_bridge.rs)
