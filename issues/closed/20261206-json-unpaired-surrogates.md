# JSON.parse changes unpaired UTF-16 surrogate escapes to U+FFFD

**Status:** Closed
**Resolution:** Preserved unpaired UTF-16 surrogates across JSON.parse (WTF-8 / \uXXXX / reviver keys) and JSON.stringify (fast, dict, Proxy, replacer, allowlist, pretty).
**Systems:** VM, JSON, Strings
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

Parsing a JSON string containing the escape `\ud800` yields code unit `65533` in ibex3. Node preserves `55296`. A JSON object whose two keys contain the escapes `\ud800` and `\udc00` also loses a field in ibex3.

`parse_escaped_string` returns a Rust `String` and replaces any unpaired surrogate that fails `char::from_u32`. Both the escaped-value and escaped-key paths use it. [JSON escape decoding](../crates/ibex-vm/src/json.rs#L737)

Preserve UTF-16 code units through value allocation and property interning. Cover lone high and low surrogates, an actual U+FFFD, and a valid pair, including a stringify/parse round trip.

Reviewed at `9bce902`.
