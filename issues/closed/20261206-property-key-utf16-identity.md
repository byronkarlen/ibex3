# Distinct UTF-16 property keys overwrite one another

**Status:** Closed
**Resolution:** Added lossless UTF-16 AtomTable side-tables, IBS0 tag 4 snapshot roundtrip, compiler WTF-8 literal keys, and OwnPropKey enumeration.
**Systems:** VM, Objects, Strings
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06

The failure occurs on ordinary property assignment without JSON. The program prints `2 2 1` in ibex3. Node prints `1 2 2`.

```js
const hi = String.fromCharCode(0xd800);
const lo = String.fromCharCode(0xdc00);
const obj = {};
obj[hi] = 1;
obj[lo] = 2;
console.log(obj[hi], obj[lo], Object.keys(obj).length);
```

`to_property_key_atom` converts a two-byte string with `heap_string_to_rust`, which uses lossy UTF-16 decoding. Both keys therefore intern as U+FFFD. [Property-key conversion](../crates/ibex-vm/src/es2024_wave2.rs#L16) · [Heap string conversion](../crates/ibex-vm/src/string.rs#L298)

Use a lossless representation for atom identity and for conversion back into JS strings. Check reads, writes, own-key enumeration, and deletion with both surrogate keys and a literal U+FFFD.

Reviewed at `9bce902`.
