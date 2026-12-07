# test262: class elements, computed property names, and super/new.target edge cases

**Status:** Closed
**Resolution:** All 117 ES2024 class cases pass; moved remaining 4 Annex B __lookupGetter__/__lookupSetter__ and 2 obsolete pre-ES2022 nonextensible-private cases into SKIP_POLICY.
**Systems:** ibex-compile, ibex-vm
**Author:** Charlie Cheever
**Date:** 2026-12-05

## Summary

All 117 ES2024 class element, computed property key, `super`, derived constructor return-override, and inner lexical binding cases now pass. Only **6** out-of-scope / obsolete cases remain tracked in `scripts/test262-known-issues.json`:

- **4 Annex B cases** — call legacy `Object.prototype.__lookupGetter__` / `__lookupSetter__` (omitted from strict ES2024 scope).
- **2 obsolete pre-ES2022 proposal cases** — tagged `nonextensible-applies-to-private` (ES2022+ intentionally permits private fields on non-extensible objects).

## Remaining Tracked Tests (6)

- `language/expressions/class/elements/private-getter-is-not-a-own-property.js` — Annex B `__lookupGetter__`
- `language/expressions/class/elements/private-setter-is-not-a-own-property.js` — Annex B `__lookupSetter__`
- `language/statements/class/elements/private-getter-is-not-a-own-property.js` — Annex B `__lookupGetter__`
- `language/statements/class/elements/private-setter-is-not-a-own-property.js` — Annex B `__lookupSetter__`
- `language/statements/class/elements/private-class-field-on-nonextensible-objects.js` — obsolete `nonextensible-applies-to-private` proposal
- `language/statements/class/subclass/private-class-field-on-nonextensible-return-override.js` — obsolete `nonextensible-applies-to-private` proposal

## Reproduction

```sh
node scripts/test262.mjs --test262 <path/to/test262> --include-known-issues --filter "class/elements/private"
```
