# RegExp.test ignores an exec method installed while converting its input to text

**Status:** Closed
**Resolution:** Coerced RegExp.prototype.test input with ToString before inspecting receiver state/exec in crates/ibex-vm/src/regexp_js.rs and gated C/iter_ops fast paths on clean RegExp.prototype epochs.
**Systems:** VM, RegExp, Observable coercion
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Check, then act · Mutation after handoff
**Verification:** Ran the same ordinary input object under Node, bytecode and native AOT.

Call `re.test(input)` with `re=/cat/` and an input whose `toString()` installs an own `re.exec` that increments a counter and returns null, then returns `"cat"`. Node returned false and called the new method once. Ibex returned true and never called it.

The implementation chooses its built-in path at lines 577–579, then converts the input at lines 596–603. That conversion can change which method should be called. Resolve or revalidate the method after coercion. [RegExp test](../../crates/ibex-vm/src/regexp_js.rs)
