# Date methods accept a receiver that merely inherits from a Date instance

**Status:** Closed
**Resolution:** Read only the receiver's own Date internal slot via read_own_date_ms in crates/ibex-vm/src/date.rs and crates/ibex-vm/src/intl_bridge.rs so prototype inheritance throws TypeError.
**Systems:** VM, Date built-ins
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** LLP 1184 review
**LLP 1184 lenses:** Unsaid, inherited and explicit defaults · Boundaries
**Verification:** Ran the same receiver through the interpreter, native AOT and Node.

Construct `const x=Object.create(new Date(123))` and evaluate `x.getTime()`. Both Ibex modes returned 123. Node threw TypeError because `x` itself has no Date internal slot.

The accessor at lines 135–144 uses a property lookup that can reach a prototype's date value. Read the receiver's own Date state and check sibling methods that share the accessor. The Date constructor also has a related shortcut around lines 562–567. [Date implementation](../../crates/ibex-vm/src/date.rs)
