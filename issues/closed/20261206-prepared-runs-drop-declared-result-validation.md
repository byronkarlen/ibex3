# The Node SDK drops result validation when running prepared code

**Status:** Closed
**Resolution:** Shared turn option encoding across run, runPrepared, plan, and commitPlan in sdk/ts/ibex3_agent.mjs, sdk/ts/ibex3_agent.d.ts, and sdk/python/ibex3_agent.py so resultSchema validation applies consistently.
**Systems:** Node SDK, Agent worker
**Severity:** P1
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Compared direct and prepared runs against the built agent worker.

Calling `run("return 42;", {resultSchema:{type:"string"}})` returned `result_schema_invalid`. Preparing the identical code and passing the same result schema to `runPrepared(id,null,options)` returned success with the number 42. A caller using the documented prepared fast path can accept results its declared schema rejects.

Both declarations accept `RunOptions` at lines 235–237. The prepared SDK request at lines 554–558 forwards only the grant policy, even though the worker at lines 774–793 consumes a result schema. Share the option encoding or narrow the interface where options are unsupported. Test identical schema behavior through both calls. [Type declarations](../../sdk/ts/ibex3_agent.d.ts) · [Node SDK](../../sdk/ts/ibex3_agent.mjs) · [Worker dispatch](../../crates/ibex-agent/src/worker/dispatch.rs)
