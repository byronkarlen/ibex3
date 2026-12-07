# The Node and Python SDKs fail to find an installed worker on the caller's PATH

**Status:** Closed
**Resolution:** Resolved bare worker binary names against caller PATH before spawning with a clean child environment in sdk/python/ibex3_agent.py and sdk/ts/ibex3_agent.mjs.
**Systems:** Agent SDKs, Worker process startup
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06
**Reviewed revision:** `ddb558615`
**Pass:** General review
**Verification:** Ran both SDKs with the built worker on PATH and compared with the same executable supplied by absolute path.

Put the directory containing `ibex3-agent` at the front of the parent's PATH. Python's `shutil.which` found the executable. The default Python client raised FileNotFoundError and the default Node client's check failed with ENOENT. Passing the resolved absolute path worked.

Both SDKs choose a bare default executable name and clear the child environment before the system resolves it. Resolve the executable using the caller's search path, then launch with the intended clean environment. Test a worker installed outside the system default directories as well as a genuinely missing worker. [Python SDK, lines 195–235](../../sdk/python/ibex3_agent.py) · [Node SDK, lines 96–114](../../sdk/ts/ibex3_agent.mjs)
