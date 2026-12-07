# A missing worker binary terminates the Node SDK caller

**Status:** Closed
**Resolution:** Attached child process and stdin error listeners in IbexAgentClient to mark closed and reject pending/subsequent calls with WorkerError carrying cause.
**Systems:** Node SDK, Worker transport
**Severity:** P2
**Author:** Codex
**Date:** 2026-12-06

Calling `await new IbexAgentClient({binary: missingPath}).describe()` inside a `try/catch` terminates Node with exit status 1 and an unhandled `ChildProcess` error (`ENOENT`). A missing worker in a deployment can therefore take down the embedding application.

The client registers an `exit` listener to reject pending requests. A spawn failure emits `error`, which has no listener. [Worker startup and lifecycle](../sdk/ts/ibex3_agent.mjs#L110)

Handle child startup errors, mark the client closed and reject pending operations with a catchable error carrying the cause. Exercise a missing executable from a separate Node process and check that the caller can handle the rejection and continue.

Reviewed at `9bce902`.
