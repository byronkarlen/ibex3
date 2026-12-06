"""Zero-dependency Python 3.10+ client for the `ibex3-agent` NDJSON v1 stdio worker.

Follows LLP 0016.005 §2.5:
- Single file, Python stdlib only (no third-party dependencies).
- Spawns `ibex3-agent` with an empty environment (`env={}`) by default so host credentials
  never leak into the sandboxed worker.
- Host-authoritative concurrent async tool dispatch, live approval callbacks, streaming logs,
  chunked artifact uploads, virtual workspace modules, and fast checkpoints/rollbacks.
"""

from __future__ import annotations

import base64
import collections
import concurrent.futures
import json
import subprocess
import threading
from dataclasses import dataclass, field
from typing import Any, Callable

CHUNK_RAW_BYTES = 512 * 1024


@dataclass
class ToolSpec:
    name: str
    description: str
    input_schema: dict[str, Any]
    handler: Callable[[dict[str, Any]], Any]
    effect: str = "read"
    output_schema: dict[str, Any] | None = None
    taints_hex: str | None = None
    forbids_taint_hex: str | None = None
    max_calls_per_task: int | None = None

    def to_wire(self) -> dict[str, Any]:
        out: dict[str, Any] = {
            "name": self.name,
            "description": self.description,
            "effect": self.effect,
            "inputSchema": self.input_schema,
        }
        if self.output_schema is not None:
            out["outputSchema"] = self.output_schema
        if self.taints_hex is not None:
            out["taintsHex"] = self.taints_hex
        if self.forbids_taint_hex is not None:
            out["forbidsTaintHex"] = self.forbids_taint_hex
        if self.max_calls_per_task is not None:
            out["maxCallsPerTask"] = self.max_calls_per_task
        return out


@dataclass
class ApprovalReply:
    decision: str  # "approve" | "approveWithArgs" | "deny"
    override_args: dict[str, Any] | None = None
    reason: str | None = None


@dataclass
class ArtifactResult:
    """Return an uploaded artifact handle (`artifact_put()["artifactId"]`) as an opaque `ArtifactRef`."""

    artifact_id: int


class WorkerError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


class IbexAgentClient:
    """Synchronous/concurrent host client for one `ibex3-agent` subprocess."""

    def __init__(
        self,
        binary: str = "ibex3-agent",
        *,
        max_heap_mb: int = 32,
        fuel_budget: int = 2_000_000,
        timeout_ms: int = 5_000,
        sandbox_os: str | None = None,
        web_core: str | None = None,
        deterministic_crypto_rng: bool = False,
        extra_args: list[str] | None = None,
        max_workers: int = 8,
    ) -> None:
        cmd = [
            binary,
            "--max-heap-mb",
            str(max_heap_mb),
            "--fuel-budget",
            str(fuel_budget),
            "--timeout-ms",
            str(timeout_ms),
        ]
        if sandbox_os:
            cmd.append(f"--sandbox-os={sandbox_os}")
        if web_core:
            cmd.append(f"--web-core={web_core}")
        if deterministic_crypto_rng:
            cmd.append("--deterministic-crypto-rng")
        if extra_args:
            cmd.extend(extra_args)

        # Empty env ({}): never inherit AWS/OpenAI/SSH/etc. host credentials!
        self._proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            bufsize=1,
            env={},
        )
        self._write_lock = threading.Lock()
        self._state_lock = threading.Lock()
        self._req_seq = 0
        self._tools: dict[str, ToolSpec] = {}
        self._tool_call_counts: dict[str, int] = {}
        self._executor = concurrent.futures.ThreadPoolExecutor(max_workers=max_workers)
        self._stderr_lines: collections.deque[str] = collections.deque(maxlen=256)
        self._stderr_thread = threading.Thread(
            target=self._drain_stderr, name="ibex-agent-stderr", daemon=True
        )
        self._stderr_thread.start()

    def _drain_stderr(self) -> None:
        if not self._proc.stderr:
            return
        try:
            for line in self._proc.stderr:
                self._stderr_lines.append(line.rstrip("\n"))
        except OSError:
            pass

    def _stderr_summary(self) -> str:
        return "\n".join(self._stderr_lines).strip()

    def __enter__(self) -> "IbexAgentClient":
        return self

    def __exit__(self, *_exc: Any) -> None:
        self.close()

    def close(self) -> None:
        self._executor.shutdown(wait=False, cancel_futures=True)
        if self._proc.stdin and not self._proc.stdin.closed:
            try:
                self._proc.stdin.close()
            except OSError:
                pass
        try:
            self._proc.wait(timeout=2.0)
        except subprocess.TimeoutExpired:
            self._proc.kill()
            self._proc.wait()

    def _next_id(self, prefix: str) -> str:
        self._req_seq += 1
        return f"{prefix}-{self._req_seq}"

    def _send(self, frame: dict[str, Any]) -> None:
        assert self._proc.stdin is not None
        line = json.dumps(frame, separators=(",", ":")) + "\n"
        with self._write_lock:
            self._proc.stdin.write(line)
            self._proc.stdin.flush()

    def _recv(self) -> dict[str, Any]:
        assert self._proc.stdout is not None
        line = self._proc.stdout.readline()
        if not line:
            raise WorkerError("eof", f"worker exited unexpectedly: {self._stderr_summary()}")
        try:
            return json.loads(line)
        except json.JSONDecodeError as exc:
            raise WorkerError("invalid_json", f"malformed worker frame: {exc}") from exc

    def _request(self, frame: dict[str, Any], expected_type: str) -> dict[str, Any]:
        req_id = frame.get("id")
        self._send(frame)
        while True:
            resp = self._recv()
            rty = resp.get("type")
            # Ignore unsolicited async/control notifications while waiting for a command reply.
            if rty in ("controlAck", "log", "cancelTool"):
                continue
            if req_id is not None and "id" in resp and resp.get("id") != req_id:
                continue
            if rty == "error":
                raise WorkerError(resp.get("code", "error"), resp.get("message", "unknown error"))
            if rty != expected_type:
                raise WorkerError("protocol_error", f"expected {expected_type}, got {rty}")
            return resp

    def describe(self) -> dict[str, Any]:
        return self._request({"type": "describe", "id": self._next_id("desc")}, "describeResult")

    def init_tools(
        self,
        tools: list[ToolSpec],
        *,
        approval_policy: dict[str, Any] | None = None,
    ) -> dict[str, Any]:
        staged = {t.name: t for t in tools}
        frame: dict[str, Any] = {
            "type": "initTools",
            "id": self._next_id("tools"),
            "tools": [t.to_wire() for t in tools],
        }
        if approval_policy is not None:
            frame["approvalPolicy"] = approval_policy
        res = self._request(frame, "initToolsResult")
        # Install atomically ONLY after worker accepts initTools!
        with self._state_lock:
            self._tools = staged
        return res

    def put_module(self, path: str, source: str) -> dict[str, Any]:
        return self._request(
            {"type": "putModule", "id": self._next_id("mod"), "path": path, "source": source},
            "putModuleResult",
        )

    def remove_module(self, path: str) -> dict[str, Any]:
        return self._request(
            {"type": "removeModule", "id": self._next_id("rm"), "path": path},
            "removeModuleResult",
        )

    def artifact_put(
        self,
        data: bytes,
        *,
        media_type: str = "application/octet-stream",
        label: str | None = None,
        taint_mask_hex: str = "0x0",
        guest_readable: bool = True,
    ) -> dict[str, Any]:
        if len(data) <= CHUNK_RAW_BYTES:
            frame: dict[str, Any] = {
                "type": "artifactPut",
                "id": self._next_id("art"),
                "mediaType": media_type,
                "taintMaskHex": taint_mask_hex,
                "guestReadable": guest_readable,
                "bytesBase64": base64.b64encode(data).decode("ascii"),
            }
            if label is not None:
                frame["label"] = label
            return self._request(frame, "artifactPutResult")

        begin_frame: dict[str, Any] = {
            "type": "artifactPutBegin",
            "id": self._next_id("artb"),
            "mediaType": media_type,
            "taintMaskHex": taint_mask_hex,
            "guestReadable": guest_readable,
        }
        if label is not None:
            begin_frame["label"] = label
        begin = self._request(begin_frame, "artifactPutBeginResult")
        uid = begin["uploadId"]
        for off in range(0, len(data), CHUNK_RAW_BYTES):
            chunk = data[off : off + CHUNK_RAW_BYTES]
            self._request(
                {
                    "type": "artifactPutChunk",
                    "id": self._next_id("artc"),
                    "uploadId": uid,
                    "bytesBase64": base64.b64encode(chunk).decode("ascii"),
                },
                "artifactPutChunkResult",
            )
        return self._request(
            {"type": "artifactPutFinish", "id": self._next_id("artf"), "uploadId": uid},
            "artifactPutFinishResult",
        )

    def prepare(self, code: str, filename: str = "turn.ts") -> dict[str, Any]:
        return self._request(
            {"type": "prepare", "id": self._next_id("prep"), "code": code, "filename": filename},
            "prepareResult",
        )

    def run_prepared(
        self,
        prepared_id: str,
        input_val: Any = None,
        *,
        grant_policy: dict[str, Any] | list[str] | str | None = None,
        on_log: Callable[[str, str], None] | None = None,
        on_approval: Callable[[dict[str, Any]], ApprovalReply] | None = None,
    ) -> dict[str, Any]:
        run_id = self._next_id("rprep")
        frame: dict[str, Any] = {
            "type": "runPrepared",
            "id": run_id,
            "preparedId": prepared_id,
            "input": input_val,
        }
        if grant_policy is not None:
            frame["grantPolicy"] = grant_policy
        return self._drive_turn(
            run_id,
            frame,
            grant_policy=grant_policy,
            on_log=on_log,
            on_approval=on_approval,
        )

    def run(
        self,
        code: str,
        *,
        filename: str = "turn.ts",
        input_val: Any = None,
        fuel_budget: int | None = None,
        timeout_ms: int | None = None,
        record: bool = False,
        trace: bool | None = None,
        stream_logs: bool = False,
        max_render_bytes: int | None = None,
        grant_policy: dict[str, Any] | list[str] | str | None = None,
        on_log: Callable[[str, str], None] | None = None,
        on_approval: Callable[[dict[str, Any]], ApprovalReply] | None = None,
    ) -> dict[str, Any]:
        run_id = self._next_id("run")
        frame: dict[str, Any] = {
            "type": "run",
            "id": run_id,
            "code": code,
            "filename": filename,
            "record": record,
            "streamLogs": stream_logs,
        }
        if input_val is not None:
            frame["input"] = input_val
        if fuel_budget is not None:
            frame["fuelBudget"] = fuel_budget
        if timeout_ms is not None:
            frame["timeoutMs"] = timeout_ms
        if trace is not None:
            frame["trace"] = trace
        if max_render_bytes is not None:
            frame["maxRenderBytes"] = max_render_bytes
        if grant_policy is not None:
            frame["grantPolicy"] = grant_policy
        return self._drive_turn(
            run_id,
            frame,
            grant_policy=grant_policy,
            on_log=on_log,
            on_approval=on_approval,
        )

    def _extract_allowlist(self, grant_policy: Any) -> set[str] | None:
        if isinstance(grant_policy, list):
            return {str(x) for x in grant_policy}
        if isinstance(grant_policy, dict):
            if "only" in grant_policy and isinstance(grant_policy["only"], list):
                return {str(x) for x in grant_policy["only"]}
            if grant_policy.get("mode") == "only" and isinstance(grant_policy.get("tools"), list):
                return {str(x) for x in grant_policy["tools"]}
        return None

    def _drive_turn(
        self,
        run_id: str,
        frame: dict[str, Any],
        *,
        grant_policy: Any = None,
        on_log: Callable[[str, str], None] | None = None,
        on_approval: Callable[[dict[str, Any]], ApprovalReply] | None = None,
    ) -> dict[str, Any]:
        allowlist = self._extract_allowlist(grant_policy)
        turn_done = threading.Event()
        cancelled_calls: set[int] = set()
        seen_calls: set[int] = set()
        futures: dict[int, concurrent.futures.Future[None]] = {}
        self._send(frame)

        def send_if_active(call_id: int, payload: dict[str, Any]) -> None:
            with self._state_lock:
                if turn_done.is_set() or call_id in cancelled_calls:
                    return
            try:
                self._send(payload)
            except OSError:
                pass

        def dispatch_tool(call_frame: dict[str, Any]) -> None:
            call_id = call_frame["callId"]
            run_gen = call_frame.get("runGeneration", 0)
            tool_name = call_frame["tool"]
            with self._state_lock:
                if turn_done.is_set() or call_id in cancelled_calls:
                    return
                if call_id in seen_calls:
                    return
                seen_calls.add(call_id)
                spec = self._tools.get(tool_name)
                if spec is None:
                    denied_msg = f"unknown host tool '{tool_name}'"
                elif allowlist is not None and tool_name not in allowlist:
                    denied_msg = f"host grant denied tool '{tool_name}'"
                elif (
                    spec.max_calls_per_task is not None
                    and self._tool_call_counts.get(tool_name, 0) >= spec.max_calls_per_task
                ):
                    denied_msg = f"host quota exceeded for tool '{tool_name}'"
                else:
                    self._tool_call_counts[tool_name] = (
                        self._tool_call_counts.get(tool_name, 0) + 1
                    )
                    denied_msg = None
            if denied_msg is not None:
                send_if_active(
                    call_id,
                    {
                        "type": "toolResult",
                        "callId": call_id,
                        "runGeneration": run_gen,
                        "ok": False,
                        "denied": True,
                        "error": denied_msg,
                    },
                )
                return
            assert spec is not None
            try:
                val = spec.handler(call_frame.get("args", {}))
                if isinstance(val, ArtifactResult):
                    send_if_active(
                        call_id,
                        {
                            "type": "toolResult",
                            "callId": call_id,
                            "runGeneration": run_gen,
                            "ok": True,
                            "artifactId": int(val.artifact_id),
                        },
                    )
                elif isinstance(val, (bytes, bytearray)):
                    send_if_active(
                        call_id,
                        {
                            "type": "toolResult",
                            "callId": call_id,
                            "runGeneration": run_gen,
                            "ok": True,
                            "bytesBase64": base64.b64encode(bytes(val)).decode("ascii"),
                        },
                    )
                else:
                    send_if_active(
                        call_id,
                        {
                            "type": "toolResult",
                            "callId": call_id,
                            "runGeneration": run_gen,
                            "ok": True,
                            "result": val,
                        },
                    )
            except Exception as exc:  # noqa: BLE001
                send_if_active(
                    call_id,
                    {
                        "type": "toolResult",
                        "callId": call_id,
                        "runGeneration": run_gen,
                        "ok": False,
                        "error": str(exc),
                    },
                )

        try:
            while True:
                msg = self._recv()
                ty = msg.get("type")
                if ty == "controlAck":
                    continue
                if ty == "runResult":
                    if msg.get("runId") is None or msg.get("runId") == run_id:
                        return msg
                    continue
                if ty == "error":
                    raise WorkerError(
                        msg.get("code", "error"), msg.get("message", "unknown error")
                    )
                if ty == "log":
                    if on_log is not None:
                        on_log(msg.get("level", "log"), msg.get("message", ""))
                elif ty == "toolCall":
                    if msg.get("runId") not in (None, run_id):
                        continue
                    cid = msg["callId"]
                    futures[cid] = self._executor.submit(dispatch_tool, msg)
                elif ty == "approvalRequired":
                    aid = msg["approvalId"]
                    if on_approval is None:
                        self._send(
                            {
                                "type": "approvalDecision",
                                "approvalId": aid,
                                "decision": "deny",
                                "reason": "no approval callback registered",
                            }
                        )
                    else:
                        reply = on_approval(msg)
                        out: dict[str, Any] = {
                            "type": "approvalDecision",
                            "approvalId": aid,
                            "decision": reply.decision,
                        }
                        if reply.override_args is not None:
                            out["overrideArgs"] = reply.override_args
                        if reply.reason is not None:
                            out["reason"] = reply.reason
                        self._send(out)
                elif ty == "cancelTool":
                    cid = msg.get("callId")
                    if cid is not None:
                        with self._state_lock:
                            cancelled_calls.add(cid)
                        fut = futures.get(cid)
                        if fut is not None:
                            fut.cancel()
        finally:
            with self._state_lock:
                turn_done.set()
            for fut in futures.values():
                fut.cancel()

    def plan(self, code: str, filename: str = "plan.ts") -> dict[str, Any]:
        return self._request(
            {"type": "plan", "id": self._next_id("plan"), "code": code, "filename": filename},
            "runResult",
        )

    def checkpoint(self) -> str:
        res = self._request({"type": "checkpoint", "id": self._next_id("cp")}, "checkpointResult")
        return res["checkpointId"]

    def rollback(self, checkpoint_id: str) -> None:
        self._request(
            {"type": "rollback", "id": self._next_id("rb"), "checkpointId": checkpoint_id},
            "rollbackResult",
        )

    def drop_checkpoint(self, checkpoint_id: str) -> bool:
        res = self._request(
            {"type": "dropCheckpoint", "id": self._next_id("dcp"), "checkpointId": checkpoint_id},
            "dropCheckpointResult",
        )
        return bool(res.get("dropped"))

    def reset(self) -> None:
        self._request({"type": "reset", "id": self._next_id("rst")}, "resetResult")

    def cancel(self) -> None:
        self._send({"type": "cancel", "id": self._next_id("can")})
