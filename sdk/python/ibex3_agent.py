"""Zero-dependency Python 3.10+ client for the `ibex3-agent` NDJSON v1 stdio worker.

Follows LLP 0016.005 §2.5, LLP 0017.000 §2.6, LLP 0017.001 §2.4, and LLP 0017.002 §2.3–2.4:
- Single file, Python stdlib only (no third-party dependencies).
- Spawns `ibex3-agent` with an empty environment (`env={}`) and `--abort-on-stdin-eof` by default
  so host credentials never leak and orphaned compute-bound workers exit immediately on parent death.
- Host-authoritative concurrent async tool dispatch, idle + mid-turn chunked `artifact_get`,
  chunked binary `IBXC` v2 `export_checkpoint`/`import_checkpoint`, live-read guarded `plan` +
  `commit_plan`, 0-fuel `check`, `EffectLedgerRecorder` + `run(..., resume=...)`, and bounded
  `selectors`-based `read_timeout_s`.
"""

from __future__ import annotations

import base64
import collections
import concurrent.futures
import errno
import hashlib
import inspect
import json
import os
import queue
import shutil
import subprocess
import threading
from dataclasses import dataclass
from typing import Any, Callable

CHUNK_RAW_BYTES = 512 * 1024
MAX_HOST_DOWNLOAD_BYTES = 128 * 1024 * 1024


@dataclass
class ToolSpec:
    name: str
    description: str
    input_schema: dict[str, Any]
    handler: Callable[..., Any]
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


class EffectLedgerRecorder:
    """Lightweight host-side recorder collecting `toolCall`/`toolResult` receipts into an
    `effectLedger` dict suitable for `client.run(..., resume={"fromCheckpoint": ..., "ledger": ...})`.
    """

    def __init__(self, session_id: str = "", base_state_digest: str = "") -> None:
        self.session_id = session_id
        self.base_state_digest = base_state_digest
        self.turn_epoch = 0
        self._lock = threading.Lock()
        self._entries: dict[int, dict[str, Any]] = {}
        self._by_call_id: dict[int, dict[str, Any]] = {}

    def record_intent(self, call_frame: dict[str, Any]) -> None:
        with self._lock:
            self.turn_epoch = max(self.turn_epoch, int(call_frame.get("turnEpoch", 0)))
            seq = int(call_frame.get("callSeq", len(self._entries) + 1))
            entry: dict[str, Any] = {
                "callSeq": seq,
                "idempotencyKey": call_frame.get("idempotencyKey", ""),
                "tool": call_frame["tool"],
                "effectClass": call_frame.get("effectClass", "effect"),
                "requestedArgsSha256": call_frame.get("requestedArgsSha256", ""),
                "effectiveArgsSha256": call_frame.get(
                    "effectiveArgsSha256", call_frame.get("requestedArgsSha256", "")
                ),
                "isAsync": True,
                "status": "pending",
            }
            self._entries[seq] = entry
            if "callId" in call_frame:
                self._by_call_id[int(call_frame["callId"])] = entry

    def record_committed(
        self,
        call_seq: int,
        result: Any,
        *,
        taint_mask_hex: str = "0x0",
        call_id: int | None = None,
        tagged_payload: dict[str, Any] | None = None,
    ) -> None:
        with self._lock:
            entry = (
                self._by_call_id.get(int(call_id))
                if call_id is not None
                else self._entries.get(call_seq)
            )
            if entry is not None:
                entry["status"] = "committed"
                entry["taintMaskHex"] = taint_mask_hex
                if tagged_payload is not None:
                    entry["payload"] = tagged_payload
                else:
                    entry["result"] = result

    def record_failed(
        self,
        call_seq: int,
        error: str,
        *,
        cap_denied_reason: str | None = None,
        call_id: int | None = None,
    ) -> None:
        with self._lock:
            entry = (
                self._by_call_id.get(int(call_id))
                if call_id is not None
                else self._entries.get(call_seq)
            )
            if entry is not None:
                entry["status"] = "failed"
                entry["error"] = error
                if cap_denied_reason is not None:
                    entry["capDeniedReason"] = cap_denied_reason

    def to_ledger(
        self, *, session_id: str | None = None, base_state_digest: str | None = None
    ) -> dict[str, Any]:
        with self._lock:
            entries = [dict(self._entries[k]) for k in sorted(self._entries)]
            return {
                "sessionId": session_id if session_id is not None else self.session_id,
                "turnEpoch": self.turn_epoch,
                "baseStateDigest": (
                    base_state_digest if base_state_digest is not None else self.base_state_digest
                ),
                "entries": entries,
            }


class WorkerError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def _handler_accepts_two_args(fn: Callable[..., Any]) -> bool:
    try:
        sig = inspect.signature(fn)
    except (TypeError, ValueError):
        return False
    pos = 0
    for p in sig.parameters.values():
        if p.kind == inspect.Parameter.VAR_POSITIONAL:
            return True
        if p.kind in (
            inspect.Parameter.POSITIONAL_ONLY,
            inspect.Parameter.POSITIONAL_OR_KEYWORD,
        ):
            pos += 1
    return pos >= 2


def _resolve_binary(binary: str | os.PathLike[str]) -> str:
    """Resolve a bare worker executable name against the caller's PATH before spawning with `env={}`."""
    binary_str = os.fspath(binary)
    if not binary_str:
        raise FileNotFoundError(errno.ENOENT, os.strerror(errno.ENOENT), binary_str)
    if not os.path.dirname(binary_str):
        resolved = shutil.which(binary_str)
        if resolved is None:
            raise FileNotFoundError(errno.ENOENT, os.strerror(errno.ENOENT), binary_str)
        return os.path.abspath(resolved)
    return binary_str


class IbexAgentClient:
    """Synchronous/concurrent host client for one `ibex3-agent` subprocess."""

    def __init__(
        self,
        binary: str | os.PathLike[str] = "ibex3-agent",
        *,
        max_heap_mb: int = 32,
        fuel_budget: int = 2_000_000,
        timeout_ms: int = 5_000,
        sandbox_os: str | None = None,
        web_core: str | None = None,
        deterministic_crypto_rng: bool = False,
        abort_on_stdin_eof: bool = True,
        read_timeout_s: float | None = None,
        extra_args: list[str] | None = None,
        max_workers: int = 8,
    ) -> None:
        resolved_binary = _resolve_binary(binary)
        cmd = [
            resolved_binary,
            "--max-heap-mb",
            str(max_heap_mb),
            "--fuel-budget",
            str(fuel_budget),
            "--timeout-ms",
            str(timeout_ms),
        ]
        if abort_on_stdin_eof:
            cmd.append("--abort-on-stdin-eof")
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
            bufsize=0,
            env={},
        )
        self._read_timeout_s = read_timeout_s
        self._write_lock = threading.Lock()
        self._state_lock = threading.Lock()
        self._turn_lock = threading.Lock()
        self._req_seq = 0
        self._tools: dict[str, ToolSpec] = {}
        self._tool_call_counts: dict[str, int] = {}
        self._pending_by_id: dict[str, tuple[threading.Event, list[Any]]] = {}
        self._turn_queue: queue.Queue[Any] = queue.Queue()
        self._reader_error: WorkerError | None = None
        self._executor = concurrent.futures.ThreadPoolExecutor(max_workers=max_workers)
        self._stderr_lines: collections.deque[str] = collections.deque(maxlen=256)
        self._stderr_thread = threading.Thread(
            target=self._drain_stderr, name="ibex-agent-stderr", daemon=True
        )
        self._stderr_thread.start()
        self._stdout_thread = threading.Thread(
            target=self._stdout_reader_loop, name="ibex-agent-stdout", daemon=True
        )
        self._stdout_thread.start()

    def _stdout_reader_loop(self) -> None:
        """Single dedicated stdout NDJSON reader dispatching ALL ID-tagged responses to
        `_pending_by_id` (both idle and mid-turn, including from `on_approval`/`on_log`/tools!)
        and turn events to `_turn_queue` — eliminating deadlocks and frame-stealing races."""
        assert self._proc.stdout is not None
        buf = bytearray()
        try:
            while True:
                chunk = self._proc.stdout.read(65536)
                if not chunk:
                    if buf:
                        self._dispatch_inbound_line(bytes(buf))
                        buf.clear()
                    break
                buf.extend(chunk)
                while True:
                    nl = buf.find(b"\n")
                    if nl == -1:
                        break
                    raw = bytes(buf[:nl])
                    del buf[: nl + 1]
                    if raw.strip():
                        self._dispatch_inbound_line(raw)
        except Exception as exc:  # noqa: BLE001
            self._fail_reader(WorkerError("eof", f"stdout reader failed: {exc}"))
            return
        self._fail_reader(WorkerError("eof", f"worker exited unexpectedly: {self._stderr_summary()}"))

    def _dispatch_inbound_line(self, raw: bytes) -> None:
        try:
            msg = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            self._fail_reader(WorkerError("invalid_json", f"malformed worker frame: {exc}"))
            return
        resp_id = msg.get("id")
        if resp_id is not None:
            with self._state_lock:
                waiter = self._pending_by_id.pop(str(resp_id), None)
            if waiter is not None:
                ev, box = waiter
                box.append(msg)
                ev.set()
                return
        self._turn_queue.put(msg)

    def _fail_reader(self, err: WorkerError) -> None:
        with self._state_lock:
            if self._reader_error is None:
                self._reader_error = err
            pending = list(self._pending_by_id.values())
            self._pending_by_id.clear()
        for ev, box in pending:
            box.append(err)
            ev.set()
        self._turn_queue.put(err)

    def _drain_stderr(self) -> None:
        if not self._proc.stderr:
            return
        try:
            for raw in self._proc.stderr:
                self._stderr_lines.append(raw.decode("utf-8", errors="replace").rstrip("\n"))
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
        with self._state_lock:
            self._req_seq += 1
            return f"{prefix}-{self._req_seq}"

    def _send(self, frame: dict[str, Any]) -> None:
        assert self._proc.stdin is not None
        line = (json.dumps(frame, separators=(",", ":")) + "\n").encode("utf-8")
        mv = memoryview(line)
        with self._write_lock:
            total = 0
            while total < len(mv):
                written = self._proc.stdin.write(mv[total:])
                if written is None or written <= 0:
                    raise OSError("short/zero write to worker stdin")
                total += written
            self._proc.stdin.flush()

    def _recv_turn_event(self) -> dict[str, Any]:
        try:
            item = self._turn_queue.get(timeout=self._read_timeout_s)
        except queue.Empty:
            raise WorkerError(
                "read_timeout", f"worker did not respond within {self._read_timeout_s}s"
            ) from None
        if isinstance(item, WorkerError):
            raise item
        return item

    def _request(self, frame: dict[str, Any], expected_type: str) -> dict[str, Any]:
        req_id = frame.get("id")
        if req_id is None:
            req_id = self._next_id("req")
            frame["id"] = req_id
        req_key = str(req_id)
        ev = threading.Event()
        box: list[Any] = []
        with self._state_lock:
            if self._reader_error is not None:
                raise self._reader_error
            self._pending_by_id[req_key] = (ev, box)
        try:
            self._send(frame)
        except Exception:
            with self._state_lock:
                self._pending_by_id.pop(req_key, None)
            raise
        if not ev.wait(timeout=self._read_timeout_s):
            with self._state_lock:
                self._pending_by_id.pop(req_key, None)
            raise WorkerError(
                "read_timeout",
                f"timed out waiting for {expected_type} after {self._read_timeout_s}s",
            )
        resp = box[0]
        if isinstance(resp, WorkerError):
            raise resp
        rty = resp.get("type")
        if rty == "error":
            raise WorkerError(resp.get("code", "error"), resp.get("message", "unknown error"))
        if rty != expected_type:
            raise WorkerError("protocol_error", f"expected {expected_type}, got {rty}")
        return resp

    def describe(
        self,
        *,
        dts_prefix: str | None = None,
        dts_max_bytes: int | None = None,
        dts_compact: bool = False,
        dts_tools: list[str] | None = None,
    ) -> dict[str, Any]:
        frame: dict[str, Any] = {"type": "describe", "id": self._next_id("desc")}
        if dts_prefix is not None:
            frame["dtsPrefix"] = dts_prefix
        if dts_max_bytes is not None:
            frame["dtsMaxBytes"] = dts_max_bytes
        if dts_compact:
            frame["dtsCompact"] = True
        if dts_tools is not None:
            frame["dtsTools"] = dts_tools
        return self._request(frame, "describeResult")

    def check(self, code: str, filename: str = "turn.ts") -> dict[str, Any]:
        return self._request(
            {"type": "check", "id": self._next_id("chk"), "code": code, "filename": filename},
            "checkResult",
        )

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

    def artifact_get(
        self,
        artifact_id: int,
        *,
        chunk_bytes: int = CHUNK_RAW_BYTES,
        max_total_bytes: int = MAX_HOST_DOWNLOAD_BYTES,
    ) -> dict[str, Any]:
        """Download full bytes and metadata for `artifact_id` (safe idle, mid-turn, and in callbacks!)."""
        if not isinstance(chunk_bytes, int) or chunk_bytes < 1:
            raise ValueError("chunk_bytes must be a positive integer")
        buf = bytearray()
        offset = 0
        expected_total: int | None = None
        expected_sha: str | None = None
        meta: dict[str, Any] = {}
        while True:
            resp = self._request(
                {
                    "type": "artifactGet",
                    "id": self._next_id("aget"),
                    "artifactId": int(artifact_id),
                    "offset": offset,
                    "maxBytes": chunk_bytes,
                },
                "artifactGetResult",
            )
            resp_off = int(resp.get("offset", offset))
            if resp_off != offset:
                raise WorkerError(
                    "protocol_error", f"artifactGet offset mismatch: expected {offset}, got {resp_off}"
                )
            tot = int(resp.get("totalBytes", 0))
            if tot > max_total_bytes:
                raise WorkerError(
                    "download_too_large",
                    f"artifact totalBytes ({tot}) exceeds host max_total_bytes ({max_total_bytes})",
                )
            if expected_total is None:
                expected_total = tot
                expected_sha = str(resp.get("sha256", ""))
            elif tot != expected_total:
                raise WorkerError("protocol_error", "artifactGet totalBytes changed mid-stream")
            chunk = base64.b64decode(resp.get("bytesBase64", ""))
            if len(buf) + len(chunk) > max_total_bytes:
                raise WorkerError("download_too_large", "artifact download exceeded host byte cap")
            buf.extend(chunk)
            meta = resp
            eof = bool(resp.get("eof", True))
            if eof:
                break
            if len(chunk) == 0:
                raise WorkerError("protocol_error", "artifactGet made zero progress before eof")
            offset += len(chunk)
        raw = bytes(buf)
        if expected_total is not None and len(raw) != expected_total:
            raise WorkerError(
                "protocol_error",
                f"artifactGet length mismatch: expected {expected_total}, got {len(raw)}",
            )
        if expected_sha:
            actual_sha = hashlib.sha256(raw).hexdigest()
            if actual_sha != expected_sha.lower():
                raise WorkerError(
                    "integrity_error",
                    f"artifactGet sha256 mismatch: expected {expected_sha}, got {actual_sha}",
                )
        return {
            "artifactId": int(artifact_id),
            "bytes": raw,
            "totalBytes": len(raw),
            "sha256": meta.get("sha256", ""),
            "mediaType": meta.get("mediaType", "application/octet-stream"),
            "label": meta.get("label"),
            "taintMaskHex": meta.get("taintMaskHex", "0x0"),
            "guestReadable": bool(meta.get("guestReadable", True)),
        }

    def export_checkpoint(
        self,
        checkpoint_id: str,
        *,
        chunk_bytes: int = CHUNK_RAW_BYTES,
        max_total_bytes: int = MAX_HOST_DOWNLOAD_BYTES,
    ) -> dict[str, Any]:
        """Export a binary `IBXC` v2 checkpoint envelope (automatically streaming chunks if >2 MiB)."""
        if not isinstance(chunk_bytes, int) or chunk_bytes < 1:
            raise ValueError("chunk_bytes must be a positive integer")
        res = self._request(
            {
                "type": "exportCheckpoint",
                "id": self._next_id("exp"),
                "checkpointId": checkpoint_id,
            },
            "exportCheckpointResult",
        )
        expected_total = int(res.get("totalBytes", 0))
        if expected_total > max_total_bytes:
            raise WorkerError(
                "download_too_large",
                f"checkpoint totalBytes ({expected_total}) exceeds host max_total_bytes ({max_total_bytes})",
            )
        if "bytesBase64" in res:
            raw = base64.b64decode(res["bytesBase64"])
        else:
            export_id = res["exportId"]
            buf = bytearray()
            offset = 0
            while True:
                ch = self._request(
                    {
                        "type": "exportCheckpointChunk",
                        "id": self._next_id("expc"),
                        "exportId": export_id,
                        "offset": offset,
                        "maxBytes": chunk_bytes,
                    },
                    "exportCheckpointChunkResult",
                )
                ch_off = int(ch.get("offset", offset))
                if ch_off != offset:
                    raise WorkerError(
                        "protocol_error",
                        f"exportCheckpointChunk offset mismatch: expected {offset}, got {ch_off}",
                    )
                part = base64.b64decode(ch.get("bytesBase64", ""))
                if len(buf) + len(part) > max_total_bytes:
                    raise WorkerError("download_too_large", "checkpoint download exceeded byte cap")
                buf.extend(part)
                if ch.get("eof", True):
                    break
                if len(part) == 0:
                    raise WorkerError(
                        "protocol_error", "exportCheckpointChunk made zero progress before eof"
                    )
                offset += len(part)
            raw = bytes(buf)
        if expected_total and len(raw) != expected_total:
            raise WorkerError(
                "protocol_error",
                f"exportCheckpoint length mismatch: expected {expected_total}, got {len(raw)}",
            )
        expected_sha = str(res.get("sha256", ""))
        if expected_sha:
            actual_sha = hashlib.sha256(raw).hexdigest()
            if actual_sha != expected_sha.lower():
                raise WorkerError(
                    "integrity_error",
                    f"exportCheckpoint sha256 mismatch: expected {expected_sha}, got {actual_sha}",
                )
        return {
            "bytes": raw,
            "totalBytes": len(raw),
            "sha256": expected_sha,
            "taintMaskHex": res.get("taintMaskHex", "0x0"),
            "turnEpoch": int(res.get("turnEpoch", 0)),
            "baseStateDigest": res.get("baseStateDigest", ""),
            "artifactManifest": res.get("artifactManifest", []),
        }

    def import_checkpoint(
        self,
        envelope_bytes: bytes,
        *,
        artifact_bindings: list[dict[str, Any]] | None = None,
        min_taint_mask_hex: str | None = None,
        min_turn_epoch: int | None = None,
        activate: bool = False,
        chunk_bytes: int = CHUNK_RAW_BYTES,
    ) -> dict[str, Any]:
        """Import a binary `IBXC` v2 checkpoint envelope with explicit host `artifactBindings`."""
        if not isinstance(chunk_bytes, int) or chunk_bytes < 1:
            raise ValueError("chunk_bytes must be a positive integer")
        extra: dict[str, Any] = {"activate": bool(activate)}
        if artifact_bindings is not None:
            extra["artifactBindings"] = artifact_bindings
        if min_taint_mask_hex is not None:
            extra["minTaintMaskHex"] = min_taint_mask_hex
        if min_turn_epoch is not None:
            extra["minTurnEpoch"] = int(min_turn_epoch)

        if len(envelope_bytes) <= chunk_bytes:
            frame = {
                "type": "importCheckpoint",
                "id": self._next_id("imp"),
                "envelopeBase64": base64.b64encode(envelope_bytes).decode("ascii"),
                **extra,
            }
            return self._request(frame, "importCheckpointResult")

        begin = self._request(
            {"type": "importCheckpointBegin", "id": self._next_id("impb")},
            "importCheckpointBeginResult",
        )
        iid = begin["importId"]
        for off in range(0, len(envelope_bytes), chunk_bytes):
            part = envelope_bytes[off : off + chunk_bytes]
            self._request(
                {
                    "type": "importCheckpointChunk",
                    "id": self._next_id("impc"),
                    "importId": iid,
                    "bytesBase64": base64.b64encode(part).decode("ascii"),
                },
                "importCheckpointChunkResult",
            )
        finish_frame = {
            "type": "importCheckpointFinish",
            "id": self._next_id("impf"),
            "importId": iid,
            **extra,
        }
        return self._request(finish_frame, "importCheckpointFinishResult")

    def prepare(self, code: str, filename: str = "turn.ts") -> dict[str, Any]:
        return self._request(
            {"type": "prepare", "id": self._next_id("prep"), "code": code, "filename": filename},
            "prepareResult",
        )

    @staticmethod
    def _apply_turn_options(
        frame: dict[str, Any],
        *,
        fuel_budget: int | None = None,
        timeout_ms: int | None = None,
        trace: bool | None = None,
        stream_logs: bool = False,
        max_render_bytes: int | None = None,
        grant_policy: dict[str, Any] | list[str] | str | None = None,
        result_schema: dict[str, Any] | None = None,
        rollback_on_invalid_result: bool = False,
    ) -> None:
        if stream_logs:
            frame["streamLogs"] = True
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
        if result_schema is not None:
            frame["resultSchema"] = result_schema
        if rollback_on_invalid_result:
            frame["rollbackOnInvalidResult"] = True

    def run_prepared(
        self,
        prepared_id: str,
        input_val: Any = None,
        *,
        fuel_budget: int | None = None,
        timeout_ms: int | None = None,
        trace: bool | None = None,
        stream_logs: bool = False,
        max_render_bytes: int | None = None,
        grant_policy: dict[str, Any] | list[str] | str | None = None,
        result_schema: dict[str, Any] | None = None,
        rollback_on_invalid_result: bool = False,
        on_log: Callable[[str, str], None] | None = None,
        on_approval: Callable[[dict[str, Any]], ApprovalReply] | None = None,
        ledger_recorder: EffectLedgerRecorder | None = None,
    ) -> dict[str, Any]:
        run_id = self._next_id("rprep")
        frame: dict[str, Any] = {
            "type": "runPrepared",
            "id": run_id,
            "preparedId": prepared_id,
            "input": input_val,
            "streamLogs": bool(stream_logs),
        }
        self._apply_turn_options(
            frame,
            fuel_budget=fuel_budget,
            timeout_ms=timeout_ms,
            trace=trace,
            stream_logs=stream_logs,
            max_render_bytes=max_render_bytes,
            grant_policy=grant_policy,
            result_schema=result_schema,
            rollback_on_invalid_result=rollback_on_invalid_result,
        )
        return self._drive_turn(
            run_id,
            frame,
            grant_policy=grant_policy,
            on_log=on_log,
            on_approval=on_approval,
            ledger_recorder=ledger_recorder,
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
        auto_checkpoint: bool = False,
        result_schema: dict[str, Any] | None = None,
        rollback_on_invalid_result: bool = False,
        resume: dict[str, Any] | None = None,
        on_log: Callable[[str, str], None] | None = None,
        on_approval: Callable[[dict[str, Any]], ApprovalReply] | None = None,
        ledger_recorder: EffectLedgerRecorder | None = None,
    ) -> dict[str, Any]:
        run_id = self._next_id("run")
        frame: dict[str, Any] = {
            "type": "run",
            "id": run_id,
            "code": code,
            "filename": filename,
            "record": record,
            "streamLogs": bool(stream_logs),
        }
        if input_val is not None:
            frame["input"] = input_val
        self._apply_turn_options(
            frame,
            fuel_budget=fuel_budget,
            timeout_ms=timeout_ms,
            trace=trace,
            stream_logs=stream_logs,
            max_render_bytes=max_render_bytes,
            grant_policy=grant_policy,
            result_schema=result_schema,
            rollback_on_invalid_result=rollback_on_invalid_result,
        )
        if auto_checkpoint:
            frame["autoCheckpoint"] = True
        if resume is not None:
            frame["resume"] = resume
        return self._drive_turn(
            run_id,
            frame,
            grant_policy=grant_policy,
            on_log=on_log,
            on_approval=on_approval,
            ledger_recorder=ledger_recorder,
        )

    def plan(
        self,
        code: str,
        filename: str = "plan.ts",
        *,
        input_val: Any = None,
        fuel_budget: int | None = None,
        timeout_ms: int | None = None,
        trace: bool | None = None,
        stream_logs: bool = False,
        max_render_bytes: int | None = None,
        grant_policy: dict[str, Any] | list[str] | str | None = None,
        result_schema: dict[str, Any] | None = None,
        rollback_on_invalid_result: bool = False,
        on_log: Callable[[str, str], None] | None = None,
        on_approval: Callable[[dict[str, Any]], ApprovalReply] | None = None,
    ) -> dict[str, Any]:
        """Dry-run `plan` properly driving live `Read`/`Pure` tools via `_drive_turn` (`LLP 0017.000 §2.5`)."""
        run_id = self._next_id("plan")
        frame: dict[str, Any] = {
            "type": "plan",
            "id": run_id,
            "code": code,
            "filename": filename,
        }
        if input_val is not None:
            frame["input"] = input_val
        self._apply_turn_options(
            frame,
            fuel_budget=fuel_budget,
            timeout_ms=timeout_ms,
            trace=trace,
            stream_logs=stream_logs,
            max_render_bytes=max_render_bytes,
            grant_policy=grant_policy,
            result_schema=result_schema,
            rollback_on_invalid_result=rollback_on_invalid_result,
        )
        return self._drive_turn(
            run_id,
            frame,
            grant_policy=grant_policy,
            on_log=on_log,
            on_approval=on_approval,
        )

    def commit_plan(
        self,
        plan_id: str,
        *,
        input_val: Any = None,
        fuel_budget: int | None = None,
        timeout_ms: int | None = None,
        trace: bool | None = None,
        stream_logs: bool = False,
        max_render_bytes: int | None = None,
        result_schema: dict[str, Any] | None = None,
        rollback_on_invalid_result: bool = False,
        grant_policy: dict[str, Any] | list[str] | str | None = None,
        on_log: Callable[[str, str], None] | None = None,
        on_approval: Callable[[dict[str, Any]], ApprovalReply] | None = None,
        ledger_recorder: EffectLedgerRecorder | None = None,
    ) -> dict[str, Any]:
        """Execute an approved `planId` with live reads and strict pre-dispatch `PlanEffectGuard`."""
        run_id = self._next_id("cplan")
        frame: dict[str, Any] = {
            "type": "commitPlan",
            "id": run_id,
            "planId": plan_id,
            "streamLogs": bool(stream_logs),
        }
        if input_val is not None:
            frame["input"] = input_val
        self._apply_turn_options(
            frame,
            fuel_budget=fuel_budget,
            timeout_ms=timeout_ms,
            trace=trace,
            stream_logs=stream_logs,
            max_render_bytes=max_render_bytes,
            grant_policy=grant_policy,
            result_schema=result_schema,
            rollback_on_invalid_result=rollback_on_invalid_result,
        )
        return self._drive_turn(
            run_id,
            frame,
            grant_policy=grant_policy,
            on_log=on_log,
            on_approval=on_approval,
            ledger_recorder=ledger_recorder,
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
        ledger_recorder: EffectLedgerRecorder | None = None,
    ) -> dict[str, Any]:
        if not self._turn_lock.acquire(blocking=False):
            raise WorkerError("worker_busy", "cannot start overlapping turn on the same worker")
        allowlist = self._extract_allowlist(grant_policy)
        turn_done = threading.Event()
        cancelled_calls: set[int] = set()
        seen_calls: set[int] = set()
        futures: dict[int, concurrent.futures.Future[None]] = {}
        try:
            self._send(frame)
        except Exception:
            self._turn_lock.release()
            raise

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
            call_seq = int(call_frame.get("callSeq", 0))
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
            if ledger_recorder is not None:
                ledger_recorder.record_intent(call_frame)
            try:
                args = call_frame.get("args", {})
                if _handler_accepts_two_args(spec.handler):
                    val = spec.handler(args, call_frame)
                else:
                    val = spec.handler(args)
            except Exception as exc:  # noqa: BLE001
                if ledger_recorder is not None:
                    ledger_recorder.record_failed(call_seq, str(exc), call_id=call_id)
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
                return

            # Separate handler commit recording from reply delivery so a transport error NEVER
            # overwrites a committed host effect with `failed`!
            if isinstance(val, ArtifactResult):
                if ledger_recorder is not None:
                    try:
                        ameta = self._request(
                            {
                                "type": "artifactMeta",
                                "id": self._next_id("ameta"),
                                "artifactId": int(val.artifact_id),
                            },
                            "artifactMetaResult",
                        )
                        ledger_recorder.record_committed(
                            call_seq,
                            None,
                            taint_mask_hex=str(ameta.get("taintMaskHex", "0x0")),
                            call_id=call_id,
                            tagged_payload={
                                "kind": "artifact",
                                "sha256": ameta.get("sha256", ""),
                                "byteLength": int(ameta.get("byteLength", 0)),
                                "mediaType": ameta.get("mediaType", "application/octet-stream"),
                                "taintMaskHex": ameta.get("taintMaskHex", "0x0"),
                                "guestReadable": bool(ameta.get("guestReadable", True)),
                            },
                        )
                    except Exception:  # noqa: BLE001
                        pass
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
                b64 = base64.b64encode(bytes(val)).decode("ascii")
                if ledger_recorder is not None:
                    ledger_recorder.record_committed(
                        call_seq,
                        None,
                        call_id=call_id,
                        tagged_payload={"kind": "bytes", "bytesBase64": b64},
                    )
                send_if_active(
                    call_id,
                    {
                        "type": "toolResult",
                        "callId": call_id,
                        "runGeneration": run_gen,
                        "ok": True,
                        "bytesBase64": b64,
                    },
                )
            else:
                if ledger_recorder is not None:
                    ledger_recorder.record_committed(call_seq, val, call_id=call_id)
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

        try:
            while True:
                msg = self._recv_turn_event()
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
            self._turn_lock.release()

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
