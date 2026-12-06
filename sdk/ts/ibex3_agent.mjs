// Zero-dependency Node.js / Bun ES module client for `ibex3-agent` NDJSON v1 (`LLP 0016.005 §2.5`).
// Uses only built-in `node:child_process` and `node:readline`; spawns with `env: {}` by default.

import { spawn } from "node:child_process";
import { createInterface } from "node:readline";

const CHUNK_RAW_BYTES = 512 * 1024;

export class WorkerError extends Error {
  constructor(code, message) {
    super(`${code}: ${message}`);
    this.name = "WorkerError";
    this.code = code;
  }
}

export class ArtifactResult {
  constructor(artifactId) {
    this.artifactId = Number(artifactId);
  }
}

export class IbexAgentClient {
  constructor(options = {}) {
    const binary = options.binary ?? "ibex3-agent";
    const args = [
      "--max-heap-mb",
      String(options.maxHeapMb ?? 32),
      "--fuel-budget",
      String(options.fuelBudget ?? 2_000_000),
      "--timeout-ms",
      String(options.timeoutMs ?? 5_000),
    ];
    if (options.sandboxOs) args.push(`--sandbox-os=${options.sandboxOs}`);
    if (options.webCore) args.push(`--web-core=${options.webCore}`);
    if (options.deterministicCryptoRng) args.push("--deterministic-crypto-rng");
    if (Array.isArray(options.extraArgs)) args.push(...options.extraArgs);

    // Empty env ({}): never inherit host credentials into the worker subprocess!
    this._proc = spawn(binary, args, {
      stdio: ["pipe", "pipe", "pipe"],
      env: {},
    });
    this._stderr = "";
    this._proc.stderr.on("data", (chunk) => {
      this._stderr += chunk.toString("utf8");
    });

    this._seq = 0;
    this._tools = new Map();
    this._toolCallCounts = new Map();
    this._queue = [];
    this._waiters = [];
    this._closed = false;

    const rl = createInterface({ input: this._proc.stdout, crlfDelay: Infinity });
    rl.on("line", (line) => {
      if (!line.trim()) return;
      let msg;
      try {
        msg = JSON.parse(line);
      } catch (err) {
        const parseErr = new WorkerError(
          "invalid_json",
          `malformed worker frame: ${err instanceof Error ? err.message : String(err)}`,
        );
        while (this._waiters.length > 0) {
          this._waiters.shift().reject(parseErr);
        }
        return;
      }
      const waiter = this._waiters.shift();
      if (waiter) waiter.resolve(msg);
      else this._queue.push(msg);
    });
    this._proc.on("exit", (code, signal) => {
      this._closed = true;
      const err = new WorkerError(
        "eof",
        `worker exited (code=${code}, signal=${signal}): ${this._stderr.trim()}`,
      );
      while (this._waiters.length > 0) {
        this._waiters.shift().reject(err);
      }
    });
  }

  _nextId(prefix) {
    this._seq += 1;
    return `${prefix}-${this._seq}`;
  }

  _send(frame) {
    if (this._closed) throw new WorkerError("closed", "worker is closed");
    this._proc.stdin.write(`${JSON.stringify(frame)}\n`);
  }

  _recv() {
    if (this._queue.length > 0) return Promise.resolve(this._queue.shift());
    if (this._closed) {
      return Promise.reject(new WorkerError("eof", `worker closed: ${this._stderr.trim()}`));
    }
    return new Promise((resolve, reject) => {
      this._waiters.push({ resolve, reject });
    });
  }

  async _request(frame, expectedType) {
    const reqId = frame.id;
    this._send(frame);
    while (true) {
      const resp = await this._recv();
      if (resp.type === "controlAck" || resp.type === "log" || resp.type === "cancelTool") {
        continue;
      }
      if (reqId !== undefined && resp.id !== undefined && resp.id !== reqId) {
        continue;
      }
      if (resp.type === "error") {
        throw new WorkerError(resp.code ?? "error", resp.message ?? "unknown error");
      }
      if (resp.type !== expectedType) {
        throw new WorkerError("protocol_error", `expected ${expectedType}, got ${resp.type}`);
      }
      return resp;
    }
  }

  async describe() {
    return this._request({ type: "describe", id: this._nextId("desc") }, "describeResult");
  }

  async initTools(tools, options = {}) {
    const staged = new Map();
    const wire = [];
    for (const t of tools) {
      staged.set(t.name, t);
      const item = {
        name: t.name,
        description: t.description,
        effect: t.effect ?? "read",
        inputSchema: t.inputSchema,
      };
      if (t.outputSchema !== undefined) item.outputSchema = t.outputSchema;
      if (t.taintsHex !== undefined) item.taintsHex = t.taintsHex;
      if (t.forbidsTaintHex !== undefined) item.forbidsTaintHex = t.forbidsTaintHex;
      if (t.maxCallsPerTask !== undefined) item.maxCallsPerTask = t.maxCallsPerTask;
      wire.push(item);
    }
    const frame = { type: "initTools", id: this._nextId("tools"), tools: wire };
    if (options.approvalPolicy) frame.approvalPolicy = options.approvalPolicy;
    const res = await this._request(frame, "initToolsResult");
    // Install atomically ONLY after worker accepts initTools!
    this._tools = staged;
    return res;
  }

  async putModule(path, source) {
    return this._request(
      { type: "putModule", id: this._nextId("mod"), path, source },
      "putModuleResult",
    );
  }

  async removeModule(path) {
    return this._request(
      { type: "removeModule", id: this._nextId("rm"), path },
      "removeModuleResult",
    );
  }

  async artifactPut(bytes, options = {}) {
    const buf = bytes instanceof Uint8Array ? Buffer.from(bytes) : Buffer.from(String(bytes), "utf8");
    const mediaType = options.mediaType ?? "application/octet-stream";
    const taintMaskHex = options.taintMaskHex ?? "0x0";
    const guestReadable = options.guestReadable ?? true;
    if (buf.length <= CHUNK_RAW_BYTES) {
      const frame = {
        type: "artifactPut",
        id: this._nextId("art"),
        mediaType,
        taintMaskHex,
        guestReadable,
        bytesBase64: buf.toString("base64"),
      };
      if (options.label !== undefined) frame.label = options.label;
      return this._request(frame, "artifactPutResult");
    }
    const beginFrame = {
      type: "artifactPutBegin",
      id: this._nextId("artb"),
      mediaType,
      taintMaskHex,
      guestReadable,
    };
    if (options.label !== undefined) beginFrame.label = options.label;
    const begin = await this._request(beginFrame, "artifactPutBeginResult");
    for (let off = 0; off < buf.length; off += CHUNK_RAW_BYTES) {
      const slice = buf.subarray(off, Math.min(buf.length, off + CHUNK_RAW_BYTES));
      await this._request(
        {
          type: "artifactPutChunk",
          id: this._nextId("artc"),
          uploadId: begin.uploadId,
          bytesBase64: slice.toString("base64"),
        },
        "artifactPutChunkResult",
      );
    }
    return this._request(
      { type: "artifactPutFinish", id: this._nextId("artf"), uploadId: begin.uploadId },
      "artifactPutFinishResult",
    );
  }

  async prepare(code, filename = "turn.ts") {
    return this._request(
      { type: "prepare", id: this._nextId("prep"), code, filename },
      "prepareResult",
    );
  }

  async runPrepared(preparedId, input = null, options = {}) {
    const runId = this._nextId("rprep");
    const frame = { type: "runPrepared", id: runId, preparedId, input };
    if (options.grantPolicy !== undefined) frame.grantPolicy = options.grantPolicy;
    return this._driveTurn(runId, frame, options);
  }

  async run(code, options = {}) {
    const runId = this._nextId("run");
    const frame = {
      type: "run",
      id: runId,
      code,
      filename: options.filename ?? "turn.ts",
      record: Boolean(options.record),
      streamLogs: Boolean(options.streamLogs),
    };
    if (options.input !== undefined) frame.input = options.input;
    if (options.fuelBudget !== undefined) frame.fuelBudget = options.fuelBudget;
    if (options.timeoutMs !== undefined) frame.timeoutMs = options.timeoutMs;
    if (options.trace !== undefined) frame.trace = options.trace;
    if (options.maxRenderBytes !== undefined) frame.maxRenderBytes = options.maxRenderBytes;
    if (options.grantPolicy !== undefined) frame.grantPolicy = options.grantPolicy;
    return this._driveTurn(runId, frame, options);
  }

  _extractAllowlist(grantPolicy) {
    if (Array.isArray(grantPolicy)) return new Set(grantPolicy.map(String));
    if (grantPolicy && typeof grantPolicy === "object") {
      if (Array.isArray(grantPolicy.only)) return new Set(grantPolicy.only.map(String));
      if (grantPolicy.mode === "only" && Array.isArray(grantPolicy.tools)) {
        return new Set(grantPolicy.tools.map(String));
      }
    }
    return null;
  }

  async _driveTurn(runId, frame, options = {}) {
    const allowlist = this._extractAllowlist(options.grantPolicy);
    let turnDone = false;
    const cancelledCalls = new Set();
    const seenCalls = new Set();

    const sendIfActive = (callId, payload) => {
      if (turnDone || cancelledCalls.has(callId) || this._closed) return;
      this._send(payload);
    };

    this._send(frame);

    const dispatchTool = async (call) => {
      const callId = call.callId;
      if (turnDone || cancelledCalls.has(callId) || seenCalls.has(callId)) return;
      seenCalls.add(callId);
      const spec = this._tools.get(call.tool);
      let deniedMsg = null;
      if (!spec) {
        deniedMsg = `unknown host tool '${call.tool}'`;
      } else if (allowlist !== null && !allowlist.has(call.tool)) {
        deniedMsg = `host grant denied tool '${call.tool}'`;
      } else if (
        spec.maxCallsPerTask !== undefined &&
        (this._toolCallCounts.get(call.tool) ?? 0) >= spec.maxCallsPerTask
      ) {
        deniedMsg = `host quota exceeded for tool '${call.tool}'`;
      } else {
        this._toolCallCounts.set(call.tool, (this._toolCallCounts.get(call.tool) ?? 0) + 1);
      }
      if (deniedMsg !== null) {
        sendIfActive(callId, {
          type: "toolResult",
          callId,
          runGeneration: call.runGeneration ?? 0,
          ok: false,
          denied: true,
          error: deniedMsg,
        });
        return;
      }
      try {
        const val = await spec.handler(call.args ?? {});
        if (val instanceof ArtifactResult) {
          sendIfActive(callId, {
            type: "toolResult",
            callId,
            runGeneration: call.runGeneration ?? 0,
            ok: true,
            artifactId: val.artifactId,
          });
        } else if (val instanceof Uint8Array) {
          sendIfActive(callId, {
            type: "toolResult",
            callId,
            runGeneration: call.runGeneration ?? 0,
            ok: true,
            bytesBase64: Buffer.from(val).toString("base64"),
          });
        } else {
          sendIfActive(callId, {
            type: "toolResult",
            callId,
            runGeneration: call.runGeneration ?? 0,
            ok: true,
            result: val ?? null,
          });
        }
      } catch (err) {
        sendIfActive(callId, {
          type: "toolResult",
          callId,
          runGeneration: call.runGeneration ?? 0,
          ok: false,
          error: err instanceof Error ? err.message : String(err),
        });
      }
    };

    try {
      while (true) {
        const msg = await this._recv();
        if (msg.type === "controlAck") continue;
        if (msg.type === "runResult") {
          if (msg.runId === undefined || msg.runId === runId) return msg;
          continue;
        }
        if (msg.type === "error") {
          throw new WorkerError(msg.code ?? "error", msg.message ?? "unknown error");
        }
        if (msg.type === "log") {
          options.onLog?.(msg.level ?? "log", msg.message ?? "");
        } else if (msg.type === "toolCall") {
          if (msg.runId !== undefined && msg.runId !== runId) continue;
          void dispatchTool(msg);
        } else if (msg.type === "approvalRequired") {
          if (!options.onApproval) {
            this._send({
              type: "approvalDecision",
              approvalId: msg.approvalId,
              decision: "deny",
              reason: "no approval callback registered",
            });
          } else {
            const decision = await options.onApproval(msg);
            const out = {
              type: "approvalDecision",
              approvalId: msg.approvalId,
              decision: decision.decision,
            };
            if (decision.overrideArgs !== undefined) out.overrideArgs = decision.overrideArgs;
            if (decision.reason !== undefined) out.reason = decision.reason;
            this._send(out);
          }
        } else if (msg.type === "cancelTool") {
          if (msg.callId !== undefined) cancelledCalls.add(msg.callId);
        }
      }
    } finally {
      turnDone = true;
    }
  }

  async plan(code, filename = "plan.ts") {
    return this._request(
      { type: "plan", id: this._nextId("plan"), code, filename },
      "runResult",
    );
  }

  async checkpoint() {
    const res = await this._request(
      { type: "checkpoint", id: this._nextId("cp") },
      "checkpointResult",
    );
    return res.checkpointId;
  }

  async rollback(checkpointId) {
    await this._request(
      { type: "rollback", id: this._nextId("rb"), checkpointId },
      "rollbackResult",
    );
  }

  async dropCheckpoint(checkpointId) {
    const res = await this._request(
      { type: "dropCheckpoint", id: this._nextId("dcp"), checkpointId },
      "dropCheckpointResult",
    );
    return Boolean(res.dropped);
  }

  async reset() {
    await this._request({ type: "reset", id: this._nextId("rst") }, "resetResult");
  }

  cancel() {
    this._send({ type: "cancel", id: this._nextId("can") });
  }

  async close() {
    if (!this._closed) {
      this._proc.stdin.end();
      await new Promise((resolve) => {
        this._proc.once("exit", resolve);
        setTimeout(() => {
          if (!this._closed) this._proc.kill();
          resolve();
        }, 2000);
      });
    }
  }
}
