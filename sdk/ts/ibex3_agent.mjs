// Zero-dependency Node.js / Bun ES module client for `ibex3-agent` NDJSON v1
// (`LLP 0016.005 §2.5`, `LLP 0017.000 §2.6`, `LLP 0017.001 §2.4`, `LLP 0017.002 §2.3–2.4`).
// Uses only built-in `node:child_process` and `node:readline`; spawns with `env: {}` and
// `--abort-on-stdin-eof` by default.

import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { createInterface } from "node:readline";

const CHUNK_RAW_BYTES = 512 * 1024;
const MAX_HOST_DOWNLOAD_BYTES = 128 * 1024 * 1024;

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

export class EffectLedgerRecorder {
  constructor(sessionId = "", baseStateDigest = "") {
    this.sessionId = sessionId;
    this.baseStateDigest = baseStateDigest;
    this.turnEpoch = 0;
    this._entries = new Map();
    this._byCallId = new Map();
  }

  recordIntent(callFrame) {
    this.turnEpoch = Math.max(this.turnEpoch, Number(callFrame.turnEpoch ?? 0));
    const seq = Number(callFrame.callSeq ?? this._entries.size + 1);
    const entry = {
      callSeq: seq,
      idempotencyKey: callFrame.idempotencyKey ?? "",
      tool: callFrame.tool,
      effectClass: callFrame.effectClass ?? "effect",
      requestedArgsSha256: callFrame.requestedArgsSha256 ?? "",
      effectiveArgsSha256: callFrame.effectiveArgsSha256 ?? callFrame.requestedArgsSha256 ?? "",
      isAsync: true,
      status: "pending",
    };
    this._entries.set(seq, entry);
    if (callFrame.callId !== undefined) this._byCallId.set(Number(callFrame.callId), entry);
  }

  recordCommitted(callSeq, result, taintMaskHex = "0x0", opts = {}) {
    const entry =
      opts.callId !== undefined
        ? this._byCallId.get(Number(opts.callId))
        : this._entries.get(Number(callSeq));
    if (entry) {
      entry.status = "committed";
      entry.taintMaskHex = taintMaskHex;
      if (opts.taggedPayload !== undefined) {
        entry.payload = opts.taggedPayload;
      } else {
        entry.result = result ?? null;
      }
    }
  }

  recordFailed(callSeq, error, capDeniedReason = undefined, opts = {}) {
    const entry =
      opts.callId !== undefined
        ? this._byCallId.get(Number(opts.callId))
        : this._entries.get(Number(callSeq));
    if (entry) {
      entry.status = "failed";
      entry.error = String(error);
      if (capDeniedReason !== undefined) entry.capDeniedReason = capDeniedReason;
    }
  }

  toLedger(overrides = {}) {
    const sorted = [...this._entries.keys()].sort((a, b) => a - b).map((k) => ({ ...this._entries.get(k) }));
    return {
      sessionId: overrides.sessionId ?? this.sessionId,
      turnEpoch: this.turnEpoch,
      baseStateDigest: overrides.baseStateDigest ?? this.baseStateDigest,
      entries: sorted,
    };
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
    if (options.abortOnStdinEof !== false) args.push("--abort-on-stdin-eof");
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
    this._pendingById = new Map();
    this._inTurn = false;
    this._closed = false;
    this._closeErr = null;

    const failClient = (code, message, cause) => {
      this._closed = true;
      const err = new WorkerError(code, message);
      if (cause !== undefined) err.cause = cause;
      if (!this._closeErr) this._closeErr = err;
      while (this._waiters.length > 0) this._waiters.shift().reject(this._closeErr);
      for (const p of this._pendingById.values()) p.reject(this._closeErr);
      this._pendingById.clear();
    };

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
        while (this._waiters.length > 0) this._waiters.shift().reject(parseErr);
        for (const p of this._pendingById.values()) p.reject(parseErr);
        this._pendingById.clear();
        return;
      }
      if (msg.id !== undefined && this._pendingById.has(msg.id)) {
        const pending = this._pendingById.get(msg.id);
        this._pendingById.delete(msg.id);
        pending.resolve(msg);
        return;
      }
      const waiter = this._waiters.shift();
      if (waiter) waiter.resolve(msg);
      else this._queue.push(msg);
    });
    this._proc.on("error", (err) => {
      const msg = err instanceof Error ? err.message : String(err);
      failClient("spawn_error", `worker spawn failed: ${msg}`, err);
    });
    if (this._proc.stdin) {
      this._proc.stdin.on("error", (err) => {
        const msg = err instanceof Error ? err.message : String(err);
        failClient("stdin_error", `worker stdin failed: ${msg}`, err);
      });
    }
    this._proc.on("exit", (code, signal) => {
      failClient(
        "eof",
        `worker exited (code=${code}, signal=${signal}): ${this._stderr.trim()}`,
      );
    });
  }

  _nextId(prefix) {
    this._seq += 1;
    return `${prefix}-${this._seq}`;
  }

  _send(frame) {
    if (this._closed) throw this._closeErr ?? new WorkerError("closed", "worker is closed");
    this._proc.stdin.write(`${JSON.stringify(frame)}\n`);
  }

  _recv() {
    if (this._queue.length > 0) return Promise.resolve(this._queue.shift());
    if (this._closed) {
      return Promise.reject(
        this._closeErr ?? new WorkerError("eof", `worker closed: ${this._stderr.trim()}`),
      );
    }
    return new Promise((resolve, reject) => {
      this._waiters.push({ resolve, reject });
    });
  }

  async _request(frame, expectedType) {
    const reqId = frame.id ?? this._nextId("req");
    frame.id = reqId;
    const resp = await new Promise((resolve, reject) => {
      if (this._closed) {
        reject(this._closeErr ?? new WorkerError("closed", "worker is closed"));
        return;
      }
      this._pendingById.set(reqId, { resolve, reject });
      try {
        this._send(frame);
      } catch (err) {
        this._pendingById.delete(reqId);
        reject(err);
      }
    });
    if (resp.type === "error") {
      throw new WorkerError(resp.code ?? "error", resp.message ?? "unknown error");
    }
    if (resp.type !== expectedType) {
      throw new WorkerError("protocol_error", `expected ${expectedType}, got ${resp.type}`);
    }
    return resp;
  }

  async describe(options = {}) {
    const frame = { type: "describe", id: this._nextId("desc") };
    if (options.dtsPrefix !== undefined) frame.dtsPrefix = options.dtsPrefix;
    if (options.dtsMaxBytes !== undefined) frame.dtsMaxBytes = options.dtsMaxBytes;
    if (options.dtsCompact) frame.dtsCompact = true;
    if (options.dtsTools !== undefined) frame.dtsTools = options.dtsTools;
    return this._request(frame, "describeResult");
  }

  async check(code, filename = "turn.ts") {
    return this._request(
      { type: "check", id: this._nextId("chk"), code, filename },
      "checkResult",
    );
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

  async artifactGet(artifactId, options = {}) {
    const chunkBytes = options.chunkBytes ?? CHUNK_RAW_BYTES;
    const maxTotalBytes = options.maxTotalBytes ?? MAX_HOST_DOWNLOAD_BYTES;
    if (!Number.isInteger(chunkBytes) || chunkBytes < 1) {
      throw new RangeError("chunkBytes must be a positive integer");
    }
    const parts = [];
    let offset = 0;
    let totalReceived = 0;
    let expectedTotal = null;
    let expectedSha = null;
    let meta = {};
    while (true) {
      const resp = await this._request(
        {
          type: "artifactGet",
          id: this._nextId("aget"),
          artifactId: Number(artifactId),
          offset,
          maxBytes: chunkBytes,
        },
        "artifactGetResult",
      );
      const respOff = Number(resp.offset ?? offset);
      if (respOff !== offset) {
        throw new WorkerError(
          "protocol_error",
          `artifactGet offset mismatch: expected ${offset}, got ${respOff}`,
        );
      }
      const tot = Number(resp.totalBytes ?? 0);
      if (tot > maxTotalBytes) {
        throw new WorkerError(
          "download_too_large",
          `artifact totalBytes (${tot}) exceeds maxTotalBytes (${maxTotalBytes})`,
        );
      }
      if (expectedTotal === null) {
        expectedTotal = tot;
        expectedSha = String(resp.sha256 ?? "");
      } else if (tot !== expectedTotal) {
        throw new WorkerError("protocol_error", "artifactGet totalBytes changed mid-stream");
      }
      const chunk = Buffer.from(resp.bytesBase64 ?? "", "base64");
      totalReceived += chunk.length;
      if (totalReceived > maxTotalBytes) {
        throw new WorkerError("download_too_large", "artifact download exceeded host byte cap");
      }
      parts.push(chunk);
      meta = resp;
      if (resp.eof ?? true) break;
      if (chunk.length === 0) {
        throw new WorkerError("protocol_error", "artifactGet made zero progress before eof");
      }
      offset += chunk.length;
    }
    const bytes = new Uint8Array(Buffer.concat(parts));
    if (expectedTotal !== null && bytes.length !== expectedTotal) {
      throw new WorkerError(
        "protocol_error",
        `artifactGet length mismatch: expected ${expectedTotal}, got ${bytes.length}`,
      );
    }
    if (expectedSha) {
      const actualSha = createHash("sha256").update(bytes).digest("hex");
      if (actualSha !== expectedSha.toLowerCase()) {
        throw new WorkerError(
          "integrity_error",
          `artifactGet sha256 mismatch: expected ${expectedSha}, got ${actualSha}`,
        );
      }
    }
    return {
      artifactId: Number(artifactId),
      bytes,
      totalBytes: bytes.length,
      sha256: meta.sha256 ?? "",
      mediaType: meta.mediaType ?? "application/octet-stream",
      label: meta.label,
      taintMaskHex: meta.taintMaskHex ?? "0x0",
      guestReadable: Boolean(meta.guestReadable ?? true),
    };
  }

  async exportCheckpoint(checkpointId, options = {}) {
    const chunkBytes = options.chunkBytes ?? CHUNK_RAW_BYTES;
    const maxTotalBytes = options.maxTotalBytes ?? MAX_HOST_DOWNLOAD_BYTES;
    if (!Number.isInteger(chunkBytes) || chunkBytes < 1) {
      throw new RangeError("chunkBytes must be a positive integer");
    }
    const res = await this._request(
      { type: "exportCheckpoint", id: this._nextId("exp"), checkpointId },
      "exportCheckpointResult",
    );
    const expectedTotal = Number(res.totalBytes ?? 0);
    if (expectedTotal > maxTotalBytes) {
      throw new WorkerError(
        "download_too_large",
        `checkpoint totalBytes (${expectedTotal}) exceeds maxTotalBytes (${maxTotalBytes})`,
      );
    }
    let raw;
    if (res.bytesBase64 !== undefined) {
      raw = new Uint8Array(Buffer.from(res.bytesBase64, "base64"));
    } else {
      const parts = [];
      let offset = 0;
      let totalReceived = 0;
      while (true) {
        const ch = await this._request(
          {
            type: "exportCheckpointChunk",
            id: this._nextId("expc"),
            exportId: res.exportId,
            offset,
            maxBytes: chunkBytes,
          },
          "exportCheckpointChunkResult",
        );
        const chOff = Number(ch.offset ?? offset);
        if (chOff !== offset) {
          throw new WorkerError(
            "protocol_error",
            `exportCheckpointChunk offset mismatch: expected ${offset}, got ${chOff}`,
          );
        }
        const part = Buffer.from(ch.bytesBase64 ?? "", "base64");
        totalReceived += part.length;
        if (totalReceived > maxTotalBytes) {
          throw new WorkerError("download_too_large", "checkpoint download exceeded byte cap");
        }
        parts.push(part);
        if (ch.eof ?? true) break;
        if (part.length === 0) {
          throw new WorkerError(
            "protocol_error",
            "exportCheckpointChunk made zero progress before eof",
          );
        }
        offset += part.length;
      }
      raw = new Uint8Array(Buffer.concat(parts));
    }
    if (expectedTotal && raw.length !== expectedTotal) {
      throw new WorkerError(
        "protocol_error",
        `exportCheckpoint length mismatch: expected ${expectedTotal}, got ${raw.length}`,
      );
    }
    const expectedSha = String(res.sha256 ?? "");
    if (expectedSha) {
      const actualSha = createHash("sha256").update(raw).digest("hex");
      if (actualSha !== expectedSha.toLowerCase()) {
        throw new WorkerError(
          "integrity_error",
          `exportCheckpoint sha256 mismatch: expected ${expectedSha}, got ${actualSha}`,
        );
      }
    }
    return {
      bytes: raw,
      totalBytes: raw.length,
      sha256: expectedSha,
      taintMaskHex: res.taintMaskHex ?? "0x0",
      turnEpoch: Number(res.turnEpoch ?? 0),
      baseStateDigest: res.baseStateDigest ?? "",
      artifactManifest: res.artifactManifest ?? [],
    };
  }

  async importCheckpoint(envelopeBytes, options = {}) {
    const buf = Buffer.from(envelopeBytes);
    const chunkBytes = options.chunkBytes ?? CHUNK_RAW_BYTES;
    if (!Number.isInteger(chunkBytes) || chunkBytes < 1) {
      throw new RangeError("chunkBytes must be a positive integer");
    }
    const extra = { activate: Boolean(options.activate) };
    if (options.artifactBindings !== undefined) extra.artifactBindings = options.artifactBindings;
    if (options.minTaintMaskHex !== undefined) extra.minTaintMaskHex = options.minTaintMaskHex;
    if (options.minTurnEpoch !== undefined) extra.minTurnEpoch = Number(options.minTurnEpoch);

    if (buf.length <= chunkBytes) {
      return this._request(
        {
          type: "importCheckpoint",
          id: this._nextId("imp"),
          envelopeBase64: buf.toString("base64"),
          ...extra,
        },
        "importCheckpointResult",
      );
    }
    const begin = await this._request(
      { type: "importCheckpointBegin", id: this._nextId("impb") },
      "importCheckpointBeginResult",
    );
    for (let off = 0; off < buf.length; off += chunkBytes) {
      const slice = buf.subarray(off, Math.min(buf.length, off + chunkBytes));
      await this._request(
        {
          type: "importCheckpointChunk",
          id: this._nextId("impc"),
          importId: begin.importId,
          bytesBase64: slice.toString("base64"),
        },
        "importCheckpointChunkResult",
      );
    }
    return this._request(
      {
        type: "importCheckpointFinish",
        id: this._nextId("impf"),
        importId: begin.importId,
        ...extra,
      },
      "importCheckpointFinishResult",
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
    if (options.autoCheckpoint) frame.autoCheckpoint = true;
    if (options.resultSchema !== undefined) frame.resultSchema = options.resultSchema;
    if (options.rollbackOnInvalidResult) frame.rollbackOnInvalidResult = true;
    if (options.resume !== undefined) frame.resume = options.resume;
    return this._driveTurn(runId, frame, options);
  }

  async plan(code, filenameOrOptions = "plan.ts", maybeOptions = {}) {
    const opts =
      typeof filenameOrOptions === "object" && filenameOrOptions !== null
        ? filenameOrOptions
        : { filename: filenameOrOptions, ...maybeOptions };
    const runId = this._nextId("plan");
    const frame = {
      type: "plan",
      id: runId,
      code,
      filename: opts.filename ?? "plan.ts",
    };
    if (opts.input !== undefined) frame.input = opts.input;
    if (opts.grantPolicy !== undefined) frame.grantPolicy = opts.grantPolicy;
    return this._driveTurn(runId, frame, opts);
  }

  async commitPlan(planId, options = {}) {
    const runId = this._nextId("cplan");
    const frame = {
      type: "commitPlan",
      id: runId,
      planId,
      streamLogs: Boolean(options.streamLogs),
    };
    if (options.input !== undefined) frame.input = options.input;
    if (options.fuelBudget !== undefined) frame.fuelBudget = options.fuelBudget;
    if (options.timeoutMs !== undefined) frame.timeoutMs = options.timeoutMs;
    if (options.trace !== undefined) frame.trace = options.trace;
    if (options.maxRenderBytes !== undefined) frame.maxRenderBytes = options.maxRenderBytes;
    if (options.grantPolicy !== undefined) frame.grantPolicy = options.grantPolicy;
    if (options.resultSchema !== undefined) frame.resultSchema = options.resultSchema;
    if (options.rollbackOnInvalidResult) frame.rollbackOnInvalidResult = true;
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
    if (this._inTurn) {
      throw new WorkerError("worker_busy", "cannot start overlapping turn on the same worker");
    }
    const allowlist = this._extractAllowlist(options.grantPolicy);
    const recorder = options.ledgerRecorder ?? null;
    let turnDone = false;
    const cancelledCalls = new Set();
    const seenCalls = new Set();
    this._inTurn = true;

    const sendIfActive = (callId, payload) => {
      if (turnDone || cancelledCalls.has(callId) || this._closed) return;
      try {
        this._send(payload);
      } catch {
        // Transport failure must never overwrite an already-committed ledger receipt.
      }
    };

    try {
      this._send(frame);
    } catch (err) {
      this._inTurn = false;
      throw err;
    }

    const dispatchTool = async (call) => {
      const callId = call.callId;
      const callSeq = Number(call.callSeq ?? 0);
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
      if (recorder) recorder.recordIntent(call);
      let val;
      try {
        val = await spec.handler(call.args ?? {}, call);
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        if (recorder) recorder.recordFailed(callSeq, msg, undefined, { callId });
        sendIfActive(callId, {
          type: "toolResult",
          callId,
          runGeneration: call.runGeneration ?? 0,
          ok: false,
          error: msg,
        });
        return;
      }
      if (val instanceof ArtifactResult) {
        if (recorder) {
          try {
            const ameta = await this._request(
              { type: "artifactMeta", id: this._nextId("ameta"), artifactId: val.artifactId },
              "artifactMetaResult",
            );
            recorder.recordCommitted(callSeq, null, ameta.taintMaskHex ?? "0x0", {
              callId,
              taggedPayload: {
                kind: "artifact",
                sha256: ameta.sha256 ?? "",
                byteLength: Number(ameta.byteLength ?? 0),
                mediaType: ameta.mediaType ?? "application/octet-stream",
                taintMaskHex: ameta.taintMaskHex ?? "0x0",
                guestReadable: Boolean(ameta.guestReadable ?? true),
              },
            });
          } catch {
            // Ignore metadata failure if worker closed mid-turn.
          }
        }
        sendIfActive(callId, {
          type: "toolResult",
          callId,
          runGeneration: call.runGeneration ?? 0,
          ok: true,
          artifactId: val.artifactId,
        });
      } else if (val instanceof Uint8Array) {
        const b64 = Buffer.from(val).toString("base64");
        if (recorder) {
          recorder.recordCommitted(callSeq, null, "0x0", {
            callId,
            taggedPayload: { kind: "bytes", bytesBase64: b64 },
          });
        }
        sendIfActive(callId, {
          type: "toolResult",
          callId,
          runGeneration: call.runGeneration ?? 0,
          ok: true,
          bytesBase64: b64,
        });
      } else {
        if (recorder) recorder.recordCommitted(callSeq, val ?? null, "0x0", { callId });
        sendIfActive(callId, {
          type: "toolResult",
          callId,
          runGeneration: call.runGeneration ?? 0,
          ok: true,
          result: val ?? null,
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
      this._inTurn = false;
    }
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
        this._proc.once("error", resolve);
        setTimeout(() => {
          if (!this._closed) this._proc.kill();
          resolve();
        }, 2000);
      });
    }
  }
}
