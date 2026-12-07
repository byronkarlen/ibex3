export type EffectClass = "pure" | "read" | "idempotent" | "effect";

export interface IbexAgentClientOptions {
  binary?: string;
  maxHeapMb?: number;
  fuelBudget?: number;
  timeoutMs?: number;
  sandboxOs?: "auto" | "strict";
  webCore?: "tier1" | "crypto" | "compression" | "all";
  deterministicCryptoRng?: boolean;
  abortOnStdinEof?: boolean;
  extraArgs?: string[];
}

export interface ToolCallArtifactMeta {
  artifactId?: number;
  path: string;
  sha256: string;
  byteLength: number;
  mediaType: string;
  taintMaskHex: string;
  guestReadable: boolean;
}

export interface ToolCallFrame {
  type: "toolCall";
  runId: string;
  callId: number;
  callSeq: number;
  turnEpoch: number;
  runGeneration: number;
  idempotencyKey: string;
  requestedArgsSha256: string;
  effectiveArgsSha256: string;
  tool: string;
  effectClass: EffectClass;
  args: Record<string, unknown>;
  artifacts?: ToolCallArtifactMeta[];
}

export interface ToolSpec {
  name: string;
  description: string;
  inputSchema: Record<string, unknown>;
  handler: (args: Record<string, unknown>, callFrame?: ToolCallFrame) => unknown | Promise<unknown>;
  effect?: EffectClass;
  outputSchema?: Record<string, unknown>;
  taintsHex?: string;
  forbidsTaintHex?: string;
  maxCallsPerTask?: number;
}

export interface ApprovalPolicy {
  requireForEffect?: boolean;
  requireForIdempotent?: boolean;
  requireTools?: string[];
  denyTools?: string[];
}

export interface ApprovalRequiredFrame {
  type: "approvalRequired";
  runId: string;
  approvalId: number;
  callId: number;
  callSeq: number;
  tool: string;
  effectClass: EffectClass;
  args: Record<string, unknown>;
  taintMaskHex: string;
}

export interface ApprovalReply {
  decision: "approve" | "approveWithArgs" | "deny";
  overrideArgs?: Record<string, unknown>;
  reason?: string;
}

export interface ResumeSpec {
  fromCheckpoint?: string;
  ledger: Record<string, unknown>;
  replayReads?: boolean;
  divergencePolicy?: "failOnOrphanedCommitted" | "goLiveWithOrphans";
}

export interface TurnOptions {
  fuelBudget?: number;
  timeoutMs?: number;
  trace?: boolean;
  streamLogs?: boolean;
  maxRenderBytes?: number;
  resultSchema?: Record<string, unknown>;
  rollbackOnInvalidResult?: boolean;
  grantPolicy?:
    | { mode: "all" }
    | { mode: "only"; tools: string[] }
    | { mode: "manifest"; rejectOpen?: boolean }
    | string[]
    | "all"
    | "manifest";
  onLog?: (level: string, message: string) => void;
  onApproval?: (req: ApprovalRequiredFrame) => ApprovalReply | Promise<ApprovalReply>;
  ledgerRecorder?: EffectLedgerRecorder;
}

export interface RunOptions extends TurnOptions {
  filename?: string;
  input?: unknown;
  record?: boolean;
  autoCheckpoint?: boolean;
  resume?: ResumeSpec;
}

export interface PlanOptions extends TurnOptions {
  filename?: string;
  input?: unknown;
}

export interface CommitPlanOptions extends TurnOptions {
  input?: unknown;
}

export interface DescribeOptions {
  dtsPrefix?: string;
  dtsMaxBytes?: number;
  dtsCompact?: boolean;
  dtsTools?: string[];
}

export interface ArtifactGetResult {
  artifactId: number;
  bytes: Uint8Array;
  totalBytes: number;
  sha256: string;
  mediaType: string;
  label?: string;
  taintMaskHex: string;
  guestReadable: boolean;
}

export interface ExportCheckpointResult {
  bytes: Uint8Array;
  totalBytes: number;
  sha256: string;
  taintMaskHex: string;
  turnEpoch: number;
  baseStateDigest: string;
  artifactManifest: Array<{
    artifactId?: number;
    sha256: string;
    byteLength: number;
    mediaType: string;
    label?: string;
    taintMaskHex: string;
    guestReadable: boolean;
  }>;
}

export interface ImportCheckpointOptions {
  artifactBindings?: Array<
    | { artifactId: number; minTaintMaskHex?: string; allowGuestRead?: boolean }
    | { sha256?: string; bytesBase64: string; minTaintMaskHex?: string; allowGuestRead?: boolean }
  >;
  minTaintMaskHex?: string;
  minTurnEpoch?: number;
  activate?: boolean;
  chunkBytes?: number;
}

export interface RunResult {
  type: "runResult";
  runId: string;
  ok: boolean;
  exitCode: number;
  turnEpoch: number;
  baseStateDigest: string;
  planId?: string;
  preTurnCheckpointId?: string;
  effectLedger?: Record<string, unknown>;
  result?: unknown;
  resultSummary?: string;
  resultArtifactId?: number;
  fuelSpent: number;
  heapChargedBytes: number;
  taintMaskHex: string;
  droppedLogs: number;
  cancelledDanglingCalls: number;
  logs: Array<{ level: string; message: string }>;
  logsTruncated: boolean;
  toolCalls: Array<Record<string, unknown>>;
  stagedEffects?: Array<{ seq: number; tool: string; args: unknown }>;
  preflightDiagnostics?: Array<Record<string, unknown>>;
  error?: Record<string, unknown>;
  hint?: string;
  rendered?: string;
  replayBundle?: string;
}

export class WorkerError extends Error {
  readonly code: string;
  constructor(code: string, message: string);
}

export class ArtifactResult {
  readonly artifactId: number;
  constructor(artifactId: number);
}

export class EffectLedgerRecorder {
  sessionId: string;
  baseStateDigest: string;
  turnEpoch: number;
  constructor(sessionId?: string, baseStateDigest?: string);
  recordIntent(callFrame: ToolCallFrame): void;
  recordCommitted(callSeq: number, result: unknown, taintMaskHex?: string): void;
  recordFailed(callSeq: number, error: string, capDeniedReason?: string): void;
  toLedger(overrides?: { sessionId?: string; baseStateDigest?: string }): Record<string, unknown>;
}

export class IbexAgentClient {
  constructor(options?: IbexAgentClientOptions);
  describe(options?: DescribeOptions): Promise<Record<string, unknown>>;
  check(code: string, filename?: string): Promise<Record<string, unknown>>;
  initTools(
    tools: ToolSpec[],
    options?: { approvalPolicy?: ApprovalPolicy },
  ): Promise<Record<string, unknown>>;
  putModule(path: string, source: string): Promise<Record<string, unknown>>;
  removeModule(path: string): Promise<Record<string, unknown>>;
  artifactPut(
    bytes: Uint8Array | string,
    options?: {
      mediaType?: string;
      label?: string;
      taintMaskHex?: string;
      guestReadable?: boolean;
    },
  ): Promise<Record<string, unknown>>;
  artifactGet(artifactId: number, options?: { chunkBytes?: number }): Promise<ArtifactGetResult>;
  exportCheckpoint(
    checkpointId: string,
    options?: { chunkBytes?: number },
  ): Promise<ExportCheckpointResult>;
  importCheckpoint(
    envelopeBytes: Uint8Array,
    options?: ImportCheckpointOptions,
  ): Promise<Record<string, unknown>>;
  prepare(code: string, filename?: string): Promise<Record<string, unknown>>;
  runPrepared(preparedId: string, input?: unknown, options?: TurnOptions): Promise<RunResult>;
  run(code: string, options?: RunOptions): Promise<RunResult>;
  plan(code: string, filenameOrOptions?: string | PlanOptions, options?: PlanOptions): Promise<RunResult>;
  commitPlan(planId: string, options?: CommitPlanOptions): Promise<RunResult>;
  checkpoint(): Promise<string>;
  rollback(checkpointId: string): Promise<void>;
  dropCheckpoint(checkpointId: string): Promise<boolean>;
  reset(): Promise<void>;
  cancel(): void;
  close(): Promise<void>;
}
