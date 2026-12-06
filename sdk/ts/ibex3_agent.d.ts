export type EffectClass = "pure" | "read" | "idempotent" | "effect";

export interface IbexAgentClientOptions {
  binary?: string;
  maxHeapMb?: number;
  fuelBudget?: number;
  timeoutMs?: number;
  sandboxOs?: "auto" | "strict";
  webCore?: "tier1" | "crypto" | "compression" | "all";
  deterministicCryptoRng?: boolean;
  extraArgs?: string[];
}

export interface ToolSpec {
  name: string;
  description: string;
  inputSchema: Record<string, unknown>;
  handler: (args: Record<string, unknown>) => unknown | Promise<unknown>;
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

export interface RunOptions {
  filename?: string;
  input?: unknown;
  fuelBudget?: number;
  timeoutMs?: number;
  record?: boolean;
  trace?: boolean;
  streamLogs?: boolean;
  maxRenderBytes?: number;
  grantPolicy?:
    | { mode: "all" }
    | { mode: "only"; tools: string[] }
    | { mode: "manifest"; rejectOpen?: boolean };
  onLog?: (level: string, message: string) => void;
  onApproval?: (req: ApprovalRequiredFrame) => ApprovalReply | Promise<ApprovalReply>;
}

export interface RunResult {
  type: "runResult";
  runId: string;
  ok: boolean;
  exitCode: number;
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
  error?: Record<string, unknown>;
  hint?: string;
  rendered?: string;
  replayBundle?: string;
}

export class WorkerError extends Error {
  readonly code: string;
  constructor(code: string, message: string);
}

export class IbexAgentClient {
  constructor(options?: IbexAgentClientOptions);
  describe(): Promise<Record<string, unknown>>;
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
  prepare(code: string, filename?: string): Promise<Record<string, unknown>>;
  runPrepared(preparedId: string, input?: unknown): Promise<RunResult>;
  run(code: string, options?: RunOptions): Promise<RunResult>;
  plan(code: string, filename?: string): Promise<RunResult>;
  checkpoint(): Promise<string>;
  rollback(checkpointId: string): Promise<void>;
  dropCheckpoint(checkpointId: string): Promise<boolean>;
  reset(): Promise<void>;
  cancel(): void;
  close(): Promise<void>;
}
