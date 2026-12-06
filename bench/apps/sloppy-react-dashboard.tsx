/** @jsx React.createElement */
/** @jsxFrag React.Fragment */
// Realistic, slightly sloppy TypeScript + React SaaS Incident & Analytics Dashboard.
// Intentionally exercises everyday React/TSX patterns: object spreads, rest destructuring,
// inline arrow callbacks, .filter/.map/.sort/.reduce chains, regex highlighting, template
// literals, JSON hydration/serialization, Map/Set memoization, and deeply nested JSX trees.

export enum Severity {
  SEV1 = "SEV1",
  SEV2 = "SEV2",
  SEV3 = "SEV3",
  SEV4 = "SEV4",
}

export enum Status {
  Open = "open",
  Investigating = "investigating",
  Mitigated = "mitigated",
  Resolved = "resolved",
}

export interface Comment {
  id: string;
  author: string;
  body: string;
  createdAtMs: number;
  edited?: boolean;
}

export interface Incident {
  id: string;
  key: string;
  title: string;
  service: string;
  region: string;
  owner: string;
  severity: Severity;
  status: Status;
  tags: string[];
  impactUsers: number;
  revenueRiskUsd: number;
  createdAtMs: number;
  updatedAtMs: number;
  latencyP99Ms: number;
  errorRatePct: number;
  metrics: number[];
  comments: Comment[];
  acknowledged: boolean;
}

export interface FilterState {
  query: string;
  severity: Severity | "ALL";
  status: Status | "ALL";
  service: string | "ALL";
  tag: string | null;
  onlyUnacked: boolean;
  sortBy: "severity" | "impactUsers" | "updatedAtMs" | "errorRatePct" | "title";
  sortDir: "asc" | "desc";
  page: number;
  pageSize: number;
  activeTab: "overview" | "incidents" | "services" | "audit";
  selectedId: string | null;
}

export interface DashboardState {
  incidents: Incident[];
  filters: FilterState;
  auditLog: Array<{ ts: number; actor: string; action: string; target: string }>;
  draftComment: string;
  formErrors: Record<string, string>;
  theme: "dark" | "light";
  tick: number;
}

export type Action =
  | { type: "SET_QUERY"; query: string }
  | { type: "SET_SEVERITY"; severity: Severity | "ALL" }
  | { type: "SET_STATUS"; status: Status | "ALL" }
  | { type: "SET_SERVICE"; service: string | "ALL" }
  | { type: "TOGGLE_TAG"; tag: string }
  | { type: "TOGGLE_UNACKED" }
  | { type: "SORT_BY"; field: FilterState["sortBy"] }
  | { type: "SET_PAGE"; page: number }
  | { type: "SET_TAB"; tab: FilterState["activeTab"] }
  | { type: "SELECT_INCIDENT"; id: string | null }
  | { type: "ADD_COMMENT"; incidentId: string; author: string; body: string }
  | { type: "BULK_ACK"; ids: string[] }
  | { type: "UPDATE_STATUS"; incidentId: string; status: Status }
  | { type: "RESET_FILTERS" };

const SERVICES = [
  "edge-gateway",
  "auth-session",
  "billing-ledger",
  "search-index",
  "media-transcode",
  "realtime-ws",
  "checkout-api",
  "feature-flags",
];
const REGIONS = ["us-east-1", "us-west-2", "eu-central-1", "ap-northeast-1"];
const OWNERS = [
  "alice",
  "bob",
  "carol",
  "dave",
  "elena",
  "frank",
  "grace",
  "hiro",
  "iris",
  "jules",
];
const TAGS = [
  "latency",
  "oom",
  "timeout",
  "dns",
  "tls",
  "db-lock",
  "cache-miss",
  "deploy",
  "retry-storm",
  "rate-limit",
];
const SEVERITIES = [Severity.SEV1, Severity.SEV2, Severity.SEV3, Severity.SEV4];
const STATUSES = [Status.Open, Status.Investigating, Status.Mitigated, Status.Resolved];

function lcg(seed: number): () => number {
  let s = seed >>> 0;
  return () => {
    s = (Math.imul(s, 1664525) + 1013904223) >>> 0;
    return s / 4294967296;
  };
}

export function generateSeedPayloadJson(count = 140): string {
  const rand = lcg(20260401);
  const baseTs = 1760000000000;
  const incidents: Incident[] = [];
  for (let i = 0; i < count; i++) {
    const svc = SERVICES[i % SERVICES.length];
    const reg = REGIONS[Math.floor(rand() * REGIONS.length)];
    const owner = OWNERS[Math.floor(rand() * OWNERS.length)];
    const sev = SEVERITIES[Math.floor(rand() * rand() * SEVERITIES.length)];
    const st = STATUSES[Math.floor(rand() * STATUSES.length)];
    const tagCount = 1 + (i % 3);
    const tags: string[] = [];
    for (let t = 0; t < tagCount; t++) {
      const cand = TAGS[(i * 3 + t * 5) % TAGS.length];
      if (!tags.includes(cand)) tags.push(cand);
    }
    const metrics: number[] = [];
    let cur = 25 + Math.floor(rand() * 140);
    for (let m = 0; m < 12; m++) {
      cur = Math.max(5, Math.min(999, cur + Math.floor((rand() - 0.45) * 45)));
      metrics.push(cur);
    }
    const cCount = 1 + (i % 3);
    const comments: Comment[] = [];
    for (let c = 0; c < cCount; c++) {
      const ca = OWNERS[(i + c * 3) % OWNERS.length];
      comments.push({
        id: `cmt-${i}-${c}`,
        author: ca,
        body: `Checked \`${svc}\` in ${reg}: saw ${tags[0]} spike (~${metrics[mClamp(c)]}ms p99), see #INC-${1000 + i}.`,
        createdAtMs: baseTs - (count - i) * 60000 + c * 15000,
        edited: c === 1 && i % 4 === 0,
      });
    }
    incidents.push({
      id: `inc_${i}`,
      key: `INC-${1000 + i}`,
      title: `${svc} ${tags[0]} degradation in ${reg} (#${i})`,
      service: svc,
      region: reg,
      owner,
      severity: sev,
      status: st,
      tags,
      impactUsers: Math.floor(rand() * 25000) + 50,
      revenueRiskUsd: Math.round(rand() * 180000) / 10,
      createdAtMs: baseTs - (count - i) * 180000,
      updatedAtMs: baseTs - (count - i) * 60000,
      latencyP99Ms: metrics[metrics.length - 1],
      errorRatePct: Math.round(rand() * 1250) / 100,
      metrics,
      comments,
      acknowledged: i % 3 === 0,
    });
  }
  return JSON.stringify({ incidents, generatedAt: baseTs });
}

function mClamp(i: number): number {
  return i < 0 ? 0 : i > 11 ? 11 : i;
}

export function createInitialState(payloadJson: string): DashboardState {
  const parsed = JSON.parse(payloadJson) as { incidents: Incident[] };
  return {
    incidents: parsed.incidents,
    filters: {
      query: "",
      severity: "ALL",
      status: "ALL",
      service: "ALL",
      tag: null,
      onlyUnacked: false,
      sortBy: "severity",
      sortDir: "asc",
      page: 1,
      pageSize: 18,
      activeTab: "incidents",
      selectedId: parsed.incidents[0]?.id ?? null,
    },
    auditLog: [
      { ts: 1760000000000, actor: "system", action: "HYDRATE_FEED", target: `${parsed.incidents.length} incidents` },
    ],
    draftComment: "",
    formErrors: {},
    theme: "dark",
    tick: 0,
  };
}

export function dashboardReducer(state: DashboardState, action: Action): DashboardState {
  const nextTick = state.tick + 1;
  switch (action.type) {
    case "SET_QUERY":
      return { ...state, tick: nextTick, filters: { ...state.filters, query: action.query, page: 1 } };
    case "SET_SEVERITY":
      return { ...state, tick: nextTick, filters: { ...state.filters, severity: action.severity, page: 1 } };
    case "SET_STATUS":
      return { ...state, tick: nextTick, filters: { ...state.filters, status: action.status, page: 1 } };
    case "SET_SERVICE":
      return { ...state, tick: nextTick, filters: { ...state.filters, service: action.service, page: 1 } };
    case "TOGGLE_TAG":
      return {
        ...state,
        tick: nextTick,
        filters: { ...state.filters, tag: state.filters.tag === action.tag ? null : action.tag, page: 1 },
      };
    case "TOGGLE_UNACKED":
      return {
        ...state,
        tick: nextTick,
        filters: { ...state.filters, onlyUnacked: !state.filters.onlyUnacked, page: 1 },
      };
    case "SORT_BY": {
      const same = state.filters.sortBy === action.field;
      return {
        ...state,
        tick: nextTick,
        filters: {
          ...state.filters,
          sortBy: action.field,
          sortDir: same && state.filters.sortDir === "asc" ? "desc" : "asc",
        },
      };
    }
    case "SET_PAGE":
      return { ...state, tick: nextTick, filters: { ...state.filters, page: Math.max(1, action.page) } };
    case "SET_TAB":
      return { ...state, tick: nextTick, filters: { ...state.filters, activeTab: action.tab } };
    case "SELECT_INCIDENT":
      return { ...state, tick: nextTick, filters: { ...state.filters, selectedId: action.id } };
    case "ADD_COMMENT": {
      const trimmed = action.body.trim();
      if (trimmed.length < 4) {
        return { ...state, tick: nextTick, formErrors: { ...state.formErrors, comment: "Comment too short" } };
      }
      const nextIncidents = state.incidents.map((inc) =>
        inc.id !== action.incidentId
          ? inc
          : {
              ...inc,
              updatedAtMs: inc.updatedAtMs + 5000,
              comments: [
                ...inc.comments,
                {
                  id: `cmt-live-${nextTick}`,
                  author: action.author,
                  body: trimmed,
                  createdAtMs: inc.updatedAtMs + 5000,
                },
              ],
            }
      );
      return {
        ...state,
        tick: nextTick,
        incidents: nextIncidents,
        formErrors: {},
        auditLog: [
          { ts: 1760000000000 + nextTick * 1000, actor: action.author, action: "ADD_COMMENT", target: action.incidentId },
          ...state.auditLog.slice(0, 49),
        ],
      };
    }
    case "BULK_ACK": {
      const idSet = new Set(action.ids);
      return {
        ...state,
        tick: nextTick,
        incidents: state.incidents.map((inc) => (idSet.has(inc.id) ? { ...inc, acknowledged: true } : inc)),
        auditLog: [
          { ts: 1760000000000 + nextTick * 1000, actor: "oncall", action: "BULK_ACK", target: `${action.ids.length} items` },
          ...state.auditLog.slice(0, 49),
        ],
      };
    }
    case "UPDATE_STATUS":
      return {
        ...state,
        tick: nextTick,
        incidents: state.incidents.map((inc) =>
          inc.id === action.incidentId ? { ...inc, status: action.status, updatedAtMs: inc.updatedAtMs + 1000 } : inc
        ),
        auditLog: [
          { ts: 1760000000000 + nextTick * 1000, actor: "oncall", action: `STATUS_${action.status.toUpperCase()}`, target: action.incidentId },
          ...state.auditLog.slice(0, 49),
        ],
      };
    case "RESET_FILTERS":
      return {
        ...state,
        tick: nextTick,
        filters: {
          ...state.filters,
          query: "",
          severity: "ALL",
          status: "ALL",
          service: "ALL",
          tag: null,
          onlyUnacked: false,
          page: 1,
        },
      };
  }
}

export const SAMPLE_ACTIONS: Action[] = [
  { type: "SET_QUERY", query: "edge" },
  { type: "SORT_BY", field: "impactUsers" },
  { type: "SET_SEVERITY", severity: Severity.SEV1 },
  { type: "RESET_FILTERS" },
  { type: "SET_STATUS", status: Status.Open },
  { type: "TOGGLE_UNACKED" },
  { type: "SORT_BY", field: "errorRatePct" },
  { type: "SET_TAB", tab: "services" },
  { type: "SET_TAB", tab: "overview" },
  { type: "SET_TAB", tab: "incidents" },
  { type: "TOGGLE_TAG", tag: "latency" },
  { type: "SET_PAGE", page: 2 },
  { type: "RESET_FILTERS" },
  { type: "SELECT_INCIDENT", id: "inc_5" },
  { type: "ADD_COMMENT", incidentId: "inc_5", author: "alice", body: "no" },
  { type: "ADD_COMMENT", incidentId: "inc_5", author: "alice", body: "Rolled back `edge-gateway` canary; latency dropping." },
  { type: "BULK_ACK", ids: ["inc_1", "inc_2", "inc_4", "inc_5"] },
  { type: "UPDATE_STATUS", incidentId: "inc_5", status: Status.Mitigated },
  { type: "SET_SERVICE", service: "billing-ledger" },
  { type: "SORT_BY", field: "title" },
  { type: "SET_TAB", tab: "audit" },
  { type: "SET_TAB", tab: "incidents" },
  { type: "RESET_FILTERS" },
  { type: "SET_QUERY", query: "timeout" },
  { type: "SORT_BY", field: "updatedAtMs" },
];

// ---- Helpers (classic sloppy app formatting + regex utilities) ----

function clsx(...parts: Array<string | false | null | undefined | Record<string, boolean>>): string {
  const out: string[] = [];
  for (const p of parts) {
    if (!p) continue;
    if (typeof p === "string") {
      out.push(p);
    } else {
      for (const k of Object.keys(p)) {
        if (p[k]) out.push(k);
      }
    }
  }
  return out.join(" ");
}

function fmtUsd(v: number): string {
  const fixed = v.toFixed(2);
  const [whole, dec] = fixed.split(".");
  return "$" + whole.replace(/\B(?=(\d{3})+(?!\d))/g, ",") + "." + dec;
}

function fmtUsers(n: number): string {
  return n >= 1000 ? `${(n / 1000).toFixed(1)}k` : String(n);
}

function fmtAge(nowMs: number, tsMs: number): string {
  const mins = Math.max(0, Math.floor((nowMs - tsMs) / 60000));
  if (mins < 60) return `${mins}m ago`;
  const hrs = Math.floor(mins / 60);
  if (hrs < 24) return `${hrs}h ${mins % 60}m ago`;
  return `${Math.floor(hrs / 24)}d ago`;
}

const SEV_RANK: Record<Severity, number> = {
  [Severity.SEV1]: 1,
  [Severity.SEV2]: 2,
  [Severity.SEV3]: 3,
  [Severity.SEV4]: 4,
};

function filterAndSort(incidents: Incident[], f: FilterState): Incident[] {
  const q = f.query.trim().toLowerCase();
  const filtered = incidents.filter((inc) => {
    if (f.severity !== "ALL" && inc.severity !== f.severity) return false;
    if (f.status !== "ALL" && inc.status !== f.status) return false;
    if (f.service !== "ALL" && inc.service !== f.service) return false;
    if (f.tag && !inc.tags.includes(f.tag)) return false;
    if (f.onlyUnacked && inc.acknowledged) return false;
    if (q) {
      const hay = `${inc.key} ${inc.title} ${inc.service} ${inc.owner} ${inc.region} ${inc.tags.join(" ")}`.toLowerCase();
      if (!hay.includes(q)) return false;
    }
    return true;
  });
  const dir = f.sortDir === "asc" ? 1 : -1;
  return [...filtered].sort((a, b) => {
    switch (f.sortBy) {
      case "severity":
        return (SEV_RANK[a.severity] - SEV_RANK[b.severity]) * dir || (b.impactUsers - a.impactUsers);
      case "impactUsers":
        return (a.impactUsers - b.impactUsers) * dir;
      case "updatedAtMs":
        return (a.updatedAtMs - b.updatedAtMs) * dir;
      case "errorRatePct":
        return (a.errorRatePct - b.errorRatePct) * dir;
      case "title":
        return a.title.localeCompare(b.title) * dir;
    }
  });
}

// ---- Component Factory (works with BOTH real React 19 and mini-react-runtime) ----

export function createDashboardComponents(React: any) {
  const Fragment = React.Fragment;

  function Badge(props: { tone?: string; className?: string; children?: any; [k: string]: any }) {
    const { tone = "neutral", className, children, ...rest } = props;
    return (
      <span className={clsx("badge", `badge-${tone}`, className)} {...rest}>
        {children}
      </span>
    );
  }

  function Card(props: { title?: string; subtitle?: string; className?: string; actions?: any; children?: any; [k: string]: any }) {
    const { title, subtitle, className, actions, children, ...rest } = props;
    return (
      <section className={clsx("card", className)} {...rest}>
        {(title || actions) ? (
          <header className="card-header">
            <div>
              {title ? <h3 className="card-title">{title}</h3> : null}
              {subtitle ? <p className="card-sub">{subtitle}</p> : null}
            </div>
            {actions ? <div className="card-actions">{actions}</div> : null}
          </header>
        ) : null}
        <div className="card-body">{children}</div>
      </section>
    );
  }

  function Sparkline({ points, label }: { points: number[]; label: string }) {
    const max = points.reduce((m, v) => (v > m ? v : m), 1);
    const min = points.reduce((m, v) => (v < m ? v : m), max);
    const span = Math.max(1, max - min);
    const coords = points
      .map((v, i) => `${Math.round((i / Math.max(1, points.length - 1)) * 80)},${Math.round(22 - ((v - min) / span) * 18)}`)
      .join(" ");
    return (
      <svg width="80" height="24" role="img" aria-label={label} className="spark">
        <polyline fill="none" stroke="currentColor" strokeWidth="1.5" points={coords} />
      </svg>
    );
  }

  function RichText({ text, highlight }: { text: string; highlight: string }) {
    // Classic sloppy inline tokenization for `code`, #INC-123, and search match highlight
    const tokens = text.split(/(`[^`]+`|#INC-\d+)/g);
    const hl = highlight.trim().toLowerCase();
    return (
      <>
        {tokens.map((tok, idx) => {
          if (tok.startsWith("`") && tok.endsWith("`")) {
            return <code key={idx} className="inline-code">{tok.slice(1, -1)}</code>;
          }
          if (/^#INC-\d+$/.test(tok)) {
            return <a key={idx} href={`#${tok.slice(1)}`} className="inc-ref">{tok}</a>;
          }
          if (hl && tok.toLowerCase().includes(hl)) {
            return <mark key={idx}>{tok}</mark>;
          }
          return <span key={idx}>{tok}</span>;
        })}
      </>
    );
  }

  function KpiStrip({ incidents, filtered }: { incidents: Incident[]; filtered: Incident[] }) {
    const openCount = incidents.filter((i) => i.status !== Status.Resolved).length;
    const sev1Open = incidents.filter((i) => i.severity === Severity.SEV1 && i.status !== Status.Resolved).length;
    const totalRisk = filtered.reduce((acc, i) => acc + i.revenueRiskUsd, 0);
    const avgP99 = filtered.length
      ? Math.round(filtered.reduce((acc, i) => acc + i.latencyP99Ms, 0) / filtered.length)
      : 0;
    const kpis = [
      { label: "Active Incidents", value: String(openCount), tone: openCount > 40 ? "warn" : "ok" },
      { label: "Open SEV1", value: String(sev1Open), tone: sev1Open > 0 ? "danger" : "ok" },
      { label: "Filtered Risk", value: fmtUsd(totalRisk), tone: "info" },
      { label: "Mean p99", value: `${avgP99}ms`, tone: avgP99 > 250 ? "warn" : "ok" },
    ];
    return (
      <div className="kpi-strip">
        {kpis.map((k) => (
          <Card key={k.label} className={clsx("kpi-card", `tone-${k.tone}`)} data-kpi={k.label}>
            <div className="kpi-label">{k.label}</div>
            <div className="kpi-value">{k.value}</div>
          </Card>
        ))}
      </div>
    );
  }

  function FilterBar({ filters, total, showing }: { filters: FilterState; total: number; showing: number }) {
    return (
      <div className="filter-bar" data-showing={showing} data-total={total}>
        <input type="search" value={filters.query} placeholder="Filter incidents..." readOnly />
        <div className="pill-row">
          {(["ALL", ...SEVERITIES] as const).map((s) => (
            <Badge key={s} tone={filters.severity === s ? "active" : "muted"} data-sev={s}>
              {s}
            </Badge>
          ))}
        </div>
        <div className="pill-row">
          {(["ALL", ...STATUSES] as const).map((s) => (
            <Badge key={s} tone={filters.status === s ? "active" : "muted"} data-status={s}>
              {s}
            </Badge>
          ))}
        </div>
        <span className="filter-summary">
          Showing {showing} of {total} (sort: {filters.sortBy} {filters.sortDir})
        </span>
      </div>
    );
  }

  function IncidentRow({
    inc,
    selected,
    nowMs,
    query,
  }: {
    inc: Incident;
    selected: boolean;
    nowMs: number;
    query: string;
  }) {
    const tone =
      inc.severity === Severity.SEV1
        ? "danger"
        : inc.severity === Severity.SEV2
        ? "warn"
        : inc.severity === Severity.SEV3
        ? "info"
        : "muted";
    return (
      <tr className={clsx("inc-row", { "is-selected": selected, "is-unacked": !inc.acknowledged })} data-id={inc.id}>
        <td>
          <Badge tone={tone}>{inc.severity}</Badge>
        </td>
        <td className="mono">{inc.key}</td>
        <td>
          <div className="inc-title">
            <RichText text={inc.title} highlight={query} />
          </div>
          <div className="tag-list">
            {inc.tags.map((t) => (
              <Badge key={t} tone="tag">#{t}</Badge>
            ))}
          </div>
        </td>
        <td>{inc.service}</td>
        <td>{inc.owner}</td>
        <td><Badge tone={inc.status}>{inc.status}</Badge></td>
        <td className="num">{fmtUsers(inc.impactUsers)}</td>
        <td className="num">{inc.errorRatePct.toFixed(2)}%</td>
        <td><Sparkline points={inc.metrics} label={`${inc.key} latency`} /></td>
        <td className="age">{fmtAge(nowMs, inc.updatedAtMs)}</td>
      </tr>
    );
  }

  function ServiceRollup({ incidents }: { incidents: Incident[] }) {
    const bySvc = new Map<string, { count: number; sev1: number; risk: number; maxP99: number }>();
    for (const inc of incidents) {
      const prev = bySvc.get(inc.service) ?? { count: 0, sev1: 0, risk: 0, maxP99: 0 };
      prev.count += 1;
      if (inc.severity === Severity.SEV1) prev.sev1 += 1;
      prev.risk += inc.revenueRiskUsd;
      if (inc.latencyP99Ms > prev.maxP99) prev.maxP99 = inc.latencyP99Ms;
      bySvc.set(inc.service, prev);
    }
    const rows = Array.from(bySvc.entries()).sort((a, b) => b[1].risk - a[1].risk);
    return (
      <Card title="Service Health Rollup" subtitle={`${rows.length} services tracked`}>
        <table className="svc-table">
          <thead>
            <tr><th>Service</th><th>Incidents</th><th>SEV1</th><th>Max p99</th><th>Risk</th></tr>
          </thead>
          <tbody>
            {rows.map(([svc, s]) => (
              <tr key={svc}>
                <td>{svc}</td>
                <td>{s.count}</td>
                <td><Badge tone={s.sev1 > 0 ? "danger" : "ok"}>{s.sev1}</Badge></td>
                <td>{s.maxP99}ms</td>
                <td>{fmtUsd(s.risk)}</td>
              </tr>
            ))}
          </tbody>
        </table>
      </Card>
    );
  }

  function IncidentDrawer({
    inc,
    nowMs,
    query,
    formErrors,
  }: {
    inc: Incident | undefined;
    nowMs: number;
    query: string;
    formErrors: Record<string, string>;
  }) {
    if (!inc) return <aside className="drawer empty">Select an incident</aside>;
    return (
      <aside className="drawer" data-selected={inc.id}>
        <Card
          title={`${inc.key}: ${inc.title}`}
          subtitle={`${inc.service} · ${inc.region} · owner @${inc.owner}`}
          actions={<Badge tone={inc.acknowledged ? "ok" : "warn"}>{inc.acknowledged ? "ACKED" : "UNACKED"}</Badge>}
        >
          <dl className="meta-grid">
            <dt>Users Impacted</dt><dd>{String(inc.impactUsers).replace(/\B(?=(\d{3})+(?!\d))/g, ",")}</dd>
            <dt>Revenue Risk</dt><dd>{fmtUsd(inc.revenueRiskUsd)}</dd>
            <dt>p99 Latency</dt><dd>{inc.latencyP99Ms}ms</dd>
            <dt>Error Rate</dt><dd>{inc.errorRatePct.toFixed(2)}%</dd>
          </dl>
          <div className="comments">
            <h4>Timeline ({inc.comments.length})</h4>
            {inc.comments.map((c) => (
              <article key={c.id} className="comment">
                <header>
                  <strong>@{c.author}</strong>
                  <span>{fmtAge(nowMs, c.createdAtMs)}</span>
                  {c.edited ? <em>(edited)</em> : null}
                </header>
                <p><RichText text={c.body} highlight={query} /></p>
              </article>
            ))}
            {formErrors.comment ? <p className="form-err">{formErrors.comment}</p> : null}
          </div>
        </Card>
      </aside>
    );
  }

  function DashboardApp({ state }: { state: DashboardState }) {
    const nowMs = 1760000000000 + state.tick * 1000;
    const filtered = filterAndSort(state.incidents, state.filters);
    const totalPages = Math.max(1, Math.ceil(filtered.length / state.filters.pageSize));
    const page = Math.min(state.filters.page, totalPages);
    const start = (page - 1) * state.filters.pageSize;
    const pageItems = filtered.slice(start, start + state.filters.pageSize);
    const selected = state.incidents.find((i) => i.id === state.filters.selectedId) ?? pageItems[0];

    return (
      <div className={clsx("app-shell", `theme-${state.theme}`)} data-tick={state.tick} data-tab={state.filters.activeTab}>
        <nav className="topbar">
          <span className="brand">OpsPulse</span>
          <div className="tabs">
            {(["overview", "incidents", "services", "audit"] as const).map((t) => (
              <span key={t} className={clsx("tab", { active: state.filters.activeTab === t })}>{t}</span>
            ))}
          </div>
          <span className="audit-count">{state.auditLog.length} events</span>
        </nav>

        <main className="main-grid">
          <KpiStrip incidents={state.incidents} filtered={filtered} />
          <FilterBar filters={state.filters} total={filtered.length} showing={pageItems.length} />

          {state.filters.activeTab === "services" ? (
            <ServiceRollup incidents={filtered} />
          ) : state.filters.activeTab === "audit" ? (
            <Card title="Audit Log" subtitle={`${state.auditLog.length} entries`}>
              <ul className="audit-list">
                {state.auditLog.map((e, i) => (
                  <li key={i}><span>{e.actor}</span> <strong>{e.action}</strong> <code>{e.target}</code></li>
                ))}
              </ul>
            </Card>
          ) : (
            <div className="split-pane">
              <Card title="Incident Queue" subtitle={`Page ${page} / ${totalPages}`}>
                <table className="inc-table">
                  <thead>
                    <tr>
                      <th>Sev</th><th>Key</th><th>Title</th><th>Service</th><th>Owner</th>
                      <th>Status</th><th>Users</th><th>Err%</th><th>Trend</th><th>Updated</th>
                    </tr>
                  </thead>
                  <tbody>
                    {pageItems.map((inc) => (
                      <IncidentRow
                        key={inc.id}
                        inc={inc}
                        selected={selected?.id === inc.id}
                        nowMs={nowMs}
                        query={state.filters.query}
                      />
                    ))}
                  </tbody>
                </table>
              </Card>
              <IncidentDrawer
                inc={selected}
                nowMs={nowMs}
                query={state.filters.query}
                formErrors={state.formErrors}
              />
            </div>
          )}
        </main>
      </div>
    );
  }

  return { DashboardApp };
}
