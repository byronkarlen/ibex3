// Realistic Streaming Log / Telemetry Event Transform Pipeline (TypeScript)
// Ingests batches of 1,000 heterogeneous events (optional error_code), filters,
// enriches via host lookups, redacts tokens, and returns enriched records to Rust.

interface RawEvent {
    ts: number;
    service: string;
    level: string;
    status: number;
    latency_ms: number;
    region: string;
    user_id: string;
    path: string;
    error_code?: string;
}

interface EnrichedEvent {
    ts: number;
    service: string;
    tier: number;
    status: number;
    latency_ms: number;
    region_name: string;
    clean_path: string;
    is_slow: boolean;
    severity: number;
}

declare function isBlockedUser(uid: string): boolean;
declare function serviceTier(svc: string): number | undefined;
declare function recordAlert(svc: string, severity: number): void;
declare function lookupRegionName(code: string): string;

const TOKEN_RE = /token=[a-zA-Z0-9_-]+/;

function transformBatch(events: RawEvent[]): EnrichedEvent[] {
    const out: EnrichedEvent[] = [];
    for (let i = 0; i < events.length; i++) {
        const ev = events[i];

        // Drop debug chatter and blocked abusive users
        if (ev.level === "DEBUG") continue;
        if (isBlockedUser(ev.user_id)) continue;

        const tier = serviceTier(ev.service) ?? 3;
        const isSlow = ev.latency_ms > 250.0;
        let severity = 1;
        if (ev.status >= 500 || ev.error_code !== undefined) {
            severity = tier === 1 ? 5 : 3;
            recordAlert(ev.service, severity);
        } else if (isSlow) {
            severity = 2;
        }

        // String-returning host enrichment lookup + regex PII redaction
        const regionName = lookupRegionName(ev.region);
        const cleanPath = ev.path.indexOf("token=") >= 0
            ? ev.path.replace(TOKEN_RE, "token=[REDACTED]")
            : ev.path;

        out.push({
            ts: ev.ts,
            service: ev.service,
            tier: tier,
            status: ev.status,
            latency_ms: ev.latency_ms,
            region_name: regionName,
            clean_path: cleanPath,
            is_slow: isSlow,
            severity: severity,
        });
    }
    return out;
}

(globalThis as any).transformBatch = transformBatch;
