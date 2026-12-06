// Realistic Web Core + JSON API Pipeline (TypeScript)
// Exercises TextDecoder, URL + URLSearchParams, Headers, JSON.parse,
// object transformation, JSON.stringify, and TextEncoder.

interface ApiItem {
    id: number;
    kind: string;
    title: string;
    score: number;
    active: boolean;
    tags: string[];
    meta: { region: string; version: number };
}

interface ApiPayload {
    request_id: string;
    tenant: string;
    items: ApiItem[];
}

const DECODER = new TextDecoder();
const ENCODER = new TextEncoder();

function handleApiCall(urlStr: string, authHeader: string, reqBytes: Uint8Array): Uint8Array {
    // 1. Parse URL + query parameters
    const url = new URL(urlStr);
    const minScoreStr = url.searchParams.get("min_score");
    const minScore = minScoreStr !== null ? Number(minScoreStr) : 0;
    const regionFilter = url.searchParams.get("region");

    // 2. Build canonical response query string & timestamp via Web Core APIs
    const tStart = performance.now();
    const outParams = new URLSearchParams();
    outParams.set("host", url.hostname);
    outParams.set("min_score", String(minScore));
    if (regionFilter !== null) outParams.set("region", regionFilter);
    const hasAuth = authHeader.indexOf("Bearer ") === 0;
    const queryStr = outParams.toString();

    // 3. Decode UTF-8 request body & JSON.parse
    const jsonText = DECODER.decode(reqBytes);
    const payload = JSON.parse(jsonText) as ApiPayload;

    // 4. Filter & enrich items
    const kept: Array<{ id: number; title: string; score: number; region: string; tag_count: number }> = [];
    let scoreSum = 0;
    for (let i = 0; i < payload.items.length; i++) {
        const it = payload.items[i];
        if (!it.active || it.score < minScore) continue;
        if (regionFilter !== null && it.meta.region !== regionFilter) continue;
        scoreSum += it.score;
        kept.push({
            id: it.id,
            title: it.title,
            score: it.score,
            region: it.meta.region,
            tag_count: it.tags.length,
        });
    }

    // 5. Serialize JSON response & UTF-8 encode via TextEncoder
    const outJson = JSON.stringify({
        ok: hasAuth,
        request_id: payload.request_id,
        tenant: payload.tenant,
        host: url.hostname,
        path: url.pathname,
        query: queryStr,
        elapsed_ms: performance.now() - tStart,
        count: kept.length,
        avg_score: kept.length > 0 ? Math.round((scoreSum / kept.length) * 100) / 100 : 0,
        items: kept,
    });
    return ENCODER.encode(outJson);
}

(globalThis as any).handleApiCall = handleApiCall;
