// Realistic Edge HTTP Proxy / WAF / Multi-Tenant Request Middleware (TypeScript)

interface HttpRequest {
    method: string;
    path: string;
    client_ip: string;
    tenant_id: string;
    user_agent: string;
    content_type: string;
    auth_token: string | null;
}

interface ProxyDecision {
    action: string;
    status: number;
    rewrite_path: string;
    upstream: string;
    body_hash: number;
    cache_ttl: number;
}

declare function rateLimit(key: string, cost: number): boolean;
declare function logMetric(name: string, val: number): void;
declare function hashBody(body: Uint8Array): number;
declare function kvGet(key: string): string | undefined;

const SQLI_RE = /(?:'|--|;|\b(?:union|select|drop|insert)\b)/i;
const BOT_RE = /(?:curl|python-requests|scrapy|bot)/i;

function handleRequest(req: HttpRequest, body: Uint8Array): ProxyDecision {
    // 1. WAF inspection on path & User-Agent
    if (SQLI_RE.test(req.path)) {
        logMetric("waf.sqli_block", 1);
        return {
            action: "block",
            status: 403,
            rewrite_path: req.path,
            upstream: "",
            body_hash: 0,
            cache_ttl: 0,
        };
    }

    // 2. Per-IP + tenant rate limiting (chatty fast host call)
    const rlKey = req.tenant_id + ":" + req.client_ip;
    const cost = req.method === "POST" ? 3 : 1;
    if (!rateLimit(rlKey, cost)) {
        logMetric("ratelimit.reject", 1);
        return {
            action: "rate_limited",
            status: 429,
            rewrite_path: req.path,
            upstream: "",
            body_hash: 0,
            cache_ttl: 0,
        };
    }

    // 3. Tenant routing lookup (string-returning host KV call)
    const route = kvGet("route:" + req.tenant_id) ?? "default-origin";
    const isBot = BOT_RE.test(req.user_agent);

    // 4. Zero-copy binary body hashing (SharedBytes Uint8Array -> &[u8] fast leaf)
    let bodyHash = 0;
    if (body.byteLength > 0) {
        bodyHash = hashBody(body);
    }

    // 5. Path rewriting & caching policy
    let rewritePath = req.path;
    let cacheTtl = 0;
    if (req.path.startsWith("/api/v1/")) {
        rewritePath = "/internal/" + req.path.slice(8);
        cacheTtl = req.method === "GET" && !req.auth_token ? 60 : 0;
    } else if (req.path.startsWith("/static/")) {
        cacheTtl = 3600;
    }

    logMetric("proxy.allow", isBot ? 2 : 1);
    logMetric("proxy.body_bytes", body.byteLength);

    return {
        action: "forward",
        status: 200,
        rewrite_path: rewritePath,
        upstream: route,
        body_hash: bodyHash,
        cache_ttl: cacheTtl,
    };
}

(globalThis as any).handleRequest = handleRequest;
