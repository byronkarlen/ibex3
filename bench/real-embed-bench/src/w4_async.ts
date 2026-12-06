// Realistic Async Agent / Tool Orchestration Workflow (TypeScript)
// Exercises async/await, Promise.all fan-out, multi-round HostPromise resolution,
// microtask draining, and mixed cached Promise.resolve + async host tool calls.

interface UserProfile {
    uid: string;
    tier: number;
    region: string;
    flagged: boolean;
}

interface OrderRow {
    id: number;
    sku: string;
    amount: number;
    priority: number;
}

interface UserPrefs {
    currency: string;
    max_auto_approve: number;
    notify: boolean;
}

interface PlanResult {
    uid: string;
    approved_count: number;
    total_score: number;
    remaining_quota: number;
    status: string;
}

declare function fetchUser(uid: string): Promise<UserProfile>;
declare function fetchOrders(uid: string, limit: number): Promise<OrderRow[]>;
declare function fetchPrefs(uid: string): Promise<UserPrefs>;
declare function checkQuota(uid: string, tier: number): Promise<number>;
declare function riskCheck(sku: string, amount: number): Promise<number>;

const RISK_CACHE: Record<string, number> = {
    "sku-basic": 0.05,
    "sku-pro": 0.12,
};

async function scoreOrder(order: OrderRow, prefs: UserPrefs): Promise<number> {
    const cached = RISK_CACHE[order.sku];
    const risk = cached !== undefined
        ? await Promise.resolve(cached)
        : await riskCheck(order.sku, order.amount);
    const base = order.amount * (1.0 - risk);
    return order.amount <= prefs.max_auto_approve ? base * 1.1 : base * 0.85;
}

async function runWorkflow(uid: string): Promise<PlanResult> {
    // Round 1: fetch user identity
    const user = await fetchUser(uid);
    if (user.flagged) {
        const blocked: PlanResult = {
            uid: user.uid,
            approved_count: 0,
            total_score: 0,
            remaining_quota: 0,
            status: "blocked",
        };
        (globalThis as any).__lastPlan = blocked;
        return blocked;
    }

    // Round 2: parallel fan-out via Promise.all across 3 async host tools
    const [orders, prefs, quota] = await Promise.all([
        fetchOrders(user.uid, 4),
        fetchPrefs(user.uid),
        checkQuota(user.uid, user.tier),
    ]);

    // Round 3: async per-order scoring (mix of Promise.resolve cache hits & async riskCheck calls)
    const scores = await Promise.all([
        scoreOrder(orders[0], prefs),
        scoreOrder(orders[1], prefs),
        scoreOrder(orders[2], prefs),
        scoreOrder(orders[3], prefs),
    ]);

    let total = 0;
    let approved = 0;
    for (let i = 0; i < scores.length; i++) {
        total += scores[i];
        if (orders[i].amount <= prefs.max_auto_approve && scores[i] > 10.0) {
            approved += 1;
        }
    }

    const res: PlanResult = {
        uid: user.uid,
        approved_count: approved,
        total_score: Math.round(total * 100) / 100,
        remaining_quota: quota - approved,
        status: approved > 0 ? "approved" : "review",
    };
    (globalThis as any).__lastPlan = res;
    return res;
}

(globalThis as any).runWorkflow = runWorkflow;
