// Realistic Game / Simulation / ECS Frame Script (TypeScript)
// Processes 2,000 packed binary entities (32B each via DataView) + structured events,
// issuing ~3,450 chatty host calls/frame (setVel, emitDraw, damage, lookupCost, playSound).

interface GameEvent {
    kind: string;
    entity_id: number;
    x: number;
    y: number;
    power: number;
}

interface FrameSummary {
    active_count: number;
    draws_emitted: number;
    damages_dealt: number;
    top_entity_id: number;
    total_energy: number;
}

declare function setVel(id: number, vx: number, vy: number): void;
declare function emitDraw(sprite: string, x: number, y: number): void;
declare function damage(id: number, amount: number): number;
declare function lookupCost(ability: string): number | undefined;
declare function playSound(clip: string, vol: number): void;

const SPRITES = ["hero_idle", "goblin_run", "archer_aim", "boss_rage"];
const ABILITIES = ["slash", "fireball", "dash", "shield"];

function tickFrame(entitiesU8: Uint8Array, count: number, dt: number, events: GameEvent[]): FrameSummary {
    const dv = new DataView(entitiesU8.buffer, entitiesU8.byteOffset, entitiesU8.byteLength);

    // 1. Handle per-frame gameplay events (pushed via serde::to_js)
    let targetX = 500.0;
    let targetY = 300.0;
    let damagesDealt = 0;
    for (let i = 0; i < events.length; i++) {
        const ev = events[i];
        if (ev.kind === "move_target") {
            targetX = ev.x;
            targetY = ev.y;
        } else if (ev.kind === "aoe_blast") {
            const cost = lookupCost("fireball") ?? 10;
            if (ev.power >= cost) {
                playSound("explosion_lg", 0.85);
                damage(ev.entity_id, ev.power * 0.5);
                damagesDealt += 1;
            }
        } else if (ev.kind === "spawn_wave") {
            playSound("horn_war", 0.6);
        }
    }

    // 2. Main entity simulation loop over 2,000 packed 32-byte records:
    //    [0..4]: id (u32), [4..8]: kind (u32), [8..12]: x (f32), [12..16]: y (f32),
    //    [16..20]: vx (f32), [20..24]: vy (f32), [24..28]: hp (f32), [28..32]: flags (u32)
    let activeCount = 0;
    let drawsEmitted = 0;
    let topEntityId = 0;
    let bestHp = -1.0;
    let totalEnergy = 0.0;

    for (let i = 0; i < count; i++) {
        const off = i * 32;
        const flags = dv.getUint32(off + 28, true);
        if ((flags & 1) === 0) continue; // inactive

        const id = dv.getUint32(off, true);
        const kind = dv.getUint32(off + 4, true);
        const x = dv.getFloat32(off + 8, true);
        const y = dv.getFloat32(off + 12, true);
        let vx = dv.getFloat32(off + 16, true);
        let vy = dv.getFloat32(off + 20, true);
        const hp = dv.getFloat32(off + 24, true);

        activeCount += 1;
        if (hp > bestHp) {
            bestHp = hp;
            topEntityId = id;
        }

        // Steering toward target
        const dx = targetX - x;
        const dy = targetY - y;
        const distSq = dx * dx + dy * dy + 1.0;
        const inv = 1.0 / Math.sqrt(distSq);
        vx = vx * 0.92 + dx * inv * 120.0 * dt;
        vy = vy * 0.92 + dy * inv * 120.0 * dt;
        setVel(id, vx, vy);
        totalEnergy += vx * vx + vy * vy;

        // Visible entities emit draw commands
        if ((flags & 2) !== 0) {
            emitDraw(SPRITES[kind & 3], x + vx * dt, y + vy * dt);
            drawsEmitted += 1;
        }

        // Combat check for nearby enemies
        if (distSq < 40000.0 && (kind & 3) !== 0) {
            const cost = lookupCost(ABILITIES[kind & 3]) ?? 5.0;
            if (hp > cost) {
                const rem = damage(id, 4.5);
                damagesDealt += 1;
                if (rem <= 0.0) {
                    playSound("defeat_pop", 0.4);
                }
            }
        }
    }

    return {
        active_count: activeCount,
        draws_emitted: drawsEmitted,
        damages_dealt: damagesDealt,
        top_entity_id: topEntityId,
        total_energy: totalEnergy,
    };
}

(globalThis as any).tickFrame = tickFrame;
