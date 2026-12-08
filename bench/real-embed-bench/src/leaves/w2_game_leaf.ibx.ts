// Migration #1: Realistic Game / ECS Frame Tick (`bench/real-embed-bench/src/w2_game.ts`).
// Processes 2,000 packed 32-byte binary entities via zero-copy `StructView<EntityRec>` +
// `ViewBundle<GameTickViews>` and returns a flat `Value<FrameStepResult>` over SEAM ABI v3.

type EntityRec = Value<{
  readonly id: u32;
  readonly kind: u32;
  readonly x: f64;
  readonly y: f64;
  readonly vx: f64;
  readonly vy: f64;
  readonly hp: f64;
  readonly flags: u32;
}>;

const ENTITY_LAYOUT = [
  ["id", "u32"],
  ["kind", "u32"],
  ["x", "f32"],
  ["y", "f32"],
  ["vx", "f32"],
  ["vy", "f32"],
  ["hp", "f32"],
  ["flags", "u32"],
] as const;

type GameTickViews = ViewBundle<{
  readonly entities: In<Uint8Array>;
  readonly abilityCosts: In<Float64Array>;
  readonly hostHps: InOut<Float32Array>;
  readonly outVelId: Out<Uint32Array>;
  readonly outVelX: Out<Float32Array>;
  readonly outVelY: Out<Float32Array>;
  readonly outDrawSprite: Out<Uint16Array>;
  readonly outDrawX: Out<Float32Array>;
  readonly outDrawY: Out<Float32Array>;
}>;

type FrameStepResult = Value<{
  readonly active_count: u32;
  readonly draws_emitted: u32;
  readonly damages_dealt: u32;
  readonly top_entity_id: u32;
  readonly total_energy: f64;
  readonly sounds_delta: u32;
}>;

export function simStepEntities(
  views: GameTickViews,
  dt: f64,
  targetX: f64,
  targetY: f64,
): FrameStepResult {
  certify("no-alloc", "bounds-eliminated", "no-trap", "terminates", "bit-exact");
  requires((views.entities.length & 31) === 0 && views.abilityCosts.length >= 4);
  const ents = openStructView<EntityRec>(views.entities, ENTITY_LAYOUT);
  if (
    ents.length > views.outVelId.length ||
    ents.length > views.outVelX.length ||
    ents.length > views.outVelY.length ||
    ents.length > views.outDrawSprite.length ||
    ents.length > views.outDrawX.length ||
    ents.length > views.outDrawY.length
  ) {
    return {
      active_count: u32(0),
      draws_emitted: u32(0),
      damages_dealt: u32(0),
      top_entity_id: u32(0),
      total_energy: 0.0,
      sounds_delta: u32(0),
    };
  }

  let activeCount: i32 = 0;
  let drawsEmitted: i32 = 0;
  let damagesDealt: i32 = 0;
  let soundsDelta: i32 = 0;
  let topEntityId: u32 = u32(0);
  let bestHp: f64 = -1.0;
  let totalEnergy: f64 = 0.0;

  for (let i: i32 = 0; i < ents.length; i++) {
    invariant(
      activeCount >= 0 &&
        activeCount <= i &&
        drawsEmitted >= 0 &&
        drawsEmitted <= i,
    );
    const flags: i32 = i32Wrap(ents[i].flags);
    if ((flags & 1) === 0) continue;

    const id: u32 = ents[i].id;
    const kind: u32 = ents[i].kind;
    const x: f64 = ents[i].x;
    const y: f64 = ents[i].y;
    let vx: f64 = ents[i].vx;
    let vy: f64 = ents[i].vy;
    const hp: f64 = ents[i].hp;

    if (hp > bestHp) {
      bestHp = hp;
      topEntityId = id;
    }

    // Steering toward target
    const dx: f64 = targetX - x;
    const dy: f64 = targetY - y;
    const distSq: f64 = dx * dx + dy * dy + 1.0;
    const inv: f64 = 1.0 / Math.sqrt(distSq);
    vx = vx * 0.92 + dx * inv * 120.0 * dt;
    vy = vy * 0.92 + dy * inv * 120.0 * dt;

    views.outVelId[activeCount] = id;
    views.outVelX[activeCount] = vx;
    views.outVelY[activeCount] = vy;
    activeCount = (activeCount + 1) | 0;
    totalEnergy += vx * vx + vy * vy;

    // Visible entities emit draw commands
    if ((flags & 2) !== 0) {
      views.outDrawSprite[drawsEmitted] = i32Wrap(kind) & 3;
      views.outDrawX[drawsEmitted] = x + vx * dt;
      views.outDrawY[drawsEmitted] = y + vy * dt;
      drawsEmitted = (drawsEmitted + 1) | 0;
    }

    // Combat check for nearby enemies
    const abIdx: i32 = i32Wrap(kind) & 3;
    if (distSq < 40000.0 && abIdx > 0) {
      const cost: f64 = views.abilityCosts[abIdx];
      if (hp > cost) {
        const idIdx: i32 = i32Wrap(id);
        const hpsLen: i32 = views.hostHps.length;
        if (id < u32(hpsLen) && idIdx >= 0 && idIdx < hpsLen) {
          const rem: f64 = views.hostHps[idIdx] - 4.5;
          if (rem <= 0.0) {
            views.hostHps[idIdx] = 120.0;
            soundsDelta = (soundsDelta + 1) | 0;
          } else {
            views.hostHps[idIdx] = rem;
          }
        }
        damagesDealt = (damagesDealt + 1) | 0;
      }
    }
  }

  return {
    active_count: u32(activeCount),
    draws_emitted: u32(drawsEmitted),
    damages_dealt: u32(damagesDealt),
    top_entity_id: topEntityId,
    total_energy: totalEnergy,
    sounds_delta: u32(soundsDelta),
  };
}
