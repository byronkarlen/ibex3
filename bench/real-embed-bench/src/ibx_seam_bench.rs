//! Live Release benchmarks for Migration #1 (W2 Game/ECS via `StructView` + `ViewBundle` + SEAM v3)
//! and Migration #2 (W4 Async Agent Orchestration via `v0.17` `function*` sans-I/O + checkpoint/restore).

use crate::Stats;
use ibex_compile::{CompileOptions, compile_source};
use ibex_seam::serde_bridge::{from_js, to_js};
use ibex_seam::{BufferOwnership, DetachedBufferScope, SharedBytes};
use ibex_value::Value;
use ibex_vm::{Vm, VmConfig};
use serde::{Deserialize, Serialize};
use std::hint::black_box;
use std::time::Instant;

pub mod leaves {
    include!(concat!(env!("OUT_DIR"), "/ibx_leaves/leaves_seam.rs"));
}

const W2_LEAF_JS: &str =
    include_str!(concat!(env!("OUT_DIR"), "/ibx_leaves/w2_game_leaf.seam.script.js"));
const W4_LEAF_JS: &str =
    include_str!(concat!(env!("OUT_DIR"), "/ibx_leaves/w4_workflow_leaf.seam.script.js"));

pub fn run_script(vm: &mut Vm, name: &str, code: &str) -> Value {
    let ibc = compile_source(
        code,
        &CompileOptions {
            is_typescript: false,
            is_script: true,
            filename: name.into(),
            ..CompileOptions::default()
        },
    )
    .unwrap_or_else(|e| panic!("compile {name} failed: {e:?}"));
    vm.run_module(ibc)
        .unwrap_or_else(|e| panic!("run {name} failed: {e:?}"))
}

// ===========================================================================
// MIGRATION #1: WORKLOAD 2 — Game/ECS Frame Loop (`.ibx.ts` StructView + ViewBundle + SEAM v3)
// ===========================================================================

#[derive(Serialize)]
struct GameEvent {
    kind: String,
    entity_id: u32,
    x: f64,
    y: f64,
    power: f64,
}

#[derive(Deserialize, Debug, Clone)]
pub struct W2ParitySummary {
    pub active_count: u32,
    pub draws_emitted: u32,
    pub damages_dealt: u32,
    pub top_entity_id: u32,
    pub total_energy: f64,
    pub sounds_delta: u32,
}

pub fn run_workload_2_ibx() -> (W2ParitySummary, u64, (f32, f32)) {
    const N_ENTITIES: usize = 2_000;
    const N_WARM: usize = 30;
    const N_FRAMES: usize = 400;

    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 64 * 1024 * 1024,
        fuel_budget: u64::MAX,
        ..VmConfig::default()
    })
    .unwrap();
    vm.lockdown_intrinsics();
    leaves::w2_game_leaf_seam::install_leaf(&mut vm).expect("install w2_game_leaf");

    let driver_js = format!(
        r#"
const {{ simStepEntities }} = (() => {{
{W2_LEAF_JS}
return {{ simStepEntities }};
}})();

const ABILITY_COSTS = new Float64Array([5.0, 15.0, 8.0, 10.0]);
const HOST_HPS = new Float32Array({N_ENTITIES});
for (let i = 0; i < {N_ENTITIES}; i++) HOST_HPS[i] = 120.0;
const OUT_VEL_ID = new Uint32Array({N_ENTITIES});
const OUT_VEL_X = new Float32Array({N_ENTITIES});
const OUT_VEL_Y = new Float32Array({N_ENTITIES});
const OUT_DRAW_SPRITE = new Uint16Array({N_ENTITIES});
const OUT_DRAW_X = new Float32Array({N_ENTITIES});
const OUT_DRAW_Y = new Float32Array({N_ENTITIES});

// Verify native SEAM v3 dispatch is live (never silently declines to fallback!).
const __w2Ns = globalThis["__ibx_leaf$w2_game_leaf"];
if (!__w2Ns || typeof __w2Ns.fns.simStepEntities !== "function") {{
    throw new Error("w2_game_leaf native binding missing!");
}}

function tickFrameIbx(entitiesU8, dt, events) {{
    let targetX = 500.0;
    let targetY = 300.0;
    let evDamages = 0;
    let evSounds = 0;
    for (let i = 0; i < events.length; i++) {{
        const ev = events[i];
        if (ev.kind === "move_target") {{
            targetX = ev.x;
            targetY = ev.y;
        }} else if (ev.kind === "aoe_blast") {{
            const cost = ABILITY_COSTS[1]; // fireball = 15.0
            if (ev.power >= cost) {{
                evSounds += 1;
                const idx = ev.entity_id | 0;
                if (idx >= 0 && idx < HOST_HPS.length) {{
                    const rem = HOST_HPS[idx] - ev.power * 0.5;
                    HOST_HPS[idx] = rem <= 0.0 ? 120.0 : rem;
                }}
                evDamages += 1;
            }}
        }} else if (ev.kind === "spawn_wave") {{
            evSounds += 1;
        }}
    }}

    const step = simStepEntities(
        {{
            entities: entitiesU8,
            abilityCosts: ABILITY_COSTS,
            hostHps: HOST_HPS,
            outVelId: OUT_VEL_ID,
            outVelX: OUT_VEL_X,
            outVelY: OUT_VEL_Y,
            outDrawSprite: OUT_DRAW_SPRITE,
            outDrawX: OUT_DRAW_X,
            outDrawY: OUT_DRAW_Y,
        }},
        dt,
        targetX,
        targetY,
    );
    return {{
        active_count: step.active_count,
        draws_emitted: step.draws_emitted,
        damages_dealt: step.damages_dealt + evDamages,
        top_entity_id: step.top_entity_id,
        total_energy: step.total_energy,
        sounds_delta: step.sounds_delta + evSounds,
    }};
}}

globalThis.tickFrameIbx = tickFrameIbx;
globalThis.__w2_outVelId = OUT_VEL_ID;
globalThis.__w2_outVelX = OUT_VEL_X;
globalThis.__w2_outVelY = OUT_VEL_Y;
globalThis.__w2_outDrawSprite = OUT_DRAW_SPRITE;
globalThis.__w2_outDrawX = OUT_DRAW_X;
globalThis.__w2_outDrawY = OUT_DRAW_Y;
globalThis.__w2_hostHps = HOST_HPS;
"#
    );
    run_script(&mut vm, "w2_ibx_driver.js", &driver_js);

    let tick_fn = vm.get_global("tickFrameIbx");
    let r_tick = vm.push_root(tick_fn);
    let v_vid = vm.get_global("__w2_outVelId");
    let r_vid = vm.push_root(v_vid);
    let v_vx = vm.get_global("__w2_outVelX");
    let r_vx = vm.push_root(v_vx);
    let v_vy = vm.get_global("__w2_outVelY");
    let r_vy = vm.push_root(v_vy);
    let v_ds = vm.get_global("__w2_outDrawSprite");
    let r_ds = vm.push_root(v_ds);
    let v_dx = vm.get_global("__w2_outDrawX");
    let r_dx = vm.push_root(v_dx);
    let v_dy = vm.get_global("__w2_outDrawY");
    let r_dy = vm.push_root(v_dy);

    // Exact same 2,000 packed 32-byte entities and 15 events as baseline `run_workload_2`.
    let mut entity_buf = vec![0u8; N_ENTITIES * 32];
    for i in 0..N_ENTITIES {
        let o = i * 32;
        let active = (i % 10) != 0;
        let visible = (i % 2) == 0;
        let flags: u32 = u32::from(active) | (u32::from(visible) << 1);
        let x = ((i * 37) % 1000) as f32;
        let y = ((i * 53) % 600) as f32;
        entity_buf[o..o + 4].copy_from_slice(&(i as u32).to_le_bytes());
        entity_buf[o + 4..o + 8].copy_from_slice(&((i as u32) & 3).to_le_bytes());
        entity_buf[o + 8..o + 12].copy_from_slice(&x.to_le_bytes());
        entity_buf[o + 12..o + 16].copy_from_slice(&y.to_le_bytes());
        entity_buf[o + 16..o + 20].copy_from_slice(&1.0f32.to_le_bytes());
        entity_buf[o + 20..o + 24].copy_from_slice(&(-0.5f32).to_le_bytes());
        entity_buf[o + 24..o + 28].copy_from_slice(&(100.0f32 + (i % 50) as f32).to_le_bytes());
        entity_buf[o + 28..o + 32].copy_from_slice(&flags.to_le_bytes());
    }
    let entities_shared = SharedBytes::from_vec(entity_buf);

    let events: Vec<GameEvent> = (0..15)
        .map(|i| GameEvent {
            kind: match i % 3 {
                0 => "move_target",
                1 => "aoe_blast",
                _ => "spawn_wave",
            }
            .into(),
            entity_id: (i * 17) as u32,
            x: 400.0 + (i as f64) * 15.0,
            y: 250.0 + (i as f64) * 10.0,
            power: 25.0,
        })
        .collect();

    // Host state drained every single frame (100% identical side effects to baseline `SimHostState`!).
    let mut host_vels: Vec<(f32, f32)> = vec![(0.0, 0.0); N_ENTITIES];
    let mut host_draws: Vec<(u16, f32, f32)> = Vec::with_capacity(2048);
    let mut sounds_played: u64 = 0;

    let mut st_push = Stats::new(N_FRAMES);
    let mut st_exec = Stats::new(N_FRAMES);
    let mut st_drain = Stats::new(N_FRAMES);
    let mut st_total = Stats::new(N_FRAMES);

    let mut gc_minor_0 = 0u64;
    let mut gc_major_0 = 0u64;
    let mut slow_0 = 0u64;
    let mut last_summary: Option<W2ParitySummary> = None;

    for frame in 0..(N_WARM + N_FRAMES) {
        if frame == N_WARM {
            gc_minor_0 = vm.heap.minor_gcs;
            gc_major_0 = vm.heap.major_gcs;
            slow_0 = vm.slow_call_cnt;
        }
        host_draws.clear();
        let t_start = Instant::now();

        let t1 = Instant::now();
        let ev_js = to_js(&mut vm, &events).unwrap();
        let r_ev = vm.push_root(ev_js);
        let mut scope = DetachedBufferScope::new(&mut vm);
        let ent_js = entities_shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        let d_push = t1.elapsed().as_secs_f64() * 1e6;

        let t2 = Instant::now();
        let fn_live = scope.vm().root_at(r_tick);
        let ev_live = scope.vm().root_at(r_ev);
        let out_js = scope
            .vm()
            .call_value(
                fn_live,
                Value::UNDEFINED,
                &[ent_js, Value::from_f64(1.0 / 60.0), ev_live],
            )
            .unwrap();
        let d_exec = t2.elapsed().as_secs_f64() * 1e6;

        let t3 = Instant::now();
        let sum: W2ParitySummary = from_js(scope.vm_ref(), out_js).unwrap();
        drop(scope);
        vm.pop_roots(r_ev);

        // Zero-copy host drain of batched velocity & draw command buffers into Rust host state.
        let n_vel = sum.active_count as usize;
        let n_drw = sum.draws_emitted as usize;
        let b_vid = ibex_seam::views::as_bytes(&vm, vm.root_at(r_vid)).unwrap();
        let b_vx = ibex_seam::views::as_bytes(&vm, vm.root_at(r_vx)).unwrap();
        let b_vy = ibex_seam::views::as_bytes(&vm, vm.root_at(r_vy)).unwrap();
        for k in 0..n_vel {
            let o = k * 4;
            let id = u32::from_le_bytes(b_vid[o..o + 4].try_into().unwrap()) as usize;
            let vx = f32::from_le_bytes(b_vx[o..o + 4].try_into().unwrap());
            let vy = f32::from_le_bytes(b_vy[o..o + 4].try_into().unwrap());
            if id < host_vels.len() {
                host_vels[id] = (vx, vy);
            }
        }
        let b_ds = ibex_seam::views::as_bytes(&vm, vm.root_at(r_ds)).unwrap();
        let b_dx = ibex_seam::views::as_bytes(&vm, vm.root_at(r_dx)).unwrap();
        let b_dy = ibex_seam::views::as_bytes(&vm, vm.root_at(r_dy)).unwrap();
        for k in 0..n_drw {
            let sid = u16::from_le_bytes(b_ds[k * 2..k * 2 + 2].try_into().unwrap());
            let dx = f32::from_le_bytes(b_dx[k * 4..k * 4 + 4].try_into().unwrap());
            let dy = f32::from_le_bytes(b_dy[k * 4..k * 4 + 4].try_into().unwrap());
            host_draws.push((sid, dx, dy));
        }
        sounds_played += sum.sounds_delta as u64;
        black_box((&host_vels[1], host_draws.len(), sounds_played));
        let d_drain = t3.elapsed().as_secs_f64() * 1e6;
        let d_tot = t_start.elapsed().as_secs_f64() * 1e6;

        last_summary = Some(sum);
        if frame >= N_WARM {
            st_push.push(d_push);
            st_exec.push(d_exec);
            st_drain.push(d_drain);
            st_total.push(d_tot);
        }
    }
    vm.pop_roots(r_tick);

    let (m_tot, p50, p95, p99, max) = st_total.summary();
    let (m_psh, ..) = st_push.summary();
    let (m_exe, ..) = st_exec.summary();
    let (m_drn, ..) = st_drain.summary();
    let sum = last_summary.unwrap();
    println!(
        "\n=== WORKLOAD 2: Game/ECS Frame Loop (.ibx.ts SEAM v3 T0, {N_FRAMES} frames x {N_ENTITIES} entities, draws={}/fr, dmgs={}/fr) ===",
        sum.draws_emitted, sum.damages_dealt
    );
    println!(
        "  Total/fr:  mean={m_tot:6.2} us | p50={p50:6.2} us | p95={p95:6.2} us | p99={p99:6.2} us | max={max:7.2} us | {:.3}% of 16.6ms budget",
        m_tot * 100.0 / 16_667.0
    );
    println!(
        "  Breakdown: push_fr={m_psh:5.2} us ({:4.1}%) | seam_tick={m_exe:5.2} us ({:4.1}%) | pull+drain={m_drn:5.2} us ({:4.1}%)",
        m_psh * 100.0 / m_tot,
        m_exe * 100.0 / m_tot,
        m_drn * 100.0 / m_tot,
    );
    println!(
        "  Runtime:   minor_gcs={} | major_gcs={} | slow_calls={} ({:.1}/fr) | sounds={}",
        vm.heap.minor_gcs - gc_minor_0,
        vm.heap.major_gcs - gc_major_0,
        vm.slow_call_cnt - slow_0,
        (vm.slow_call_cnt - slow_0) as f64 / N_FRAMES as f64,
        sounds_played
    );
    (sum, sounds_played, host_vels[1])
}

// ===========================================================================
// MIGRATION #2: WORKLOAD 4 — Async Agent Orchestration (`.ibx.ts` v0.17 `function*` + Checkpoint)
// ===========================================================================

#[derive(Deserialize, Debug)]
struct W4StepJs {
    status: i32,
    y_op: i32,
    y_arg0: i32,
    y_arg1: i32,
    y_amount: f64,
    r_approved_count: u32,
    r_total_score: f64,
    r_remaining_quota: i32,
    r_status_code: i32,
}

fn fill_round2_orders(buf: &mut [u8; 64]) {
    // 4 orders matching `w4_w5.rs`: skus = [0:"sku-basic", 1:"sku-enterprise", 2:"sku-pro", 3:"sku-custom"]
    // amounts = 45.0 + k * 35.0 => [45.0, 80.0, 115.0, 150.0]
    for k in 0..4usize {
        let o = k * 16;
        let sku_id = k as u32;
        let prio = (k % 3) as u32;
        let amount = 45.0 + (k as f64) * 35.0;
        buf[o..o + 4].copy_from_slice(&sku_id.to_le_bytes());
        buf[o + 4..o + 8].copy_from_slice(&prio.to_le_bytes());
        buf[o + 8..o + 16].copy_from_slice(&amount.to_le_bytes());
    }
}

pub fn run_workload_4_ibx() -> (u64, f64) {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    vm.lockdown_intrinsics();
    leaves::w4_workflow_leaf_seam::install_leaf(&mut vm).expect("install w4_workflow_leaf");

    let driver_js = format!(
        r#"
const {{ runWorkflowSm_start, runWorkflowSm_next, runWorkflowSm_FRAME_BYTES }} = (() => {{
{W4_LEAF_JS}
return {{ runWorkflowSm_start, runWorkflowSm_next, runWorkflowSm_FRAME_BYTES }};
}})();

const __w4Ns = globalThis["__ibx_leaf$w4_workflow_leaf"];
if (!__w4Ns || typeof __w4Ns.fns.runWorkflowSm_start !== "function") {{
    throw new Error("w4_workflow_leaf native binding missing!");
}}

const W4_FRAME = new Uint8Array(runWorkflowSm_FRAME_BYTES);
const W4_REPLY = {{ flagged: 0, tier: 0, quota: 0, valF64: 0.0 }};

function w4Start(uidNum, ordersBuf) {{
    return runWorkflowSm_start(W4_FRAME, ordersBuf, uidNum);
}}
function w4Next(flagged, tier, quota, valF64, ordersBuf) {{
    W4_REPLY.flagged = flagged;
    W4_REPLY.tier = tier;
    W4_REPLY.quota = quota;
    W4_REPLY.valF64 = valF64;
    return runWorkflowSm_next(W4_FRAME, W4_REPLY, ordersBuf);
}}
function w4RestoreFrame(srcBytes) {{
    W4_FRAME.set(srcBytes);
}}

globalThis.w4Start = w4Start;
globalThis.w4Next = w4Next;
globalThis.w4RestoreFrame = w4RestoreFrame;
globalThis.__w4_frame = W4_FRAME;
globalThis.__w4_frame_bytes = runWorkflowSm_FRAME_BYTES;
"#
    );
    run_script(&mut vm, "w4_ibx_driver.js", &driver_js);

    let v_start = vm.get_global("w4Start");
    let r_start = vm.push_root(v_start);
    let v_next = vm.get_global("w4Next");
    let r_next = vm.push_root(v_next);
    let frame_bytes = vm.get_global("__w4_frame_bytes").as_f64().unwrap() as usize;

    const WARMUP: usize = 30;
    const N_TURNS: usize = 500;
    let mut tot = Stats::new(N_TURNS);
    let mut gc_minor_0 = 0;
    let mut gc_major_0 = 0;
    let mut slow_0 = 0;
    let mut approved_total = 0u64;
    let mut score_sum = 0.0f64;

    let mut orders_raw = [0u8; 64];
    fill_round2_orders(&mut orders_raw);
    let orders_shared = SharedBytes::from_vec(orders_raw.to_vec());

    for turn in 0..(WARMUP + N_TURNS) {
        if turn == WARMUP {
            gc_minor_0 = vm.heap.minor_gcs;
            gc_major_0 = vm.heap.major_gcs;
            slow_0 = vm.slow_call_cnt;
        }
        let uid_num = (turn % 200) as i32;
        let t0 = Instant::now();

        let mut scope = DetachedBufferScope::new(&mut vm);
        let orders_js = orders_shared
            .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
            .unwrap();
        let r_ord = scope.vm().push_root(orders_js);
        let f_st = scope.vm().root_at(r_start);
        let v0 = scope
            .vm()
            .call_value(f_st, Value::UNDEFINED, &[Value::from_f64(uid_num as f64), orders_js])
            .unwrap();
        let mut step: W4StepJs = from_js(scope.vm_ref(), v0).unwrap();

        while step.status == 0 {
            let (flagged, tier, quota, val_f64) = match step.y_op {
                1 => {
                    // OP_FETCH_USER (exact match to `uid.ends_with("99")` in `w4_w5.rs`)
                    let is_flagged = (step.y_arg0 % 100) == 99;
                    let t = if is_flagged { 0 } else { ((turn % 3) + 1) as i32 };
                    (i32::from(is_flagged), t, 0, 0.0)
                }
                2 => {
                    // OP_FETCH_ROUND2 (orders + prefs + quota)
                    fill_round2_orders(&mut orders_raw);
                    let q = step.y_arg1 * 10;
                    (0, step.y_arg1, q, 120.0)
                }
                3 => {
                    // OP_RISK_CHECK (sku 1 == "sku-enterprise")
                    let risk = if step.y_arg0 == 1 && step.y_amount > 100.0 {
                        0.22
                    } else {
                        0.08
                    };
                    (0, 0, 0, risk)
                }
                op => panic!("unexpected W4 yield op {op} (arg1={})", step.y_arg1),
            };
            let f_nx = scope.vm().root_at(r_next);
            let ord_live = scope.vm().root_at(r_ord);
            let vn = scope
                .vm()
                .call_value(
                    f_nx,
                    Value::UNDEFINED,
                    &[
                        Value::from_f64(flagged as f64),
                        Value::from_f64(tier as f64),
                        Value::from_f64(quota as f64),
                        Value::from_f64(val_f64),
                        ord_live,
                    ],
                )
                .unwrap();
            step = from_js(scope.vm_ref(), vn).unwrap();
        }
        scope.vm().pop_roots(r_ord);
        drop(scope);
        assert_eq!(step.status, 1, "W4 generator faulted: status={}", step.status);

        if turn >= WARMUP {
            approved_total += step.r_approved_count as u64;
            score_sum += step.r_total_score;
            black_box((step.r_remaining_quota, step.r_status_code));
            tot.push(t0.elapsed().as_nanos() as f64 / 1000.0);
        }
    }
    vm.pop_roots(r_start);

    let (m_tot, p50, p95, p99, max) = tot.summary();
    println!(
        "\n=== WORKLOAD 4: Async Agent Tool Orchestration (.ibx.ts v0.17 function* SEAM v3, frame={frame_bytes}B, {N_TURNS} turns, approved={approved_total}, score={score_sum:.0}) ==="
    );
    println!(
        "  Total/trn: mean={m_tot:6.2} us | p50={p50:6.2} us | p95={p95:6.2} us | p99={p99:6.2} us | max={max:7.2} us | {:7.0} turns/s",
        1_000_000.0 / m_tot
    );
    println!(
        "  Runtime:   minor_gcs={} | major_gcs={} | slow_calls={} ({:.1}/turn) | 0 Promises / 0 microtasks",
        vm.heap.minor_gcs - gc_minor_0,
        vm.heap.major_gcs - gc_major_0,
        vm.slow_call_cnt - slow_0,
        (vm.slow_call_cnt - slow_0) as f64 / N_TURNS as f64,
    );

    // Mid-flight checkpoint/restore demo (impossible with JS async/await Promises!):
    // Suspend turn=7 after Round 2 in VM #1, save IBS0 snapshot + raw frame bytes, restore into
    // brand-new VM #2 via `leaves::all_external_natives()`, and finish Round 3 to exact parity!
    run_w4_checkpoint_demo(&mut vm, frame_bytes);

    (approved_total, score_sum)
}

fn run_w4_checkpoint_demo(vm1: &mut Vm, frame_bytes: usize) {
    let mut orders_raw = [0u8; 64];
    let uid_num = 7i32;

    // Advance VM #1 through Round 1 (fetchUser) and Round 2 (fetchRound2) -> suspended at Round 3!
    {
        let f_st = vm1.get_global("w4Start");
        let r_st = vm1.push_root(f_st);
        let shared = SharedBytes::from_vec(orders_raw.to_vec());
        let mut sc = DetachedBufferScope::new(vm1);
        let ob = shared.to_js_uint8_array(&mut sc, BufferOwnership::DetachedOnReturn).unwrap();
        let f = sc.vm().root_at(r_st);
        let v = sc.vm().call_value(f, Value::UNDEFINED, &[Value::from_f64(uid_num as f64), ob]).unwrap();
        let st: W4StepJs = from_js(sc.vm_ref(), v).unwrap();
        assert_eq!((st.status, st.y_op), (0, 1));
        drop(sc);
        vm1.pop_roots(r_st);
    }
    {
        let f_nx = vm1.get_global("w4Next");
        let r_nx = vm1.push_root(f_nx);
        let shared = SharedBytes::from_vec(orders_raw.to_vec());
        let mut sc = DetachedBufferScope::new(vm1);
        let ob = shared.to_js_uint8_array(&mut sc, BufferOwnership::DetachedOnReturn).unwrap();
        let f = sc.vm().root_at(r_nx);
        let v = sc
            .vm()
            .call_value(
                f,
                Value::UNDEFINED,
                &[
                    Value::from_f64(0.0),
                    Value::from_f64(2.0),
                    Value::from_f64(0.0),
                    Value::from_f64(0.0),
                    ob,
                ],
            )
            .unwrap();
        let st: W4StepJs = from_js(sc.vm_ref(), v).unwrap();
        assert_eq!((st.status, st.y_op), (0, 2));
        drop(sc);
        vm1.pop_roots(r_nx);
    }
    fill_round2_orders(&mut orders_raw);
    let suspended_step = {
        let f_nx = vm1.get_global("w4Next");
        let r_nx = vm1.push_root(f_nx);
        let shared = SharedBytes::from_vec(orders_raw.to_vec());
        let mut sc = DetachedBufferScope::new(vm1);
        let ob = shared.to_js_uint8_array(&mut sc, BufferOwnership::DetachedOnReturn).unwrap();
        let f = sc.vm().root_at(r_nx);
        let v = sc
            .vm()
            .call_value(
                f,
                Value::UNDEFINED,
                &[
                    Value::from_f64(0.0),
                    Value::from_f64(2.0),
                    Value::from_f64(20.0),
                    Value::from_f64(120.0),
                    ob,
                ],
            )
            .unwrap();
        let st: W4StepJs = from_js(sc.vm_ref(), v).unwrap();
        drop(sc);
        vm1.pop_roots(r_nx);
        st
    };
    assert_eq!((suspended_step.status, suspended_step.y_op), (0, 3));

    // Extract raw generator frame checkpoint (`frame_bytes` bytes) + save IBS0 snapshot!
    let t_cp = Instant::now();
    let frame_val = vm1.get_global("__w4_frame");
    let saved_frame: Vec<u8> = ibex_seam::views::as_bytes(vm1, frame_val)
        .expect("frame bytes")
        .to_vec();
    assert_eq!(saved_frame.len(), frame_bytes);
    let snap = vm1.save_snapshot().expect("IBS0 save_snapshot");
    let d_save_us = t_cp.elapsed().as_secs_f64() * 1e6;

    // Restore brand-new VM #2 from IBS0 snapshot with `leaves::all_external_natives()` and finish Round 3!
    let t_rs = Instant::now();
    let mut vm2 = Vm::from_snapshot_with_config_and_natives(
        &snap,
        VmConfig::default(),
        leaves::all_external_natives(),
    )
    .expect("IBS0 restore with all_external_natives");
    let d_restore_us = t_rs.elapsed().as_secs_f64() * 1e6;

    // Inject raw frame bytes & resume remaining `OP_RISK_CHECK` yields to completion!
    {
        let f_rf = vm2.get_global("w4RestoreFrame");
        let r_rf = vm2.push_root(f_rf);
        let sh = SharedBytes::from_vec(saved_frame);
        let mut sc = DetachedBufferScope::new(&mut vm2);
        let fb = sh.to_js_uint8_array(&mut sc, BufferOwnership::DetachedOnReturn).unwrap();
        let f = sc.vm().root_at(r_rf);
        sc.vm().call_value(f, Value::UNDEFINED, &[fb]).unwrap();
        drop(sc);
        vm2.pop_roots(r_rf);
    }

    let mut cur = suspended_step;
    while cur.status == 0 {
        assert_eq!(cur.y_op, 3);
        let risk = if cur.y_arg0 == 1 && cur.y_amount > 100.0 { 0.22 } else { 0.08 };
        let f_nx = vm2.get_global("w4Next");
        let r_nx = vm2.push_root(f_nx);
        let sh = SharedBytes::from_vec(orders_raw.to_vec());
        let mut sc = DetachedBufferScope::new(&mut vm2);
        let ob = sh.to_js_uint8_array(&mut sc, BufferOwnership::DetachedOnReturn).unwrap();
        let f = sc.vm().root_at(r_nx);
        let v = sc
            .vm()
            .call_value(
                f,
                Value::UNDEFINED,
                &[
                    Value::from_f64(0.0),
                    Value::from_f64(0.0),
                    Value::from_f64(0.0),
                    Value::from_f64(risk),
                    ob,
                ],
            )
            .unwrap();
        cur = from_js(sc.vm_ref(), v).unwrap();
        drop(sc);
        vm2.pop_roots(r_nx);
    }
    assert_eq!(cur.status, 1);
    assert_eq!(cur.r_approved_count, 3);
    // Exact score: round((45*0.95*1.1 + 80*0.92*1.1 + 115*0.88*1.1 + 150*0.92*0.85) * 100) / 100 = 356.61
    assert!((cur.r_total_score - 356.61).abs() < 1e-6, "got {}", cur.r_total_score);
    assert_eq!(cur.r_remaining_quota, 17);
    assert_eq!(cur.r_status_code, 1);
    println!(
        "  Checkpoint: frame={frame_bytes} B | IBS0 snap={} KB | save={d_save_us:5.1} us | restore={d_restore_us:5.1} us | mid-flight resume parity=PASS (approved=3, score={:.2})",
        snap.len() / 1024,
        cur.r_total_score
    );
}
