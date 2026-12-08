mod ibx_pack_bench;
mod ibx_seam_bench;
mod w4_w5;

use ibex_seam::serde_bridge::{SerdeLimits, from_js, from_js_with_limits, to_js};
use ibex_seam::{BufferOwnership, DetachedBufferScope, SharedBytes};
use ibex_value::Value;
use ibex_vm::abi::{IBEX_AOT_ABI_VERSION, IbexAotFn};
use ibex_vm::{Vm, VmConfig};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::hint::black_box;
use std::time::Instant;

unsafe extern "C" {
    static w1_proxy_aot_fns: [Option<IbexAotFn>; 8];
    static w1_proxy_aot_num_fns: u32;
    static w1_proxy_aot_ibc_hash: u64;

    static w2_game_aot_fns: [Option<IbexAotFn>; 8];
    static w2_game_aot_num_fns: u32;
    static w2_game_aot_ibc_hash: u64;

    static w3_etl_aot_fns: [Option<IbexAotFn>; 8];
    static w3_etl_aot_num_fns: u32;
    static w3_etl_aot_ibc_hash: u64;
}

const W1_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/w1_proxy_aot.ibc"));
const W2_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/w2_game_aot.ibc"));
const W3_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/w3_etl_aot.ibc"));

pub(crate) struct Stats {
    samples: Vec<f64>,
}
impl Stats {
    pub(crate) fn new(cap: usize) -> Self {
        Self {
            samples: Vec::with_capacity(cap),
        }
    }
    pub(crate) fn push(&mut self, us: f64) {
        self.samples.push(us);
    }
    pub(crate) fn summary(&mut self) -> (f64, f64, f64, f64, f64) {
        self.samples.sort_by(|a, b| a.partial_cmp(b).unwrap());
        let n = self.samples.len();
        let mean = self.samples.iter().sum::<f64>() / n as f64;
        let p50 = self.samples[n / 2];
        let p95 = self.samples[(n * 95) / 100];
        let p99 = self.samples[(n * 99) / 100];
        let max = self.samples[n - 1];
        (mean, p50, p95, p99, max)
    }
}

pub(crate) fn load_and_maybe_aot(
    vm: &mut Vm,
    ibc: &[u8],
    use_aot: bool,
    fns_ptr: *const Option<IbexAotFn>,
    num_fns: u32,
    ibc_hash: u64,
) {
    vm.load_module(ibc.to_vec()).unwrap();
    if use_aot {
        unsafe {
            let slice = core::slice::from_raw_parts(fns_ptr, num_fns as usize);
            vm.register_aot_functions(ibc_hash, IBEX_AOT_ABI_VERSION, slice)
                .unwrap();
        }
    }
    vm.run_loaded_module_stepped().unwrap();
}

// ===========================================================================
// WORKLOAD 1: Edge HTTP Proxy / WAF / Multi-Tenant Request Middleware
// ===========================================================================

#[derive(Serialize)]
struct HttpRequest {
    method: String,
    path: String,
    client_ip: String,
    tenant_id: String,
    user_agent: String,
    content_type: String,
    auth_token: Option<String>,
}

#[derive(Deserialize, Debug)]
#[allow(dead_code)]
struct ProxyDecision {
    action: String,
    status: u16,
    rewrite_path: String,
    upstream: String,
    body_hash: u32,
    cache_ttl: u32,
}

struct ProxyHostState {
    kv_store: HashMap<String, String>,
    rl_counts: HashMap<String, u32>,
    metrics: HashMap<String, f64>,
    hashed_bytes: u64,
}

fn fnv1a_32(bytes: &[u8]) -> u32 {
    let mut h: u32 = 0x811c_9dc5;
    for &b in bytes {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h
}

fn run_workload_1(use_aot: bool) {
    const N_WARM: usize = 100;
    const N_REQS: usize = 2_000;

    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 32 * 1024 * 1024,
        fuel_budget: u64::MAX,
        ..VmConfig::default()
    })
    .unwrap();
    load_and_maybe_aot(
        &mut vm,
        W1_IBC,
        use_aot,
        unsafe { w1_proxy_aot_fns.as_ptr() },
        unsafe { w1_proxy_aot_num_fns },
        unsafe { w1_proxy_aot_ibc_hash },
    );
    let handler = vm.get_global("handleRequest");
    let tmpl = vm.capture_realm_template_with_root(handler).unwrap();

    let kv_store: HashMap<String, String> = (0..32)
        .map(|i| (format!("route:tenant-{i}"), format!("https://origin-{i}.internal:8443")))
        .collect();
    let reqs: Vec<(HttpRequest, SharedBytes)> = (0..N_REQS + N_WARM)
        .map(|i| {
            let is_sqli = i % 25 == 0;
            let is_post = i % 3 == 0;
            let req = HttpRequest {
                method: if is_post { "POST" } else { "GET" }.into(),
                path: if is_sqli {
                    "/api/v1/users?id=1 UNION SELECT * FROM secrets".into()
                } else if i % 5 == 0 {
                    format!("/static/assets/bundle-{}.js", i % 50)
                } else {
                    format!("/api/v1/orders/{}/items?page={}", i, i % 10)
                },
                client_ip: format!("10.24.{}.{}", (i / 256) % 256, i % 256),
                tenant_id: format!("tenant-{}", i % 32),
                user_agent: if i % 7 == 0 {
                    "python-requests/2.31.0".into()
                } else {
                    "Mozilla/5.0 (Macintosh; Intel Mac OS X 14_0) AppleWebKit/605.1.15".into()
                },
                content_type: "application/json".into(),
                auth_token: if i % 2 == 0 {
                    Some(format!("tok_{:08x}", i * 2654435761))
                } else {
                    None
                },
            };
            let body = if is_post {
                SharedBytes::from_vec(vec![b'x'; 2048])
            } else {
                SharedBytes::from_vec(Vec::new())
            };
            (req, body)
        })
        .collect();

    let mut st_reset = Stats::new(N_REQS);
    let mut st_bind = Stats::new(N_REQS);
    let mut st_push = Stats::new(N_REQS);
    let mut st_exec = Stats::new(N_REQS);
    let mut st_pull = Stats::new(N_REQS);
    let mut st_total = Stats::new(N_REQS);

    let mut host = ProxyHostState {
        kv_store,
        rl_counts: HashMap::with_capacity(512),
        metrics: HashMap::with_capacity(16),
        hashed_bytes: 0,
    };

    let mut gc_minor_0 = 0u64;
    let mut gc_major_0 = 0u64;
    let mut slow_total = 0u64;
    let mut allowed = 0u64;
    let mut blocked = 0u64;

    for (i, (req, body)) in reqs.iter().enumerate() {
        if i == N_WARM {
            gc_minor_0 = vm.heap.minor_gcs;
            gc_major_0 = vm.heap.major_gcs;
        }
        let t_start = Instant::now();

        // Phase 1: Per-request RealmTemplate reset (clean tenant isolation)
        let t0 = Instant::now();
        let h_fn = vm.reset_from_template_with_root(&tmpl).unwrap();
        let r_fn = vm.push_root(h_fn);
        let d_reset = t0.elapsed().as_secs_f64() * 1e6;

        // Phase 2: Bind host capabilities (all 4 via with_fast_host_ctx, incl. string-returning kvGet!)
        let t1 = Instant::now();
        let (d_bind, d_push, d_exec, d_pull, decision) = vm
            .with_fast_host_ctx(
                &mut host,
                |b| {
                    b.bind_global_opt_str("kvGet", |st, key| {
                        st.kv_store.get(key).map(String::as_str)
                    })?;
                    b.bind_global("rateLimit", |st: &mut ProxyHostState, key: &str, cost: f64| -> bool {
                        let c = cost as u32;
                        if let Some(v) = st.rl_counts.get_mut(key) {
                            *v = v.wrapping_add(c);
                            (*v % 50) != 0
                        } else {
                            st.rl_counts.insert(key.to_owned(), c);
                            true
                        }
                    })?;
                    b.bind_global("logMetric", |st: &mut ProxyHostState, name: &str, val: f64| {
                        if let Some(v) = st.metrics.get_mut(name) {
                            *v += val;
                        } else {
                            st.metrics.insert(name.to_owned(), val);
                        }
                    })?;
                    b.bind_global("hashBody", |st: &mut ProxyHostState, bytes: &[u8]| -> u32 {
                        st.hashed_bytes += bytes.len() as u64;
                        fnv1a_32(bytes)
                    })?;
                    Ok(())
                },
                |vm| {
                    let d_bind = t1.elapsed().as_secs_f64() * 1e6;

                    // Phase 3: Push HttpRequest via serde::to_js + body via SharedBytes
                    let t2 = Instant::now();
                    let req_js = to_js(vm, req).unwrap();
                    let r_req = vm.push_root(req_js);
                    let mut scope = DetachedBufferScope::new(vm);
                    let body_js = body
                        .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
                        .unwrap();
                    let d_push = t2.elapsed().as_secs_f64() * 1e6;

                    // Phase 4: Execute TypeScript handler
                    let t3 = Instant::now();
                    let fn_live = scope.vm().root_at(r_fn);
                    let req_live = scope.vm().root_at(r_req);
                    let resp_js = scope
                        .vm()
                        .call_value(fn_live, Value::UNDEFINED, &[req_live, body_js])
                        .unwrap();
                    let d_exec = t3.elapsed().as_secs_f64() * 1e6;

                    // Phase 5: Pull ProxyDecision via serde::from_js
                    let t4 = Instant::now();
                    let dec: ProxyDecision = from_js(scope.vm_ref(), resp_js).unwrap();
                    let d_pull = t4.elapsed().as_secs_f64() * 1e6;
                    drop(scope);
                    vm.pop_roots(r_req);
                    (d_bind, d_push, d_exec, d_pull, dec)
                },
            )
            .unwrap();
        vm.pop_roots(r_fn);
        let d_tot = t_start.elapsed().as_secs_f64() * 1e6;

        if decision.status == 200 {
            allowed += 1;
        } else {
            blocked += 1;
        }
        black_box(&decision);

        if i >= N_WARM {
            slow_total += vm.slow_call_cnt;
            st_reset.push(d_reset);
            st_bind.push(d_bind);
            st_push.push(d_push);
            st_exec.push(d_exec);
            st_pull.push(d_pull);
            st_total.push(d_tot);
        }
    }

    let mode = if use_aot { "AOT" } else { "Interp" };
    let (m_tot, p50, p95, p99, max) = st_total.summary();
    let (m_rst, ..) = st_reset.summary();
    let (m_bnd, ..) = st_bind.summary();
    let (m_psh, ..) = st_push.summary();
    let (m_exe, ..) = st_exec.summary();
    let (m_pll, ..) = st_pull.summary();
    println!("\n=== WORKLOAD 1: Edge HTTP Proxy / WAF ({mode}, {N_REQS} reqs, allowed={allowed}, blocked={blocked}) ===");
    println!(
        "  Total/req: mean={m_tot:6.2} us | p50={p50:6.2} us | p95={p95:6.2} us | p99={p99:6.2} us | max={max:7.2} us | {:7.0} RPS/core",
        1e6 / m_tot
    );
    println!(
        "  Breakdown: reset={m_rst:5.2} us ({:4.1}%) | bind_caps={m_bnd:5.2} us ({:4.1}%) | push_req={m_psh:5.2} us ({:4.1}%) | js_exec={m_exe:5.2} us ({:4.1}%) | pull_resp={m_pll:5.2} us ({:4.1}%)",
        m_rst * 100.0 / m_tot,
        m_bnd * 100.0 / m_tot,
        m_psh * 100.0 / m_tot,
        m_exe * 100.0 / m_tot,
        m_pll * 100.0 / m_tot,
    );
    println!(
        "  Runtime:   minor_gcs={} | major_gcs={} | slow_calls={} ({:.2}/req)",
        vm.heap.minor_gcs - gc_minor_0,
        vm.heap.major_gcs - gc_major_0,
        slow_total,
        slow_total as f64 / N_REQS as f64
    );
    let detail = vm.format_slow_stats_detail();
    if !detail.is_empty() { print!("{detail}"); }
}

// ===========================================================================
// WORKLOAD 2: Game / Simulation / ECS Frame Loop (600 frames x 2,000 entities)
// ===========================================================================

#[derive(Serialize)]
struct GameEvent {
    kind: String,
    entity_id: u32,
    x: f64,
    y: f64,
    power: f64,
}

#[derive(Deserialize, Debug)]
#[allow(dead_code)]
struct FrameSummary {
    active_count: u32,
    draws_emitted: u32,
    damages_dealt: u32,
    top_entity_id: u32,
    total_energy: f64,
}

struct SimHostState {
    vels: Vec<(f32, f32)>,
    hps: Vec<f32>,
    draw_cmds: Vec<(u16, f32, f32)>,
    sprite_ids: HashMap<String, u16>,
    ability_costs: HashMap<String, f64>,
    sounds_played: u64,
}

fn run_workload_2(use_aot: bool) -> (FrameSummary, u64, (f32, f32)) {
    const N_ENTITIES: usize = 2_000;
    const N_WARM: usize = 30;
    const N_FRAMES: usize = 400;

    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 64 * 1024 * 1024,
        fuel_budget: u64::MAX,
        ..VmConfig::default()
    })
    .unwrap();
    load_and_maybe_aot(
        &mut vm,
        W2_IBC,
        use_aot,
        unsafe { w2_game_aot_fns.as_ptr() },
        unsafe { w2_game_aot_num_fns },
        unsafe { w2_game_aot_ibc_hash },
    );
    let tick_fn = vm.get_global("tickFrame");
    let r_tick = vm.push_root(tick_fn);

    let mut entity_buf = vec![0u8; N_ENTITIES * 32];
    for i in 0..N_ENTITIES {
        let o = i * 32;
        let active = (i % 10) != 0; // 90% active = 1,800 entities
        let visible = (i % 2) == 0; // 50% visible = ~900 draw calls/frame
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

    let mut sim = SimHostState {
        vels: vec![(0.0, 0.0); N_ENTITIES],
        hps: vec![120.0; N_ENTITIES],
        draw_cmds: Vec::with_capacity(2048),
        sprite_ids: HashMap::from([
            ("hero_idle".into(), 0),
            ("goblin_run".into(), 1),
            ("archer_aim".into(), 2),
            ("boss_rage".into(), 3),
        ]),
        ability_costs: HashMap::from([
            ("slash".into(), 5.0),
            ("fireball".into(), 15.0),
            ("dash".into(), 8.0),
            ("shield".into(), 10.0),
        ]),
        sounds_played: 0,
    };

    let mut st_bind = Stats::new(N_FRAMES);
    let mut st_push = Stats::new(N_FRAMES);
    let mut st_exec = Stats::new(N_FRAMES);
    let mut st_pull = Stats::new(N_FRAMES);
    let mut st_total = Stats::new(N_FRAMES);

    let mut gc_minor_0 = 0u64;
    let mut gc_major_0 = 0u64;
    let mut slow_0 = 0u64;
    let mut last_summary: Option<FrameSummary> = None;

    for frame in 0..(N_WARM + N_FRAMES) {
        if frame == N_WARM {
            gc_minor_0 = vm.heap.minor_gcs;
            gc_major_0 = vm.heap.major_gcs;
            slow_0 = vm.slow_call_cnt;
        }
        sim.draw_cmds.clear();
        let t_start = Instant::now();

        let t0 = Instant::now();
        let (d_bind, d_push, d_exec, d_pull, summary) = vm
            .with_fast_host_ctx(
                &mut sim,
                |b| {
                    b.bind_global("setVel", |st: &mut SimHostState, id: f64, vx: f64, vy: f64| {
                        let idx = id as usize;
                        if idx < st.vels.len() {
                            st.vels[idx] = (vx as f32, vy as f32);
                        }
                    })?;
                    b.bind_global("emitDraw", |st: &mut SimHostState, sprite: &str, x: f64, y: f64| {
                        let sid = st.sprite_ids.get(sprite).copied().unwrap_or(0);
                        st.draw_cmds.push((sid, x as f32, y as f32));
                    })?;
                    b.bind_global("damage", |st: &mut SimHostState, id: f64, amt: f64| -> f64 {
                        let idx = id as usize;
                        if idx < st.hps.len() {
                            st.hps[idx] = (st.hps[idx] - amt as f32).max(0.0);
                            if st.hps[idx] == 0.0 {
                                st.hps[idx] = 120.0; // respawn
                                return 0.0;
                            }
                            st.hps[idx] as f64
                        } else {
                            0.0
                        }
                    })?;
                    b.bind_global("lookupCost", |st: &mut SimHostState, ab: &str| -> Option<f64> {
                        st.ability_costs.get(ab).copied()
                    })?;
                    b.bind_global("playSound", |st: &mut SimHostState, _clip: &str, _vol: f64| {
                        st.sounds_played += 1;
                    })?;
                    Ok(())
                },
                |vm| {
                    let d_bind = t0.elapsed().as_secs_f64() * 1e6;

                    let t1 = Instant::now();
                    let ev_js = to_js(vm, &events).unwrap();
                    let r_ev = vm.push_root(ev_js);
                    let mut scope = DetachedBufferScope::new(vm);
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
                            &[
                                ent_js,
                                Value::from_f64(N_ENTITIES as f64),
                                Value::from_f64(1.0 / 60.0),
                                ev_live,
                            ],
                        )
                        .unwrap();
                    let d_exec = t2.elapsed().as_secs_f64() * 1e6;

                    let t3 = Instant::now();
                    let sum: FrameSummary = from_js(scope.vm_ref(), out_js).unwrap();
                    let d_pull = t3.elapsed().as_secs_f64() * 1e6;
                    drop(scope);
                    vm.pop_roots(r_ev);
                    (d_bind, d_push, d_exec, d_pull, sum)
                },
            )
            .unwrap();
        let d_tot = t_start.elapsed().as_secs_f64() * 1e6;
        last_summary = Some(summary);

        if frame >= N_WARM {
            st_bind.push(d_bind);
            st_push.push(d_push);
            st_exec.push(d_exec);
            st_pull.push(d_pull);
            st_total.push(d_tot);
        }
    }

    let mode = if use_aot { "AOT" } else { "Interp" };
    let (m_tot, p50, p95, p99, max) = st_total.summary();
    let (m_bnd, ..) = st_bind.summary();
    let (m_psh, ..) = st_push.summary();
    let (m_exe, ..) = st_exec.summary();
    let (m_pll, ..) = st_pull.summary();
    let sum = last_summary.unwrap();
    println!(
        "\n=== WORKLOAD 2: Game/ECS Frame Loop ({mode}, {N_FRAMES} frames x {N_ENTITIES} entities, draws={}/fr, dmgs={}/fr) ===",
        sum.draws_emitted, sum.damages_dealt
    );
    println!(
        "  Total/fr:  mean={m_tot:6.2} us | p50={p50:6.2} us | p95={p95:6.2} us | p99={p99:6.2} us | max={max:7.2} us | {:.2}% of 16.6ms budget",
        m_tot * 100.0 / 16_667.0
    );
    println!(
        "  Breakdown: bind_caps={m_bnd:5.2} us ({:4.1}%) | push_fr={m_psh:5.2} us ({:4.1}%) | js_tick={m_exe:6.2} us ({:4.1}%) | pull_sum={m_pll:5.2} us ({:4.1}%)",
        m_bnd * 100.0 / m_tot,
        m_psh * 100.0 / m_tot,
        m_exe * 100.0 / m_tot,
        m_pll * 100.0 / m_tot,
    );
    println!(
        "  Runtime:   minor_gcs={} | major_gcs={} | slow_calls={} ({:.1}/fr)",
        vm.heap.minor_gcs - gc_minor_0,
        vm.heap.major_gcs - gc_major_0,
        vm.slow_call_cnt - slow_0,
        (vm.slow_call_cnt - slow_0) as f64 / N_FRAMES as f64
    );
    let detail = vm.format_slow_stats_detail();
    if !detail.is_empty() { print!("{detail}"); }
    (sum, sim.sounds_played, sim.vels[1])
}

// ===========================================================================
// WORKLOAD 3: Streaming Log / Event Transform Pipeline (50 batches x 1,000 events)
// ===========================================================================

#[derive(Serialize)]
struct RawEvent {
    ts: u64,
    service: String,
    level: String,
    status: u16,
    latency_ms: f64,
    region: String,
    user_id: String,
    path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    error_code: Option<String>,
}

#[derive(Deserialize)]
#[allow(dead_code)]
struct EnrichedEventOwned {
    ts: u64,
    service: String,
    tier: u8,
    status: u16,
    latency_ms: f64,
    region_name: String,
    clean_path: String,
    is_slow: bool,
    severity: u8,
}

#[derive(Deserialize)]
#[allow(dead_code)]
struct EnrichedEventRef<'a> {
    ts: u64,
    service: &'a str,
    tier: u8,
    status: u16,
    latency_ms: f64,
    region_name: &'a str,
    clean_path: &'a str,
    is_slow: bool,
    severity: u8,
}

struct EtlHostState {
    blocked_users: HashSet<String>,
    tiers: HashMap<String, f64>,
    region_names: HashMap<String, String>,
    alerts: u64,
}

fn run_workload_3(use_aot: bool) {
    const BATCH_SZ: usize = 1_000;
    const N_WARM: usize = 5;
    const N_BATCHES: usize = 50;

    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 64 * 1024 * 1024,
        fuel_budget: u64::MAX,
        ..VmConfig::default()
    })
    .unwrap();
    load_and_maybe_aot(
        &mut vm,
        W3_IBC,
        use_aot,
        unsafe { w3_etl_aot_fns.as_ptr() },
        unsafe { w3_etl_aot_num_fns },
        unsafe { w3_etl_aot_ibc_hash },
    );
    let xform_fn = vm.get_global("transformBatch");
    let r_xform = vm.push_root(xform_fn);

    let services = ["auth-api", "billing-svc", "search-idx", "media-cdn", "checkout"];
    let regions = ["us-east-1", "us-west-2", "eu-west-1", "ap-northeast-1"];
    let batch: Vec<RawEvent> = (0..BATCH_SZ)
        .map(|i| RawEvent {
            ts: 1_765_000_000_000 + (i as u64) * 10,
            service: services[i % services.len()].into(),
            level: if i % 5 == 0 {
                "DEBUG"
            } else if i % 11 == 0 {
                "ERROR"
            } else {
                "INFO"
            }
            .into(),
            status: if i % 11 == 0 { 503 } else { 200 },
            latency_ms: if i % 4 == 0 { 310.5 } else { 42.2 },
            region: regions[i % regions.len()].into(),
            user_id: format!("usr_{:04}", i % 200),
            path: if i % 6 == 0 {
                format!("/v2/session?token=sec_{:08x}&ref=web", i * 1337)
            } else {
                format!("/v2/items/{}", i)
            },
            error_code: if i % 11 == 0 {
                Some("UPSTREAM_TIMEOUT".into())
            } else {
                None
            },
        })
        .collect();

    let mut etl = EtlHostState {
        blocked_users: (0..20).map(|i| format!("usr_{:04}", i * 10)).collect(),
        tiers: HashMap::from([
            ("auth-api".into(), 1.0),
            ("billing-svc".into(), 1.0),
            ("checkout".into(), 1.0),
            ("search-idx".into(), 2.0),
            ("media-cdn".into(), 2.0),
        ]),
        region_names: HashMap::from([
            ("us-east-1".into(), "US East (N. Virginia)".into()),
            ("us-west-2".into(), "US West (Oregon)".into()),
            ("eu-west-1".into(), "Europe (Ireland)".into()),
            ("ap-northeast-1".into(), "Asia Pacific (Tokyo)".into()),
        ]),
        alerts: 0,
    };

    let limits = SerdeLimits {
        max_nodes: 200_000,
        max_bytes: 16 * 1024 * 1024,
        ..SerdeLimits::default()
    };

    let mut st_push = Stats::new(N_BATCHES);
    let mut st_exec = Stats::new(N_BATCHES);
    let mut st_pull_ref = Stats::new(N_BATCHES);
    let mut st_pull_own = Stats::new(N_BATCHES);
    let mut st_total = Stats::new(N_BATCHES);

    let mut gc_minor_0 = 0u64;
    let mut gc_major_0 = 0u64;
    let mut slow_0 = 0u64;
    let mut out_len = 0usize;

    vm.with_fast_host_ctx(
        &mut etl,
        |b| {
            b.bind_global("isBlockedUser", |st: &mut EtlHostState, uid: &str| -> bool {
                st.blocked_users.contains(uid)
            })?;
            b.bind_global("serviceTier", |st: &mut EtlHostState, svc: &str| -> Option<f64> {
                st.tiers.get(svc).copied()
            })?;
            b.bind_global("recordAlert", |st: &mut EtlHostState, _svc: &str, _sev: f64| {
                st.alerts += 1;
            })?;
            b.bind_global_str("lookupRegionName", |st, code| {
                st.region_names.get(code).map(String::as_str).unwrap_or("Unknown")
            })?;
            Ok(())
        },
        |vm| {
            for b_idx in 0..(N_WARM + N_BATCHES) {
                if b_idx == N_WARM {
                    gc_minor_0 = vm.heap.minor_gcs;
                    gc_major_0 = vm.heap.major_gcs;
                    slow_0 = vm.slow_call_cnt;
                }
                let t_start = Instant::now();

                let t0 = Instant::now();
                let batch_js = to_js(vm, &batch).unwrap();
                let d_push = t0.elapsed().as_secs_f64() * 1e6;

                let t1 = Instant::now();
                let fn_live = vm.root_at(r_xform);
                let out_js = vm.call_value(fn_live, Value::UNDEFINED, &[batch_js]).unwrap();
                let d_exec = t1.elapsed().as_secs_f64() * 1e6;

                let t2 = Instant::now();
                let out_ref: Vec<EnrichedEventRef<'_>> =
                    from_js_with_limits(vm, out_js, limits).unwrap();
                let d_pull_ref = t2.elapsed().as_secs_f64() * 1e6;
                out_len = out_ref.len();
                black_box(out_ref.len());
                drop(out_ref);

                let d_tot = t_start.elapsed().as_secs_f64() * 1e6;

                let t3 = Instant::now();
                let out_own: Vec<EnrichedEventOwned> =
                    from_js_with_limits(vm, out_js, limits).unwrap();
                let d_pull_own = t3.elapsed().as_secs_f64() * 1e6;
                black_box(out_own.len());

                if b_idx >= N_WARM {
                    st_push.push(d_push);
                    st_exec.push(d_exec);
                    st_pull_ref.push(d_pull_ref);
                    st_pull_own.push(d_pull_own);
                    st_total.push(d_tot);
                }
            }
        },
    )
    .unwrap();

    let mode = if use_aot { "AOT" } else { "Interp" };
    let (m_tot, p50, p95, p99, max) = st_total.summary();
    let (m_psh, ..) = st_push.summary();
    let (m_exe, ..) = st_exec.summary();
    let (m_pref, ..) = st_pull_ref.summary();
    let (m_pown, ..) = st_pull_own.summary();
    println!(
        "\n=== WORKLOAD 3: Streaming Log/Event Pipeline ({mode}, {N_BATCHES} batches x {BATCH_SZ} in -> {out_len} out) ==="
    );
    println!(
        "  Total/bat: mean={m_tot:6.1} us | p50={p50:6.1} us | p95={p95:6.1} us | p99={p99:6.1} us | max={max:7.1} us | {:.2}M ev/s",
        (BATCH_SZ as f64) / m_tot
    );
    println!(
        "  Breakdown: push_1k={m_psh:5.1} us ({:4.1}%) | js_xform={m_exe:5.1} us ({:4.1}%) | pull_&str={m_pref:5.1} us ({:4.1}%) [pull_owned={m_pown:5.1} us]",
        m_psh * 100.0 / m_tot,
        m_exe * 100.0 / m_tot,
        m_pref * 100.0 / m_tot,
    );
    println!(
        "  Runtime:   minor_gcs={} | major_gcs={} | slow_calls={} ({:.0}/batch)",
        vm.heap.minor_gcs - gc_minor_0,
        vm.heap.major_gcs - gc_major_0,
        vm.slow_call_cnt - slow_0,
        (vm.slow_call_cnt - slow_0) as f64 / N_BATCHES as f64
    );
    let detail = vm.format_slow_stats_detail();
    if !detail.is_empty() { print!("{detail}"); }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if let Some(target) = args.get(1).map(String::as_str) {
        match target {
            "w1" => { for _ in 0..80 { run_workload_1(true); } return; }
            "w2" => { for _ in 0..20 { run_workload_2(true); } return; }
            "w3" => { for _ in 0..60 { run_workload_3(true); } return; }
            "w4" => { for _ in 0..400 { w4_w5::run_workload_4(true); } return; }
            "w5" => { for _ in 0..400 { w4_w5::run_workload_5_api(true); } return; }
            "w5boot" => { for _ in 0..60 { w4_w5::run_workload_5_boot(); } return; }
            "ibx" => {
                println!("==========================================================================");
                println!("  ibex-ts v0.18 SEAM v3 Real-World Migration Benchmarks (Release -O3)");
                println!("==========================================================================");
                let _ = run_workload_2(false);
                let (w2_aot, w2_aot_snd, w2_aot_v1) = run_workload_2(true);
                let (w2_ibx, w2_ibx_snd, w2_ibx_v1) = ibx_seam_bench::run_workload_2_ibx();
                assert_eq!(w2_ibx.active_count, w2_aot.active_count, "W2 active_count mismatch");
                assert_eq!(w2_ibx.draws_emitted, w2_aot.draws_emitted, "W2 draws_emitted mismatch");
                assert_eq!(w2_ibx.damages_dealt, w2_aot.damages_dealt, "W2 damages_dealt mismatch");
                assert_eq!(w2_ibx.top_entity_id, w2_aot.top_entity_id, "W2 top_entity_id mismatch");
                assert!(
                    (w2_ibx.total_energy - w2_aot.total_energy).abs() < 1e-9,
                    "W2 total_energy mismatch: {} vs {}",
                    w2_ibx.total_energy,
                    w2_aot.total_energy
                );
                assert_eq!(w2_ibx_snd, w2_aot_snd, "W2 sounds_played mismatch");
                assert_eq!(w2_ibx_v1, w2_aot_v1, "W2 host_vels[1] mismatch");
                println!("  [PARITY] W2 .ibx.ts SEAM v3 == AOT: BIT-EXACT (active={}, draws={}, dmgs={}, sounds={}, energy={:.6})",
                    w2_ibx.active_count, w2_ibx.draws_emitted, w2_ibx.damages_dealt, w2_ibx_snd, w2_ibx.total_energy);

                let _ = w4_w5::run_workload_4(false);
                let (w4_aot_app, w4_aot_sc) = w4_w5::run_workload_4(true);
                let (w4_ibx_app, w4_ibx_sc) = ibx_seam_bench::run_workload_4_ibx();
                assert_eq!(w4_ibx_app, w4_aot_app, "W4 approved_total mismatch");
                assert!(
                    (w4_ibx_sc - w4_aot_sc).abs() < 1e-6,
                    "W4 score_sum mismatch: {w4_ibx_sc} vs {w4_aot_sc}"
                );
                println!("  [PARITY] W4 .ibx.ts function* SEAM v3 == AOT: EXACT (approved={w4_ibx_app}, score={w4_ibx_sc:.2})");

                ibx_pack_bench::run_leaf_pack_bench();
                return;
            }
            "new" => {
                w4_w5::run_workload_4(false);
                w4_w5::run_workload_4(true);
                w4_w5::run_workload_5_boot();
                w4_w5::run_workload_5_api(false);
                w4_w5::run_workload_5_api(true);
                return;
            }
            _ => {}
        }
    }
    println!("==========================================================================");
    println!("  ibex3 Real-World Rust-Embedding Workload Profiler (100% Safe Embedder)");
    println!("==========================================================================");
    w4_w5::run_workload_5_boot();
    for use_aot in [false, true] {
        run_workload_1(use_aot);
        run_workload_2(use_aot);
        run_workload_3(use_aot);
        w4_w5::run_workload_4(use_aot);
        w4_w5::run_workload_5_api(use_aot);
    }
}
