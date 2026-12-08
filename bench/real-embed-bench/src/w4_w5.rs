use crate::{Stats, load_and_maybe_aot};
use ibex_seam::serde_bridge::{from_js, to_js};
use ibex_seam::{BufferOwnership, DetachedBufferScope, SharedBytes};
use ibex_value::Value;
use ibex_vm::abi::IbexAotFn;
use ibex_vm::{HostPromise, Vm, VmConfig};
use serde::{Deserialize, Serialize};
use std::cell::RefCell;
use std::hint::black_box;
use std::rc::Rc;
use std::time::Instant;

unsafe extern "C" {
    static w4_async_aot_fns: [Option<IbexAotFn>; 8];
    static w4_async_aot_num_fns: u32;
    static w4_async_aot_ibc_hash: u64;

    static w5_web_json_aot_fns: [Option<IbexAotFn>; 8];
    static w5_web_json_aot_num_fns: u32;
    static w5_web_json_aot_ibc_hash: u64;
}

const W4_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/w4_async_aot.ibc"));
const W5_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/w5_web_json_aot.ibc"));

// ===========================================================================
// WORKLOAD 4: Async Agent / Tool Orchestration (`async`/`await` + `HostPromise`)
// ===========================================================================

#[derive(Serialize)]
struct UserProfile {
    uid: String,
    tier: u8,
    region: String,
    flagged: bool,
}

#[derive(Serialize)]
struct OrderRow {
    id: u32,
    sku: String,
    amount: f64,
    priority: u8,
}

#[derive(Serialize)]
struct UserPrefs {
    currency: String,
    max_auto_approve: f64,
    notify: bool,
}

#[derive(Deserialize, Debug)]
struct PlanResult {
    uid: String,
    approved_count: u32,
    total_score: f64,
    remaining_quota: i32,
    status: String,
}

enum PendingOp {
    FetchUser { hp: HostPromise, uid: String },
    FetchOrders { hp: HostPromise, limit: usize },
    FetchPrefs { hp: HostPromise },
    CheckQuota { hp: HostPromise, tier: u8 },
    RiskCheck { hp: HostPromise, sku: String, amount: f64 },
}

pub fn run_workload_4(use_aot: bool) -> (u64, f64) {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let pending: Rc<RefCell<Vec<PendingOp>>> = Rc::new(RefCell::new(Vec::with_capacity(16)));
    let next_id = Rc::new(RefCell::new(1u32));

    let register_async_cap =
        |vm: &mut Vm,
         name: &str,
         cb: Box<dyn FnMut(&mut Vm, &[Value]) -> Result<Value, Value>>| {
            let mut cb = cb;
            let (cap_val, _slot) = vm
                .mint_host_cap(
                    name,
                    Box::new(move |vm, _handle, args| cb(vm, args)),
                )
                .unwrap();
            vm.set_global(name, cap_val).unwrap();
        };

    // 1. fetchUser(uid) -> Promise<UserProfile>
    {
        let q = Rc::clone(&pending);
        let idc = Rc::clone(&next_id);
        register_async_cap(
            &mut vm,
            "fetchUser",
            Box::new(move |vm, args| {
                let uid = args
                    .first()
                    .and_then(|&v| ibex_seam::views::as_ascii_str(vm, v))
                    .unwrap_or("u-0")
                    .to_owned();
                let mut id = idc.borrow_mut();
                let pid = *id;
                *id += 1;
                let (p_val, hp) = vm
                    .create_host_promise(pid)
                    .map_err(|_| vm.make_type_error("OOM"))?;
                q.borrow_mut().push(PendingOp::FetchUser { hp, uid });
                Ok(p_val)
            }),
        );
    }
    // 2. fetchOrders(uid, limit) -> Promise<OrderRow[]>
    {
        let q = Rc::clone(&pending);
        let idc = Rc::clone(&next_id);
        register_async_cap(
            &mut vm,
            "fetchOrders",
            Box::new(move |vm, args| {
                let _uid = args
                    .first()
                    .and_then(|&v| ibex_seam::views::as_ascii_str(vm, v))
                    .unwrap_or("u-0");
                let limit = args.get(1).and_then(|v| v.as_f64()).unwrap_or(4.0) as usize;
                let mut id = idc.borrow_mut();
                let pid = *id;
                *id += 1;
                let (p_val, hp) = vm
                    .create_host_promise(pid)
                    .map_err(|_| vm.make_type_error("OOM"))?;
                q.borrow_mut().push(PendingOp::FetchOrders { hp, limit });
                Ok(p_val)
            }),
        );
    }
    // 3. fetchPrefs(uid) -> Promise<UserPrefs>
    {
        let q = Rc::clone(&pending);
        let idc = Rc::clone(&next_id);
        register_async_cap(
            &mut vm,
            "fetchPrefs",
            Box::new(move |vm, args| {
                let _uid = args
                    .first()
                    .and_then(|&v| ibex_seam::views::as_ascii_str(vm, v))
                    .unwrap_or("u-0");
                let mut id = idc.borrow_mut();
                let pid = *id;
                *id += 1;
                let (p_val, hp) = vm
                    .create_host_promise(pid)
                    .map_err(|_| vm.make_type_error("OOM"))?;
                q.borrow_mut().push(PendingOp::FetchPrefs { hp });
                Ok(p_val)
            }),
        );
    }
    // 4. checkQuota(uid, tier) -> Promise<number>
    {
        let q = Rc::clone(&pending);
        let idc = Rc::clone(&next_id);
        register_async_cap(
            &mut vm,
            "checkQuota",
            Box::new(move |vm, args| {
                let tier = args.get(1).and_then(|v| v.as_f64()).unwrap_or(1.0) as u8;
                let mut id = idc.borrow_mut();
                let pid = *id;
                *id += 1;
                let (p_val, hp) = vm
                    .create_host_promise(pid)
                    .map_err(|_| vm.make_type_error("OOM"))?;
                q.borrow_mut().push(PendingOp::CheckQuota { hp, tier });
                Ok(p_val)
            }),
        );
    }
    // 5. riskCheck(sku, amount) -> Promise<number>
    {
        let q = Rc::clone(&pending);
        let idc = Rc::clone(&next_id);
        register_async_cap(
            &mut vm,
            "riskCheck",
            Box::new(move |vm, args| {
                let sku = args
                    .first()
                    .and_then(|&v| ibex_seam::views::as_ascii_str(vm, v))
                    .unwrap_or("sku-ext")
                    .to_owned();
                let amount = args.get(1).and_then(|v| v.as_f64()).unwrap_or(0.0);
                let mut id = idc.borrow_mut();
                let pid = *id;
                *id += 1;
                let (p_val, hp) = vm
                    .create_host_promise(pid)
                    .map_err(|_| vm.make_type_error("OOM"))?;
                q.borrow_mut().push(PendingOp::RiskCheck { hp, sku, amount });
                Ok(p_val)
            }),
        );
    }

    unsafe {
        load_and_maybe_aot(
            &mut vm,
            W4_IBC,
            use_aot,
            w4_async_aot_fns.as_ptr(),
            w4_async_aot_num_fns,
            w4_async_aot_ibc_hash,
        );
    }

    let run_fn = vm.get_global("runWorkflow");
    let run_root = vm.push_root(run_fn);

    const WARMUP: usize = 30;
    const N_TURNS: usize = 500;
    let mut tot = Stats::new(N_TURNS);
    let mut t_start_s = Stats::new(N_TURNS);
    let mut t_res_s = Stats::new(N_TURNS);
    let mut t_drain_s = Stats::new(N_TURNS);
    let mut t_pull_s = Stats::new(N_TURNS);

    let mut gc_minor_0 = 0;
    let mut gc_major_0 = 0;
    let mut slow_0 = 0;
    let mut approved_total = 0u64;
    let mut score_sum = 0.0f64;

    for turn in 0..(WARMUP + N_TURNS) {
        if turn == WARMUP {
            gc_minor_0 = vm.heap.minor_gcs;
            gc_major_0 = vm.heap.major_gcs;
            slow_0 = vm.slow_call_cnt;
        }
        let uid = format!("user-{:04}", turn % 200);
        let t0 = Instant::now();

        let uid_v = to_js(&mut vm, &uid).unwrap();
        let f = vm.root_at(run_root);
        let _p = vm.call_value(f, Value::UNDEFINED, &[uid_v]).unwrap();
        let t1 = Instant::now();

        let mut resolve_ns = 0u128;
        let mut drain_ns = 0u128;

        let td0 = Instant::now();
        vm.drain_microtasks().unwrap();
        drain_ns += td0.elapsed().as_nanos();

        while !pending.borrow().is_empty() {
            let batch: Vec<PendingOp> = pending.borrow_mut().drain(..).collect();
            let tr0 = Instant::now();
            for op in batch {
                match op {
                    PendingOp::FetchUser { hp, uid } => {
                        let flagged = uid.ends_with("99");
                        let prof = UserProfile {
                            uid,
                            tier: if flagged { 0 } else { ((turn % 3) + 1) as u8 },
                            region: "us-west-2".to_owned(),
                            flagged,
                        };
                        let v = to_js(&mut vm, &prof).unwrap();
                        vm.resolve_host_promise(&hp, v).unwrap();
                    }
                    PendingOp::FetchOrders { hp, limit } => {
                        let skus = ["sku-basic", "sku-enterprise", "sku-pro", "sku-custom"];
                        let orders: Vec<OrderRow> = (0..limit)
                            .map(|k| OrderRow {
                                id: (turn * 10 + k) as u32,
                                sku: skus[k % skus.len()].to_owned(),
                                amount: 45.0 + (k as f64) * 35.0,
                                priority: (k % 3) as u8,
                            })
                            .collect();
                        let v = to_js(&mut vm, &orders).unwrap();
                        vm.resolve_host_promise(&hp, v).unwrap();
                    }
                    PendingOp::FetchPrefs { hp } => {
                        let prefs = UserPrefs {
                            currency: "USD".to_owned(),
                            max_auto_approve: 120.0,
                            notify: true,
                        };
                        let v = to_js(&mut vm, &prefs).unwrap();
                        vm.resolve_host_promise(&hp, v).unwrap();
                    }
                    PendingOp::CheckQuota { hp, tier } => {
                        let q = (tier as f64) * 10.0;
                        vm.resolve_host_promise(&hp, Value::from_f64(q)).unwrap();
                    }
                    PendingOp::RiskCheck { hp, sku, amount } => {
                        let risk = if sku == "sku-enterprise" && amount > 100.0 {
                            0.22
                        } else {
                            0.08
                        };
                        vm.resolve_host_promise(&hp, Value::from_f64(risk)).unwrap();
                    }
                }
            }
            resolve_ns += tr0.elapsed().as_nanos();

            let td1 = Instant::now();
            vm.drain_microtasks().unwrap();
            drain_ns += td1.elapsed().as_nanos();
        }

        let tp0 = Instant::now();
        let last_v = vm.get_global("__lastPlan");
        let plan: PlanResult = from_js(&vm, last_v).unwrap();
        let tp1 = Instant::now();

        if turn >= WARMUP {
            approved_total += plan.approved_count as u64;
            score_sum += plan.total_score;
            black_box((&plan.uid, &plan.status, plan.remaining_quota));
            tot.push(tp1.duration_since(t0).as_nanos() as f64 / 1000.0);
            t_start_s.push(t1.duration_since(t0).as_nanos() as f64 / 1000.0);
            t_res_s.push(resolve_ns as f64 / 1000.0);
            t_drain_s.push(drain_ns as f64 / 1000.0);
            t_pull_s.push(tp1.duration_since(tp0).as_nanos() as f64 / 1000.0);
        }
    }
    vm.pop_roots(run_root);

    let mode = if use_aot { "AOT" } else { "Interp" };
    let (m_tot, p50, p95, p99, max) = tot.summary();
    let (m_st, ..) = t_start_s.summary();
    let (m_rs, ..) = t_res_s.summary();
    let (m_dr, ..) = t_drain_s.summary();
    let (m_pl, ..) = t_pull_s.summary();
    println!(
        "\n=== WORKLOAD 4: Async Agent Tool Orchestration ({mode}, {N_TURNS} turns, approved={approved_total}, score={score_sum:.0}) ==="
    );
    println!(
        "  Total/trn: mean={m_tot:6.2} us | p50={p50:6.2} us | p95={p95:6.2} us | p99={p99:6.2} us | max={max:7.2} us | {:7.0} turns/s",
        1_000_000.0 / m_tot
    );
    println!(
        "  Breakdown: start={m_st:5.2} us ({:4.1}%) | resolve={m_rs:5.2} us ({:4.1}%) | drain_mt={m_dr:5.2} us ({:4.1}%) | pull={m_pl:5.2} us ({:4.1}%)",
        m_st * 100.0 / m_tot,
        m_rs * 100.0 / m_tot,
        m_dr * 100.0 / m_tot,
        m_pl * 100.0 / m_tot,
    );
    println!(
        "  Runtime:   minor_gcs={} | major_gcs={} | slow_calls={} ({:.1}/turn)",
        vm.heap.minor_gcs - gc_minor_0,
        vm.heap.major_gcs - gc_major_0,
        vm.slow_call_cnt - slow_0,
        (vm.slow_call_cnt - slow_0) as f64 / N_TURNS as f64
    );
    let detail = vm.format_slow_stats_detail();
    if !detail.is_empty() { print!("{detail}"); }
    (approved_total, score_sum)
}

// ===========================================================================
// WORKLOAD 5: Cold-Start Boot + Web Core + JSON API Pipeline
// ===========================================================================

pub fn run_workload_5_boot() {
    // Prepare IBS0 launch snapshot + RealmTemplate with web-core + W5 module pre-loaded
    let mut base_vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut base_vm).unwrap();
    unsafe {
        load_and_maybe_aot(
            &mut base_vm,
            W5_IBC,
            false,
            w5_web_json_aot_fns.as_ptr(),
            w5_web_json_aot_num_fns,
            w5_web_json_aot_ibc_hash,
        );
    }
    let snap_bytes = base_vm.save_snapshot().unwrap();
    let tmpl = base_vm.capture_realm_template().unwrap();

    const N_COLD: usize = 30;
    const N_SNAP: usize = 60;
    const N_TMPL: usize = 500;

    let mut s_cold = Stats::new(N_COLD);
    for _ in 0..N_COLD {
        let t0 = Instant::now();
        let mut vm = Vm::new(VmConfig::default()).unwrap();
        ibex_web_core::install(&mut vm).unwrap();
        unsafe {
            load_and_maybe_aot(
                &mut vm,
                W5_IBC,
                false,
                w5_web_json_aot_fns.as_ptr(),
                w5_web_json_aot_num_fns,
                w5_web_json_aot_ibc_hash,
            );
        }
        black_box(vm.get_global("handleApiCall"));
        s_cold.push(t0.elapsed().as_nanos() as f64 / 1000.0);
    }

    let mut s_snap = Stats::new(N_SNAP);
    for _ in 0..N_SNAP {
        let t0 = Instant::now();
        let mut vm = Vm::from_snapshot_with_natives(
            &snap_bytes,
            64 * 1024 * 1024,
            ibex_web_core::snapshot_natives(),
        )
        .unwrap();
        black_box(vm.get_global("handleApiCall"));
        s_snap.push(t0.elapsed().as_nanos() as f64 / 1000.0);
    }

    let mut s_tmpl = Stats::new(N_TMPL);
    let mut pooled = Vm::new(VmConfig::default()).unwrap();
    pooled.reset_from_template(&tmpl).unwrap();
    for _ in 0..N_TMPL {
        let t0 = Instant::now();
        pooled.reset_from_template(&tmpl).unwrap();
        black_box(pooled.get_global("handleApiCall"));
        s_tmpl.push(t0.elapsed().as_nanos() as f64 / 1000.0);
    }

    let (mc, p50c, p95c, ..) = s_cold.summary();
    let (ms, p50s, p95s, ..) = s_snap.summary();
    let (mt, p50t, p95t, ..) = s_tmpl.summary();
    println!(
        "\n=== WORKLOAD 5A: Cold-Start / Snapshot / Template Boot (web-core + TS module, snap={} KB) ===",
        snap_bytes.len() / 1024
    );
    println!("  Cold Vm::new+web_core+run: mean={mc:7.1} us | p50={p50c:7.1} us | p95={p95c:7.1} us");
    println!("  IBS0 Snapshot restore:     mean={ms:7.1} us | p50={p50s:7.1} us | p95={p95s:7.1} us ({:.1}x vs cold)", mc / ms);
    println!("  RealmTemplate reset:       mean={mt:7.2} us | p50={p50t:7.2} us | p95={p95t:7.2} us ({:.0}x vs cold)", mc / mt);
}

fn make_sample_json_payload() -> Vec<u8> {
    let mut items = Vec::new();
    let regions = ["us-east-1", "us-west-2", "eu-west-1", "ap-south-1"];
    for i in 0..24 {
        let r = regions[i % regions.len()];
        items.push(format!(
            r#"{{"id":{},"kind":"widget","title":"Catalog Item #{} - High Throughput Edition","score":{:.1},"active":{},"tags":["edge","wasm-free","fast","tier-{}"],"meta":{{"region":"{}","version":{}}}}}"#,
            1000 + i,
            i,
            40.0 + (i as f64) * 3.5,
            if i % 5 == 0 { "false" } else { "true" },
            i % 3,
            r,
            (i % 4) + 1
        ));
    }
    format!(
        r#"{{"request_id":"req-99887766","tenant":"acme-corp","items":[{}]}}"#,
        items.join(",")
    )
    .into_bytes()
}

pub fn run_workload_5_api(use_aot: bool) {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_web_core::install(&mut vm).unwrap();
    unsafe {
        load_and_maybe_aot(
            &mut vm,
            W5_IBC,
            use_aot,
            w5_web_json_aot_fns.as_ptr(),
            w5_web_json_aot_num_fns,
            w5_web_json_aot_ibc_hash,
        );
    }

    let handle_fn = vm.get_global("handleApiCall");
    let fn_root = vm.push_root(handle_fn);
    let payload_bytes = make_sample_json_payload();
    let payload_len = payload_bytes.len();
    let shared_payload = SharedBytes::from_vec(payload_bytes);
    let urls = [
        "https://api.exact3.dev/v2/catalog?min_score=55&region=us-east-1",
        "https://api.exact3.dev/v2/catalog?min_score=45&region=us-west-2",
        "https://api.exact3.dev/v2/catalog?min_score=60",
    ];
    let auth = "Bearer eyJhbGciOiJIUzI1NiIsInR5cCI6IkpXVCJ9.payload.sig";

    const WARMUP: usize = 30;
    const N_REQS: usize = 500;
    let mut tot = Stats::new(N_REQS);
    let mut gc_minor_0 = 0;
    let mut gc_major_0 = 0;
    let mut slow_0 = 0;
    let mut total_out_bytes = 0usize;

    for i in 0..(WARMUP + N_REQS) {
        if i == WARMUP {
            gc_minor_0 = vm.heap.minor_gcs;
            gc_major_0 = vm.heap.major_gcs;
            slow_0 = vm.slow_call_cnt;
        }
        let url_str = urls[i % urls.len()];
        let t0 = Instant::now();
        let out_len = {
            let mut scope = DetachedBufferScope::new(&mut vm);
            let req_u8 = shared_payload
                .to_js_uint8_array(&mut scope, BufferOwnership::DetachedOnReturn)
                .unwrap();
            let req_root = scope.vm().push_root(req_u8);
            let url_v = to_js(scope.vm(), url_str).unwrap();
            let url_root = scope.vm().push_root(url_v);
            let auth_v = to_js(scope.vm(), auth).unwrap();
            let f = scope.vm().root_at(fn_root);
            let u_live = scope.vm().root_at(url_root);
            let r_live = scope.vm().root_at(req_root);
            let ret = scope
                .vm()
                .call_value(f, Value::UNDEFINED, &[u_live, auth_v, r_live])
                .unwrap_or_else(|e| {
                    let msg = scope.vm().format_value(e);
                    panic!("W5B JS error: {msg}");
                });
            let bytes = ibex_seam::views::as_bytes(scope.vm(), ret).unwrap();
            let len = bytes.len();
            black_box(bytes[0]);
            scope.vm().pop_roots(req_root);
            len
        };
        let dt_us = t0.elapsed().as_nanos() as f64 / 1000.0;
        if i >= WARMUP {
            total_out_bytes += out_len;
            tot.push(dt_us);
        }
    }
    vm.pop_roots(fn_root);

    let mode = if use_aot { "AOT" } else { "Interp" };
    let (m_tot, p50, p95, p99, max) = tot.summary();
    let mb_s = (payload_len as f64) / m_tot; // bytes/us == MB/s
    println!(
        "\n=== WORKLOAD 5B: Web Core + JSON API Pipeline ({mode}, {N_REQS} reqs, in={payload_len} B, avg_out={} B) ===",
        total_out_bytes / N_REQS
    );
    println!(
        "  Total/req: mean={m_tot:6.2} us | p50={p50:6.2} us | p95={p95:6.2} us | p99={p99:6.2} us | max={max:7.2} us | {:7.0} RPS/core ({mb_s:.1} MB/s in)",
        1_000_000.0 / m_tot
    );
    println!(
        "  Runtime:   minor_gcs={} | major_gcs={} | slow_calls={} ({:.1}/req)",
        vm.heap.minor_gcs - gc_minor_0,
        vm.heap.major_gcs - gc_major_0,
        vm.slow_call_cnt - slow_0,
        (vm.slow_call_cnt - slow_0) as f64 / N_REQS as f64
    );
    let detail = vm.format_slow_stats_detail();
    if !detail.is_empty() { print!("{detail}"); }
}
