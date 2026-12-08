#[allow(dead_code, unused_imports, clippy::all)]
mod kernel_ffi {
    include!(concat!(env!("OUT_DIR"), "/kernel_ffi.rs"));
}

use ibex_seam::serde_bridge::from_js;
use ibex_value::Value;
use ibex_vm::abi::{IBEX_AOT_ABI_VERSION, IbexAotFn};
use ibex_vm::{Vm, VmConfig};
use serde::Deserialize;
use std::fmt::Write as _;
use std::time::Instant;

unsafe extern "C" {
    static app_aot_fns: Option<IbexAotFn>;
    static app_aot_num_fns: usize;
    static app_aot_ibc_hash: u64;
}

const APP_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/app.ibc"));

#[derive(Deserialize)]
struct TickDecision {
    dax: f64,
    day: f64,
    bonus: i64,
}

fn init_vm(use_aot: bool, fuel: u64) -> Vm {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 32 * 1024 * 1024,
        fuel_budget: fuel,
        ..VmConfig::default()
    })
    .expect("create vm");
    vm.load_module(APP_IBC.to_vec()).expect("load app.ibc");
    if use_aot {
        unsafe {
            let slice = core::slice::from_raw_parts(
                core::ptr::addr_of!(app_aot_fns),
                app_aot_num_fns,
            );
            vm.register_aot_functions(app_aot_ibc_hash, IBEX_AOT_ABI_VERSION, slice)
                .expect("register AOT functions");
        }
    }
    vm.run_loaded_module_stepped().expect("run app.ts init");
    vm
}

struct Args {
    use_aot: bool,
    entities: usize,
    ticks: usize,
    snap_dir: String,
}

fn parse_args() -> Args {
    let mut use_aot = false;
    let mut entities: Option<usize> = None;
    let mut ticks: Option<usize> = None;
    let mut snap_dir: Option<String> = None;

    let mut it = std::env::args().skip(1);
    while let Some(arg) = it.next() {
        let (flag, inline_val) = match arg.split_once('=') {
            Some((k, v)) => (k, Some(v.to_owned())),
            None => (arg.as_str(), None),
        };
        let next_val = |inline: Option<String>, iter: &mut std::iter::Skip<std::env::Args>| {
            inline.or_else(|| iter.next()).unwrap_or_else(|| {
                eprintln!("missing value for {flag}");
                std::process::exit(2);
            })
        };
        match flag {
            "--mode" => {
                let v = next_val(inline_val, &mut it);
                match v.as_str() {
                    "interp" => use_aot = false,
                    "aot" => use_aot = true,
                    other => {
                        eprintln!("invalid --mode: {other} (expected interp|aot)");
                        std::process::exit(2);
                    }
                }
            }
            "--entities" => {
                let v = next_val(inline_val, &mut it);
                entities = Some(v.parse().expect("invalid --entities"));
            }
            "--ticks" => {
                let v = next_val(inline_val, &mut it);
                ticks = Some(v.parse().expect("invalid --ticks"));
            }
            "--snap-dir" => {
                snap_dir = Some(next_val(inline_val, &mut it));
            }
            other => {
                eprintln!("unknown argument: {other}");
                std::process::exit(2);
            }
        }
    }

    Args {
        use_aot,
        entities: entities.expect("missing --entities"),
        ticks: ticks.expect("missing --ticks"),
        snap_dir: snap_dir.expect("missing --snap-dir"),
    }
}

fn init_entities(entities: &mut [u8], n: usize) {
    let mut rng: u32 = 0x9E37_79B9;
    let mut next_u32 = || -> u32 {
        rng ^= rng << 13;
        rng ^= rng >> 17;
        rng ^= rng << 5;
        rng
    };
    for i in 0..n {
        let x: f32 = (next_u32() % 10_000) as f32 * 0.01_f32;
        let y: f32 = (next_u32() % 10_000) as f32 * 0.01_f32;
        let vx: f32 = ((next_u32() % 2_000) as f32 - 1000.0_f32) * 0.02_f32;
        let vy: f32 = ((next_u32() % 2_000) as f32 - 1000.0_f32) * 0.02_f32;
        let ax: f32 = ((next_u32() % 200) as f32 - 100.0_f32) * 0.01_f32;
        let ay: f32 = -9.8_f32;
        let off = i * 24;
        entities[off..off + 4].copy_from_slice(&x.to_le_bytes());
        entities[off + 4..off + 8].copy_from_slice(&y.to_le_bytes());
        entities[off + 8..off + 12].copy_from_slice(&vx.to_le_bytes());
        entities[off + 12..off + 16].copy_from_slice(&vy.to_le_bytes());
        entities[off + 16..off + 20].copy_from_slice(&ax.to_le_bytes());
        entities[off + 20..off + 24].copy_from_slice(&ay.to_le_bytes());
    }
}

fn main() {
    let args = parse_args();
    std::fs::create_dir_all(&args.snap_dir).expect("create snap-dir");

    // 8-byte snapshot header prefix + N * 24 bytes entity AoS buffer (8-byte aligned).
    let mut buf = vec![0u8; 8 + args.entities * 24];
    init_entities(&mut buf[8..], args.entities);

    let mut vm = init_vm(args.use_aot, 10_000_000);
    let on_tick_fn = vm.get_global("onTick");

    let mut total_score: i64 = 0;
    let mut final_hash: u32 = 0;
    let mut latencies_us: Vec<f64> = Vec::with_capacity(args.ticks);
    let mut snap_path = String::with_capacity(args.snap_dir.len() + 32);

    for t in 0..args.ticks {
        let t0 = Instant::now();

        let step = kernel_ffi::step_physics(&mut buf[8..]).expect("step_physics");
        final_hash = step.hash;

        vm.set_fuel_budget(1_000_000);
        let ret = vm
            .call_value(
                on_tick_fn,
                Value::UNDEFINED,
                &[
                    Value::from_i32(t as i32),
                    Value::from_i32(step.q0),
                    Value::from_i32(step.q1),
                    Value::from_i32(step.q2),
                    Value::from_i32(step.q3),
                    Value::from_f64(step.hash as f64),
                ],
            )
            .expect("call onTick");
        let decision: TickDecision = from_js(&vm, ret).expect("from_js TickDecision");
        total_score += decision.bonus;
        if decision.dax != 0.0 || decision.day != 0.0 {
            kernel_ffi::apply_wind(&mut buf[8..], decision.dax, decision.day).expect("apply_wind");
        }

        let tick1 = t + 1;
        if tick1 % 200 == 0 || tick1 == args.ticks {
            buf[0..4].copy_from_slice(&(tick1 as u32).to_le_bytes());
            buf[4..8].copy_from_slice(&step.hash.to_le_bytes());
            snap_path.clear();
            let _ = write!(&mut snap_path, "{}/snap_{}.bin", args.snap_dir, tick1);
            std::fs::write(&snap_path, &buf).expect("write snapshot");
        }

        latencies_us.push(t0.elapsed().as_nanos() as f64 / 1000.0);
    }

    let (mean_us, p50_us, p99_us, p999_us, max_us) = if latencies_us.is_empty() {
        (0.0, 0.0, 0.0, 0.0, 0.0)
    } else {
        let sum: f64 = latencies_us.iter().sum();
        let mean = sum / (latencies_us.len() as f64);
        latencies_us.sort_unstable_by(|a, b| a.total_cmp(b));
        let m = latencies_us.len();
        let pct = |p: f64| -> f64 {
            let idx = (((m as f64) * p) as usize).min(m - 1);
            latencies_us[idx]
        };
        (mean, pct(0.50), pct(0.99), pct(0.999), latencies_us[m - 1])
    };

    println!(
        "OK {:08x} {} {:.2} {:.2} {:.2} {:.2} {:.2}",
        final_hash, total_score, mean_us, p50_us, p99_us, p999_us, max_us
    );
}
