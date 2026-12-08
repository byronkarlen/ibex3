# Ibex Hybrid Host Guide (`.ibx.ts` + `.ts` on `ibex-vm`/`ibex-aot` + Thin Rust Host)

This 1-page reference shows the exact wiring pattern for a Track 2 hybrid app.

## 1. Crate `Cargo.toml` (member of `bench/go-vs-ibx/track2` workspace)
```toml
[package]
name = "app-name"
version = "0.1.0"
edition = "2024"

[dependencies]
ibex-seam = { path = "../../../../../crates/ibex-seam", features = ["serde"] }
ibex-value = { path = "../../../../../crates/ibex-value" }
ibex-vm = { path = "../../../../../crates/ibex-vm" }
serde = { version = "1", features = ["derive"] }

[build-dependencies]
ibex-compile = { path = "../../../../../crates/ibex-compile" }
ibex-aot = { path = "../../../../../crates/ibex-aot" }
cc = "1"
```

## 2. `build.rs` — Compile `kernel.ibx.ts` (C11 `-O3` + safe Rust FFI) & `app.ts` (`.ibc` + AOT C11 `-O3`)
```rust
use ibex_aot::{EmitOptions, emit_c_module_with_options};
use ibex_compile::{CompileOptions, compile_source};
use std::path::PathBuf;
use std::process::Command;

fn main() {
    let out_dir = PathBuf::from(std::env::var("OUT_DIR").unwrap());
    let ibex3c = "/Users/ccheever/projects/ibex3/target/release/ibex3c";

    // 1. Compile certified `.ibx.ts` kernel -> C11 + safe Rust FFI bindings
    println!("cargo:rerun-if-changed=kernel.ibx.ts");
    let kc = out_dir.join("kernel.c");
    let krs = out_dir.join("kernel_ffi.rs");
    let st = Command::new(ibex3c)
        .args(["--ibx", "--no-main", "--verify", "--contracts=boundary", "--emit-c"])
        .arg(&kc)
        .arg("--emit-rs")
        .arg(&krs)
        .arg("kernel.ibx.ts")
        .status()
        .expect("run ibex3c");
    assert!(st.success(), "ibex3c failed on kernel.ibx.ts");
    // Strip crate-level inner `#![allow(...)]` so `include!` works inside `mod kernel_ffi { ... }`.
    let krs_src = std::fs::read_to_string(&krs)
        .unwrap()
        .replace("#![allow(dead_code, clippy::all)]", "");
    std::fs::write(&krs, krs_src).unwrap();
    cc::Build::new()
        .file(&kc)
        .opt_level(3)
        .flag("-std=gnu11")
        .flag("-ffp-contract=off")
        .flag("-fno-math-errno")
        .flag("-w")
        .compile("ibx_kernel");

    // 2. Compile `.ts` app logic -> `.ibc` (interpreter) + `-O3` AOT C11
    println!("cargo:rerun-if-changed=app.ts");
    let ts_src = std::fs::read_to_string("app.ts").unwrap();
    let ibc = compile_source(
        &ts_src,
        &CompileOptions {
            is_typescript: true,
            is_script: true,
            ..CompileOptions::default()
        },
    )
    .expect("compile app.ts");
    std::fs::write(out_dir.join("app.ibc"), &ibc).unwrap();
    let aot_c = emit_c_module_with_options(
        &ibc,
        &EmitOptions {
            emit_main: false,
            embed_abi_header: true,
            symbol_prefix: "app_aot".to_owned(),
            compile_mask: None,
            ..EmitOptions::default()
        },
    )
    .expect("emit AOT C");
    let aot_c_path = out_dir.join("app_aot.c");
    std::fs::write(&aot_c_path, &aot_c).unwrap();
    cc::Build::new()
        .file(&aot_c_path)
        .opt_level(3)
        .flag("-std=gnu11")
        .flag("-ffp-contract=off")
        .flag("-fno-math-errno")
        .flag("-w")
        .compile("app_aot");
}
```

## 3. Calling `.ibx.ts` & `.ts` from `src/main.rs`
```rust
#[allow(dead_code, unused_imports, clippy::all)]
mod kernel_ffi {
    include!(concat!(env!("OUT_DIR"), "/kernel_ffi.rs"));
}

use ibex_seam::serde_bridge::{from_js, to_js};
use ibex_value::Value;
use ibex_vm::abi::{IBEX_AOT_ABI_VERSION, IbexAotFn};
use ibex_vm::{Vm, VmConfig};

unsafe extern "C" {
    static app_aot_fns: Option<IbexAotFn>;
    static app_aot_num_fns: usize;
    static app_aot_ibc_hash: u64;
}
const APP_IBC: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/app.ibc"));

fn init_vm(use_aot: bool, fuel: u64) -> Vm {
    let mut vm = Vm::new(VmConfig {
        max_heap_bytes: 32 * 1024 * 1024,
        fuel_budget: fuel,
        ..VmConfig::default()
    })
    .unwrap();
    vm.load_module(APP_IBC.to_vec()).unwrap();
    if use_aot {
        unsafe {
            let slice = core::slice::from_raw_parts(
                core::ptr::addr_of!(app_aot_fns),
                app_aot_num_fns,
            );
            vm.register_aot_functions(app_aot_ibc_hash, IBEX_AOT_ABI_VERSION, slice)
                .unwrap();
        }
    }
    vm.run_loaded_module_stepped().unwrap();
    vm
}
```
- **Note on `app.ts` functions & fuel:** Top-level `function myHook(...) { ... }` in script mode (`is_script: true`) is retrieved via `let f = vm.get_global("myHook");` and called via `vm.call_value(f, Value::UNDEFINED, &[Value::from_i32(x), ...])` (or `to_js(&mut vm, &serde_struct)` / `from_js(&vm, val)`). For per-request bounded execution, call `vm.set_fuel_budget(fuel)` before each call (note: `from_js` takes `&Vm`, `to_js` takes `&mut Vm`).
- **Note on `kernel_ffi`:** Every exported `fooBar` in `kernel.ibx.ts` becomes a safe Rust function `kernel_ffi::foo_bar(...) -> Result<Ret, TrapError>` taking `&[T]` / `&mut [T]` slices (`In<T>` -> `&[T]`, `Out<T>` / `InOut<T>` -> `&mut [T]`, `StrSlice` -> `&[u8]`). If `kernel.ibx.ts` has top-level `const` / `comptime*Table` globals, `kernel_ffi` automatically initializes them (or provides `kernel_ffi::init_globals()`).
- **Note on `ibex-ts` authoring:** Run `/Users/ccheever/projects/ibex3/target/release/ibex3c --ibx --guide [topic]` (`overview`, `prelude`, `idioms`, `std/<mod>`) for `.ibx.ts` syntax & stdlib signatures.
