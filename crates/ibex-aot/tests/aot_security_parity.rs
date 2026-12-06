//! AOT security parity tests: verifies `ibex-aot` enforces the exact same freeze, seal,
//! non-extensibility, and cell-tag invariants as the interpreter across `PutByVal`,
//! `ArrayPush`, `PutOwnBySlot`, `LoadCell`, and `StoreCell`.

use ibex_aot::CompileAotOptions;
use ibex_compile::{CompileOptions, compile_source};
use ibex_vm::{ConsoleLevel, HostConsole, HostEnv, Vm, VmConfig};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, Mutex, OnceLock};

fn ensure_aot_rt_lib() -> PathBuf {
    static RT_LIB: OnceLock<PathBuf> = OnceLock::new();
    RT_LIB
        .get_or_init(|| {
            let ws_root = Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .parent()
                .unwrap();
            let status = Command::new("cargo")
                .args(["build", "-p", "ibex-aot-rt", "--release"])
                .current_dir(ws_root)
                .status()
                .expect("failed to build ibex-aot-rt");
            assert!(status.success(), "cargo build -p ibex-aot-rt --release failed");
            let lib = ws_root.join("target/release/libibex_aot_rt.a");
            assert!(lib.is_file(), "missing {}", lib.display());
            lib
        })
        .clone()
}

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "ibex_aot_sec_{}_{}",
            tag,
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&p);
        std::fs::create_dir_all(&p).unwrap();
        Self(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_interpreted(ibc: &[u8]) -> String {
    let logs = Arc::new(Mutex::new(Vec::<String>::new()));
    let logs_cb = logs.clone();
    let cfg = VmConfig {
        host_env: HostEnv {
            console: Some(HostConsole::new(move |lvl, msg| {
                if lvl == ConsoleLevel::Log {
                    logs_cb.lock().unwrap().push(msg.to_owned());
                }
            })),
            ..HostEnv::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    vm.run_module(ibc.to_vec()).unwrap();
    logs.lock().unwrap().join("\n")
}

#[test]
fn aot_freeze_seal_array_push_put_by_val_and_cell_guards_match_interpreter() {
    let dir = TempDir::new("freeze_parity");
    let rt = ensure_aot_rt_lib();
    let src = r#"
function testFrozenDoubleArr() {
  const a = [1, 2, 3];
  Object.freeze(a);
  let putErr = "none";
  let pushErr = "none";
  try { a[0] = 99; } catch (e) { putErr = e.name; }
  try { a.push(4); } catch (e) { pushErr = e.name; }
  return putErr + ":" + pushErr + ":" + a.join(",");
}

function testFrozenValArr() {
  const a = ["x", "y"];
  Object.freeze(a);
  let putErr = "none";
  let pushErr = "none";
  try { a[1] = "z"; } catch (e) { putErr = e.name; }
  try { a.push("w"); } catch (e) { pushErr = e.name; }
  return putErr + ":" + pushErr + ":" + a.join(",");
}

function testSealedArr() {
  const a = [10, 20];
  Object.seal(a);
  a[0] = 11;
  let pushErr = "none";
  let extendErr = "none";
  try { a.push(30); } catch (e) { pushErr = e.name; }
  try { a[2] = 30; } catch (e) { extendErr = e.name; }
  return pushErr + ":" + extendErr + ":" + a.length + ":" + a.join(",");
}

function testCellRoundTrip() {
  let acc = 10;
  const inc = (d) => { acc += d; return acc; };
  return inc(5) + inc(7);
}

console.log([
  testFrozenDoubleArr(),
  testFrozenValArr(),
  testSealedArr(),
  testCellRoundTrip(),
].join("|"));
"#;
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    let c_src = ibex_aot::emit_c_module(&ibc).unwrap();
    assert!(
        c_src.contains("FLAG_FROZEN") && c_src.contains("PTAG_CELL"),
        "expected FLAG_FROZEN and PTAG_CELL defense-in-depth guards in emitted AOT C"
    );
    let interp_out = run_interpreted(&ibc);
    assert_eq!(
        interp_out,
        "TypeError:TypeError:1,2,3|TypeError:TypeError:x,y|TypeError:TypeError:2:11,20|37"
    );

    let bin = dir.path().join("freeze_parity_bin");
    ibex_aot::compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    let out = Command::new(&bin).output().unwrap();
    assert!(
        out.status.success(),
        "AOT binary failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), interp_out);
}

#[test]
fn aot_backward_exception_handler_charges_fuel_and_terminates() {
    use ibex_bc::{Emitter, ExceptionHandler, FuncBuild, ModuleBuilder, Opcode};

    let rt = ensure_aot_rt_lib();
    let dir = TempDir::new("backward_exc");

    let mut mb = ModuleBuilder::new();
    let s_main = mb.intern_string("main");
    let mut em = Emitter::new();
    em.emit_u8(Opcode::LoadUndef, 0);
    em.emit_u8(Opcode::Throw, 0);
    let code = em.finish();
    let code_len = code.len() as u32;
    let fid = mb.add_function(FuncBuild {
        name_str: s_main,
        num_regs: 2,
        num_params: 0,
        num_ics: 0,
        num_upvalues: 0,
        flags: 0,
        code,
        handlers: vec![ExceptionHandler {
            try_start: 0,
            try_end: code_len,
            handler_pc: 0,
            exc_reg: 1,
            pad: 0,
        }],
    });
    mb.set_entry(fid as u32);
    let ibc = mb.finish();

    let c_src = ibex_aot::emit_c_module(&ibc).unwrap();
    assert!(
        c_src.contains("L_aot_throw") && c_src.contains("ibex_slow_budget"),
        "expected AOT exception handler dispatch to enforce fuel budget check"
    );

    let bin = dir.path().join("backward_exc_bin");
    ibex_aot::compile_aot_binary(
        &ibc,
        &bin,
        &CompileAotOptions {
            rt_lib_path: Some(rt),
            ubsan: true,
            ..Default::default()
        },
    )
    .unwrap();
    let out = Command::new(&bin)
        .args(["--fuel", "200"])
        .output()
        .unwrap();
    assert!(
        !out.status.success(),
        "AOT binary must terminate with non-zero status on fuel exhaustion"
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("fuel") || stderr.contains("budget") || stderr.contains("Budget"),
        "expected budget exhaustion error from AOT binary, got stderr: {stderr}"
    );
}
