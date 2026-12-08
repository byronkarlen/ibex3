//! Pass 12 `ibex-seam` embed facade regression tests (Bugs C1–C7).

use ibex_compile::{CompileOptions, compile_source};
use ibex_seam::{EmbedError, IbexHost, SeamError, ibex_record};
use ibex_vm::{VmConfig, VmError};
use std::sync::Arc;

fn compile_js(src: &str) -> Vec<u8> {
    compile_source(
        src,
        &CompileOptions {
            is_typescript: false,
            ..Default::default()
        },
    )
    .expect("compile_source failed")
}

// Bug C7: macro hygiene under shadowed Result, Ok, vec, stringify, String
mod hygiene_test {
    #![allow(dead_code, unused_macros)]
    struct Result;
    struct Ok;
    struct String;
    macro_rules! vec { ($($t:tt)*) => { compile_error!("shadowed vec!") }; }
    macro_rules! stringify { ($($t:tt)*) => { compile_error!("shadowed stringify!") }; }

    ibex_seam::ibex_record! {
        #[derive(Clone, Debug, PartialEq)]
        pub struct HygienicRow {
            pub id: i32,
            pub tag: ::std::string::String,
        }
    }
}

ibex_record! {
    #[derive(Clone, Debug, PartialEq)]
    struct NumRow {
        i: i32,
        u: u32,
    }
}

#[test]
fn c1_c5_sparse_array_rejected_and_int_fields_validated() {
    let ibc = compile_js(
        r#"
        globalThis.sparseRows = function(_rows) {
            const a = [];
            a.length = 100000000;
            return a;
        };
        globalThis.badNums = function(mode) {
            if (mode === 0) return { i: 1.5, u: 1 };
            if (mode === 1) return { i: NaN, u: 1 };
            if (mode === 2) return { i: 5000000000, u: 1 };
            if (mode === 3) return { i: 1, u: -1 };
            if (mode === 4) return { i: 1, u: Infinity };
            return { i: -2147483648, u: 4294967295 };
        };
        globalThis.echo = function(r) {
            return badNums(r.i);
        };
        "#,
    );
    let mut host = IbexHost::from_ibc(ibc, VmConfig::default()).unwrap();

    // C1: sparse array with huge length must be rejected without host OOM abort.
    let err = host
        .call_records::<NumRow, NumRow>("sparseRows", &[])
        .expect_err("sparse array must be rejected");
    assert!(matches!(err, EmbedError::Seam(SeamError::TypeMismatch { .. })));

    // C5: non-integer / out-of-range i32/u32 fields must fail with TypeMismatch.
    for mode in 0..5 {
        let err = host
            .call_record::<NumRow, NumRow>("echo", &NumRow { i: mode, u: 0 })
            .expect_err("invalid i32/u32 must be rejected");
        assert!(
            matches!(err, EmbedError::Seam(SeamError::TypeMismatch { .. })),
            "mode {mode}: expected TypeMismatch, got {err:?}"
        );
    }
    let ok = host
        .call_record::<NumRow, NumRow>("echo", &NumRow { i: 5, u: 0 })
        .expect("exact i32::MIN and u32::MAX must succeed");
    assert_eq!(ok, NumRow { i: i32::MIN, u: u32::MAX });
}

#[test]
fn c2_c6_budget_oom_inert_error_and_safe_global_lookup() {
    let ibc = compile_js(
        r#"
        globalThis.toStringRan = 0;
        globalThis.throwHostile = function(buf) {
            globalThis.leakedBuf = buf;
            throw {
                toString() {
                    globalThis.toStringRan += 1;
                    return "pwned";
                }
            };
        };
        globalThis.spin = function() {
            while (true) {}
        };
        Object.defineProperty(globalThis, "boomGetter", {
            get() { throw new Error("getter-boom"); }
        });
        globalThis.checkDetached = function() {
            return globalThis.leakedBuf ? globalThis.leakedBuf.byteLength : -1;
        };
        globalThis.getRan = function() { return globalThis.toStringRan; };
        "#,
    );
    let cfg = VmConfig {
        fuel_budget: 50_000,
        ..VmConfig::default()
    };
    let mut host = IbexHost::from_ibc(ibc, cfg).unwrap();

    // C6: missing function lookup must not intern unbounded atoms.
    let atoms_before = host.vm().roots.atoms.cells.len();
    for i in 0..50 {
        let err = host
            .call_f64(&format!("definitely_missing_fn_{i}"), &[])
            .expect_err("missing fn");
        assert!(matches!(err, EmbedError::MissingFunction(_)));
    }
    assert_eq!(host.vm().roots.atoms.cells.len(), atoms_before);

    // C6: throwing global getter surfaces JsThrown instead of MissingFunction.
    let gerr = host
        .call_f64("boomGetter", &[])
        .expect_err("throwing getter must surface error");
    assert!(matches!(gerr, EmbedError::JsThrown(_)), "got {gerr:?}");

    // C2: call_with_shared_bytes detaches buffer before error formatting and never invokes guest toString().
    let shared: Arc<[u8]> = Arc::from(&b"hello"[..]);
    let terr = host
        .call_with_shared_bytes("throwHostile", shared)
        .expect_err("throwHostile must throw");
    assert!(matches!(terr, EmbedError::JsThrown(_)), "got {terr:?}");
    assert_eq!(host.call_f64("getRan", &[]).unwrap(), 0.0);
    assert_eq!(host.call_f64("checkDetached", &[]).unwrap(), 0.0);

    // C2: fuel exhaustion surfaces VmError::BudgetExceeded, not JsThrown.
    let berr = host
        .call_f64("spin", &[])
        .expect_err("spin must exhaust fuel");
    assert!(
        matches!(berr, EmbedError::Vm(VmError::BudgetExceeded)),
        "expected BudgetExceeded, got {berr:?}"
    );
}

#[test]
fn c4_call_str_uses_gc_heap_without_leaking_host_arena() {
    let ibc = compile_js(
        r#"
        globalThis.echoStr = function(s) { return s; };
        "#,
    );
    let cfg = VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        ..VmConfig::default()
    };
    let mut host = IbexHost::from_ibc(ibc, cfg).unwrap();
    let payload = "x".repeat(4096);
    // 2,000 * 4 KiB = 8 MiB > 4 MiB max_heap_bytes: would OOM if leaked in HostArena!
    for i in 0..2000 {
        let arg = format!("{i}:{payload}");
        let out = host.call_str("echoStr", &arg).expect("call_str must GC-reclaim");
        assert_eq!(out.len(), arg.len());
    }
}
