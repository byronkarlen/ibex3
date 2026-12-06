//! Soundness and ergonomics tests for LLP 0007.002 generic descriptor `CapFast` leaves
//! and `with_fast_host_ctx` move-safety (`std::mem::swap`).

use ibex_compile::{CompileOptions, compile_source};
use ibex_seam::direct::alloc_shared_uint8_array_from_arc;
use ibex_vm::{Vm, VmConfig};
use std::collections::HashMap;
use std::sync::Arc;

fn eval_num(vm: &mut Vm, src: &str) -> f64 {
    let wrapped = format!("globalThis.__r = (() => {{\n{src}\n}})();");
    let ibc = compile_source(&wrapped, &CompileOptions::default()).expect("compile failed");
    vm.run_module(ibc).expect("eval failed");
    vm.get_global("__r").as_f64().expect("expected f64")
}

#[test]
fn slice_fast_leaves_str_encodings_utf8_latin1_utf16_surrogates_and_slices() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // Stateless generic leaves: UTF-8 byte len, char count, measureText, hasPrefix (bool)
    let (utf8_len, _) = vm
        .mint_fast_host_cap("utf8Len", |s: &str| s.len() as f64)
        .unwrap();
    vm.set_global("utf8Len", utf8_len).unwrap();
    let (char_len, _) = vm
        .mint_fast_host_cap("charLen", |s: &str| s.chars().count() as f64)
        .unwrap();
    vm.set_global("charLen", char_len).unwrap();
    let (measure, _) = vm
        .mint_fast_host_cap("measure", |s: &str, sz: f64| (s.chars().count() as f64) * sz)
        .unwrap();
    vm.set_global("measure", measure).unwrap();
    let (starts_with, _) = vm
        .mint_fast_host_cap("startsWith", |s: &str, p: &str| s.starts_with(p))
        .unwrap();
    vm.set_global("startsWith", starts_with).unwrap();
    let (emit3, _) = vm
        .mint_fast_host_cap("emit3", |tag: &str, x: f64, y: f64| {
            (tag.len() as f64) + x * 10.0 + y
        })
        .unwrap();
    vm.set_global("emit3", emit3).unwrap();

    // Critical Latin-1 trap: "\xC3\xA9" is TWO Latin-1 characters ('Ã', '©') = 4 UTF-8 bytes,
    // NEVER mis-decoded as single UTF-8 'é' (2 UTF-8 bytes / 1 char)!
    let res = eval_num(
        &mut vm,
        r#"
        let ok = 0;
        if (utf8Len("") === 0) ok += 1;
        if (utf8Len("hello") === 5) ok += 1;
        if (utf8Len("\xC3\xA9") === 4 && charLen("\xC3\xA9") === 2) ok += 1;
        if (utf8Len("caf\xE9") === 5 && charLen("caf\xE9") === 4) ok += 1;
        if (utf8Len("日本語🚀") === 13 && charLen("日本語🚀") === 4) ok += 1;
        // Lone surrogate -> U+FFFD (3 UTF-8 bytes, 1 char)
        if (utf8Len("\uD800") === 3 && charLen("\uD800") === 1) ok += 1;
        // StringSlice fast path
        let big = "prefix_" + "abcdefghij".repeat(40) + "_suffix";
        let sl = big.slice(7, 17);
        if (utf8Len(sl) === 10 && startsWith(sl, "abcde") === true && startsWith(sl, "xyz") === false) ok += 1;
        // Long Latin-1 (>256 B) and long UTF-16 (>128 CU) cleanly bail to fallback
        let longL1 = "\xE9".repeat(300);
        if (utf8Len(longL1) === 600 && charLen(longL1) === 300) ok += 1;
        let longU16 = "日".repeat(200);
        if (utf8Len(longU16) === 600 && charLen(longU16) === 200) ok += 1;
        // Huge ASCII (>65536 B) cleanly bails to fallback
        let huge = "a".repeat(70000);
        if (utf8Len(huge) === 70000) ok += 1;
        // Coercion fallback on non-string arg
        if (utf8Len(12345) === 5 && measure("hello", 12) === 60 && emit3("draw", 3, 4) === 38) ok += 1;
        return ok;
        "#,
    );
    assert_eq!(res, 11.0);
}

#[test]
fn slice_fast_leaves_bytes_shared_bytes_empty_and_transfer_during_coercion() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    let (sum_bytes, _) = vm
        .mint_fast_host_cap("sumBytes", |b: &[u8]| {
            b.iter().map(|&x| x as f64).sum::<f64>()
        })
        .unwrap();
    vm.set_global("sumBytes", sum_bytes).unwrap();
    let (sum_scaled, _) = vm
        .mint_fast_host_cap("sumScaled", |b: &[u8], k: f64| {
            b.iter().map(|&x| x as f64).sum::<f64>() * k
        })
        .unwrap();
    vm.set_global("sumScaled", sum_scaled).unwrap();

    let shared = Arc::<[u8]>::from(&[10u8, 20, 30, 40][..]);
    let (shared_ta, _ab) = alloc_shared_uint8_array_from_arc(&mut vm, shared).unwrap();
    vm.set_global("sharedBuf", shared_ta).unwrap();

    let res = eval_num(
        &mut vm,
        r#"
        let ok = 0;
        // Writable Uint8Array, subarray, empty Uint8Array(0), SharedBytes RO, ArrayBuffer fallback
        let u8 = new Uint8Array([1, 2, 3, 4, 5]);
        if (sumBytes(u8) === 15) ok += 1;
        if (sumBytes(u8.subarray(1, 4)) === 9) ok += 1;
        if (sumBytes(new Uint8Array(0)) === 0) ok += 1;
        if (sumBytes(sharedBuf) === 100 && sumScaled(sharedBuf, 2) === 200) ok += 1;
        if (sumBytes(u8.buffer) === 15) ok += 1;

        // Resizable ArrayBuffer safely falls back
        let rab = new ArrayBuffer(4, { maxByteLength: 16 });
        let rview = new Uint8Array(rab);
        rview[0] = 7; rview[1] = 8;
        if (sumBytes(rview) === 15) ok += 1;

        // Non-buffer throws TypeError
        let threwType = 0;
        try { sumBytes("not-a-buffer"); } catch (e) { if (e instanceof TypeError) threwType = 1; }
        ok += threwType;

        // Astra #3: ArrayBuffer.transfer() called inside 2nd arg's valueOf() coercion MUST NOT UAF
        // and MUST throw TypeError("ArrayBuffer is detached")!
        let ab = new ArrayBuffer(8);
        let view = new Uint8Array(ab);
        view[0] = 99;
        let threwDetached = 0;
        try {
            sumScaled(view, { valueOf() { ab.transfer(); return 2; } });
        } catch (e) {
            if (e instanceof TypeError) threwDetached = 1;
        }
        ok += threwDetached;
        return ok;
        "#,
    );
    assert_eq!(res, 8.0);
}

#[test]
fn stateful_generic_leaves_returns_and_mem_swap_move_safety() {
    struct Store {
        scores: HashMap<String, f64>,
        hits: u32,
        total_bytes: usize,
    }
    let mut store = Store {
        scores: HashMap::from([("alpha".into(), 42.5), ("beta".into(), 99.0)]),
        hits: 0,
        total_bytes: 0,
    };

    let mut vm1 = Vm::new(VmConfig::default()).unwrap();
    let mut vm2 = Vm::new(VmConfig::default()).unwrap();

    // 1. Stateful Option<f64>, bool, (), and &[u8] leaves
    let res = vm1
        .with_fast_host_ctx(
            &mut store,
            |b| {
                b.bind_global("lookup", |st: &mut Store, k: &str| -> Option<f64> {
                    st.hits += 1;
                    st.scores.get(k).copied()
                })?;
                b.bind_global("hasKey", |st: &mut Store, k: &str| -> bool {
                    st.scores.contains_key(k)
                })?;
                b.bind_global("ingest", |st: &mut Store, buf: &[u8]| {
                    st.total_bytes += buf.len();
                })?;
                Ok(())
            },
            |vm| {
                eval_num(
                    vm,
                    r#"
                    let ok = 0;
                    if (lookup("alpha") === 42.5) ok += 1;
                    if (lookup("missing") === undefined) ok += 1;
                    if (hasKey("beta") === true && hasKey("nope") === false) ok += 1;
                    if (ingest(new Uint8Array([1, 2, 3, 4])) === undefined) ok += 1;
                    return ok;
                    "#,
                )
            },
        )
        .unwrap();
    assert_eq!(res, 4.0);
    assert_eq!(store.hits, 2);
    assert_eq!(store.total_bytes, 4);

    // 2. Astra #1 soundness regression test: `std::mem::swap(vm, &mut vm2)` inside `run`!
    // After `with_fast_host_ctx` returns, `vm2` holds the VM that originally minted `leakedCap`.
    // Calling `leakedCap` on `vm2` MUST throw revoked TypeError (never dereference dangling `store`)!
    {
        let mut ephemeral = Store {
            scores: HashMap::new(),
            hits: 777,
            total_bytes: 0,
        };
        vm1.with_fast_host_ctx(
            &mut ephemeral,
            |b| {
                b.bind_global("leakedCap", |st: &mut Store, k: &str| -> f64 {
                    st.hits as f64 + k.len() as f64
                })?;
                Ok(())
            },
            |vm| {
                // Verify callable inside scope
                assert_eq!(eval_num(vm, r#"return leakedCap("hi");"#), 779.0);
                // Swap the VM out!
                core::mem::swap(vm, &mut vm2);
            },
        )
        .unwrap();
    } // `ephemeral` is dropped here!

    // `vm2` now holds the swapped-out VM with `globalThis.leakedCap`.
    // Calling it MUST fail cleanly as revoked on both fast path ("hi") and slow path (123)!
    let revoked = eval_num(
        &mut vm2,
        r#"
        let errs = 0;
        try { leakedCap("hi"); } catch (e) { if (e instanceof TypeError) errs += 1; }
        try { leakedCap(123); } catch (e) { if (e instanceof TypeError) errs += 1; }
        return errs;
        "#,
    );
    assert_eq!(revoked, 2.0);

    // 3. Prove 0 slow_call_cnt for hot ASCII, Latin-1, UTF-16, StringSlice, Uint8Array, and SharedBytes!
    let mut vm3 = Vm::new(VmConfig::default()).unwrap();
    let (m_str, _) = vm3
        .mint_fast_host_cap("mStr", |s: &str, k: f64| (s.len() as f64) * k)
        .unwrap();
    vm3.set_global("mStr", m_str).unwrap();
    let (m_bytes, _) = vm3
        .mint_fast_host_cap("mBytes", |b: &[u8]| b.len() as f64)
        .unwrap();
    vm3.set_global("mBytes", m_bytes).unwrap();
    let shared3 = Arc::<[u8]>::from(&[1u8, 2, 3, 4, 5][..]);
    let (shared_ta3, _) = alloc_shared_uint8_array_from_arc(&mut vm3, shared3).unwrap();
    vm3.set_global("shared3", shared_ta3).unwrap();
    let setup_ibc = compile_source(
        r#"
        globalThis.__u8 = new Uint8Array(16);
        globalThis.__sub = globalThis.__u8.subarray(2, 10);
        globalThis.__sl = ("prefix_" + "abcdefghij".repeat(20)).slice(7, 17);
        globalThis.__hot = function() {
            let a = 0;
            for (let i = 0; i < 100; i++) {
                a += mStr("hello", 2) + mStr("caf\xE9", 1) + mStr("日🚀", 1) + mStr(__sl, 1);
                a += mBytes(__u8) + mBytes(__sub) + mBytes(shared3);
            }
            return a;
        };
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm3.run_module(setup_ibc).unwrap();
    let f_hot = vm3.get_global("__hot");
    let before = vm3.slow_call_cnt;
    let out = vm3
        .call_value(f_hot, ibex_value::Value::UNDEFINED, &[])
        .unwrap()
        .as_f64()
        .unwrap();
    let after = vm3.slow_call_cnt;
    assert_eq!(out, 100.0 * (10.0 + 5.0 + 7.0 + 10.0 + 16.0 + 8.0 + 5.0));
    assert_eq!(
        after, before,
        "expected ZERO slow calls for ASCII/Latin-1/UTF-16/StringSlice/Uint8Array/SharedBytes fast leaves, got {}",
        after - before
    );
}

#[test]
fn cap_fast_f64_val_1_to_4_return_types_coercion_and_revocation() {
    struct Acc {
        sum: f64,
        calls: u32,
    }
    let mut acc = Acc { sum: 0.0, calls: 0 };
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // Register stateless + stateful pure-f64 leaves across arities 1..4 returning
    // (), bool, Option<f64>, i32, u32 (CAP_FAST_F64_VAL_1..4).
    let (f_i32, _) = vm
        .mint_fast_host_cap("fI32", |a: f64| (a as i32) * 2)
        .unwrap();
    vm.set_global("fI32", f_i32).unwrap();
    let (f_u32, _) = vm
        .mint_fast_host_cap("fU32", |a: f64, b: f64| (a as u32).wrapping_add(b as u32))
        .unwrap();
    vm.set_global("fU32", f_u32).unwrap();

    let res = vm
        .with_fast_host_ctx(
            &mut acc,
            |b| {
                b.bind_global("add3Void", |st: &mut Acc, a: f64, x: f64, y: f64| {
                    st.sum += a + x + y;
                    st.calls += 1;
                })?;
                b.bind_global("inBox4", |_st: &mut Acc, x: f64, y: f64, w: f64, h: f64| -> bool {
                    x >= 0.0 && y >= 0.0 && x < w && y < h
                })?;
                b.bind_global("maybePos", |_st: &mut Acc, x: f64, y: f64| -> Option<f64> {
                    if x > y { Some(x - y) } else { None }
                })?;
                Ok(())
            },
            |vm| {
                let ibc = compile_source(
                    r#"
                    globalThis.__hotVal = function() {
                        let ok = 0;
                        for (let i = 0; i < 64; i++) {
                            if (add3Void(i, 1, 2) === undefined) ok += 1;
                            if (inBox4(1, 2, 10, 10) === true && inBox4(-1, 2, 10, 10) === false) ok += 1;
                            if (maybePos(5, 2) === 3 && maybePos(1, 2) === undefined) ok += 1;
                            if (fI32(-7) === -14 && fU32(10, 20) === 30) ok += 1;
                            ok += Math.floor(Math.sqrt(Math.abs(-16))) + Math.ceil(0.2);
                        }
                        return ok;
                    };
                    "#,
                    &CompileOptions::default(),
                )
                .unwrap();
                vm.run_module(ibc).unwrap();
                let f = vm.get_global("__hotVal");
                let before = vm.slow_call_cnt;
                let out = vm
                    .call_value(f, ibex_value::Value::UNDEFINED, &[])
                    .unwrap()
                    .as_f64()
                    .unwrap();
                let after = vm.slow_call_cnt;
                assert_eq!(
                    after, before,
                    "expected ZERO slow calls for CAP_FAST_F64_VAL_1..4 + Math.{{sqrt,abs,floor,ceil}}, got {}",
                    after - before
                );
                // Coercion slow-path parity: string/bool/missing args still ToNumber cleanly.
                let coerced = eval_num(
                    vm,
                    r#"
                    let n = 0;
                    if (fI32("9") === 18) n += 1;
                    if (fU32("4", true) === 5) n += 1;
                    if (inBox4("1", "2", "10", "10") === true) n += 1;
                    if (maybePos("8", "3") === 5) n += 1;
                    add3Void("10", "20", "30");
                    return n;
                    "#,
                );
                assert_eq!(coerced, 4.0);
                out
            },
        )
        .unwrap();
    assert_eq!(res, 64.0 * 9.0);
    assert_eq!(acc.calls, 65);
    assert_eq!(acc.sum, (0..64).map(|i| (i + 3) as f64).sum::<f64>() + 60.0);

    // Revocation after scope exit must throw TypeError on both fast and slow paths.
    let revoked = eval_num(
        &mut vm,
        r#"
        let errs = 0;
        try { add3Void(1, 2, 3); } catch (e) { if (e instanceof TypeError) errs += 1; }
        try { add3Void("1", 2, 3); } catch (e) { if (e instanceof TypeError) errs += 1; }
        try { inBox4(1, 2, 3, 4); } catch (e) { if (e instanceof TypeError) errs += 1; }
        try { maybePos(5, 1); } catch (e) { if (e instanceof TypeError) errs += 1; }
        return errs;
        "#,
    );
    assert_eq!(revoked, 4.0);
}

/// Wave 6 (`LLP 0007.008`): register-ABI `(&str, ...)` CapFast leaves (`CAP_FAST_STR_VAL_1`,
/// `CAP_FAST_STR_F64_VAL`, `CAP_FAST_STR_F64_2_VAL`) across inline ASCII, marked/old-space
/// strings after major GC, Latin-1, UTF-16 surrogate pairs & lone surrogates, `StringSlice`,
/// coercion fallback, and scope-exit revocation.
#[test]
fn register_abi_str_cap_fast_leaves_utf8_gc_and_revocation() {
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_vm::{Vm, VmConfig};

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let mut seen: Vec<(String, f64, f64)> = Vec::new();

    // Pre-allocate an ASCII string and promote it to old space via major GC before running!
    let pre_ibc = compile_source(
        r#"
        globalThis.OLD_ASCII = "promoted-old-space-ascii-key-0123456789";
        globalThis.LONG_ASCII = "abcdefghijklmnopqrstuvwxyz0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ_long_key_tail";
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(pre_ibc).unwrap();
    vm.heap.collect_major(&mut vm.roots).unwrap(); // promotes OLD_ASCII / LONG_ASCII into old space (and exercises mark bits)

    let out = vm
        .with_fast_host_ctx(
            &mut seen,
            |b| {
                b.bind_global("isBlocked", |_st: &mut Vec<(String, f64, f64)>, s: &str| -> bool {
                    s == "bad" || s.starts_with("promoted-")
                })?;
                b.bind_global("tierOf", |_st: &mut Vec<(String, f64, f64)>, s: &str| -> Option<f64> {
                    match s {
                        "" => Some(0.0),
                        "caf\u{00e9}" => Some(1.0),
                        "hi\u{1f680}!" => Some(2.0),
                        "\u{fffd}" => Some(3.0),
                        k if k.len() > 30 => Some(k.len() as f64),
                        _ => None,
                    }
                })?;
                b.bind_global("logAlert", |st: &mut Vec<(String, f64, f64)>, svc: &str, sev: f64| {
                    st.push((svc.to_owned(), sev, 0.0));
                })?;
                b.bind_global("emitDraw", |st: &mut Vec<(String, f64, f64)>, tag: &str, x: f64, y: f64| -> f64 {
                    st.push((tag.to_owned(), x, y));
                    (tag.len() as f64) + x + y
                })?;
                Ok(())
            },
            |vm| {
                let ibc = compile_source(
                    r#"
                    globalThis.__runStrFast = function() {
                        let ok = 0;
                        const sliced = LONG_ASCII.slice(4, 24);
                        for (let i = 0; i < 32; i++) {
                            if (isBlocked("bad") === true && isBlocked("good") === false) ok += 1;
                            if (isBlocked(OLD_ASCII) === true) ok += 1;
                            if (tierOf("") === 0 && tierOf("nope") === undefined) ok += 1;
                            if (tierOf(OLD_ASCII) === OLD_ASCII.length) ok += 1;
                            if (tierOf(LONG_ASCII) === LONG_ASCII.length) ok += 1;
                            if (tierOf("caf\u00e9") === 1) ok += 1;
                            if (tierOf("hi\uD83D\uDE80!") === 2) ok += 1;
                            if (tierOf("\uD800") === 3) ok += 1;
                            if (emitDraw(sliced, 1.5, 2.5) === 24.0) ok += 1;
                            logAlert("auth", 5);
                        }
                        return ok;
                    };
                    "#,
                    &CompileOptions::default(),
                )
                .unwrap();
                vm.run_module(ibc).unwrap();
                let f = vm.get_global("__runStrFast");
                let before = vm.slow_call_cnt;
                let res = vm
                    .call_value(f, ibex_value::Value::UNDEFINED, &[])
                    .unwrap()
                    .as_f64()
                    .unwrap();
                let after = vm.slow_call_cnt;
                assert_eq!(
                    after, before,
                    "expected ZERO slow calls for CAP_FAST_STR_* leaves (ASCII, marked old-space, Latin-1, UTF-16, lone surrogate, StringSlice), got {}",
                    after - before
                );
                // Coercion slow-path parity (non-string arg0 / non-number arg1..2)
                let coerced = eval_num(
                    vm,
                    r#"
                    let n = 0;
                    if (isBlocked(123) === false) n += 1;
                    if (tierOf(null) === undefined) n += 1;
                    if (emitDraw(99, "1.5", "2.5") === 6.0) n += 1;
                    logAlert(42, "7");
                    return n;
                    "#,
                );
                assert_eq!(coerced, 3.0);
                res
            },
        )
        .unwrap();

    assert_eq!(out, 32.0 * 9.0);
    assert_eq!(seen.len(), 66);
    assert_eq!(seen[seen.len() - 2], ("99".to_owned(), 1.5, 2.5));
    assert_eq!(seen[seen.len() - 1], ("42".to_owned(), 7.0, 0.0));

    // Scope-exit revocation must throw TypeError on fast & slow paths.
    let revoked = eval_num(
        &mut vm,
        r#"
        let errs = 0;
        try { isBlocked("bad"); } catch (e) { if (e instanceof TypeError) errs += 1; }
        try { tierOf("caf\u00e9"); } catch (e) { if (e instanceof TypeError) errs += 1; }
        try { logAlert("auth", 1); } catch (e) { if (e instanceof TypeError) errs += 1; }
        try { emitDraw("sp", 1, 2); } catch (e) { if (e instanceof TypeError) errs += 1; }
        return errs;
        "#,
    );
    assert_eq!(revoked, 4.0);
}

/// Wave 7 (`LLP 0007.009`): register-ABI `CAP_FAST_STR_RET_1` leaves (`(&str) -> &str | Option<&str> | String`),
/// single-pass SWAR nursery return rollback on non-ASCII, ZST vs capturing stateful closures,
/// and `RevokeGuard` overflow (> 16 scoped caps) revocation.
#[test]
fn cap_fast_str_ret_1_zst_capturing_and_revoke_guard_overflow() {
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_vm::{Vm, VmConfig};

    struct Ctx {
        region: String,
        invocations: usize,
        bias_sum: f64,
    }
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let (stateless_echo, _) = vm
        .mint_fast_host_cap("echoOwned", |s: &str| -> String { format!("ok:{s}") })
        .unwrap();
    vm.set_global("echoOwned", stateless_echo).unwrap();

    let pre = compile_source(
        r#"globalThis.OLD_CODE = "us-east-1-promoted-old-space";"#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(pre).unwrap();
    vm.heap.collect_major(&mut vm.roots).unwrap();

    let mut ctx = Ctx {
        region: "us-east-1-virginia".to_owned(),
        invocations: 0,
        bias_sum: 0.0,
    };
    let capture_bias = 100.0f64;

    let res = vm
        .with_fast_host_ctx(
            &mut ctx,
            |b| {
                b.bind_global_str("lookupReg", |st, code| {
                    st.invocations += 1;
                    match code {
                        "nonascii" => "caf\u{00e9}-region",
                        "empty" => "",
                        "one" => "X",
                        _ => st.region.as_str(),
                    }
                })?;
                b.bind_global_opt_str("kvLookup", |st, key| {
                    st.invocations += 1;
                    if key == "hit" || key.starts_with("us-east-1") {
                        Some(st.region.as_str())
                    } else if key == "caf\u{00e9}" {
                        Some("lat1-ok")
                    } else if key == "hi\u{1f680}!" {
                        Some("emoji-ok")
                    } else {
                        None
                    }
                })?;
                // Capturing (non-ZST) stateful closure vs ZST stateful closure
                b.bind_global("addCap", move |st: &mut Ctx, x: f64| -> f64 {
                    st.bias_sum += x + capture_bias;
                    x + capture_bias
                })?;
                b.bind_global("addZst", |st: &mut Ctx, x: f64| -> f64 {
                    st.bias_sum += x;
                    x * 2.0
                })?;
                b.bind_global("strCap", move |st: &mut Ctx, s: &str| -> f64 {
                    st.bias_sum += (s.len() as f64) + capture_bias;
                    (s.len() as f64) + capture_bias
                })?;
                // Bind 15 more caps to exceed RevokeGuard's 16-entry inline buffer (total = 20)
                for i in 0..15u32 {
                    let name = format!("extraCap{i}");
                    b.bind_global(&name, move |_st: &mut Ctx, x: f64| -> f64 {
                        x + (i as f64)
                    })?;
                }
                Ok(())
            },
            |vm| {
                let ibc = compile_source(
                    r#"
                    globalThis.__runW7 = function() {
                        let ok = 0;
                        const sl = OLD_CODE.slice(0, 9);
                        for (let i = 0; i < 16; i++) {
                            if (lookupReg("a") === "us-east-1-virginia") ok += 1;
                            if (lookupReg("empty") === "" && lookupReg("one") === "X") ok += 1;
                            if (kvLookup("hit") === "us-east-1-virginia" && kvLookup("miss") === undefined) ok += 1;
                            if (kvLookup(OLD_CODE) === "us-east-1-virginia") ok += 1;
                            if (kvLookup(sl) === "us-east-1-virginia") ok += 1;
                            if (kvLookup("caf\u00e9") === "lat1-ok") ok += 1;
                            if (kvLookup("hi\uD83D\uDE80!") === "emoji-ok") ok += 1;
                            if (echoOwned("hi") === "ok:hi") ok += 1;
                            if (addCap(5) === 105 && addZst(5) === 10 && strCap("abcd") === 104) ok += 1;
                            if (extraCap0(1) === 1 && extraCap14(1) === 15) ok += 1;
                        }
                        return ok;
                    };
                    "#,
                    &CompileOptions::default(),
                )
                .unwrap();
                vm.run_module(ibc).unwrap();
                let f = vm.get_global("__runW7");
                let before = vm.slow_call_cnt;
                let out = vm
                    .call_value(f, ibex_value::Value::UNDEFINED, &[])
                    .unwrap()
                    .as_f64()
                    .unwrap();
                let after = vm.slow_call_cnt;
                assert_eq!(
                    after, before,
                    "expected ZERO slow calls for CAP_FAST_STR_RET_1 + ZST/capturing caps, got {}",
                    after - before
                );
                // Non-ASCII return rollback/stash must invoke closure EXACTLY ONCE + return valid UTF-16.
                let non_ascii = eval_num(
                    vm,
                    r#"
                    const r = lookupReg("nonascii");
                    return (r === "caf\u00e9-region" && kvLookup(123) === undefined) ? 1 : 0;
                    "#,
                );
                assert_eq!(non_ascii, 1.0);
                out
            },
        )
        .unwrap();

    assert_eq!(res, 16.0 * 10.0);
    // 16 * (3 lookupReg + 6 kvLookup) + 1 nonascii + 1 coerced kvLookup = 146 exact invocations!
    assert_eq!(ctx.invocations, 16 * 9 + 2);
    assert_eq!(ctx.bias_sum, 16.0 * (105.0 + 5.0 + 104.0));

    // ALL 20 scoped caps (including overflow slots 16..20!) must be revoked after scope exit.
    let revoked = eval_num(
        &mut vm,
        r#"
        let errs = 0;
        for (const fn of [lookupReg, kvLookup, addCap, addZst, strCap, extraCap0, extraCap14]) {
            try { fn("hit"); } catch (e) { if (e instanceof TypeError) errs += 1; }
        }
        return errs;
        "#,
    );
    assert_eq!(revoked, 7.0);
}
