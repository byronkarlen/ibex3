//! Pass 3 security hardening & defense-in-depth adversarial regression tests (`LLP 0013.000 §2.7`).
//!
//! Covers:
//! - Fast-path & Web API hardening (`Array.prototype.pop` slot clearing, `TextEncoder.encodeInto`
//!   moving-GC rooting & non-Uint8/frozen rejection, `TextDecoder` option order, `URL`/`Headers`
//!   getter error propagation, `DataView` bounds, long string `Map`/`Set` keys)
//! - `IBS0` v10 snapshot validator hardening (`BoxedDouble` NaN-tag smuggling, non-zero `tpl[0..8]`,
//!   null `Array.storage`, non-EMPTY slack slots, unauthorized `FLAG_WEAK_ENTRIES`, unfrozen
//!   intrinsics in `locked_down=1` snapshots re-hardened on restore while keeping user globals
//!   writable, `CapTable::clear()` stale handle non-aliasing)
//! - Backward `ExceptionHandler` zero-fuel infinite-loop defeat in bytecode execution
//! - ES2024 Proxy trap invariants (`defineProperty`, `getOwnPropertyDescriptor`, `get` receiver
//!   forwarding, prototype-chain `set` trap forwarding) & exotic Array `Object.defineProperty`
//! - `HostEnv::timer_resolution_us` opt-in timing side-channel quantization

use ibex_bc::{Emitter, ExceptionHandler, FuncBuild, ModuleBuilder, Opcode};
use ibex_compile::{CompileOptions, compile_source};
use ibex_heap::{
    ArrayCell, CellHeader, DEFAULT_MAX_HEAP_BYTES, FLAG_FROZEN, FLAG_WEAK_ENTRIES,
};
use ibex_value::{FIRST_TAG_BITS, HeapPtr32, SmallValue, Value};
use ibex_vm::snapshot::snapshot_checksum;
use ibex_vm::cap_table::CapTable;
use ibex_vm::host::{HostClock, HostEnv};
use ibex_vm::object::get_prop_by_atom;
use ibex_vm::shape::SHAPE_FLAG_DICT;
use ibex_vm::{Vm, VmConfig, VmError, save_snapshot};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

const IBS0_HEADER_LEN: usize = 16;

fn eval_global(vm: &mut Vm, src: &str, name: &str) -> String {
    let ibc = compile_source(src, &CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a = vm.roots.atoms.intern(name);
    let v = get_prop_by_atom(vm, g, a);
    vm.format_value(v)
}

fn resign_ibs0(snap: &mut [u8]) {
    let cksum = snapshot_checksum(&snap[IBS0_HEADER_LEN..]);
    snap[8..16].copy_from_slice(&cksum.to_le_bytes());
}

struct Ibs0Layout {
    tpl_off: usize,
    old_start: u32,
    old_off: usize,
}

fn locate_ibs0_heap_sections(snap: &[u8]) -> Ibs0Layout {
    let mut pos = IBS0_HEADER_LEN;
    let rd_u8 = |p: &mut usize| -> u8 {
        let v = snap[*p];
        *p += 1;
        v
    };
    let rd_u16 = |p: &mut usize| -> u16 {
        let v = u16::from_le_bytes(snap[*p..*p + 2].try_into().unwrap());
        *p += 2;
        v
    };
    let rd_u32 = |p: &mut usize| -> u32 {
        let v = u32::from_le_bytes(snap[*p..*p + 4].try_into().unwrap());
        *p += 4;
        v
    };
    let skip_bytes = |p: &mut usize| {
        let n = rd_u32(p) as usize;
        *p += n;
    };

    let _locked_down = rd_u8(&mut pos);
    pos += 8; // rng_state
    let intr_len = rd_u32(&mut pos) as usize;
    pos += intr_len * 4;
    let _host_slots = rd_u32(&mut pos);

    let atom_len = rd_u32(&mut pos) as usize;
    for _ in 0..atom_len {
        skip_bytes(&mut pos); // name
        pos += 4 + 1 + 4; // cell + tag + sid
    }

    let sym_desc_len = rd_u32(&mut pos) as usize;
    for _ in 0..sym_desc_len {
        if rd_u8(&mut pos) == 1 {
            skip_bytes(&mut pos);
        }
    }
    let sym_global_len = rd_u32(&mut pos) as usize;
    for _ in 0..sym_global_len {
        skip_bytes(&mut pos);
        pos += 4;
    }

    let _proto_epoch = rd_u32(&mut pos);
    let _frozen_empty = rd_u32(&mut pos);
    let shape_len = rd_u32(&mut pos) as usize;
    for _ in 0..shape_len {
        pos += 4 * 5 + 1; // id, parent, key, slot, prop_count, attrs
        let flags = rd_u16(&mut pos);
        let tr_len = rd_u32(&mut pos) as usize;
        pos += tr_len * (4 + 1 + 4);
        if (flags & SHAPE_FLAG_DICT) != 0 {
            let map_len = rd_u32(&mut pos) as usize;
            pos += map_len * (4 + 4 + 1);
        }
    }

    let tpl_len = rd_u32(&mut pos) as usize;
    let tpl_off = pos;
    pos += tpl_len;

    let old_start = rd_u32(&mut pos);
    let _old_in_b = rd_u8(&mut pos);
    let _old_len = rd_u32(&mut pos) as usize;
    let old_off = pos;

    Ibs0Layout {
        tpl_off,
        old_start,
        old_off,
    }
}

fn cell_snap_offset(layout: &Ibs0Layout, ptr: HeapPtr32) -> usize {
    let raw = ptr.raw();
    assert!(raw >= layout.old_start, "expected cell in old space");
    layout.old_off + (raw - layout.old_start) as usize
}

#[test]
fn fast_path_hardening_pop_includes_long_map_and_dataview_bounds() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let out = eval_global(
        &mut vm,
        r#"
        const out = [];

        // 1. Array.prototype.pop clears popped slots (GC-safe) + includes with extra props / long array
        const arr = [];
        for (let i = 0; i < 64; i++) arr.push({ v: i, s: "item_" + i });
        let last = null;
        while (arr.length > 0) last = arr.pop();
        out.push("pop:" + last.v + ":" + arr.length);

        const arrWithProp = [1, 2, 3];
        arrWithProp.extra = 42;
        out.push("inc:" + arrWithProp.includes(2) + ":" + arrWithProp.includes(99));

        // 2. Map/Set with >1024-byte string keys stay sound across fast/slow paths
        const longA = "a".repeat(1500) + "1";
        const longB = "a".repeat(1500) + "2";
        const m = new Map([[longA, 11], [longB, 22]]);
        out.push("map:" + m.get(longA) + ":" + m.get(longB) + ":" + m.has(longA));

        // 3. DataView out-of-bounds checks on sub-slice
        const ab = new ArrayBuffer(16);
        const dv = new DataView(ab, 8, 4);
        let dvErr = "NONE";
        try { dv.getUint32(1); } catch (e) { dvErr = e.name; }
        out.push("dv:" + dv.byteLength + ":" + dvErr);

        globalThis.__out = out.join(";");
        "#,
        "__out",
    );
    assert_eq!(out, "pop:0:0;inc:true:false;map:11:22:true;dv:4:RangeError");
}

#[cfg(feature = "web-apis")]
#[test]
fn web_apis_hardening_gc_rooting_bounds_and_error_propagation() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    ibex_vm::web_apis::init_web_api_intrinsics(&mut vm).unwrap();
    let out = eval_global(
        &mut vm,
        r#"
        const out = [];

        // 1. TextEncoder.encodeInto rejects non-Uint8Array and frozen Uint8Array, succeeds under alloc pressure
        const enc = new TextEncoder();
        let nonU8 = "OK";
        try { enc.encodeInto("hi", new Int8Array(8)); } catch (e) { nonU8 = e.name; }
        let nonU8b = "OK";
        try { enc.encodeInto("hi", new Uint16Array(8)); } catch (e) { nonU8b = e.name; }
        const frozenU8 = new Uint8Array(0);
        Object.freeze(frozenU8);
        let frzErr = "OK";
        try { enc.encodeInto("hi", frozenU8); } catch (e) { frzErr = e.name; }
        const dst = new Uint8Array(128);
        const r = enc.encodeInto("hello 🌍 world!", dst);
        out.push("enc:" + nonU8 + ":" + nonU8b + ":" + frzErr + ":" + r.read + ":" + r.written);

        // 2. TextDecoder constructor evaluates options.fatal before options.ignoreBOM
        const order = [];
        const dec = new TextDecoder("utf-8", {
            get fatal() { order.push("fatal"); return true; },
            get ignoreBOM() { order.push("ignoreBOM"); return true; },
        });
        out.push("dec:" + order.join(",") + ":" + dec.fatal + ":" + dec.ignoreBOM);

        // 3. URL / URLSearchParams / Headers propagate toString() getter errors instead of swallowing them
        const poison = { toString() { throw new RangeError("poison_str"); } };
        let urlErr = "NONE", uspErr = "NONE", hdrErr = "NONE";
        try { new URL(poison); } catch (e) { urlErr = e.name + ":" + e.message; }
        try { const u = new URLSearchParams(); u.set("k", poison); } catch (e) { uspErr = e.name + ":" + e.message; }
        try { const h = new Headers(); h.append("x-test", poison); } catch (e) { hdrErr = e.name + ":" + e.message; }
        out.push("err:" + urlErr + "|" + uspErr + "|" + hdrErr);

        globalThis.__out = out.join(";");
        "#,
        "__out",
    );
    assert_eq!(
        out,
        "enc:TypeError:TypeError:TypeError:15:17;dec:fatal,ignoreBOM:true:true;err:RangeError:poison_str|RangeError:poison_str|RangeError:poison_str"
    );
}

#[test]
fn ibs0_v10_validator_rejects_crafted_cells_and_rehardens_locked_down_intrinsics() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibc = compile_source(
        r#"
        globalThis.dblObj = { v: 1.5 };
        globalThis.arrObj = [1, 2, 3];
        globalThis.valArr = ["a", "b"];
        globalThis.userCounter = 10;
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    assert!(vm.locked_down);

    let base_snap = save_snapshot(&mut vm).unwrap();
    let layout = locate_ibs0_heap_sections(&base_snap);

    // 1. Non-zero template null sentinel tpl[0..8] MUST be rejected.
    {
        let mut bad = base_snap.clone();
        bad[layout.tpl_off] = 0x7f;
        resign_ibs0(&mut bad);
        let err = Vm::from_snapshot(&bad, DEFAULT_MAX_HEAP_BYTES).err().expect("expected Verify error");
        assert!(
            matches!(err, VmError::Verify(_)),
            "expected Verify error for non-zero tpl[0..8], got {err:?}"
        );
    }

    // 2. BoxedDouble containing NaN-boxed tag bits (>= FIRST_TAG_BITS) MUST be rejected.
    {
        // `dblObj.v` holds a boxed f64 (1.5 is not an SMI). Locate its BoxedDouble cell pointer.
        let dbl_obj = vm.get_global("dblObj").as_ptr().unwrap();
        let obj_off = cell_snap_offset(&layout, dbl_obj);
        // Inline slot 0 sits at ObjectCell + 16.
        let sv = SmallValue(u32::from_le_bytes(
            base_snap[obj_off + 16..obj_off + 20].try_into().unwrap(),
        ));
        let bd_ptr = sv.as_ptr().expect("expected BoxedDouble ptr for 1.5");
        let bd_off = cell_snap_offset(&layout, bd_ptr);

        let mut bad = base_snap.clone();
        // Overwrite BoxedDouble.value (at +8) with forged tag bits >= FIRST_TAG_BITS.
        let forged = FIRST_TAG_BITS | 0xdead;
        bad[bd_off + 8..bd_off + 16].copy_from_slice(&forged.to_le_bytes());
        resign_ibs0(&mut bad);
        let err = Vm::from_snapshot(&bad, DEFAULT_MAX_HEAP_BYTES).err().expect("expected Verify error");
        assert!(
            matches!(err, VmError::Verify(_)),
            "expected Verify error for NaN-tag BoxedDouble, got {err:?}"
        );
    }

    // 3. ArrayCell with null `storage` MUST be rejected.
    {
        let arr_ptr = vm.get_global("arrObj").as_ptr().unwrap();
        let arr_off = cell_snap_offset(&layout, arr_ptr);
        let storage_field_off = core::mem::offset_of!(ArrayCell, storage);
        let mut bad = base_snap.clone();
        bad[arr_off + storage_field_off..arr_off + storage_field_off + 4]
            .copy_from_slice(&0u32.to_le_bytes());
        resign_ibs0(&mut bad);
        let err = Vm::from_snapshot(&bad, DEFAULT_MAX_HEAP_BYTES).err().expect("expected Verify error");
        assert!(
            matches!(err, VmError::Verify(_)),
            "expected Verify error for null Array.storage, got {err:?}"
        );
    }

    // 4. Unauthorized FLAG_WEAK_ENTRIES on a non-WeakMap/WeakSet SmallValueArray MUST be rejected.
    {
        let arr_ptr = vm.get_global("valArr").as_ptr().unwrap();
        let arr_off = cell_snap_offset(&layout, arr_ptr);
        let storage_field_off = core::mem::offset_of!(ArrayCell, storage);
        let storage_raw = u32::from_le_bytes(
            base_snap[arr_off + storage_field_off..arr_off + storage_field_off + 4]
                .try_into()
                .unwrap(),
        );
        let st_off = cell_snap_offset(&layout, HeapPtr32::new(storage_raw));
        let mut bad = base_snap.clone();
        let mut meta = u32::from_le_bytes(bad[st_off..st_off + 4].try_into().unwrap());
        meta |= FLAG_WEAK_ENTRIES;
        bad[st_off..st_off + 4].copy_from_slice(&meta.to_le_bytes());
        resign_ibs0(&mut bad);
        let err = Vm::from_snapshot(&bad, DEFAULT_MAX_HEAP_BYTES).err().expect("expected Verify error");
        assert!(
            matches!(err, VmError::Verify(_)),
            "expected Verify error for unauthorized FLAG_WEAK_ENTRIES, got {err:?}"
        );
    }

    // 5. Crafted snapshot claiming `locked_down = 1` with stripped FLAG_FROZEN on Object.prototype
    //    MUST still be re-hardened on restore while preserving writable user globals!
    {
        let obj_proto = vm.roots.intrinsics.object_proto;
        let op_off = cell_snap_offset(&layout, obj_proto);
        let mut tampered = base_snap.clone();
        let mut meta = u32::from_le_bytes(tampered[op_off..op_off + 4].try_into().unwrap());
        assert_ne!(meta & FLAG_FROZEN, 0, "expected frozen Object.prototype in locked_down snapshot");
        meta &= !FLAG_FROZEN;
        tampered[op_off..op_off + 4].copy_from_slice(&meta.to_le_bytes());
        resign_ibs0(&mut tampered);

        let mut vm2 = Vm::from_snapshot(&tampered, DEFAULT_MAX_HEAP_BYTES).unwrap();
        let res = eval_global(
            &mut vm2,
            r#"
            let protoErr = "MUTATED";
            try { Object.prototype.pwned = 1; } catch (e) { protoErr = e.name; }
            globalThis.userCounter += 5;
            globalThis.__res = protoErr + ":" + Object.isFrozen(Object.prototype) + ":" + globalThis.userCounter;
            "#,
            "__res",
        );
        assert_eq!(res, "TypeError:true:15");
    }

    // 6. CapTable::clear() must invalidate stale handles even after slot index reuse!
    {
        let mut caps = CapTable::new();
        let (h1, _) = caps.mint(Box::new(|_vm, _slot, _args| Ok(Value::from_f64(1.0))));
        assert!(caps.is_valid(h1));
        caps.clear();
        assert!(!caps.is_valid(h1));
        let (h2, _) = caps.mint(Box::new(|_vm, _slot, _args| Ok(Value::from_f64(2.0))));
        assert_eq!(h1.slot, h2.slot, "expected slot 1 to be reused");
        assert_ne!(h1.generation, h2.generation, "generation MUST advance across clear()");
        assert!(!caps.is_valid(h1), "stale handle MUST remain invalid after clear+realloc");
        assert!(caps.is_valid(h2));
    }
}

#[test]
fn crafted_backward_exception_handler_cannot_bypass_fuel_budget() {
    // Hand-craft a verified `.ibc` function whose try block jumps backward to pc 0 via ExceptionHandler
    // without any JMP instruction: `LoadUndef r0; Throw r0` wrapped by `[0..3) -> handler_pc = 0`.
    let mut mb = ModuleBuilder::new();
    let s_main = mb.intern_string("main");
    let mut em = Emitter::new();
    em.emit_u8(Opcode::LoadUndef, 0); // pc 0..2
    em.emit_u8(Opcode::Throw, 0); // pc 2..4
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

    let mut vm = Vm::new(VmConfig {
        fuel_budget: 200,
        ..VmConfig::default()
    })
    .unwrap();
    let err = vm.run_module(ibc).unwrap_err();
    assert!(
        matches!(err, VmError::BudgetExceeded),
        "expected BudgetExceeded on backward ExcHandler loop, got {err:?}"
    );
}

#[test]
fn proxy_trap_invariants_and_non_extensible_array_define_property() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let out = eval_global(
        &mut vm,
        r#"
        const res = [];

        // 1. Proxy defineProperty invariants (ES2024 §10.5.6)
        const nonExt = Object.preventExtensions({ a: 1 });
        const pNonExt = new Proxy(nonExt, { defineProperty: () => true });
        let dp1 = "OK";
        try { Object.defineProperty(pNonExt, "b", { value: 2 }); } catch (e) { dp1 = e.name; }

        const cfgTarget = { x: 1 };
        const pCfg = new Proxy(cfgTarget, { defineProperty: () => true });
        let dp2 = "OK";
        try { Object.defineProperty(pCfg, "x", { value: 1, configurable: false }); } catch (e) { dp2 = e.name; }

        const ncTarget = {};
        Object.defineProperty(ncTarget, "k", { value: 1, writable: false, configurable: false });
        const pNc = new Proxy(ncTarget, { defineProperty: () => true });
        let dp3 = "OK";
        try { Object.defineProperty(pNc, "k", { value: 2, writable: false, configurable: false }); } catch (e) { dp3 = e.name; }
        res.push("dp:" + dp1 + ":" + dp2 + ":" + dp3);

        // 2. Proxy getOwnPropertyDescriptor invariants (ES2024 §10.5.5)
        const pGopd1 = new Proxy(ncTarget, { getOwnPropertyDescriptor: () => undefined });
        let g1 = "OK";
        try { Object.getOwnPropertyDescriptor(pGopd1, "k"); } catch (e) { g1 = e.name; }

        const pGopd2 = new Proxy(cfgTarget, {
            getOwnPropertyDescriptor: () => ({ value: 1, writable: true, enumerable: true, configurable: false }),
        });
        let g2 = "OK";
        try { Object.getOwnPropertyDescriptor(pGopd2, "x"); } catch (e) { g2 = e.name; }

        const pGopd3 = new Proxy(ncTarget, {
            getOwnPropertyDescriptor: () => ({ value: 1, writable: false, enumerable: false, configurable: true }),
        });
        let g3 = "OK";
        try { Object.getOwnPropertyDescriptor(pGopd3, "k"); } catch (e) { g3 = e.name; }
        res.push("gopd:" + g1 + ":" + g2 + ":" + g3);

        // 3. Proxy missing `get` trap forwards receiver to inherited getter
        const proto = { get selfTag() { return this.tag; } };
        const base = Object.create(proto);
        base.tag = "base";
        const pGet = new Proxy(base, {
            getOwnPropertyDescriptor(t, k) { return Reflect.getOwnPropertyDescriptor(t, k); },
        });
        const pGet2 = new Proxy(Object.create(proto), {});
        pGet2.tag = "via_proxy";
        res.push("getRecv:" + pGet.selfTag + ":" + pGet2.selfTag);

        // 4. Prototype-chain Proxy `set` trap receives child as receiver
        let seenKey = "", seenVal = 0, seenRecvIsChild = false;
        const protoProxy = new Proxy({}, {
            set(target, prop, value, receiver) {
                seenKey = String(prop);
                seenVal = value;
                seenRecvIsChild = (receiver === child);
                return true;
            },
        });
        const child = Object.create(protoProxy);
        child.hello = 77;
        res.push("protoSet:" + seenKey + ":" + seenVal + ":" + seenRecvIsChild);

        // 5. Non-extensible & sealed exotic Array Object.defineProperty
        const neArr = [10, 20];
        Object.preventExtensions(neArr);
        let neErr = "OK";
        try { Object.defineProperty(neArr, "2", { value: 30, writable: true, enumerable: true, configurable: true }); }
        catch (e) { neErr = e.name; }

        const sArr = [1, 2];
        Object.seal(sArr);
        Object.defineProperty(sArr, "0", { value: 99 });
        const d0 = Object.getOwnPropertyDescriptor(sArr, "0");
        res.push("arr:" + neErr + ":" + neArr.length + ":" + sArr[0] + ":" + d0.writable + ":" + d0.enumerable + ":" + d0.configurable);

        globalThis.__res = res.join("|");
        "#,
        "__res",
    );
    assert_eq!(
        out,
        "dp:TypeError:TypeError:TypeError|gopd:TypeError:TypeError:TypeError|getRecv:base:via_proxy|protoSet:hello:77:true|arr:TypeError:2:99:true:true:false"
    );
}

#[test]
fn host_env_timer_resolution_us_quantizes_perf_now_and_date_now() {
    // Fake clock starting at time_origin=1_000_000 ms; reading 1_001_234 ms -> elapsed 1234 ms.
    // With 10_000us (10ms) resolution, performance.now() must quantize down to 1230 ms.
    let now_ms = Arc::new(AtomicU64::new(1_001_234));
    let now_ms_cb = now_ms.clone();
    let cfg = VmConfig {
        host_env: HostEnv {
            clock: HostClock::Callback(Arc::new(move || now_ms_cb.load(Ordering::SeqCst) as i64)),
            time_origin_ms: Some(1_000_000.0),
            timer_resolution_us: 10_000, // 10 ms coarsening
            ..HostEnv::default()
        },
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    let t1 = vm.perf_now_ms();
    assert_eq!(t1, 1230.0, "expected 10ms quantization of perf_now_ms, got {t1}");
    now_ms.store(1_001_239, Ordering::SeqCst);
    assert_eq!(vm.perf_now_ms(), 1230.0);
    now_ms.store(1_001_240, Ordering::SeqCst);
    assert_eq!(vm.perf_now_ms(), 1240.0);

    // System clock with 10_000us resolution also quantizes Date.now() to multiples of 10ms.
    let sys_vm = Vm::new(VmConfig {
        host_env: HostEnv {
            clock: HostClock::System,
            timer_resolution_us: 10_000,
            ..HostEnv::default()
        },
        ..VmConfig::default()
    })
    .unwrap();
    assert_eq!(sys_vm.now_ms() % 10, 0);

    // Silence unused import warnings on CellHeader in case feature flags shift.
    let _ = core::mem::size_of::<CellHeader>();
}
