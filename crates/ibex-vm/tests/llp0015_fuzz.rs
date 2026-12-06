//! Structure-aware deterministic fuzz harnesses for `LLP 0015` Phase 1:
//! 1. `.ibc` bytecode header + verifier fuzzer (including `CallBuiltin` allowlist invariant)
//! 2. `IBS0` snapshot deserializer fail-closed fuzzer
//! 3. `CapTableCore` stateful sequence fuzzer (revocation permanence + ABA freedom + `max_caps`)
//! 4. `T1b` in-cage cell-corruption fuzzer (`hardened_va_cage: true`)
//!
//! @ref LLP 0015#6-phased-execution-plan — Phase 1 structure-aware fuzz harnesses

use ibex_bc::{DecodedOp, FuncBuild, ModuleBuilder, Opcode, verify_function, verify_module_header};
use ibex_heap::{ArrayBufferCell, BigIntCell, CellHeader, StringExternalCell, TypedArrayCell};
use ibex_vm::cap_table_core::{CapSlot, CapTableCore};
use ibex_vm::{Vm, VmConfig};

struct XorShift64(u64);

impl XorShift64 {
    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn next_u32(&mut self) -> u32 {
        self.next_u64() as u32
    }
    fn next_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            0
        } else {
            (self.next_u64() as usize) % bound
        }
    }
}

#[test]
fn fuzz_ibc_verifier_structure_aware_never_panics_or_admits_privileged_builtins() {
    let mut rng = XorShift64(0x1be3_0014_dead_beef);
    let mut verified_ok = 0usize;

    for iter in 0..1000usize {
        let mut mb = ModuleBuilder::new();
        let name = mb.intern_string("fuzz_fn");
        let num_regs = (rng.next_usize(16) + 1) as u16;
        let code_len = rng.next_usize(48) + 1;
        let mut code = Vec::with_capacity(code_len + 8);

        // Mix structured instructions (including crafted CallBuiltin) with arbitrary bytes.
        let mut pos = 0usize;
        while pos < code_len {
            let mode = rng.next_usize(5);
            if mode == 0 {
                // Crafted CallBuiltin with arbitrary u16 bid!
                let bid = if iter % 3 == 0 {
                    // Explicitly bias toward privileged builtin IDs
                    [0u16, 1, 2, 7, 160, 333, 459, 555, 566, 65535][rng.next_usize(10)]
                } else {
                    (rng.next_u32() & 0xffff) as u16
                };
                let [b0, b1] = bid.to_le_bytes();
                code.extend_from_slice(&[
                    Opcode::CallBuiltin as u8,
                    (rng.next_usize(num_regs as usize)) as u8,
                    b0,
                    b1,
                    0,
                    0,
                ]);
                pos += 6;
            } else if mode == 1 {
                code.extend_from_slice(&[
                    Opcode::LoadI8 as u8,
                    (rng.next_usize(num_regs as usize)) as u8,
                    rng.next_u32() as u8,
                ]);
                pos += 3;
            } else if mode == 2 {
                code.extend_from_slice(&[
                    Opcode::PutOwnBySlot as u8,
                    (rng.next_usize(num_regs as usize)) as u8,
                    (rng.next_usize(4)) as u8,
                    (rng.next_usize(num_regs as usize)) as u8,
                ]);
                pos += 4;
            } else {
                code.push(rng.next_u32() as u8);
                pos += 1;
            }
        }
        if iter % 2 == 0 {
            code.push(Opcode::RetUndef as u8);
        }

        let entry = mb.add_function(FuncBuild {
            name_str: name,
            num_regs,
            num_params: 0,
            num_ics: (rng.next_usize(4)) as u16,
            num_upvalues: 0,
            flags: 0,
            code,
            handlers: Vec::new(),
        });
        mb.set_entry(entry as u32);
        let mut bytes = mb.finish();

        // Occasionally mutate raw container bytes to stress verify_module_header too.
        if iter % 5 == 0 && !bytes.is_empty() {
            let idx = rng.next_usize(bytes.len());
            bytes[idx] ^= (rng.next_u32() as u8).max(1);
        }

        if let Ok(view) = verify_module_header(&bytes)
            && verify_function(&view, 0).is_ok()
        {
            verified_ok += 1;
            // Invariant: EVERY decoded CallBuiltin in an accepted function MUST be allowlisted!
            let meta = view.function_meta(0).unwrap();
            let fcode = view.function_code(&meta).unwrap();
            let decoded = ibex_bc::decode_all(fcode).unwrap();
            for inst in decoded {
                if let DecodedOp::CallBuiltin { bid, argc, .. } = inst.op {
                    assert!(
                        ibex_bc::is_allowed_call_builtin(bid, argc),
                        "fuzzer found unallowlisted CallBuiltin({bid}, argc={argc}) admitted by verify_function!"
                    );
                }
            }
        }
    }
    assert!(verified_ok > 0, "fuzzer must also reach valid verified functions");
}

#[test]
fn fuzz_ibs0_snapshot_deserializer_fails_closed_without_panic() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let ibc = ibex_compile::compile_source(
        "globalThis.x = [1, 'hello', { a: 2 }];",
        &ibex_compile::CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    let max_heap = VmConfig::default().max_heap_bytes;
    let base_snap = vm.save_snapshot().unwrap();
    assert!(Vm::from_snapshot(&base_snap, max_heap).is_ok());

    let mut rng = XorShift64(0x5a05_0014_cafe_babe);
    for iter in 0..500usize {
        let mut mutated = base_snap.clone();
        match iter % 4 {
            0 => {
                // Random truncation
                let new_len = rng.next_usize(mutated.len());
                mutated.truncate(new_len);
            }
            1 => {
                // Header / metadata bitflips
                let fl = rng.next_usize(64.min(mutated.len()));
                mutated[fl] ^= 1u8 << (rng.next_usize(8));
            }
            2 => {
                // Multi-byte random corruption across body
                for _ in 0..4 {
                    let pos = rng.next_usize(mutated.len());
                    mutated[pos] = rng.next_u32() as u8;
                }
            }
            _ => {
                // Append trailing garbage
                let extra = rng.next_usize(32) + 1;
                for _ in 0..extra {
                    mutated.push(rng.next_u32() as u8);
                }
            }
        }
        // Must NEVER panic or trigger UB — either Err(...) or a valid restored VM.
        let _ = Vm::from_snapshot(&mutated, max_heap);
    }
}

#[test]
fn fuzz_cap_table_core_stateful_sequences_preserve_invariants() {
    let mut rng = XorShift64(0xca07_ab1e_0014_9999);
    let max_caps = 32usize;
    let mut core = CapTableCore::new();
    core.set_max_caps(max_caps);

    let mut active_handles: Vec<(CapSlot, u16)> = Vec::new();
    let mut revoked_forever: Vec<CapSlot> = Vec::new();

    for _ in 0..5000usize {
        match rng.next_usize(5) {
            0 => {
                // Mint
                if let Some((h, tag)) = core.try_alloc_slot().map(|(h, t, _)| (h, t)) {
                    assert!(tag >= 1);
                    assert!(core.is_valid(h));
                    assert_eq!(core.authorize_invoke(h.slot, tag), Some(h));
                    active_handles.push((h, tag));
                } else {
                    assert_eq!(core.live_count(), max_caps);
                }
            }
            1 => {
                // Revoke one
                if !active_handles.is_empty() {
                    let i = rng.next_usize(active_handles.len());
                    let (h, tag) = active_handles.swap_remove(i);
                    let _ = core.revoke(h);
                    assert!(!core.is_valid(h));
                    assert!(core.authorize_invoke(h.slot, tag).is_none());
                    revoked_forever.push(h);
                }
            }
            2 => {
                // Revoke all
                core.revoke_all();
                for (h, _) in active_handles.drain(..) {
                    revoked_forever.push(h);
                }
            }
            3 => {
                // Mark a random subset of active handles and sweep the rest
                core.begin_gc_mark();
                let mut kept = Vec::new();
                for (h, tag) in active_handles.drain(..) {
                    if rng.next_usize(2) == 0 {
                        core.mark_live(h.slot, tag);
                        kept.push((h, tag));
                    } else {
                        revoked_forever.push(h);
                    }
                }
                active_handles = kept;
                let _ = core.sweep_unmarked_with(|_| {});
            }
            _ => {
                // Probe arbitrary/forged slots
                let slot = rng.next_u32() % 64;
                let generation = rng.next_u32();
                let _ = core.is_valid(CapSlot { slot, generation });
            }
        }

        // Invariants checked after EVERY single step:
        assert!(core.live_count() <= max_caps);
        for &(h, tag) in &active_handles {
            assert!(core.is_valid(h), "active handle {h:?} became invalid unexpectedly");
            assert_eq!(core.authorize_invoke(h.slot, tag), Some(h));
        }
        // Check a sliding window of permanently revoked / swept handles (zero ABA aliasing!)
        let start = revoked_forever.len().saturating_sub(64);
        for &old_h in &revoked_forever[start..] {
            assert!(
                !core.is_valid(old_h),
                "ABA / stale handle revival detected for {old_h:?}!"
            );
        }
    }
}

#[test]
fn fuzz_t1b_in_cage_cell_corruption_contained_by_ept_and_bounds() {
    let mut rng = XorShift64(0x71b0_c46e_f022_0014);
    let mut vm = Vm::new(VmConfig {
        hardened_va_cage: true,
        ..VmConfig::default()
    })
    .unwrap();
    let init = ibex_compile::compile_source(
        r#"
            globalThis.s = "q".repeat(20000);
            globalThis.ab = new ArrayBuffer(64);
            globalThis.ta = new Uint8Array(globalThis.ab, 8, 32);
            globalThis.bi = (1n << 180n) + 123n;
            globalThis.fn = function() { return 1; };
        "#,
        &ibex_compile::CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(init).unwrap();

    let s_ptr = vm.get_global("s").as_ptr().unwrap();
    let ab_ptr = vm.get_global("ab").as_ptr().unwrap();
    let ta_ptr = vm.get_global("ta").as_ptr().unwrap();
    let bi_ptr = vm.get_global("bi").as_ptr().unwrap();

    let (orig_s_h, orig_ab_h, orig_ta_h, orig_bi_h) = unsafe {
        (
            (*(vm.heap.ptr_to_raw(s_ptr) as *const StringExternalCell)).ept_handle,
            (*(vm.heap.ptr_to_raw(ab_ptr) as *const ArrayBufferCell)).ept_handle,
            (*(vm.heap.ptr_to_raw(ta_ptr) as *const TypedArrayCell)).ept_handle,
            (*(vm.heap.ptr_to_raw(bi_ptr) as *const BigIntCell)).ept_handle,
        )
    };
    let live_pool = [
        0u32,
        orig_s_h,
        orig_ab_h,
        orig_ta_h,
        orig_bi_h,
        orig_s_h.wrapping_add(1),
        orig_s_h ^ (1u32 << ibex_heap::EPT_GEN_SHIFT),
        orig_ta_h ^ (1u32 << ibex_heap::EPT_GEN_SHIFT),
        orig_s_h | ibex_heap::EPT_ARENA_BIT,
        0x8000_0000,
    ];

    let probe_js = ibex_compile::compile_source(
        r#"
            try { let _a = ta[0]; ta[0] = 5; let _b = ta[9999]; } catch (_) {}
            try {
                let _c = (s === "abc");
                let _d = s.charCodeAt(25000);
                let _e = s.charAt(25000);
                let _f = s.substring(19990, 25000);
                let _g = s.slice(19990, 25000);
                let _h = s.startsWith("qqq");
                let _i = s.indexOf("zzz");
                let _j = s.toLowerCase();
                let _k = s + "!";
                let _l = s[25000];
                const m = new Map(); m.set(s, 1); m.get(s);
            } catch (_) {}
            try { let _fn = fn(); } catch (_) {}
        "#,
        &ibex_compile::CompileOptions::default(),
    )
    .unwrap();

    for iter in 0..200usize {
        // Reload GC-movable pointers from globalThis on every iteration (probe_js may trigger GC).
        let s_ptr = vm.get_global("s").as_ptr().unwrap();
        let ab_ptr = vm.get_global("ab").as_ptr().unwrap();
        let ta_ptr = vm.get_global("ta").as_ptr().unwrap();
        let bi_ptr = vm.get_global("bi").as_ptr().unwrap();
        let fn_ptr = vm.get_global("fn").as_ptr().unwrap();

        let pick_h = |r: &mut XorShift64| -> u32 {
            if r.next_usize(4) == 0 {
                r.next_u32()
            } else {
                live_pool[r.next_usize(live_pool.len())]
            }
        };
        unsafe {
            let sc = vm.heap.ptr_to_raw(s_ptr) as *mut StringExternalCell;
            if iter % 3 == 0 {
                // Attack P0-1 specifically: valid handle & byte_len, forged header.extra > byte_len!
                (*sc).ept_handle = orig_s_h;
                (*sc).byte_len = 20000;
                (*sc).header.extra = 0x0010_0000 | (rng.next_u32() & 0xffff);
            } else {
                (*sc).ept_handle = pick_h(&mut rng);
                (*sc).byte_len = rng.next_u32();
                (*sc).header.extra = rng.next_u32();
            }

            let ab = vm.heap.ptr_to_raw(ab_ptr) as *mut ArrayBufferCell;
            (*ab).ept_handle = pick_h(&mut rng);
            (*ab).header.extra = rng.next_u32();

            let ta = vm.heap.ptr_to_raw(ta_ptr) as *mut TypedArrayCell;
            (*ta).ept_handle = pick_h(&mut rng);
            (*ta).byte_offset = rng.next_u32();
            (*ta).byte_len = rng.next_u32();
            (*ta).header.extra = rng.next_u32();

            let bi = vm.heap.ptr_to_raw(bi_ptr) as *mut BigIntCell;
            (*bi).ept_handle = pick_h(&mut rng);

            let fh = vm.heap.ptr_to_raw(fn_ptr) as *mut CellHeader;
            (*fh).extra = rng.next_u32();
        }
        // Rust readers MUST fail closed / return bounded data without UB:
        let s_out = unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, s_ptr) };
        assert!(s_out.len() <= 20000);
        let _ = ibex_vm::typed_array::typed_array_get_f64(&vm, ta_ptr, rng.next_usize(1024));
        ibex_vm::typed_array::typed_array_set_f64(&vm, ta_ptr, rng.next_usize(1024), 7.0);
        let bi_out = ibex_vm::bigint::read_bigint(&vm, bi_ptr);
        assert!(bi_out.limbs.len() <= 8);
        // C dispatch MUST stay contained inside the cage / EPT without segfault or host OOB:
        let _ = vm.run_module(probe_js.clone());
    }
}
