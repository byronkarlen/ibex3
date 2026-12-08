//! Wave 21 fast-path helpers: Proxy `set` handler-shape cache, RegExp anchored literal-set
//! packing for pure-C `test()`, and C-callable slow helpers for `Array.prototype.sort` / Proxy `set`.

use crate::abi::{RegExpFastEntry, VmState};
use crate::regexp::CompiledRegExp;
use crate::regexp_fast::FastMatcher;
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind};
use ibex_value::Value;
use std::sync::Arc;

/// Record a Proxy handler's `"set"` trap slot (inline OR overflow) in `VmState::proxy_set_*`
/// so C `OP_PUT_BY_ID` / `OP_PUT_BY_VAL` can dispatch `CELL_PROXY` `set` traps without Rust FFI.
pub(crate) fn record_proxy_set_handler_shape(vm: &mut Vm, handler: Value, trap: Value) {
    if !handler.is_object() || !trap.is_object() {
        return;
    }
    let h_ptr = handler.as_ptr().unwrap();
    let t_ptr = trap.as_ptr().unwrap();
    let (h_hdr, t_hdr) = unsafe {
        (
            *(vm.heap.ptr_to_raw(h_ptr) as *const CellHeader),
            *(vm.heap.ptr_to_raw(t_ptr) as *const CellHeader),
        )
    };
    if h_hdr.kind() != Some(CellKind::Object) || t_hdr.kind() != Some(CellKind::Closure) {
        return;
    }
    let sh = h_hdr.extra;
    if sh == 0 || vm.shapes.is_dict(sh) || vm.state.proxy_set_shapes.contains(&sh) {
        return;
    }
    let a_set = vm.wk.set;
    if let Some(desc) = vm.shapes.lookup(sh, a_set)
        && (desc.attrs & crate::shape::PROP_ACCESSOR) == 0
        && desc.slot < 0x10000
    {
        for k in 0..4 {
            if vm.state.proxy_set_shapes[k] == 0 {
                vm.caches_dirty |= 64;
                vm.state.proxy_set_shapes[k] = sh;
                vm.state.proxy_set_slots[k] = desc.slot;
                return;
            }
        }
    }
}

/// Build the C-visible `RegExpFastEntry` for a compiled regex, upgrading anchored ASCII literal
/// alternations (`^(?:lit1|lit2|...)$`) to `kind = 8` with a packed immutable literal blob so
/// `RegExp.prototype.test(172)` resolves both hits and misses 100% in C.
pub(crate) fn build_regexp_fast_entry_w21(
    c: &CompiledRegExp,
    packed_lits: &mut Vec<Arc<[u8]>>,
) -> RegExpFastEntry {
    let mut entry = crate::fast_paths::build_regexp_fast_entry_ext(c);
    let ignore_case = (c.flags & 2) != 0;
    let multiline = (c.flags & 4) != 0;
    if !ignore_case
        && !multiline
        && let FastMatcher::AnchoredLiteralSet {
            min_len,
            max_len,
            first_mask,
            lits,
            ..
        } = &c.fast_matcher
        && *min_len >= 1
        && *max_len <= 255
        && !lits.is_empty()
    {
        let total_bytes: usize = lits.iter().map(|s| 1 + s.len()).sum::<usize>() + 1;
        if total_bytes <= 4096 && lits.iter().all(|s| !s.is_empty() && s.len() <= 255) {
            let mut buf = Vec::with_capacity(total_bytes);
            for lit in lits.iter() {
                buf.push(lit.len() as u8);
                buf.extend_from_slice(lit);
            }
            buf.push(0u8);
            let arc: Arc<[u8]> = Arc::from(buf.into_boxed_slice());
            let ptr = arc.as_ptr();
            packed_lits.push(arc);
            entry = RegExpFastEntry {
                mask_lo: first_mask[0],
                mask_hi: first_mask[1],
                kind: 9,
                aux: (*min_len as u32) | ((*max_len as u32) << 8),
                lit_ptr: ptr,
            };
        }
    }
    entry
}

/// # Safety
/// `state` must be a valid non-null pointer to the active `VmState` whose `vm_ptr` points to the owning `Vm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_throw_proxy_set_falsy(state: *mut VmState) {
    let vm = unsafe { crate::slow::vm_from_state(state) };
    let err = vm.make_type_error("'set' on proxy: trap returned falsish");
    vm.record_throw(err);
}

/// # Safety
/// `state` must be a valid non-null pointer to the active `VmState` whose `vm_ptr` points to the owning `Vm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_check_proxy_set_invariants(
    state: *mut VmState,
    target_raw: u64,
    key_raw: u64,
    val_raw: u64,
) -> i32 {
    let vm = unsafe { crate::slow::vm_from_state(state) };
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value(target_raw));
    let h_k = scope.root(Value(key_raw));
    let h_v = scope.root(Value(val_raw));
    let atom = crate::collections::prop_key_to_atom(scope.vm(), Value(key_raw));
    let (tv, kv, vv) = (scope.get(h_t), scope.get(h_k), scope.get(h_v));
    let res = crate::proxy::verify_proxy_set_invariants(scope.vm(), tv, atom, kv, vv);
    drop(scope);
    match res {
        Ok(()) => {
            if vm.end_turn_if_spent() { 0 } else { 1 }
        }
        Err(exc) => {
            vm.record_throw(exc);
            0
        }
    }
}

/// # Safety
/// `state` must be a valid non-null pointer to the active `VmState` whose `vm_ptr` points to the owning `Vm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_to_number_raw(state: *mut VmState, val_raw: u64) -> f64 {
    let vm = unsafe { crate::slow::vm_from_state(state) };
    match crate::coerce::to_number(vm, Value(val_raw)) {
        Ok(n) => {
            vm.end_turn_if_spent();
            n
        }
        Err(exc) => {
            vm.record_throw(exc);
            f64::NAN
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::abi::{CallFrame, VmCaches};
    use crate::{Vm, VmConfig};
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_heap::{CellHeader, ObjectCell};
    use ibex_value::Value;

    fn run_vm(src: &str, gc_stress: bool) -> (Vm, Value) {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
        let cfg = VmConfig {
            lockdown: false,
            ..VmConfig::default()
        };
        let mut vm = Vm::new(cfg).expect("vm");
        vm.heap.gc_stress = gc_stress;
        vm.state.gc_stress = u32::from(gc_stress);
        vm.run_module(ibc).expect("run");
        let a_out = vm.roots.atoms.intern("__out");
        let g = Value::from_object(vm.roots.intrinsics.global_obj);
        let val = crate::object::get_prop_by_atom(&mut vm, g, a_out);
        (vm, val)
    }

    #[test]
    fn llp_0021_005_zeroed_caches_and_intrinsic_shape_flags() {
        assert!(core::mem::size_of::<VmCaches>() >= 256 * 1024);
        let caches = VmCaches::new_zeroed();
        assert_eq!(caches.by_val_get[0].shape_id, 0);
        assert_eq!(caches.gen_proto_cache[63].proto_epoch, 0);
        let zf = CallFrame::zeroed();
        let zbytes = unsafe {
            core::slice::from_raw_parts(
                (&zf as *const CallFrame) as *const u8,
                core::mem::size_of::<CallFrame>(),
            )
        };
        assert!(zbytes.iter().all(|&b| b == 0));

        let vm = Vm::new(VmConfig::default()).expect("vm");
        for (label, ptr) in [
            ("function_proto", vm.roots.intrinsics.function_proto),
            ("map_proto", vm.roots.intrinsics.map_proto),
            ("array_buffer_proto", vm.roots.intrinsics.array_buffer_proto),
        ] {
            assert!(!ptr.is_null(), "{label} must be installed");
            let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
            assert!(
                vm.shapes.has_accessor(hdr.extra),
                "{label} shape must carry SHAPE_FLAG_HAS_ACCESSOR"
            );
        }
        // DataView.prototype.byteLength getter installed via subsystems::define_getter
        let (mut vm2, val) = run_vm(
            r#"
            const dvDesc = Object.getOwnPropertyDescriptor(DataView.prototype, "byteLength");
            const mapDesc = Object.getOwnPropertyDescriptor(Map.prototype, "size");
            const fnCaller = Object.getOwnPropertyDescriptor(Function.prototype, "caller");
            const abDesc = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, "byteLength");
            globalThis.__out = JSON.stringify([
                typeof dvDesc.get, dvDesc.enumerable, dvDesc.configurable,
                typeof mapDesc.get, mapDesc.enumerable, mapDesc.configurable,
                typeof fnCaller.get, fnCaller.configurable,
                typeof abDesc.get, abDesc.configurable
            ]);
            "#,
            false,
        );
        assert_eq!(
            vm2.format_value(val),
            r#"["function",false,true,"function",false,true,"function",true,"function",true]"#
        );
        let global_hdr = unsafe {
            (*(vm2.heap.ptr_to_raw(vm2.roots.intrinsics.global_obj) as *const ObjectCell)).header
        };
        // Non-configurable intrinsic globals (e.g., undefined / NaN / Infinity) propagate both flags.
        assert!((global_hdr.meta & ibex_heap::FLAG_OBJ_NON_CONFIG) != 0);
        assert!(vm2.shapes.has_non_config(global_hdr.extra));
    }

    #[test]
    fn llp_0007_026_define_own_fast_path_and_proxy_proto_soundness() {
        let src = r#"
            // 1. Hot OP_DEFINE_OWN (flags == 0x1c): inline add, overflow add, overwrite, proto-setter immunity
            let setterFired = 0;
            Object.defineProperty(Object.prototype, "trapKey", {
                configurable: true,
                set() { setterFired++; }
            });
            let sum = 0;
            const keys = ["k0", "k1", "k2", "k3", "k4", "k5", "trapKey"];
            for (let i = 0; i < 40; i++) {
                const o = {
                    [keys[0]]: i,
                    [keys[1]]: i + 1,
                    [keys[2]]: i + 2,
                    [keys[3]]: i + 3,
                    [keys[4]]: i + 4,
                    [keys[5]]: i + 5,
                    [keys[6]]: i + 6,
                    [keys[0]]: i * 2,
                };
                sum += o.k0 + o.k4 + o.k5 + o.trapKey;
            }
            delete Object.prototype.trapKey;

            // 2. Getter/setter literals + class methods + side-effectful key evaluated once
            let keyCalls = 0;
            const kObj = { toString() { keyCalls++; return "dyn"; } };
            const withAcc = {
                _v: 10,
                get x() { return this._v + 1; },
                set x(n) { this._v = n * 2; },
                [kObj]: 77,
            };
            withAcc.x = 5;
            const accVal = withAcc.x;

            // 3. Proxy defineProperty trap receives %Object.prototype%-backed descriptor
            //    from CreateDataProperty / CopyDataProperties (LLP 0007.026 bugfix).
            let trapProtoOk = false;
            let trapDescOk = false;
            const pTarget = {};
            const p = new Proxy(pTarget, {
                defineProperty(t, k, d) {
                    trapProtoOk = Object.getPrototypeOf(d) === Object.prototype;
                    trapDescOk = d.value === 123 && d.writable === true && d.enumerable === true && d.configurable === true;
                    return Reflect.defineProperty(t, k, d);
                }
            });
            // Object.assign doesn't trigger CreateDataProperty; Object.defineProperty/Proxy via CopyDataProperties
            // or computed own property on RegExp / Map / TypedArray:
            const m = new Map();
            Object.defineProperty(m, "tag", { value: 9, enumerable: true, configurable: true, writable: true });
            const re = /abc/;
            Object.defineProperty(re, "extra", { value: 4, enumerable: true, configurable: true, writable: true });
            // Trigger CreateDataProperty on Proxy via Object.fromEntries / Array.prototype.slice? No, Reflect/subclass:
            class PSub extends (function() { return p; }) {
                constructor() { super(); }
                fld = 123;
            }
            new PSub();

            globalThis.__out = JSON.stringify({
                setterFired, sum, keyCalls, accVal, dyn: withAcc.dyn,
                trapProtoOk, trapDescOk, pFld: pTarget.fld, mTag: m.tag, reExtra: re.extra
            });
        "#;
        let expected = r#"{"setterFired":0,"sum":4500,"keyCalls":1,"accVal":11,"dyn":77,"trapProtoOk":true,"trapDescOk":true,"pFld":123,"mTag":9,"reExtra":4}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "0007.026 gc_stress={gc_stress}");
        }
    }

    #[test]
    fn llp_0007_027_map_ctor_null_proto_and_clean_neg_arr_soundness() {
        let src = r#"
            // 1. C new Map(denseArrayOfPairs): 0, 2, 4, 16, 64 entries, dedup, -0, NaN, floats, tamper
            const m0 = new Map([]);
            const m2 = new Map([["a", 1], ["b", 1.5]]);
            const m4 = new Map([["k0", 10], ["k1", 20], ["k2", 30], ["k3", 40]]);
            const mDup = new Map([["x", 1], ["y", 2], ["x", 99], [-0, "a"], [+0, "b"], [NaN, "c"], [NaN, "d"], ["nz", -0]]);
            const mDupNum = new Map([[-0, 7], [+0, 8], [NaN, 5], [NaN, 6]]);
            const mNum = new Map([[1, 10], [2, 20], [3, 30], [4, 40], [5, 50]]);
            const pairs64 = [];
            for (let i = 0; i < 64; i++) pairs64.push(["p" + i, i * 3]);
            const m64 = new Map(pairs64);
            let m64Sum = 0;
            for (let i = 0; i < 20; i++) {
                const m = new Map(pairs64);
                m64Sum += m.get("p0") + m.get("p63") + m.size;
            }
            const dupKeys = Array.from(mDup.keys()).map(k => Object.is(k, -0) ? "-0" : String(k));
            const negZeroVal = Object.is(mDup.get("nz"), -0);

            // Tamper Map.prototype.set -> must invoke custom setter (live slot check)
            const origSet = Map.prototype.set;
            let customSetCalls = 0;
            Map.prototype.set = function(k, v) { customSetCalls++; return origSet.call(this, k, v * 10); };
            const mTamper = new Map([["t", 3], ["u", 4]]);
            Map.prototype.set = origSet;

            // Holey / short pair fallback
            const holey = [["ok", 1], ["short"]];
            const mHoley = new Map(holey);

            // 2. Post-miss empty Object.create(null) + transition + setPrototypeOf invalidation
            const emptyNull = Object.create(null);
            let nullMisses = 0;
            for (let i = 0; i < 30; i++) {
                if (emptyNull["miss_" + i] === undefined) nullMisses++;
            }
            emptyNull.hit = 42;
            const nullHit = emptyNull["hit"];
            const protoChanged = Object.create(null);
            Object.setPrototypeOf(protoChanged, { inherited: 77 });
            const nullInherited = protoChanged["inherited"];

            // 3. Clean arr[-1] fast path + Array.prototype / Object.prototype / subclass / own invalidation
            const arr = [10, 20, 30];
            let negMisses = 0;
            for (let i = 0; i < 20; i++) {
                if (arr[-1] === undefined && arr[-32768] === undefined) negMisses++;
            }
            Array.prototype[-1] = 55;
            const arrProtoNeg = arr[-1];
            delete Array.prototype[-1];
            const arrAfterDel = arr[-1] === undefined;

            Object.prototype[-2] = 66;
            const objProtoNeg = arr[-2];
            delete Object.prototype[-2];

            class SubArr extends Array {}
            SubArr.prototype[-1] = 88;
            const subNeg = new SubArr(1, 2)[-1];

            const ownArr = [1, 2];
            ownArr[-1] = 99;
            const ownNeg = ownArr[-1];

            globalThis.__out = JSON.stringify({
                s0: m0.size, m2b: m2.get("b"), m4k3: m4.get("k3"),
                dupX: mDup.get("x"), dupZ: mDup.get(0), dupNan: mDup.get(NaN),
                dupNumZ: mDupNum.get(0), dupNumNan: mDupNum.get(NaN),
                dupKeys, negZeroVal, mNum5: mNum.get(5), m64sz: m64.size, m64Sum,
                customSetCalls, tamperT: mTamper.get("t"), holeyShort: mHoley.get("short") === undefined,
                nullMisses, nullHit, nullInherited,
                negMisses, arrProtoNeg, arrAfterDel, objProtoNeg, subNeg, ownNeg
            });
        "#;
        let expected = r#"{"s0":0,"m2b":1.5,"m4k3":40,"dupX":99,"dupZ":"b","dupNan":"d","dupNumZ":8,"dupNumNan":6,"dupKeys":["x","y","0","NaN","nz"],"negZeroVal":true,"mNum5":50,"m64sz":64,"m64Sum":5060,"customSetCalls":2,"tamperT":30,"holeyShort":true,"nullMisses":30,"nullHit":42,"nullInherited":77,"negMisses":20,"arrProtoNeg":55,"arrAfterDel":true,"objProtoNeg":66,"subNeg":88,"ownNeg":99}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "0007.027 gc_stress={gc_stress}");
        }
    }
}
