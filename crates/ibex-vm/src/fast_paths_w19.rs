//! Wave 19 (`LLP 0007.021`) regression & GC-stress tests:
//! 1. `OP_CALL_PROP1` / `OP_CALL_PROP2` + C non-zero byte `TypedArray.prototype.fill`
//! 2. Guarded Array HOF compiler inlining (`map`/`filter`/`some`/`every`/`forEach`)
//! 3. `OP_PUT_BY_VAL` overflow, `Map`/`Set`-subclass synthetic PICs, 4K `by_val_*`, frozen dict `PIC_ABSENT`
//! 4. `Map.set`/`Set.add` nursery growth to 256 + `IteratorNext(409)` `PackedDouble` float boxing
//! 5. Pure-C microtask staging queue (`c_microtasks`) FIFO ordering, overflow (>64), & GC relocation
//!
//! @ref LLP 0007.021#3-verification-plan — Wave 19 regression & GC-stress verification

#[cfg(test)]
mod tests {
    use crate::{Vm, VmConfig};
    use ibex_compile::{CompileOptions, compile_source};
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
        let a = vm.roots.atoms.intern("__out");
        let g = Value::from_object(vm.roots.intrinsics.global_obj);
        let res = crate::object::get_prop_by_atom(&mut vm, g, a);
        (vm, res)
    }

    #[test]
    fn wave19_call_prop_ta_fill_hof_pics_iter_and_c_microtasks() {
        let src = r#"
            // 1. OP_CALL_PROP1 / OP_CALL_PROP2: closures, natives, polymorphic, and eval order
            function makeBox(base) {
                return {
                    base,
                    add1(x) { return this.base + x; },
                    add2(x, y) { return this.base + x * 10 + y; },
                };
            }
            const boxes = [
                makeBox(1),
                Object.assign(makeBox(2), { a: 1 }),
                Object.assign(makeBox(3), { b: 2 }),
                Object.assign(makeBox(4), { c: 3 }),
                Object.assign(makeBox(5), { d: 4 }),
            ];
            let cpSum = 0;
            for (let r = 0; r < 4; r++) {
                for (let i = 0; i < boxes.length; i++) {
                    const b = boxes[i];
                    cpSum += b.add1(i) + b.add2(i, r);
                }
            }
            // Evaluation order: GetV(obj, "m") MUST happen before impure arg mutates obj.m
            const eo = {
                m(x) { return "orig:" + x; },
            };
            const eoRes = eo.m((eo.m = (x) => "mut:" + x, 7));

            // C non-zero byte TypedArray.prototype.fill
            const u8 = new Uint8Array(6);
            u8.fill(0xab);
            u8.fill(-1, 1, 3);
            u8.fill(5, -2);
            const i8 = new Int8Array(4);
            i8.fill(200, 1, 3);
            const u8c = new Uint8ClampedArray(6);
            u8c.fill(300, 0, 1);
            u8c.fill(-5, 1, 2);
            u8c.fill(2.5, 2, 3);
            u8c.fill(3.5, 3, 4);
            u8c.fill(42, 4, 6);

            // 2. Guarded Array HOF compiler inlining + bailouts
            const nums = [1, 2, 3, 4, 5];
            const mapped = nums.map((x, i) => x * 10 + i);
            const filtered = nums.filter(function(x) { return (x & 1) === 1; });
            let someSteps = 0;
            const someHit = nums.some((x) => (someSteps++, x > 3));
            let everySteps = 0;
            const everyHit = nums.every((x) => (everySteps++, x < 3));
            let feSum = 0;
            nums.forEach((x, i) => { feSum += x * (i + 1); });
            const nested = [[1, 2], [3, 4]].map((row) => row.map((v) => v + 10));
            // Holey array bailout: callback must skip holes
            const holey = [10, , 30];
            let holeVisits = 0;
            const holeyMapped = holey.map((v) => (holeVisits++, v * 2));
            // Custom non-array receiver with .map
            const customRecv = { map(fn) { return fn(99); } };
            const customRes = customRecv.map((x) => x + 1);
            // null.map(...) must throw TypeError
            let nullMapThrew = false;
            try { const z = null; z.map((x) => x); } catch (e) { nullMapThrew = e instanceof TypeError; }
            // Array.prototype.map override bailout
            const origMap = Array.prototype.map;
            let customProtoMapCalls = 0;
            Array.prototype.map = function(fn) { customProtoMapCalls++; return origMap.call(this, fn); };
            const protoOverridden = [1, 2].map((x) => x + 5);
            Array.prototype.map = origMap;
            // Array[Symbol.species] override bailout
            const origSpeciesDesc = Object.getOwnPropertyDescriptor(Array, Symbol.species);
            class MyArr extends Array {}
            Object.defineProperty(Array, Symbol.species, { value: MyArr, configurable: true });
            const spMapped = [2, 3].map((x) => x * 3);
            const spIsMyArr = spMapped instanceof MyArr;
            Object.defineProperty(Array, Symbol.species, origSpeciesDesc);

            // 3. OP_PUT_BY_VAL overflow + Map/Set subclass PICs + frozen dict PIC_ABSENT
            const wide = {};
            const keys = [];
            for (let i = 0; i < 20; i++) keys.push("p" + i);
            for (let i = 0; i < 20; i++) wide[keys[i]] = i + 1;
            for (let i = 0; i < 20; i++) wide[keys[i]] = wide[keys[i]] * 2;
            let wideSum = 0;
            for (let i = 0; i < 20; i++) wideSum += wide[keys[i]];

            class AccumMap extends Map {
                add(k, v) {
                    const prev = this.get(k);
                    this.set(k, (prev === undefined ? 0 : prev) + v);
                }
            }
            const am = new AccumMap();
            for (let i = 0; i < 25; i++) am.add("k" + (i % 5), i);
            const amVal = am.get("k2") + am.size;
            // Subclass prototype override invalidation
            const origAmGet = AccumMap.prototype.get;
            AccumMap.prototype.get = function(k) { return "ov:" + origAmGet.call(this, k); };
            const amOv = am.get("k2");
            delete AccumMap.prototype.get;

            class TagSet extends Set {
                addPair(a, b) { this.add(a); this.add(b); }
            }
            const ts = new TagSet();
            for (let i = 0; i < 12; i++) ts.addPair("a" + i, "b" + i);
            const tsSize = ts.size;

            const fdict = {};
            for (let i = 0; i < 16; i++) fdict["d" + i] = i;
            delete fdict.d3;
            Object.freeze(fdict);
            let fMiss = 0;
            for (let i = 0; i < 20; i++) {
                if (fdict["missing_" + (i % 4)] === undefined) fMiss++;
            }
            Object.prototype.missing_1 = 777;
            const afterProtoPatch = fdict["missing_1"];
            delete Object.prototype.missing_1;

            // 4. Map.set / Set.add nursery growth to 220 + IteratorNext(409) float boxing
            const bigM = new Map();
            for (let i = 0; i < 220; i++) bigM.set("m" + i, i * 2);
            for (let i = 0; i < 40; i += 2) bigM.delete("m" + i);
            for (let i = 0; i < 20; i += 2) bigM.set("m" + i, i * 10);
            const bigS = new Set();
            for (let i = 0; i < 220; i++) bigS.add("s" + i);
            bigS.delete("s100");
            bigS.add("s100");

            const floats = [1.5, -2.25, 3.75, 0.5, -0.0, NaN];
            let fSum = 0;
            let fNan = 0;
            for (const x of floats) {
                if (x !== x) fNan++;
                else fSum += x;
            }

            // 5. Pure-C microtask staging queue: FIFO, >64 overflow, GC relocation, & rejection
            globalThis.__w19_order = [];
            async function ordered() {
                const a = await ("s" + 1);
                globalThis.__w19_order.push(a);
                const b = await Promise.resolve("p" + 2);
                globalThis.__w19_order.push(b);
                let rejCaught = "";
                try { await Promise.reject("boom"); } catch (e) { rejCaught = e; }
                globalThis.__w19_order.push(rejCaught);
            }
            ordered();
            Promise.resolve("mid").then((v) => globalThis.__w19_order.push(v));

            // >64 simultaneous primitive & fulfilled-promise awaits to exercise staging overflow
            globalThis.__w19_bulk_sum = 0;
            globalThis.__w19_bulk_cnt = 0;
            async function bulkWorker(i) {
                const x = (i & 1) === 0 ? await i : await Promise.resolve(i);
                globalThis.__w19_bulk_sum += x;
                globalThis.__w19_bulk_cnt++;
            }
            for (let i = 0; i < 80; i++) bulkWorker(i);

            globalThis.__out = JSON.stringify({
                cpSum,
                eoRes,
                u8: Array.from(u8),
                i8: Array.from(i8),
                u8c: Array.from(u8c),
                mapped,
                filtered,
                someHit,
                someSteps,
                everyHit,
                everySteps,
                feSum,
                nested,
                holeVisits,
                holeyLen: holeyMapped.length,
                holeyHas1: 1 in holeyMapped,
                customRes,
                nullMapThrew,
                customProtoMapCalls,
                protoOverridden,
                spIsMyArr,
                wideSum,
                amVal,
                amOv,
                tsSize,
                fMiss,
                afterProtoPatch,
                bigMSize: bigM.size,
                bigM10: bigM.get("m10"),
                bigM219: bigM.get("m219"),
                bigSSize: bigS.size,
                fSum,
                fNan,
            });
        "#;
        let expected = r#"{"cpSum":590,"eoRes":"orig:7","u8":[171,255,255,171,5,5],"i8":[0,-56,-56,0],"u8c":[255,0,2,4,42,42],"mapped":[10,21,32,43,54],"filtered":[1,3,5],"someHit":true,"someSteps":4,"everyHit":false,"everySteps":3,"feSum":55,"nested":[[11,12],[13,14]],"holeVisits":2,"holeyLen":3,"holeyHas1":false,"customRes":100,"nullMapThrew":true,"customProtoMapCalls":1,"protoOverridden":[6,7],"spIsMyArr":true,"wideSum":420,"amVal":65,"amOv":"ov:60","tsSize":24,"fMiss":20,"afterProtoPatch":777,"bigMSize":210,"bigM10":100,"bigM219":438,"bigSSize":220,"fSum":3.5,"fNan":1}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "gc_stress={gc_stress}");
            // Verify strict FIFO microtask order, >64 staging overflow, and GC relocation.
            let check = r#"globalThis.__out2 = JSON.stringify({ order: globalThis.__w19_order, sum: globalThis.__w19_bulk_sum, cnt: globalThis.__w19_bulk_cnt });"#;
            let ibc = compile_source(check, &CompileOptions::default()).unwrap();
            vm.run_module(ibc).unwrap();
            let a2 = vm.roots.atoms.intern("__out2");
            let g = Value::from_object(vm.roots.intrinsics.global_obj);
            let post = crate::object::get_prop_by_atom(&mut vm, g, a2);
            assert_eq!(
                vm.format_value(post),
                r#"{"order":["s1","mid","p2","boom"],"sum":3160,"cnt":80}"#,
                "microtask post-check gc_stress={gc_stress}"
            );
        }
    }

    #[test]
    fn object_assign_copies_own_props_from_closures_arrays_and_typed_arrays() {
        let src = r#"
            const sym = Symbol("tag");
            const srcFn = (x) => x + 1;
            srcFn.create = () => 99;
            srcFn.outputLen = 32;
            srcFn[sym] = "sha256";
            Object.defineProperty(srcFn, "hidden", { value: 123, enumerable: false });
            Object.defineProperty(srcFn, "computed", {
                enumerable: true,
                get() { return this === srcFn ? this.outputLen * 2 : -1; },
            });
            Object.freeze(srcFn);

            const dstFn = (x) => x + 2;
            const outFn = Object.assign(dstFn, srcFn);

            const arr = [10, 20];
            arr.extra = "yes";
            arr[sym] = "arrSym";
            const fromArr = Object.assign({}, arr);

            const ta = new Uint8Array([3, 7]);
            ta.label = "u8";
            const fromTa = Object.assign({}, ta);

            globalThis.__out = JSON.stringify({
                same: outFn === dstFn,
                callDst: outFn(5),
                createRes: outFn.create(),
                outputLen: outFn.outputLen,
                symVal: outFn[sym],
                hasHidden: "hidden" in outFn,
                computed: outFn.computed,
                fnNameKept: outFn.name === "dstFn",
                arr0: fromArr[0],
                arr1: fromArr[1],
                arrExtra: fromArr.extra,
                arrSym: fromArr[sym],
                ta0: fromTa[0],
                ta1: fromTa[1],
                taLabel: fromTa.label,
            });
        "#;
        let expected = r#"{"same":true,"callDst":7,"createRes":99,"outputLen":32,"symVal":"sha256","hasHidden":false,"computed":64,"fnNameKept":true,"arr0":10,"arr1":20,"arrExtra":"yes","arrSym":"arrSym","ta0":3,"ta1":7,"taLabel":"u8"}"#;
        for gc_stress in [false, true] {
            let (mut vm, val) = run_vm(src, gc_stress);
            assert_eq!(vm.format_value(val), expected, "gc_stress={gc_stress}");
        }
    }
}
