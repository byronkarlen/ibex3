//! Wave 17 (`LLP 0007.019`) unit tests covering polymorphic `PIC_ADD_OVERFLOW`,
//! C closure forwarding for `Reflect.apply`/`Function.prototype.apply`, C `new Map()`/`new Set()`,
//! overflow-capable `Object.assign`, fast-closure `Array` HOFs, and high-frequency C builtins
//! (`toFixed`, `search`, `localeCompare`, `trimStart`, `OP_ADD` `str + i32`).

#[cfg(test)]
mod wave17_tests {
    use crate::{Vm, VmConfig};
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_value::Value;

    fn run_vm(src: &str, gc_stress: bool) -> Value {
        let ibc = compile_source(src, &CompileOptions::default()).expect("compile");
        let cfg = VmConfig {
            lockdown: false,
            ..VmConfig::default()
        };
        let mut vm = Vm::new(cfg).expect("vm");
        if gc_stress {
            vm.heap.gc_stress = true;
            vm.state.gc_stress = 1;
        }
        vm.run_module(ibc).expect("eval");
        let a = vm.roots.atoms.intern("__out");
        let g = Value::from_object(vm.roots.intrinsics.global_obj);
        crate::object::get_prop_by_atom(&mut vm, g, a)
    }

    #[test]
    fn wave17_poly_add_overflow_reflect_apply_assign_and_new_coll() {
        let src = r#"
            // Polymorphic PIC_ADD_OVERFLOW (>4 shapes adding overflow slots -> mega_put)
            function addLate(o, v) { o.lateProp = v; }
            let polySum = 0;
            for (let k = 0; k < 6; k++) {
                const o = {};
                o['u' + k] = k;
                for (let j = 0; j < 18; j++) o['p' + j] = j;
                addLate(o, k * 10);
                polySum += o.lateProp;
            }

            // C closure forwarding for Reflect.apply & Function.prototype.apply (dense, holey, arguments)
            function sum3(a, b, c) { return this.base + a + (b === undefined ? 5 : b) + c; }
            const ctx = { base: 100 };
            const r1 = Reflect.apply(sum3, ctx, [1, 2, 3]);
            const holey = new Array(3); holey[0] = 10; holey[2] = 20;
            const r2 = Reflect.apply(sum3, ctx, holey);
            function fwd() { return sum3.apply(ctx, arguments); }
            const r3 = fwd(7, 8, 9);

            // Overflow-capable Object.assign (dst already has >8 props)
            let ovAssignSum = 0;
            for (let i = 0; i < 8; i++) {
                const dst = { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6, g: 7, h: 8, j: 9, k: 10 };
                Object.assign(dst, { x: i, y: i + 1 });
                ovAssignSum += dst.a + dst.j + dst.x + dst.y;
            }

            // C nursery 0-arg new Map() & new Set()
            let collSum = 0;
            for (let i = 0; i < 20; i++) {
                const m = new Map();
                const s = new Set();
                m.set('k', i);
                s.add(i);
                collSum += m.get('k') + (s.has(i) ? 1 : 0);
            }

            globalThis.__out = (polySum === 150 && r1 === 106 && r2 === 135 && r3 === 124
                && ovAssignSum === 144 && collSum === 210) ? 1 : 0;
        "#;
        for stress in [false, true] {
            let out = run_vm(src, stress);
            assert_eq!(out.as_f64(), Some(1.0), "gc_stress={stress}");
        }
    }

    #[test]
    fn wave17_to_fixed_search_locale_compare_trim_start_and_add_str_i32() {
        let src = r#"
            const tfOk = (12.3456).toFixed(2) === '12.35'
                && (-3.1).toFixed(3) === '-3.100'
                && (0).toFixed(0) === '0'
                && (0).toFixed(2) === '0.00'
                && (99.999).toFixed(2) === '100.00'
                && (1.5).toFixed(0) === '2'
                && (-0.001).toFixed(1) === '-0.0';

            const srOk = 'hello world'.search(/w/) === 6
                && 'hello world'.search(/[0-9]/) === -1
                && 'abc123'.search(/[0-9]/) === 3
                && 'abc'.search(/z/) === -1;

            const lcOk = 'abc'.localeCompare('abd') === -1
                && 'abc'.localeCompare('abc') === 0
                && 'abd'.localeCompare('abc') === 1
                && 'ab'.localeCompare('abc') === -1
                && 'abc'.localeCompare('ab') === 1;

            const tsOk = '   hello '.trimStart() === 'hello '
                && 'plain'.trimStart() === 'plain'
                && '  \t\n  '.trimStart() === ''
                && '  x'.trimStart() === 'x';

            const addOk = ('item_' + 42) === 'item_42'
                && (0 + '_zero') === '0_zero'
                && ('neg=' + (-12345)) === 'neg=-12345'
                && (-7 + 'x') === '-7x'
                && ('f=' + 1.5) === 'f=1.5';

            // Dense Array HOFs with fast-closure invoker
            const arr = [1, 2, 3, 4, 5];
            const mapped = arr.map(x => x * 3);
            const has9 = mapped.some(x => x === 9);

            globalThis.__out = (tfOk && srOk && lcOk && tsOk && addOk
                && mapped.join(',') === '3,6,9,12,15' && has9) ? 1 : 0;
        "#;
        for stress in [false, true] {
            let out = run_vm(src, stress);
            assert_eq!(out.as_f64(), Some(1.0), "gc_stress={stress}");
        }
    }
}
