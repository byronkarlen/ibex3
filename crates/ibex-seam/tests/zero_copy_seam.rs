use ibex_heap::{ElementsKind, TypedArrayCell, TypedArrayKind};
use ibex_seam::{
    ArrayView, ContractShape, ContractValue, RecordView, RowWriter, as_ascii_str, as_bytes,
    as_f64_slice, as_latin1_bytes, as_str_cow, as_utf16_bytes, end_seam_turn,
    intern_borrowed_ascii, materialize_record_batch, push_record_with, push_rows_array_with,
    read_record_row, register_record_shape,
};
use ibex_value::Value;
use ibex_vm::object::{
    alloc_array, alloc_array_buffer, alloc_typed_array, array_push, array_set_length,
    delete_prop_by_atom, put_own_prop_unchecked, typed_array_set,
};
use ibex_vm::{Vm, VmConfig};
use std::borrow::Cow;
use std::hint::black_box;
use std::time::Instant;

fn force_major_gc(vm: &mut Vm) {
    vm.sync_heap_from_state();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.shapes.bump_proto_epoch();
    vm.sync_state_from_heap();
}

#[test]
fn intern_borrowed_ascii_survives_minor_and_major_gc_after_buffer_drop() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // Small (<= 16 KiB) and large (> 16 KiB) borrowed ASCII buffers.
    let mut small_buf = b"station_zero_copy_0042".to_vec();
    let mut large_buf = vec![b'A'; 24_576];
    for (i, b) in large_buf.iter_mut().enumerate() {
        *b = b'a' + (i % 26) as u8;
    }
    let expected_small = String::from_utf8(small_buf.clone()).unwrap();
    let expected_large = String::from_utf8(large_buf.clone()).unwrap();

    let small_ptr_addr = small_buf.as_ptr();
    let large_ptr_addr = large_buf.as_ptr();

    let small_val = unsafe { intern_borrowed_ascii(&mut vm, &small_buf).unwrap() };
    let r_small = vm.push_root(small_val);
    let large_val = unsafe { intern_borrowed_ascii(&mut vm, &large_buf).unwrap() };
    let r_large = vm.push_root(large_val);

    // When GC hasn't already promoted the cell (non-stress mode), verify true zero-copy pointer!
    if !vm.heap.gc_stress {
        assert_eq!(
            as_ascii_str(&vm, vm.root_at(r_small)).unwrap().as_ptr(),
            small_ptr_addr,
            "small borrowed ASCII must point directly to caller buffer without copy"
        );
        assert_eq!(
            as_ascii_str(&vm, vm.root_at(r_large)).unwrap().as_ptr(),
            large_ptr_addr,
            "large borrowed ASCII must point directly to caller buffer without copy"
        );
    }

    // Minor GC via end_seam_turn -> copy-on-promotion to old-gen inline / owned external storage!
    end_seam_turn(&mut vm).unwrap();

    // Poison and drop the original source buffers to catch any dangling pointer immediately.
    small_buf.fill(b'!');
    large_buf.fill(b'?');
    drop(small_buf);
    drop(large_buf);

    assert_eq!(as_ascii_str(&vm, vm.root_at(r_small)), Some(expected_small.as_str()));
    assert_eq!(as_ascii_str(&vm, vm.root_at(r_large)), Some(expected_large.as_str()));

    // Now survive a full compacting major GC as well!
    force_major_gc(&mut vm);

    assert_eq!(as_ascii_str(&vm, vm.root_at(r_small)), Some(expected_small.as_str()));
    assert_eq!(as_ascii_str(&vm, vm.root_at(r_large)), Some(expected_large.as_str()));

    vm.pop_roots(r_small);
}

#[test]
fn intern_borrowed_ascii_direct_major_gc_and_non_ascii_fallback() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // Test direct major GC (without a preceding minor GC) promoting FLAG_HOST_ARENA strings.
    let mut direct_buf = b"direct_major_gc_survival".to_vec();
    let v_direct = unsafe { intern_borrowed_ascii(&mut vm, &direct_buf).unwrap() };
    let r_direct = vm.push_root(v_direct);

    // Non-ASCII UTF-8 must fall back to vm.alloc_str (copies immediately into UTF-16).
    let mut utf8_buf = "café 🚀 日本語".as_bytes().to_vec();
    let v_utf8 = unsafe { intern_borrowed_ascii(&mut vm, &utf8_buf).unwrap() };
    let r_utf8 = vm.push_root(v_utf8);
    // Safe to poison/drop non-ASCII source immediately before any GC because it was transcoded!
    utf8_buf.fill(0);
    drop(utf8_buf);

    assert_eq!(as_ascii_str(&vm, vm.root_at(r_utf8)), None);
    assert_eq!(as_latin1_bytes(&vm, vm.root_at(r_utf8)), None);
    assert!(as_utf16_bytes(&vm, vm.root_at(r_utf8)).is_some());
    assert_eq!(
        as_str_cow(&vm, vm.root_at(r_utf8)),
        Some(Cow::Owned("café 🚀 日本語".to_owned()))
    );

    force_major_gc(&mut vm);
    direct_buf.fill(b'Z');
    drop(direct_buf);

    assert_eq!(
        as_ascii_str(&vm, vm.root_at(r_direct)),
        Some("direct_major_gc_survival")
    );
    assert_eq!(
        as_str_cow(&vm, vm.root_at(r_utf8)),
        Some(Cow::Owned("café 🚀 日本語".to_owned()))
    );

    vm.pop_roots(r_direct);
}

#[test]
fn row_writer_all_setters_root_safety_and_drop_cleanup() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let schema = vec![
        ("smi".to_owned(), ContractShape::Number),
        ("boxed".to_owned(), ContractShape::Number),
        ("flag".to_owned(), ContractShape::Bool),
        ("opt".to_owned(), ContractShape::Option(Box::new(ContractShape::String))),
        ("copied_ascii".to_owned(), ContractShape::String),
        ("borrowed_ascii".to_owned(), ContractShape::String),
        ("unicode".to_owned(), ContractShape::String),
        ("raw_val".to_owned(), ContractShape::Number),
        ("unset".to_owned(), ContractShape::Unit),
    ];
    let reg = register_record_shape(&mut vm, &schema);

    // Verify RowWriter::Drop cleans up roots on early error return.
    let handles_before = vm.roots.handles.len();
    let err_res = push_record_with(&mut vm, &reg, |row| {
        row.set_f64(0, 123.0)?;
        row.set_str_copied(4, "partial")?;
        Err(ibex_seam::SeamError::TypeMismatch {
            path: "test".to_owned(),
            expected: "nothing",
        })
    });
    assert!(err_res.is_err());
    assert_eq!(vm.roots.handles.len(), handles_before);

    // Verify push_rows_array_with cleans up both row & array roots on mid-batch error.
    let err_batch = push_rows_array_with(&mut vm, &reg, 5, |idx, row| {
        row.set_f64(0, idx as f64)?;
        if idx == 2 {
            return Err(ibex_seam::SeamError::OutOfMemory);
        }
        Ok(())
    });
    assert!(err_batch.is_err());
    assert_eq!(vm.roots.handles.len(), handles_before);

    // Full RowWriter exercise including boxed doubles (-0.0, fractional, large), null, unset slot,
    // copied & borrowed ASCII, and non-ASCII UTF-16!
    let mut borrowed_src = b"borrowed_field_value".to_vec();
    let val = {
        let mut row = RowWriter::new(&mut vm, &reg).unwrap();
        row.set_f64(0, 42.0).unwrap();
        row.set_f64(1, std::f64::consts::PI).unwrap();
        row.set_bool(2, true);
        row.set_null(3);
        row.set_str_copied(4, "copied_ascii_value").unwrap();
        unsafe { row.set_str_borrowed(5, &borrowed_src).unwrap() };
        row.set_str_copied(6, "héllo 🌍").unwrap();
        row.set_value(7, Value::from_f64(-0.0)).unwrap();
        // Deliberately leave slot 8 ("unset") untouched -> must be Value::UNDEFINED!
        row.finish()
    };
    let r = vm.push_root(val);

    end_seam_turn(&mut vm).unwrap();
    borrowed_src.fill(b'X');
    drop(borrowed_src);

    let live_val = vm.root_at(r);
    let view = RecordView::new(&vm, live_val, &reg).unwrap();
    assert!(view.is_fast_shape());
    assert_eq!(view.len(), 9);
    assert_eq!(view.get_f64(0), Some(42.0));
    assert_eq!(view.get_f64(1), Some(std::f64::consts::PI));
    assert_eq!(view.get_bool(2), Some(true));
    assert!(view.get_value(3).is_null());
    assert_eq!(view.get_ascii_str(4), Some("copied_ascii_value"));
    assert_eq!(view.get_ascii_str(5), Some("borrowed_field_value"));
    assert_eq!(view.get_ascii_str(6), None);
    assert!(matches!(view.get_str_cow(4), Some(Cow::Borrowed("copied_ascii_value"))));
    assert!(matches!(view.get_str_cow(6), Some(Cow::Owned(ref s)) if s == "héllo 🌍"));
    let neg_zero = view.get_f64(7).unwrap();
    assert_eq!(neg_zero.to_bits(), (-0.0f64).to_bits());
    assert!(view.get_value(8).is_undefined());
    assert!(view.get_value(99).is_undefined());

    vm.pop_roots(r);
    assert_eq!(vm.roots.handles.len(), handles_before);
}

#[test]
fn views_f64_slice_bytes_latin1_shape_mutation_and_array_view() {
    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // 1. PackedDouble Array -> zero-copy as_f64_slice
    let darr = alloc_array(&mut vm, 4, ElementsKind::PackedDouble).unwrap();
    let rd = vm.push_root(Value::from_object(darr));
    for x in [1.25, -2.5, 0.0, 99.75] {
        let p = vm.root_at(rd).as_ptr().unwrap();
        array_push(&mut vm, p, Value::from_f64(x)).unwrap();
    }
    assert_eq!(
        as_f64_slice(&vm, vm.root_at(rd)),
        Some(&[1.25, -2.5, 0.0, 99.75][..])
    );

    // ArrayView over PackedDouble array
    let dview = ArrayView::new(&vm, vm.root_at(rd)).unwrap();
    assert_eq!(dview.len(), 4);
    assert_eq!(dview.as_f64_slice(), Some(&[1.25, -2.5, 0.0, 99.75][..]));
    let collected: Vec<f64> = dview.iter().map(|v| v.as_f64().unwrap()).collect();
    assert_eq!(collected, vec![1.25, -2.5, 0.0, 99.75]);
    let rev_collected: Vec<f64> = dview.iter().rev().map(|v| v.as_f64().unwrap()).collect();
    assert_eq!(rev_collected, vec![99.75, 0.0, -2.5, 1.25]);

    // Growing length creates holes -> as_f64_slice MUST return None!
    let p = vm.root_at(rd).as_ptr().unwrap();
    array_set_length(&mut vm, p, 8).unwrap();
    assert_eq!(as_f64_slice(&vm, vm.root_at(rd)), None);
    let holey_view = ArrayView::new(&vm, vm.root_at(rd)).unwrap();
    assert_eq!(holey_view.len(), 8);
    assert!(holey_view.get(5).unwrap().is_undefined());

    // 2. ArrayBuffer & TypedArray (including non-zero byte_offset sub-view!) -> zero-copy as_bytes
    let ab = alloc_array_buffer(&mut vm, 16).unwrap();
    let rab = vm.push_root(Value::from_object(ab));
    {
        let ept_handle = unsafe {
            (*(vm.heap.ptr_to_raw(vm.root_at(rab).as_ptr().unwrap())
                as *const ibex_heap::ArrayBufferCell))
                .ept_handle
        };
        let slice = unsafe {
            vm.heap
                .ept
                .resolve_subslice_mut(ept_handle, ibex_heap::EPT_KIND_BUFFER, 0, 16)
                .unwrap()
        };
        for (i, b) in slice.iter_mut().enumerate() {
            *b = (i as u8) + 10;
        }
    }
    assert_eq!(
        as_bytes(&vm, vm.root_at(rab)),
        Some(&[10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25][..])
    );

    let ta = alloc_typed_array(&mut vm, TypedArrayKind::Uint8, 10).unwrap();
    let rta = vm.push_root(Value::from_object(ta));
    for i in 0..10 {
        let p = vm.root_at(rta).as_ptr().unwrap();
        typed_array_set(&vm, p, i, Value::from_f64((100 + i) as f64));
    }
    assert_eq!(
        as_bytes(&vm, vm.root_at(rta)),
        Some(&[100, 101, 102, 103, 104, 105, 106, 107, 108, 109][..])
    );

    // Adjust TypedArrayCell to a sliced view [byte_offset = 3 .. byte_offset + 4]
    unsafe {
        let cell = vm.heap.ptr_to_raw(vm.root_at(rta).as_ptr().unwrap()) as *mut TypedArrayCell;
        (*cell).byte_offset = 3;
        (*cell).byte_len = 4;
        (*cell).header.extra = 4;
    }
    assert_eq!(as_bytes(&vm, vm.root_at(rta)), Some(&[103, 104, 105, 106][..]));
    assert_eq!(as_bytes(&vm, Value::from_f64(1.0)), None);

    // 3. Latin-1 string containing bytes >= 0x80
    let latin1_ptr = vm.alloc_ascii(&[b'c', b'a', b'f', 0xE9]).unwrap();
    let rlat = vm.push_root(Value::from_string(latin1_ptr));
    assert_eq!(as_latin1_bytes(&vm, vm.root_at(rlat)), Some(&[b'c', b'a', b'f', 0xE9][..]));
    assert_eq!(as_ascii_str(&vm, vm.root_at(rlat)), None);
    assert_eq!(as_utf16_bytes(&vm, vm.root_at(rlat)), None);
    assert_eq!(as_str_cow(&vm, vm.root_at(rlat)), Some(Cow::Owned("café".to_owned())));

    // 4. RecordView shape-mutated fallback (property added & property deleted -> dict shape!)
    let reg = register_record_shape(
        &mut vm,
        &[
            ("id".to_owned(), ContractShape::Number),
            ("name".to_owned(), ContractShape::String),
            ("active".to_owned(), ContractShape::Bool),
        ],
    );
    let rec = push_record_with(&mut vm, &reg, |row| {
        row.set_f64(0, 7.0)?;
        row.set_str_copied(1, "alpha")?;
        row.set_bool(2, true);
        Ok(())
    })
    .unwrap();
    let rrec = vm.push_root(rec);
    assert!(RecordView::new(&vm, vm.root_at(rrec), &reg).unwrap().is_fast_shape());

    // Mutate shape by adding an extra JS property `extra = 99`
    let extra_atom = vm.roots.atoms.intern("extra");
    let rec_ptr = vm.root_at(rrec).as_ptr().unwrap();
    put_own_prop_unchecked(&mut vm, rec_ptr, extra_atom, Value::from_f64(99.0)).unwrap();
    {
        let v = RecordView::new(&vm, vm.root_at(rrec), &reg).unwrap();
        assert!(!v.is_fast_shape(), "shape must differ after adding property");
        assert_eq!(v.get_f64(0), Some(7.0));
        assert_eq!(v.get_ascii_str(1), Some("alpha"));
        assert_eq!(v.get_bool(2), Some(true));
    }

    // Mutate shape further by deleting `"name"` (transitions to dictionary shape!)
    let name_atom = vm.roots.atoms.intern("name");
    let rec_val = vm.root_at(rrec);
    assert!(delete_prop_by_atom(&mut vm, rec_val, name_atom));
    {
        let v = RecordView::new(&vm, vm.root_at(rrec), &reg).unwrap();
        assert!(!v.is_fast_shape());
        assert_eq!(v.get_f64(0), Some(7.0));
        assert!(v.get_value(1).is_undefined());
        assert_eq!(v.get_ascii_str(1), None);
        assert_eq!(v.get_bool(2), Some(true));
    }

    vm.pop_roots(rd);
}

/// Contiguous packed Contract buffer for 4,096 six-field rows (zero per-row Vec/String heap allocs).
struct PackedContractRows {
    id: Vec<f64>,
    name_spans: Vec<(usize, usize)>,
    active: Vec<bool>,
    score: Vec<f64>,
    zone_spans: Vec<(usize, usize)>,
    minute: Vec<f64>,
    str_blob: Vec<u8>,
}

impl PackedContractRows {
    fn generate(n: usize) -> Self {
        let mut id = Vec::with_capacity(n);
        let mut name_spans = Vec::with_capacity(n);
        let mut active = Vec::with_capacity(n);
        let mut score = Vec::with_capacity(n);
        let mut zone_spans = Vec::with_capacity(n);
        let mut minute = Vec::with_capacity(n);
        let mut str_blob = Vec::with_capacity(n * 20);

        use std::io::Write;
        for i in 0..n {
            id.push(i as f64);
            let ns = str_blob.len();
            write!(&mut str_blob, "station_{i:04}").unwrap();
            name_spans.push((ns, str_blob.len()));

            active.push((i & 1) == 0);
            score.push(((i * 17) % 1000) as f64);

            let zs = str_blob.len();
            write!(&mut str_blob, "zone_{}", i & 7).unwrap();
            zone_spans.push((zs, str_blob.len()));

            minute.push((i % 60) as f64);
        }

        Self {
            id,
            name_spans,
            active,
            score,
            zone_spans,
            minute,
            str_blob,
        }
    }

    #[inline]
    fn name_bytes(&self, i: usize) -> &[u8] {
        let (s, e) = self.name_spans[i];
        &self.str_blob[s..e]
    }

    #[inline]
    fn zone_bytes(&self, i: usize) -> &[u8] {
        let (s, e) = self.zone_spans[i];
        &self.str_blob[s..e]
    }
}

#[test]
fn bench_4096_rows_contract_value_vs_zero_copy() {
    const N: usize = 4096;

    let schema = vec![
        ("id".to_owned(), ContractShape::Number),
        ("name".to_owned(), ContractShape::String),
        ("active".to_owned(), ContractShape::Bool),
        ("score".to_owned(), ContractShape::Number),
        ("zone".to_owned(), ContractShape::String),
        ("minute".to_owned(), ContractShape::Number),
    ];

    // Prepare legacy ContractValue rows (already allocated) + packed zero-copy Contract buffer.
    let legacy_rows: Vec<Vec<ContractValue>> = (0..N)
        .map(|i| {
            vec![
                ContractValue::Number(i as f64),
                ContractValue::String(format!("station_{i:04}")),
                ContractValue::Bool((i & 1) == 0),
                ContractValue::Number(((i * 17) % 1000) as f64),
                ContractValue::String(format!("zone_{}", i & 7)),
                ContractValue::Number((i % 60) as f64),
            ]
        })
        .collect();
    let packed = PackedContractRows::generate(N);

    // Use a single iteration under IBEX_GC_STRESS=1 so stress tests stay fast; 10 warm iterations otherwise.
    let mut vm_legacy = Vm::new(VmConfig::default()).unwrap();
    let reg_legacy = register_record_shape(&mut vm_legacy, &schema);
    let mut vm_zc = Vm::new(VmConfig::default()).unwrap();
    let reg_zc = register_record_shape(&mut vm_zc, &schema);
    let iters = if vm_legacy.heap.gc_stress { 1 } else { 10 };

    // ------------------------------------------------------------------------
    // 1. Legacy ContractValue path: materialize_record_batch -> read_record_row
    // ------------------------------------------------------------------------
    let mut legacy_in_ms = f64::INFINITY;
    let mut legacy_out_ms = f64::INFINITY;
    for _ in 0..iters {
        let t0 = Instant::now();
        let arr_val = materialize_record_batch(&mut vm_legacy, &reg_legacy, &legacy_rows).unwrap();
        let in_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let root = vm_legacy.push_root(arr_val);

        let arr_ptr = vm_legacy.root_at(root).as_ptr().unwrap();
        let t1 = Instant::now();
        let mut sum = 0.0f64;
        let mut str_bytes = 0usize;
        for i in 0..N {
            let rv = ibex_vm::object::array_get(&vm_legacy, arr_ptr, i);
            let row = read_record_row(&mut vm_legacy, &reg_legacy, rv).unwrap();
            if let ContractValue::Number(x) = row[0] {
                sum += x;
            }
            if let ContractValue::String(ref s) = row[1] {
                str_bytes += s.len();
            }
            if let ContractValue::Number(x) = row[3] {
                sum += x;
            }
            if let ContractValue::String(ref s) = row[4] {
                str_bytes += s.len();
            }
            if let ContractValue::Number(x) = row[5] {
                sum += x;
            }
        }
        let out_ms = t1.elapsed().as_secs_f64() * 1000.0;
        black_box((sum, str_bytes));
        vm_legacy.pop_roots(root);
        end_seam_turn(&mut vm_legacy).unwrap();

        legacy_in_ms = legacy_in_ms.min(in_ms);
        legacy_out_ms = legacy_out_ms.min(out_ms);
    }

    // ------------------------------------------------------------------------
    // 2. Zero-copy path: push_rows_array_with (RowWriter + set_str_borrowed) ->
    //    ArrayView + RecordView (compile-time borrow-checked zero-copy reads!)
    // ------------------------------------------------------------------------
    let mut zc_in_ms = f64::INFINITY;
    let mut zc_out_ms = f64::INFINITY;
    for iter in 0..iters {
        let t0 = Instant::now();
        let arr_val = push_rows_array_with(&mut vm_zc, &reg_zc, N, |i, row| {
            row.set_f64(0, packed.id[i])?;
            // SAFETY: `packed.str_blob` stays pinned & immutable until `end_seam_turn` below.
            unsafe { row.set_str_borrowed(1, packed.name_bytes(i))? };
            row.set_bool(2, packed.active[i]);
            row.set_f64(3, packed.score[i])?;
            unsafe { row.set_str_borrowed(4, packed.zone_bytes(i))? };
            row.set_f64(5, packed.minute[i])?;
            Ok(())
        })
        .unwrap();
        let in_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let root = vm_zc.push_root(arr_val);

        let t1 = Instant::now();
        let arr_view = ArrayView::new(&vm_zc, vm_zc.root_at(root)).unwrap();
        assert_eq!(arr_view.len(), N);
        let mut sum = 0.0f64;
        let mut str_bytes = 0usize;
        let mut active_count = 0usize;
        for rec in arr_view.iter_records(&reg_zc) {
            let r = rec.unwrap();
            sum += r.get_f64(0).unwrap();
            str_bytes += r.get_ascii_str(1).unwrap().len();
            if r.get_bool(2).unwrap() {
                active_count += 1;
            }
            sum += r.get_f64(3).unwrap();
            str_bytes += r.get_ascii_str(4).unwrap().len();
            sum += r.get_f64(5).unwrap();
        }
        let out_ms = t1.elapsed().as_secs_f64() * 1000.0;
        black_box((sum, str_bytes, active_count));
        assert_eq!(active_count, N / 2);
        assert_eq!(str_bytes, N * (12 + 6)); // "station_XXXX" (12) + "zone_X" (6)

        // On the last iteration, verify copy-on-promotion at turn end preserves every single row!
        if iter + 1 == iters {
            end_seam_turn(&mut vm_zc).unwrap();
            let arr_view_after = ArrayView::new(&vm_zc, vm_zc.root_at(root)).unwrap();
            for (i, rec) in arr_view_after.iter_records(&reg_zc).enumerate() {
                let r = rec.unwrap();
                assert_eq!(r.get_f64(0), Some(packed.id[i]));
                assert_eq!(
                    r.get_ascii_str(1).unwrap().as_bytes(),
                    packed.name_bytes(i)
                );
                assert_eq!(r.get_bool(2), Some(packed.active[i]));
                assert_eq!(r.get_f64(3), Some(packed.score[i]));
                assert_eq!(
                    r.get_ascii_str(4).unwrap().as_bytes(),
                    packed.zone_bytes(i)
                );
                assert_eq!(r.get_f64(5), Some(packed.minute[i]));
            }
            vm_zc.pop_roots(root);
        } else {
            vm_zc.pop_roots(root);
            end_seam_turn(&mut vm_zc).unwrap();
        }

        zc_in_ms = zc_in_ms.min(in_ms);
        zc_out_ms = zc_out_ms.min(out_ms);
    }

    let legacy_total = legacy_in_ms + legacy_out_ms;
    let zc_total = zc_in_ms + zc_out_ms;
    eprintln!(
        "\n=== 4,096 six-field rows seam benchmark (best of {iters}) ===\n\
         ContractValue (legacy):  Contract->JS = {legacy_in_ms:.3} ms | JS->Rust = {legacy_out_ms:.3} ms | total = {legacy_total:.3} ms\n\
         Zero-Copy (RowWriter+RecordView): Contract->JS = {zc_in_ms:.3} ms | JS->Rust = {zc_out_ms:.3} ms | total = {zc_total:.3} ms\n\
         Speedup: Contract->JS = {:.2}x | JS->Rust = {:.2}x | total = {:.2}x\n",
        legacy_in_ms / zc_in_ms,
        legacy_out_ms / zc_out_ms,
        legacy_total / zc_total,
    );
}

#[test]
fn seam_nested_records_direct_option_and_list_materialize_and_roundtrip() {
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_seam::{
        SeamError, materialize_record_row, push_contract_value, read_contract_value,
    };

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let inner_fields = vec![
        ("n".to_owned(), ContractShape::Number),
        ("label".to_owned(), ContractShape::String),
    ];
    let outer_fields = vec![
        (
            "nested".to_owned(),
            ContractShape::Record(vec![("n".to_owned(), ContractShape::Number)]),
        ),
        (
            "opt_some".to_owned(),
            ContractShape::Option(Box::new(ContractShape::Record(inner_fields.clone()))),
        ),
        (
            "opt_none".to_owned(),
            ContractShape::Option(Box::new(ContractShape::Record(inner_fields.clone()))),
        ),
        (
            "items".to_owned(),
            ContractShape::List(Box::new(ContractShape::Record(inner_fields.clone()))),
        ),
    ];
    let reg = register_record_shape(&mut vm, &outer_fields);

    let expected_row = vec![
        ContractValue::Record(vec![ContractValue::Number(3.0)]),
        ContractValue::Option(Some(Box::new(ContractValue::Record(vec![
            ContractValue::Number(7.0),
            ContractValue::String("alpha".into()),
        ])))),
        ContractValue::Option(None),
        ContractValue::List(vec![
            ContractValue::Record(vec![
                ContractValue::Number(10.0),
                ContractValue::String("first".into()),
            ]),
            ContractValue::Record(vec![
                ContractValue::Number(20.0),
                ContractValue::String("second".into()),
            ]),
        ]),
    ];

    let row_val = materialize_record_row(&mut vm, &reg, &expected_row).unwrap();
    let root = vm.push_root(row_val);
    end_seam_turn(&mut vm).unwrap();
    let live_row = vm.root_at(root);

    // Expose to JS and verify nested fields are real JS objects/arrays.
    vm.set_global("row", live_row).unwrap();
    let ibc = compile_source(
        "globalThis.sum = row.nested.n + row.opt_some.n + row.items[0].n + row.items[1].n + (row.opt_none === null ? 1 : 0);",
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();
    let sum = vm.get_global("sum");
    assert_eq!(sum.as_f64(), Some(41.0));

    let live_row = vm.root_at(root);
    let roundtrip_fast = read_record_row(&mut vm, &reg, live_row).unwrap();
    assert_eq!(roundtrip_fast, expected_row);
    let roundtrip_generic = read_contract_value(
        &mut vm,
        &ContractShape::Record(outer_fields),
        live_row,
        "row",
    )
    .unwrap();
    assert_eq!(roundtrip_generic, ContractValue::Record(expected_row));
    vm.pop_roots(root);

    // Passing a Record to push_contract_value with record_shape = None must return SeamError, not panic!
    let handles_before = vm.roots.handles.len();
    let err = push_contract_value(
        &mut vm,
        &ContractValue::Record(vec![ContractValue::Number(3.0)]),
        None,
    )
    .unwrap_err();
    assert_eq!(
        err,
        SeamError::TypeMismatch {
            path: "value".to_owned(),
            expected: "registered record shape",
        }
    );
    assert_eq!(vm.roots.handles.len(), handles_before);

    // Type mismatch inside a nested list-contained record returns a typed field-path error without leaking roots.
    let bad_row = vec![
        ContractValue::Record(vec![ContractValue::Number(3.0)]),
        ContractValue::Option(None),
        ContractValue::Option(None),
        ContractValue::List(vec![ContractValue::Record(vec![
            ContractValue::String("not-a-number".into()),
            ContractValue::String("first".into()),
        ])]),
    ];
    let bad_err = materialize_record_row(&mut vm, &reg, &bad_row).unwrap_err();
    assert_eq!(
        bad_err,
        SeamError::TypeMismatch {
            path: "row.items[0].n".to_owned(),
            expected: "number",
        }
    );
    assert_eq!(vm.roots.handles.len(), handles_before);
}

#[test]
fn seam_read_record_row_rejects_non_boolean_after_js_mutation() {
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_heap::CellHeader;
    use ibex_seam::{SeamError, materialize_record_row, read_contract_value};

    let mut vm = Vm::new(VmConfig::default()).unwrap();
    let schema = vec![("ok".to_owned(), ContractShape::Bool)];
    let reg = register_record_shape(&mut vm, &schema);
    let record_shape = ContractShape::Record(schema);

    let row_val = materialize_record_row(&mut vm, &reg, &[ContractValue::Bool(false)]).unwrap();
    let root = vm.push_root(row_val);
    vm.set_global("row", row_val).unwrap();

    // Mutate `row.ok = 1` in JS — changes the value's runtime type while preserving the object's ShapeId!
    let ibc = compile_source("row.ok = 1;", &CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();

    let mutated = vm.root_at(root);
    let hdr = unsafe { *(vm.heap.ptr_to_raw(mutated.as_ptr().unwrap()) as *const CellHeader) };
    assert_eq!(
        hdr.extra, reg.shape_id,
        "mutation must preserve ShapeId to exercise read_record_row fast path"
    );

    let expected_err = SeamError::TypeMismatch {
        path: "row.ok".to_owned(),
        expected: "boolean",
    };
    assert_eq!(read_record_row(&mut vm, &reg, mutated), Err(expected_err.clone()));
    assert_eq!(
        read_contract_value(&mut vm, &record_shape, mutated, "row"),
        Err(expected_err.clone())
    );

    // Also verify falsy non-booleans and slow-path shape mutations produce the exact same error.
    for js in ["row.ok = 0;", "row.ok = 'true';", "row.ok = null;", "row.extra = 9; row.ok = 1;"] {
        let ibc = compile_source(js, &CompileOptions::default()).unwrap();
        vm.run_module(ibc).unwrap();
        let cur = vm.root_at(root);
        assert_eq!(
            read_record_row(&mut vm, &reg, cur),
            Err(expected_err.clone()),
            "js={js}"
        );
        assert_eq!(
            read_contract_value(&mut vm, &record_shape, cur, "row"),
            Err(expected_err.clone()),
            "js={js}"
        );
    }

    // Restoring a real boolean succeeds again on both APIs.
    let ibc = compile_source("row.ok = true;", &CompileOptions::default()).unwrap();
    vm.run_module(ibc).unwrap();
    let cur = vm.root_at(root);
    assert_eq!(
        read_record_row(&mut vm, &reg, cur),
        Ok(vec![ContractValue::Bool(true)])
    );
    vm.pop_roots(root);
}

#[test]
fn seam_turn_promotion_oom_poisons_vm_and_rejects_subsequent_access() {
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_heap::{ArrayBufferCell, CellHeader, CellKind, FLAG_EXTERNAL};
    use ibex_seam::{SeamError, intern_host_string, materialize_record_row};
    use ibex_vm::VmError;

    let cfg = VmConfig {
        max_heap_bytes: 4 * 1024 * 1024,
        ..VmConfig::default()
    };
    let mut vm = Vm::new(cfg).unwrap();
    vm.heap.gc_stress = false;

    let reg = register_record_shape(&mut vm, &[("n".to_owned(), ContractShape::Number)]);
    let row = materialize_record_row(&mut vm, &reg, &[ContractValue::Number(1.0)]).unwrap();
    let row_root = vm.push_root(row);

    // Hold a 2 MiB live external ArrayBuffer + a 1.5 MiB HostArena string rooted across turn end
    // so copy-on-promotion at `gc.rs:930` hits OutOfMemory inside `collect_major`.
    let (ext_id, ept_handle) = vm
        .alloc_external_gc(
            vec![0x42u8; 2 * 1024 * 1024].into_boxed_slice(),
            ibex_heap::EPT_KIND_BUFFER,
        )
        .unwrap();
    let ab = vm
        .alloc_gc(core::mem::size_of::<ArrayBufferCell>())
        .unwrap();
    unsafe {
        let c = vm.heap.ptr_to_raw(ab) as *mut ArrayBufferCell;
        (*c).header = CellHeader::new(
            CellKind::ArrayBuffer,
            FLAG_EXTERNAL,
            0,
            (2 * 1024 * 1024) as u32,
        );
        (*c).ext_id = ext_id;
        (*c).pad = 0;
        (*c).ept_handle = ept_handle;
        (*c).ept_pad = 0;
    }
    let ab_root = vm.push_root(Value::from_object(ab));

    let big_str = "x".repeat(1536 * 1024);
    let s_val = intern_host_string(&mut vm, &big_str).unwrap();
    let s_root = vm.push_root(s_val);

    assert_eq!(end_seam_turn(&mut vm), Err(SeamError::OutOfMemory));
    assert!(vm.heap.is_poisoned());
    assert!(
        vm.heap.external_slice(ext_id).is_some(),
        "live external payload must remain intact after aborted evacuation"
    );

    // Subsequent VM and seam accesses fail closed instead of touching partially evacuated state.
    assert!(vm.alloc_gc(16).is_err());
    assert!(vm.alloc_ascii_fast(b"hello").is_err());
    let ibc = compile_source("1 + 2", &CompileOptions::default()).unwrap();
    assert!(matches!(vm.run_module(ibc), Err(VmError::OutOfMemory)));
    assert_eq!(
        materialize_record_row(&mut vm, &reg, &[ContractValue::Number(2.0)]),
        Err(SeamError::OutOfMemory)
    );
    let row_val = vm.root_at(row_root);
    assert_eq!(
        read_record_row(&mut vm, &reg, row_val),
        Err(SeamError::OutOfMemory)
    );
    assert!(RecordView::new(&vm, row_val, &reg).is_none());

    let _ = (ab_root, s_root);
    vm.pop_roots(row_root);
}

#[test]
fn exact3_host_promise_row_writer_idle_drain_cancel_detach_and_snapshot() {
    use ibex_compile::{CompileOptions, compile_source};
    use ibex_heap::DEFAULT_MAX_HEAP_BYTES;
    use ibex_seam::{RunOutcome, as_bytes, push_rows_array_with};
    use ibex_vm::{VmError, object};

    let mut vm = Vm::new(VmConfig::default()).unwrap();

    // 1. Register Contract row schema and create a HostPromise for async query turn #1.
    let reg = register_record_shape(
        &mut vm,
        &[
            ("id".to_owned(), ContractShape::Number),
            ("station".to_owned(), ContractShape::String),
            ("express".to_owned(), ContractShape::Bool),
        ],
    );
    let (p_val, hp) = vm.create_host_promise(1).unwrap();
    vm.set_global("queryPromise", p_val).unwrap();

    // Attach JS `.then` pipeline that iterates the zero-copy rows and runs a loop (needs stepped fuel).
    let ibc = compile_source(
        r#"
        globalThis.summary = "";
        globalThis.cancelledReason = "";
        queryPromise
            .then((rows) => {
                let total = 0;
                for (let i = 0; i < rows.length; i++) {
                    total += rows[i].id;
                }
                return rows[0].station + ":" + rows[1].station + ":" + total;
            })
            .then((text) => {
                let pad = 0;
                for (let k = 0; k < 12; k++) pad += k;
                globalThis.summary = text + ":" + pad;
            });
        "#,
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(ibc).unwrap();

    // 2. save_snapshot MUST refuse while HostPromise (HostRoot) is live!
    assert!(matches!(vm.save_snapshot(), Err(VmError::Verify(_))));

    // 3. Force minor AND major GC while HostPromise is pending!
    vm.sync_heap_from_state();
    vm.heap.collect_minor(&mut vm.roots).unwrap();
    vm.heap.collect_major(&mut vm.roots).unwrap();
    vm.sync_state_from_heap();

    // 4. Materialize zero-copy rows with RowWriter and resolve the HostPromise!
    let rows_val = push_rows_array_with(&mut vm, &reg, 2, |i, w| match i {
        0 => {
            w.set_f64(0, 10.0)?;
            w.set_str_copied(1, "SanFrancisco")?;
            w.set_bool(2, true);
            Ok(())
        }
        _ => {
            w.set_f64(0, 25.0)?;
            w.set_str_copied(1, "PaloAlto")?;
            w.set_bool(2, false);
            Ok(())
        }
    })
    .unwrap();
    vm.resolve_host_promise(&hp, rows_val).unwrap();
    assert_eq!(vm.live_host_root_count(), 0);

    // 5. End seam turn (copy-on-promotes HostArena strings) and drain microtasks with stepped fuel!
    end_seam_turn(&mut vm).unwrap();
    let mut out = vm.drain_microtasks_stepped_with_fuel(4).unwrap();
    assert!(matches!(out, RunOutcome::OutOfFuel));
    let mut steps = 0u32;
    while matches!(out, RunOutcome::OutOfFuel) {
        steps += 1;
        assert!(steps < 32);
        out = vm.drain_microtasks_stepped_with_fuel(4).unwrap();
    }
    assert!(matches!(out, RunOutcome::Completed(_)));
    // Unlimited budget must be restored automatically after stepped drain completes!
    assert_eq!(vm.fuel_remaining(), u64::MAX);
    let summary = vm.get_global("summary");
    assert_eq!(vm.format_value(summary), "SanFrancisco:PaloAlto:35:66");

    // 6. Test turn cancellation: create turn #2 promise + pinned root, cancel_turn rejects & unpins!
    let (_p2_val, hp2) = vm.create_host_promise(2).unwrap();
    let extra = Value::from_string(vm.alloc_str("turn2-ctx").unwrap());
    let extra_root = vm.pin_host_root(extra, 2);
    let p2_live = vm.read_host_root(hp2.host_root()).unwrap();
    vm.set_global("p2", p2_live).unwrap();
    let watch_p2 = compile_source(
        "p2.catch((e) => { globalThis.cancelledReason = String(e); });",
        &CompileOptions::default(),
    )
    .unwrap();
    vm.run_module(watch_p2).unwrap();

    let reason = Value::from_string(vm.alloc_str("client-abort").unwrap());
    assert_eq!(vm.cancel_turn(2, reason).unwrap(), 2);
    assert!(vm.read_host_root(&extra_root).is_none());
    assert!(vm.resolve_host_promise(&hp2, Value::from_f64(1.0)).is_err());
    vm.drain_microtasks().unwrap();
    let cr = vm.get_global("cancelledReason");
    assert_eq!(vm.format_value(cr), "client-abort");

    // 7. Test deterministic detach_array_buffer across both seam views and JS!
    let ab = object::alloc_array_buffer(&mut vm, 12).unwrap();
    let ab_v = Value::from_object(ab);
    assert_eq!(as_bytes(&vm, ab_v).map(|b| b.len()), Some(12));
    vm.set_global("extBuf", ab_v).unwrap();
    let ab_live = vm.get_global("extBuf");
    vm.detach_array_buffer(ab_live).unwrap();
    let ab_live2 = vm.get_global("extBuf");
    assert_eq!(as_bytes(&vm, ab_live2).map(|b| b.len()), Some(0));
    let check_ab = compile_source("globalThis.abLen = extBuf.byteLength;", &CompileOptions::default()).unwrap();
    vm.run_module(check_ab).unwrap();
    assert_eq!(vm.get_global("abLen").as_f64(), Some(0.0));

    // 8. With all HostRoots unpinned/cancelled and microtasks drained, save_snapshot succeeds!
    let snap = vm.save_snapshot().unwrap();
    let mut vm2 = Vm::from_snapshot(&snap, DEFAULT_MAX_HEAP_BYTES).unwrap();
    let s2 = vm2.get_global("summary");
    assert_eq!(vm2.format_value(s2), "SanFrancisco:PaloAlto:35:66");
}
