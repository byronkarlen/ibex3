// IBS0 snapshot restoration (`restore_snapshot`, `restore_snapshot_with_caps`, and `Vm` helpers)
// (included from `snapshot.rs` to stay below the 1,500-line file cap).

/// Restore a fresh `Vm` from a relocatable `IBS0` snapshot, verifying integrity and the
/// complete bounded heap representation BEFORE installing heap bytes, rebinding external
/// `data_ptr`s, or recompiling live `RegExpCell`s.
/// Fails closed if the snapshot declares any prelude `CapSlot`s; use
/// [`restore_snapshot_with_caps`] to supply fresh capability callbacks.
pub fn restore_snapshot(bytes: &[u8], config: VmConfig) -> Result<Vm, VmError> {
    restore_snapshot_with_caps(bytes, config, Vec::new())
}

/// Restore a fresh `Vm` from a relocatable `IBS0` v10 snapshot and rebind every declared prelude
/// [`CapSlot`] to a fresh [`CapCallback`], failing closed on any count mismatch, unknown slot, or
/// duplicate binding.
///
/// @ref LLP 0014.003#22-rebindable-prelude-capslots-in-ibs0-v10-cratesibex-vmsrcsnapshot_capsrs — restore_snapshot_with_caps
pub fn restore_snapshot_with_caps(
    bytes: &[u8],
    config: VmConfig,
    bindings: Vec<(CapSlot, CapCallback)>,
) -> Result<Vm, VmError> {
    if bytes.len() < HEADER_LEN || &bytes[0..4] != SNAPSHOT_MAGIC {
        return Err(VmError::Verify("invalid IBS0 magic".into()));
    }
    let ver = rd_u32_le(bytes, 4);
    if ver != SNAPSHOT_VERSION {
        return Err(VmError::Verify(format!("unsupported IBS0 version {ver}")));
    }
    let expected_checksum = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
    let actual_checksum = snapshot_checksum(&bytes[HEADER_LEN..]);
    if actual_checksum != expected_checksum {
        return Err(VmError::Verify("IBS0 snapshot checksum mismatch".into()));
    }

    let mut r = Reader::new(&bytes[HEADER_LEN..]);
    let locked_down = r.bool_u8()?;
    let rng_state = r.u64()?;

    // 1. Intrinsics
    let intr_len = r.u32()? as usize;
    if intr_len != 86 {
        return Err(VmError::Verify("invalid IBS0 intrinsics table".into()));
    }
    let mut intr_vec = Vec::with_capacity(intr_len);
    for _ in 0..intr_len {
        intr_vec.push(r.ptr()?.raw());
    }
    let intrinsics = Intrinsics::from_u32_slice(&intr_vec)
        .ok_or_else(|| VmError::Verify("invalid IBS0 intrinsics table".into()))?;
    let host_slots = r.ptr()?;

    // 2. AtomTable
    let atom_len = r.u32()? as usize;
    let mut atoms = AtomTable::with_capacity(atom_len.min(4096));
    for _ in 0..atom_len {
        let (s, ptr, tag, sid) = (r.str()?, r.ptr()?, r.u8()?, r.u32()?);
        if tag == 4 {
            let mut units = Vec::with_capacity((sid as usize).min(1024));
            for _ in 0..sid {
                units.push(r.u16()?);
            }
            atoms.push_restored_utf16(units.into_boxed_slice(), ptr)?;
        } else {
            let kind = AtomTable::decode_kind(tag, sid)
                .ok_or_else(|| VmError::Verify("invalid IBS0 atom kind".into()))?;
            atoms.push_restored(s, ptr, kind)?;
        }
    }

    // 3. SymbolTable
    let sym_len = r.u32()? as usize;
    if sym_len == 0 || sym_len > (ibex_value::MAX_SMALL_ID as usize) + 1 {
        return Err(VmError::Verify("invalid IBS0 SymbolTable length".into()));
    }
    let mut descriptions = Vec::with_capacity(sym_len.min(1024));
    for _ in 0..sym_len {
        if r.bool_u8()? {
            descriptions.push(Some(r.str()?));
        } else {
            descriptions.push(None);
        }
    }
    let gf_len = r.u32()? as usize;
    let mut global_for = HashMap::with_capacity(gf_len.min(1024));
    let mut registered = HashSet::with_capacity(gf_len.min(1024));
    for _ in 0..gf_len {
        let k = r.str()?;
        let raw_id = r.u32()?;
        if raw_id == 0
            || raw_id > ibex_value::MAX_SMALL_ID
            || (raw_id as usize) >= descriptions.len()
        {
            return Err(VmError::Verify(
                "IBS0 SymbolTable global_for id out of bounds".into(),
            ));
        }
        let id = SymbolId(raw_id);
        if global_for.insert(k, id).is_some() {
            return Err(VmError::Verify(
                "duplicate IBS0 SymbolTable global_for key".into(),
            ));
        }
        registered.insert(id.0);
    }
    let symbols = SymbolTable::from_parts(descriptions, global_for, registered);

    // 4. ShapeTable
    let proto_epoch = r.u32()?;
    let frozen_empty_shape = r.u32()?;
    let sh_len = r.u32()? as usize;
    let mut shapes_vec = Vec::with_capacity(sh_len.min(4096));
    for _ in 0..sh_len {
        let id = r.u32()?;
        let parent = r.u32()?;
        let key = r.u32()?;
        let slot = r.u32()?;
        let prop_count = r.u32()?;
        let attrs = r.u8()?;
        let flags = r.u16()?;
        let tlen = r.u32()? as usize;
        let transitions = if tlen == 0 {
            crate::shape::ShapeTransitions::Empty
        } else if tlen == 1 {
            let a = r.u32()?;
            let at = r.u8()?;
            let ch = r.u32()?;
            crate::shape::ShapeTransitions::One([(a, at, ch)])
        } else {
            let mut v = Vec::with_capacity(tlen.min(256));
            for _ in 0..tlen {
                let a = r.u32()?;
                let at = r.u8()?;
                let ch = r.u32()?;
                v.push((a, at, ch));
            }
            crate::shape::ShapeTransitions::Many(Box::new(v))
        };
        let prop_map = if (flags & SHAPE_FLAG_DICT) != 0 {
            let mlen = r.u32()? as usize;
            let mut map = crate::shape::FxHashMap::with_capacity_and_hasher(
                mlen.min(1024),
                crate::shape::FxBuildHasher,
            );
            for _ in 0..mlen {
                let k = r.u32()?;
                let pslot = r.u32()?;
                let pattrs = r.u8()?;
                map.insert(
                    k,
                    PropDesc {
                        slot: pslot,
                        attrs: pattrs,
                    },
                );
            }
            Some(Box::new(map))
        } else {
            None
        };
        shapes_vec.push(Shape {
            id,
            parent,
            key,
            slot,
            prop_count,
            attrs,
            flags,
            transitions,
            prop_map,
            enum_cache: None,
        });
    }
    let shapes = ShapeTable::from_parts(shapes_vec, proto_epoch, frozen_empty_shape);

    // 5. Heap regions + externals
    let tpl = r.bytes()?;
    let saved_old_start = r.u32()?;
    let old_in_b = r.bool_u8()?;
    let old_bytes = r.bytes()?;
    let ext_len = r.u32()? as usize;
    let mut externals = Vec::with_capacity(ext_len.min(1024));
    for _ in 0..ext_len {
        let live = r.bool_u8()?;
        let data = if live {
            r.bytes()?.to_vec().into_boxed_slice()
        } else {
            Box::new([])
        };
        let used_len = data.len();
        externals.push(ExternalPayload {
            data: ibex_heap::ExternalBacking::Owned(data),
            used_len,
            marked: live,
            live,
        });
    }

    // 6. Live RegExpCell offsets
    let re_len = r.u32()? as usize;
    let mut regexp_ptrs = Vec::with_capacity(re_len.min(1024));
    for _ in 0..re_len {
        regexp_ptrs.push(r.ptr()?);
    }

    // 7. Embedded `.ibc` modules + materialized per-module string caches
    let mod_count = r.u32()? as usize;
    let active_module = r.u32()?;
    let mut saved_modules = Vec::with_capacity(mod_count.min(64));
    for _ in 0..mod_count {
        let mod_bytes = r.bytes()?;
        let ms_len = r.u32()? as usize;
        let mut mod_strings = Vec::with_capacity(ms_len.min(4096));
        for _ in 0..ms_len {
            mod_strings.push(r.ptr()?);
        }
        saved_modules.push((mod_bytes, mod_strings));
    }

    // 8. Bound callbacks + promise tables
    let ps_len = r.u32()? as usize;
    let mut promise_settled = Vec::with_capacity(ps_len.min(1024));
    for _ in 0..ps_len {
        promise_settled.push(r.bool_u8()?);
    }
    let cr_len = r.u32()? as usize;
    let mut combinator_remaining = Vec::with_capacity(cr_len.min(1024));
    for _ in 0..cr_len {
        combinator_remaining.push(r.u32()?);
    }
    let cb_len = r.u32()? as usize;
    let mut bound_callbacks = Vec::with_capacity(cb_len.min(1024));
    for _ in 0..cb_len {
        let tag = r.u8()?;
        let cb = match tag {
            0 => BoundCallback::PromiseResolve {
                promise: r.ptr()?,
                settled_id: r.u32()?,
            },
            1 => BoundCallback::PromiseReject {
                promise: r.ptr()?,
                settled_id: r.u32()?,
            },
            2 => BoundCallback::PromiseFinally {
                on_finally: Value(r.u64()?),
                is_reject: r.bool_u8()?,
            },
            3 => BoundCallback::PromiseCombStep {
                kind: r.u8()?,
                is_reject: r.bool_u8()?,
                index: r.u32()?,
                out_promise: r.ptr()?,
                results_arr: r.ptr()?,
                counter_id: r.u32()?,
                settled_id: r.u32()?,
            },
            4 => {
                let target = Value(r.u64()?);
                let this_arg = Value(r.u64()?);
                let n = r.u32()? as usize;
                let mut preset_args = Vec::with_capacity(n.min(256));
                for _ in 0..n {
                    preset_args.push(Value(r.u64()?));
                }
                BoundCallback::BoundFn {
                    target,
                    this_arg,
                    preset_args,
                }
            }
            5 => BoundCallback::ProxyRevoke { proxy: r.ptr()? },
            6 => BoundCallback::IteratorNext {
                kind: iter_kind_from_u8(r.u8()?)?,
                target: Value(r.u64()?),
                index: r.u32()?,
                clear_epoch: r.u32()?,
                exhausted: r.bool_u8()?,
            },
            _ => {
                return Err(VmError::Verify(format!(
                    "invalid IBS0 BoundCallback tag {tag}"
                )));
            }
        };
        bound_callbacks.push(cb);
    }

    let mut web_slots = [Value::UNDEFINED; 4];
    for ws in &mut web_slots {
        *ws = Value(r.u64()?);
    }
    let abort_signal_atom = r.u32()?;
    let ext_n = r.u32()? as usize;
    let mut ext_natives = Vec::with_capacity(ext_n.min(64));
    for _ in 0..ext_n {
        ext_natives.push((r.u16()?, r.str()?));
    }

    let cap_n = r.u32()? as usize;
    if cap_n != bindings.len() {
        return Err(VmError::Verify(format!(
            "IBS0 prelude HostCap binding count mismatch: expected {cap_n}, got {}",
            bindings.len()
        )));
    }
    let mut prelude_caps = Vec::with_capacity(cap_n.min(64));
    let mut seen_cap_slots = HashSet::with_capacity(cap_n.min(64));
    for _ in 0..cap_n {
        let slot = r.u32()?;
        let generation = r.u32()?;
        if generation == 0
            || generation > 65_535
            || (slot as usize) >= crate::cap_table::DEFAULT_MAX_CAPS
            || !seen_cap_slots.insert(slot)
        {
            return Err(VmError::Verify(
                "invalid, out-of-range, or duplicate prelude CapSlot in IBS0 snapshot".into(),
            ));
        }
        prelude_caps.push(CapSlot { slot, generation });
    }

    let tc_len = r.u32()? as usize;
    let tc_entry_overhead = core::mem::size_of::<((u32, String), Value)>().max(1);
    if tc_len > config.max_heap_bytes / tc_entry_overhead {
        return Err(VmError::OutOfMemory);
    }
    let mut template_cache = HashMap::with_capacity(tc_len.min(1024));
    let mut tc_total_bytes = 0usize;
    let mut tc_str_bytes = 0usize;
    for _ in 0..tc_len {
        let mid = r.u32()?;
        let site_len = r.u32()? as usize;
        let entry_bytes = tc_entry_overhead.saturating_add(site_len);
        tc_total_bytes = tc_total_bytes.saturating_add(entry_bytes);
        if tc_total_bytes > config.max_heap_bytes {
            return Err(VmError::OutOfMemory);
        }
        let site_bytes = r.take(site_len)?;
        let site = std::str::from_utf8(site_bytes)
            .map_err(|_| VmError::Verify("invalid UTF-8 in IBS0 template_cache key".into()))?
            .to_owned();
        let val = Value(r.u64()?);
        tc_str_bytes = tc_str_bytes.saturating_add(site.capacity());
        if template_cache.insert((mid, site), val).is_some() {
            return Err(VmError::Verify("duplicate IBS0 template_cache key".into()));
        }
    }

    if r.pos != r.data.len() {
        return Err(VmError::Verify("trailing bytes in IBS0 snapshot".into()));
    }

    if bindings.len() != prelude_caps.len() {
        return Err(VmError::Verify(format!(
            "IBS0 prelude HostCap binding count mismatch: expected {}, got {}",
            prelude_caps.len(),
            bindings.len()
        )));
    }
    let mut bound_slots = HashSet::with_capacity(bindings.len());
    for &(slot, _) in &bindings {
        if !prelude_caps.contains(&slot) || !bound_slots.insert(slot.slot) {
            return Err(VmError::Verify(format!(
                "unexpected or duplicate IBS0 prelude CapSlot ({}, gen {})",
                slot.slot, slot.generation
            )));
        }
    }

    // Complete pre-install validation of the bounded heap & root graph!
    validate_snapshot_image(
        tpl,
        saved_old_start,
        old_bytes,
        &externals,
        &intrinsics,
        host_slots,
        &atoms,
        &symbols,
        &shapes,
        &regexp_ptrs,
        &saved_modules,
        active_module,
        &promise_settled,
        &combinator_remaining,
        &bound_callbacks,
        &web_slots,
        abort_signal_atom,
        &prelude_caps,
        &template_cache,
    )?;

    // Construct fresh VM shell and check geometry BEFORE installing heap bytes.
    let want_lockdown = config.lockdown;
    let mut vm = Vm::new_empty(config)?;
    if vm.heap.old_start_for(old_in_b) != saved_old_start {
        return Err(VmError::Verify(format!(
            "IBS0 snapshot heap geometry mismatch: expected old_start={saved_old_start}, got {}",
            vm.heap.old_start_for(old_in_b)
        )));
    }
    vm.heap
        .restore_snapshot_regions(tpl, old_in_b, old_bytes, externals)
        .map_err(|_| VmError::OutOfMemory)?;

    vm.locked_down = locked_down;
    vm.rng_state = rng_state;
    vm.roots.intrinsics = intrinsics;
    vm.roots.host_slots = host_slots;
    vm.roots.atoms = atoms;
    vm.roots.atoms.set_limit(vm.heap.max_heap_bytes);
    vm.wk = crate::vm::WellKnownAtoms::intern_all(&mut vm.roots.atoms);
    vm.sync_atom_aux_bytes().map_err(|_| VmError::OutOfMemory)?;
    vm.symbols = symbols;
    vm.shapes = shapes;
    vm.roots.promise_settled = promise_settled;
    vm.roots.combinator_remaining = combinator_remaining;
    vm.roots.bound_preset_bytes = crate::aux_budget::bound_callbacks_preset_bytes(&bound_callbacks);
    vm.roots.bound_callbacks = bound_callbacks;
    vm.invalidate_bound_fn_fast();
    vm.roots.web_slots = web_slots;
    vm.roots.abort_signal_atom = abort_signal_atom;
    vm.roots.template_cache = template_cache;
    vm.roots.template_cache_bytes = tc_str_bytes;
    vm.sync_kernel_aux_bytes()
        .map_err(|_| VmError::OutOfMemory)?;
    crate::host::rebind_snapshot_ext_natives(&mut vm, &ext_natives)?;
    for (slot, cb) in bindings {
        vm.roots.cap_table.bind_prelude_slot(slot, cb)?;
    }

    // Recompile only the verified live RegExpCells into the fresh VM's RegExpCache.
    for ptr in regexp_ptrs {
        let (src, flags) = unsafe {
            let c = &*(vm.heap.ptr_to_raw(ptr) as *const RegExpCell);
            (heap_string_to_rust(&vm.heap, c.source), c.flags)
        };
        let (compiled_id, _) = vm
            .regexps
            .compile_or_get(&src, flags)
            .map_err(VmError::Verify)?;
        unsafe {
            let c = vm.heap.ptr_to_raw(ptr) as *mut RegExpCell;
            (*c).header = CellHeader::new(CellKind::RegExp, 0, 0, compiled_id);
        }
    }

    // Clear any stale FLAG_PROMISE_UNHANDLED bit so `unhandled_rejections` tracking stays exact.
    vm.heap.for_each_live_cell(|_ptr, hdr, p| {
        if hdr.kind() == Some(CellKind::Promise) && (hdr.meta & FLAG_PROMISE_UNHANDLED) != 0 {
            unsafe {
                (*(p as *mut PromiseCell)).header.meta &= !FLAG_PROMISE_UNHANDLED;
            }
        }
    });

    if !saved_modules.is_empty() {
        for (mod_bytes, mod_strings) in saved_modules {
            let mid = vm.load_module_id(mod_bytes.to_vec())? as usize;
            vm.roots.mod_strings[mid] = mod_strings;
        }
        vm.activate_module(active_module);
    }

    // Never trust the untrusted snapshot's `locked_down` byte to skip intrinsic lockdown!
    if want_lockdown {
        if locked_down {
            vm.harden_restored_intrinsics();
        } else {
            vm.lockdown_intrinsics();
        }
    }

    vm.sync_kernel_aux_bytes()
        .map_err(|_| VmError::OutOfMemory)?;
    vm.sync_state_from_heap();
    Ok(vm)
}

impl Vm {
    /// Boot a fresh `Vm` directly from a compacted `IBS0` launch snapshot using the given
    /// `max_heap_bytes` cap (skipping intrinsic bootstrap and module top-level init).
    ///
    /// @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — Vm::from_snapshot helper
    pub fn from_snapshot(bytes: &[u8], max_heap_bytes: usize) -> Result<Self, VmError> {
        let cfg = VmConfig {
            max_heap_bytes,
            ..VmConfig::default()
        };
        restore_snapshot(bytes, cfg)
    }

    /// Boot a fresh `Vm` from an `IBS0` snapshot with named external native dispatchers
    /// pre-registered for portable rebinding.
    pub fn from_snapshot_with_natives(
        bytes: &[u8],
        max_heap_bytes: usize,
        external_natives: Vec<(&'static str, crate::ExternalNativeFn)>,
    ) -> Result<Self, VmError> {
        let cfg = VmConfig {
            max_heap_bytes,
            external_natives,
            ..VmConfig::default()
        };
        restore_snapshot(bytes, cfg)
    }

    /// Boot a fresh `Vm` from an `IBS0` snapshot with an explicit [`VmConfig`] (preserving
    /// requested clock, time zone, RNG, console sink, fuel budget, and lockdown policy)
    /// plus named external native dispatchers pre-registered for portable rebinding.
    pub fn from_snapshot_with_config_and_natives(
        bytes: &[u8],
        mut config: VmConfig,
        external_natives: Vec<(&'static str, crate::ExternalNativeFn)>,
    ) -> Result<Self, VmError> {
        config.external_natives = external_natives;
        restore_snapshot(bytes, config)
    }

    /// Invoke a global function by name on `globalThis` (with `this = globalThis`) and drain
    /// microtasks before returning its result.
    pub fn call_global(&mut self, name: &str, args: &[Value]) -> Result<Value, VmError> {
        let callee = self.get_global(name);
        if !callee.is_object() {
            return Err(VmError::Thrown(format!(
                "TypeError: global '{name}' is not a function"
            )));
        }
        let this_val = Value::from_object(self.roots.intrinsics.global_obj);
        let res = match self.call_value(callee, this_val, args) {
            Ok(v) => v,
            Err(exc) => {
                self.roots.pending_exception = exc;
                return Err(VmError::Thrown(self.format_thrown(exc)));
            }
        };
        let saved = self.push_root(res);
        self.drain_microtasks()?;
        let final_res = self.root_at(saved);
        self.pop_roots(saved);
        Ok(final_res)
    }
}

struct ShapeSummary {
    min_slots: usize,
    accessor_slots: Vec<usize>,
}

fn validate_shape_table(
    shapes: &ShapeTable,
    atoms: &AtomTable,
) -> Result<Vec<ShapeSummary>, VmError> {
    if shapes.shapes.len() < 2 {
        return Err(VmError::Verify(
            "IBS0 ShapeTable missing sentinel/root shapes".into(),
        ));
    }
    if shapes.shapes[0].id != 0
        || shapes.shapes[0].parent != 0
        || shapes.shapes[0].key != u32::MAX
        || shapes.shapes[0].prop_count != 0
        || shapes.shapes[1].id != 1
        || shapes.shapes[1].parent != 0
        || shapes.shapes[1].key != u32::MAX
        || shapes.shapes[1].prop_count != 0
    {
        return Err(VmError::Verify(
            "malformed IBS0 ShapeTable root shapes".into(),
        ));
    }
    if shapes.frozen_empty_shape != 0 && (shapes.frozen_empty_shape as usize) >= shapes.shapes.len()
    {
        return Err(VmError::Verify(
            "IBS0 frozen_empty_shape out of bounds".into(),
        ));
    }
    let n_shapes = shapes.shapes.len();
    let n_atoms = atoms.names.len();
    for (idx, sh) in shapes.shapes.iter().enumerate() {
        if sh.id != idx as u32 {
            return Err(VmError::Verify("IBS0 Shape id mismatch".into()));
        }
        if (sh.parent as usize) >= n_shapes {
            return Err(VmError::Verify("IBS0 Shape parent out of bounds".into()));
        }
        if sh.key != u32::MAX && (sh.key as usize) >= n_atoms {
            return Err(VmError::Verify("IBS0 Shape key atom out of bounds".into()));
        }
        let is_dict = (sh.flags & SHAPE_FLAG_DICT) != 0;
        if is_dict && sh.prop_map.is_none() {
            return Err(VmError::Verify("IBS0 dict Shape missing prop_map".into()));
        }
        for &(a, _, child) in sh.transitions.as_slice() {
            if (a as usize) >= n_atoms || child == 0 || (child as usize) >= n_shapes {
                return Err(VmError::Verify(
                    "IBS0 Shape transition atom or child out of bounds".into(),
                ));
            }
        }
        if let Some(ref map) = sh.prop_map {
            for (&k, &desc) in map.iter() {
                if (k as usize) >= n_atoms {
                    return Err(VmError::Verify(
                        "IBS0 Shape prop_map atom out of bounds".into(),
                    ));
                }
                if desc.slot > 1_000_000 {
                    return Err(VmError::Verify(
                        "IBS0 Shape prop_map slot out of range".into(),
                    ));
                }
            }
        }
        if sh.prop_count > 1_000_000 {
            return Err(VmError::Verify("IBS0 Shape prop_count out of range".into()));
        }
    }

    // 3-color parent-chain cycle check (0=unvisited, 1=visiting, 2=done).
    let mut color = vec![0u8; n_shapes];
    color[0] = 2;
    let mut stack = Vec::new();
    for start in 1..n_shapes {
        if color[start] != 0 {
            continue;
        }
        stack.clear();
        let mut cur = start;
        while cur != 0 {
            if color[cur] == 1 {
                return Err(VmError::Verify("IBS0 Shape parent cycle detected".into()));
            }
            if color[cur] == 2 {
                break;
            }
            color[cur] = 1;
            stack.push(cur);
            cur = shapes.shapes[cur].parent as usize;
        }
        for id in &stack {
            color[*id] = 2;
        }
    }

    // Precompute per-shape required slot count and accessor slot list.
    let mut summaries = Vec::with_capacity(n_shapes);
    for (idx, sh) in shapes.shapes.iter().enumerate() {
        if idx == 0 {
            summaries.push(ShapeSummary {
                min_slots: 0,
                accessor_slots: Vec::new(),
            });
            continue;
        }
        let mut min_slots = 0usize;
        let mut accessor_slots = Vec::new();
        if (sh.flags & SHAPE_FLAG_DICT) != 0 {
            if let Some(ref map) = sh.prop_map {
                for desc in map.values() {
                    let s = desc.slot as usize;
                    min_slots = min_slots.max(s + 1);
                    if (desc.attrs & crate::shape::PROP_ACCESSOR) != 0 {
                        accessor_slots.push(s);
                    }
                }
            }
        } else {
            let mut cur = idx as u32;
            let mut chain_props = 0u32;
            let mut root_reserved = 0u32;
            while cur != 0 {
                let s = &shapes.shapes[cur as usize];
                if s.key != u32::MAX {
                    chain_props += 1;
                    let slot = s.slot as usize;
                    min_slots = min_slots.max(slot + 1);
                    if (s.attrs & crate::shape::PROP_ACCESSOR) != 0 {
                        accessor_slots.push(slot);
                    }
                } else if s.parent == 0 {
                    root_reserved = s.prop_count;
                    min_slots = min_slots.max(root_reserved as usize);
                }
                cur = s.parent;
            }
            if chain_props + root_reserved != sh.prop_count {
                return Err(VmError::Verify(
                    "IBS0 non-dict Shape prop_count mismatch with parent chain".into(),
                ));
            }
        }
        summaries.push(ShapeSummary {
            min_slots,
            accessor_slots,
        });
    }
    Ok(summaries)
}

fn cell_proto_offset(kind: CellKind) -> Option<usize> {
    match kind {
        CellKind::Object | CellKind::ArrayBuffer => Some(12),
        CellKind::Array
        | CellKind::Closure
        | CellKind::NativeFn
        | CellKind::Promise
        | CellKind::Map
        | CellKind::Set
        | CellKind::WeakMap
        | CellKind::WeakSet
        | CellKind::RegExp
        | CellKind::WeakRef => Some(8),
        CellKind::TypedArray => Some(20),
        _ => None,
    }
}

fn reject_graph_cycles(
    cells: &SnapshotCells,
    tpl: &[u8],
    old_bytes: &[u8],
    bound_callbacks: &[BoundCallback],
) -> Result<(), VmError> {
    // 1. Proxy.target acyclicity (zero-hash 3-color walk indexed by cell index).
    let mut seen = vec![0u8; cells.len()];
    let mut walk: Vec<usize> = Vec::new();
    for (start_idx, &(_addr, ref start_cell)) in cells.entries.iter().enumerate() {
        if start_cell.kind != CellKind::Proxy || seen[start_idx] != 0 {
            continue;
        }
        walk.clear();
        let mut cur = Some(start_idx);
        while let Some(ci) = cur {
            if seen[ci] == 1 {
                return Err(verr("IBS0 Proxy.target chain is a cycle"));
            }
            if seen[ci] == 2 {
                break;
            }
            seen[ci] = 1;
            walk.push(ci);
            let cell = &cells.entries[ci].1;
            let buf = if cell.in_old { old_bytes } else { tpl };
            let target = rd_u32_le(buf, cell.slice_off + 8);
            cur = cells
                .get_idx(target)
                .filter(|&ti| cells.entries[ti].1.kind == CellKind::Proxy);
        }
        for &ci in &walk {
            seen[ci] = 2;
        }
    }

    // 2. Prototype chain acyclicity across all object-family cells (zero-hash 3-color walk).
    let mut proto_seen = vec![0u8; cells.len()];
    for (start_idx, &(_addr, ref start_cell)) in cells.entries.iter().enumerate() {
        if cell_proto_offset(start_cell.kind).is_none() || proto_seen[start_idx] != 0 {
            continue;
        }
        walk.clear();
        let mut cur = Some(start_idx);
        while let Some(ci) = cur {
            if proto_seen[ci] == 1 {
                return Err(verr("IBS0 prototype chain cycle detected"));
            }
            if proto_seen[ci] == 2 {
                break;
            }
            proto_seen[ci] = 1;
            walk.push(ci);
            let c = &cells.entries[ci].1;
            cur = cell_proto_offset(c.kind).and_then(|poff| {
                let buf = if c.in_old { old_bytes } else { tpl };
                let p = rd_u32_le(buf, c.slice_off + poff);
                if p != 0 { cells.get_idx(p) } else { None }
            });
        }
        for &ci in &walk {
            proto_seen[ci] = 2;
        }
    }

    // 3. BoundCallback::BoundFn target chain acyclicity.
    let mut cb_color = vec![0u8; bound_callbacks.len()];
    let mut cb_walk = Vec::new();
    for start in 0..bound_callbacks.len() {
        if cb_color[start] != 0 {
            continue;
        }
        cb_walk.clear();
        let mut cur = Some(start);
        while let Some(idx) = cur {
            if cb_color[idx] == 1 {
                return Err(verr("IBS0 BoundFn target cycle detected"));
            }
            if cb_color[idx] == 2 {
                break;
            }
            cb_color[idx] = 1;
            cb_walk.push(idx);
            cur = match &bound_callbacks[idx] {
                BoundCallback::BoundFn { target, .. } => target
                    .as_ptr()
                    .filter(|_| target.is_object())
                    .and_then(|p| cells.get(&p.raw()))
                    .filter(|c| {
                        c.kind == CellKind::NativeFn && c.extra == BuiltinId::BoundCallback as u32
                    })
                    .map(|c| {
                        let buf = if c.in_old { old_bytes } else { tpl };
                        rd_u32_le(buf, c.slice_off + 12) as usize
                    }),
                _ => None,
            };
        }
        for &idx in &cb_walk {
            cb_color[idx] = 2;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn validate_snapshot_roots(
    cells: &SnapshotCells,
    tpl: &[u8],
    old_bytes: &[u8],
    intrinsics: &Intrinsics,
    host_slots: HeapPtr32,
    atoms: &AtomTable,
    symbols: &SymbolTable,
    regexp_ptrs: &[HeapPtr32],
    regexp_count: usize,
    saved_modules: &[(&[u8], Vec<HeapPtr32>)],
    bound_callbacks: &[BoundCallback],
    promise_settled: &[bool],
    combinator_remaining: &[u32],
    web_slots: &[Value],
    abort_signal_atom: u32,
    template_cache: &HashMap<(u32, String), Value>,
) -> Result<(), VmError> {
    reject_graph_cycles(cells, tpl, old_bytes, bound_callbacks)?;
    validate_ptr_kind(
        cells,
        intrinsics.global_obj,
        false,
        |k| k == CellKind::Object,
        "intrinsics.global_obj",
    )?;
    let intr_all = intrinsics.to_u32_vec();
    for (i, &p) in intr_all[..78].iter().enumerate() {
        let ptr = HeapPtr32::new(p);
        if !host_slots.is_null() && ptr == host_slots {
            return Err(verr("IBS0 intrinsics aliases private host_slots WeakMap"));
        }
        if i < 26 {
            validate_ptr_kind(
                cells,
                ptr,
                false,
                |k| k == CellKind::Object,
                "intrinsics.proto",
            )?;
        } else if i < 56 {
            validate_ptr_kind(cells, ptr, false, is_object_family, "intrinsics.core")?;
        } else if i < 70 {
            validate_ptr_kind(
                cells,
                ptr,
                true,
                |k| k == CellKind::Object,
                "intrinsics.extra_proto",
            )?;
        } else {
            validate_ptr_kind(cells, ptr, true, is_object_family, "intrinsics.extra")?;
        }
    }
    for &p in &intr_all[78..86] {
        validate_ptr_kind(
            cells,
            HeapPtr32::new(p),
            false,
            is_string_kind,
            "intrinsics.typeof_strs",
        )?;
    }
    validate_ptr_kind(
        cells,
        host_slots,
        true,
        |k| k == CellKind::WeakMap,
        "host_slots",
    )?;
    for &c in &atoms.cells {
        validate_ptr_kind(cells, c, true, is_string_kind, "atoms.cells")?;
    }
    let mut seen_re = HashSet::with_capacity(regexp_ptrs.len());
    for &p in regexp_ptrs {
        if !seen_re.insert(p.raw()) {
            return Err(verr("duplicate IBS0 RegExp offset"));
        }
        validate_ptr_kind(cells, p, false, |k| k == CellKind::RegExp, "regexp_ptrs")?;
    }
    if regexp_ptrs.len() != regexp_count {
        return Err(verr(
            "IBS0 RegExp offset table does not cover all live RegExpCells",
        ));
    }
    for (_, mod_strings) in saved_modules {
        for &p in mod_strings {
            validate_ptr_kind(cells, p, true, is_string_kind, "mod_strings")?;
        }
    }
    for cb in bound_callbacks {
        match cb {
            BoundCallback::PromiseResolve {
                promise,
                settled_id,
            }
            | BoundCallback::PromiseReject {
                promise,
                settled_id,
            } => {
                validate_ptr_kind(
                    cells,
                    *promise,
                    false,
                    |k| k == CellKind::Promise,
                    "BoundCallback.promise",
                )?;
                if (*settled_id as usize) >= promise_settled.len() {
                    return Err(verr("IBS0 BoundCallback settled_id out of bounds"));
                }
            }
            BoundCallback::PromiseFinally { on_finally, .. } => {
                validate_value(cells, symbols, host_slots, *on_finally)?
            }
            BoundCallback::PromiseCombStep {
                out_promise,
                results_arr,
                counter_id,
                settled_id,
                ..
            } => {
                validate_ptr_kind(
                    cells,
                    *out_promise,
                    false,
                    |k| k == CellKind::Promise,
                    "BoundCallback.out_promise",
                )?;
                validate_ptr_kind(
                    cells,
                    *results_arr,
                    false,
                    |k| k == CellKind::Array,
                    "BoundCallback.results_arr",
                )?;
                if (*counter_id as usize) >= combinator_remaining.len()
                    || (*settled_id as usize) >= promise_settled.len()
                {
                    return Err(verr("IBS0 BoundCallback table index out of bounds"));
                }
            }
            BoundCallback::BoundFn {
                target,
                this_arg,
                preset_args,
            } => {
                validate_value(cells, symbols, host_slots, *target)?;
                validate_value(cells, symbols, host_slots, *this_arg)?;
                for &a in preset_args {
                    validate_value(cells, symbols, host_slots, a)?;
                }
            }
            BoundCallback::ProxyRevoke { proxy } => {
                validate_ptr_kind(
                    cells,
                    *proxy,
                    false,
                    |k| k == CellKind::Proxy,
                    "BoundCallback.proxy",
                )?;
            }
            BoundCallback::IteratorNext {
                kind,
                target,
                exhausted,
                ..
            } => {
                validate_value(cells, symbols, host_slots, *target)?;
                if !exhausted {
                    match kind {
                        IterKind::StringChars => {
                            if !target.is_string() {
                                return Err(verr(
                                    "IBS0 IteratorNext(StringChars) target is not a String",
                                ));
                            }
                        }
                        IterKind::MapEntries | IterKind::MapKeys | IterKind::MapValues => {
                            let Some(p) = target.as_ptr().filter(|_| target.is_object()) else {
                                return Err(verr("IBS0 IteratorNext(Map) target is not an Object"));
                            };
                            validate_ptr_kind(
                                cells,
                                p,
                                false,
                                |k| k == CellKind::Map,
                                "IteratorNext.Map",
                            )?;
                        }
                        IterKind::SetEntries | IterKind::SetValues => {
                            let Some(p) = target.as_ptr().filter(|_| target.is_object()) else {
                                return Err(verr("IBS0 IteratorNext(Set) target is not an Object"));
                            };
                            validate_ptr_kind(
                                cells,
                                p,
                                false,
                                |k| k == CellKind::Set,
                                "IteratorNext.Set",
                            )?;
                        }
                        IterKind::ArrayEntries | IterKind::ArrayKeys | IterKind::ArrayValues => {
                            if !target.is_object() {
                                return Err(verr(
                                    "IBS0 IteratorNext(Array) target is not an Object",
                                ));
                            }
                        }
                    }
                }
            }
        }
    }
    for &ws in web_slots {
        validate_value(cells, symbols, host_slots, ws)?;
    }
    if abort_signal_atom != 0 && !atoms.is_private_atom(abort_signal_atom) {
        return Err(verr("invalid IBS0 abort_signal_atom"));
    }
    for ((mid, _site), &val) in template_cache {
        if (*mid as usize) >= saved_modules.len() {
            return Err(verr("IBS0 template_cache module_id out of bounds"));
        }
        validate_value(cells, symbols, host_slots, val)?;
        let Some(ptr) = val.as_ptr().filter(|_| val.is_object()) else {
            return Err(verr("IBS0 template_cache entry is not an Object"));
        };
        validate_ptr_kind(
            cells,
            ptr,
            false,
            |k| k == CellKind::Array,
            "template_cache.entry",
        )?;
    }
    Ok(())
}
