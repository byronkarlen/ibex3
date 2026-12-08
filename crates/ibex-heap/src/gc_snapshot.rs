//! Ephemeron compaction, Cheney cell evacuation, and snapshot/template region export & restore.

use super::*;

impl Heap {
    /// Clear and compact dead weak collection entries after minor/major ephemeron fixpoints.
    ///
    /// @ref LLP 0010#layer-0-vm--compiler-prerequisites-ibex-heap-ibex-bc-ibex-vm-ibex-compile-ibex-aot — post-fixpoint WeakMap/WeakSet in-place compaction
    pub(super) fn clear_dead_weak_entries<F: Fn(HeapPtr32) -> bool>(&self, weak_cells: &[u32], is_dead: F) {
        let base = self.cage.base_ptr();
        for &w_off in weak_cells {
            let wp = unsafe { base.add(w_off as usize) };
            let is_map = unsafe { (*(wp as *const CellHeader)).kind() } == Some(CellKind::WeakMap);
            let entries_ptr = unsafe { (*(wp as *const CollectionCell)).entries };
            if entries_ptr.is_null() { continue; }
            let ep = unsafe { base.add(entries_ptr.raw() as usize) };
            let elen = unsafe { (*(ep as *const SmallValueArrayCell)).len as usize };
            let step = if is_map { 2 } else { 1 };
            let slots = unsafe {
                core::slice::from_raw_parts_mut(ep.add(core::mem::size_of::<SmallValueArrayCell>()) as *mut SmallValue, elen)
            };
            let (mut write, mut i) = (0usize, 0usize);
            while i + step <= elen {
                let keep = slots[i] != SmallValue::EMPTY
                    && slots[i].as_ptr().is_none_or(|kp| !kp.is_null() && !is_dead(kp));
                if keep {
                    if write != i {
                        slots[write] = slots[i];
                        if is_map { slots[write + 1] = slots[i + 1]; }
                    }
                    write += step;
                }
                i += step;
            }
            slots[write..elen].fill(SmallValue::EMPTY);
            unsafe {
                (*(ep as *mut SmallValueArrayCell)).len = write as u32;
                (*(wp as *mut CollectionCell)).header.extra = (write / step) as u32;
            }
        }
    }

    pub(super) fn scan_major_cell(
        &mut self,
        off: u32,
        hdr: CellHeader,
        roots: &mut dyn RootVisitor,
        weak_cells: &mut Vec<u32>,
        weak_refs: Option<&mut Vec<u32>>,
        oom: &mut bool,
    ) -> bool {
        let p = unsafe { self.cage.base_ptr().add(off as usize) };
        if matches!(hdr.kind(), Some(CellKind::WeakMap | CellKind::WeakSet)) {
            weak_cells.push(off);
            let mut evac = MajorEvac { heap: self, oom };
            unsafe {
                let c = &mut *(p as *mut CollectionCell);
                evac.visit_ptr(&mut c.proto); evac.visit_ptr(&mut c.props); evac.visit_ptr(&mut c.hash_table);
                if !c.entries.is_null() {
                    let ep = evac.heap.cage_base().add(c.entries.offset() as usize) as *mut CellHeader;
                    (*ep).meta |= FLAG_WEAK_ENTRIES;
                    evac.visit_ptr(&mut c.entries);
                }
            }
            true
        } else if hdr.kind() == Some(CellKind::WeakRef)
            && let Some(wr_list) = weak_refs
        {
            wr_list.push(off);
            let mut evac = MajorEvac { heap: self, oom };
            unsafe {
                let wr = &mut *(p as *mut WeakRefCell);
                evac.visit_ptr(&mut wr.proto);
                evac.visit_ptr(&mut wr.props);
            }
            false
        } else {
            let mut evac = MajorEvac { heap: self, oom };
            unsafe { scan_cell_pointers(evac.heap.cage_base(), HeapPtr32::new(off), &mut evac) };
            if hdr.kind() == Some(CellKind::Object) {
                roots.on_live_object_shape(hdr.extra);
            } else if hdr.kind() == Some(CellKind::NativeFn) {
                let nf = unsafe { &mut *(p as *mut NativeFnCell) };
                roots.on_live_native_fn(nf.header.extra, &mut nf.bound_cap, &mut evac);
                if nf.header.aux() != 0 {
                    roots.on_live_host_cap(nf.header.extra, nf.bound_cap, nf.header.aux());
                }
            }
            false
        }
    }

    pub(super) fn evacuate_cell(&mut self, ptr: HeapPtr32) -> Result<HeapPtr32, OutOfMemory> {
        let (to_start, to_end) = self.active_old_bounds();
        let base = self.cage.base_ptr();
        let src = self.raw_unchecked(ptr);
        let hdr = unsafe { *(src as *const CellHeader) };
        if hdr.is_forwarded() {
            let fwd = HeapPtr32::try_new(hdr.extra).unwrap_or_else(|| panic!("corrupt/poisoned forwarding ptr 0x{:08x} (meta=0x{:08x})", hdr.extra, hdr.meta));
            if fwd.raw() >= to_start && fwd.raw() < to_end {
                return Ok(fwd);
            }
            // Forwarded to old from-space during an aborted minor GC; follow into to-space.
            let final_dst = self.evacuate_cell(fwd)?;
            unsafe {
                let fwd_hdr = base.add(ptr.raw() as usize) as *mut CellHeader;
                (*fwd_hdr).extra = final_dst.raw();
            }
            return Ok(final_dst);
        }

        #[cfg(test)]
        self.consume_evac_fault()?;

        // Copy-on-promotion for HostArena-backed nursery strings!
        if hdr.kind() == Some(CellKind::StringExternal) && (hdr.flags() & FLAG_HOST_ARENA) != 0 {
            let ext = unsafe { &*(src as *const StringExternalCell) };
            let byte_len = ext.byte_len as usize;
            let src_ptr = self
                .ept
                .resolve(ext.ept_handle, EPT_KIND_STRING)
                .filter(|&(_, elen)| byte_len <= elen)
                .map(|(p, _)| p)
                .ok_or(OutOfMemory)?;
            let dst_off = if byte_len <= LARGE_PAYLOAD_THRESHOLD {
                let sz = string_inline_size(byte_len);
                let dst = self.alloc_old_raw(sz).ok_or(OutOfMemory)?;
                unsafe {
                    let dst_ptr = base.add(dst.raw() as usize);
                    let s = dst_ptr as *mut StringInlineCell;
                    (*s).header = CellHeader::new(
                        CellKind::StringInline,
                        hdr.flags() & FLAG_TWO_BYTE,
                        0,
                        hdr.extra,
                    );
                    (*s).hash = ext.hash;
                    (*s).byte_len = ext.byte_len;
                    core::ptr::copy_nonoverlapping(
                        src_ptr,
                        dst_ptr.add(core::mem::size_of::<StringInlineCell>()),
                        byte_len,
                    );
                }
                dst
            } else {
                // Large >16 KiB HostArena string promotes to an owned external payload.
                let cell_sz = align8(core::mem::size_of::<StringExternalCell>()) as u32;
                if self.old_ptr.checked_add(cell_sz).is_none_or(|n| n > self.old_limit) {
                    return Err(OutOfMemory);
                }
                let slice = unsafe { core::slice::from_raw_parts(src_ptr, byte_len) };
                let (ext_id, ept_handle) =
                    self.alloc_external(slice.to_vec().into_boxed_slice(), EPT_KIND_STRING)?;
                self.externals[ext_id as usize].marked = true;
                let dst = self
                    .alloc_old_raw(core::mem::size_of::<StringExternalCell>())
                    .ok_or(OutOfMemory)?;
                unsafe {
                    let s = base.add(dst.raw() as usize) as *mut StringExternalCell;
                    (*s).header = CellHeader::new(
                        CellKind::StringExternal,
                        (hdr.flags() & FLAG_TWO_BYTE) | FLAG_EXTERNAL,
                        0,
                        hdr.extra,
                    );
                    (*s).hash = ext.hash;
                    (*s).ext_id = ext_id;
                    (*s).ept_handle = ept_handle;
                    (*s).ept_pad = 0;
                    (*s).byte_len = ext.byte_len;
                    (*s).pad = 0;
                }
                dst
            };
            unsafe {
                let fwd = src as *mut CellHeader;
                (*fwd).meta |= FLAG_FORWARDED;
                (*fwd).extra = dst_off.raw();
            }
            return Ok(dst_off);
        }

        // Mark external payload if this cell owns one.
        match hdr.kind() {
            Some(CellKind::StringExternal) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                let ext = unsafe { &*(src as *const StringExternalCell) };
                if let Some(slot) = self.externals.get_mut(ext.ext_id as usize) {
                    slot.marked = true;
                }
            }
            Some(CellKind::ArrayBuffer) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                let ab = unsafe { &*(src as *const ArrayBufferCell) };
                if let Some(slot) = self.externals.get_mut(ab.ext_id as usize) {
                    slot.marked = true;
                }
            }
            Some(CellKind::BigInt) if (hdr.flags() & FLAG_EXTERNAL) != 0 => {
                let bi = unsafe { &*(src as *const BigIntCell) };
                let ext_id = bi.inline_i64 as u32;
                if let Some(slot) = self.externals.get_mut(ext_id as usize) {
                    slot.marked = true;
                }
            }
            _ => {}
        }

        let sz = unsafe { cell_byte_size(src) };
        let dst = self.alloc_old_raw(sz).ok_or(OutOfMemory)?;
        unsafe {
            core::ptr::copy_nonoverlapping(src, base.add(dst.raw() as usize), sz);
            let fwd = src as *mut CellHeader;
            (*fwd).meta |= FLAG_FORWARDED;
            (*fwd).extra = dst.raw();
        }
        Ok(dst)
    }

    /// Raw template region bytes `[0..template_ptr]` for `IBS0` snapshot serialization.
    ///
    /// @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — template region export
    pub fn template_snapshot(&self) -> &[u8] {
        unsafe { core::slice::from_raw_parts(self.cage.base_ptr(), self.template_ptr as usize) }
    }

    /// Starting offset of the specified old semi-space (`old_b_start` if `old_in_b`, else `old_a_start`).
    pub fn old_start_for(&self, old_in_b: bool) -> u32 {
        if old_in_b { self.old_b_start } else { self.old_a_start }
    }

    /// Active old semi-space snapshot `(old_start, old_in_b, bytes)` (call after `collect_major`).
    ///
    /// @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — compacted old-gen export
    pub fn old_space_snapshot(&self) -> (u32, bool, &[u8]) {
        let start = self.active_old_start();
        let len = (self.old_ptr - start) as usize;
        let bytes = unsafe { core::slice::from_raw_parts(self.cage.base_ptr().add(start as usize), len) };
        (start, self.old_in_b, bytes)
    }

    /// External payload table for `IBS0` snapshot serialization.
    pub fn externals_ref(&self) -> &[ExternalPayload] {
        &self.externals
    }

    /// Walk all live cells in template `[8..template_ptr)` and active old semi-space `[old_start..old_ptr)`.
    pub fn for_each_live_cell<F: FnMut(HeapPtr32, CellHeader, *const u8)>(&self, mut f: F) {
        let base = self.cage.base_ptr();
        for (start, end) in [(8u32, self.template_ptr), (self.active_old_start(), self.old_ptr)] {
            let mut off = start;
            while off < end {
                let p = unsafe { base.add(off as usize) };
                let hdr = unsafe { *(p as *const CellHeader) };
                let sz = unsafe { cell_byte_size(p) };
                f(HeapPtr32::new(off), hdr, p);
                off += align8(sz) as u32;
            }
        }
    }

    /// Restore compacted `IBS0` regions into this heap and rebind all raw `data_ptr` fields.
    ///
    /// @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — snapshot restore & pointer rebinding
    pub fn restore_snapshot_regions(
        &mut self,
        template: &[u8],
        old_in_b: bool,
        old_bytes: &[u8],
        externals: Vec<ExternalPayload>,
    ) -> Result<(), OutOfMemory> {
        let old_start = if old_in_b { self.old_b_start } else { self.old_a_start };
        self.restore_regions_inner(template, old_in_b, old_start, old_bytes, externals, None)
    }

    /// In-place zero-`mmap` reset from a `RealmTemplate`, relocating old-gen offsets if geometry differs.
    ///
    /// @ref LLP 0006.001#3-native-lockdown--fast-pooled-realmtemplate-reset-replacing-preludejs-shims--per-call-mmap — zero-mmap reset
    /// Restore compacted `RealmTemplate` regions in-place, reusing existing `self.externals`
    /// capacity and matching-length `Owned` buffers to eliminate per-reset `malloc`/`free`.
    ///
    /// @ref LLP 0007.013#21-realmtemplate-parallel-content-id-in-place-external-reuse--module-prefix-reuse-realm_templaters-gcrs — in-place template external buffer reuse
    pub fn restore_template_regions(
        &mut self,
        template: &[u8],
        saved_old_start: u32,
        old_bytes: &[u8],
        tmpl_externals: &[Option<std::sync::Arc<[u8]>>],
    ) -> Result<(), OutOfMemory> {
        if self.corrupt || template.len() > TEMPLATE_END as usize || old_bytes.len() > self.old_space_size as usize {
            return Err(OutOfMemory);
        }
        let ext_bytes: usize = tmpl_externals.iter().filter_map(|s| s.as_ref()).map(|b| b.len()).sum();
        if template.len() + old_bytes.len() + ext_bytes > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        self.externals.truncate(tmpl_externals.len());
        for (i, slot) in tmpl_externals.iter().enumerate() {
            match slot {
                Some(src) if i < self.externals.len() => {
                    let dst = &mut self.externals[i];
                    if let ExternalBacking::Owned(b) = &mut dst.data && b.len() == src.len() {
                        b.copy_from_slice(src);
                    } else {
                        dst.data = ExternalBacking::Owned(src.as_ref().to_vec().into_boxed_slice());
                    }
                    (dst.used_len, dst.marked, dst.live) = (src.len(), true, true);
                }
                Some(src) => self.externals.push(ExternalPayload {
                    data: ExternalBacking::Owned(src.as_ref().to_vec().into_boxed_slice()),
                    used_len: src.len(),
                    marked: true,
                    live: true,
                }),
                None if i < self.externals.len() => self.externals[i] = ExternalPayload::empty(),
                None => self.externals.push(ExternalPayload::empty()),
            }
        }
        let dst = self.old_a_start;
        let reloc = (saved_old_start != dst).then_some(saved_old_start);
        self.restore_regions_commit(template, false, dst, old_bytes, reloc, ext_bytes, 0, 0)
    }

    fn restore_regions_inner(
        &mut self,
        template: &[u8],
        old_in_b: bool,
        old_start: u32,
        old_bytes: &[u8],
        externals: Vec<ExternalPayload>,
        relocate_from: Option<u32>,
    ) -> Result<(), OutOfMemory> {
        if self.corrupt || template.len() > TEMPLATE_END as usize || old_bytes.len() > self.old_space_size as usize {
            return Err(OutOfMemory);
        }
        let (mut ext_bytes, mut shared_bytes) = (0usize, 0usize);
        #[cfg(feature = "shared-memory")]
        let mut shared_atomic = 0usize;
        #[cfg(not(feature = "shared-memory"))]
        let shared_atomic = 0usize;
        for e in externals.iter().filter(|e| e.live) {
            #[cfg(feature = "shared-memory")]
            if e.data.is_shared_atomic() { shared_atomic += e.data.byte_len(); continue; }
            if e.data.is_shared() { shared_bytes += e.data.byte_len(); } else { ext_bytes += e.data.byte_len(); }
        }
        if template.len() + old_bytes.len() + ext_bytes + shared_bytes + shared_atomic > self.max_heap_bytes {
            return Err(OutOfMemory);
        }
        self.externals = externals;
        self.restore_regions_commit(template, old_in_b, old_start, old_bytes, relocate_from, ext_bytes, shared_bytes, shared_atomic)
    }

    #[allow(clippy::too_many_arguments)]
    fn restore_regions_commit(
        &mut self,
        template: &[u8],
        old_in_b: bool,
        old_start: u32,
        old_bytes: &[u8],
        relocate_from: Option<u32>,
        ext_bytes: usize,
        shared_bytes: usize,
        shared_atomic: usize,
    ) -> Result<(), OutOfMemory> {
        assert!((template.len() & 7) == 0 && (old_bytes.len() & 7) == 0, "snapshot regions must be 8-byte aligned");
        unsafe {
            let base = self.cage.base_ptr();
            core::ptr::copy_nonoverlapping(template.as_ptr(), base, template.len());
            core::ptr::copy_nonoverlapping(old_bytes.as_ptr(), base.add(old_start as usize), old_bytes.len());
        }
        self.template_ptr = template.len() as u32;
        self.old_in_b = old_in_b;
        self.old_ptr = old_start + old_bytes.len() as u32;
        self.old_limit = old_start + self.old_space_size;
        self.nursery_ptr = self.nursery_start;
        self.remembered.clear();
        self.remembered_charged_bytes = 0;
        self.remembered_overflow = false;
        self.host_arena = None;
        self.ept.clear_arena();
        self.ept.clear_all_gc();
        self.aux_bytes = 0;
        self.external_free.clear();
        let mut live_ext = 0usize;
        for (i, e) in self.externals.iter().enumerate() {
            if e.live { live_ext += 1; } else { self.external_free.push(i as u32); }
        }
        self.external_gc_threshold = (live_ext * 2).max(4096);
        self.external_gc_bytes = (self.max_heap_bytes / 2).min(4 * 1024 * 1024);
        self.external_bytes = ext_bytes;
        self.shared_external_bytes = shared_bytes;
        #[cfg(feature = "shared-memory")]
        {
            self.shared_atomic_bytes = shared_atomic;
        }
        #[cfg(not(feature = "shared-memory"))]
        let _ = shared_atomic;
        if let Some(src_start) = relocate_from {
            let src_end = src_start + old_bytes.len() as u32;
            let base = self.cage.base_ptr();
            let mut reloc = RelocateVisitor { src_start, src_end, dst_start: old_start };
            for (start, end) in [(8u32, self.template_ptr), (old_start, self.old_ptr)] {
                let mut off = start;
                while off < end {
                    let p = unsafe { base.add(off as usize) };
                    let sz = unsafe { cell_byte_size(p) };
                    unsafe { scan_cell_pointers(base, HeapPtr32::new(off), &mut reloc) };
                    off += align8(sz) as u32;
                }
            }
        }
        if !self.externals.is_empty()
            && let Err(e) = self.rebind_external_ptrs()
        {
            self.poison();
            return Err(e);
        }
        self.oom_latched = false;
        Ok(())
    }
}

struct RelocateVisitor { src_start: u32, src_end: u32, dst_start: u32 }
impl SlotVisitor for RelocateVisitor {
    fn visit_ptr(&mut self, slot: &mut HeapPtr32) {
        let raw = slot.raw();
        if raw >= self.src_start && raw < self.src_end {
            *slot = HeapPtr32::new(raw - self.src_start + self.dst_start);
        }
    }
}
