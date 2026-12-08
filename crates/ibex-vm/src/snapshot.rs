//! Relocatable `IBS0` heap snapshot serialization and restoration.
//!
//! Because all in-cage pointers are 32-bit offsets (`HeapPtr32`), a compacted heap snapshot
//! restores into a fresh process at any `mmap` base address in < 1 ms, rebinding all
//! external `data_ptr` pointers and recompiling all `RegExpCell`s deterministically.
//! Any snapshot containing a reachable `HostCap` is rejected to uphold capability security.
//!
//! @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — IBS0 snapshot format

use crate::builtins::BuiltinId;
use crate::cap_table::{CapCallback, CapSlot, CapTable};
use crate::collections::SymbolTable;
use crate::shape::{PropDesc, SHAPE_FLAG_DICT, Shape, ShapeTable};
use crate::string::{AtomTable, heap_string_to_rust};
use crate::vm::{BoundCallback, Intrinsics, IterKind, Vm, VmConfig, VmError};
use ibex_bc::verify_module_header;
use ibex_heap::{
    ArrayBufferCell, ArrayCell, BigIntCell, BoxedDoubleCell, CellHeader, CellKind, ClosureCell,
    CollectionCell, DoubleArrayCell, ExternalPayload, FLAG_AB_RESIZABLE, FLAG_AB_SHARED,
    FLAG_EXTERNAL, FLAG_FORWARDED, FLAG_FROZEN, FLAG_HOST_ARENA, FLAG_IMMUTABLE_PROTO,
    FLAG_PROMISE_UNHANDLED, FLAG_REMEMBERED, FLAG_TWO_BYTE, FLAG_WEAK_ENTRIES, NativeFnCell,
    ObjectCell, PromiseCell, ProxyCell, RegExpCell, SmallValueArrayCell, StringExternalCell,
    StringInlineCell, StringSliceCell, TEMPLATE_END, TypedArrayCell, UpvalCell, WeakRefCell,
    align8,
};
use ibex_value::{
    ETAG_BOOL, ETAG_EMPTY, ETAG_HOST_CAP, ETAG_MASK, ETAG_NULL, ETAG_SYMBOL, ETAG_UNDEFINED,
    FIRST_TAG_BITS, HeapPtr32, PTAG_BIGINT, PTAG_CELL, PTAG_MASK, PTAG_OBJECT, PTAG_STRING,
    STAG_BIGINT, STAG_BOXED_DOUBLE, STAG_CELL, STAG_IMMEDIATE, STAG_OBJECT, STAG_SMI, STAG_STRING,
    STAG_SYM_OR_CAP, SmallValue, SymbolId, Value,
};
use std::collections::{HashMap, HashSet};

pub const SNAPSHOT_MAGIC: &[u8; 4] = b"IBS0";
/// @ref LLP 0007.011#22-4-way-word-parallel-ibs0-checksum-snapshotrs-snapshot_restorers — IBS0 4-way parallel checksum
pub const SNAPSHOT_VERSION: u32 = 12;
const HEADER_LEN: usize = 16; // 4-byte magic + 4-byte version + 8-byte checksum

/// Fast deterministic 64-bit 4-way word-parallel integrity checksum for IBS0 v11 snapshots.
/// Processes 32 bytes/iter across 4 independent `u64` lanes using explicit little-endian loads
/// so output is bit-identical across architectures and endianness with zero external dependencies.
///
/// @ref LLP 0007.011#22-4-way-word-parallel-ibs0-checksum-snapshotrs-snapshot_restorers — 4-way parallel IBS0 v11 checksum
pub fn snapshot_checksum(bytes: &[u8]) -> u64 {
    const P1: u64 = 0x9e37_79b1_85eb_ca87;
    const P2: u64 = 0xc2b2_ae3d_27d4_eb4f;
    const P3: u64 = 0x1656_67b1_9e37_79f9;
    const P4: u64 = 0x85eb_ca77_c2b2_ae63;
    const P5: u64 = 0x27d4_eb2f_1656_67c5;

    let mut v0 = P1.wrapping_add(P2);
    let mut v1 = P2;
    let mut v2 = 0u64;
    let mut v3 = P1.wrapping_neg();

    let (chunks, mut rem) = bytes.as_chunks::<32>();
    for c in chunks {
        let w0 = u64::from_le_bytes(c[0..8].try_into().unwrap());
        let w1 = u64::from_le_bytes(c[8..16].try_into().unwrap());
        let w2 = u64::from_le_bytes(c[16..24].try_into().unwrap());
        let w3 = u64::from_le_bytes(c[24..32].try_into().unwrap());
        v0 = v0
            .wrapping_add(w0.wrapping_mul(P2))
            .rotate_left(31)
            .wrapping_mul(P1);
        v1 = v1
            .wrapping_add(w1.wrapping_mul(P2))
            .rotate_left(31)
            .wrapping_mul(P1);
        v2 = v2
            .wrapping_add(w2.wrapping_mul(P2))
            .rotate_left(31)
            .wrapping_mul(P1);
        v3 = v3
            .wrapping_add(w3.wrapping_mul(P2))
            .rotate_left(31)
            .wrapping_mul(P1);
    }

    let mut h = if bytes.len() >= 32 {
        let mut acc = v0
            .rotate_left(1)
            .wrapping_add(v1.rotate_left(7))
            .wrapping_add(v2.rotate_left(12))
            .wrapping_add(v3.rotate_left(18));
        for v in [v0, v1, v2, v3] {
            let k = v.wrapping_mul(P2).rotate_left(31).wrapping_mul(P1);
            acc = (acc ^ k).wrapping_mul(P1).wrapping_add(P4);
        }
        acc
    } else {
        P5
    };
    h = h.wrapping_add(bytes.len() as u64);

    while rem.len() >= 8 {
        let w = u64::from_le_bytes(rem[0..8].try_into().unwrap());
        let k = w.wrapping_mul(P2).rotate_left(31).wrapping_mul(P1);
        h = (h ^ k).rotate_left(27).wrapping_mul(P1).wrapping_add(P4);
        rem = &rem[8..];
    }
    if rem.len() >= 4 {
        let w = u32::from_le_bytes(rem[0..4].try_into().unwrap()) as u64;
        h = (h ^ w.wrapping_mul(P1))
            .rotate_left(23)
            .wrapping_mul(P2)
            .wrapping_add(P3);
        rem = &rem[4..];
    }
    for &b in rem {
        h = (h ^ (b as u64).wrapping_mul(P5))
            .rotate_left(11)
            .wrapping_mul(P1);
    }
    h ^= h >> 33;
    h = h.wrapping_mul(P2);
    h ^= h >> 29;
    h = h.wrapping_mul(P3);
    h ^= h >> 32;
    h
}

struct Writer(Vec<u8>);
impl Writer {
    fn new() -> Self {
        Self(Vec::with_capacity(64 * 1024))
    }
    fn u8(&mut self, v: u8) {
        self.0.push(v);
    }
    fn u16(&mut self, v: u16) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len() as u32);
        self.0.extend_from_slice(b);
    }
    fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }
}

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
}
impl<'a> Reader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }
    fn u8(&mut self) -> Result<u8, VmError> {
        if self.pos >= self.data.len() {
            return Err(verr("truncated IBS0 snapshot"));
        }
        let v = self.data[self.pos];
        self.pos += 1;
        Ok(v)
    }
    fn bool_u8(&mut self) -> Result<bool, VmError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            b => Err(VmError::Verify(format!("invalid IBS0 bool byte {b}"))),
        }
    }
    fn u16(&mut self) -> Result<u16, VmError> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().unwrap()))
    }
    fn u32(&mut self) -> Result<u32, VmError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    fn u64(&mut self) -> Result<u64, VmError> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    fn take(&mut self, n: usize) -> Result<&'a [u8], VmError> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| verr("truncated IBS0 snapshot"))?;
        if end > self.data.len() {
            return Err(verr("truncated IBS0 snapshot"));
        }
        let s = &self.data[self.pos..end];
        self.pos = end;
        Ok(s)
    }
    fn ptr(&mut self) -> Result<HeapPtr32, VmError> {
        let off = self.u32()?;
        HeapPtr32::try_new(off)
            .ok_or_else(|| VmError::Verify(format!("unaligned IBS0 heap pointer 0x{off:x}")))
    }
    fn bytes(&mut self) -> Result<&'a [u8], VmError> {
        let len = self.u32()? as usize;
        if self
            .pos
            .checked_add(len)
            .is_none_or(|e| e > self.data.len())
        {
            return Err(VmError::Verify("truncated IBS0 snapshot slice".into()));
        }
        let s = &self.data[self.pos..self.pos + len];
        self.pos += len;
        Ok(s)
    }
    fn str(&mut self) -> Result<String, VmError> {
        let b = self.bytes()?;
        String::from_utf8(b.to_vec()).map_err(|_| VmError::Verify("invalid UTF-8 in IBS0".into()))
    }
}

#[inline]
fn verr(msg: &str) -> VmError {
    VmError::Verify(msg.into())
}

#[inline]
fn sv_is_host_cap(s: SmallValue) -> bool {
    s.tag() == STAG_SYM_OR_CAP && (s.0 & 8) != 0
}

#[inline]
fn val_is_host_cap(v: Value) -> bool {
    v.as_host_cap().is_some()
}

fn iter_kind_to_u8(k: IterKind) -> u8 {
    match k {
        IterKind::ArrayValues => 0,
        IterKind::ArrayKeys => 1,
        IterKind::ArrayEntries => 2,
        IterKind::StringChars => 3,
        IterKind::MapKeys => 4,
        IterKind::MapValues => 5,
        IterKind::MapEntries => 6,
        IterKind::SetValues => 7,
        IterKind::SetEntries => 8,
    }
}

fn iter_kind_from_u8(b: u8) -> Result<IterKind, VmError> {
    match b {
        0 => Ok(IterKind::ArrayValues),
        1 => Ok(IterKind::ArrayKeys),
        2 => Ok(IterKind::ArrayEntries),
        3 => Ok(IterKind::StringChars),
        4 => Ok(IterKind::MapKeys),
        5 => Ok(IterKind::MapValues),
        6 => Ok(IterKind::MapEntries),
        7 => Ok(IterKind::SetValues),
        8 => Ok(IterKind::SetEntries),
        _ => Err(VmError::Verify(format!("invalid IBS0 IterKind {b}"))),
    }
}

/// Exhaustive layout walk over every persisted value-bearing slot of a live cell.
/// Rejects snapshots if any cell holds a `HostCap` (including objects, arrays/collections,
/// closures, upvalue cells, promises, regexps, and host-cap native functions), and collects
/// live `RegExpCell` offsets in the same pass.
fn scan_live_cells_for_snapshot(
    vm: &Vm,
    allowed_prelude_caps: &[CapSlot],
) -> Result<Vec<HeapPtr32>, VmError> {
    if !allowed_prelude_caps.is_empty() {
        let mut seen_slots = HashSet::with_capacity(allowed_prelude_caps.len());
        for &cap in allowed_prelude_caps {
            if cap.generation == 0 || !seen_slots.insert(cap.slot) {
                return Err(VmError::Verify(
                    "invalid or duplicate prelude CapSlot in IBS0 snapshot".into(),
                ));
            }
            if !vm.roots.cap_table.is_valid(cap) {
                return Err(VmError::Verify(
                    "declared prelude CapSlot is not live in VM CapTable".into(),
                ));
            }
        }
    }
    if vm.roots.cap_table.live_count() != allowed_prelude_caps.len() {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot containing undeclared live HostCap handles".into(),
        ));
    }
    let mut err: Option<VmError> = None;
    let mut regexp_ptrs = Vec::new();
    vm.heap.for_each_live_cell(|ptr, hdr, p| {
        if err.is_some() {
            return;
        }
        let Some(kind) = hdr.kind() else {
            err = Some(VmError::Verify("invalid CellKind in live heap".into()));
            return;
        };
        let mut check_sv = |s: SmallValue| {
            if sv_is_host_cap(s) {
                err = Some(VmError::Verify(
                    "cannot save IBS0 snapshot containing live HostCap handles".into(),
                ));
            }
        };
        match kind {
            CellKind::Object => {
                let cap = hdr.aux() as usize;
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        p.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue,
                        cap,
                    )
                };
                for &s in slots {
                    check_sv(s);
                }
            }
            CellKind::SmallValueArray | CellKind::DictStorage => {
                let cap = hdr.extra as usize;
                let len = unsafe { (*(p as *const SmallValueArrayCell)).len as usize }.min(cap);
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        p.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                        len,
                    )
                };
                for &s in slots {
                    check_sv(s);
                }
            }
            CellKind::Closure => {
                let nuv = hdr.aux() as usize;
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        p.add(core::mem::size_of::<ClosureCell>()) as *const SmallValue,
                        nuv,
                    )
                };
                for &s in slots {
                    check_sv(s);
                }
            }
            CellKind::UpvalCell => {
                let uv = unsafe { &*(p as *const UpvalCell) };
                check_sv(uv.value);
            }
            CellKind::Promise => {
                let pr = unsafe { &*(p as *const PromiseCell) };
                check_sv(pr.result);
            }
            CellKind::RegExp => {
                let re = unsafe { &*(p as *const RegExpCell) };
                check_sv(re.last_index);
                regexp_ptrs.push(ptr);
            }
            CellKind::NativeFn => {
                let nf = unsafe { &*(p as *const NativeFnCell) };
                if nf.header.extra == BuiltinId::InvokeHostCap as u32 {
                    let allowed = nf.header.aux() != 0
                        && allowed_prelude_caps.iter().any(|cap| {
                            nf.bound_cap == cap.slot
                                && nf.header.aux() == CapTable::gen_tag(cap.generation)
                        });
                    if !allowed {
                        err = Some(VmError::Verify(
                            "cannot save IBS0 snapshot containing live HostCap handles".into(),
                        ));
                    }
                }
            }
            CellKind::ArrayBuffer => {
                if (hdr.flags() & FLAG_AB_SHARED) != 0 {
                    err = Some(VmError::Verify(
                        "cannot save IBS0 snapshot containing live SharedArrayBuffer".into(),
                    ));
                }
            }
            CellKind::BoxedDouble
            | CellKind::DoubleArray
            | CellKind::Array
            | CellKind::StringInline
            | CellKind::StringExternal
            | CellKind::StringSlice
            | CellKind::TypedArray
            | CellKind::BigInt
            | CellKind::Map
            | CellKind::Set
            | CellKind::WeakMap
            | CellKind::WeakSet
            | CellKind::Proxy => {}
            CellKind::WeakRef => {
                let wr = unsafe { &*(p as *const WeakRefCell) };
                check_sv(wr.target);
            }
        }
    });
    if let Some(e) = err {
        return Err(e);
    }
    // Also reject any HostCap held inside persisted bound callbacks!
    for cb in &vm.roots.bound_callbacks {
        let has_cap = match cb {
            BoundCallback::PromiseResolve { .. }
            | BoundCallback::PromiseReject { .. }
            | BoundCallback::PromiseCombStep { .. }
            | BoundCallback::ProxyRevoke { .. } => false,
            BoundCallback::PromiseFinally { on_finally, .. } => val_is_host_cap(*on_finally),
            BoundCallback::BoundFn {
                target,
                this_arg,
                preset_args,
            } => {
                val_is_host_cap(*target)
                    || val_is_host_cap(*this_arg)
                    || preset_args.iter().copied().any(val_is_host_cap)
            }
            BoundCallback::IteratorNext { target, .. } => val_is_host_cap(*target),
        };
        if has_cap {
            return Err(VmError::Verify(
                "cannot save IBS0 snapshot containing live HostCap handles".into(),
            ));
        }
    }
    // Also reject any HostCap held inside web_slots or template_cache!
    if vm.roots.web_slots.iter().copied().any(val_is_host_cap) {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot containing live HostCap handles in web_slots".into(),
        ));
    }
    if vm
        .roots
        .template_cache
        .values()
        .copied()
        .any(val_is_host_cap)
    {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot containing live HostCap handles in template_cache".into(),
        ));
    }
    Ok(regexp_ptrs)
}

/// Compact the realm via major GC and serialize its entire relocatable `IBS0` snapshot.
/// Rejects any realm holding live `HostCap` handles; use [`save_snapshot_with_prelude_caps`]
/// to persist a realm with declared rebindable prelude `CapSlot`s.
pub fn save_snapshot(vm: &mut Vm) -> Result<Vec<u8>, VmError> {
    save_snapshot_with_prelude_caps(vm, &[])
}

/// Compact the realm via major GC and serialize a relocatable `IBS0` v10 snapshot permitting
/// strictly the declared rebindable prelude [`CapSlot`]s (which must be rebound on restore via
/// [`restore_snapshot_with_caps`]).
///
/// @ref LLP 0014.003#22-rebindable-prelude-capslots-in-ibs0-v10-cratesibex-vmsrcsnapshot_capsrs — save_snapshot_with_prelude_caps
pub fn save_snapshot_with_prelude_caps(
    vm: &mut Vm,
    prelude_caps: &[CapSlot],
) -> Result<Vec<u8>, VmError> {
    if vm.roots.atoms.oom {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot after AtomTable OOM".into(),
        ));
    }
    if vm.has_pending_microtasks() {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot with pending microtasks; drain first".into(),
        ));
    }
    #[cfg(feature = "shared-memory")]
    if vm.heap.shared_atomic_bytes() > 0 || vm.shared_mem.is_some() {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot containing live SharedArrayBuffer or shared-memory host state"
                .into(),
        ));
    }
    if vm.roots.live_host_roots > 0 || !vm.abort_hooks.is_empty() {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot with live HostRoot or AbortSignal hook handles".into(),
        ));
    }
    if vm.roots.active_frames > 0
        || !vm.state.paused_regs.is_null()
        || !vm.state.paused_ics.is_null()
        || vm.state.aot_depth > 0
    {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot with active or fuel-paused call stack; finish turn first"
                .into(),
        ));
    }
    vm.sync_heap_from_state();
    vm.heap
        .collect_major(&mut vm.roots)
        .map_err(|_| VmError::OutOfMemory)?;
    vm.reclaim_dead_dict_shapes_after_major();
    vm.shapes.bump_proto_epoch();
    vm.sync_state_from_heap();
    let regexp_ptrs = scan_live_cells_for_snapshot(vm, prelude_caps)?;

    let mut w = Writer::new();
    w.0.extend_from_slice(SNAPSHOT_MAGIC);
    w.u32(SNAPSHOT_VERSION);
    w.u64(0); // placeholder for 64-bit payload checksum

    w.u8(if vm.locked_down { 1 } else { 0 });
    w.u64(vm.rng_state);

    // 1. Intrinsics table + host_slots (v9)
    let intr = vm.roots.intrinsics.to_u32_vec();
    w.u32(intr.len() as u32);
    for p in intr {
        w.u32(p);
    }
    w.u32(vm.roots.host_slots.raw());

    // 2. AtomTable (strings + cached cell pointers + namespace kinds)
    w.u32(vm.roots.atoms.names.len() as u32);
    for (i, (s, c)) in vm
        .roots
        .atoms
        .names
        .iter()
        .zip(vm.roots.atoms.cells.iter())
        .enumerate()
    {
        if let Some(u16s) = vm.roots.atoms.get_utf16(i as u32) {
            w.str(s);
            w.u32(c.raw());
            w.u8(4);
            w.u32(u16s.len() as u32);
            for &u in u16s {
                w.u16(u);
            }
        } else {
            let (tag, sid) = AtomTable::encode_kind(vm.roots.atoms.kind(i as u32));
            w.str(s);
            w.u32(c.raw());
            w.u8(tag);
            w.u32(sid);
        }
    }

    // 3. SymbolTable
    w.u32(vm.symbols.descriptions.len() as u32);
    for d in &vm.symbols.descriptions {
        match d {
            Some(s) => {
                w.u8(1);
                w.str(s);
            }
            None => w.u8(0),
        }
    }
    w.u32(vm.symbols.global_for.len() as u32);
    for (k, id) in &vm.symbols.global_for {
        w.str(k);
        w.u32(id.0);
    }

    // 4. ShapeTable
    w.u32(vm.shapes.proto_epoch);
    w.u32(vm.shapes.frozen_empty_shape);
    w.u32(vm.shapes.shapes.len() as u32);
    for sh in &vm.shapes.shapes {
        w.u32(sh.id);
        w.u32(sh.parent);
        w.u32(sh.key);
        w.u32(sh.slot);
        w.u32(sh.prop_count);
        w.u8(sh.attrs);
        w.u16(sh.flags);
        w.u32(sh.transitions.len() as u32);
        for &(a, at, child) in sh.transitions.as_slice() {
            w.u32(a);
            w.u8(at);
            w.u32(child);
        }
        if (sh.flags & SHAPE_FLAG_DICT) != 0 {
            if let Some(ref map) = sh.prop_map {
                w.u32(map.len() as u32);
                for (&k, &desc) in map.iter() {
                    w.u32(k);
                    w.u32(desc.slot);
                    w.u8(desc.attrs);
                }
            } else {
                w.u32(0);
            }
        }
    }

    // 5. Template + compacted old semi-space + externals
    w.bytes(vm.heap.template_snapshot());
    let (old_start, old_in_b, old_bytes) = vm.heap.old_space_snapshot();
    w.u32(old_start);
    w.u8(if old_in_b { 1 } else { 0 });
    w.bytes(old_bytes);

    let exts = vm.heap.externals_ref();
    w.u32(exts.len() as u32);
    for e in exts {
        w.u8(if e.live { 1 } else { 0 });
        if e.live {
            let Some(slice) = e.data.as_slice() else {
                return Err(VmError::Verify(
                    "cannot save IBS0 snapshot containing live SharedArrayBuffer".into(),
                ));
            };
            w.bytes(slice);
        }
    }

    // 6. Live RegExpCell offsets (O(#regexps) recompile on restore without full-heap scan)
    w.u32(regexp_ptrs.len() as u32);
    for ptr in regexp_ptrs {
        w.u32(ptr.raw());
    }

    // 7. Loaded `.ibc` modules + already-materialized per-module string caches
    w.u32(vm.modules.len() as u32);
    w.u32(vm.active_module);
    for (idx, m) in vm.modules.iter().enumerate() {
        w.bytes(&m.bytes);
        let ms = &vm.roots.mod_strings[idx];
        w.u32(ms.len() as u32);
        for &ptr in ms {
            w.u32(ptr.raw());
        }
    }

    // 8. Bound callbacks + promise resolver/combinator tables
    w.u32(vm.roots.promise_settled.len() as u32);
    for &s in &vm.roots.promise_settled {
        w.u8(if s { 1 } else { 0 });
    }
    w.u32(vm.roots.combinator_remaining.len() as u32);
    for &c in &vm.roots.combinator_remaining {
        w.u32(c);
    }
    w.u32(vm.roots.bound_callbacks.len() as u32);
    for cb in &vm.roots.bound_callbacks {
        match cb {
            BoundCallback::PromiseResolve {
                promise,
                settled_id,
            } => {
                w.u8(0);
                w.u32(promise.raw());
                w.u32(*settled_id);
            }
            BoundCallback::PromiseReject {
                promise,
                settled_id,
            } => {
                w.u8(1);
                w.u32(promise.raw());
                w.u32(*settled_id);
            }
            BoundCallback::PromiseFinally {
                on_finally,
                is_reject,
            } => {
                w.u8(2);
                w.u64(on_finally.raw());
                w.u8(if *is_reject { 1 } else { 0 });
            }
            BoundCallback::PromiseCombStep {
                kind,
                is_reject,
                index,
                out_promise,
                results_arr,
                counter_id,
                settled_id,
            } => {
                w.u8(3);
                w.u8(*kind);
                w.u8(if *is_reject { 1 } else { 0 });
                w.u32(*index);
                w.u32(out_promise.raw());
                w.u32(results_arr.raw());
                w.u32(*counter_id);
                w.u32(*settled_id);
            }
            BoundCallback::BoundFn {
                target,
                this_arg,
                preset_args,
            } => {
                w.u8(4);
                w.u64(target.raw());
                w.u64(this_arg.raw());
                w.u32(preset_args.len() as u32);
                for &a in preset_args {
                    w.u64(a.raw());
                }
            }
            BoundCallback::ProxyRevoke { proxy } => {
                w.u8(5);
                w.u32(proxy.raw());
            }
            BoundCallback::IteratorNext {
                kind,
                target,
                index,
                clear_epoch,
                exhausted,
            } => {
                w.u8(6);
                w.u8(iter_kind_to_u8(*kind));
                w.u64(target.raw());
                w.u32(*index);
                w.u32(*clear_epoch);
                w.u8(u8::from(*exhausted));
            }
        }
    }

    // 9. Web Core internal realm slots + portable named ExternalNative table (v7)
    let ext_natives = crate::host::collect_snapshot_ext_natives(vm)?;
    for &ws in &vm.roots.web_slots {
        w.u64(ws.raw());
    }
    w.u32(vm.roots.abort_signal_atom);
    w.u32(ext_natives.len() as u32);
    for (old_id, name) in &ext_natives {
        w.u16(*old_id);
        w.str(name);
    }

    // 10. Declared rebindable prelude CapSlots (v10)
    w.u32(prelude_caps.len() as u32);
    for cap in prelude_caps {
        w.u32(cap.slot);
        w.u32(cap.generation);
    }

    // 11. Realm-side ES2024 tagged-template object cache (v12; sorted for determinism)
    let mut tpl_entries: Vec<(u32, &str, Value)> = vm
        .roots
        .template_cache
        .iter()
        .map(|((mid, site), &val)| (*mid, site.as_str(), val))
        .collect();
    tpl_entries.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(b.1)));
    w.u32(tpl_entries.len() as u32);
    for (mid, site, val) in tpl_entries {
        w.u32(mid);
        w.str(site);
        w.u64(val.raw());
    }

    let checksum = snapshot_checksum(&w.0[HEADER_LEN..]);
    w.0[8..16].copy_from_slice(&checksum.to_le_bytes());
    Ok(w.0)
}

include!("snapshot_validate.rs");
include!("snapshot_restore.rs");
