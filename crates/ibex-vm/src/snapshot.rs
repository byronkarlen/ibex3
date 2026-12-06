//! Relocatable `IBS0` heap snapshot serialization and restoration.
//!
//! Because all in-cage pointers are 32-bit offsets (`HeapPtr32`), a compacted heap snapshot
//! restores into a fresh process at any `mmap` base address in < 1 ms, rebinding all
//! external `data_ptr` pointers and recompiling all `RegExpCell`s deterministically.
//! Any snapshot containing a reachable `HostCap` is rejected to uphold capability security.
//!
//! @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — IBS0 snapshot format

use crate::aot_rt::fnv1a64;
use crate::builtins::BuiltinId;
use crate::cap_table::{CapCallback, CapSlot, CapTable};
use crate::collections::SymbolTable;
use crate::shape::{PropDesc, SHAPE_FLAG_DICT, Shape, ShapeTable};
use crate::string::{AtomTable, heap_string_to_rust};
use crate::vm::{BoundCallback, Intrinsics, IterKind, Vm, VmConfig, VmError};
use ibex_bc::verify_module_header;
use ibex_heap::{
    ArrayBufferCell, ArrayCell, BigIntCell, BoxedDoubleCell, CellHeader, CellKind, ClosureCell,
    CollectionCell, DoubleArrayCell, ExternalPayload, FLAG_EXTERNAL, FLAG_FORWARDED,
    FLAG_HOST_ARENA, FLAG_TWO_BYTE, NativeFnCell, ObjectCell, PromiseCell, ProxyCell, RegExpCell,
    SmallValueArrayCell, StringExternalCell, StringInlineCell, StringSliceCell, TEMPLATE_END,
    TypedArrayCell, UpvalCell, WeakRefCell, align8,
};
use ibex_value::{
    ETAG_BOOL, ETAG_EMPTY, ETAG_HOST_CAP, ETAG_MASK, ETAG_NULL, ETAG_SYMBOL, ETAG_UNDEFINED,
    FIRST_TAG_BITS, HeapPtr32, PTAG_BIGINT, PTAG_CELL, PTAG_MASK, PTAG_OBJECT, PTAG_STRING,
    STAG_BIGINT, STAG_BOXED_DOUBLE, STAG_CELL, STAG_IMMEDIATE, STAG_OBJECT, STAG_SMI, STAG_STRING,
    STAG_SYM_OR_CAP, SmallValue, SymbolId, Value,
};
use std::collections::{HashMap, HashSet};

pub const SNAPSHOT_MAGIC: &[u8; 4] = b"IBS0";
/// @ref LLP 0014.003#22-rebindable-prelude-capslots-in-ibs0-v10-cratesibex-vmsrcsnapshot_capsrs — IBS0 v10 prelude caps
pub const SNAPSHOT_VERSION: u32 = 10;
const HEADER_LEN: usize = 16; // 4-byte magic + 4-byte version + 8-byte checksum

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
            CellKind::BoxedDouble
            | CellKind::DoubleArray
            | CellKind::Array
            | CellKind::StringInline
            | CellKind::StringExternal
            | CellKind::StringSlice
            | CellKind::ArrayBuffer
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
    if !vm.roots.microtasks.is_empty() {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot with pending microtasks; drain first".into(),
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
    for (i, (s, c)) in vm.roots.atoms.names.iter().zip(vm.roots.atoms.cells.iter()).enumerate() {
        let (tag, sid) = AtomTable::encode_kind(vm.roots.atoms.kind(i as u32));
        w.str(s); w.u32(c.raw()); w.u8(tag); w.u32(sid);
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
        for &(a, at, child) in &sh.transitions {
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
            w.bytes(&e.data);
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

    let checksum = fnv1a64(&w.0[HEADER_LEN..]);
    w.0[8..16].copy_from_slice(&checksum.to_le_bytes());
    Ok(w.0)
}

#[derive(Copy, Clone)]
struct ValidCell {
    kind: CellKind,
    aux: u16,
    extra: u32,
    in_old: bool,
    slice_off: usize,
}

#[inline]
fn rd_u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

#[inline]
fn rd_i64_le(buf: &[u8], off: usize) -> i64 {
    i64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

#[inline]
fn is_object_family(kind: CellKind) -> bool {
    matches!(
        kind,
        CellKind::Object
            | CellKind::Array
            | CellKind::Closure
            | CellKind::NativeFn
            | CellKind::ArrayBuffer
            | CellKind::TypedArray
            | CellKind::Promise
            | CellKind::Map
            | CellKind::Set
            | CellKind::WeakMap
            | CellKind::WeakSet
            | CellKind::RegExp
            | CellKind::Proxy
            | CellKind::WeakRef
    )
}

#[inline]
fn is_string_kind(kind: CellKind) -> bool {
    matches!(
        kind,
        CellKind::StringInline | CellKind::StringExternal | CellKind::StringSlice
    )
}

fn typed_array_elem_size(kind: u16) -> Result<u32, VmError> {
    match kind {
        0..=2 => Ok(1),
        3 | 4 => Ok(2),
        5..=7 => Ok(4),
        8..=10 => Ok(8),
        _ => Err(VmError::Verify(format!(
            "invalid IBS0 TypedArrayKind {kind}"
        ))),
    }
}

fn validate_ptr_kind(
    cells: &HashMap<u32, ValidCell>,
    ptr: HeapPtr32,
    allow_null: bool,
    pred: impl FnOnce(CellKind) -> bool,
    ctx: &'static str,
) -> Result<(), VmError> {
    if ptr.is_null() {
        return if allow_null {
            Ok(())
        } else {
            Err(VmError::Verify(format!("null IBS0 pointer in {ctx}")))
        };
    }
    if !ptr.is_aligned() {
        return Err(VmError::Verify(format!("unaligned IBS0 pointer in {ctx}")));
    }
    let Some(info) = cells.get(&ptr.raw()) else {
        return Err(VmError::Verify(format!("dangling IBS0 pointer in {ctx}")));
    };
    if !pred(info.kind) {
        return Err(VmError::Verify(format!("wrong IBS0 cell kind in {ctx}")));
    }
    Ok(())
}

fn validate_small_value(cells: &HashMap<u32, ValidCell>, sv: SmallValue) -> Result<(), VmError> {
    if sv_is_host_cap(sv) {
        return Err(verr("IBS0 snapshot contains forbidden HostCap SmallValue"));
    }
    let ptr = HeapPtr32::new(sv.0 & !7);
    match sv.tag() {
        STAG_SMI | STAG_SYM_OR_CAP => Ok(()),
        STAG_IMMEDIATE if (sv.0 >> 3) <= 4 => Ok(()),
        STAG_IMMEDIATE => Err(verr("invalid IBS0 immediate SmallValue")),
        STAG_OBJECT => validate_ptr_kind(cells, ptr, false, is_object_family, "SV::Object"),
        STAG_STRING => validate_ptr_kind(cells, ptr, false, is_string_kind, "SV::String"),
        STAG_BIGINT => {
            validate_ptr_kind(cells, ptr, false, |k| k == CellKind::BigInt, "SV::BigInt")
        }
        STAG_BOXED_DOUBLE => validate_ptr_kind(
            cells,
            ptr,
            false,
            |k| k == CellKind::BoxedDouble,
            "SV::BoxedDouble",
        ),
        STAG_CELL => validate_ptr_kind(
            cells,
            ptr,
            false,
            |k| matches!(k, CellKind::UpvalCell | CellKind::SmallValueArray),
            "SV::Cell",
        ),
        _ => Err(verr("invalid IBS0 SmallValue tag")),
    }
}

fn validate_value(cells: &HashMap<u32, ValidCell>, v: Value) -> Result<(), VmError> {
    let raw = v.raw();
    if raw < FIRST_TAG_BITS {
        return Ok(());
    }
    if (raw & ETAG_MASK) == ETAG_HOST_CAP {
        return Err(VmError::Verify(
            "IBS0 snapshot contains forbidden HostCap Value".into(),
        ));
    }
    if raw == ETAG_EMPTY
        || raw == ETAG_UNDEFINED
        || raw == ETAG_NULL
        || raw == ETAG_BOOL
        || raw == (ETAG_BOOL | 1)
    {
        return Ok(());
    }
    if (raw & ETAG_MASK) == ETAG_SYMBOL {
        if (raw & 0x0000_7fff_0000_0000) != 0 {
            return Err(VmError::Verify("malformed IBS0 Symbol Value".into()));
        }
        return Ok(());
    }
    if (raw & 0x0000_ffff_0000_0000) != 0 {
        return Err(VmError::Verify("malformed IBS0 pointer Value".into()));
    }
    let off = raw as u32;
    if (off & 7) != 0 {
        return Err(VmError::Verify("unaligned IBS0 pointer Value".into()));
    }
    let ptr = HeapPtr32::new(off);
    match raw & PTAG_MASK {
        PTAG_OBJECT => validate_ptr_kind(cells, ptr, false, is_object_family, "Value::Object"),
        PTAG_STRING => validate_ptr_kind(cells, ptr, false, is_string_kind, "Value::String"),
        PTAG_BIGINT => validate_ptr_kind(
            cells,
            ptr,
            false,
            |k| k == CellKind::BigInt,
            "Value::BigInt",
        ),
        PTAG_CELL => validate_ptr_kind(
            cells,
            ptr,
            false,
            |k| matches!(k, CellKind::UpvalCell | CellKind::SmallValueArray),
            "Value::Cell",
        ),
        _ => Err(VmError::Verify("unknown IBS0 Value tag".into())),
    }
}

#[allow(clippy::too_many_arguments)]
fn validate_snapshot_image(
    tpl: &[u8],
    saved_old_start: u32,
    old_bytes: &[u8],
    externals: &[ExternalPayload],
    intrinsics: &Intrinsics,
    host_slots: HeapPtr32,
    atoms: &AtomTable,
    shapes: &ShapeTable,
    regexp_ptrs: &[HeapPtr32],
    saved_modules: &[(&[u8], Vec<HeapPtr32>)],
    active_module: u32,
    promise_settled: &[bool],
    combinator_remaining: &[u32],
    bound_callbacks: &[BoundCallback],
    web_slots: &[Value; 4],
    abort_signal_atom: u32,
    prelude_caps: &[CapSlot],
) -> Result<(), VmError> {
    if tpl.len() < 8 || tpl.len() > TEMPLATE_END as usize || (tpl.len() & 7) != 0 {
        return Err(VmError::Verify("invalid IBS0 template region size".into()));
    }
    if (saved_old_start & 7) != 0
        || saved_old_start < TEMPLATE_END
        || (old_bytes.len() & 7) != 0
        || saved_old_start
            .checked_add(old_bytes.len() as u32)
            .is_none()
    {
        return Err(VmError::Verify("invalid IBS0 old-space geometry".into()));
    }
    if shapes.shapes.is_empty() {
        return Err(VmError::Verify("empty IBS0 ShapeTable".into()));
    }
    if shapes.frozen_empty_shape != 0 && (shapes.frozen_empty_shape as usize) >= shapes.shapes.len()
    {
        return Err(VmError::Verify(
            "IBS0 frozen_empty_shape out of bounds".into(),
        ));
    }
    for (idx, sh) in shapes.shapes.iter().enumerate() {
        if sh.id != idx as u32 {
            return Err(VmError::Verify("IBS0 Shape id mismatch".into()));
        }
        if (sh.parent as usize) >= shapes.shapes.len() {
            return Err(VmError::Verify("IBS0 Shape parent out of bounds".into()));
        }
        for &(_, _, child) in &sh.transitions {
            if (child as usize) >= shapes.shapes.len() {
                return Err(VmError::Verify(
                    "IBS0 Shape transition out of bounds".into(),
                ));
            }
        }
    }

    if !saved_modules.is_empty() && (active_module as usize) >= saved_modules.len() {
        return Err(verr("IBS0 snapshot active_module out of bounds"));
    }
    let mut mod_views = Vec::with_capacity(saved_modules.len());
    for (mod_bytes, mod_strings) in saved_modules {
        let view = verify_module_header(mod_bytes).map_err(|e| VmError::Verify(e.to_string()))?;
        if mod_strings.len() != view.header.num_strings as usize {
            return Err(verr("IBS0 snapshot mod_strings length mismatch"));
        }
        mod_views.push(view);
    }

    // Pass A: walk every cell in tpl[8..] and old_bytes[0..] on bounded slices before heap install.
    let mut cells: HashMap<u32, ValidCell> = HashMap::new();
    let mut regexp_count = 0usize;
    let regions: [(&[u8], usize, u32, bool); 2] = [
        (tpl, 8usize, 0u32, false),
        (old_bytes, 0usize, saved_old_start, true),
    ];

    for (buf, start_off, base_addr, in_old) in regions {
        let mut off = start_off;
        while off < buf.len() {
            if off.checked_add(8).is_none_or(|e| e > buf.len()) {
                return Err(VmError::Verify("truncated IBS0 cell header".into()));
            }
            let meta = rd_u32_le(buf, off);
            let extra = rd_u32_le(buf, off + 4);
            let hdr = CellHeader { meta, extra };
            let kind = hdr
                .kind()
                .ok_or_else(|| VmError::Verify("unknown IBS0 CellKind".into()))?;
            let flags = hdr.flags();
            if (flags & (FLAG_FORWARDED | FLAG_HOST_ARENA)) != 0 {
                return Err(VmError::Verify("illegal IBS0 cell flags".into()));
            }
            let aux = hdr.aux();
            let raw_sz: usize = match kind {
                CellKind::BoxedDouble => core::mem::size_of::<BoxedDoubleCell>(),
                CellKind::Object => core::mem::size_of::<ObjectCell>() + (aux as usize) * 4,
                CellKind::SmallValueArray | CellKind::DictStorage => {
                    if off + 16 > buf.len() {
                        return Err(VmError::Verify(
                            "truncated IBS0 SmallValueArray header".into(),
                        ));
                    }
                    let len = rd_u32_le(buf, off + 8);
                    if len > extra {
                        return Err(VmError::Verify("IBS0 SmallValueArray len > cap".into()));
                    }
                    (extra as usize)
                        .checked_mul(4)
                        .and_then(|n| n.checked_add(core::mem::size_of::<SmallValueArrayCell>()))
                        .ok_or_else(|| {
                            VmError::Verify("IBS0 SmallValueArray size overflow".into())
                        })?
                }
                CellKind::DoubleArray => {
                    if off + 16 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 DoubleArray header".into()));
                    }
                    let len = rd_u32_le(buf, off + 8);
                    if len > extra {
                        return Err(VmError::Verify("IBS0 DoubleArray len > cap".into()));
                    }
                    (extra as usize)
                        .checked_mul(8)
                        .and_then(|n| n.checked_add(core::mem::size_of::<DoubleArrayCell>()))
                        .ok_or_else(|| VmError::Verify("IBS0 DoubleArray size overflow".into()))?
                }
                CellKind::Array => {
                    if aux > 3 {
                        return Err(VmError::Verify("invalid IBS0 ElementsKind".into()));
                    }
                    core::mem::size_of::<ArrayCell>()
                }
                CellKind::StringInline => {
                    if off + 16 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 StringInline header".into()));
                    }
                    let byte_len = rd_u32_le(buf, off + 12);
                    if (flags & FLAG_TWO_BYTE) != 0 {
                        if (byte_len & 1) != 0 || byte_len / 2 != extra {
                            return Err(VmError::Verify(
                                "inconsistent IBS0 UTF-16 StringInline len".into(),
                            ));
                        }
                    } else if byte_len != extra {
                        return Err(VmError::Verify(
                            "inconsistent IBS0 ASCII StringInline len".into(),
                        ));
                    }
                    (byte_len as usize)
                        .checked_add(core::mem::size_of::<StringInlineCell>())
                        .ok_or_else(|| VmError::Verify("IBS0 StringInline size overflow".into()))?
                }
                CellKind::StringExternal => {
                    if off + 32 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 StringExternal".into()));
                    }
                    if (flags & FLAG_EXTERNAL) == 0 {
                        return Err(VmError::Verify(
                            "IBS0 StringExternal missing FLAG_EXTERNAL".into(),
                        ));
                    }
                    let ext_id = rd_u32_le(buf, off + 12) as usize;
                    let byte_len = rd_u32_le(buf, off + 24);
                    let ext = externals.get(ext_id).filter(|e| e.live).ok_or_else(|| {
                        VmError::Verify("IBS0 StringExternal invalid ext_id".into())
                    })?;
                    if (byte_len as usize) > ext.data.len() {
                        return Err(VmError::Verify(
                            "IBS0 StringExternal byte_len exceeds external payload".into(),
                        ));
                    }
                    if (flags & FLAG_TWO_BYTE) != 0 {
                        if (byte_len & 1) != 0 || byte_len / 2 != extra {
                            return Err(VmError::Verify(
                                "inconsistent IBS0 UTF-16 StringExternal len".into(),
                            ));
                        }
                    } else if byte_len != extra {
                        return Err(VmError::Verify(
                            "inconsistent IBS0 ASCII StringExternal len".into(),
                        ));
                    }
                    core::mem::size_of::<StringExternalCell>()
                }
                CellKind::StringSlice => {
                    if off + 24 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 StringSlice".into()));
                    }
                    let bl = rd_u32_le(buf, off + 16);
                    if if (flags & FLAG_TWO_BYTE) != 0 {
                        (bl & 1) != 0 || bl / 2 != extra
                    } else {
                        bl != extra
                    } {
                        return Err(VmError::Verify("inconsistent IBS0 StringSlice len".into()));
                    }
                    core::mem::size_of::<StringSliceCell>()
                }
                CellKind::Closure => core::mem::size_of::<ClosureCell>() + (aux as usize) * 4,
                CellKind::UpvalCell => core::mem::size_of::<UpvalCell>(),
                CellKind::NativeFn => {
                    if off + 24 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 NativeFn".into()));
                    }
                    if extra == BuiltinId::InvokeHostCap as u32 {
                        let bound_cap = rd_u32_le(buf, off + 12);
                        let allowed = aux != 0
                            && prelude_caps.iter().any(|cap| {
                                bound_cap == cap.slot && aux == CapTable::gen_tag(cap.generation)
                            });
                        if !allowed {
                            return Err(VmError::Verify(
                                "IBS0 snapshot contains HostCap NativeFn".into(),
                            ));
                        }
                    }
                    if extra == BuiltinId::BoundCallback as u32 {
                        let cb_id = rd_u32_le(buf, off + 12) as usize;
                        if cb_id >= bound_callbacks.len() {
                            return Err(VmError::Verify(
                                "IBS0 NativeFn BoundCallback id out of bounds".into(),
                            ));
                        }
                    }
                    core::mem::size_of::<NativeFnCell>()
                }
                CellKind::ArrayBuffer => {
                    if off + 24 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 ArrayBuffer".into()));
                    }
                    if (flags & FLAG_EXTERNAL) == 0 {
                        if extra != 0 || rd_i64_le(buf, off + 16) != 0 {
                            return Err(VmError::Verify(
                                "IBS0 ArrayBuffer missing FLAG_EXTERNAL".into(),
                            ));
                        }
                    } else {
                        let ext_id = rd_u32_le(buf, off + 8) as usize;
                        let ext = externals.get(ext_id).filter(|e| e.live).ok_or_else(|| {
                            VmError::Verify("IBS0 ArrayBuffer invalid ext_id".into())
                        })?;
                        if (extra as usize) > ext.data.len() {
                            return Err(VmError::Verify(
                                "IBS0 ArrayBuffer byte_len exceeds external payload".into(),
                            ));
                        }
                    }
                    core::mem::size_of::<ArrayBufferCell>()
                }
                CellKind::TypedArray => {
                    let _ = typed_array_elem_size(aux)?;
                    core::mem::size_of::<TypedArrayCell>()
                }
                CellKind::BigInt => {
                    if off + 24 > buf.len() {
                        return Err(VmError::Verify("truncated IBS0 BigInt".into()));
                    }
                    match aux {
                        0 => {
                            if (flags & FLAG_EXTERNAL) != 0 {
                                return Err(VmError::Verify(
                                    "IBS0 inline BigInt has FLAG_EXTERNAL".into(),
                                ));
                            }
                        }
                        1 => {
                            if (flags & FLAG_EXTERNAL) == 0 {
                                return Err(VmError::Verify(
                                    "IBS0 external BigInt missing FLAG_EXTERNAL".into(),
                                ));
                            }
                            let raw_id = rd_i64_le(buf, off + 8);
                            if raw_id < 0 || raw_id > u32::MAX as i64 {
                                return Err(VmError::Verify(
                                    "IBS0 BigInt ext_id out of range".into(),
                                ));
                            }
                            let ext = externals
                                .get(raw_id as usize)
                                .filter(|e| e.live)
                                .ok_or_else(|| {
                                    VmError::Verify("IBS0 BigInt invalid ext_id".into())
                                })?;
                            let limbs = (extra & 0x7fff_ffff) as usize;
                            let need = limbs.checked_mul(4).ok_or_else(|| {
                                VmError::Verify("IBS0 BigInt limb overflow".into())
                            })?;
                            if need > ext.data.len() {
                                return Err(VmError::Verify(
                                    "IBS0 BigInt limbs exceed external payload".into(),
                                ));
                            }
                        }
                        _ => return Err(VmError::Verify("invalid IBS0 BigInt aux".into())),
                    }
                    core::mem::size_of::<BigIntCell>()
                }
                CellKind::Promise => {
                    if aux > 2 {
                        return Err(VmError::Verify("invalid IBS0 Promise state".into()));
                    }
                    core::mem::size_of::<PromiseCell>()
                }
                CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet => {
                    core::mem::size_of::<CollectionCell>()
                }
                CellKind::RegExp => {
                    regexp_count += 1;
                    core::mem::size_of::<RegExpCell>()
                }
                CellKind::Proxy => core::mem::size_of::<ProxyCell>(),
                CellKind::WeakRef => core::mem::size_of::<WeakRefCell>(),
            };
            let sz = align8(raw_sz);
            if off.checked_add(sz).is_none_or(|e| e > buf.len()) {
                return Err(VmError::Verify(
                    "IBS0 cell extends past region boundary".into(),
                ));
            }
            let cage_off = base_addr + off as u32;
            cells.insert(
                cage_off,
                ValidCell {
                    kind,
                    aux,
                    extra,
                    in_old,
                    slice_off: off,
                },
            );
            off += sz;
        }
    }

    // Pass B: validate every in-cell pointer, SmallValue, shape ID, and TypedArray view range!
    let rd_ptr = |buf: &[u8], off: usize| -> Result<HeapPtr32, VmError> {
        let v = rd_u32_le(buf, off);
        if (v & 7) != 0 {
            return Err(VmError::Verify("unaligned IBS0 in-cell HeapPtr32".into()));
        }
        Ok(HeapPtr32::new(v))
    };

    for cell in cells.values() {
        let buf = if cell.in_old { old_bytes } else { tpl };
        let off = cell.slice_off;
        match cell.kind {
            CellKind::BoxedDouble
            | CellKind::DoubleArray
            | CellKind::StringInline
            | CellKind::StringExternal
            | CellKind::BigInt => {}
            CellKind::StringSlice => {
                let (bo, bl, parent) = (
                    rd_u32_le(buf, off + 12),
                    rd_u32_le(buf, off + 16),
                    rd_ptr(buf, off + 20)?,
                );
                validate_ptr_kind(
                    &cells,
                    parent,
                    false,
                    |k| matches!(k, CellKind::StringInline | CellKind::StringExternal),
                    "StringSlice.parent",
                )?;
                let pcell = &cells[&parent.raw()];
                let pbuf = if pcell.in_old { old_bytes } else { tpl };
                let (pf, cf) = (
                    rd_u32_le(pbuf, pcell.slice_off) & FLAG_TWO_BYTE,
                    rd_u32_le(buf, off) & FLAG_TWO_BYTE,
                );
                let pb = if pf != 0 {
                    pcell.extra.saturating_mul(2)
                } else {
                    pcell.extra
                };
                if pf != cf || bo.checked_add(bl).is_none_or(|e| e > pb) {
                    return Err(verr("IBS0 StringSlice out of parent bounds"));
                }
            }
            CellKind::Object => {
                if (cell.extra as usize) >= shapes.shapes.len() {
                    return Err(verr("IBS0 Object shape_id out of bounds"));
                }
                let overflow = rd_ptr(buf, off + 8)?;
                let proto = rd_ptr(buf, off + 12)?;
                validate_ptr_kind(
                    &cells,
                    overflow,
                    true,
                    |k| matches!(k, CellKind::SmallValueArray | CellKind::DictStorage),
                    "Object.overflow",
                )?;
                validate_ptr_kind(&cells, proto, true, is_object_family, "Object.proto")?;
                for i in 0..(cell.aux as usize) {
                    validate_small_value(&cells, SmallValue(rd_u32_le(buf, off + 16 + i * 4)))?;
                }
            }
            CellKind::SmallValueArray | CellKind::DictStorage => {
                let len = rd_u32_le(buf, off + 8) as usize;
                for i in 0..len {
                    validate_small_value(&cells, SmallValue(rd_u32_le(buf, off + 16 + i * 4)))?;
                }
            }
            CellKind::Array => {
                let (proto, storage, props) = (
                    rd_ptr(buf, off + 8)?,
                    rd_ptr(buf, off + 12)?,
                    rd_ptr(buf, off + 16)?,
                );
                let shape_id = rd_u32_le(buf, off + 20);
                validate_ptr_kind(&cells, proto, true, is_object_family, "Array.proto")?;
                let ok_st = |k: CellKind| {
                    if cell.aux == 0 {
                        k == CellKind::DoubleArray
                    } else {
                        matches!(k, CellKind::SmallValueArray | CellKind::DictStorage)
                    }
                };
                validate_ptr_kind(&cells, storage, true, ok_st, "Array.storage")?;
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "Array.props",
                )?;
                if shape_id != 0 && (shape_id as usize) >= shapes.shapes.len() {
                    return Err(verr("IBS0 Array shape_id out of bounds"));
                }
            }
            CellKind::Closure => {
                let proto = rd_ptr(buf, off + 8)?;
                let inst_shape = rd_u32_le(buf, off + 12);
                let props = rd_ptr(buf, off + 16)?;
                let mod_id = rd_u32_le(buf, off + 20) as usize;
                validate_ptr_kind(&cells, proto, true, is_object_family, "Closure.proto")?;
                validate_ptr_kind(
                    &cells,
                    props,
                    true,
                    |k| k == CellKind::Object,
                    "Closure.props",
                )?;
                if inst_shape != 0 && (inst_shape as usize) >= shapes.shapes.len() {
                    return Err(verr("IBS0 Closure instance_shape out of bounds"));
                }
                if !mod_views.is_empty() {
                    let view = mod_views
                        .get(mod_id)
                        .ok_or_else(|| verr("IBS0 Closure module_id out of bounds"))?;
                    let meta = view
                        .function_meta(cell.extra)
                        .ok_or_else(|| verr("IBS0 Closure fn_id out of bounds"))?;
                    if cell.aux < meta.num_upvalues {
                        return Err(verr("IBS0 Closure has fewer upvalues than fn metadata"));
                    }
                }
                for i in 0..(cell.aux as usize) {
                    validate_small_value(&cells, SmallValue(rd_u32_le(buf, off + 24 + i * 4)))?;
                }
            }
            CellKind::UpvalCell => {
                validate_small_value(&cells, SmallValue(rd_u32_le(buf, off + 8)))?;
            }
            CellKind::NativeFn => {
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 8)?,
                    true,
                    is_object_family,
                    "NativeFn.proto",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 16)?,
                    true,
                    |k| k == CellKind::Object,
                    "NativeFn.props",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 20)?,
                    true,
                    is_string_kind,
                    "NativeFn.name_str",
                )?;
            }
            CellKind::ArrayBuffer => {
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 12)?,
                    true,
                    is_object_family,
                    "ArrayBuffer.proto",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 24)?,
                    true,
                    |k| k == CellKind::Object,
                    "ArrayBuffer.props",
                )?;
            }
            CellKind::TypedArray => {
                let (elem_sz, elem_len) = (typed_array_elem_size(cell.aux)?, cell.extra);
                let (buffer, byte_offset, byte_len) = (
                    rd_ptr(buf, off + 8)?,
                    rd_u32_le(buf, off + 12),
                    rd_u32_le(buf, off + 16),
                );
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 20)?,
                    true,
                    is_object_family,
                    "TypedArray.proto",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 32)?,
                    true,
                    |k| k == CellKind::Object,
                    "TypedArray.props",
                )?;
                let expected_bl = elem_len
                    .checked_mul(elem_sz)
                    .ok_or_else(|| verr("IBS0 TypedArray byte_len overflow"))?;
                if byte_len != expected_bl || !byte_offset.is_multiple_of(elem_sz) {
                    return Err(verr("IBS0 TypedArray view alignment/length invalid"));
                }
                if buffer.is_null() {
                    if elem_len != 0 || byte_offset != 0 || byte_len != 0 {
                        return Err(verr("IBS0 non-empty TypedArray with null buffer"));
                    }
                } else {
                    validate_ptr_kind(
                        &cells,
                        buffer,
                        false,
                        |k| k == CellKind::ArrayBuffer,
                        "TypedArray.buffer",
                    )?;
                    let ab = cells[&buffer.raw()];
                    if byte_offset
                        .checked_add(byte_len)
                        .is_none_or(|e| e > ab.extra)
                    {
                        return Err(verr("IBS0 TypedArray view exceeds ArrayBuffer bounds"));
                    }
                }
            }
            CellKind::Promise => {
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 8)?,
                    true,
                    is_object_family,
                    "Promise.proto",
                )?;
                validate_small_value(&cells, SmallValue(rd_u32_le(buf, off + 12)))?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 16)?,
                    true,
                    |k| k == CellKind::SmallValueArray,
                    "Promise.reactions",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 20)?,
                    true,
                    |k| k == CellKind::Object,
                    "Promise.props",
                )?;
            }
            CellKind::Map | CellKind::Set | CellKind::WeakMap | CellKind::WeakSet => {
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 8)?,
                    true,
                    is_object_family,
                    "Collection.proto",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 12)?,
                    true,
                    |k| k == CellKind::SmallValueArray,
                    "Collection.entries",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 16)?,
                    true,
                    |k| k == CellKind::Object,
                    "Collection.props",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 24)?,
                    true,
                    |k| k == CellKind::SmallValueArray,
                    "Collection.hash_table",
                )?;
            }
            CellKind::RegExp => {
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 8)?,
                    true,
                    is_object_family,
                    "RegExp.proto",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 12)?,
                    false,
                    is_string_kind,
                    "RegExp.source",
                )?;
                validate_small_value(&cells, SmallValue(rd_u32_le(buf, off + 20)))?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 24)?,
                    true,
                    |k| k == CellKind::Object,
                    "RegExp.props",
                )?;
            }
            CellKind::Proxy => {
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 8)?,
                    true,
                    is_object_family,
                    "Proxy.target",
                )?;
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 12)?,
                    true,
                    is_object_family,
                    "Proxy.handler",
                )?;
            }
            CellKind::WeakRef => {
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 8)?,
                    true,
                    is_object_family,
                    "WeakRef.proto",
                )?;
                let tv = SmallValue(rd_u32_le(buf, off + 12));
                if tv != SmallValue::UNDEFINED
                    && !(tv.tag() == STAG_SYM_OR_CAP && !sv_is_host_cap(tv))
                {
                    if tv.tag() != STAG_OBJECT {
                        return Err(verr("invalid IBS0 WeakRef.target kind"));
                    }
                    validate_ptr_kind(
                        &cells,
                        HeapPtr32::new(tv.0 & !7),
                        false,
                        is_object_family,
                        "WeakRef.target",
                    )?;
                }
                validate_ptr_kind(
                    &cells,
                    rd_ptr(buf, off + 16)?,
                    true,
                    |k| k == CellKind::Object,
                    "WeakRef.props",
                )?;
            }
        }
    }

    // Pass C: validate all root offsets (intrinsics, host_slots, atoms, regexps, mod_strings, bound_callbacks).
    validate_snapshot_roots(
        &cells,
        tpl,
        old_bytes,
        intrinsics,
        host_slots,
        atoms,
        regexp_ptrs,
        regexp_count,
        saved_modules,
        bound_callbacks,
        promise_settled,
        combinator_remaining,
        web_slots,
        abort_signal_atom,
    )
}

include!("snapshot_restore.rs");
