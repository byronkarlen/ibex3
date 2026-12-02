//! Relocatable `IBS0` heap snapshot serialization and restoration.
//!
//! Because all in-cage pointers are 32-bit offsets (`HeapPtr32`), a compacted heap snapshot
//! restores into a fresh process at any `mmap` base address in < 1 ms, rebinding all
//! external `data_ptr` pointers and recompiling all `RegExpCell`s deterministically.
//! Any snapshot containing a reachable `HostCap` is rejected to uphold capability security.
//!
//! @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — IBS0 snapshot format

use crate::collections::SymbolTable;
use crate::shape::{Shape, ShapeTable};
use crate::string::heap_string_to_rust;
use crate::vm::{Intrinsics, Vm, VmConfig, VmError};
use ibex_heap::{
    CellHeader, CellKind, ExternalPayload, ObjectCell, RegExpCell, SmallValueArrayCell,
};
use ibex_value::{HeapPtr32, SmallValue, SymbolId};
use std::collections::{HashMap, HashSet};

pub const SNAPSHOT_MAGIC: &[u8; 4] = b"IBS0";
pub const SNAPSHOT_VERSION: u32 = 1;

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
            return Err(VmError::Verify("truncated IBS0 snapshot".into()));
        }
        let v = self.data[self.pos];
        self.pos += 1;
        Ok(v)
    }
    fn u16(&mut self) -> Result<u16, VmError> {
        if self.pos + 2 > self.data.len() {
            return Err(VmError::Verify("truncated IBS0 snapshot".into()));
        }
        let v = u16::from_le_bytes([self.data[self.pos], self.data[self.pos + 1]]);
        self.pos += 2;
        Ok(v)
    }
    fn u32(&mut self) -> Result<u32, VmError> {
        if self.pos + 4 > self.data.len() {
            return Err(VmError::Verify("truncated IBS0 snapshot".into()));
        }
        let v = u32::from_le_bytes([
            self.data[self.pos],
            self.data[self.pos + 1],
            self.data[self.pos + 2],
            self.data[self.pos + 3],
        ]);
        self.pos += 4;
        Ok(v)
    }
    fn bytes(&mut self) -> Result<&'a [u8], VmError> {
        let len = self.u32()? as usize;
        if self.pos + len > self.data.len() {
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

/// Reject snapshots if any live cell holds a `HostCap` (capability security invariant!).
fn check_no_host_caps(vm: &Vm) -> Result<(), VmError> {
    let mut found_cap = false;
    vm.heap.for_each_live_cell(|_ptr, hdr, p| {
        if found_cap {
            return;
        }
        match hdr.kind() {
            Some(CellKind::Object) => {
                let cap = hdr.aux() as usize;
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        p.add(core::mem::size_of::<ObjectCell>()) as *const SmallValue,
                        cap,
                    )
                };
                if slots
                    .iter()
                    .any(|s| s.unpack_inline().ok().and_then(|v| v.as_host_cap()).is_some())
                {
                    found_cap = true;
                }
            }
            Some(CellKind::SmallValueArray | CellKind::DictStorage) => {
                let len = unsafe { (*(p as *const SmallValueArrayCell)).len as usize };
                let slots = unsafe {
                    core::slice::from_raw_parts(
                        p.add(core::mem::size_of::<SmallValueArrayCell>()) as *const SmallValue,
                        len,
                    )
                };
                if slots
                    .iter()
                    .any(|s| s.unpack_inline().ok().and_then(|v| v.as_host_cap()).is_some())
                {
                    found_cap = true;
                }
            }
            Some(CellKind::NativeFn) => {
                let nf = unsafe { &*(p as *const ibex_heap::NativeFnCell) };
                if nf.header.extra == crate::builtins::BuiltinId::InvokeHostCap as u32 {
                    found_cap = true;
                }
            }
            _ => {}
        }
    });
    if found_cap {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot containing live HostCap handles".into(),
        ));
    }
    Ok(())
}

/// Compact the realm via major GC and serialize its entire relocatable `IBS0` snapshot.
pub fn save_snapshot(vm: &mut Vm) -> Result<Vec<u8>, VmError> {
    if !vm.roots.microtasks.is_empty() {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot with pending microtasks; drain first".into(),
        ));
    }
    vm.sync_heap_from_state();
    vm.heap
        .collect_major(&mut vm.roots)
        .map_err(|_| VmError::OutOfMemory)?;
    vm.shapes.bump_proto_epoch();
    vm.sync_state_from_heap();
    check_no_host_caps(vm)?;

    let mut w = Writer::new();
    w.0.extend_from_slice(SNAPSHOT_MAGIC);
    w.u32(SNAPSHOT_VERSION);
    w.u8(if vm.locked_down { 1 } else { 0 });

    // 1. Intrinsics table
    let intr = vm.roots.intrinsics.to_u32_vec();
    w.u32(intr.len() as u32);
    for p in intr {
        w.u32(p);
    }

    // 2. AtomTable (strings + cached cell pointers)
    w.u32(vm.roots.atoms.names.len() as u32);
    for (s, c) in vm.roots.atoms.names.iter().zip(vm.roots.atoms.cells.iter()) {
        w.str(s);
        w.u32(c.0);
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
    w.u32(vm.shapes.shapes.len() as u32);
    for sh in &vm.shapes.shapes {
        w.u32(sh.id);
        w.u32(sh.parent);
        w.u32(sh.key);
        w.u16(sh.slot);
        w.u16(sh.prop_count);
        w.u8(sh.attrs);
        w.u16(sh.flags);
        w.u32(sh.transitions.len() as u32);
        for &(a, at, child) in &sh.transitions {
            w.u32(a);
            w.u8(at);
            w.u32(child);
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

    Ok(w.0)
}

/// Restore a fresh `Vm` from a relocatable `IBS0` snapshot, rebinding all external
/// `data_ptr`s and recompiling every live `RegExpCell`.
pub fn restore_snapshot(bytes: &[u8], config: VmConfig) -> Result<Vm, VmError> {
    if bytes.len() < 8 || &bytes[0..4] != SNAPSHOT_MAGIC {
        return Err(VmError::Verify("invalid IBS0 magic".into()));
    }
    let mut r = Reader::new(&bytes[4..]);
    let ver = r.u32()?;
    if ver != SNAPSHOT_VERSION {
        return Err(VmError::Verify(format!("unsupported IBS0 version {ver}")));
    }
    let locked_down = r.u8()? != 0;

    // 1. Intrinsics
    let intr_len = r.u32()? as usize;
    let mut intr_vec = Vec::with_capacity(intr_len);
    for _ in 0..intr_len {
        intr_vec.push(r.u32()?);
    }
    let intrinsics = Intrinsics::from_u32_slice(&intr_vec)
        .ok_or_else(|| VmError::Verify("invalid IBS0 intrinsics table".into()))?;

    // 2. AtomTable
    let atom_len = r.u32()? as usize;
    let mut atoms = crate::string::AtomTable::default();
    for i in 0..atom_len {
        let s = r.str()?;
        let cell = HeapPtr32::new(r.u32()?);
        atoms.by_name.insert(s.clone(), i as u32);
        atoms.names.push(s);
        atoms.cells.push(cell);
    }

    // 3. SymbolTable
    let sym_len = r.u32()? as usize;
    let mut descriptions = Vec::with_capacity(sym_len);
    for _ in 0..sym_len {
        if r.u8()? != 0 {
            descriptions.push(Some(r.str()?));
        } else {
            descriptions.push(None);
        }
    }
    let gf_len = r.u32()? as usize;
    let mut global_for = HashMap::with_capacity(gf_len);
    let mut registered = HashSet::with_capacity(gf_len);
    for _ in 0..gf_len {
        let k = r.str()?;
        let id = SymbolId(r.u32()?);
        global_for.insert(k, id);
        registered.insert(id.0);
    }
    let symbols = SymbolTable {
        descriptions,
        global_for,
        registered,
    };

    // 4. ShapeTable
    let proto_epoch = r.u32()?;
    let sh_len = r.u32()? as usize;
    let mut shapes_vec = Vec::with_capacity(sh_len);
    for _ in 0..sh_len {
        let id = r.u32()?;
        let parent = r.u32()?;
        let key = r.u32()?;
        let slot = r.u16()?;
        let prop_count = r.u16()?;
        let attrs = r.u8()?;
        let flags = r.u16()?;
        let tlen = r.u32()? as usize;
        let mut transitions = Vec::with_capacity(tlen);
        for _ in 0..tlen {
            let a = r.u32()?;
            let at = r.u8()?;
            let ch = r.u32()?;
            transitions.push((a, at, ch));
        }
        shapes_vec.push(Shape {
            id,
            parent,
            key,
            slot,
            prop_count,
            attrs,
            flags,
            transitions,
            prop_map: None,
        });
    }
    let shapes = ShapeTable {
        shapes: shapes_vec,
        proto_epoch,
        frozen_empty_shape: 0,
    };

    // 5. Heap regions + externals
    let tpl = r.bytes()?;
    let saved_old_start = r.u32()?;
    let old_in_b = r.u8()? != 0;
    let old_bytes = r.bytes()?;
    let ext_len = r.u32()? as usize;
    let mut externals = Vec::with_capacity(ext_len);
    for _ in 0..ext_len {
        let live = r.u8()? != 0;
        let data = if live {
            r.bytes()?.to_vec().into_boxed_slice()
        } else {
            Box::new([])
        };
        externals.push(ExternalPayload {
            data,
            marked: live,
            live,
        });
    }

    // Construct fresh VM shell and inject restored regions + tables!
    let mut vm = Vm::new_empty(config)?;
    if vm.heap.old_start_for(old_in_b) != saved_old_start {
        return Err(VmError::Verify(format!(
            "IBS0 snapshot heap geometry mismatch: expected old_start={saved_old_start}, got {}",
            vm.heap.old_start_for(old_in_b)
        )));
    }
    vm.locked_down = locked_down;
    vm.roots.intrinsics = intrinsics;
    vm.roots.atoms = atoms;
    vm.wk = crate::vm::WellKnownAtoms::intern_all(&mut vm.roots.atoms);
    vm.symbols = symbols;
    vm.shapes = shapes;
    vm.heap
        .restore_snapshot_regions(tpl, old_in_b, old_bytes, externals)
        .map_err(|_| VmError::OutOfMemory)?;

    // Recompile all live RegExpCells into the fresh VM's RegExpCache!
    let mut regex_cells: Vec<(HeapPtr32, String, u32)> = Vec::new();
    vm.heap.for_each_live_cell(|ptr, hdr, p| {
        if hdr.kind() == Some(CellKind::RegExp) {
            let c = unsafe { &*(p as *const RegExpCell) };
            let src = unsafe { heap_string_to_rust(vm.heap.cage_base(), c.source) };
            regex_cells.push((ptr, src, c.flags));
        }
    });
    for (ptr, src, flags) in regex_cells {
        let (compiled_id, _) = vm
            .regexps
            .compile_or_get(&src, flags)
            .map_err(VmError::Verify)?;
        unsafe {
            let c = vm.heap.ptr_to_raw(ptr) as *mut RegExpCell;
            (*c).header = CellHeader::new(CellKind::RegExp, 0, 0, compiled_id);
        }
    }

    vm.sync_state_from_heap();
    Ok(vm)
}
