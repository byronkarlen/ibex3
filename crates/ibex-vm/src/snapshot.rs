//! Relocatable `IBS0` heap snapshot serialization and restoration.
//!
//! Because all in-cage pointers are 32-bit offsets (`HeapPtr32`), a compacted heap snapshot
//! restores into a fresh process at any `mmap` base address in < 1 ms, rebinding all
//! external `data_ptr` pointers and recompiling all `RegExpCell`s deterministically.
//! Any snapshot containing a reachable `HostCap` is rejected to uphold capability security.
//!
//! @ref LLP 0003#5-relocatable-offset32-snapshots-cratesibex-vmsrcsnapshotrs — IBS0 snapshot format

use crate::collections::SymbolTable;
use crate::shape::{PropDesc, SHAPE_FLAG_DICT, Shape, ShapeTable};
use crate::string::{AtomTable, heap_string_to_rust};
use crate::vm::{Intrinsics, Vm, VmConfig, VmError};
use ibex_heap::{
    CellHeader, CellKind, ExternalPayload, ObjectCell, RegExpCell, SmallValueArrayCell,
};
use ibex_value::{HeapPtr32, SmallValue, SymbolId, Value};
use std::collections::{HashMap, HashSet};

pub const SNAPSHOT_MAGIC: &[u8; 4] = b"IBS0";
pub const SNAPSHOT_VERSION: u32 = 2;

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

/// Reject snapshots if any live cell holds a `HostCap` (capability security invariant!),
/// and collect live `RegExpCell` offsets in the same single pass.
fn scan_live_cells_for_snapshot(vm: &Vm) -> Result<Vec<HeapPtr32>, VmError> {
    let mut found_cap = false;
    let mut regexp_ptrs = Vec::new();
    vm.heap.for_each_live_cell(|ptr, hdr, p| {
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
            Some(CellKind::RegExp) => {
                regexp_ptrs.push(ptr);
            }
            _ => {}
        }
    });
    if found_cap {
        return Err(VmError::Verify(
            "cannot save IBS0 snapshot containing live HostCap handles".into(),
        ));
    }
    Ok(regexp_ptrs)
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
    let regexp_ptrs = scan_live_cells_for_snapshot(vm)?;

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
    w.u32(vm.shapes.frozen_empty_shape);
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
        if (sh.flags & SHAPE_FLAG_DICT) != 0 {
            if let Some(ref map) = sh.prop_map {
                w.u32(map.len() as u32);
                for (&k, &desc) in map.iter() {
                    w.u32(k);
                    w.u16(desc.slot);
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
        w.u32(ptr.0);
    }

    // 7. Loaded `.ibc` launch module + already-materialized module string cache
    if let Some(ref m) = vm.module {
        w.u8(1);
        w.bytes(&m.bytes);
        w.u32(vm.roots.mod_strings.len() as u32);
        for &ptr in &vm.roots.mod_strings {
            w.u32(ptr.0);
        }
    } else {
        w.u8(0);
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
    let mut atoms = AtomTable {
        names: Vec::with_capacity(atom_len),
        by_name: HashMap::with_capacity(atom_len),
        cells: Vec::with_capacity(atom_len),
    };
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
    let frozen_empty_shape = r.u32()?;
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
        let prop_map = if (flags & SHAPE_FLAG_DICT) != 0 {
            let mlen = r.u32()? as usize;
            let mut map = HashMap::with_capacity(mlen);
            for _ in 0..mlen {
                let k = r.u32()?;
                let pslot = r.u16()?;
                let pattrs = r.u8()?;
                map.insert(k, PropDesc { slot: pslot, attrs: pattrs });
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
        });
    }
    let shapes = ShapeTable {
        shapes: shapes_vec,
        proto_epoch,
        frozen_empty_shape,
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

    // 6. Live RegExpCell offsets
    let re_len = r.u32()? as usize;
    let mut regexp_ptrs = Vec::with_capacity(re_len);
    for _ in 0..re_len {
        regexp_ptrs.push(HeapPtr32::new(r.u32()?));
    }

    // 7. Optional embedded `.ibc` launch module + materialized string cache
    let has_module = r.u8()? != 0;
    let saved_module = if has_module {
        let mod_bytes = r.bytes()?;
        let ms_len = r.u32()? as usize;
        let mut mod_strings = Vec::with_capacity(ms_len);
        for _ in 0..ms_len {
            mod_strings.push(HeapPtr32::new(r.u32()?));
        }
        Some((mod_bytes, mod_strings))
    } else {
        None
    };

    // Construct fresh VM shell and inject restored regions + tables!
    let want_lockdown = config.lockdown;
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

    // Recompile only the recorded live RegExpCells into the fresh VM's RegExpCache!
    let tpl_end = vm.heap.template_ptr;
    let old_end = saved_old_start + old_bytes.len() as u32;
    let re_min_sz = core::mem::size_of::<RegExpCell>() as u32;
    for ptr in regexp_ptrs {
        let in_tpl = ptr.0 >= 8 && ptr.0.saturating_add(re_min_sz) <= tpl_end;
        let in_old = ptr.0 >= saved_old_start && ptr.0.saturating_add(re_min_sz) <= old_end;
        if (ptr.0 & 7) != 0 || (!in_tpl && !in_old) {
            return Err(VmError::Verify("IBS0 regexp offset out of live heap bounds".into()));
        }
        let (src, flags) = unsafe {
            let p = vm.heap.ptr_to_raw(ptr);
            let hdr = *(p as *const CellHeader);
            if hdr.kind() != Some(CellKind::RegExp) {
                return Err(VmError::Verify("IBS0 regexp offset does not point to RegExpCell".into()));
            }
            let c = &*(p as *const RegExpCell);
            (heap_string_to_rust(vm.heap.cage_base(), c.source), c.flags)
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

    if let Some((mod_bytes, mod_strings)) = saved_module {
        vm.load_module(mod_bytes.to_vec())?;
        if mod_strings.len() != vm.roots.mod_strings.len() {
            return Err(VmError::Verify(
                "IBS0 snapshot mod_strings length mismatch".into(),
            ));
        }
        vm.roots.mod_strings = mod_strings;
    }

    if want_lockdown && !vm.locked_down {
        vm.lockdown_intrinsics();
    }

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
                return Err(VmError::Thrown(self.format_value(exc)));
            }
        };
        let saved = self.push_root(res);
        self.drain_microtasks()?;
        let final_res = self.root_at(saved);
        self.pop_roots(saved);
        Ok(final_res)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{object, regexp_js};
    use ibex_bc::{Emitter, FuncBuild, ModuleBuilder, Opcode};
    use ibex_heap::{DEFAULT_MAX_HEAP_BYTES, TypedArrayKind};

    #[test]
    fn from_snapshot_preserves_lockdown_module_closures_shapes_regexps_and_externals() {
        // Build a small `.ibc` module whose top-level defines `globalThis.entry = () => 40 + 2`.
        let mut mb = ModuleBuilder::new();
        let s_entry = mb.intern_string("entry");
        let s_main = mb.intern_string("main");

        let mut ef = Emitter::new();
        ef.emit_u8_i8(Opcode::LoadI8, 0, 40);
        ef.emit_u8_i8(Opcode::LoadI8, 1, 2);
        ef.emit_u8_u8_u8(Opcode::AddN, 2, 0, 1);
        ef.emit_u8(Opcode::Ret, 2);
        let entry_id = mb.add_function(FuncBuild {
            name_str: s_entry,
            num_regs: 4,
            num_params: 0,
            num_ics: 0,
            num_upvalues: 0,
            flags: 0,
            code: ef.finish(),
            handlers: vec![],
        });

        let mut em = Emitter::new();
        em.emit_u8_u16_u8(Opcode::NewClosure, 0, entry_id, 0);
        em.emit_u8_u16_u8(Opcode::PutGlobalById, 0, s_entry as u16, 0);
        em.emit_u8(Opcode::Ret, 0);
        let main_id = mb.add_function(FuncBuild {
            name_str: s_main,
            num_regs: 2,
            num_params: 0,
            num_ics: 1,
            num_upvalues: 0,
            flags: 0,
            code: em.finish(),
            handlers: vec![],
        });
        mb.set_entry(main_id as u32);
        let ibc = mb.finish();

        let mut vm = Vm::new(VmConfig::default()).unwrap();
        vm.run_module(ibc).unwrap();

        // Populate custom shaped object, RegExp, large external string (>16 KiB), and TypedArray.
        let obj_proto = vm.roots.intrinsics.object_proto;
        let cfg_obj = object::alloc_object_with_proto(&mut vm, obj_proto, 4).unwrap();
        let r_cfg = vm.push_root(Value::from_object(cfg_obj));
        let k_ver = vm.roots.atoms.intern("schemaVersion");
        object::put_own_prop_unchecked(&mut vm, cfg_obj, k_ver, Value::from_f64(7.0)).unwrap();
        let cfg_live = vm.root_at(r_cfg);
        vm.set_global("cfg", cfg_live).unwrap();
        vm.pop_roots(r_cfg);

        let re = regexp_js::alloc_regexp(&mut vm, r"^cfg_(\d+)$", "i").unwrap();
        vm.set_global("pat", re).unwrap();

        let big_str = "x".repeat(24 * 1024);
        let big_ptr = vm.alloc_str(&big_str).unwrap();
        vm.set_global("bigStr", Value::from_string(big_ptr)).unwrap();

        let ta = object::alloc_typed_array(&mut vm, TypedArrayKind::Uint8, 8).unwrap();
        object::typed_array_set(&vm, ta, 5, Value::from_f64(123.0));
        vm.set_global("buf", Value::from_object(ta)).unwrap();

        // Force globalThis into dictionary mode (>64 properties) to verify SHAPE_FLAG_DICT preservation.
        for i in 0..70 {
            vm.set_global(&format!("dict_key_{i}"), Value::from_f64(i as f64))
                .unwrap();
        }

        let snap = save_snapshot(&mut vm).unwrap();
        drop(vm);

        // Boot a brand-new VM via Vm::from_snapshot at an independent mmap cage base!
        let mut vm2 = Vm::from_snapshot(&snap, DEFAULT_MAX_HEAP_BYTES).unwrap();
        assert!(vm2.locked_down);

        // 1. Locked-down intrinsics still block prototype pollution.
        let obj_proto2 = Value::from_object(vm2.roots.intrinsics.object_proto);
        let k_bad = vm2.roots.atoms.intern("polluted");
        assert!(object::put_prop_with_ic(&mut vm2, obj_proto2, k_bad, Value::TRUE, None).is_err());

        // 2. Embedded module closure is immediately callable via call_global without reloading `.ibc`!
        let ans = vm2.call_global("entry", &[]).unwrap();
        assert_eq!(ans.as_f64(), Some(42.0));

        // 3. Shapes & atoms intact.
        let cfg2 = vm2.get_global("cfg");
        let k_ver2 = vm2.roots.atoms.lookup("schemaVersion").unwrap();
        assert_eq!(
            object::get_prop_by_atom(&mut vm2, cfg2, k_ver2).as_f64(),
            Some(7.0)
        );

        // 4. RegExp recompiled and functional.
        let pat2 = vm2.get_global("pat");
        let r_pat = vm2.push_root(pat2);
        let probe = Value::from_string(vm2.alloc_str("CFG_99").unwrap());
        let pat_live = vm2.root_at(r_pat);
        assert_eq!(
            regexp_js::builtin_regexp_test(&mut vm2, pat_live, &[probe]).unwrap(),
            Value::TRUE
        );
        vm2.pop_roots(r_pat);

        // 5. External string (>16 KiB), TypedArray data_ptr, and dictionary-mode globals rebound cleanly.
        let big2 = vm2.get_global("bigStr");
        assert_eq!(vm2.format_value(big2).len(), 24 * 1024);
        let ta2 = vm2.get_global("buf").as_ptr().unwrap();
        assert_eq!(object::typed_array_get(&vm2, ta2, 5).as_f64(), Some(123.0));
        assert_eq!(vm2.get_global("dict_key_69").as_f64(), Some(69.0));

        // 6. Corrupt / truncated snapshots are rejected cleanly.
        assert!(Vm::from_snapshot(b"BAD!", DEFAULT_MAX_HEAP_BYTES).is_err());
        assert!(Vm::from_snapshot(&snap[..16], DEFAULT_MAX_HEAP_BYTES).is_err());
    }
}
