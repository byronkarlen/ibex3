//! Multi-module runtime storage (`LoadedModule`), lazy function verification,
//! per-module string/template caches, and module activation for `Vm`.
//!
//! Each `ClosureCell` records its defining `module_id` so loading additional modules
//! (sequentially, after snapshot restore, or via opt-in `eval`/`Function`) never
//! overwrites or aliases existing closures' function or constant tables.

use crate::abi::{ArrTmplEntry, FuncExecMeta, ObjTmplEntry, Pic4};
use crate::vm::{Vm, VmError};
use ibex_bc::{
    ExceptionHandler, FunctionMeta, LiteralConst, verify_function, verify_module_header,
};
use ibex_heap::OutOfMemory;
use ibex_value::{HeapPtr32, SmallValue, Value};

/// Loaded `.ibc` module with lazy per-function verification state and mutable PICs.
pub struct LoadedModule {
    pub bytes: Box<[u8]>,
    pub funcs: Box<[FuncExecMeta]>,
    pub func_metas: Vec<FunctionMeta>,
    pub ics_storage: Vec<Box<[Pic4]>>,
    pub consts: Box<[f64]>,
    pub mod_str_atoms: Vec<u32>,
    pub obj_tmpls: Box<[ObjTmplEntry]>,
    pub arr_tmpls: Box<[ArrTmplEntry]>,
    pub arr_tmpl_doubles: Vec<Box<[f64]>>,
    pub verified: Vec<bool>,
    pub entry_func: u32,
}

impl Vm {
    #[inline]
    pub fn current_module(&self) -> Option<&LoadedModule> {
        self.modules.get(self.active_module as usize)
    }

    #[inline]
    pub fn current_module_mut(&mut self) -> Option<&mut LoadedModule> {
        self.modules.get_mut(self.active_module as usize)
    }

    /// Bind `VmState` execution pointers to module `mod_id`.
    pub fn activate_module(&mut self, mod_id: u32) {
        self.active_module = mod_id;
        self.state.cur_module_id = mod_id;
        let idx = mod_id as usize;
        if let Some(m) = self.modules.get_mut(idx) {
            self.state.funcs = m.funcs.as_mut_ptr();
            self.state.num_funcs = m.funcs.len() as u32;
            self.state.obj_tmpls = m.obj_tmpls.as_mut_ptr();
            self.state.num_obj_tmpls = m.obj_tmpls.len() as u32;
            self.state.arr_tmpls = m.arr_tmpls.as_mut_ptr();
            self.state.num_arr_tmpls = m.arr_tmpls.len() as u32;
            self.state.consts = m.consts.as_ptr();
            if let Some(ms) = self.roots.mod_strings.get(idx) {
                self.state.mod_strings = ms.as_ptr();
                self.state.num_mod_strings = ms.len() as u32;
            } else {
                self.state.mod_strings = core::ptr::null();
                self.state.num_mod_strings = 0;
            }
        } else {
            self.state.funcs = core::ptr::null_mut();
            self.state.num_funcs = 0;
            self.state.obj_tmpls = core::ptr::null_mut();
            self.state.num_obj_tmpls = 0;
            self.state.arr_tmpls = core::ptr::null_mut();
            self.state.num_arr_tmpls = 0;
            self.state.consts = core::ptr::null();
            self.state.mod_strings = core::ptr::null();
            self.state.num_mod_strings = 0;
        }
    }

    /// Stage 1 load: O(1) header verification + append to module table, preserving all
    /// previously loaded modules and their live closures.
    pub fn load_module(&mut self, ibc_bytes: Vec<u8>) -> Result<(), VmError> {
        self.load_module_id(ibc_bytes).map(|_| ())
    }

    /// Append a new `.ibc` module, activate it, and return its stable `module_id`.
    pub fn load_module_id(&mut self, ibc_bytes: Vec<u8>) -> Result<u32, VmError> {
        if self.heap.is_poisoned() {
            return Err(VmError::OutOfMemory);
        }
        let bytes = ibc_bytes.into_boxed_slice();
        let view = verify_module_header(&bytes).map_err(|e| VmError::Verify(e.to_string()))?;
        let nf = view.header.num_functions as usize;
        let ns = view.header.num_strings as usize;
        let nc = view.header.num_consts as usize;
        let no = view.header.num_obj_tmpls as usize;
        let na = view.header.num_arr_tmpls as usize;
        let entry_func = view.header.entry_func;

        let mut consts = Vec::with_capacity(nc);
        for i in 0..nc {
            consts.push(view.const_f64(i as u16).unwrap_or(f64::NAN));
        }
        let consts = consts.into_boxed_slice();
        let consts_ptr = consts.as_ptr();

        let mut func_metas = Vec::with_capacity(nf);
        let mut funcs = Vec::with_capacity(nf);
        let mut ics_storage = Vec::with_capacity(nf);
        for i in 0..nf {
            let meta = view
                .function_meta(i as u32)
                .ok_or_else(|| VmError::Verify(format!("missing meta for fn#{i}")))?;
            let mut ics = vec![Pic4::default(); (meta.num_ics as usize).max(1)].into_boxed_slice();
            let ics_ptr = ics.as_mut_ptr();
            funcs.push(FuncExecMeta {
                code: core::ptr::null(),
                ics: ics_ptr,
                consts: consts_ptr,
                aot_fn: None,
                num_regs: meta.num_regs,
                num_params: meta.num_params,
                num_upvalues: meta.num_upvalues,
                num_ics: meta.num_ics,
            });
            func_metas.push(meta);
            ics_storage.push(ics);
        }
        let funcs = funcs.into_boxed_slice();
        let obj_tmpls = vec![ObjTmplEntry::default(); no].into_boxed_slice();
        let arr_tmpls = vec![ArrTmplEntry::default(); na].into_boxed_slice();

        let mod_id = self.modules.len() as u32;
        self.roots.mod_strings.push(vec![HeapPtr32::NULL; ns]);
        self.roots
            .obj_tmpl_slots
            .push(vec![Vec::new().into_boxed_slice(); no]);
        self.modules.push(LoadedModule {
            bytes,
            funcs,
            func_metas,
            ics_storage,
            consts,
            mod_str_atoms: vec![u32::MAX; ns],
            obj_tmpls,
            arr_tmpls,
            arr_tmpl_doubles: vec![Vec::new().into_boxed_slice(); na],
            verified: vec![false; nf],
            entry_func,
        });
        self.activate_module(mod_id);
        Ok(mod_id)
    }

    /// Stage 2 lazy verification on first invocation of `fn_id` in the active module.
    pub fn ensure_verified(&mut self, fn_id: u32) -> Result<*const u8, VmError> {
        self.ensure_verified_in(self.active_module, fn_id)
    }

    /// Stage 2 lazy verification on first invocation of `(mod_id, fn_id)`.
    pub fn ensure_verified_in(&mut self, mod_id: u32, fn_id: u32) -> Result<*const u8, VmError> {
        let m = self
            .modules
            .get_mut(mod_id as usize)
            .ok_or_else(|| VmError::Internal(format!("module #{mod_id} not loaded")))?;
        let idx = fn_id as usize;
        if idx >= m.funcs.len() {
            return Err(VmError::Verify(format!("fn_id {fn_id} out of bounds")));
        }
        if m.verified[idx] {
            return Ok(m.funcs[idx].code);
        }
        let view = verify_module_header(&m.bytes).map_err(|e| VmError::Verify(e.to_string()))?;
        verify_function(&view, fn_id).map_err(|e| VmError::Verify(e.to_string()))?;
        let code = view
            .function_code(&m.func_metas[idx])
            .ok_or_else(|| VmError::Verify("code out of bounds".into()))?;
        let ptr = code.as_ptr();
        m.funcs[idx].code = ptr;
        m.verified[idx] = true;
        Ok(ptr)
    }

    /// Lazily resolve a module string ID in the active module into a realm `AtomId`.
    pub fn resolve_mod_atom(&mut self, mod_str_id: u32) -> u32 {
        let mid = self.active_module as usize;
        let idx = mod_str_id as usize;
        if self.modules[mid].mod_str_atoms[idx] != u32::MAX {
            return self.modules[mid].mod_str_atoms[idx];
        }
        let (raw_copy, is_two_byte) = {
            let m = &self.modules[mid];
            let view = verify_module_header(&m.bytes).expect("verified header");
            let se = view.string_entry(mod_str_id).expect("verified str id");
            (se.raw.to_vec(), se.is_two_byte)
        };
        let atom = if !is_two_byte {
            let s = core::str::from_utf8(&raw_copy).unwrap_or("");
            self.roots.atoms.intern(s)
        } else {
            let units: Vec<u16> = raw_copy
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&c| u16::from_le_bytes(c))
                .collect();
            let s = String::from_utf16_lossy(&units);
            self.roots.atoms.intern(&s)
        };
        self.modules[mid].mod_str_atoms[idx] = atom;
        atom
    }

    /// Lazily materialize a module string ID in the active module into a heap string `HeapPtr32`.
    pub fn get_mod_string(&mut self, mod_str_id: u32) -> Result<HeapPtr32, OutOfMemory> {
        let mid = self.active_module as usize;
        let idx = mod_str_id as usize;
        if !self.roots.mod_strings[mid][idx].is_null() {
            return Ok(self.roots.mod_strings[mid][idx]);
        }
        let (raw_copy, is_two_byte) = {
            let m = &self.modules[mid];
            let view = verify_module_header(&m.bytes).expect("verified header");
            let se = view.string_entry(mod_str_id).expect("verified str id");
            (se.raw.to_vec(), se.is_two_byte)
        };
        let ptr = if !is_two_byte {
            let matched_typeof = match raw_copy.as_slice() {
                b"undefined" => Some(0),
                b"object" => Some(1),
                b"boolean" => Some(2),
                b"number" => Some(3),
                b"string" => Some(4),
                b"symbol" => Some(5),
                b"bigint" => Some(6),
                b"function" => Some(7),
                _ => None,
            };
            if let Some(ti) = matched_typeof
                && !self.roots.intrinsics.typeof_strs[ti].is_null()
            {
                self.roots.intrinsics.typeof_strs[ti]
            } else {
                self.alloc_ascii(&raw_copy)?
            }
        } else {
            let units: Vec<u16> = raw_copy
                .as_chunks::<2>()
                .0
                .iter()
                .map(|&c| u16::from_le_bytes(c))
                .collect();
            self.alloc_utf16(&units)?
        };
        self.roots.mod_strings[mid][idx] = ptr;
        Ok(ptr)
    }

    /// Lazily materialize an object literal template for inline `NewObjectWithBuffer`.
    pub fn ensure_obj_template(&mut self, tmpl_id: u16) -> Result<(), OutOfMemory> {
        let mid = self.active_module as usize;
        let idx = tmpl_id as usize;
        if self.modules[mid].obj_tmpls[idx].ready != 0 {
            return Ok(());
        }
        let entries = {
            let m = &self.modules[mid];
            let view = verify_module_header(&m.bytes).expect("verified header");
            view.obj_template(tmpl_id).expect("verified obj tmpl")
        };
        let mut shape_id = self.shapes.root_shape_id();
        let slot_count = entries.len() as u16;
        let inline_cap = slot_count.max(4);
        let alloc_bytes = ibex_heap::object_size(inline_cap) as u32;
        let saved = self.roots.handles.len();
        for (str_id, lit) in entries {
            let atom = self.resolve_mod_atom(str_id);
            if let Some((next_shape, _slot)) =
                self.shapes.transition_add(shape_id, atom, crate::shape::PROP_DEFAULT)
            {
                shape_id = next_shape;
            }
            let val = match lit {
                LiteralConst::Undefined => Value::UNDEFINED,
                LiteralConst::Null => Value::NULL,
                LiteralConst::Bool(b) => Value::from_bool(b),
                LiteralConst::F64(n) => Value::from_f64(n),
                LiteralConst::Str(sid) => {
                    let sptr = self.get_mod_string(sid)?;
                    Value::from_string(sptr)
                }
            };
            self.push_root(val);
        }
        let boxed = vec![SmallValue::EMPTY; inline_cap as usize].into_boxed_slice();
        let slots_ptr = boxed.as_ptr();
        self.roots.obj_tmpl_slots[mid][idx] = boxed;
        for i in 0..(slot_count as usize) {
            let val = self.root_at(saved + i);
            let sv = self.pack_small_value(val)?;
            self.roots.obj_tmpl_slots[mid][idx][i] = sv;
        }
        self.pop_roots(saved);
        self.modules[mid].obj_tmpls[idx] = ObjTmplEntry {
            slots: slots_ptr,
            shape_id,
            inline_cap,
            slot_count,
            alloc_bytes,
            ready: 1,
        };
        Ok(())
    }

    /// Lazily materialize an all-numeric array literal template for inline `NewArrayWithBuffer`.
    pub fn ensure_arr_template(&mut self, tmpl_id: u16) {
        let mid = self.active_module as usize;
        let idx = tmpl_id as usize;
        if self.modules[mid].arr_tmpls[idx].ready != 0 {
            return;
        }
        let entries = {
            let m = &self.modules[mid];
            let view = verify_module_header(&m.bytes).expect("verified header");
            view.arr_template(tmpl_id).expect("verified arr tmpl")
        };
        let m = &mut self.modules[mid];
        if entries.len() <= 16 && entries.iter().all(|e| matches!(e, LiteralConst::F64(_))) {
            let mut doubles = Vec::with_capacity(entries.len());
            for e in entries {
                if let LiteralConst::F64(n) = e {
                    doubles.push(n);
                }
            }
            let elem_count = doubles.len() as u32;
            let cap = elem_count.max(4);
            let da_bytes = ((16u32 + cap * 8u32) + 7u32) & !7u32;
            let boxed = doubles.into_boxed_slice();
            let ptr = boxed.as_ptr();
            m.arr_tmpl_doubles[idx] = boxed;
            m.arr_tmpls[idx] = ArrTmplEntry {
                doubles: ptr,
                elem_count,
                cap,
                da_bytes,
                ready: 1,
            };
        } else {
            m.arr_tmpls[idx].ready = 2;
        }
    }

    pub fn lookup_exception_handler(&self, fn_id: u32, pc: u32) -> Option<ExceptionHandler> {
        self.lookup_exception_handler_in(self.active_module, fn_id, pc)
    }

    pub fn lookup_exception_handler_in(
        &self,
        mod_id: u32,
        fn_id: u32,
        pc: u32,
    ) -> Option<ExceptionHandler> {
        let m = self.modules.get(mod_id as usize)?;
        let meta = m.func_metas.get(fn_id as usize)?;
        let view = verify_module_header(&m.bytes).ok()?;
        (0..meta.exc_count)
            .filter_map(|i| view.exception_handler(meta.exc_start + (i as u32)))
            .find(|h| pc >= h.try_start && pc < h.try_end)
    }
}
