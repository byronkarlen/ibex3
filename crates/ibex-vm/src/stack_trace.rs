//! Zero-hot-path-overhead `Error.prototype.stack` capture, `Error.captureStackTrace`,
//! and `Error.prototype.toString`.
//!
//! Stack traces are materialized strictly on error construction by walking the active
//! `Vm` call-frame stack (`frames_base..=fp`) and resolving each frame's `(fn_id, pc)`
//! through the optional `.ibc` debug line table.

use crate::object;
use crate::vm::Vm;
use ibex_bc::{ModuleView, verify_module_header};
use ibex_heap::{CellHeader, CellKind, ClosureCell};
use ibex_value::{HeapPtr32, Value};
use std::fmt::Write;

const MAX_STACK_FRAMES: usize = 64;

/// Format a V8-compatible stack trace string from the currently active `Vm` frame stack.
/// Never allocates on the GC heap or triggers GC.
pub fn format_stack_trace(
    vm: &Vm,
    name: &str,
    msg: &str,
    skip_until_closure: Option<Value>,
) -> String {
    let mut out = if msg.is_empty() {
        name.to_owned()
    } else {
        format!("{name}: {msg}")
    };

    if vm.roots.active_frames == 0
        || vm.state.fp.is_null()
        || vm.state.frames_base.is_null()
        || vm.state.fp < vm.state.frames_base
        || vm.state.fp >= vm.state.frames_end
    {
        return out;
    }

    if vm.modules.is_empty() {
        return out;
    }

    let mut cur_fp = vm.state.fp;
    let mut frame_ip = vm.state.cur_ip;
    let mut is_innermost = true;
    let mut skipping = skip_until_closure.is_some();
    let mut emitted = 0usize;
    let mut cached_views: Vec<Option<Option<ModuleView<'_>>>> = vec![None; vm.modules.len()];

    loop {
        let frame = unsafe { &*cur_fp };
        let caller_saved_ip = frame.saved_ip;

        if skipping {
            if Some(frame.closure) == skip_until_closure {
                skipping = false;
            }
        } else {
            let mod_id = frame
                .closure
                .as_ptr()
                .and_then(|ptr| {
                    let hdr = unsafe { *(vm.heap.ptr_to_raw(ptr) as *const CellHeader) };
                    if hdr.kind() == Some(CellKind::Closure) {
                        let cl = unsafe { &*(vm.heap.ptr_to_raw(ptr) as *const ClosureCell) };
                        Some(cl.module_id as usize)
                    } else {
                        None
                    }
                })
                .filter(|&id| id < vm.modules.len())
                .unwrap_or(vm.active_module as usize);
            let Some(module) = vm.modules.get(mod_id) else {
                break;
            };
            let view = cached_views[mod_id]
                .get_or_insert_with(|| verify_module_header(&module.bytes).ok())
                .as_ref();
            let fn_id = frame.fn_id;
            let source_file = view.and_then(|v| v.debug_func_source_file(fn_id));
            let raw_name = module
                .func_metas
                .get(fn_id as usize)
                .and_then(|meta| view.and_then(|v| v.string_to_rust(meta.name_str)))
                .unwrap_or_default();
            if matches!(
                raw_name.as_str(),
                "<ibex-module-graph>" | "<mod_run_dep>" | "<mod_import_lazy>" | "<mod_resolve_ns>"
            ) && !is_innermost
            {
                if cur_fp == vm.state.frames_base {
                    break;
                }
                cur_fp = unsafe { cur_fp.sub(1) };
                frame_ip = caller_saved_ip;
                is_innermost = false;
                continue;
            }
            let fn_name = match raw_name.as_str() {
                "<script>" => "<module>",
                "<arrow>" | "" => {
                    if fn_id == module.entry_func && raw_name.is_empty() {
                        "<module>"
                    } else {
                        "<anonymous>"
                    }
                }
                other => other,
            };

            let pc = resolve_frame_pc(module, fn_id, frame_ip, is_innermost);
            let loc = pc.and_then(|p| view?.lookup_line(fn_id, p));

            match (source_file.as_deref(), loc) {
                (Some(file), Some((line, col))) => {
                    let _ = write!(out, "\n    at {fn_name} ({file}:{line}:{col})");
                }
                (Some(file), None) => {
                    let _ = write!(out, "\n    at {fn_name} ({file})");
                }
                (None, Some((line, col))) => {
                    let _ = write!(out, "\n    at {fn_name} (<anonymous>:{line}:{col})");
                }
                (None, None) => {
                    let _ = write!(out, "\n    at {fn_name}");
                }
            }

            emitted += 1;
            if emitted >= MAX_STACK_FRAMES {
                break;
            }
        }

        if cur_fp == vm.state.frames_base {
            break;
        }
        cur_fp = unsafe { cur_fp.sub(1) };
        frame_ip = caller_saved_ip;
        is_innermost = false;
    }

    out
}

fn resolve_frame_pc(
    module: &crate::vm::LoadedModule,
    fn_id: u32,
    ip: *const u8,
    is_innermost: bool,
) -> Option<u32> {
    let idx = fn_id as usize;
    let fm = module.funcs.get(idx)?;
    let meta = module.func_metas.get(idx)?;
    let code_base = fm.code;
    let code_len = meta.code_len as usize;
    if code_base.is_null() || code_len == 0 {
        return None;
    }
    if ip.is_null() {
        return Some(0);
    }
    let ip_addr = ip as usize;
    let base_addr = code_base as usize;
    if ip_addr < base_addr || ip_addr > base_addr + code_len {
        return Some(0);
    }
    let raw_off = ip_addr - base_addr;
    let pc = if is_innermost {
        raw_off.min(code_len - 1)
    } else {
        raw_off.saturating_sub(1).min(code_len - 1)
    };
    Some(pc as u32)
}

/// Construct a new Error object with own `name`, `message`, and captured `stack` data properties.
pub fn make_error_with_proto(vm: &mut Vm, proto: HeapPtr32, name: &str, msg: &str) -> Value {
    let Ok(obj) = object::alloc_object_with_proto(vm, proto, 4) else {
        return Value::UNDEFINED;
    };
    let stack_str = format_stack_trace(vm, name, msg, None);
    let saved = vm.push_root(Value::from_object(obj));
    let a_err = vm.roots.atoms.intern("\0@error");
    let _ = object::put_own_prop_unchecked(vm, vm.root_at(saved).as_ptr().unwrap(), a_err, Value::TRUE);
    if let Ok(ns) = vm.alloc_str(name) {
        let cur_obj = vm.root_at(saved).as_ptr().unwrap();
        let _ = object::put_own_prop_unchecked(vm, cur_obj, vm.wk.name, Value::from_string(ns));
    }
    if let Ok(ms) = vm.alloc_str(msg) {
        let cur_obj = vm.root_at(saved).as_ptr().unwrap();
        let _ = object::put_own_prop_unchecked(vm, cur_obj, vm.wk.message, Value::from_string(ms));
    }
    if let Ok(ss) = vm.alloc_str(&stack_str) {
        let cur_obj = vm.root_at(saved).as_ptr().unwrap();
        let _ = object::put_own_prop_unchecked(vm, cur_obj, vm.wk.stack, Value::from_string(ss));
    }
    let res = vm.root_at(saved);
    vm.pop_roots(saved);
    res
}

/// `Error.captureStackTrace(targetObject[, constructorOpt])`
pub fn builtin_error_capture_stack_trace(vm: &mut Vm, args: &[Value]) -> Result<Value, Value> {
    let target = args.first().copied().unwrap_or(Value::UNDEFINED);
    if !target.is_object() {
        return Err(vm.make_type_error("Error.captureStackTrace target must be an object"));
    }
    let ctor_opt = args.get(1).copied().filter(|v| v.is_object());
    let saved = vm.push_root(target);
    let name_val = object::get_prop_by_atom(vm, vm.root_at(saved), vm.wk.name);
    let msg_val = object::get_prop_by_atom(vm, vm.root_at(saved), vm.wk.message);
    let name = if name_val.is_undefined() {
        "Error".to_owned()
    } else {
        vm.format_value(name_val)
    };
    let msg = if msg_val.is_undefined() {
        String::new()
    } else {
        vm.format_value(msg_val)
    };
    let stack_str = format_stack_trace(vm, &name, &msg, ctor_opt);
    let ss = vm
        .alloc_str(&stack_str)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    let cur_obj = vm.root_at(saved).as_ptr().unwrap();
    let _ = object::put_own_prop_unchecked(vm, cur_obj, vm.wk.stack, Value::from_string(ss));
    vm.pop_roots(saved);
    Ok(Value::UNDEFINED)
}

/// `Error.prototype.toString()`
pub fn builtin_error_to_string(vm: &mut Vm, this_val: Value) -> Result<Value, Value> {
    if !this_val.is_object() {
        return Err(vm.make_type_error("Error.prototype.toString requires an object"));
    }
    let saved = vm.push_root(this_val);
    let name_val = object::get_prop_result(vm, vm.root_at(saved), vm.wk.name, None)
        .inspect_err(|_| vm.pop_roots(saved))?;
    let name = if name_val.is_undefined() {
        "Error".to_owned()
    } else {
        crate::coerce::to_string_val(vm, name_val).inspect_err(|_| vm.pop_roots(saved))?
    };
    let msg_val = object::get_prop_result(vm, vm.root_at(saved), vm.wk.message, None)
        .inspect_err(|_| vm.pop_roots(saved))?;
    let msg = if msg_val.is_undefined() {
        String::new()
    } else {
        crate::coerce::to_string_val(vm, msg_val).inspect_err(|_| vm.pop_roots(saved))?
    };
    vm.pop_roots(saved);
    let formatted = if name.is_empty() {
        msg
    } else if msg.is_empty() {
        name
    } else {
        format!("{name}: {msg}")
    };
    let s = vm
        .alloc_str(&formatted)
        .map_err(|_| vm.make_range_error("Out of memory"))?;
    Ok(Value::from_string(s))
}

impl Vm {
    pub fn make_type_error(&mut self, msg: &str) -> Value {
        let p = self.roots.intrinsics.type_error_proto;
        self.make_error_with_proto(p, "TypeError", msg)
    }

    pub fn make_range_error(&mut self, msg: &str) -> Value {
        let p = self.roots.intrinsics.range_error_proto;
        self.make_error_with_proto(p, "RangeError", msg)
    }

    pub fn make_syntax_error(&mut self, msg: &str) -> Value {
        let p = self.roots.intrinsics.syntax_error_proto;
        self.make_error_with_proto(p, "SyntaxError", msg)
    }

    pub fn make_error_with_proto(&mut self, proto: HeapPtr32, name: &str, msg: &str) -> Value {
        make_error_with_proto(self, proto, name, msg)
    }
}
