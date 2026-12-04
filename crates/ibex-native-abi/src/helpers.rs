//! Handle wrapping/unwrapping (`HostHandleCodec`) and JS promise/error/signal helpers
//! for [`NativeModuleHost`] (`LLP 0011`).

use crate::c_abi::IbexHandleC;
use crate::runtime::{LiveHandle, NativeModuleHost};
use crate::wire::HandleCodec;
use ibex_seam::OpaqueHandleId;
use ibex_value::{SymbolId, Value};
use ibex_vm::object::{
    alloc_object_with_proto, get_prop_by_atom, get_prop_result, put_own_prop_unchecked,
};
use ibex_vm::promise::{PROMISE_REJECTED, alloc_promise, resolve_promise, settle_promise};
use ibex_vm::{Vm, VmError};
use ibex_web_core::make_dom_exception;

pub(crate) struct HostHandleCodec<'a> {
    pub(crate) host: &'a NativeModuleHost,
    pub(crate) module_id: u32,
    pub(crate) used_keys: Vec<u64>,
}

impl HandleCodec for HostHandleCodec<'_> {
    fn unwrap_handle(
        &mut self,
        vm: &mut Vm,
        val: Value,
        class_name: &str,
    ) -> Result<OpaqueHandleId, Value> {
        let class_id = {
            let st = self.host.state.borrow();
            let m = &st.modules[self.module_id as usize];
            m.binding
                .schema
                .find_class(class_name)
                .map(|c| c.class_id)
                .ok_or_else(|| vm.make_type_error(&format!("unknown native class '{class_name}'")))?
        };
        let Some(key) = self.host.read_handle_key(vm, self.module_id, class_id, val) else {
            return Err(vm.make_type_error(&format!(
                "expected valid instance of native class '{class_name}'"
            )));
        };
        let st = self.host.state.borrow();
        let Some(entry) = st.handles.get(&key) else {
            return Err(vm.make_type_error(&format!(
                "native '{class_name}' handle has been disposed"
            )));
        };
        if entry.disposed || entry.module_id != self.module_id || entry.class_id != class_id {
            return Err(vm.make_type_error(&format!(
                "native '{class_name}' handle has been disposed"
            )));
        }
        self.used_keys.push(key);
        Ok(entry.handle)
    }

    fn wrap_handle(
        &mut self,
        vm: &mut Vm,
        handle: OpaqueHandleId,
        class_name: &str,
    ) -> Result<Value, Value> {
        let (class_id, external_bytes, proto_ptr, priv_atom) = {
            let st = self.host.state.borrow();
            let m = &st.modules[self.module_id as usize];
            let cls = m
                .binding
                .schema
                .find_class(class_name)
                .ok_or_else(|| vm.make_type_error(&format!("unknown native class '{class_name}'")))?;
            let current = st
                .class_live_counts
                .get(&(self.module_id, cls.class_id))
                .copied()
                .unwrap_or(0);
            if current >= cls.max_live_handles {
                let vt = m.binding.vtable;
                let cid = cls.class_id;
                drop(st);
                if let Some(destroy) = vt.destroy_handle {
                    unsafe { destroy(vt.userdata, cid, IbexHandleC::from(handle)) };
                }
                return Err(make_native_error(
                    vm,
                    "QuotaExceededError",
                    &format!("max_live_handles quota exceeded for '{class_name}'"),
                ));
            }
            let proto_val = m
                .class_protos
                .get(&cls.class_id)
                .and_then(|r| vm.read_host_root(r))
                .and_then(|v| v.as_ptr())
                .unwrap_or(vm.roots.intrinsics.object_proto);
            let atom = *m
                .class_atoms
                .get(&cls.class_id)
                .ok_or_else(|| vm.make_type_error("native class not initialized"))?;
            (cls.class_id, cls.external_bytes, proto_val, atom)
        };

        let obj = alloc_object_with_proto(vm, proto_ptr, 2)
            .map_err(|_| vm.make_range_error("Out of memory"))?;
        let r_obj = vm.push_root(Value::from_object(obj));

        let key = {
            let mut st = self.host.state.borrow_mut();
            let k = st.next_handle_key;
            st.next_handle_key = st.next_handle_key.wrapping_add(1).max(1);
            k
        };

        put_own_prop_unchecked(
            vm,
            vm.root_at(r_obj).as_ptr().unwrap(),
            priv_atom,
            Value::from_f64(key as f64),
        )
        .map_err(|_| {
            vm.pop_roots(r_obj);
            vm.make_range_error("Out of memory")
        })?;

        let wr_val = vm.alloc_weak_ref(vm.root_at(r_obj)).inspect_err(|_| {
            vm.pop_roots(r_obj);
        })?;
        let weak_root = vm.pin_host_root(wr_val, 0);

        {
            let mut st = self.host.state.borrow_mut();
            *st.class_live_counts.entry((self.module_id, class_id)).or_insert(0) += 1;
            st.inc_resource(vm);
            st.handles.insert(
                key,
                LiveHandle {
                    module_id: self.module_id,
                    class_id,
                    handle,
                    weak_ref: weak_root,
                    external_bytes,
                    active_ops: 0,
                    disposed: false,
                },
            );
        }

        let out = vm.root_at(r_obj);
        vm.pop_roots(r_obj);
        Ok(out)
    }
}

pub(crate) fn extract_abort_signal_option(
    vm: &mut Vm,
    opt: Option<Value>,
) -> Result<Option<Value>, Value> {
    let Some(v) = opt else {
        return Ok(None);
    };
    if v.is_undefined() || v.is_null() || !v.is_object() {
        return Ok(None);
    }
    let r_opt = vm.push_root(v);
    let a_sig = vm.roots.atoms.intern("signal");
    let sig_res = get_prop_result(vm, vm.root_at(r_opt), a_sig, None);
    vm.pop_roots(r_opt);
    let sig = sig_res?;
    if sig.is_undefined() || sig.is_null() {
        Ok(None)
    } else {
        Ok(Some(sig))
    }
}

pub(crate) fn read_signal_reason(vm: &mut Vm, sig: Value) -> Value {
    let r_sig = vm.push_root(sig);
    let a_reason = vm.roots.atoms.intern("reason");
    let res = get_prop_result(vm, vm.root_at(r_sig), a_reason, None);
    vm.pop_roots(r_sig);
    match res {
        Ok(v) if !v.is_undefined() => v,
        _ => make_dom_exception(vm, "This operation was aborted", "AbortError")
            .unwrap_or_else(|_| vm.make_type_error("This operation was aborted")),
    }
}

pub(crate) fn make_native_error(vm: &mut Vm, code: &str, message: &str) -> Value {
    match code {
        "AbortError"
        | "SecurityError"
        | "QuotaExceededError"
        | "NotFoundError"
        | "InvalidStateError"
        | "NotSupportedError"
        | "NetworkError"
        | "TimeoutError" => {
            make_dom_exception(vm, message, code).unwrap_or_else(|_| vm.make_type_error(message))
        }
        "TypeError" => vm.make_type_error(message),
        "RangeError" => vm.make_range_error(message),
        _ => {
            let proto = vm.roots.intrinsics.error_proto;
            let err = vm.make_error_with_proto(proto, "Error", message);
            let r_err = vm.push_root(err);
            if let Ok(sp) = vm.alloc_str(code) {
                let a_code = vm.roots.atoms.intern("code");
                let _ = put_own_prop_unchecked(
                    vm,
                    vm.root_at(r_err).as_ptr().unwrap(),
                    a_code,
                    Value::from_string(sp),
                );
            }
            let out = vm.root_at(r_err);
            vm.pop_roots(r_err);
            out
        }
    }
}

pub(crate) fn make_resolved_promise(vm: &mut Vm, val: Value) -> Result<Value, Value> {
    let r_val = vm.push_root(val);
    let p = alloc_promise(vm).map_err(|_| {
        vm.pop_roots(r_val);
        vm.make_range_error("Out of memory")
    })?;
    let r_p = vm.push_root(Value::from_object(p));
    let p_ptr = vm.root_at(r_p).as_ptr().unwrap();
    let v_live = vm.root_at(r_val);
    resolve_promise(vm, p_ptr, v_live).map_err(|_| {
        vm.pop_roots(r_val);
        vm.make_range_error("Out of memory")
    })?;
    let out = vm.root_at(r_p);
    vm.pop_roots(r_val);
    Ok(out)
}

pub(crate) fn make_rejected_promise(vm: &mut Vm, reason: Value) -> Result<Value, Value> {
    let r_reason = vm.push_root(reason);
    let p = alloc_promise(vm).map_err(|_| {
        vm.pop_roots(r_reason);
        vm.make_range_error("Out of memory")
    })?;
    let r_p = vm.push_root(Value::from_object(p));
    let p_ptr = vm.root_at(r_p).as_ptr().unwrap();
    let r_live = vm.root_at(r_reason);
    settle_promise(vm, p_ptr, PROMISE_REJECTED, r_live).map_err(|_| {
        vm.pop_roots(r_reason);
        vm.make_range_error("Out of memory")
    })?;
    let out = vm.root_at(r_p);
    vm.pop_roots(r_reason);
    Ok(out)
}

pub(crate) fn ensure_symbol_dispose(vm: &mut Vm) -> Result<SymbolId, VmError> {
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_sym_ctor = vm.roots.atoms.intern("Symbol");
    let sym_ctor = get_prop_by_atom(vm, g, a_sym_ctor);
    let a_dispose = vm.roots.atoms.intern("dispose");
    if sym_ctor.is_object() {
        let existing = get_prop_by_atom(vm, sym_ctor, a_dispose);
        if let Some(sid) = existing.as_symbol() {
            return Ok(sid);
        }
        let sid = vm.symbols.create(Some("Symbol.dispose".to_owned()));
        put_own_prop_unchecked(
            vm,
            sym_ctor.as_ptr().unwrap(),
            a_dispose,
            Value::from_symbol(sid),
        )
        .map_err(|_| VmError::OutOfMemory)?;
        Ok(sid)
    } else {
        Ok(vm.symbols.create(Some("Symbol.dispose".to_owned())))
    }
}
