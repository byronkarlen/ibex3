//! WHATWG `DOMException` (subclass of `Error`) with standard legacy `.code` mapping.
//!
//! @ref LLP 0006.002#1-ota-safe-modular-linking-only-pay-for-what-you-use — opt-in ibex-web-core DOMException

use crate::{def_accessor, def_val};
use ibex_value::Value;
use ibex_vm::collections::SYM_TO_STRING_TAG;
use ibex_vm::object::{
    alloc_object_with_proto, get_prop_by_atom, mark_as_prototype_chain, put_own_prop_unchecked,
};
use ibex_vm::{Vm, VmError, alloc_external_native_fn};

pub const OP_DOM_EXCEPTION_CTOR: u16 = 1;
pub const OP_DOM_EXCEPTION_GET_CODE: u16 = 2;

const LEGACY_CODES: &[(&str, u16, &str)] = &[
    ("IndexSizeError", 1, "INDEX_SIZE_ERR"),
    ("DOMStringSizeError", 2, "DOMSTRING_SIZE_ERR"),
    ("HierarchyRequestError", 3, "HIERARCHY_REQUEST_ERR"),
    ("WrongDocumentError", 4, "WRONG_DOCUMENT_ERR"),
    ("InvalidCharacterError", 5, "INVALID_CHARACTER_ERR"),
    ("NoDataAllowedError", 6, "NO_DATA_ALLOWED_ERR"),
    ("NoModificationAllowedError", 7, "NO_MODIFICATION_ALLOWED_ERR"),
    ("NotFoundError", 8, "NOT_FOUND_ERR"),
    ("NotSupportedError", 9, "NOT_SUPPORTED_ERR"),
    ("InUseAttributeError", 10, "INUSE_ATTRIBUTE_ERR"),
    ("InvalidStateError", 11, "INVALID_STATE_ERR"),
    ("SyntaxError", 12, "SYNTAX_ERR"),
    ("InvalidModificationError", 13, "INVALID_MODIFICATION_ERR"),
    ("NamespaceError", 14, "NAMESPACE_ERR"),
    ("InvalidAccessError", 15, "INVALID_ACCESS_ERR"),
    ("ValidationError", 16, "VALIDATION_ERR"),
    ("TypeMismatchError", 17, "TYPE_MISMATCH_ERR"),
    ("SecurityError", 18, "SECURITY_ERR"),
    ("NetworkError", 19, "NETWORK_ERR"),
    ("AbortError", 20, "ABORT_ERR"),
    ("URLMismatchError", 21, "URL_MISMATCH_ERR"),
    ("QuotaExceededError", 22, "QUOTA_EXCEEDED_ERR"),
    ("TimeoutError", 23, "TIMEOUT_ERR"),
    ("InvalidNodeTypeError", 24, "INVALID_NODE_TYPE_ERR"),
    ("DataCloneError", 25, "DATA_CLONE_ERR"),
];

pub fn dom_exception_code_for_name(name: &str) -> u16 {
    for &(n, code, _) in LEGACY_CODES {
        if n == name {
            return code;
        }
    }
    0
}

pub fn install_dom_exception(vm: &mut Vm, mod_id: u16) -> Result<(), VmError> {
    let ep = vm.roots.intrinsics.error_proto;
    let proto = alloc_object_with_proto(vm, ep, 32).map_err(|_| VmError::OutOfMemory)?;
    let r_proto = vm.push_root(Value::from_object(proto));

    let tag = vm.alloc_ascii(b"DOMException").map_err(|_| VmError::OutOfMemory)?;
    let a_tag = vm.roots.atoms.intern_symbol(SYM_TO_STRING_TAG);
    put_own_prop_unchecked(vm, vm.root_at(r_proto).as_ptr().unwrap(), a_tag, Value::from_string(tag))
        .map_err(|_| VmError::OutOfMemory)?;

    let def_name = vm.alloc_ascii(b"DOMException").map_err(|_| VmError::OutOfMemory)?;
    def_val(vm, vm.root_at(r_proto).as_ptr().unwrap(), "name", Value::from_string(def_name))?;
    let empty = vm.alloc_ascii(b"").map_err(|_| VmError::OutOfMemory)?;
    def_val(vm, vm.root_at(r_proto).as_ptr().unwrap(), "message", Value::from_string(empty))?;
    def_accessor(
        vm,
        vm.root_at(r_proto).as_ptr().unwrap(),
        "code",
        mod_id,
        Some(OP_DOM_EXCEPTION_GET_CODE),
        None,
    )?;

    let ctor = alloc_external_native_fn(vm, "DOMException", mod_id, OP_DOM_EXCEPTION_CTOR)
        .map_err(|_| VmError::OutOfMemory)?;
    let r_ctor = vm.push_root(Value::from_object(ctor));

    for &(_, code, const_name) in LEGACY_CODES {
        let v = Value::from_f64(code as f64);
        def_val(vm, vm.root_at(r_proto).as_ptr().unwrap(), const_name, v)?;
        def_val(vm, vm.root_at(r_ctor).as_ptr().unwrap(), const_name, v)?;
    }

    let pv = vm.root_at(r_proto);
    def_val(vm, vm.root_at(r_ctor).as_ptr().unwrap(), "prototype", pv)?;
    let cv = vm.root_at(r_ctor);
    def_val(vm, vm.root_at(r_proto).as_ptr().unwrap(), "constructor", cv)?;
    let cv = vm.root_at(r_ctor);
    let g = vm.roots.intrinsics.global_obj;
    def_val(vm, g, "DOMException", cv)?;
    // @ref LLP 0007.014#21-compact-shapetransitions-shallow-derive_with_attrs_cleared--pre-marked-web-prototypes-shapers-ibex-web-core — pre-mark prototype shape
    mark_as_prototype_chain(vm, vm.root_at(r_proto).as_ptr().unwrap());

    vm.pop_roots(r_proto);
    Ok(())
}

/// Allocate a JS `DOMException(message, name)` instance.
pub fn make_dom_exception(vm: &mut Vm, message: &str, name: &str) -> Result<Value, Value> {
    let g = Value::from_object(vm.roots.intrinsics.global_obj);
    let a_de = vm.roots.atoms.intern("DOMException");
    let ctor = get_prop_by_atom(vm, g, a_de);
    let proto = if ctor.is_object() {
        let pv = get_prop_by_atom(vm, ctor, vm.wk.prototype);
        pv.as_ptr()
            .filter(|_| pv.is_object())
            .unwrap_or(vm.roots.intrinsics.error_proto)
    } else {
        vm.roots.intrinsics.error_proto
    };
    let err = vm.make_error_with_proto(proto, name, message);
    let r_err = vm.push_root(err);
    let code = dom_exception_code_for_name(name);
    let a_code = vm.roots.atoms.intern("code");
    let _ = put_own_prop_unchecked(
        vm,
        vm.root_at(r_err).as_ptr().unwrap(),
        a_code,
        Value::from_f64(code as f64),
    );
    let out = vm.root_at(r_err);
    vm.pop_roots(r_err);
    Ok(out)
}

pub fn dispatch(vm: &mut Vm, this_val: Value, args: &[Value], op: u16) -> Result<Value, Value> {
    match op {
        OP_DOM_EXCEPTION_CTOR => {
            let saved = vm.roots.handles.len();
            let msg_arg = args.first().copied().unwrap_or(Value::UNDEFINED);
            let name_arg = args.get(1).copied().unwrap_or(Value::UNDEFINED);
            let r_msg = vm.push_root(msg_arg);
            let r_name = vm.push_root(name_arg);
            let msg = if vm.root_at(r_msg).is_undefined() {
                String::new()
            } else {
                ibex_vm::coerce::to_string_val(vm, vm.root_at(r_msg))
                    .inspect_err(|_| vm.pop_roots(saved))?
            };
            let name = if vm.root_at(r_name).is_undefined() {
                "Error".to_owned()
            } else {
                ibex_vm::coerce::to_string_val(vm, vm.root_at(r_name))
                    .inspect_err(|_| vm.pop_roots(saved))?
            };
            vm.pop_roots(saved);
            make_dom_exception(vm, &msg, &name)
        }
        OP_DOM_EXCEPTION_GET_CODE => {
            if !this_val.is_object() {
                return Err(vm.make_type_error("DOMException.prototype.code getter called on non-object"));
            }
            let a_name = vm.roots.atoms.intern("name");
            let name_v = get_prop_by_atom(vm, this_val, a_name);
            let name = if name_v.is_string() {
                unsafe { ibex_vm::string::heap_string_to_rust(&vm.heap, name_v.as_ptr().unwrap()) }
            } else {
                String::new()
            };
            Ok(Value::from_f64(dom_exception_code_for_name(&name) as f64))
        }
        _ => Ok(Value::UNDEFINED),
    }
}
