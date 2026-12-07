//! Wave 21 fast-path helpers: Proxy `set` handler-shape cache, RegExp anchored literal-set
//! packing for pure-C `test()`, and C-callable slow helpers for `Array.prototype.sort` / Proxy `set`.

use crate::abi::{RegExpFastEntry, VmState};
use crate::regexp::CompiledRegExp;
use crate::regexp_fast::FastMatcher;
use crate::vm::Vm;
use ibex_heap::{CellHeader, CellKind};
use ibex_value::Value;
use std::sync::Arc;

/// Record a Proxy handler's `"set"` trap slot (inline OR overflow) in `VmState::proxy_set_*`
/// so C `OP_PUT_BY_ID` / `OP_PUT_BY_VAL` can dispatch `CELL_PROXY` `set` traps without Rust FFI.
pub(crate) fn record_proxy_set_handler_shape(vm: &mut Vm, handler: Value, trap: Value) {
    if !handler.is_object() || !trap.is_object() {
        return;
    }
    let h_ptr = handler.as_ptr().unwrap();
    let t_ptr = trap.as_ptr().unwrap();
    let (h_hdr, t_hdr) = unsafe {
        (
            *(vm.heap.ptr_to_raw(h_ptr) as *const CellHeader),
            *(vm.heap.ptr_to_raw(t_ptr) as *const CellHeader),
        )
    };
    if h_hdr.kind() != Some(CellKind::Object) || t_hdr.kind() != Some(CellKind::Closure) {
        return;
    }
    let sh = h_hdr.extra;
    if sh == 0 || vm.shapes.is_dict(sh) || vm.state.proxy_set_shapes.contains(&sh) {
        return;
    }
    let a_set = vm.wk.set;
    if let Some(desc) = vm.shapes.lookup(sh, a_set)
        && (desc.attrs & crate::shape::PROP_ACCESSOR) == 0
        && desc.slot < 0x10000
    {
        for k in 0..4 {
            if vm.state.proxy_set_shapes[k] == 0 {
                vm.caches_dirty |= 64;
                vm.state.proxy_set_shapes[k] = sh;
                vm.state.proxy_set_slots[k] = desc.slot;
                return;
            }
        }
    }
}

/// Build the C-visible `RegExpFastEntry` for a compiled regex, upgrading anchored ASCII literal
/// alternations (`^(?:lit1|lit2|...)$`) to `kind = 8` with a packed immutable literal blob so
/// `RegExp.prototype.test(172)` resolves both hits and misses 100% in C.
pub(crate) fn build_regexp_fast_entry_w21(
    c: &CompiledRegExp,
    packed_lits: &mut Vec<Arc<[u8]>>,
) -> RegExpFastEntry {
    let mut entry = crate::fast_paths::build_regexp_fast_entry_ext(c);
    let ignore_case = (c.flags & 2) != 0;
    let multiline = (c.flags & 4) != 0;
    if !ignore_case
        && !multiline
        && let FastMatcher::AnchoredLiteralSet {
            min_len,
            max_len,
            first_mask,
            lits,
            ..
        } = &c.fast_matcher
        && *min_len >= 1
        && *max_len <= 255
        && !lits.is_empty()
    {
        let total_bytes: usize = lits.iter().map(|s| 1 + s.len()).sum::<usize>() + 1;
        if total_bytes <= 4096 && lits.iter().all(|s| !s.is_empty() && s.len() <= 255) {
            let mut buf = Vec::with_capacity(total_bytes);
            for lit in lits.iter() {
                buf.push(lit.len() as u8);
                buf.extend_from_slice(lit);
            }
            buf.push(0u8);
            let arc: Arc<[u8]> = Arc::from(buf.into_boxed_slice());
            let ptr = arc.as_ptr();
            packed_lits.push(arc);
            entry = RegExpFastEntry {
                mask_lo: first_mask[0],
                mask_hi: first_mask[1],
                kind: 9,
                aux: (*min_len as u32) | ((*max_len as u32) << 8),
                lit_ptr: ptr,
            };
        }
    }
    entry
}

/// # Safety
/// `state` must be a valid non-null pointer to the active `VmState` whose `vm_ptr` points to the owning `Vm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_throw_proxy_set_falsy(state: *mut VmState) {
    let vm = unsafe { crate::slow::vm_from_state(state) };
    let err = vm.make_type_error("'set' on proxy: trap returned falsish");
    vm.record_throw(err);
}

/// # Safety
/// `state` must be a valid non-null pointer to the active `VmState` whose `vm_ptr` points to the owning `Vm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_check_proxy_set_invariants(
    state: *mut VmState,
    target_raw: u64,
    key_raw: u64,
    val_raw: u64,
) -> i32 {
    let vm = unsafe { crate::slow::vm_from_state(state) };
    let mut scope = vm.root_scope();
    let h_t = scope.root(Value(target_raw));
    let h_k = scope.root(Value(key_raw));
    let h_v = scope.root(Value(val_raw));
    let atom = crate::collections::prop_key_to_atom(scope.vm(), Value(key_raw));
    let (tv, kv, vv) = (scope.get(h_t), scope.get(h_k), scope.get(h_v));
    let res = crate::proxy::verify_proxy_set_invariants(scope.vm(), tv, atom, kv, vv);
    drop(scope);
    match res {
        Ok(()) => {
            if vm.end_turn_if_spent() { 0 } else { 1 }
        }
        Err(exc) => {
            vm.record_throw(exc);
            0
        }
    }
}

/// # Safety
/// `state` must be a valid non-null pointer to the active `VmState` whose `vm_ptr` points to the owning `Vm`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_to_number_raw(state: *mut VmState, val_raw: u64) -> f64 {
    let vm = unsafe { crate::slow::vm_from_state(state) };
    match crate::coerce::to_number(vm, Value(val_raw)) {
        Ok(n) => {
            vm.end_turn_if_spent();
            n
        }
        Err(exc) => {
            vm.record_throw(exc);
            f64::NAN
        }
    }
}
