//! AOT module registration, content-hash verification, and standalone `ibex_aot_main` runtime entry.
//!
//! @ref LLP 0004#settled-decisions-post-blind-panel — AOT module hash verification & standalone entry

use crate::abi::{
    DISPATCH_OK, DISPATCH_THROW, DISPATCH_VERIFY_ERR, IBEX_AOT_ABI_VERSION, IbexAotFn, VmState,
};
use crate::vm::{RunOutcome, Vm, VmConfig, VmError};
use ibex_heap::{CellHeader, CellKind, ClosureCell};
use ibex_value::{HeapPtr32, Value};

/// Deterministic 64-bit FNV-1a content hash of an `.ibc` module byte slice.
pub fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

impl Vm {
    /// Bind AOT-compiled native function pointers to the currently loaded `.ibc` module after
    /// verifying ABI version, FNV-1a 64-bit `.ibc` content hash, and function table length.
    /// Also eagerly ensures each registered function's bytecode pointer is verified and populated
    /// so OSR exits (`DISPATCH_BUDGET`) and exception unwinding always have valid `fm->code`.
    pub fn register_aot_functions(
        &mut self,
        expected_hash: u64,
        abi_version: u32,
        fns: &[Option<IbexAotFn>],
    ) -> Result<(), String> {
        if abi_version != IBEX_AOT_ABI_VERSION {
            return Err(format!(
                "AOT ABI version mismatch: expected {IBEX_AOT_ABI_VERSION}, got {abi_version}"
            ));
        }
        let (actual_hash, num_funcs) = {
            let m = self
                .current_module()
                .ok_or_else(|| "no module loaded before register_aot_functions".to_owned())?;
            (fnv1a64(&m.bytes), m.funcs.len())
        };
        if actual_hash != expected_hash {
            return Err(format!(
                "AOT module hash mismatch: expected 0x{expected_hash:016x}, got 0x{actual_hash:016x}"
            ));
        }
        if fns.len() != num_funcs {
            return Err(format!(
                "AOT function count mismatch: expected {num_funcs}, got {}",
                fns.len()
            ));
        }
        for (idx, &f) in fns.iter().enumerate() {
            if f.is_some() {
                self.ensure_verified(idx as u32)
                    .map_err(|e| format!("failed to verify fn#{idx}: {e}"))?;
            }
        }
        let m = self.current_module_mut().unwrap();
        for (idx, &f) in fns.iter().enumerate() {
            m.funcs[idx].aot_fn = f;
        }
        Ok(())
    }

    /// Bind AOT functions for a standalone compile-time-verified embedded `.ibc` payload whose
    /// `abi_version` and `fnv1a64` content hash match. Skips redundant startup CFG re-verification
    /// of AOT-compiled functions (non-AOT functions remain lazily verified on first invocation).
    pub(crate) fn register_aot_functions_preverified(
        &mut self,
        expected_hash: u64,
        abi_version: u32,
        fns: &[Option<IbexAotFn>],
    ) -> Result<(), String> {
        if abi_version != IBEX_AOT_ABI_VERSION {
            return Err(format!(
                "AOT ABI version mismatch: expected {IBEX_AOT_ABI_VERSION}, got {abi_version}"
            ));
        }
        let (actual_hash, num_funcs) = {
            let m = self
                .current_module()
                .ok_or_else(|| "no module loaded before register_aot_functions".to_owned())?;
            (fnv1a64(&m.bytes), m.funcs.len())
        };
        if actual_hash != expected_hash {
            return Err(format!(
                "AOT module hash mismatch: expected 0x{expected_hash:016x}, got 0x{actual_hash:016x}"
            ));
        }
        if fns.len() != num_funcs {
            return Err(format!(
                "AOT function count mismatch: expected {num_funcs}, got {}",
                fns.len()
            ));
        }
        if let Some(m) = self.current_module_mut() {
            m.preverified = true;
        }
        for (idx, &f) in fns.iter().enumerate() {
            if let Some(aot_fn) = f {
                self.bind_preverified_aot_func(idx as u32, aot_fn)?;
            }
        }
        Ok(())
    }

    /// Execute the entry function of an already-loaded module (with optional AOT functions bound)
    /// using resumable fuel stepping.
    pub fn run_loaded_module_stepped(&mut self) -> Result<RunOutcome, VmError> {
        let mod_id = self.active_module;
        let entry_fn = self
            .current_module()
            .ok_or_else(|| VmError::Internal("no module loaded".into()))?
            .entry_func;
        let code_ptr = self.ensure_verified_in(mod_id, entry_fn)?;
        let cl_ptr = self
            .alloc_gc(ibex_heap::closure_size(0))
            .map_err(|_| VmError::OutOfMemory)?;
        unsafe {
            let cl = self.heap.ptr_to_raw(cl_ptr) as *mut ClosureCell;
            (*cl).header = CellHeader::new(CellKind::Closure, 0, 0, entry_fn);
            (*cl).proto = self.roots.intrinsics.function_proto;
            (*cl).instance_shape = 0;
            (*cl).props = HeapPtr32::NULL;
            (*cl).module_id = mod_id;
        }
        let closure_val = Value::from_object(cl_ptr);
        let this_val = Value::from_object(self.roots.intrinsics.global_obj);
        match self
            .enter_closure_inner(mod_id, entry_fn, code_ptr, closure_val, this_val, &[], true)
            .map_err(|e| self.report_thrown(e))?
        {
            RunOutcome::OutOfFuel => {
                self.state.pad0 = crate::fuel::TURN_PAUSED_MODULE;
                Ok(RunOutcome::OutOfFuel)
            }
            RunOutcome::Completed(res) => {
                let saved = self.push_root(res);
                self.drain_microtasks()?;
                let final_res = self.root_at(saved);
                self.pop_roots(saved);
                Ok(RunOutcome::Completed(final_res))
            }
        }
    }

    /// Convenience helper: load module, bind AOT functions, and run to completion.
    pub fn run_aot_module(
        &mut self,
        ibc_bytes: Vec<u8>,
        expected_hash: u64,
        abi_version: u32,
        fns: &[Option<IbexAotFn>],
    ) -> Result<Value, VmError> {
        self.load_module(ibc_bytes)?;
        self.register_aot_functions(expected_hash, abi_version, fns)
            .map_err(VmError::Verify)?;
        match self.run_loaded_module_stepped()? {
            RunOutcome::Completed(v) => Ok(v),
            RunOutcome::OutOfFuel => Err(VmError::BudgetExceeded),
        }
    }
}

struct AotCliArgs {
    print_result: bool,
    print_fuel: bool,
    print_stats: bool,
    step_fuel: Option<u64>,
    cfg: VmConfig,
}

fn parse_aot_cli_args(args: &[String]) -> Result<AotCliArgs, String> {
    let mut print_result = false;
    let mut print_fuel = false;
    let mut print_stats = false;
    let mut step_fuel: Option<u64> = None;
    let mut cfg = VmConfig::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--print-result" => print_result = true,
            "--print-fuel" => print_fuel = true,
            "--no-lockdown" => cfg.lockdown = false,
            "--stats" => print_stats = true,
            "--fuel" => {
                i += 1;
                let Some(raw) = args.get(i) else {
                    return Err("--fuel requires a non-negative integer".to_owned());
                };
                cfg.fuel_budget = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --fuel value '{raw}'"))?;
            }
            "--step-fuel" => {
                i += 1;
                let Some(raw) = args.get(i) else {
                    return Err("--step-fuel requires a positive integer (> 0)".to_owned());
                };
                let f = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --step-fuel value '{raw}'"))?;
                if f == 0 {
                    return Err("--step-fuel must be a positive integer (> 0)".to_owned());
                }
                step_fuel = Some(f);
                cfg.fuel_budget = f;
            }
            _ => {}
        }
        i += 1;
    }
    Ok(AotCliArgs {
        print_result,
        print_fuel,
        print_stats,
        step_fuel,
        cfg,
    })
}

/// Standalone C-ABI entry point linked into AOT-compiled native binaries (full ES2024).
/// Supports `--print-result`, `--print-fuel`, `--fuel <N>`, `--step-fuel <N>`, `--no-lockdown`, `--stats` CLI flags.
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_aot_main(
    ibc_ptr: *const u8,
    ibc_len: usize,
    expected_hash: u64,
    abi_version: u32,
    fns_ptr: *const Option<IbexAotFn>,
    num_fns: usize,
) -> i32 {
    unsafe {
        aot_main_impl(
            ibc_ptr,
            ibc_len,
            expected_hash,
            abi_version,
            fns_ptr,
            num_fns,
            crate::subsystems::SubsystemHooks::all(),
            true,
        )
    }
}

/// Trimmed C-ABI entry point linked into `--aot-size` native binaries with an explicit
/// [`crate::subsystems::SubsystemHooks`] table so `ld -dead_strip` / `--gc-sections` drops
/// unreachable ES2024 subsystems from a single `libibex_aot_rt.a`.
#[allow(clippy::missing_safety_doc)]
pub unsafe extern "C" fn ibex_aot_main_trimmed(
    ibc_ptr: *const u8,
    ibc_len: usize,
    expected_hash: u64,
    abi_version: u32,
    fns_ptr: *const Option<IbexAotFn>,
    num_fns: usize,
    hooks_ptr: *const crate::subsystems::SubsystemHooks,
) -> i32 {
    let hooks = if hooks_ptr.is_null() {
        crate::subsystems::SubsystemHooks::none()
    } else {
        unsafe { *hooks_ptr }
    };
    unsafe {
        aot_main_impl(
            ibc_ptr,
            ibc_len,
            expected_hash,
            abi_version,
            fns_ptr,
            num_fns,
            hooks,
            false,
        )
    }
}

#[allow(clippy::too_many_arguments)]
unsafe fn aot_main_impl(
    ibc_ptr: *const u8,
    ibc_len: usize,
    expected_hash: u64,
    abi_version: u32,
    fns_ptr: *const Option<IbexAotFn>,
    num_fns: usize,
    subsystems: crate::subsystems::SubsystemHooks,
    include_stats: bool,
) -> i32 {
    if ibc_ptr.is_null() || ibc_len == 0 {
        eprintln!("ibex3-aot: empty embedded .ibc module");
        return 1;
    }
    let ibc_bytes = unsafe { core::slice::from_raw_parts(ibc_ptr, ibc_len) }.to_vec();
    let fns: &[Option<IbexAotFn>] = if fns_ptr.is_null() || num_fns == 0 {
        &[]
    } else {
        unsafe { core::slice::from_raw_parts(fns_ptr, num_fns) }
    };

    let raw_args: Vec<String> = std::env::args().skip(1).collect();
    let cli = match parse_aot_cli_args(&raw_args) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("ibex3-aot: {e}");
            return 1;
        }
    };

    let mut vm = match Vm::new_with_subsystems(cli.cfg, subsystems) {
        Ok(v) => v,
        Err(e) => {
            eprintln!("ibex3-aot: failed to initialize VM: {e}");
            return 1;
        }
    };

    let run_res = if let Some(slice) = cli.step_fuel {
        let mut pauses = 0u64;
        let res = (|| -> Result<Value, VmError> {
            if slice == 0 {
                return Err(VmError::Verify(
                    "--step-fuel must be a positive integer (> 0)".into(),
                ));
            }
            vm.load_module(ibc_bytes)?;
            vm.register_aot_functions(expected_hash, abi_version, fns)
                .map_err(VmError::Verify)?;
            let mut outcome = vm.run_loaded_module_stepped()?;
            while matches!(outcome, RunOutcome::OutOfFuel) {
                pauses += 1;
                outcome = vm.resume_with_fuel(slice)?;
            }
            match outcome {
                RunOutcome::Completed(v) => Ok(v),
                RunOutcome::OutOfFuel => Err(VmError::BudgetExceeded),
            }
        })();
        if cli.print_fuel {
            eprintln!("pauses={pauses}");
        }
        res
    } else {
        (|| -> Result<Value, VmError> {
            vm.load_module(ibc_bytes)?;
            vm.register_aot_functions_preverified(expected_hash, abi_version, fns)
                .map_err(VmError::Verify)?;
            match vm.run_loaded_module_stepped()? {
                RunOutcome::Completed(v) => Ok(v),
                RunOutcome::OutOfFuel => Err(VmError::BudgetExceeded),
            }
        })()
    };

    match run_res {
        Ok(val) => {
            if cli.print_result {
                println!("{}", vm.format_value(val));
            }
            if cli.print_fuel {
                eprintln!("fuel_spent={}", vm.fuel_spent());
            }
            if include_stats && cli.print_stats {
                eprintln!(
                    "stats: minor_gcs={} major_gcs={} slow_get={} slow_put={} slow_new_obj={} slow_call={} slow_budget={} slow_get_val={} slow_put_val={} slow_construct={} slow_builtin={} slow_add={}",
                    vm.heap.minor_gcs,
                    vm.heap.major_gcs,
                    vm.slow_get_by_id_cnt,
                    vm.slow_put_by_id_cnt,
                    vm.slow_new_obj_cnt,
                    vm.slow_call_cnt,
                    vm.slow_budget_cnt,
                    vm.slow_stats.get_by_val,
                    vm.slow_stats.put_by_val,
                    vm.slow_stats.construct,
                    vm.slow_stats.call_builtin,
                    vm.slow_stats.add
                );
                let detail = vm.format_slow_stats_detail();
                if !detail.is_empty() {
                    eprint!("{detail}");
                }
            }
            0
        }
        Err(e) => {
            eprintln!("ibex3-aot: {e}");
            1
        }
    }
}

/// Single-frame exception handler lookup for AOT-compiled frames.
/// Returns the matching `handler_pc` and writes `exc_reg` into `out_exc_reg`, or `u32::MAX`
/// if no handler in `fn_id` covers `bc_pc`. Never allocates or triggers GC.
///
/// @ref LLP 0004#settled-decisions-post-blind-panel — single-frame AOT exception lookup
#[allow(clippy::missing_safety_doc)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_find_handler_in_frame(
    state: *mut VmState,
    fn_id: u32,
    bc_pc: u32,
    out_exc_reg: *mut u32,
) -> u32 {
    let vm = unsafe { &mut *((*state).vm_ptr as *mut Vm) };
    vm.heap.nursery_ptr = vm.state.nursery_ptr;
    if let Some(h) = vm.lookup_exception_handler(fn_id, bc_pc) {
        if !out_exc_reg.is_null() {
            unsafe { *out_exc_reg = h.exc_reg as u32 };
        }
        vm.state.status = DISPATCH_OK;
        return h.handler_pc;
    }
    u32::MAX
}

/// Allocate and install a `RangeError` for native AOT / call-stack overflow.
#[allow(clippy::missing_safety_doc)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_slow_stack_overflow(state: *mut VmState) -> i32 {
    let vm = unsafe { &mut *((*state).vm_ptr as *mut Vm) };
    vm.heap.nursery_ptr = vm.state.nursery_ptr;
    let err = vm.make_range_error("Maximum call stack size exceeded");
    vm.record_throw(err);
    DISPATCH_THROW
}

/// Invoke an interpreted `.ibc` callee from an AOT-compiled caller, establishing an
/// `entry_fp = nxt` boundary so `L_ret` and `ibex_slow_throw` stop cleanly at the AOT caller.
///
/// @ref LLP 0004#settled-decisions-post-blind-panel — AOT-to-interpreter entry_fp boundary
#[allow(clippy::missing_safety_doc)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn ibex_aot_dispatch_interpreted(
    state: *mut VmState,
    nxt: *mut crate::abi::CallFrame,
    fn_id: u32,
    out_ret: *mut u64,
) -> i32 {
    let vm = unsafe { &mut *((*state).vm_ptr as *mut Vm) };
    vm.heap.nursery_ptr = vm.state.nursery_ptr;
    let code_ptr = match vm.ensure_verified(fn_id) {
        Ok(p) => p,
        Err(_) => {
            vm.state.status = DISPATCH_VERIFY_ERR;
            return DISPATCH_VERIFY_ERR;
        }
    };
    let ics_ptr = unsafe { (*vm.state.funcs.add(fn_id as usize)).ics };
    let regs_ptr = unsafe { (*nxt).regs };
    let budget = vm.state.fuel_budget_left;
    let prev_entry_fp = vm.state.entry_fp;
    vm.state.entry_fp = nxt;
    vm.state.fp = nxt;
    vm.state.status = DISPATCH_OK;
    let cage_ptr = vm.state.cage_base;
    let status = unsafe { vm.enter_c_dispatch(code_ptr, regs_ptr, cage_ptr, ics_ptr, budget) };
    vm.state.entry_fp = prev_entry_fp;
    if status == DISPATCH_OK && !out_ret.is_null() {
        unsafe { *out_ret = vm.state.return_val.raw() };
    }
    status
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_aot_cli_rejects_zero_step_fuel_and_accepts_positive() {
        let zero = vec!["--step-fuel".to_owned(), "0".to_owned()];
        assert!(parse_aot_cli_args(&zero).is_err());

        let missing = vec!["--step-fuel".to_owned()];
        assert!(parse_aot_cli_args(&missing).is_err());

        let one = vec![
            "--step-fuel".to_owned(),
            "1".to_owned(),
            "--print-result".to_owned(),
        ];
        let parsed = parse_aot_cli_args(&one).expect("--step-fuel 1 must succeed");
        assert_eq!(parsed.step_fuel, Some(1));
        assert_eq!(parsed.cfg.fuel_budget, 1);
        assert!(parsed.print_result);
    }
}
